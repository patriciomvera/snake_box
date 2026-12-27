import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s35484 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539291) (lf 655408) (lf 57349)) (node (lf 1400995) (lf 86871082893342) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 900815588623450158) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 1071964473856475204) (lf 15369543845) (lf 15369543845))) (node (node (lf 110510650499207) (lf 13087408204) (lf 1153012775078117412) (lf 110510650499207)) (node (lf 846771849111306380) (lf 7084261376612771282968) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827939109294114947140) (lf 698140414741495816) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175194287) (lf 6789140484234552836104) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731948680) (lf 1080971123422527516) (lf 108857020432432) (lf 9731948680)) (node (lf 9002857885867424759956) (lf 774704902915325980) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076770979996205891734) (lf 10403086356) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852466233) (lf 108861046964236) (lf 7852466233) (lf 7852466233))) (node (node (lf 13745439023113) (lf 1080969474624847936) (lf 140750642348100) (lf 13745439023113)) (node (lf 4362575901) (lf 7379562407478526738462) (lf 4362575901) (lf 4362575901)) (node (lf 761885) (lf 1130531060825522212) (lf 761885) (lf 761885)) (node (lf 3408159) (lf 972858889278717972) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597579) (lf 3195245) (lf 135252279214136) (lf 1597579)) (node (lf 10847144907794593103878) (lf 900815592649981998) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166964805) (lf 8265006135112823734324) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781927) (lf 138004682096720) (lf 16577781927) (lf 16577781927))) (node (node (lf 7453250302387237781643) (lf 774702701744513048) (lf 9002893903664964468772) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 7084333434206809341976) (lf 131403384971431) (lf 131403384971431)) (node (lf 1071978770662473870) (lf 972862740790706184) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13577312605488510992432) (lf 74772159791112) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 29139004465171) (lf 107212987596830) (lf 140753058463792) (lf 29139004465171)) (node (lf 855785096216887446) (lf 7896017197248293535772) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 5973385289) (lf 85222217875478) (lf 5973385289) (lf 5973385289)) (node (lf 210014640652382) (lf 828739302619283468) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 119307280507029) (lf 5637767235) (lf 140750776565830) (lf 119307280507029)) (node (lf 4362592287) (lf 1008893184392724510) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 972868789379727398) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 118757322850326) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221568645) (lf 3375485) (lf 135253218738246) (lf 13221568645)) (node (lf 7046832165) (lf 963875883037933632) (lf 7046832165) (lf 7046832165)) (node (lf 48933703852041) (lf 900825484228100160) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040960235) (lf 1130537662458789992) (lf 16040960235) (lf 16040960235))) (node (node (lf 6346382602072256233604) (lf 107212584943640) (lf 91264834207782) (lf 6346382602072256233604)) (node (lf 62126769446957) (lf 7896071238244798824472) (lf 62126769446957) (lf 62126769446957)) (node (lf 1089988771729391762) (lf 10403020812) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880275) (lf 8707745983091911983112) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516071190661) (lf 1008900885470511148) (lf 8560181064089500958776) (lf 99516071190661)) (node (lf 466969) (lf 1008892084881031196) (lf 466969) (lf 466969)) (node (lf 778333) (lf 13288824902) (lf 778333) (lf 778333)) (node (lf 3260675) (lf 8707691943194918322190) (lf 3260675) (lf 3260675))) (node (node (lf 1286299) (lf 1008923970718318659) (lf 140753058463824) (lf 1286299)) (node (lf 1441187618913452080) (lf 8855247897879028072492) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1892581) (lf 10402529328) (lf 1892581) (lf 1892581)) (node (lf 3293509) (lf 140747555340310) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4765048839) (lf 89620667826204) (lf 134155988795496) (lf 4765048839)) (node (lf 15772016811) (lf 1080981567977685078) (lf 15772016811) (lf 15772016811)) (node (lf 972888033719779464) (lf 1080973869248512072) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507057823917) (lf 675614716265152520) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 96217938927759) (lf 864776894858919964) (lf 1153049059096592422) (lf 96217938927759)) (node (lf 93091568025198314593337380) (lf 8855401009271242670104) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426780905495) (lf 1130531059214909452) (lf 65426780905495) (lf 65426780905495)) (node (lf 974963) (lf 1107960283043332104) (lf 974963) (lf 974963))) (node (node (lf 118207768879251) (lf 963869282075574307) (lf 9076843020541638803512) (lf 118207768879251)) (node (lf 1548443) (lf 8855211861385427648542) (lf 1548443) (lf 1548443)) (node (lf 1728715) (lf 16846340214) (lf 1728715) (lf 1728715)) (node (lf 3244303) (lf 118757188632596) (lf 3244303) (lf 3244303))) (node (node (lf 10551960965571011592206) (lf 711654512695427100) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1728707) (lf 8265105209906579554348) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 101165472284728) (lf 7315726437) (lf 7315726437)) (node (lf 3277139) (lf 17181212708) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 15972810800) (lf 77978150488493595035746308)) (node (lf 6778363941) (lf 1080950781652107294) (lf 6778363941) (lf 6778363941)) (node (lf 98531217821732469624815622) (lf 963865983540887598) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986864231) (lf 140750642962500) (lf 7986864231) (lf 7986864231))) (node (node (lf 684626317392527492) (lf 117657408553027) (lf 1098968476816900132) (lf 684626317392527492)) (node (lf 8707709974640019669132) (lf 7895918115857467949080) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939107644646129676) (lf 1130493675550572552) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1974385) (lf 9002749773083725561864) (lf 1974385) (lf 1974385))) (node (node (lf 3422740499) (lf 878297595452440606) (lf 118753162035248) (lf 3422740499)) (node (lf 12416606375) (lf 8855211860285916020764) (lf 12416606375) (lf 12416606375)) (node (lf 53332287348821) (lf 85222083657748) (lf 53332287348821) (lf 53332287348821)) (node (lf 1693418338862694456) (lf 129751768203276) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 48929945346057) (lf 109964249628744) (lf 1153040265016705092) (lf 48929945346057)) (node (lf 499765) (lf 8265006123018195828766) (lf 499765) (lf 499765)) (node (lf 6510338135) (lf 1130534359360454692) (lf 6510338135) (lf 6510338135)) (node (lf 3326245) (lf 140747421122580) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1089541) (lf 3244399) (lf 118760409858116) (lf 1089541)) (node (lf 3288653861) (lf 1008901983707070510) (lf 3288653861) (lf 3288653861)) (node (lf 57729796874311) (lf 8265042163909842763828) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584161865) (lf 138005219033168) (lf 7584161865) (lf 7584161865))) (node (node (lf 24740957888517) (lf 810737553325326360) (lf 9076689887159191650340) (lf 24740957888517)) (node (lf 1071961176664260774) (lf 8264925054926368129048) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62128917192777) (lf 1130533257969762312) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363561) (lf 1071931485487235080) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 46731190542357) (lf 1008913529518686238) (lf 140753461166128) (lf 46731190542357)) (node (lf 1107989974287171734) (lf 864776895462899740) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 53332287234073) (lf 11006148635) (lf 53332287234073) (lf 53332287234073)) (node (lf 1720439936224313406) (lf 972854491232206860) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 101715094446217) (lf 123156241842252) (lf 9003056051943247773766) (lf 101715094446217)) (node (lf 516127) (lf 8855446048566051340318) (lf 516127) (lf 516127)) (node (lf 1585320401457315920) (lf 1062940781927301158) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391803) (lf 135249997512726) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074183301) (lf 3473789) (lf 15838576720) (lf 11074183301)) (node (lf 3825606665) (lf 109960827142216) (lf 3825606665) (lf 3825606665)) (node (lf 99135164195684672269221896) (lf 105558754033728) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1941613) (lf 1108016360619688046) (lf 1941613) (lf 1941613))) (node (node (lf 774704907278172292) (lf 1008913529116033048) (lf 140748628820006) (lf 774704907278172292)) (node (lf 1482931) (lf 900803493995544600) (lf 1482931) (lf 1482931)) (node (lf 64327403610133) (lf 1130494775330652172) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852679253) (lf 891787498379329544) (lf 7852679253) (lf 7852679253))) (node (node (lf 810733705035423890) (lf 1080971124496269356) (lf 972878680488017976) (lf 810733705035423890)) (node (lf 106115288703129) (lf 1080949679992766492) (lf 106115288703129) (lf 106115288703129)) (node (lf 778315) (lf 14496235547) (lf 778315) (lf 778315)) (node (lf 3416479) (lf 8707908115977032499214) (lf 3416479) (lf 3416479))) (node (node (lf 1286173) (lf 702645114417414168) (lf 140753863868496) (lf 1286173)) (node (lf 1153027620231151800) (lf 7896071249239915102252) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876131) (lf 127553751547952) (lf 1876131) (lf 1876131)) (node (lf 3227975) (lf 91270471270436) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355786375) (lf 107212988088350) (lf 134156257230956) (lf 13355786375)) (node (lf 26941055082509) (lf 6420169582758764707864) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 8855446071655795523656) (lf 1663051) (lf 1663051)) (node (lf 131957302050988) (lf 91268592222216) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 10671480971) (lf 85767007789084) (lf 1044936275599491120) (lf 10671480971)) (node (lf 101716973740181) (lf 6641539521041959993372) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038389123694614) (lf 1130537656284774412) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986798679) (lf 9076770936559321677832) (lf 7986798679) (lf 7986798679))) (node (node (lf 10268893319) (lf 1008913530995081268) (lf 9076897063737167347768) (lf 10268893319)) (node (lf 1564827) (lf 783713201681711134) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 747687708499165220) (lf 1663131) (lf 1663131)) (node (lf 3211543) (lf 17181081620) (lf 3211543) (lf 3211543))) (node (node (lf 105014031999119) (lf 864776900026302492) (lf 105014031999119) (lf 105014031999119)) (node (lf 46734412128261) (lf 810743595539005486) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693605) (lf 1071957876786708536) (lf 7315693605) (lf 7315693605)) (node (lf 3424597) (lf 108862791794726) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 107764488110136) (lf 1335429)) (node (lf 99517413499013) (lf 900814493138354220) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023060679) (lf 1080959575597416494) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040927463) (lf 1130531063107223622) (lf 16040927463) (lf 16040927463))) (node (node (lf 900803498022609030) (lf 123158389719136) (lf 8560118002699601379364) (lf 900803498022609030)) (node (lf 61026184060971) (lf 6641602569237720039448) (lf 61026184060971) (lf 61026184060971)) (node (lf 16040681615) (lf 137997836484616) (lf 16040681615) (lf 16040681615)) (node (lf 62129856913489) (lf 747672310303211528) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013707411) (lf 864777994370547742) (lf 134148203872304) (lf 12013707411)) (node (lf 12819308695) (lf 783712102170083356) (lf 12819308695) (lf 12819308695)) (node (lf 6510288983) (lf 1044920335634071572) (lf 6510288983) (lf 6510288983)) (node (lf 2056427) (lf 17181016076) (lf 2056427) (lf 2056427))) (node (node (lf 48932092846101) (lf 963880277192015939) (lf 1153049061109858372) (lf 48932092846101)) (node (lf 12953559221) (lf 7896107270340352737310) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 137999849750566) (lf 6376054815) (lf 6376054815)) (node (lf 3375405) (lf 1153055654958497812) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 134153572876356) (lf 1409392645)) (node (lf 3825606695) (lf 98965710798900) (lf 3825606695) (lf 3825606695)) (node (lf 57729259986953) (lf 1008905279020564532) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789388489) (lf 1130534362850115672) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9887797121270128132100) (lf 878307490654584856) (lf 9076770951952484466724) (lf 9887797121270128132100)) (node (lf 3288719405) (lf 810731500911099928) (lf 3288719405) (lf 3288719405)) (node (lf 1513271053890756684) (lf 1107970729612066824) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 140753663541484) (lf 828737103596027912) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 46732801187861) (lf 810742501865848876) (lf 882806687403638840) (lf 46732801187861)) (node (lf 35737953542169) (lf 8855301932278463594524) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709622509721) (lf 16845684774) (lf 123709622509721) (lf 123709622509721)) (node (lf 17248813248) (lf 1153055654421626892) (lf 17248813248) (lf 17248813248))) (node (node (lf 828746454143238280) (lf 131954482479180) (lf 1044953867785797712) (lf 828746454143238280)) (node (lf 1564847) (lf 7895990184446622285868) (lf 1564847) (lf 1564847)) (node (lf 1153045214564942040) (lf 1130537658029604902) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3440961) (lf 82468741185558) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1543577607) (lf 3383707) (lf 2097232) (lf 1543577607)) (node (lf 10920940896786848202788) (lf 9664364620) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 128107668906183) (lf 963875879145603136) (lf 128107668906183) (lf 128107668906183)) (node (lf 7584194637) (lf 5534689829625983565832) (lf 7584194637) (lf 7584194637))) (node (node (lf 25840603750407) (lf 711654507528044572) (lf 1153022670817132582) (lf 25840603750407)) (node (lf 1990835) (lf 83568521478168) (lf 1990835) (lf 1990835)) (node (lf 102762974726248130400632852) (lf 882790748511567884) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852433461) (lf 9002902895471056437256) (lf 7852433461) (lf 7852433461))) (node (node (lf 1237015) (lf 878307492130979886) (lf 1107986671322398776) (lf 1237015)) (node (lf 499739) (lf 6420241643651337650206) (lf 499739) (lf 499739)) (node (lf 1810643) (lf 16846225512) (lf 1810643) (lf 1810643)) (node (lf 3547567) (lf 675621313334919188) (lf 3547567) (lf 3547567))) (node (node (lf 85837127663780156267462668) (lf 810731505474502680) (lf 9076843038133824847960) (lf 85837127663780156267462668)) (node (lf 140750441906360) (lf 900814489111822380) (lf 140750441906360) (lf 140750441906360)) (node (lf 1892515) (lf 138004682096688) (lf 1892515) (lf 1892515)) (node (lf 3375433) (lf 108862657576996) (lf 3375433) (lf 3375433)))) (node (node (node (lf 11208417415) (lf 98966986424372) (lf 17181818990) (lf 11208417415)) (node (lf 90673421238059478307651620) (lf 702645109854011416) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663115) (lf 1008923970718318668) (lf 1663115) (lf 1663115)) (node (lf 7584210991) (lf 108860778528776) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222791) (lf 107212853379100) (lf 140749836845104) (lf 11745222791)) (node (lf 134702859493557) (lf 711654508668895260) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311441649815) (lf 1130494775464869902) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986913385) (lf 1153049057083326472) (lf 7986913385) (lf 7986913385))) (node (node (lf 118208171532435) (lf 105564055699520) (lf 9002902928456405270596) (lf 118208171532435)) (node (lf 2056371) (lf 8855220868584682405918) (lf 2056371) (lf 2056371)) (node (lf 6510321741) (lf 828752501791981604) (lf 6510321741) (lf 6510321741)) (node (lf 3490073) (lf 882786895388868628) (lf 3490073) (lf 3490073))) (node (node (lf 999903581552459918) (lf 963856091828633628) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 97926681115941660810297348) (lf 8855247898978539700270) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 107762542051396) (lf 16443580645) (lf 16443580645)) (node (lf 3408215) (lf 129753513033766) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335431) (lf 3260771) (lf 127555697705016) (lf 1335431)) (node (lf 1026915284114751620) (lf 1008900884195442732) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503777927) (lf 7379562419573154644020) (lf 15503777927) (lf 15503777927)) (node (lf 16577847527) (lf 127553751547984) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476770955) (lf 734172511369134104) (lf 1153022670682914852) (lf 11476770955)) (node (lf 61026049810447) (lf 7895981166252251250712) (lf 61026049810447) (lf 61026049810447)) (node (lf 122059348295822) (lf 1130511267736879112) (lf 122059348295822) (lf 122059348295822)) (node (lf 62129722695729) (lf 1153012773199069192) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14161436819) (lf 86866519416862) (lf 140751984590896) (lf 14161436819)) (node (lf 16577405079) (lf 7084360458003596869660) (lf 16577405079) (lf 16577405079)) (node (lf 5973401625) (lf 1107970730417373204) (lf 5973401625) (lf 5973401625)) (node (lf 208914994659388) (lf 76971183046668) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 84628054252196339615170568) (lf 1080973869248479267) (lf 1044943972181082182) (lf 84628054252196339615170568)) (node (lf 12685058205) (lf 963857187447865374) (lf 12685058205) (lf 12685058205)) (node (lf 15101321375) (lf 1130511269750145062) (lf 15101321375) (lf 15101321375)) (node (lf 3162419) (lf 101165136543766) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 118760544075846) (lf 4630814725)) (node (lf 7046897703) (lf 1080962876280012852) (lf 7046897703) (lf 7046897703)) (node (lf 57730333745221) (lf 1080962874132299828) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108541542600) (lf 140754334449752) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 86321394720901) (lf 83567984271384) (lf 9003074047650059616292) (lf 86321394720901)) (node (lf 7583703087) (lf 8855247886883911794712) (lf 7583703087) (lf 7583703087)) (node (lf 102158438002440724053245970) (lf 1130481581190922252) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679219) (lf 1153022668803866632) (lf 7852679219) (lf 7852679219))) (node (node (lf 99516071190675) (lf 107213927055404) (lf 9002893914660080746552) (lf 99516071190675)) (node (lf 3825639449) (lf 8265042150715703230492) (lf 3825639449) (lf 3825639449)) (node (lf 123159866687640) (lf 13153894427) (lf 123159866687640) (lf 123159866687640)) (node (lf 3187075) (lf 127552879132686) (lf 3187075) (lf 3187075))) (node (node (lf 972878684850667656) (lf 117660831105108) (lf 1062977062656868432) (lf 972878684850667656)) (node (lf 11806208975238779568176) (lf 810742496027377708) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 140752589652184) (lf 107762541953072) (lf 140752589652184) (lf 140752589652184)) (node (lf 3178821) (lf 140747555078166) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617368583) (lf 3506559) (lf 135254426697816) (lf 2617368583)) (node (lf 11745468587) (lf 117657408553044) (lf 11745468587) (lf 11745468587)) (node (lf 119310502109321) (lf 8855401031261475225664) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315693613) (lf 666607517010395144) (lf 7315693613) (lf 7315693613))) (node (node (lf 9731956875) (lf 783712101566103580) (lf 140748629082150) (lf 9731956875)) (node (lf 64324987412517) (lf 963853888913047576) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761367) (lf 137998105182220) (lf 1761367) (lf 1761367)) (node (lf 16443654324) (lf 1044909887320621064) (lf 16443654324) (lf 16443654324))) (node (node (lf 47830836371463) (lf 98961147199523) (lf 9076770962947600744504) (lf 47830836371463)) (node (lf 11584834534455200006170) (lf 774706002426953758) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1827027) (lf 16846274670) (lf 1827027) (lf 1827027)) (node (lf 3326217) (lf 101165002326036) (lf 3326217) (lf 3326217))) (node (node (lf 990895282651873428) (lf 83572548075544) (lf 8781713156148537688168) (lf 990895282651873428)) (node (lf 680003) (lf 963864884029259820) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 17181138992) (lf 1990851) (lf 1990851)) (node (lf 3178833) (lf 129753378816036) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122313) (lf 109960827043875) (lf 7969741127546529169444) (lf 1122313)) (node (lf 130303739125925) (lf 8855139800492854706200) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162629) (lf 1080981565829988436) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175194347) (lf 129751499767816) (lf 16175194347) (lf 16175194347))) (node (node (lf 79724123619464) (lf 1008892084880957468) (lf 1044942872669356080) (lf 79724123619464)) (node (lf 103915996881045) (lf 6420241642551826022428) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116066455) (lf 1130531059349127182) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986815033) (lf 91268860657676) (lf 7986815033) (lf 7986815033))) (node (node (lf 14429708439) (lf 963875879145463872) (lf 1044942872669454404) (lf 14429708439)) (node (lf 9224227824150015983770) (lf 810734799982854174) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761941) (lf 891802896575283236) (lf 761941) (lf 761941)) (node (lf 3473693) (lf 1098959680723877908) (lf 3473693) (lf 3473693))) (node (node (lf 352291) (lf 783713206245113886) (lf 352291) (lf 352291)) (node (lf 109964384813188) (lf 7896071250339426730030) (lf 109964384813188) (lf 109964384813188)) (node (lf 15906676933) (lf 1044942876092203076) (lf 15906676933) (lf 15906676933)) (node (lf 3391835) (lf 17181229094) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 14496235568) (lf 90117)) (node (lf 1466531) (lf 86871082958878) (lf 1466531) (lf 1466531)) (node (lf 12027736550504451858498) (lf 8265042160611307880494) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1892455) (lf 1130537660042870852) (lf 1892455) (lf 1892455))) (node (node (lf 84122371432581) (lf 9664364611) (lf 828752495148138532) (lf 84122371432581)) (node (lf 1062952877763674276) (lf 7379409281792660979736) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344237589254090412032012) (lf 10402988040) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943791) (lf 7231862342004387381256) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731932296) (lf 774708756708950046) (lf 1044943972181000240) (lf 9731932296)) (node (lf 9002839869819446395028) (lf 774704903452196892) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061472918) (lf 738675560972320788) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7047159865) (lf 9395896332) (lf 7047159865) (lf 7047159865))) (node (node (lf 31337759301653) (lf 1080969471201927232) (lf 8560262135479863541828) (lf 31337759301653)) (node (lf 532541) (lf 864777994974527518) (lf 532541) (lf 532541)) (node (lf 15101304989) (lf 1062939682415673380) (lf 15101304989) (lf 15101304989)) (node (lf 3440927) (lf 1044916484390387732) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1335443) (lf 3309933) (lf 17181376568) (lf 1335443)) (node (lf 11745419399) (lf 95667175915566) (lf 11745419399) (lf 11745419399)) (node (lf 57729259987013) (lf 8855301945472603127860) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 134150821412944) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 783709901133471768) (lf 7969885242734605287460) (lf 1155085)) (node (lf 131404458746023) (lf 7379481339386699038744) (lf 131404458746023) (lf 131404458746023)) (node (lf 53331750395977) (lf 1130522262853320712) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312604388730732592) (lf 972852292208689160) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 46731190509587) (lf 963857187447791646) (lf 1099008059235991600) (lf 46731190509587)) (node (lf 1107989974287270054) (lf 8264952078723155656732) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 48933972287513) (lf 882790749182656534) (lf 48933972287513) (lf 48933972287513)) (node (lf 210014640652350) (lf 8707691942095406694412) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 101715094462601) (lf 13086916684) (lf 8560262136579375169606) (lf 101715094462601)) (node (lf 532543) (lf 1080950779504394270) (lf 532543) (lf 532543)) (node (lf 12986944728738600517712) (lf 1130522264866586662) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424565) (lf 127553416003606) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000375941) (lf 3391869) (lf 17181491270) (lf 10000375941)) (node (lf 3825508361) (lf 1008911879311720512) (lf 3825508361) (lf 3825508361)) (node (lf 57729796874249) (lf 7896107289032050409536) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 1130538761970434152) (lf 15906726091) (lf 15906726091))) (node (node (lf 702640716170477700) (lf 963853888912908312) (lf 1044926379994775590) (lf 702640716170477700)) (node (lf 7583834161) (lf 8265006119719660945432) (lf 7583834161) (lf 7583834161)) (node (lf 64327135158293) (lf 738675560435449868) (lf 64327135158293) (lf 64327135158293)) (node (lf 9224480056519836713138) (lf 9002893888271801679880) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516339626117) (lf 1008913530458210348) (lf 8707755016679445807160) (lf 99516339626117)) (node (lf 12953526453) (lf 1080949679992700956) (lf 12953526453) (lf 12953526453)) (node (lf 761939) (lf 16845946950) (lf 761939) (lf 761939)) (node (lf 3293443) (lf 9002839848374808018958) (lf 3293443) (lf 3293443))) (node (node (lf 1302683) (lf 1008923977362178134) (lf 1071986461069115472) (lf 1302683)) (node (lf 141300197744825) (lf 7379562415175108132908) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925349) (lf 16844980272) (lf 1925349) (lf 1925349)) (node (lf 3342661) (lf 8707908120375079010326) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9597689991) (lf 85771571191836) (lf 135255500439656) (lf 9597689991)) (node (lf 8633859947400709554314) (lf 1080987065535823968) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044945627757707400) (lf 963880277192114248) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 131957302051044) (lf 7969669054559328321544) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10671497359) (lf 900805692213452828) (lf 1153055656166457382) (lf 10671497359)) (node (lf 93091568025198314593337364) (lf 8855446045267516456984) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151174) (lf 1062934733606715404) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986896983) (lf 140746615816200) (lf 7986896983) (lf 7986896983))) (node (node (lf 87421443301511) (lf 963869287243235380) (lf 1153049060304551992) (lf 87421443301511)) (node (lf 2056381) (lf 6641611579735509680158) (lf 2056381) (lf 2056381)) (node (lf 2056403) (lf 2097179) (lf 2056403) (lf 2056403)) (node (lf 3277077) (lf 129752305074196) (lf 3277077) (lf 3277077))) (node (node (lf 10551960982613777399830) (lf 774704907478728732) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1613893) (lf 8855401020266358947884) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 138001057972280) (lf 7047258181) (lf 7047258181)) (node (lf 3342675) (lf 11140464678) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1106053) (lf 3473761) (lf 16375513136) (lf 1106053)) (node (lf 29140078338053) (lf 783720902826508332) (lf 29140078338053) (lf 29140078338053)) (node (lf 14430052551) (lf 1008901980485681198) (lf 14430052551) (lf 14430052551)) (node (lf 7449927751) (lf 138001997496390) (lf 7449927751) (lf 7449927751))) (node (node (lf 7379382255801213173892) (lf 117660831580246) (lf 140748494602276) (lf 7379382255801213173892)) (node (lf 1062952877763625100) (lf 8264852997332330070040) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827939109294114897932) (lf 747682759421771784) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856946281) (lf 1153011673687425032) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5570224147) (lf 810737553727979550) (lf 127550328799280) (lf 5570224147)) (node (lf 12416606359) (lf 6641611578635998052380) (lf 12416606359) (lf 12416606359)) (node (lf 48934106603593) (lf 137998641790996) (lf 48934106603593) (lf 48934106603593)) (node (lf 1693418338057388088) (lf 130851279847436) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 48932092846103) (lf 109956800512035) (lf 8707908145663846449220) (lf 48932092846103)) (node (lf 4094009373) (lf 8855301933377975222302) (lf 4094009373) (lf 4094009373)) (node (lf 794719) (lf 1130537657895387172) (lf 794719) (lf 794719)) (node (lf 3326247) (lf 9002983966861419020308) (lf 3326247) (lf 3326247)))) (node (node (node (lf 872488965) (lf 3285391) (lf 127556503011396) (lf 872488965)) (node (lf 3825524773) (lf 1080959577745129518) (lf 3825524773) (lf 3825524773)) (node (lf 44535120453641) (lf 8855337974269622157364) (lf 44535120453641) (lf 44535120453641)) (node (lf 925801) (lf 17181139024) (lf 925801) (lf 925801))) (node (node (lf 42333143932933) (lf 864774695634100248) (lf 1153030367264423972) (lf 42333143932933)) (node (lf 1071952929991475342) (lf 8855220865286147522584) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12396716473473078755400) (lf 1071941932593037320) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 141303419347177) (lf 1098953083654111240) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 46732801155093) (lf 1080950779504255006) (lf 140753863868464) (lf 46732801155093)) (node (lf 1107989973884518550) (lf 864776895999770652) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 6510288921) (lf 11007123492) (lf 6510288921) (lf 6510288921)) (node (lf 141303419248833) (lf 1062926485121794060) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 119307280490633) (lf 123151745384515) (lf 1153049061244076102) (lf 119307280490633)) (node (lf 1581247) (lf 6641611587432091074604) (lf 1581247) (lf 1581247)) (node (lf 1585320401323098192) (lf 1130533259983028262) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3350935) (lf 17181098006) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3506557) (lf 15972810832) (lf 13221666949)) (node (lf 7046897713) (lf 963880281084444744) (lf 7046897713) (lf 7046897713)) (node (lf 119310502125765) (lf 963875879145537600) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584194667) (lf 1130538762775740532) (lf 7584194667) (lf 7584194667))) (node (node (lf 774704907479523460) (lf 1080947480969109528) (lf 7231952430489609371686) (lf 774704907479523460)) (node (lf 12148170899) (lf 7896107267041817853976) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 85221546786828) (lf 64327135043605) (lf 64327135043605)) (node (lf 958565) (lf 7969885227341442498568) (lf 958565) (lf 958565))) (node (node (lf 810731505810817156) (lf 810743601377476654) (lf 1044936275599687736) (lf 810731505810817156)) (node (lf 105565532881048) (lf 8265105201110486532124) (lf 105565532881048) (lf 105565532881048)) (node (lf 680011) (lf 14496784472) (lf 680011) (lf 680011)) (node (lf 3449251) (lf 9003074035555431710734) (lf 3449251) (lf 3449251))) (node (node (lf 10478164980977407000588) (lf 711652313672171544) (lf 140753998102608) (lf 10478164980977407000588)) (node (lf 1153027620231151800) (lf 8265006130714777223212) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925351) (lf 138004279394352) (lf 1925351) (lf 1925351)) (node (lf 3260743) (lf 11006246948) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10134610055) (lf 94568939913260) (lf 135255768875116) (lf 10134610055)) (node (lf 59926672416805) (lf 6641530511643681980440) (lf 59926672416805) (lf 59926672416805)) (node (lf 7181279307) (lf 117653516222540) (lf 7181279307) (lf 7181279307)) (node (lf 130307833233580) (lf 9127198728) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 11745222795) (lf 107212853313564) (lf 1062950674377408560) (lf 11745222795)) (node (lf 99517816152213) (lf 7084261378811794538524) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748167) (lf 1107970729880502284) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880279) (lf 1153040260990173192) (lf 16577880279) (lf 16577880279))) (node (node (lf 118207768879239) (lf 900825483422728227) (lf 1153055657374416952) (lf 118207768879239)) (node (lf 2056383) (lf 783713202218582046) (lf 2056383) (lf 2056383)) (node (lf 9224371956932425629850) (lf 1130494776941264932) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3277079) (lf 738671705970737172) (lf 3277079) (lf 3277079))) (node (node (lf 855771350710796430) (lf 900805697045331996) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926681115943860034904130) (lf 810743596075876398) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852564549) (lf 140749837656120) (lf 7852564549) (lf 7852564549)) (node (lf 3473749) (lf 11140726822) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1597573) (lf 3162467) (lf 108863999754296) (lf 1597573)) (node (lf 125906229502117) (lf 94567664287788) (lf 125906229502117) (lf 125906229502117)) (node (lf 118210990497927) (lf 8265105211006091182126) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577798375) (lf 1130533262130511942) (lf 16577798375) (lf 16577798375))) (node (node (lf 900803498022609028) (lf 131952335257712) (lf 8707691955289546227748) (lf 900803498022609028)) (node (lf 26941189316623) (lf 7084324427007554584600) (lf 26941189316623) (lf 26941189316623)) (node (lf 14966907023) (lf 828747552714588168) (lf 14966907023) (lf 14966907023)) (node (lf 62129856913457) (lf 7969741112153366380552) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161191059) (lf 878307491057238046) (lf 17180524592) (lf 14161191059)) (node (lf 16577454265) (lf 7895990175650529263644) (lf 16577454265) (lf 16577454265)) (node (lf 53332287348761) (lf 1130531059751780372) (lf 53332287348761) (lf 53332287348761)) (node (lf 7852630077) (lf 6789140486433576091660) (lf 7852630077) (lf 7852630077))) (node (node (lf 48932092846089) (lf 963880284506996808) (lf 9003074065242245660740) (lf 48932092846089)) (node (lf 12953559213) (lf 8265042151815214858270) (lf 12953559213) (lf 12953559213)) (node (lf 778271) (lf 828753601303609382) (lf 778271) (lf 778271)) (node (lf 3457325) (lf 90170020102166) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483134469) (lf 3375481) (lf 135253084520516) (lf 2483134469)) (node (lf 3288653833) (lf 98965710864436) (lf 3288653833) (lf 3288653833)) (node (lf 48933703852101) (lf 1080962874132234292) (lf 48933703852101) (lf 48933703852101)) (node (lf 1080992019110461640) (lf 1130537661385048152) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 86321394720907) (lf 900803493189935128) (lf 8707908128071660404772) (lf 86321394720907)) (node (lf 35737416622125) (lf 810731501447970840) (lf 35737416622125) (lf 35737416622125)) (node (lf 1513271053890756680) (lf 1130538755527983112) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 140753663541480) (lf 7969822176946659196936) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 46732801122309) (lf 864785690750451747) (lf 7969876246530466807864) (lf 46732801122309)) (node (lf 4362543157) (lf 900805692481929244) (lf 4362543157) (lf 4362543157)) (node (lf 119311441666201) (lf 1269808) (lf 119311441666201) (lf 119311441666201)) (node (lf 141303352131776) (lf 90169483231246) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 972861642219094152) (lf 117653516222499) (lf 1062968266563715152) (lf 972861642219094152)) (node (lf 1564831) (lf 8264925065921484406828) (lf 1564831) (lf 1564831)) (node (lf 123709958095064) (lf 140754334040102) (lf 123709958095064) (lf 123709958095064)) (node (lf 3506497) (lf 1062931982679670806) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617319431) (lf 3408255) (lf 127557845188696) (lf 2617319431)) (node (lf 1400875) (lf 117657408553036) (lf 1400875) (lf 1400875)) (node (lf 119310502125705) (lf 1008911876090396736) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584194605) (lf 81372987424776) (lf 7584194605) (lf 7584194605))) (node (node (lf 1215997189164187654) (lf 878288799225069596) (lf 8560172046994641551398) (lf 1215997189164187654)) (node (lf 16308920467) (lf 963853888912982040) (lf 16308920467) (lf 16308920467)) (node (lf 102762974708232082422267924) (lf 1130511268005314572) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7852433461) (lf 9076689871766028861448) (lf 7852433461) (lf 7852433461))) (node (node (lf 17044108140563) (lf 963877534318641198) (lf 140749837041720) (lf 17044108140563)) (node (lf 516147) (lf 6641602572536254922782) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 15838961772) (lf 1810635) (lf 1810635)) (node (lf 3178761) (lf 7969669061156398088212) (lf 3178761) (lf 3178761))) (node (node (lf 103914386137229) (lf 864774701003046936) (lf 1153049062452035672) (lf 103914386137229)) (node (lf 565315) (lf 8265042159511796252716) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 134150821412912) (lf 1990891) (lf 1990891)) (node (lf 3457353) (lf 11006509092) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13355901063) (lf 107214464483380) (lf 135256305746036) (lf 13355901063)) (node (lf 90673421238059478307651596) (lf 702645110390882328) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388921925) (lf 1080981565829988428) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449960495) (lf 9127460872) (lf 7449960495) (lf 7449960495))) (node (node (lf 11745353871) (lf 963859940924637212) (lf 891820483057057840) (lf 11745353871)) (node (lf 101716973625493) (lf 7895918118056491204636) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415255) (lf 137998239137806) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986913369) (lf 81373255860236) (lf 7986913369) (lf 7986913369))) (node (node (lf 14429642899) (lf 105558753960000) (lf 9076689904751377694788) (lf 14429642899)) (node (lf 1400987) (lf 7084360459103108497438) (lf 1400987) (lf 1400987)) (node (lf 794717) (lf 1130504672546062372) (lf 794717) (lf 794717)) (node (lf 3375389) (lf 81369229557780) (lf 3375389) (lf 3375389))) (node (node (lf 8191210140077751713934) (lf 1008892088102420508) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115943859833552900) (lf 7379562416274619760686) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 138001863278660) (lf 15638241477) (lf 15638241477)) (node (lf 3424599) (lf 130853024677926) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597575) (lf 3309923) (lf 129754720993336) (lf 1597575)) (node (lf 1026919682161262724) (lf 1080958478233501740) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486466154191170060422) (lf 864790089602433076) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 138004279394384) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624254603) (lf 702645109250031640) (lf 7305793448880598712356) (lf 13624254603)) (node (lf 61026049777679) (lf 8264916047727113371672) (lf 61026049777679) (lf 61026049777679)) (node (lf 130855441318030) (lf 1130512367248523272) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129722499121) (lf 828737101985349640) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7748434236364146507923) (lf 107212987531294) (lf 1062977062656868400) (lf 7748434236364146507923)) (node (lf 12013854871) (lf 7379508363183486566428) (lf 12013854871) (lf 12013854871)) (node (lf 53332287332425) (lf 10403102742) (lf 53332287332425) (lf 53332287332425)) (node (lf 208914457788476) (lf 972854491231944716) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 10330573028832560988168) (lf 1080973869248479299) (lf 1062958370958999622) (lf 10330573028832560988168)) (node (lf 12684992669) (lf 1008893184392658974) (lf 12684992669) (lf 12684992669)) (node (lf 1827031) (lf 891803996086911014) (lf 1827031) (lf 1827031)) (node (lf 3277107) (lf 107762206408726) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9463472261) (lf 3539321) (lf 127556637229126) (lf 9463472261)) (node (lf 7046750217) (lf 900825488254632000) (lf 7046750217) (lf 7046750217)) (node (lf 48933166948361) (lf 8855401024664405458996) (lf 48933166948361) (lf 48933166948361)) (node (lf 131957033582792) (lf 1130533264412213352) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 95117487743109) (lf 107212584878104) (lf 1153055656032239652) (lf 95117487743109)) (node (lf 62126769446959) (lf 7379562404179991855128) (lf 62126769446959) (lf 62126769446959)) (node (lf 16309215443) (lf 698139315498287116) (lf 16309215443) (lf 16309215443)) (node (lf 7986896947) (lf 882780299124572168) (lf 7986896947) (lf 7986896947))) (node (node (lf 99516339626131) (lf 94563637493795) (lf 1153029269094957112) (lf 99516339626131)) (node (lf 4362543129) (lf 8855337961075482624028) (lf 4362543129) (lf 4362543129)) (node (lf 119311374549144) (lf 13154607172) (lf 119311374549144) (lf 119311374549144)) (node (lf 3195139) (lf 129751902421006) (lf 3195139) (lf 3195139))) (node (node (lf 972878684850651272) (lf 123151745450051) (lf 1071984262045827152) (lf 972878684850651272)) (node (lf 1441187619047702584) (lf 810742496564248620) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843877) (lf 138001863180336) (lf 843877) (lf 843877)) (node (lf 3195205) (lf 828744800177422358) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4764852231) (lf 3539327) (lf 17181638744) (lf 4764852231)) (node (lf 11611234443) (lf 123154966773844) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 8855446067257749012544) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315497005) (lf 7969660047360073564168) (lf 7315497005) (lf 7315497005))) (node (node (lf 87420906365063) (lf 810737553593761820) (lf 8560262118987189125158) (lf 87420906365063)) (node (lf 31339638464533) (lf 1008889885857841176) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254343) (lf 972862741059141644) (lf 65426915254343) (lf 65426915254343)) (node (lf 134706416615604) (lf 1062924286098538504) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10256777027746147745798) (lf 98961684070435) (lf 1153040264211398712) (lf 10256777027746147745798)) (node (lf 1564861) (lf 774706002963824670) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 16375832692) (lf 1827019) (lf 1827019)) (node (lf 3195149) (lf 107762072190996) (lf 3195149) (lf 3195149))) (node (node (lf 990895282651873420) (lf 963853892805378072) (lf 9003074085033454960744) (lf 990895282651873420)) (node (lf 1614019) (lf 1008900880974053420) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 17181925424) (lf 1990819) (lf 1990819)) (node (lf 3211601) (lf 130852890460196) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4899151881) (lf 109960827043907) (lf 8707610890496253411364) (lf 4899151881)) (node (lf 103915460010125) (lf 6346391613663047041048) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 1080987063388209236) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192090799) (lf 134149546344456) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 79724123619464) (lf 1008913529384468508) (lf 1062957271447273520) (lf 79724123619464)) (node (lf 134702322458773) (lf 6641602571436743295004) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571270) (lf 1098963530759962638) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986683961) (lf 9395634188) (lf 7986683961) (lf 7986683961))) (node (node (lf 14429642887) (lf 963877535526600768) (lf 1062957271447371844) (lf 14429642887)) (node (lf 1548349) (lf 7896017198347805163550) (lf 1548349) (lf 1548349)) (node (lf 6241820701) (lf 1130512369127571492) (lf 6241820701) (lf 6241820701)) (node (lf 3490077) (lf 7969822183543728963604) (lf 3490077) (lf 3490077))) (node (node (lf 417827) (lf 810734804009386014) (lf 417827) (lf 417827)) (node (lf 1026930679425286276) (lf 8265006131814288850990) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676901) (lf 1130531062973005892) (lf 15906676901) (lf 15906676901)) (node (lf 3440987) (lf 12348489776) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 286725) (lf 3375457) (lf 15570108464) (lf 286725)) (node (lf 1351717) (lf 963857191340261406) (lf 1351717) (lf 1351717)) (node (lf 12027664485213765386246) (lf 8855337970971087274030) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449944167) (lf 1107993270875504708) (lf 7449944167) (lf 7449944167))) (node (node (lf 110510650499205) (lf 13087408212) (lf 972867685371478052) (lf 110510650499205)) (node (lf 1062944631225090188) (lf 711652309108768792) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827885064449117683724) (lf 16845438984) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911023) (lf 7969732104954111623176) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 774706001822973982) (lf 1062958370958917680) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 7895981168451274506268) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 747682760227078164) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693418338862825560) (lf 118756651761676) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 48929945346069) (lf 109956263641123) (lf 8707836088069808390212) (lf 48929945346069)) (node (lf 4094074925) (lf 864777995511398430) (lf 4094074925) (lf 4094074925)) (node (lf 15034196124) (lf 1130533259848810532) (lf 15034196124) (lf 15034196124)) (node (lf 3490079) (lf 1098959680724140052) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597587) (lf 3342701) (lf 108864805060676) (lf 1597587)) (node (lf 15503581351) (lf 95667175981102) (lf 15503581351) (lf 15503581351)) (node (lf 40136939708425) (lf 900818886621462580) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 138005084799056) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 24740957888523) (lf 783709902542848024) (lf 8560181053094384680996) (lf 24740957888523)) (node (lf 131403384938639) (lf 783709903146827800) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843418185) (lf 1044920334828765192) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192107241) (lf 1044909887320358920) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 46732801122323) (lf 963877533244899358) (lf 140753326932016) (lf 46732801122323)) (node (lf 1107989974287270038) (lf 8855247889082935050268) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 5973385241) (lf 1044920335768289302) (lf 5973385241) (lf 5973385241)) (node (lf 210014640521278) (lf 9002839847275296391180) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 119307280507017) (lf 117660831105100) (lf 9002983994349209714758) (lf 119307280507017)) (node (lf 4228243487) (lf 8265105202209998159902) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401457348696) (lf 1044926383417786406) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522869) (lf 129752439291926) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 14496235600) (lf 11074117765)) (node (lf 7046897701) (lf 1080969473349779520) (lf 7046897701) (lf 7046897701)) (node (lf 57730333745161) (lf 8265042170506912530496) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943819) (lf 140754334580840) (lf 16040943819) (lf 16040943819))) (node (node (lf 774698310208405636) (lf 963877532842246168) (lf 1062940778772693030) (lf 774698310208405636)) (node (lf 1466419) (lf 8855301930079440338968) (lf 1466419) (lf 1466419)) (node (lf 64327403610181) (lf 1130493675819008012) (lf 64327403610181) (lf 64327403610181)) (node (lf 2007157) (lf 9076680864566774104072) (lf 2007157) (lf 2007157))) (node (node (lf 6641530511650192507012) (lf 1080958479508570156) (lf 9002902921859335503928) (lf 6641530511650192507012)) (node (lf 12416622745) (lf 963856087936303132) (lf 12416622745) (lf 12416622745)) (node (lf 761931) (lf 1269840) (lf 761931) (lf 761931)) (node (lf 3318163) (lf 1153022669206519822) (lf 3318163) (lf 3318163))) (node (node (lf 1269907) (lf 1080981571400237142) (lf 1099008059235991632) (lf 1269907)) (node (lf 141300197728441) (lf 864785691555921964) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990885) (lf 118757658394672) (lf 1990885) (lf 1990885)) (node (lf 3162439) (lf 1153049058022850582) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10134560903) (lf 107212853870620) (lf 17181769832) (lf 10134560903)) (node (lf 1417261) (lf 5829873772398985314328) (lf 1417261) (lf 1417261)) (node (lf 1044953874296258696) (lf 1008916274136907848) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1080994218402152620) (lf 9002686722688942260232) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11745239183) (lf 900827138327379996) (lf 882806686598234160) (lf 11745239183)) (node (lf 93091568025198314593222676) (lf 6346391615862070296604) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103366625961301253300994070) (lf 1071941932861472780) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 974951) (lf 8560262102494514708488) (lf 974951) (lf 974951))) (node (node (lf 10671562903) (lf 1008905279020367907) (lf 8781713129760258621496) (lf 10671562903)) (node (lf 1564851) (lf 7084333437505344225310) (lf 1564851) (lf 1564851)) (node (lf 1728667) (lf 2097307) (lf 1728667) (lf 1728667)) (node (lf 3293461) (lf 134150351650836) (lf 3293461) (lf 3293461))) (node (node (lf 10551960982613777399822) (lf 783712106733486108) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 46734412161093) (lf 8855446056262632734764) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 1044936279022436408) (lf 7852630117) (lf 7852630117)) (node (lf 3375445) (lf 101166210285606) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 16509747248) (lf 1138821)) (node (lf 55528894341157) (lf 810742500590780460) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503794375) (lf 1080959575597350958) (lf 15503794375) (lf 15503794375)) (node (lf 7986798663) (lf 1130522267014070342) (lf 7986798663) (lf 7986798663))) (node (node (lf 900799099506311300) (lf 123154966773795) (lf 7305739405685070168100) (lf 900799099506311300)) (node (lf 1433647) (lf 8855148807692109463576) (lf 1433647) (lf 1433647)) (node (lf 16040681671) (lf 1130494775062216712) (lf 16040681671) (lf 16040681671)) (node (lf 62129856946257) (lf 6789149491433807593480) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5570453523) (lf 810734798842003486) (lf 129749620490288) (lf 5570453523)) (node (lf 16577405107) (lf 7084333436405832597532) (lf 16577405107) (lf 16577405107)) (node (lf 5973401685) (lf 828747553519894548) (lf 5973401685) (lf 5973401685)) (node (lf 1693417238545760312) (lf 134149814779916) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 31337759285257) (lf 109956800512067) (lf 9003056050843736145988) (lf 31337759285257)) (node (lf 499757) (lf 900806791993557022) (lf 499757) (lf 499757)) (node (lf 6510338079) (lf 140748495478820) (lf 6510338079) (lf 6510338079)) (node (lf 3457321) (lf 8707908119275567382548) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1409359877) (lf 3457393) (lf 129755526299716) (lf 1409359877)) (node (lf 2617548809) (lf 864790094165835828) (lf 2617548809) (lf 2617548809)) (node (lf 57730333745223) (lf 98961684267060) (lf 57730333745223) (lf 57730333745223)) (node (lf 860233) (lf 1130531064315183192) (lf 860233) (lf 860233))) (node (node (lf 42334217674757) (lf 864780748853870616) (lf 8560262117887677497380) (lf 42334217674757)) (node (lf 1071961176664260750) (lf 7084360455804573614104) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1513262256791060552) (lf 1130534357481406472) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1153054011731837160) (lf 140746615554056) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 29139004465157) (lf 783720904101576748) (lf 140753998102576) (lf 29139004465157)) (node (lf 1515577) (lf 7896071240443822080028) (lf 1515577) (lf 1515577)) (node (lf 5973286937) (lf 16845668388) (lf 5973286937) (lf 5973286937)) (node (lf 17248944352) (lf 8707836057283482812428) (lf 17248944352) (lf 17248944352))) (node (node (lf 119309428007061) (lf 123158389325900) (lf 9003074066341757288518) (lf 119309428007061)) (node (lf 12953575599) (lf 7084333445201925619756) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490649) (lf 1130534359494672422) (lf 141302345490649) (lf 141302345490649)) (node (lf 3375425) (lf 9002749780780306956310) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221798021) (lf 3539325) (lf 16375513168) (lf 13221798021)) (node (lf 7046832137) (lf 1008916277358231624) (lf 7046832137) (lf 7046832137)) (node (lf 128106595147973) (lf 1008911876090331200) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742797) (lf 140754334679156) (lf 7315742797) (lf 7315742797))) (node (node (lf 1171471) (lf 1080971123154092056) (lf 8560118003799113007142) (lf 1171471)) (node (lf 16308936883) (lf 8265042148516679974936) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632900) (lf 137998104920076) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958549) (lf 8560181037701221892104) (lf 958549) (lf 958549))) (node (node (lf 810733704834072708) (lf 864786796906020910) (lf 1062950674377605176) (lf 810733704834072708)) (node (lf 516157) (lf 8855401011470265925660) (lf 516157) (lf 516157)) (node (lf 12765570287955020955674) (lf 16846094424) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3482023) (lf 82473304375316) (lf 3482023) (lf 3482023))) (node (node (lf 10478164998020038606868) (lf 774702708455473176) (lf 8707908156658962727000) (lf 10478164998020038606868)) (node (lf 140750441922748) (lf 8855301941074556616748) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990887) (lf 129752774836272) (lf 1990887) (lf 1990887)) (node (lf 3293511) (lf 101166076067876) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208351879) (lf 95668451541038) (lf 17181802604) (lf 11208351879)) (node (lf 59926672416781) (lf 7084252369413516525592) (lf 59926672416781) (lf 59926672416781)) (node (lf 5167996939) (lf 123151745450060) (lf 5167996939) (lf 5167996939)) (node (lf 131957302001836) (lf 101164197019656) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 96217938911367) (lf 89620667334684) (lf 1071957873766367280) (lf 96217938911367)) (node (lf 103916265447589) (lf 7379409283991684235292) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881991) (lf 1130538755796418572) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577781975) (lf 8707908112678497615880) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429659287) (lf 900825483422752832) (lf 7969885260326791331908) (lf 14429659287)) (node (lf 1466539) (lf 7895990176750040891422) (lf 1466539) (lf 1466539)) (node (lf 1810525) (lf 90170355744804) (lf 1810525) (lf 1810525)) (node (lf 3408153) (lf 7969732111551181389844) (lf 3408153) (lf 3408153))) (node (node (lf 999886538786652302) (lf 85771571265564) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 97926090784102505085681668) (lf 7896017207143898185774) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778560549) (lf 891820488761327684) (lf 6778560549) (lf 6778560549)) (node (lf 3539285) (lf 118758396592166) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1138823) (lf 3195235) (lf 12348686392) (lf 1138823)) (node (lf 810742502000967812) (lf 94567664353324) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15503909063) (lf 8855401021365870575662) (lf 15503909063) (lf 15503909063)) (node (lf 15638257863) (lf 140754334302278) (lf 15638257863) (lf 15638257863))) (node (node (lf 1006739467) (lf 131951059927107) (lf 9002839860469435924516) (lf 1006739467)) (node (lf 61026184060967) (lf 774702703892070424) (lf 61026184060967) (lf 61026184060967)) (node (lf 16040648847) (lf 1130504670667014152) (lf 16040648847) (lf 16040648847)) (node (lf 62129856716849) (lf 8707610875103090622472) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013723795) (lf 900806791725080606) (lf 1062968266563715120) (lf 12013723795)) (node (lf 12416508055) (lf 8264925057125391384604) (lf 12416508055) (lf 12416508055)) (node (lf 5973401673) (lf 1098963531162615828) (lf 5973401673) (lf 5973401673)) (node (lf 208914994790492) (lf 7969732107153134878732) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 10330573011789929414664) (lf 1008916274136809539) (lf 1153055658179723332) (lf 10330573011789929414664)) (node (lf 12953559197) (lf 8855337962174994251806) (lf 12953559197) (lf 12953559197)) (node (lf 15101321431) (lf 1130504672680280102) (lf 15101321431) (lf 15101321431)) (node (lf 3359023) (lf 91269531746326) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630618117) (lf 3408249) (lf 17181474884) (lf 4630618117)) (node (lf 7046832167) (lf 963869285968166964) (lf 7046832167) (lf 7046832167)) (node (lf 57729796874309) (lf 963869282075836468) (lf 57729796874309) (lf 57729796874309)) (node (lf 131957033582820) (lf 1108004265991782488) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 95117487743115) (lf 900803493190197272) (lf 8781695104366632828964) (lf 95117487743115)) (node (lf 62125695688749) (lf 7896017195049270280216) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728595) (lf 140747891343368) (lf 1728595) (lf 1728595)) (node (lf 140753663525096) (lf 8560117987306438590472) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 83418980840614172431630340) (lf 864785697394393132) (lf 8560172056890246201400) (lf 83418980840614172431630340)) (node (lf 3825639449) (lf 900805693018800156) (lf 3825639449) (lf 3825639449)) (node (lf 123709622395033) (lf 2056240) (lf 123709622395033) (lf 123709622395033)) (node (lf 141303352131776) (lf 9529851918) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 972878684850667668) (lf 117658683621460) (lf 1098997064119550032) (lf 972878684850667668)) (node (lf 12819226783) (lf 7084360466799689891884) (lf 12819226783) (lf 12819226783)) (node (lf 140752589668572) (lf 101165472088112) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522881) (lf 1071939182068629526) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764803079) (lf 3441023) (lf 129756868477016) (lf 4764803079)) (node (lf 3154485291) (lf 123154966773836) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147913) (lf 1080969471202066496) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722466349) (lf 666607514862911496) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 87420906365067) (lf 774708756574732316) (lf 972868784883367974) (lf 87420906365067)) (node (lf 1482805) (lf 1008889885857775640) (lf 1482805) (lf 1482805)) (node (lf 102762974726246480931749908) (lf 891797947766325260) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443654372) (lf 1153030365385375752) (lf 16443654372) (lf 16443654372))) (node (node (lf 17044108140551) (lf 864790095440904244) (lf 8560262128882793775160) (lf 17044108140551)) (node (lf 516123) (lf 7084324430306089467934) (lf 516123) (lf 516123)) (node (lf 2056413) (lf 16846258284) (lf 2056413) (lf 2056413)) (node (lf 3211529) (lf 90169885884436) (lf 3211529) (lf 3211529))) (node (node (lf 846763051944411276) (lf 900803498022076440) (lf 9076897081329353392216) (lf 846763051944411276)) (node (lf 581699) (lf 8855337969871575646252) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 138005084799024) (lf 1925315) (lf 1925315)) (node (lf 3457357) (lf 118758262374436) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13356032135) (lf 105564056191040) (lf 17181868148) (lf 13356032135)) (node (lf 90673421238057828838834188) (lf 7895909108658213191704) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388921869) (lf 1080987063388209228) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449927727) (lf 118756383326216) (lf 7449927727) (lf 7449927727))) (node (node (lf 6420178585566483398790) (lf 963856087936163868) (lf 107757508788272) (lf 6420178585566483398790)) (node (lf 134702591025317) (lf 8264852999531353325596) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164807) (lf 828747553117241358) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986913337) (lf 82472767504396) (lf 7986913337) (lf 7986913337))) (node (node (lf 10671546503) (lf 107215269298240) (lf 1153030369411907652) (lf 10671546503)) (node (lf 2056363) (lf 7379508364282998194206) (lf 2056363) (lf 2056363)) (node (lf 6510321693) (lf 882795697320525860) (lf 6510321693) (lf 6510321693)) (node (lf 3391773) (lf 1044916484390125588) (lf 3391773) (lf 3391773))) (node (node (lf 303139) (lf 1080949682140479516) (lf 303139) (lf 303139)) (node (lf 125907571875973) (lf 864786791067549742) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241445) (lf 972885282054144068) (lf 15638241445) (lf 15638241445)) (node (lf 3490135) (lf 134151559610406) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204363) (lf 3342691) (lf 130854232637496) (lf 1204363)) (node (lf 8412526040113556504708) (lf 810743600102408238) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 864790090139303988) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 129752774836304) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 711652308504789016) (lf 7969876235535350530084) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 8855211858086892765208) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130856783528078) (lf 85221278613512) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129454063665) (lf 882780298319101960) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1220629) (lf 89620801552414) (lf 1071984262045827120) (lf 1220629)) (node (lf 12819161239) (lf 810733699934355484) (lf 12819161239) (lf 12819161239)) (node (lf 6510288981) (lf 738675561106538518) (lf 6510288981) (lf 6510288981)) (node (lf 1711431637323710524) (lf 1062926485121531916) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10330573028832560971784) (lf 1080973874818842696) (lf 1098987168514834502) (lf 10330573028832560971784)) (node (lf 1564735) (lf 1080950779504328734) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 91269867634726) (lf 14967038111) (lf 14967038111)) (node (lf 3309875) (lf 108861718052886) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10000343173) (lf 3187075) (lf 129755660517446) (lf 10000343173)) (node (lf 3825606693) (lf 105562780565568) (lf 3825606693) (lf 3825606693)) (node (lf 57729259970569) (lf 8855446060660679245876) (lf 57729259970569) (lf 57729259970569)) (node (lf 131957033566408) (lf 1071984265065775208) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 95118293082253) (lf 89620398899224) (lf 828753594659766310) (lf 95118293082253)) (node (lf 4362477613) (lf 864774696439644184) (lf 4362477613) (lf 4362477613)) (node (lf 14430134419) (lf 1130484879725854732) (lf 14430134419) (lf 14430134419)) (node (lf 16577896691) (lf 7969876220142187741192) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321931657349) (lf 94568939421740) (lf 891813886658396216) (lf 86321931657349)) (node (lf 532537) (lf 85767544733724) (lf 532537) (lf 532537)) (node (lf 1008925627905540248) (lf 16845930564) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3219847) (lf 135249460641806) (lf 3219847) (lf 3219847))) (node (node (lf 237595) (lf 123158389325908) (lf 1099005860212703312) (lf 237595)) (node (lf 1441187619047702576) (lf 7896017206044386557996) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 876647) (lf 108862053597232) (lf 876647) (lf 876647)) (node (lf 3227973) (lf 7969822184643240591382) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617434119) (lf 83572547936280) (lf 129757942218856) (lf 2617434119)) (node (lf 15772000427) (lf 131951059927124) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906121) (lf 109956800544840) (lf 128107668906121) (lf 128107668906121)) (node (lf 110016382146554406048989228) (lf 82472499068936) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 96216999387271) (lf 810733699330375708) (lf 8707908129171172032550) (lf 96216999387271)) (node (lf 64325255864341) (lf 1080947480969510936) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106488855) (lf 1130522263121756172) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443539636) (lf 1071931485487497224) (lf 16443539636) (lf 16443539636))) (node (node (lf 87421443301523) (lf 98966985932852) (lf 8707908139066776682552) (lf 87421443301523)) (node (lf 1548467) (lf 7895981169550786134046) (lf 1548467) (lf 1548467)) (node (lf 2056415) (lf 16846323828) (lf 2056415) (lf 2056415)) (node (lf 3244301) (lf 108861583835156) (lf 3244301) (lf 3244301))) (node (node (lf 8117414155484147122316) (lf 1008889889079164952) (lf 1153051262549065832) (lf 8117414155484147122316)) (node (lf 1630403) (lf 1080958476085723180) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 882806692436803640) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244369) (lf 134151425392676) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9740205143286557491204) (lf 109964250185800) (lf 8781397866791225835556) (lf 9740205143286557491204)) (node (lf 130304812884133) (lf 6420178589958019465240) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162573) (lf 698134917183275016) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194343) (lf 135249057988616) (lf 16175194343) (lf 16175194343))) (node (node (lf 79724123619464) (lf 1080953531236483100) (lf 1098986069003108400) (lf 79724123619464)) (node (lf 6936804533563976614036) (lf 7084324429206577840156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8191327264458147414166) (lf 140754333843470) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852597337) (lf 101164465455116) (lf 7852597337) (lf 7852597337))) (node (node (lf 7895918115861830975622) (lf 1008911876090257472) (lf 1098986069003206724) (lf 7895918115861830975622)) (node (lf 4362575925) (lf 8264952079822667284510) (lf 4362575925) (lf 4362575925)) (node (lf 761933) (lf 1130522264732368932) (lf 761933) (lf 761933)) (node (lf 3522845) (lf 9002839851673342902292) (lf 3522845) (lf 3522845))) (node (node (lf 1351843) (lf 864777999537930270) (lf 1351843) (lf 1351843)) (node (lf 1026930679425286276) (lf 8855301942174068244526) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443547845) (lf 1062957274601717828) (lf 16443547845) (lf 16443547845)) (node (lf 3473755) (lf 13153894448) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 90119) (lf 3408225) (lf 15838576688) (lf 90119)) (node (lf 3557138469) (lf 1008893187614048286) (lf 3557138469) (lf 3557138469)) (node (lf 12027736542807803314182) (lf 95663149383726) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274567) (lf 1130538759554515012) (lf 7047274567) (lf 7047274567))) (node (node (lf 110511187435657) (lf 117657408552995) (lf 1062939679261065252) (lf 110511187435657)) (node (lf 1062952877763674252) (lf 711652309645639704) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344827939109294114947084) (lf 738675560167014408) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080995317913796782) (lf 8707601867903835865096) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3422724115) (lf 878296495940796446) (lf 140750776483888) (lf 3422724115)) (node (lf 9002857885867424645268) (lf 8264916049926136627228) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777753) (lf 1130494775867523092) (lf 1777753) (lf 1777753)) (node (lf 1693418338862825528) (lf 127552744914956) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 31337759301641) (lf 109956263641155) (lf 9002983993249698086980) (lf 31337759301641)) (node (lf 4094074909) (lf 7896071241543333707806) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 1071946881670430756) (lf 1826911) (lf 1826911)) (node (lf 3522847) (lf 1107966880113098772) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7158066364012550996100) (lf 3162479) (lf 13153992772) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 963865987433283630) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852103) (lf 900818887158333492) (lf 48933703852103) (lf 48933703852103)) (node (lf 1908841) (lf 135250333057104) (lf 1908841) (lf 1908841))) (node (node (lf 42333143932939) (lf 810731499300347928) (lf 9002902910864219226148) (lf 42333143932939)) (node (lf 855780147877691534) (lf 7895990173451506008088) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62128917192781) (lf 1130531058946473992) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363565) (lf 1062924286098276360) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 29139004497941) (lf 1008893184392585246) (lf 1099009158747635760) (lf 29139004497941)) (node (lf 1107986675349635222) (lf 7379562406379015110684) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 6510288969) (lf 1107970730551590934) (lf 6510288969) (lf 6510288969)) (node (lf 210014103650366) (lf 7969876222341210996748) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 119309428007063) (lf 123151745384483) (lf 8707908146763358076998) (lf 119309428007063)) (node (lf 516143) (lf 8855401012569777553438) (lf 516143) (lf 516143)) (node (lf 1585320401457348688) (lf 1130531060959739942) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3359035) (lf 134150485868566) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221601413) (lf 3441021) (lf 15570108496) (lf 13221601413)) (node (lf 7046733833) (lf 109960827076680) (lf 7046733833) (lf 7046733833)) (node (lf 99135754527527676485877828) (lf 8855337980866691924032) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9224444023324234301610) (lf 1130537662727225452) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 774704907479523466) (lf 1008889885857701912) (lf 1098969576328527910) (lf 774704907479523466)) (node (lf 11289920812058490978322) (lf 900803493458673688) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 48933972254741) (lf 747682759690207244) (lf 48933972254741) (lf 48933972254741)) (node (lf 958579) (lf 1153029265873731592) (lf 958579) (lf 958579))) (node (node (lf 702645114753925252) (lf 1080958476085649452) (lf 1153030368606601272) (lf 702645114753925252)) (node (lf 12953526425) (lf 1008892084881096732) (lf 12953526425) (lf 12953526425)) (node (lf 778323) (lf 2056272) (lf 778323) (lf 778323)) (node (lf 3350935) (lf 140747018469390) (lf 3350935) (lf 3350935))) (node (node (lf 1269899) (lf 1080987063388209187) (lf 140753326932048) (lf 1269899)) (node (lf 106115624304824) (lf 864785692092792876) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876163) (lf 138003205521456) (lf 1876163) (lf 1876163)) (node (lf 3211591) (lf 1153055655092715542) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208302727) (lf 86871082819614) (lf 130857722298476) (lf 11208302727)) (node (lf 59926403964941) (lf 6346382606463792283672) (lf 59926403964941) (lf 59926403964941)) (node (lf 1044953874296242312) (lf 8855401035659521736776) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1080994218402152620) (lf 90169080578056) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 96217938911371) (lf 89620667269148) (lf 101160438923312) (lf 96217938911371)) (node (lf 101716973740197) (lf 6420178592157042720796) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151126) (lf 1098963530625744908) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974935) (lf 8707836055084459556872) (lf 974935) (lf 974935))) (node (node (lf 118208171548823) (lf 1008905279020490804) (lf 9003074058645175894072) (lf 118208171548823)) (node (lf 1564843) (lf 7379481342685233922078) (lf 1564843) (lf 1564843)) (node (lf 2056395) (lf 2097403) (lf 2056395) (lf 2056395)) (node (lf 3162391) (lf 135249863294996) (lf 3162391) (lf 3162391))) (node (node (lf 86441664369572064459407374) (lf 810733704497758236) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 55531042086981) (lf 7084360467899201519662) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693637) (lf 1130531062167699512) (lf 7315693637) (lf 7315693637)) (node (lf 3391829) (lf 107763280150566) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 2097200) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 864785696119324716) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13490512007) (lf 1008901980485746734) (lf 13490512007) (lf 13490512007)) (node (lf 6912794663) (lf 1044943975603830854) (lf 6912794663) (lf 6912794663))) (node (node (lf 900803497552822404) (lf 123154966773827) (lf 7969822192339821985828) (lf 900803497552822404)) (node (lf 26941189349415) (lf 6420241640352802766872) (lf 26941189349415) (lf 26941189349415)) (node (lf 13624729743) (lf 85221278351368) (lf 13624729743) (lf 13624729743)) (node (lf 62129856946225) (lf 7231871349203642138632) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10134659219) (lf 864780749256523806) (lf 130849266335792) (lf 10134659219)) (node (lf 12819308711) (lf 7379481341585722294300) (lf 12819308711) (lf 12819308711)) (node (lf 48934106603545) (lf 85222083919892) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056435) (lf 135249326424076) (lf 2056435) (lf 2056435))) (node (node (lf 48929945329673) (lf 109964249694280) (lf 9076843027138708570180) (lf 48929945329673)) (node (lf 499741) (lf 900806792530427934) (lf 499741) (lf 499741)) (node (lf 778327) (lf 91269867372582) (lf 778327) (lf 778327)) (node (lf 3244331) (lf 1153049057888632852) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 130855037943876) (lf 4630585349)) (node (lf 7046750245) (lf 900818891184865332) (lf 7046750245) (lf 7046750245)) (node (lf 48933166964745) (lf 963869282075770932) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789404873) (lf 1130533263338471512) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 42334217805837) (lf 864774695835664408) (lf 8707836070477622345764) (lf 42334217805837)) (node (lf 1071961176664227982) (lf 7379508360984463310872) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1513271052884082760) (lf 1130537656016338952) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 132507124990184) (lf 7231952413996934955016) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 46731190509573) (lf 878297596391964716) (lf 7305793459875714990136) (lf 46731190509573)) (node (lf 4362543157) (lf 8265006121918684200988) (lf 4362543157) (lf 4362543157)) (node (lf 123709622509769) (lf 11141341222) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248944320) (lf 9003074034455920082956) (lf 17248944320) (lf 17248944320))) (node (node (lf 119309428007049) (lf 131948912148547) (lf 1153055658313941062) (lf 119309428007049)) (node (lf 12953575583) (lf 783720898263105580) (lf 12953575583) (lf 12953575583)) (node (lf 141302345474265) (lf 1098969578946330662) (lf 141302345474265) (lf 141302345474265)) (node (lf 3408193) (lf 747680004737122326) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1105927) (lf 3359103) (lf 16509747280) (lf 1105927)) (node (lf 7046897673) (lf 1080973871396290632) (lf 7046897673) (lf 7046897673)) (node (lf 110514274869385) (lf 1080969471202000960) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742765) (lf 7969624018563054534664) (lf 7315742765) (lf 7315742765))) (node (node (lf 25840603750411) (lf 734173611149213724) (lf 8707691956389057855526) (lf 25840603750411)) (node (lf 1466515) (lf 8855337958876459368472) (lf 1466515) (lf 1466515)) (node (lf 102762089264516544363790356) (lf 828747552983023628) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 958517) (lf 8707754990291166740488) (lf 958517) (lf 958517))) (node (node (lf 810733705035423876) (lf 864786790463569966) (lf 1098979471933440056) (lf 810733705035423876)) (node (lf 499755) (lf 8855446047466539712540) (lf 499755) (lf 499755)) (node (lf 1827037) (lf 15570526312) (lf 1827037) (lf 1827037)) (node (lf 3514795) (lf 6789077440436839301140) (lf 3514795) (lf 3514795))) (node (node (lf 10478164998020038606860) (lf 783709907710230552) (lf 9003056061838852423768) (lf 10478164998020038606860)) (node (lf 140750441922744) (lf 900814488574951468) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892547) (lf 138004547862576) (lf 1892547) (lf 1892547)) (node (lf 3342663) (lf 107763145932836) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355835527) (lf 107214061830190) (lf 135255903092846) (lf 13355835527)) (node (lf 59926403915789) (lf 7379400274593406222360) (lf 59926403915789) (lf 59926403915789)) (node (lf 1925323) (lf 131948912214092) (lf 1925323) (lf 1925323)) (node (lf 1957999) (lf 107761266884616) (lf 1957999) (lf 1957999))) (node (node (lf 10671480967) (lf 85767544659996) (lf 1098979471933243440) (lf 10671480967)) (node (lf 103916265447573) (lf 711654508132024348) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415303) (lf 140747891376140) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805928259798) (lf 9076842994153359736840) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10671546515) (lf 900827140743299136) (lf 8707755023276515573828) (lf 10671546515)) (node (lf 1466523) (lf 8264925058224903012382) (lf 1466523) (lf 1466523)) (node (lf 6510321749) (lf 137999715532836) (lf 6510321749) (lf 6510321749)) (node (lf 3424537) (lf 747678907372978196) (lf 3424537) (lf 3424537))) (node (node (lf 999903581552459926) (lf 85771571331100) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 97926681079912863791333380) (lf 8264952088618760306734) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 1130512371275055172) (lf 15906709733) (lf 15906709733)) (node (lf 3359063) (lf 127554489745446) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204359) (lf 3228003) (lf 118759604551736) (lf 1204359)) (node (lf 1026919682631049378) (lf 963864887921655852) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14430036103) (lf 8855446057362144362542) (lf 14430036103) (lf 14430036103)) (node (lf 15638257831) (lf 138003205521488) (lf 15638257831) (lf 15638257831))) (node (node (lf 9597722763) (lf 131954482741360) (lf 9076626836764408348708) (lf 9597722763)) (node (lf 61026184060943) (lf 774702704428941336) (lf 61026184060943) (lf 61026184060943)) (node (lf 130856783528134) (lf 882790748243132424) (lf 130856783528134) (lf 130856783528134)) (node (lf 62129722695761) (lf 9002758780282980319240) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161207443) (lf 900827138461597726) (lf 1108004263508508720) (lf 14161207443)) (node (lf 16577405095) (lf 8855220867485170778140) (lf 16577405095) (lf 16577405095)) (node (lf 48934106505241) (lf 1130537656821645332) (lf 48934106505241) (lf 48934106505241)) (node (lf 208914994790460) (lf 828739301008605196) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 10330573028832560988180) (lf 1008916280780783688) (lf 972886377069412422) (lf 10330573028832560988180)) (node (lf 12685058221) (lf 86867056361502) (lf 12685058221) (lf 12685058221)) (node (lf 1843423) (lf 882796796832153638) (lf 1843423) (lf 1843423)) (node (lf 3457327) (lf 10066722838) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630683653) (lf 3424633) (lf 13288210502) (lf 4630683653)) (node (lf 3825524745) (lf 1008905282241953844) (lf 3825524745) (lf 3825524745)) (node (lf 44535120437257) (lf 1008905279020630068) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992019110461640) (lf 1130538760896692312) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 95118293049483) (lf 900827138058944536) (lf 9003056033251550101540) (lf 95118293049483)) (node (lf 4362477615) (lf 8264952076524132401176) (lf 4362477615) (lf 4362477615)) (node (lf 5839167571) (lf 140754333794312) (lf 5839167571) (lf 5839167571)) (node (lf 7986913395) (lf 8707691939896383438856) (lf 7986913395) (lf 7986913395))) (node (node (lf 86321931657363) (lf 94568939356204) (lf 8707746009480191049784) (lf 86321931657363)) (node (lf 466997) (lf 7896107269240841109532) (lf 466997) (lf 466997)) (node (lf 123159866687688) (lf 12349300792) (lf 123159866687688) (lf 123159866687688)) (node (lf 141303352131776) (lf 107761669537806) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 7969822186296669536392) (lf 117653516222531) (lf 140751984590928) (lf 7969822186296669536392)) (node (lf 1581121) (lf 7379508371979579588652) (lf 1581121) (lf 1581121)) (node (lf 140752589668568) (lf 138001057775664) (lf 140752589668568) (lf 140752589668568)) (node (lf 3547567) (lf 1098960780235505686) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543626759) (lf 3473791) (lf 134154915053656) (lf 1543626759)) (node (lf 90068884478223274941366282) (lf 131951059927116) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107668906181) (lf 8265105220901695832128) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693645) (lf 6789068426640514777096) (lf 7315693645) (lf 7315693645))) (node (node (lf 96216999387275) (lf 783715955829489692) (lf 1062940778772955174) (lf 96216999387275)) (node (lf 31339638579221) (lf 1080947480969445400) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400518164) (lf 85221547048972) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 134706416615604) (lf 972852292208951304) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 47830836387863) (lf 864790088998453300) (lf 9002983986652628320312) (lf 47830836387863)) (node (lf 417835) (lf 7379472335485979164702) (lf 417835) (lf 417835)) (node (lf 1810587) (lf 15973179502) (lf 1810587) (lf 1810587)) (node (lf 3227913) (lf 9932505108) (lf 3227913) (lf 3227913))) (node (node (lf 990878240020267148) (lf 83572548010008) (lf 1153055659521900632) (lf 990878240020267148)) (node (lf 614467) (lf 94563637755948) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 138005219033136) (lf 1925283) (lf 1925283)) (node (lf 3490125) (lf 127554355527716) (lf 3490125) (lf 3490125)))) (node (node (node (lf 7305658333200028598407) (lf 105562780491840) (lf 6789149506826970382372) (lf 7305658333200028598407)) (node (lf 95119232770189) (lf 8264843990133075312664) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551710733) (lf 1008923970718318676) (lf 59928551710733) (lf 59928551710733)) (node (lf 13503521126143666995246) (lf 127552476479496) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 79724190736521) (lf 1008895937198424092) (lf 972885277557686320) (lf 79724190736521)) (node (lf 134702591025301) (lf 8855148809891132719132) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804653068487) (lf 882790748645785614) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986815065) (lf 90169349013516) (lf 7986815065) (lf 7986815065))) (node (node (lf 118208171532423) (lf 963875879145439267) (lf 972885277557784644) (lf 118208171532423)) (node (lf 2056347) (lf 810734799445983262) (lf 2056347) (lf 2056347)) (node (lf 6241820749) (lf 1130511269615927332) (lf 6241820749) (lf 6241820749)) (node (lf 3440925) (lf 1062930883168043028) (lf 3440925) (lf 3440925))) (node (node (lf 319523) (lf 774706006990356510) (lf 319523) (lf 319523)) (node (lf 125357748953282) (lf 864786791604420654) (lf 125357748953282) (lf 125357748953282)) (node (lf 16443613413) (lf 1130522266879852612) (lf 16443613413) (lf 16443613413)) (node (lf 3359067) (lf 135251071254566) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335435) (lf 3178861) (lf 134152767569976) (lf 1335435)) (node (lf 1368103) (lf 864786795630952494) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 7896071253637961613364) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 138004547862608) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624270987) (lf 878288798956634136) (lf 8560172045895129923620) (lf 13624270987)) (node (lf 96218744414351) (lf 6641611576436974796824) (lf 96218744414351) (lf 96218744414351)) (node (lf 130856783495310) (lf 137997836746760) (lf 130856783495310) (lf 130856783495310)) (node (lf 13577312605488510992464) (lf 891787497708060680) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 15944596496403) (lf 86867056287774) (lf 1099005860212703280) (lf 15944596496403)) (node (lf 16577257623) (lf 810733700471226396) (lf 16577257623) (lf 16577257623)) (node (lf 53332287332377) (lf 747682760361295894) (lf 53332287332377) (lf 53332287332377)) (node (lf 7986864191) (lf 7231952416195958210572) (lf 7986864191) (lf 7986864191))) (node (node (lf 84122774184073) (lf 10939433036) (lf 1107994367903793222) (lf 84122774184073)) (node (lf 4362592303) (lf 963857187447930910) (lf 4362592303) (lf 4362592303)) (node (lf 1826975) (lf 137999850012710) (lf 1826975) (lf 1826975)) (node (lf 3326259) (lf 10066984982) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 134153707094086) (lf 11074084997)) (node (lf 3288637449) (lf 105562780631104) (lf 3288637449) (lf 3288637449)) (node (lf 57730333810761) (lf 900825483691229248) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449976939) (lf 1130534363923857512) (lf 7449976939) (lf 7449976939))) (node (node (lf 95118293049477) (lf 83568521404440) (lf 882796790993518630) (lf 95118293049477)) (node (lf 7583703085) (lf 864774696976515096) (lf 7583703085) (lf 7583703085)) (node (lf 16309182611) (lf 698140415009931276) (lf 16309182611) (lf 16309182611)) (node (lf 16443662547) (lf 8560172030501967134728) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516339658901) (lf 963864884028997667) (lf 7969885253729721565240) (lf 99516339658901)) (node (lf 4362543129) (lf 963856087936237596) (lf 4362543129) (lf 4362543129)) (node (lf 123159866572952) (lf 13288128539) (lf 123159866572952) (lf 123159866572952)) (node (lf 3227907) (lf 1062927584633159694) (lf 3227907) (lf 3227907))) (node (node (lf 253979) (lf 131948912214083) (lf 1108013059601662032) (lf 253979)) (node (lf 1441187619047669808) (lf 8264952087519248678956) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 106994141370981130044981282) (lf 138001997414448) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260741) (lf 972859988790345750) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764917767) (lf 107212585435160) (lf 130857453863016) (lf 4764917767)) (node (lf 11745452171) (lf 1008923973939626070) (lf 11745452171) (lf 11745452171)) (node (lf 1044953874296258756) (lf 1008916274136842312) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132507057873069) (lf 6789077433839769534472) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9731956871) (lf 864780749122306076) (lf 9003056034351061729318) (lf 9731956871)) (node (lf 64324987297813) (lf 8265105198911463276568) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254295) (lf 1044920335097200652) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023543) (lf 1098953083654373384) (lf 2023543) (lf 2023543))) (node (node (lf 10268893331) (lf 98961684193332) (lf 9003056044246666379320) (lf 10268893331)) (node (lf 1548459) (lf 8264916051025648255006) (lf 1548459) (lf 1548459)) (node (lf 1826971) (lf 16510050422) (lf 1826971) (lf 1826971)) (node (lf 3162383) (lf 9932767252) (lf 3162383) (lf 3162383))) (node (node (lf 1302559) (lf 1080947483117223960) (lf 9076897090125446414440) (lf 1302559)) (node (lf 1663171) (lf 1080958476085788716) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 1130511270958104632) (lf 1876069) (lf 1876069)) (node (lf 3227987) (lf 135250937036836) (lf 3227987) (lf 3227987)))) (node (node (node (lf 84122371432583) (lf 10939924556) (lf 9002758795676143108132) (lf 84122371432583)) (node (lf 130303739076749) (lf 6641539518842936737816) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 698139315229851656) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192058031) (lf 17180983304) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9731948684) (lf 1080949679992627228) (lf 140750642249776) (lf 9731948684)) (node (lf 9002857885867424759972) (lf 7379472334386467536924) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571222) (lf 9932333076) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852597305) (lf 107761535320076) (lf 7852597305) (lf 7852597305))) (node (node (lf 1253401) (lf 1008913531800387648) (lf 1107993268392165444) (lf 1253401)) (node (lf 4362575917) (lf 8855247890182446678046) (lf 4362575917) (lf 4362575917)) (node (lf 6241755165) (lf 1044925283906158628) (lf 6241755165) (lf 6241755165)) (node (lf 3359007) (lf 9002893894868871446548) (lf 3359007) (lf 3359007))) (node (node (lf 1368227) (lf 900806796556959774) (lf 1368227) (lf 1368227)) (node (lf 125357547602052) (lf 900815588086579246) (lf 125357547602052) (lf 125357547602052)) (node (lf 16443547813) (lf 1130533261996294212) (lf 16443547813) (lf 16443547813)) (node (lf 3490139) (lf 13288128560) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p35484 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cce31a85dd04c219ec156533187560c841ae83c6a65f185c22d93208ecf00dc263810507e2056c3dc883d0ecd0fee1ed804707f50bbe177834a85d30bbc1748378a65b18fc32e52f98c2a0f7422892f8a6570c2c1bc531d8be64c72994c4f50ad549b61ee861308a249b2993c63f0d1e182c33b53258c16101a40ac83f102a16fa991c615089a4c862f98638a63f0074064531d889a18ca98dc0a302054c4e1ed9312a6334c34331531781ca0402955c49502011eee95587baa62b074c0a653138096115c1fe531187aa183426d8408a61f49343e3530d8ba61b5294dc3d30bd613141f8450387ba113c94d45018a021564281530b8d7a17f42ee530387a6017c21184e126024c0c0ad53098a7e102c29c530781b203fa982c5fd253947ee1ed91faa6071dac3e553018c1a138420452ff834a0d96032808e8653187c034841a864f0c9c1b28328a5fb00ec07b92cea5f717c431c476190621d8297cc4f108354bde005817c8ed720ac3b5430788ba0242181c30706ba0c0a97ac1bf0b160ea439291ef03c54bce2cd840b09f54bc62ca85b2a5df165c2da52ed8076022400a80c4a5d74bac7ac818f202d4bae0c681931ec14ba619786d8a5cf4b9c9748fd704864062974c247049e3f32973ce771cda091473352e583fa011410a46dd8742163493b46d986820cf4556466d8cda3d8480b81831f4119b63368f5903163d32336c191030a3e62334c6dd0b8a1b622e1c66d0b8619a2971c8490f2720bc3c9409f893e125c04f80f4a5c3180410e52df81d2009a96ec3b106414b6e087817ca5b3170c34352d78aba126296ac51d14e54b4e087814aa5a3025c07a52cf812e0312887d10d221e1a2c885525f87b6497a966c3ad24ad16e62a785b8a597165c2d985b98aa6125a1ffc3db07fd16de2dc854f0b6d4b262c1927ea58f0f6c2fe83fe83e30ed40f852c5863213f20edc1c103b54b0e2cc85b2a583025c06152bf8402096c01352bd875a0f1a95dc0df0201475600c85dca2d3183c203c3d5080d0fde1ed83f6a2b345a437f86fd22b145a68b4870323a94ae61ea806108114ade1ed804107fd4ad61648378a4eb069493a51558dea1bcc8aa52b383fe18742ee52b18b2e1262957c61d00ce089a956c6cf0d9a28ca955c83f0ea94aa694687d88f8b1f1441e8752909f213c42887e4a54f1bc46eb52a584b20a9a951c1310d9a345a950c4cd253f211c3f4c8390fd14a761ed8459253701041fe5299a09e1bc482652978bba1c3c360856aa52b184431a4843873e0ee23a4c8430e92201c2d2529387020eea948c847106f1c243a5c74b106d4a3e2b9871487df0f4c1f7440387aa100a946c83d0f894a2e945928d1fde08a47eb528d848208d47e4528b9f9640141178fe2a513018c0348498a50f0e2438b52858c2218ca93ec70f24f94a0e6af8d4b0dee353a940c3d30bc610d41f7527f8b2e16ca93ec6bf0ad5027612c809d01e9032e0878146818f031c00680caa3fb0ecc8fe5277a4ee1692933c39f24cd49ee3738720a4f30e3432d871aa4ef0ef4245c80d101e1eca0f7c1c303dd121624285450915146e2b7851b0b450f4627392450f05053e0de85a5099207320a4c149001e053a1e7c1fd007e17fc17a821a81270f441ad83ce8123024c0058090a4eb0194048473d80960fe239dc0090e7a1cea939c5a724e31c9c937d1ed10091dbe41c876e8ecb17cc1fb47458e8a1d92936c4ef083549ae1688378a4d30b24191526787060ef2932c01d02f9498e1ed81fd009a009a930c5f907ed497e2fc83fe904f20f441352598c0201341fd47c190061f023c4c11106f11d1e3a387888143071c05047518f0e169c3a888108eff49643bf525d8cde0ab23a7c5830e9d496e07982aca4b32144402525784b20ab292ad2490b4d07c62cf81c301e607c2929c395079949463de875d90621d72921c1c124851efe3df876390561d8a927c6bd0da91e963a887a4a49b20fc3dd47ef90a21fba925c775100d49268fa8806a48f1fbc42888408feb203c3fa52458e961fca921c39503b549061c99224a47f0e8c1d38bf2a47b1b3c1c48718a4771e8c41c8846a4730964154463d8c7a1bf437f90168c7b406438090528c7718ec2e0863ca46f407c82b870320c148d616282e0a4670f04425482d81461924912474d8e9a20b2908c38b242148c68f68840a45f214c916d1f5243d48ae1c983c6a43f0e1c90f5229869247a2913c20104060de2912c259050d488e37a86f3202d488637986f120a5487e2c086cf0e31487690383baa4371ebc3bac8450ee9486690383b88f4321143d0521787be0f842b552158a1a12dc26852138ca609ca908c5810ca61c6a907c2c9241b09641cb8378a41706f42c081cca4130ccc36783b90e2e481e8fa87aea40b0e6409f81d8a4070e5c143520183b6075c1cc814aa3ff160438c51fd838605940f751fb8bfa0ff2409c85b07721ed63a887b48e731ce440985be8f2f20bc3cb479590a21e528fcc10f004d47de0e181f0a3eb211442151f38f5a47c6428877ea3df21643c2c80f0f0947b6428884ea3d7028c14351e987220f1a8f3c397050547961de877b909e21443d6474f8736076a1e0c74f0ef507660e081d8877f0f041a683bea3c706f42ba8381039916ae0df858d0742078a2d4c5ab0a8216a2323c64706e615aa8f0c46f092d) (ReplayFast.packedGroup 6 0x4e9601d80fea6cb00d49b253918d7a18623b0cf331f924e443b093a1a2d21f3c3c5860f00b64e829d1c5eb07e14e860fb82931f954e46945920f1fa11cfe39f80d2a6071a0424d50b58ab616d27b6c6130c7120be41781af216a4e4401d93a1274601fc9818f6ca74706bc9cc8f6ca74306bc98550b18d02089a633c39503b1292e1d781ea905f319c85a8761105e292c03f90b12607185c1139397093542c64178761216a319c7b681a91fa23e4c7ea84dd0936184463192fb1eaa13247ee4f6d9f923f341188fca98cf3ccc945882f0ec242d49c8930b062e06a401d817f09364abc34083471f26015c1fc8fd118ce3db485690b126064272985cfcd1fae092c7e550b580d20ca440d90b5035e4c2c7e6539f893a4e7604d80c2a7370b2c08d50b580d2206c19490b4a72f1a0431d47619fa64e5c3b0539980ce02329cbd39100760fe29cac2cf02354e4e2658c5ca7233bdc7e993010ec23f3c23d80ff148d1d863b08fd1083e3f3a3b0c06910363f3c21a8fd68e7f1d8439f538fa61e10229c6c55b0b653dae3ee87bc98cf13742028c4318ce1f2c161876b26a63daa9c5c0950e75292e525936b9fa23f5426e8f92a65b3f247e682391fad4c0602083f8a4f73f5c3818fcca41f01a440d509f80824e22848cd791af615aa847c47b07dd16ee2dd83ee905f20bc847483180ca20aa417c83100ca20bc40d909124f520c6032882f103649ec020800f1fa620c40d2817d0766483c8fb482f905e423e032927b001e20aa417d08f1fa649ec0078041105e42460d28083149620645268a490a123f52847d27b001e01944158821034606949809090905f019484f932d103a20ac0d181a5211e20bc856532da65a429421a909aa13f10fc219909ea4f749ec032936aa71317cc1fe53878a2214ac56553858c36106a9c1c6070d3a101c9c0d2a909654dae04781a31f9942d67eb8fd50dee3f7a84bc69d0d2a42d2848d08f212e1bdc848536588f64a02996c429083e427a93dc0651fa6023c97f819f2602206c24d927b0c224cb431b86a91fc14cb67aa8fd5065a17cc2f88fcf06063f7426382dd184d4c2e7eb86f91fbd4c067ea87031fad4ba62ac8561093149ee7ea84271fa148de900863aa42702cc01352018e56024a8aac3b310a316648fb48458b06075a41fc6a90c7520f693f859726e920e630e8226906320c4851841f213920c62198427213520be11c90788ec71d8c004482b82fa0ecc2cf91f6903b188c20d481b8c2a106a40cd27f0b2e4daa3b3c1850ecd053e2ba814e902f0704900480f83864d92323c7110c8d20361c692128c7b18f491b48038d1e4cb2400c3db26151ffe1ea93008ffb0edc97447b78de245521f9c58f24f507360de81cc83cb06fc0f2420f83ea083a0e7c1bd039d07460de81d0839706f40e543eb87a60faa1f6c3d307d908861e983f283cf06fc0f341e3837e078a0f0c1bf03c107de0fb822088130f5420447878f6e1e1a3bec7b70ef91ea640787a88faf203c40647ab901e1f5a3b8c80f0ee11e3e3d5878e8eb31eac3ac474390061d0a3e6c8030f991f5641787d48fa720bc3e9478d905e1e323d1c8390f451e7e422879e86b321141ac47df90a21f7a3cdc82b0f351d06415874084af20c412b47dd90621f723adc83f0eb51e6641e87988b7f20742df47fb903616fa3fcc8190b7d1fde40b85be8a9b20042a647e38ff615323f0c7fd0a991f7e3fb854c8f531ffc2a6479f8ff2153225cc7e309711e763ef84b88f371f8425c43598f520d62163c79d058d1e663cc82c68f1f1e7c16347418f360b1a12bc78f04ad00263a080088e7f1cfc00447438e860022992c05b26494dfe2c192c2a6fb06bc183432987ba0ca2970c1fd25c14abe0ff92aea2d301848b4473d87b61cf29bdc3ad245549861ed92608ecb0f6c3b2474f83821d3a08dc1c502351b0e38786c284c70804131422783fe089a0eac1c103a9075e0e081d683bb07040ee421d83fa087210dc1fd0435085e0fe8216843307f410c43f987b60fe220dc3dd083513061f084c0842b07f410a41ed838607b20f9c1c303e507ae0e181eaa3ff0e3c8ff48218c3e208292cc3db24b14de601385cf044d4dde0ae8026851703540134285850a0d7c14553758aa612729b9c6810d5d4dc607280fea6df114c1ee84ef06514db62a7936b8aa61262907c5990a790a8e1d8920e854307fc95782a105460c22177c3c505dd1e2e3d5878a86130c241bc46198c321bba9b4c04108b24bfa9b3c64123c14c0e0829302a4e7162c9395365876607aa9b1c5610a094d86278853a8fcf21143f3535f822615aa1f8c3d307e14d762fb924ea6b7181c203535981d6009a9abc4e30fe715343f988390ff54d4e082818502b54ca60d4935289ef13dc99452f980e64be2249c4930ad520861ee807309f2106a24fc83f1041126e24d855b093d1d7e41e875e905320c4414532d84da179c23f932ca6ab06ac9a9c03d011d4c4e2f99312a6a3039404847a790a21e9c1ac534f82fe14ea98ec61526394d361cb83048b63165c2d8534b8d7a1bba333c5ef0c821a94333534985ba132c09a45bb8b76101a202c3d508094d1e0d59345807a022a9a1c45d0a754d060cf808ea67f00f4044533d8be21aa494a533b898e29221fec3db07f94ce620380d30ec21f2299bc6130c694cd62b0855b09f5)) (q (ReplayFast.packedGroup 6 0x17ec10c47958b02194c3ca871aa9070474a4154d9875a48a2a1fc38b287e1b4c3be884d29b153d62be871aa9e7147456454f187225112a77c6e729db4a448ff525d819a4972a72c0a329c953ae91d82e0a9d3160c97741d1a9b248cc0e854e7857e081c138835705c1539608e81d4a9c719bc07282ac8f2b095442088490f2a1e4c3a6829d04e208bc35054e18d9e4a1aa6fc56f0a3a168aa6ec51d09a1536e12a82b504e5536632d857d0e39535e2be9278a9ab1a04072849ca9a712dc28684e6a9a316542da47a58f4a20eaa67c7e909a152e623894b8a5bb088c96e54cd8cc2197c2ee549d8b1e5272a65c6e729930e8c3924843865e210a799c3ab1e65531e07282a6a98b2134a2854c38cde189c35654c18c561a8aa5fc39b017a075409b813d00fe4afca4a484f896e143437384d1109e1c92a1cc59107521b9ca1c9450a97702eca5d54bd8ce21c9aa5dc0b5004d52e606c80a0a96f0b2418054b58e5e16daa59c7df0fd252c623984cca9431b7ca5054af8f52212aa56d2190e3150d62bc8709286a1c62a55c3b92953481c38d54a78f561202a52c5830e9e076402180b7026e009aa48c3892921528e2c181d8a9370e6ca4d54a182da13fa06ec22301ba0a9a3f6c77d0fd9527e3da883aa93b1b9c392549b8b0650b2a4cc51d1669525605e9494a92f210491e549583aa0a1c140813d292717ec10d549185c61e8ca47c8470e3152361c785810c921c6aa45c393288952263688708a90f48f458d5485882a1772a41c6c50601520605e81d4a8ff154493f547d8a6249fa383c62b0e0d51ee0368026a84f1714a1354798d9a1b3c6135477a3fe1b34564546f8b0651baa3ac84b0fae168aa39c579247951c68fa86cd0e2951be39592eea8db16648fe546ba5c609c2a34c3a707522d9aa1dc3b52875519e28885a8a8cb0ea43929463a3de0792a30d1ed0e49517e09381cca8bb47d491e545b8a8e1332a2cc30528af0db4141545586ce0a0aa29c5790d9a1c62a28c6cd23fd513e9188718a89b1c24a25c74b10a951263d48858a88f1fa42665445875a0f32a21c3ad055951062c18c6685b30b6413a47e18fc21202a1fc3850aee02bca1ec13103a150ee0708850a87348c4392543781c20ab2a1ac74b108d50ce01f808e8feb1fd442c47ab8f56212aa18c5ff042d50be423874b0e1950b605e81daa8571dd43b6542984ba198aa13c5d30cc550961d59423868647a2a10c0490429507e0a8941d8dbe0c92a0dc5f5042d50662c19242a82f085c10a85c10016089aa0ac58303b5504e0cf92daa82317d4a07c03f0431483e22a920ea3f301ac8fc540d8fbe1f9426a540b808a040a9d1c4cb27453f6e0368fdaa813010c98a814d244e484aa03c04504314fc602493f0a80b16748fb54038bea4a5298ac04326295006151822685f701242ff82fb04354ffe527840b14c14ff602383f8a7f718049fcc04d07fd4fde1d59228a7eb098c1bc44ed89da13ac2b553f384ee0de29dac04d276947ee02591fa8fc31f543f04493891e124a3abc7dd0ead4fc62fa93ef85e6086a9f6c5ed07dd423e2f6908ea7d70b2419253e9808e4e229f3c615089a4bea9f2c61527c7114431c53e18c46089a9efc60b00aa00ac3e28406a7bb107431c47c58f8a01f29dec2ed27794f6e22e803f25fd4f663f487e2a7af17fc10d53d585920ec419253d38a9e13fa9e8c39724494f3e2fa8455279b185431c53cb82c2046a9e4c0650346023a9e3c03f00ce4ed29e2c5f504314f0e2f98502a783131c1f853bd84f608529ddc03f05094ed630b85f52767089c10d82a304314eb6300821aa7430d9c14353918c0208629b5c06503460222993c03f04294c960348455011949ee2cf81eea157010422d808ca1530cb419350a7806e4eb2852c62301ca089a145c10f05164b6a7edc2a510713cce1a383c685df0bbc79943c987560f227c9c03508f616ea3e5c5a50f3e201a2ddc4af0fb61f64926928d0b751f2616482fc8ec31884113426184c217722acc2ad06da097c013811b05e315642b0849c85df4e840338761083a3f4c178840100b6429418b8d2b1a5a3f7c30684070f921f2c414876b214e117430b83151faa089c9b58f930de60a349a98fdd1fc23d542f881a905de18d41508fcb0d563f6c9938fd8a14f016c20e8fd724f63f540d78fcb27664e0a852c2f108024e843b08fcd214a11747ea87010df64e42852cfcd1fae1be437f8fdf276a3f72851c55f0ad2126284dd30f26494236200849a9af7172c33142f1a7421d84852909b21460f8c31393bb1af235ec22f908d035e0c5c85486f1214e42ac24d82a105e20f141a5508da11a1be437f90a9214e4ed6310934aa14b4ed49de8fd0a1474f04852845d21454f06229845521594eee9dd8760a4f749ec7eb53bfa6ca11ec9d753bd8ec211547eb53b5a742189c93dd27b0dee0c5c7ef53a19e663f249da8761083a4e82928c5e7012a00d413680b124a20fba9dac761276a4a2a9ddc4531fa94ee630885ef0d4a18d29dbc51d14b14ed622a8fd0a767168429c528188f24a029d8d281275f3dac257509ba75e114c84d53afa146113c84e5391a722126a9d6c4c707d94eae2f786348b634db42d853a98eea478a9c8cfdf27223f729d3c3ad07951b063608618a137116484d482f8a5614444ed47618ec2019c4178091011e) (q (ReplayFast.packedGroup 6 0x157c24b4d19838a070402481469a1f19049594d0d845e35b2681c1c5038e36e43ff8d09098e061446088bd004d1ffe0e281c1028d1f163e287fe99eb07140e184f102f9339e108828080a7014c0288d8f062a3482671c24f048e36d49f78d6c8f871f0c31a4ccf8ad2157c65dc6110c2a125a2e5c5cb0cd51f0e3558dd8842f085c699474788f6284a323c1af26a1085e10b8d528bd30254058421786c20dcc1438da90bd2085c6418cbb008234ec01e803f04da179c23f820f1a06343c34d8bdd0452341430e90b0841f083c0428a12841f191c5e7803f03822c040148ccf152a049c09482210f861d1c316820f1afd333e0418a128c8f00fc01e86470c224bea323c1c116020d841b783050c8e2ee265dcc7d008200fc01e8ce31986090466f8611199e37c465d845d25f532ee65d8cd119b6131c5eb4ccf9976330c668836106de339a412d3af07dd085e660821704da01e41b08373050e20940818a12904b11f41268e18842f08fc10b464782622f5a10bc64700f238741368da906c20dcc14381c5038e498c02485f50492209410b82331b2e34146d7847f09962f5a412c2331b25191e12485e90c2209b46d4801100260d841b9828706d23f6c11388250bea191c2e99332990f11fc92848259fb601e41b08373050e03f47e9847d1425191e7ed8611002607140e392630bea4acc3238cf51bba11fc9ee92508c8f0dbc2b283171a3117a66d4801100260d841b982870ad2157c1b4855706de159432385e90552209411f824d0492333c6438d871c7a34346f44ccf86de15946618cdf199e34362fa8617062e35c2643c5570ad236a42af85650c8e0dcc1b485e90552209411f824d0492321c1568361050e37c41368d0c9af3208c3e083ee9ae3177468cc2170d85321e008801306de1594026804b198635fc6b88d030c2e17cc18b8dcd0bba1b0c97d93e7083a4f7c6bc482586e60da42f482a90aae157c2b485650c8e36a4008801306de209468c83e3190e090411e8ca51926185c2f983170bba1b0c9f384969a33209463e826d06c20dcc14383690bd20ab464b847f1a1b0394509482586e60da42f482ad01ca36a401f8ce300820d841b9828706d217a41548d570abe15944128c87048208f46fc8ddd062e0c549be8e051a4637d427f84df142d20961b983690bd236a401f8ce3008200f4154828d00520d841438825198611fc50948258d1e08f46f8882499cf339c18284cb05be2eea412c5e70c7e0704580865d103e208c41288270f821d1c33b8221041e18240988d0d062e3462643d379009a01046435379992e00fc6ba4dcd831a06046b883151a3917a66e68d2b0bd2373470e823f0482089c30b8ca49ad31634a9d45e9998236a41b08373050e37346ab8ce300821a3c2f48d7508fe2ebc5ee829526f235a22f4c041048208a42f4847f1bf255646cb45e9845217a401e868f0c7e00a40e08b010cba2f744128a130e8e020c9bc820f152a049c6824dcd9b9a355aaacc617044d37360e381c524c636a401f802906c20dcc1438dcd18fa08cc66382270c2e093466f4dcd8d1e09b46e6847f0bce200c5d78bdd10460a543e083ef26f2322c21b8d9ca6f3089c30b86ae9b9b325c1198d97044e185c1268df89b0707fc9bc4ce39b0655646714d8384d209b46c14da986c20dcc1438da91b9a332cab38d6d04de557c23e8dc0aacf0d841b982872ab5558e1ee8498aab707140e395629b5336a41b08373050e556cab38cc7045208d466193c519bd559e0e281c704da557c6f8847d24c63674ab2c2291fa5558e10c81fd0b8e009aab0c3a10775557e0e281c7126e24e40134df19be211f423c8cd09be3335c23f8df0aabb37f422d8e1d9c3a08a411f8c8a9c3b35a41198c869bfb37f412082351ad137f66bf82291b4936a61b08373050e556c0e281c71b5237f401381fd0452360a6fec36106e60a1c67183db1bfa557470e8d82aabb171c10c555b838a071c0ff80270b8e556c671955d0432360aaaec3db1bfa3876134893908f63872aadd55b07b609ac49c955d19a211e466b555d87b65572aadc5c707b6556c13689392abb11fc23e8df0aab70864661492f838a071c497892d004d55661358cc2aaaf055c0f0421785ea085aaaac0af039d191638886450ad5554e10081ff054d55462ba945eaa9f05c40bb8026aa9b162c0de85750f3d552e12f82acaa930ecc2ce817903dd551e2e685c10db555161d9816503d5550e2ce816703d955062ce816703dd54fe1d9817503d554f62b0855b09fd54ee0f2877f8efe1692a9cd1ed23e20ea4a7f81e50cde033425055378b364d8c250553581be105c24d55338b82172ca98c66b0d5d54be05180cd01fd54b62768498aa5712dc28784d0aa530d7ca93523ba4760b92239c06f0a090abe2a58473099d0aae1578367055553e61cc94f8aa4f039434082aca4f315c4a3a9278aa4b0ac412a8272aa471b7c19155218a624b22a8fc5f504395226392944b06665222a8ec7b50a99546e37394d2aa331fc4a8bd1f528a154562c19204aa2750e462054e78d9e0e343298717108e21243d1879329cd54463bd8724aa1f033441e550d8e5616daa85c57324790b8e36982e2aa1304dca83c4bd0235541601e808caa07533c42355018ce253fe1d485930e4d53f61c28207066e0b92a7dc471014153e609f81d4a9ef) (ReplayFast.packedGroup 6 0x4ee431c8451092d0fb602283ec8f87085c64786170f86324c65a47c3842e323c3e186171b1a324e2f78c928f87185c2f7823f0f85323e70e8d8f1ada08b464740fb808603ea3ffc21719051d6e69582471a9d1d5e0b681b48e77067c04443ed8bf609fc10c421787da34bc03382171a6600a43ab875a87db085c69b82311a65085e3ff81af042e0c5c94181af0abe068c2b2831709fe15a490783ec842f1ffc0d181af0abe159439d82170bde11546c9920e8e771cec10b4ca581ee00a23ffc5690abe1ffc652806300ce01a40328d1f1a4208d466b4ca58ffe07140e180290076023c3ab8cdb1a3605f418c8ca499b7337c18a8d1d1a420904692475784fe1d5a66bcd2527721282652c55f0aca115422e84fa8fff1ffc005803b005132862f793e480ab07140e380548fff33ac6508cdb02a2157c2b2808f011200a407b8ca519be115422e84fd0ffe335c17782291a063712652c569038a157c0e381ff1949328666d8ceb011e32840ff8ce499d715a42af928899bf37f466f4ce588b6557466fcdc91a1a363a66dc5690abe17ec10c827f251200a266bc5650abe054427e8da11b36365c68284dd098e061456c4cd586e60d840e081c70186031c022828299a3033424c4ccf80960532660c59303c932fe2c0838f0e3532c68f983ba8ec737242188dbc8ccf01d49f0461d88524e0a10bcd331a9e08d4697420f841e363c1268da4841f08cc11d8dc882471d8c09a40558b8e17240134029842e00a409180552772386202ac0550cce048c699820f0496378418b83cf1c4e1bc4711420f82461d1c699412380aa199c0ff8ca1041e32fc0918429086a37b2091ccbf041e199c014861d044e0a34660866f00aa07fc650821f196237b4091860700b63772658c1c7038a199c0ff8cb1004e00a47ed8cc108f603fc4404cb19a66083c34e82170cce01540ff8ca100524ee466093bf1961330e9d79364997f34cc107866700aa07fc0e281c707ba009c01f82411a5532c601f8cb0841f085c333805503fe328401493b91fb634cc6608373038a0d840e38df908f6428c1ee8027007e00f41408d7f1a2209a42f6820e994b558c0134c7f807a0532014cc7f00aa199c0ff8d33038a071c0148e191ae20f74013803f0e8f09047e9402980aa199c0ff8569038a157c0e38029007e3292014cd3300aa199c63f802903fe32841b9836106d20a046b893e1055a32fc65880e50e8d32c66fc82411ae932960138c8187ba125a014c2650eae00a46524757807e556a014c1ff19423204014843519be09a46bf402983fe328464081c5038e1d5c65883dd004e00a465f826908f635fc84b93b0997f330c1208cde98ff15a402a8667042e157c2f7861718fe125a652ccd704d23f4a640cc8119a1001e23d800699271aac31a475b9a5608f469b466780aa34cc10b875b0cce35c46fe85ef199e31fe22a86388ccf199c699875b18fe324c6524cb18ad2157c2ab856519aa09a48484ca58ad2157c2ab8565092a42441208e0e994307140e383db0082009a333cd3306e60d843ad8281042e15a42af8dfd0cce127264bca4713d602bc5084c93842e0d841b9875b0502199a63fc36106e61d6c140821718fe34ca640c2691ae931fe20085690abe125c3338dfc8eb735140e381c503fa015401f80270eb634cc66081c7038a07f401f802724c634ec23d841f131234bc11a82311a9e34dc22e93f11a96340426389a28eb70f746a04757880235c202ac2171a6636a43ab873b00a902c63528662800f107c01a84af1f261f6c003875b016131f607280fc8f7717bc3529284824738040918cf68e7715a42af83eda772125a091cfdb1b2d01560e281c1038e337c6528e191c1e00ac21583d500aa31f43dd82691afe07f493184631bf22ccc4c28989014a009c0248d1102461d5403e8233049206046d28e3d1bc9048e926873b02460fb23ddccdf194a38647078c7d00aa10ac01581c50382071c11f8d7f03fa498c2318df916662f3c4c48027009208446888c25024e04c403e87bb07d931f60e281c708f637e4931823f1afd1d5e6d48d4f042e4ee410b85ef038e07141ee8c7f03fe009c01486231a660dcc2af83690aca4c8c649831527c24f9418b82ad09fe206c8528c7d0eae18d43558e2a8eaf10743ab8e011bea3814691869509be4ffc3558e088eaf157c2b284ff0eae336c71a847b19011d5e20e8c9719d63924693847b0d2a01440c484af0eae01f264bc41d190211ec6728cbf0d2a137c9ff86ab19dd32063738a5298fb157c2b284ff18fa327464b8c81194232c423d84df14a5324e69982171926494435582491bd5494663f86232756085a649c2170bde31fc3118c930c6936762c994649b273db427f4cc7847e3f4a655c36906de49b497c832499271aac65a4c8ba5f20caa63fccc71916327463e9251042e17bc6998373038a0da40e382311c3a324c93193f127ca325c63f8ca108f6131c9dc82a919560a546034cc7842e49442f78d33038a071c11982491c3a331c6ce8d9324c64fc49f28d971a0a368423d84c702062942928cda91a6632941198da4a16309246f24e3d862a34926f8c6170c6937a66f48df1141e0ad45224df185660aec50d4de9941628ac1608a1e9bbb025499c4dcd854e1a1a6dcc0af141536a6699824d1905174e2e9866a9b0f0bd43344d718ad2)))) (q (q (ReplayFast.packedGroup 6 0x47f2861c245218556863be95a0ab17562c7368fe504764062ae2d21b07750f462c883d0a85750ac0ce55bd8af656f2ae1c163101d57060f88b88ab7f15ec1c095bd8252073296ec16925b956ee19e83411585567e75690c9045a422a173c39705ce567aabdc397042255eaac2c397042256121e5c3af079556e62ad95b7816e0282adac249049a08cc86655b384623a3aad1d5a30f0556c6077880eab5f1b9c6ce55ad871e482aad5c40d093556a63968092ab4f12dc1e855558752164caaa94feaaff0ea4abf4e999d323ab411a8ef0a97b0e3ca5e55a585920c82ad1c76f03354cce1c79332ab43213438e559f84f20de2acec0c30501566e1cb8143017e075214dcfe31e6a0a6c804559980760222acbd595192a092c6535595992236dc1278dcaa5a302749688286ab27102c2cd8496ab230db4140531f8b364c7aac7c0632b1e0222a62c38f24161df4a62558f801a03d2ac6d58d048608dc7e4558d9cd208ac733558bab1608e411b8e76ab173fbc1278e68ab130e9ca4e42eb85d60de2ac3c16519ee0c94310822700da07aaac2c03b05011ca636f8728aaff09641539239019a19bcabf8cc099d7084c67555838fce1db2ac0c0670ec1496e3378259076a496aabfd1ef29fd55f62c78e34aae30964ab8467f8cc219faab8c3b52ae155ee05f8280aaf315f423e871aaaef4ba427e5333a41647fc08e9332aaeb0e0c38c55738e62359aab8c68124b555be39a9022aadb166c40e556b868a1d5a98fd31f09f955a62058460aacf18ac80255638e62403aaafc06300d606caaaed1d510b5556e205849aaaaf05ac2098500aaab47bc0f1541f9b2e507c0f155118f5e0ef2a7ac20326f1539e1129238a4bb53fc92e8cc0a9bb11fc89854bfa466338aa5ed1f50eea1604671871b014619249e8425d8e2209741bc537782c64dda970c38325c20ef2a52c06301194b7e1b6830081df03bc96f54838b021c6aa3dd1f50e354d660789358a41b0714165920ca8bf16041c7945f0399519629981b8a77b03b49de54358d9a1494a1a545fa46647faa2bc211258150b636a82fea82701c411353ff8daa0c029f6c13b0286009a9f3c6d506054f960b281f2a7c317fc36a53dfaa9e07ba9eec45309314f061b6835f05fd4ef60738026a76304e401353a38d9a41d29c8c941128617723b8c7710f654e1e3298bdaa70715f42c08b40a6f30b2c0135339a6721dca6b6c0671ad94ce68f881e4a6671b14182531f8ac2125a98cc1d92566076a130d22704c20de298ac04527894b863d791f519c94ace02180c4a513076c0ec8043259d0b361668378a50b0a24182528386f2489c12e85dc99030f7c640526f84260a1292ac6d520e949466b282a2a4130b9c1bc51d58f6a0eea8acc3a103c9455e1d98378a1630cfc1dd50a58ca253d284fc25923cd20566f08219007e119a144c36d05111b263648814a12f19e433e85dca1230e640ec508f8b36127233fc39704260964141467b8cf619fc2ee4f939a9e52fa2a2c41f1f250abe2a282ae9c9315bca6e4e3d8bfa0fda71ac3a7297938ae2c895569c4f0cdca734e23870e517a70ec075214900ce019908e9c3300dc9e04e0f8a4e4e1a3cec3d90f391e6e1ec879a89730f6425c479983f61e62163c1fb058d1e3e0fd878e8e8307ec3a0425783f2095a6d2c38b1b49365e2c98d9699c70e3c6714e0980724fb267ac07319e9381601b93a29c030194a094dfd873650b26fcc045277937d61d788509bdb0e0c9044deba2b21bc437c86f722ad07ce2cf81f29bcb17f46524de1809a4e426eec45b213d207603a881c9b8b01349704db5875247c48f68db49b7b0ebcaa04db58b26365c0f186df02a213fa6d4c571094e169a6d2c57f2aa936862ba83870a56169492595509b37164c420884d23e247b43da81e529fe0a5c9334d9787521c926c9c38f0b021dd48fa81cd290647fa6c7c57902520e3c0e64d8d8b1e0e8c37395111a4907ce1da80f303e535fe30f84f5083535d62c585a49ae30e6ca524d6d80c60aaa6a7c0bd29f134be1cb81c1017a0a8c2aa81dc9a4f16242ba85a49a4b0cfc1df4d2382f2203a1e8c3d103c534861b3835b0505048e04a80310245347e2c8815703c534762c685a724e6201433791f1259a03340f24d118e5616d2686c59f1a13038c8fb4d058b4a340e937872499ef05941d9832099df0aa4156809728f533ae1cb945705fd33961c1945299c716040e74cdb99b612723a8c75103c9337e28e8c4099b74b44037849699af19243584ccb876607ba65dc04303a64c7c98a4cb58bf609f410c4ca580960ffa3ffc0390bda0fc2250c1c5038e12823e1c5f72631085e92682168ec7018c652475b9a76352c2108d408eb3006c8ea45698d4a1a1a2afc55f13a204a44f3455f826204ac4e444a183fa0114013436f8bf2011c1ff42178bc60fba107d2550e35014e6a9802b842e1ffc107875b07da00a403a82170ffe1d6c1f68029041e01b43ff85690abe1284320821706de159410787c3062a00ac126823f1afe17ec1f680290036002c959821b05ea0c5c361402b842e1f0c3b18d211b7a372402982470c0e35b420385fb07da1f3c0148ccb0eb2002c015807d19c6060468447c38f86093c1268db48f8742c46e442178ad2157c65d8cb50f860fb401485ef042e18e49fd840f08c132d62f785690abe) (ReplayFast.packedGroup 6 0x1dd46d2570da32e46c42188ed6a8b30e5ca2c53b1807a4ec4047570b807a0c12b72d0031fda08a47ea56d5adaa5b92a52c52b29495c260349707807e0232b68c58d0efe078aa52c5112da1482601f94a485db0bb490450db828204e407750ada15a436c11782471d25436e742823b20f142b68568ee5045a436ab82c5fd0da94a161cb804700964a12b81c5110a3a3142b80c41b0b9a1302b7fc2cb2dfd13d627a8492adff04e408d56fda7f60c12b7dc1670a6613f2b7cc5f51ed95bde035806d2b495bd61158fcaad9b15ccaba56c9ad9a5b229bcd22726f20de27f9c29705263fcab79c7d70b4d5bc628e852714915b26b648a1eaddf17342e086d4addb07f4a16c20328595bae295851d150d57461c195d12ae95ba6316870cadcf27e415b89fca85b176c2e4942cadcb2d941588b54adc73394b70c383243942168fa94d69e373c6c1379084adbf147450156d78a565b5ab6eccb103c9241e48d94d7120d337e2938cdeadb7147450a56d983ba009c2a8811aadaf147455f56d5856e0af45a8553b8b1a0e84a9d56d386021af49ff56d18a3a2b62b67c7d70b515b3615b82bd1415578e295870aa7ff578c9ff56cb871a2eb2b64c2b1141d49768f691f104b20ec492e56c181c6550ab50c01700160532b46c0e32a89486e6d2921b2bd9204e1d1881329391e463c894daad170ecc68656559f9a506c80c44e789ce48f2b00d60110ad500e2c996c0a253500c8945493850e0124a495403872a595a894d68d1a1259545be8b232d422adc61e85932d1658d45f78671057238d4315912910a64484a019482ad1730f45df921110960f04b4547958ce20e2c3ca5655acaa0cb404956c790a638d2b50c3470125595e1d583ccacab5a84b2a4791acae1e42b46ca632d1a522c51b8e2714315a365318a290ce20ae4315912922424b6694a861125b1520e1c7877523ea338ca4180a32d195b1628c96c382ae57ac68f56c187125afe71a9231214934262cf83af1a115af6918871aad774b94a1081d4ad73055cad156b78cd25a2489556b58bfe1b5ab44c6cf2d115ace34b9112ad6302fcb57c13d03a95ab601f8088ad57007400b80f4ad53125422f41e782a2079aa1ec3870af650f2a25d44b0e154f7e2ce93dead4f08ec8645655829259547b456a5875e49eab2ad6792caa29dab3cc1272cf15a8e1038be4ad430d1c811569f858a507ab4ec2071f9501de20b8076ad370e0c38d5699808e4b3aae1c0ef2b86009a94bc61f252d5a5e36796958cd241d2a95c12b2a555a4e2be923c8e3b0e2438e560f819a126aaedc3a92bb652729c3d60f0ca24e1ab07d60f17c959461c39650ad2317ec331568f840a5a363248284ad17363c61b56898d9a30dab1ac3ad072658d29bac54f26e95a1e1d89238ac0f0e8cb035685897e1b0ab39c5812ce55a0e00e80c2ad0347c48f6925ca9231b4c2bc812b292159fe396948aacfb0df4b31567b88161192b29c3812ca559e60958b46acef0e248525675ac6248cca3951d5871e4752b39c3312b8a388a8eac85310b60b748ea5671829204a47ac566f8076030ab36c5c10d0d59ae1678324acd30ebcb33c3930799482e2c0920aaccb58ec3d656638746593ab30c7ad2cbf47b4a4e565d89ba078ab2dc6150bb959661ae8324acaf47b471a5655824e04c456d5637876258da0cbc1970eed594e1d19651a45a1ebcb27c33307750b761c782dcac9b0d7c1e3564b8cde1b7c390564987420ef2b23c2812c8b17ecb1c564384460a9ab20c66f07e558fe141963d808a17d410d563ba3e23302b1cc03f043558de8f891ed283e0db492e563584b220b4429878124b958ce3be884d247958a690f92312939482eb14921e85bb1dd48fa920b05ba47fa171c13105c558c61c3857b02620732416c38f0b021dd48fa882ca4bb0ea492e482d99c620b438d562f8eea0732b16c04d275958ae2f886d6ac53212c1e08e22ac4f003c00b8088ab4316041c795a119c54f5e02293d6ac4b011402182fcabb357643d65623802a002c06256218b260ea40f14cc187523302b0fc62f081a118ab0dc3992c3557feaff803f05f9587620e8e08ac3704fca0394f8ac335864296852518c9586656d8521159958461c687ab8c565844a294485890a1eaca6b56178e62408ab0ac3912579584e2e1906cac231494366942eac1f196c63a44e78a86139ab06c5f50be20c0ab05c40b2aef166cabb56098cde03341555607aaba1c9ab02c25f29f5580e10081ff055157de9ac95f6ac031d3435052e3a5c61c5a78bd0eb210609bc78b5463a9fe0ea42c99462abff0bf4af1821884eb4b8c13a46838d061a142ee55fd8cde53faafdc17502de009aafcc36d055957de155954b0446009a166c70f059957d60218045060557ce73b8e69045e399a63bc52518ed57c63fa84e2abdf12f42b555ed86fe0ef2af5c783032f1dbc0cb5485893a126c2379484935326a44d68026abd348c4ac45407abc6501c17e55e7a84a1cc2a0fc5930752507aaf2c84128a5507e8f891ed283d578e17e85ff0601578636f8504a2af0b248ab55a78b22143cad355df871a514a2a5c4cd0a961202aeec03d028d576e42c87851a3d57668f68d96abaf05e4ad255d587460ef2ae9c0630111574690383bcab9f0cfc73655cda40e47faae5c4791c11572609494c4a3d30ebc8f455c78b3e)) (q (ReplayFast.packedGroup 6 0x4d6a706cfdb0931381e354975c806b00d4be44e0388025d72310cdfb1c0a1ee49468e030c4245a46d34e038e1e1bbc26c83172572369a6fbc2331b95378e02493ee99371bc4be58e328ac739143788e4c8a0736cc1198dda8833107428192590832158c21584251be5158e64f841f19311066281841d24b2106464d97d11bdd140e28180630aba10642b384988a0700fc20c841d011e140c1ed85c70b9e086c20e836306e237dcbdf97dd25f638446fd841f1c35140e20e803f011e0d8c1b885031c0e4c14b164503883a00fc0468503003a023c20c836306e207f46fb9355035e158ca5d94070429158e01f841d011e10642b38375011a140c6fb81af25fe0dac05080d71c065cfc2b18d3d083e350a2b1cdc31bc608c46cf4503807e10741b8856303fa009c2818e07883a106492c8df79bee381c706841f1c2d381e21984211c1537de6f78df3084e37da701c37506c6085410d85fb050d140e97f93550235106620e84191c065f64703803f00d2023c28197c5035e4dbcbe045039c06140cbec5305a60a5f72703d65b0a0637ea701ce032cb61064be38dfa9c07106420e844524b21c3c6fb8ddf2d6a381a6efc6f90de2377c17a8e028d1718fc345865cafb31064be38c98ae131bc4657441987ba1c4438781fd2fb6177420c97db2fb210d421c843d083a327c0fe83dd06ea0dc42b1803f2e12086470b92ff26aa046c01394bb29715f769aa81af06015f6ebec8435087a0f8c20e85ff193e5f14712803f00d2023c0d786ff1bc55f666a8965b83fa17d4b2d576d8e221c3c1ee976ca7c31c3c9f057d78e1e188437757d58e1e5ad2be9c4231c095ad630f84ef0ddd0bd638782f52d695f4621b8e0aacb71c4438783dd2cb55f3e388856706ee15742aa8e071bde5f361ee9296af971c3c36a57c988fe0fbabe3c41d24b15f16be28df7086a385abe2c439087e37ca281c6010a055f0e71486f91bc55f0670386f91bbd5efebdf8429086a37babdfce0b084637ca78ac26b1e295c1e0339706af7b129c328820e94af194c32d8a56af770e540ea57b9883e11e42f3840700020fbabdbd5f3048e08ec7e440fb807a03ea0cbc129032e56f2bd1c3a30ae65e8abdac67124e5053e0a791feaf6716641d781eeaf630d2c19253d785ea4f5a9a0c065007a4d0295cc60f257135e623f80351af2200abd7d6f329915a8eb518c3caf5b2f7c32d8c6eaf575a84a8257a98492090c8434d038b16340abd3c067044d4f7e1d793deaf4b160c0ee5665acca0efabd1c3831aea5cac403881123ea1ed4bd0d5750dea0eeabcfd2912ae95e761c98f32af370e0c1608653295257b2bccc5a90916598abcbc3a929395e562c485110b49540ea3986d32a055e4e1c381ccaed701b4aac5685aed6126ab02c3a72e55187602d861c87970e541e553838ae64e0aaa9c5f11be155461c3955086e703acb0242d385a65a121b0c37300a619241b082868ab3554c2ac4d1d87523472677d60319dd54b62cd952caa73164ca9c484f8b1e213aa4ac39b292916ee20f85baa1530544854428b80d60a2a3b3c3d30ecd083e2b9820ea9130e8ca44577f87025dfabc8c8071ae95e3e071810099d717c4675578d874e24226cdc39f1b3549c62c592710b495dbe278976eaf17171c2ea866a9d7b3af421a8ee4a3f70bfc8fd82fcaf130e3438c57878716073abc2c35b06495e0ea6b8afca8f70e0ca3d5781802a002c064577fab8a073a9e5c13927954306750822d218156ce2b985a491e31b3447850cbab66432c1198eaeab670924ad950bf9d3a42fc11b90e4aefb16342d2880523da53fabbdc71b10961f5c6ba57798742347a8f5cd9319c60db48f5529387424a4a682c58d07523412bbbc81d09355dd62ae856709395dce354849aaee3166c27e53c19bca4f02bb7c07308355db631185dcaed7423c20d5285a50a0fe2bb4c5c108355bceb7988589a07340c2d357678b165322bb2c47109315d8e00e800f01893c0e23f8f02aec3044c0a34e91845208fc748575183fa5d42a2bc3970506515c143575fa7f6118aacbc3a324e55656acb9594aebb15742b38496aeb7149c29589d4aeb339ac802823b1fc55d5e21e9176a2af070c8ab487d9102128c43e5597ab2e09241268de6aeab4fb40ec57538702073aba8c20105055d3e3ba87af2e9b0e8c1dd574b8ae215bc60355d587065752ba4c5fb0cd557d6afa92ceadb30e649f694f52db15d1e1d18912a79712f49e557459b4a1df442694d6ae87149c59957418a4e2c3ab9fc76127d55cf60b695a49e5709ac1348f2aae77535c4fb5739a4b20fdc39e85fd06054c3693086ae8bef17dc986866aae6f17c42fa82feae6b162c2d35729ae520fe2b99d2490e314a160269284ae63144428e8b9eae5f15c4b96c56f13455cae2c58d04ae530e640a1804703a941e62ba856f13dd174e2e285d29d271684398482588f2179c4124e85a0f23a4c1148e84a0f308fc1199078abcf1684af35727875235a2b92c3832ac15c8e1d296d0ae4327dc4f08da514015c7e9078100ae3b2d546d28aeaae3740147f182391ff55c662e485d70cd5503e2fd940ea7970b2c9e545cb8b82172a3bfc58d0efe0782b8bc9f7057a27f2b8ac00d001603d2b89ca3b056e2882b88c39706014a0e1cb9282ab1b56347368fcd047e3feaa6ed4dd229952662939498ae1f) (q (ReplayFast.packedGroup 6 0x21c466414f829e16042d2851d116d26e6288852b118a021c44548b78a2226e2411c38f102b1dd48fa957919c5053e2c085a5029e22141ed83dd08c2021c29588c0829f20541c7877523ea053a40ac85307be0f84979964b2b251f1623d84790e751d7e9198cbe89931dd48fa95ad099647fa261c4c30b8e17641ed898f0daa1b34a6284c920ad1d66362811d28bd130e261898f09b2173c2e385d90daa1bbc36686e720e5130e28389890eb216040de89930ebe265c2d288070eea47d4ad68ce323fe32fc23b879f0986263a3acc58f13261d643afc531116e57244c747598b16265a39dd4bf197d1a2e26284c728bd0c3e86590be8443132c1104309861e0c2232ec0672651188602887c48c370e54a2245ff871a194c2b9871a8ac7158c8299045085240e22f0c5e11f3a137c82045e189ba136c7d445bd89923d6c2628f648993132426390308ac7158c823842d206d158e21f8427207512be2579005048a3fea257c241047a406224fcd51048234d220cc6412cda198a208c62b0c5a31a217ac38f243a32fa069c295182102c62d0872c806b4fec001c1fd093e034cbb685df0162596c001803508320bd46fd8dcb005e11e41f7869b275d0bd60fe849f01a65db42ff965b000601e41268dd52b2a0c5c95342398a565e8a069c003093e596c069823b049a3642069cdcb0466369a058c0b1093e596c00181fd1b96373c11d85fb2eda3642058c49f2cb60f74001870f03fa09341198e3b1b4e4fbc05886232999000e01a800303fa034c2fa965b1bde08e417a8e1308f25d74388870f0c2217744d886a91c290bd6001965b27de1aac70a42398006034cb2d8dbf006a1a2434d93ef1c25034e0018d4303fa034c11c82f5195217ecbb68c91046a323217ac2f507ba1c3c0fe93e108221bf437b8e471c964fbc058861f299910461ee87110ace0ddc2ae855503fa38bc71985fb0de24a5c71b42f5807e0dac1b884ae8473034c1ee803508321c441ba870f06d607f471d8dfb194e0fb42fd8ce12eda17746e5847b1b4e186c71f82a9052a2ffc51184530822021c7168c09154a143c60340d381a60bd46a88d3d007e0dac1b88239095f01a4229936f011e4bfc0d78324847308e425781fd2eda17fc6ae44af847200d423c86970c9212bc35785631c6112be25784c51a9912be333868118dd08e601a8479007e0f7420c87110e1e07f4257861b0bba17fc11c8db10b7a1bf46d145bd9b6201a422993552726341a11cc069046a08e46ea8db70dfa371c2298545835e023a257cdad046a374217ac0d307ba1c4438781fd194e32b430d85dd0bfe32bc37886fd19665f5465140d381a6324401a80d3193211e4653868d0cde19241ba836b095e1abc60682a92b2a0c5c17a97091965034e01a868d0cde19241ee841906c615540fe803f00d215142f085bd0d5e188423c8d7918c2114c345865d01a633742ff86fd19d11a2e337837506d60ab43338c0d052e33c2310c0690d1a19bc1ee837506c60dac2aa86210cba0ab433382351b31197607b809725820224013813703b11886324837506c60a1c669847d04da2f722dec035083216f42ff868d0cde19246dd86af1baa11e463084530ac6371a2dec0350d1a19bc32483dd08321c4438781fd0bba36ec3578479081a3182069c00303fa034c01f821904ca15741ee81fd0aaa1c442b38377252e1784034803508f21a2c41187c126ca4a0467680370dee326c65e845326a9151601a868d0c9237ec23c8dcb1bf619bc20c86af18c2114c71685450bfe39042b1c4c518dd151620c8c610cde0dac0fe976d102a369c91c82951819140e032873a895f0a3414a86671919127e0018d42846308d469840d39bbe5f3a01ac0031c16596c70d80350006382cb2d8e1b07ba1c442b383770aba15540fe85ff252e0bd4be140b18e225d2201ace250de21bf471497d51c2d000e6a38d3d08321c4438781fd1c0600d42fa86110eb2177400993c5043602c494a801306ea0d8c2aa86890d520a1c11884791bb6000c67e8fdb0a06034c65b4231802615546e793051fb636ac1198ca901a703dcacc9205258102c638880b0806b34f401a847908f6034c71d83ed19c1034e7018d3d006a11ec66140359c0634f4200841901a64fbc24f8e3b25ae372c0668fdb0d36369c630823108be118c6f38063035e5ab407b803519c1127e06993ef1c0634f4200841925ae3f6c31093650f721ef494687dd22d212bc34b8daa81a7380c2a280d307da33842b186211971034e2a286891c0634f42008419199a38ec6e58ce1000633e47ed8da7046608c46538de700c603dcb568e452411000e2f3805b095e16ec3ed87d90006127c926928d0ebe5ee406985bd05621972666ce030a8a330e20085670aba1264310c4011fb618840228ccd1b2209341258c8d19863652666c045080208ec11a8239192236dc661c06301ee3934b564621999a08d466445638802159c2ae8cd08a8b158c69e86890a8a380c20c8cc3006b1c3c71d8cf90bce00d47ed87b91b4e4a3495c84d90dce186472145639c061a9c2fd8e031c1a36cc2b1823b1bed158e6d98ddb046a329c20c82350462379c1e78de31c82158c68986211c85151602d854499e333e4679823519e1383620085670aba38329f7c7112d214c1620092d78ace4b5a726c08d1c8b06bc22f4e1180b6) (ReplayFast.packedGroup 6 0x1c86001821d07c2162c39094ff0dbe4bcc1f98924933b07c4001821d0ac6267448b858b29fe21643eb8da9131126a64d49273075221a244bce03112d38361ca83c69c1706347a94e03894e22026fdc38324ed37debbc91f32ac137be1988cf09bcf56f4094942a9bbf0ccc36786df2f3d36fe15e95ec9b67122c1dd4d438a6e158a6a0d70f100d337629c905a918314ac28e88c091a7053c46949c3a8ba201a4ded6cf109526b685d912b0452438a4d4c5750ae223aa462c52b0a2223124cbc035276525fe0b6850092d315ec494c6d1242923eeba781cc9123189c38643d1ac621fb4268421d937a004c0128021003608744bf89a90afa0cf41c183d10d9a514c423884d0fd21ed490a956113865524494421d829e23ec1ca85d50b9e171c01280130bb2509410e93911a82224405e89438296075210ed42512d217542e380250036004c0108265043a081c4d4866b12863f62464c5bd1ec10f461e8899707a2232408e85c70bb226b44de812b12d222441cc86d50d9a3372670d2072ac133762ea85c703aa02f44a1866b20d1330e1d18d42932f330c47d43c986860f2236dc39119b90f464488d4112fe3384283811d0db636cc0d881511b7e265c29989c3137a12dc0b2892907421b9c1e84dbf883a05b429b4db38b9e171c04389970c7218b419e90188db71b6c1a289689ab708cc80646db99c206bc0d3817f0b8e0f7400985d905aa356c20e89bd0db61b440998e7b207e3e9c10d86211fba41cc11683171fe9356e0d78d5b132d36562128e769ab70b542e385d9137a1b6c36883dd07b639ec6ad903e9abb1b346794d5b884a40c26a6ce6d202210948094d4386fa5984b314d419e660e540a788fa9a771b9c689d22f1b2d341e844907f04663a2267ec349012533e61ca8f3299e70e0ca564cf187124864a394ced8b3a5bea674c087037533862b189971176224266ec2c906860c02668c2c906860eac19049438cb6250a666d24b0b51330e4de8129119132e61d3927099370e8cb954c819cfe08b47fc4c118dbe14024b7c84128e5252628485a491770f741ed88ba927324e44d8865b129124e63288653127124062f08fa091e3165427e48e5875e5012466c3ad254922c62a781d890cb09a4796475b8d9a41a2345c5c70bb21b5224fc3b523ed000e0a785d50b8e0f741ed875b093e22c434580030b5e160c33188eb08c22404328902d209211ec784886501ee4db2001c14f0eb6127c458868b0b8e009400985d907b649fc64d853506e20d8c00186d50e5e357447881d902960d0c17f468b8d1623942c185d50b9e0f741ef83db07c2165c2b580031a5a5d7424c8687054a34c41148d349163359c3ad85c707be17641f086d520ea23c42c188cc893f053c2e385d9093e22c42c188f124a922c6977849f893e053c3ad872b12de3204458496f829e1d6c24f8c9b07ba0f6c22f86a9182122c664d868b07ba0f7c1f088e512de160c9bf83a30ad6245c2c3859529fe264c45888590dce1e1482c965d208132063378c118b2e320224fc3dd07be0f6c2ae80031ace34b424b86a9093d23362cb856a8eb707042e385d911e21b546ad468b87ba0f6c4668cb918221d6c6a0841f0d1532e61ee8d430846330c6a84c1198220f7c1f085630b5a16bc2b5456387ba330c2b14c11919a0f748218c1108421a2c82d48cd919a0f741ed8d3d206a409469d8427193640a20a7c3db1972409c0a78cb9198633342119046999b32e41ee90369987107465ec5cf0b8e18e265cc14f083a173c2e3863907ba0f6c65c9025085240aa65cc41f086a40ea608c3dd07b640d420f90428c6710742e785c70c651d7e3af95ac910b07e40fd835889930aec93344c38b02529c65f414f8992130c4de8c11029e53144de85c70bb2132c36a904c8987053c261868b9a8a351c64d9050898707240128013098622141ee83db08c2021c0a3845f1822053c822868b118216dc2e783dd1ebe40dc0c88185202a3e7c649831520923fac2f380610c1e14649c78e18910b30440a790450d16221265bc39119670b24657c3431b2522ee04384608993132460888bb100e1dd48fa8ce308fe32fa45dc14f0b025cd2264c14f0986160445d8c11100e13244d14c11829e233245dc5a70b0e0f741f085a90b4e519c295858d134a22ecb7d891a919b0f6c81348b18b9e1764377414f898622c4466814f07b630444de8d3d206a34ec64dc5af0b5a485a4e2c3dd07be167c4e24c118b8e176436a8c1098d31ddc3f484ce98230f6c3669030919b053c2838581119a208cbc849c581c61262466c14f0b02233440389c4919b47d44664c0d87220f32458c7c51162268a4e2c5071ae922c63e284c30992201c41a88b1029e141c2c095c9138a14cc6ba88c8938b1b340a785070b020f741ed8d751822270c23186270dce1c12458c14f0a6a572445d414f87ba0f6c2308c69010e053c3e288bb2b92268a0a7c14f0b6e0f741ed846108be30340a78c69010e17642e386d5138a1ebc1c786ab0e5622c446083412e9a25d2458c58107b61b34ae49193117622c423e83a3067a5dfa634c5d90b8e1b541ed888511021b343e29030829f0f6c1ee814f08c226f4608d5c91122021c4644c0d87b60f7422f85cf0b8e18d25ffc47d2059053e2c5814f100e27168fa8823119b47fc36689a2916f129c4e288970a26))))) (q (q (q (ReplayFast.packedGroup 6 0x17ec68743dd80061284014421d801e4bda0a7cc4d1862330c63840f581ea053c79484791e4d053e23e847f22ed03d68d98f2d08f64612009d759002639dc1198fee8027093411a8e688007000c10e80f50026141c2b1851d131d004e0a788d30025053e36f888b029e0f741f088ba8027222c00983a3000608744bd814f07ba0f84490856f2e561b7c45dc16d1175254e1be9798922f0d149ea488b81ea000c4bd888b1a86245a445c88b11a7234c6ce488b8dce000c07a8d4313250f7e196963681eb03d41ee849b019a222cad7888b01ea0f7cac980130746000c10e8d1f1a8e2496288972a91170f7407a849b019a0f7cac9801312f6249419e9665056e222c07289529a8f000c10e856f12f624826a2c58b2995347e4bd86e7124925d6270903892271b9ca4448c181c25512009c01312ea25ec48983a9000608742b7801301ea0f7428e8d692da25cac06681510dbe1b9c460497bab8e053a460d53712f51a2e3668579109d053e0a788c10d16004cbd185a10e624e8c4ba4ccd8746162c2b98dfa997b0cfc656c5751aea122c4d44c81a752201a4e2c37d06620eea4dcc3b5286d26c6a9d86dd052e49c24d4c3812e9926766e8823f19590a6e066829a91d70eac4754989868649a249cc58b1c69246e295889692130e9cbda485f875a48e2009c85f2f3a004a469c0cd01ea0f7424d429b9fe60a6a439c0bd0501217e001821d0ae6000c10e88d310e6212c3eb885f0b16006a439c8d3284a48f443948d3802603d41ee88d3017a16e492148d3800608742b988c111a6000c10e80f507ba0ea4b078d68920f0e2cade48eb86864faa45dc59b0a0921f643e908721260924743487d90fa3adc11f90ea90fb5ea411e8ea690df0ea468f486999023f82131d32d04c608f412082292199098e131822b218517567808fd104de40f22e7c0e50555171e1d58021acb23cca00dc52b0b49004e001821d0026008443e972f0b9e006c1ef80f52d0a03341ee84970b3603944e28d4328d2245c4c985111ad10086010978b209100862e380211271171e0098cbc87b709bc134910c804b179c6bc401381ea0f741ef84972b26126c2cf83db01ca004c48489252bd2241a009c3dd01ea126c06680130a0e00921edc3dd01ea126c06683df092e167c009850710d20096001821d0ae65c9a010c0f50baa171ca98401387b60f74230845f2822000c10e80f507be5cbc24b95930936167c066801310d226e4b93401381ea0f7c1ee849b2b26000c10e80250036004c01080e51b0621bcb72489f806a35f46bb84c51b1513ce1ba84f28c673f4c74890c08a7b48c4a6b43cb8af212dc0959502855f41dc84182331d01098e85e822f21d1086e25b8129055e1f7a0fbc3a3067e5dfa07ac0f5029f000c10e40f5ae5e03d431981f70d02053cae3972f113d053e45d81f70026008447583af1236053c06296670d52579c45d85a10b8e0f74012801b00260f6c01080891b06086c23195491c1e14f4856414f829e175448d88eb075e070c012801300425eec92185550296579cb3383cb04c60ba20a7c8bb01ea07dc00983db0042030c82886a70b0e053a475c8bb01ea162c0fb866f135241446a28d47072a1aa4b9788eb208e4004939839d07520e9c1e38909046a09641848fea92371a040fb48ebae5e26742d348d3938a234a319c58b0c66169a462c0e11a4522eeb9789c503ee1a0444fc0f50b1619bcb7994ff2f1a1c9a440c34726f503d607a89c50cde220444f89891236158c1d485072e5a49c244fc1f711021a042c5866f07ba15c4251891728d253fc93888590a0e1e143eb81e503c603340a895772f2a264a440c0f503ee19bc3408881123624242b883a724e2141c45d852b113d220607a858b0cde0f741ef94ff075221643c281e5019a12642cd886f2e5e49c2437c5071176231207ac58b03ee19bc1ee801b07be008444085710d0221bc1d3872710b21f5c47580f50932166cbca888a91d719bc2c581f711021a0443783a70e4e21643eb85711aea21f41ee801b00260f6c1f0850708c2022467689b8829f053c475463383ee19bc40291ed0c6525461c883c8916f0e4ca2a9666912f3334aa847cf84360a0a3c5c0cd28c5127e070849e8e435af4a7f46338e4e0e8c1d3868112a1181e23d84791e11161e8138f03209107de00181f689e700d414141f78b9e175434387210cde07dc396821d09e6225c82844f3916e0f741ef80e50932161c10e972f0a0e171c2d284f3133a37c446641f7843a5cbc2e785d50d0e22dc39085070cde0f741ef81f7112e039424c85870e5a13cc1d692532efa234a2ecc087020113ce10e972f1c0507de31985d50b9e1a1c39083dd0e5a46848e0860703ee26c48e541f787ba468414685cf07be176437784d90b3613cc20184991f821f3c152805f0f1607dc86c49b18b8e176437886d5239118ce10e89b10c661cb41ee83db2302468421191c0936312a425189b09c2706bc0804e038b4a20148f6927129fe5d1a4d2c72d2889268e1c5826d039d2676402880723da47d4a7f8906929300d41ba8363050522de1ee83df0b3e03cc24c47218cde17542e78687133a07c4001821d07ba0f7c1ed858b0e4221643c287d7129215c42d285a7112e118407288b70b3612624a4c003043a162c1ee83e112360ea40f181512ee226944d1856f1291) (ReplayFast.packedGroup 6 0xe440ff85db03fa098cb1581fd03fe3a04683cd071d2e431c1168eaaa12f0384153466580a61994913508583fe07f4844907fa16e08d483f5077a12643ac1348f228ccb0e443324ff39d3608b485e46658ba217240ff820103fa4a2c31a8ff3126219947ec8fcb0d4a0ac4154894a8ccb24c40fe81ff2516004410080230cca08a413482b11fe23be44a586a5195119960fe81ff2516175c8038665201d3fce2e485db0dae1b3c060c1ff03fa3fd480582291fb9007e0088019003e070406080288057080410183932ea200ac1bc4e97847e08a474b4fe5915204c444c4fd78726004410081fd003e56727e8c12711d93e4ebdb95f31fde08b47eb4f5b8bae17241cd8f598cc65d427a9c3a328e6481c4e24f2d825204ac46d4dbb8b22055c6dd4f2984d63bea793c5d103fe176c37783269d031b3c7404f038d9e24c2734c7af2ba939367268e689d4f062c73a4e919d123f6413490069d1309bc1368fca9d031b344ae405d83fe3f8c0fe8fcb03fe4a2c0088019045a39ac9b5937d011a022499290ab1f2e400c20e81a91ffe3ff402e84dd1eae17b43b34e6983fe07f47e68fe504523fea726c1ff03fa5bd47f14e4b8762096415681c107360de416782d107c202dc05f802694af295c50986511435391615696031989030e00a800b018532c665881e29c4300540058e209c870b241a283009c8315e43cf4e3fa042405c37b90189c770e7c159921a9c6f0a5ca7f4e3382ae144cb68480f81c6203a718c3b501c207aa717c65b1be5370e1da8dc29c5b14841f2857709ad38a6abb849b1c4b054433795549c43166468780db03d9387e1d1965e9c3717c49274e198a3a360a70bc53f20b5385684288069c1f144c2d24dfb872a160ca0a8dfb03b1381e2898d269c070e8c19f8dffa93a1dee3bd89a89bf75ecc6cf8df49be70e0ca5483bc9baf162c2b7874928e53746205977087c30964153922507c20a026e7c259016e03aca7d4dcd8b4e371e4028d2da3da5e5a47dc38111f51dc60ce8771077526768f885aa8f830e8c1be967289e700d469a84f31a5a26743e04dc38b32214400181ee9b770e84af581e29b6f0cfc1c18df69b5b0e0419f8dabab8a56f21e8c57b02620f426d3c1572b4d09f613c827d06f1368e21484ab25524d6a6cfc0970086000a6ccd1f71b130d6c0ed4d8587060b0cb244d838ade1692091d5ad0246338a001c00323f135f600193de9af3000cbaa4d7780064a0a6b9c00329e935c600196d89ad7000c86d4d5180064de26a3c0032761350e00193ec9a7b000cafd4d1f8006570a687c00326ed342e00195b099df000cafb468380061a0a66cc0032909334e00190969993000c9ac40ef800603ba662c0032779098600182609953000c6774ca3800635c264cc003299919ee001867a992b000caa74c8d80065022645c003297532260018f928ab3000c2ac428b80060a2a642c003257d177600185dc804f000c0134621805e10943104c0788524e047084c018ae6162cb9585a5069a5cca5e0c5732ef50dd61ba80351a6a090469649938af2540a3b0c7610649263e9188d9692f725ec5dc8651178125ee32d865318650dd61ba897b131e00d46db8d6f048632424c7c035131e325411e8c88931f00d411f82491ae525ee6b383751aa20dac1b183c70ace15744bd898f0e5e4be4354849692f7359c1ba836b06c60f1c4c9897a933b1c442f786629327359c1ba836b06c60f1c39785670d52157424b837506d60dc49b78324931f0dac1b183c712f715742aa85b30e6119962f786649243019c9aa46658d56199244fc1f117d50dd61ba8d34903f42143d748038b025dfa3e0c2411aa1191e12082291b4d0dd61ba8d510482191a39cc24d006a09046444647806a34b21bac0031ace00d438883750e1e0d8c44f81ff0c2e0c5c2ee863b19264bec2ef85f30d520a0c490976b0f82191c69e8d55006a34b41358bcf047e11e423f8c9f25fa3362323c06d0c8e37cc6ff873925fa25ec23e8cd28e7300d46bb823f1931191e001870f0e2207fc2ee85df062e191c70f8e251c521adc71080351fa607d41e9863f0c121ce440f880319b208fc97e8c9e8c8f10dc219898f1c5e191c654498f80da11e4642897b806a0d8c2aa932925fa07744bd826b04da33124bdc03506e20d8c1828b0117ae4a8c5dc47c1806a370c6b78dd11b9e36ec6ea8dd703ea00e431f847907a6182435b87fb0f82572c11084371a16197464849219ace18ec3549774913f359c388837506d6248444f8615092a1aa46e6489f8c2a264c9918c9325f6227c6e38dc31b9e36ec6ea84790866131462e489f86ea0dac15486150c72177c01a83630506159c991897b00d25a1497e898f113e3f4c1148d9e913f00d444f8d89045236b244fc035133a0a54114889f1b0a35dc23c8c06933b36ac6cc8cc9086635e24c7c0351afa08a46d1497b86ea0dac154898f133a25ec6008e17086e328a600c43b0866327a4bdc97b006a35ac44f82951801267601a899d1b11264ebea837106d6322a4c7cd9904663262490c9211acd25ee114823f19192486703863a91a7170437748bb8252072a445c0030762096416482a3241a071c1b09625004e5bdcb2141d1871e02bc0e84563809a37849e893ac8943000c05c9212828b3e6473681811eb103ee00180fb004e02cc0a243e18006)) (q (ReplayFast.packedGroup 6 0x413a302c3151f51001623c863f0d22181421a85e307a61f74bdc92811c120fac3e38005006e3f7c3648f6705f641ca3eec63f0f721ef494688270fba100c33b84ab074e15cc49247038e064082242c65b0909258e2b986cf252248f20f6c1ed03d6153c6c44935a8e62bc2497c1c519160d82101c2032ac124b619980c092430e043d687af23e21dd42d58185039923de7bd81811d650f6e1ed8f188f2b0e9c3ca46c387621b0a473cd4f292909f601a827c91bf15ec45d41d18afe074246dc13112d1088601b822091af00d49da4503807a140a467c393274d224e1d5898890ff11744904871885238420f0c59303c121b601a93c690d717d4b1c4861806a36023cac2b50f291b0eb018cee85fb166c66c42ed843e42a2173d26125090b8e1cc8d7885b70e3c17142d7806a0b9a154c5ef19d50a4601a82ec851f0b443614203ac6e1eb2060cdb30b490046435820300220e4cba8820103fa0a0406080bd10da0eac2eb85c9125a198a130c52b17810306a12820103fa0e4c14080a32ea219242e481ff0bb61cec46b88db0712218469988e70afa1c6c42091f10d9e1b5c01188f71a12233c1d2858d03ca0a4c7fa40238e5641d2008c86b040207f40089751050a479c1cd80a30046030413088de8183008c05180c104c31604b198ce28023080c435826100220d6c1ce820103fa0a040518649051e21fc1c1857d0e3621343da83bb065a0cccb768870851f08040fe88730e760302008c011052221b4496839b051d0a46008886d0576224a147c39f01820e040de864903fe07f465f82f51082212c19683c105fa56b401182d705b61e9c147829121021a9c83e401183fa0804439801084c31924435826101460aa2496c64900a6489c0ff8d311ace0a54353892e85531cec46f80bd10e90986435820103fa0a04435839b11be0e5c4aa967512e1080e43582030552098443a42a990d607fc42f896312920e4c4968d3284c307f41008873117a237c48781ff03fa520c42987811289080e435820303920042101c5d70ba217240ff82010bb6080c06081c107365d4433183b105520984496c6a71acd240ea4187ae91e71504a3d87ae90e70e6c439478b87621e2a435c019126a0adc435892d003224d445e8383120607fc19e88f32ac11e2e0ff820105520a9c337878a9aaf38dc6604d338bae17247ac4cf78afe5dfa679c5350b6d26d64da90c9045e44824dac229048243824cfc1ff03fa0abc114823f1d1900ae015801892c70eb4015493d8a5e49fa49bc3810afe073247ed60129fd191e19e88128047258c4aa401faea2324c00f401191fa191c4b185c90022008c2ed81fd028e4f9a48ec3b32bad1d661cb96ec8c8f030447e83a3065a0e041dd895d0f5e1b143ba91f52b5a0474323875928a2267cba2893c921715ec47d48fd91fa24dc0608345065a3a041c0890b12ba0e741d095411239242e1c0895d2cea0e741d09541121524de49b896381820e8c4b1833d0b020e040fe83bb12ba0bd4bbf87af04da520c78149638746160474095d0926f23f40ff96ed06b65cf2497c2010406355c6ac837885fb0e5c17e46479d02191ca2f4759840607f49a642fd840607f417f875905f923f606083a30bb6174437781ff040623f41968333064e0c8c0a8835b07665bb44858963293a47bcb1048fd87462264b7189b491330e8c6ff40c18746030444c833f125d23ce3d691f123da2512476c0e310552356114824121bd05962bc86cd0a1a5e7a060c5c903fe08042ed81fd02ca23cc0b68cf7119e0e8406086d711b60ccc36788ed19e60af415b82c3126e341c46a88d710c223f41d882a7055203dc3538284818307fc1a280c12b4933ee2b98ce187060ccc670923c99ef0594aa488f282cb07fc1018cfb119e33dca36816507660d1447b832b11b615cc2888dde91db15e44764cfb99f60cb41d0892e9a574924bca4cfb89b23c9c0a8859107420e0c67d88db066632c267dc5c90bb607f447686d50af212dc67286cd0a1a0c0c423811d299d323e29785b6935b3a447848e891e523bda4aed5cd0775252e1c08daa928b3304b0494fe9263163429595b2925f5b8c47641978a4a065a45ec1ff04020ed484b46658a3e360a323c6471fca22f2323cf2d1fa22572118c3bb293e1c2a00cc3ab003103061ad96ec803317242ed8019284a1b5c0608e8103fa362c6ea826b2e32391a060c1fd284a17242ed80190dae3c0c6c58dd503fe08a46d8401f83fe07f400f8dcb1ade08bc6c8401f83fe07f411886471b0100662e485db00320e4436b8e810181006600c86650402080c1bc81fd1a5609ac6994019a84a24c464785c903fe004410080190bb6080c4a283790052007c36b80f7054e24bc7818dd31b5e0a4c67d49458b92176c1e286d71e0624de0ff81fd135924c633283c7129624c44a28651126d2506393868d0b4d24c61c88931072a23544a081ff03fa098a4a0c1ff0402080c04992010d52250490f82a91082162c49691ed074e3a2a4a5c3c7072207fc10085db03fa098c049962b21561aa415490ad12960ac472650ad840e07f419b86cf212942ae0fe81ff04c63a5e2e885c90c693a2ea918724991f19946478e9707223a2c2e481ff0bb607f436b8d069d1707fc0fe8f032b3e09ac745823321013a5e1e68c8f8402080c74b837903fa07fc6474e97878a) (q (ReplayFast.packedGroup 6 0x7fc0fe805d04c617442e485db06b60d8c0158639010e1b542818d068eb3255411581ff03fa017413185d10b9218e40438337049108ae115887503fe07f402e8263104e00641c98f5b0d565d42115c9251fae0174492875900ba2494132801103fe07f413185db12aa58ac3b3833704564252492c01910e901761a2805c8daf21b436b894c921f07fc0fe928a8daf0ac4008405d803e01744368011057e2604158894d121e255410385c90bb61b5c4aa90850da225c2487c8270d5222f61d89602803f209c2e880190726007c45e48d7a112431c117911e917b209c1e1802a80bb0174458c1ff03fa21fe7e58fe3045a39aa02ec05d0ba217240ff81fd010e18e4945486d857a0042413c82700320994008900e904f403c3c5c011057a0ac443a894d117a1e2c487422b83fe431c11590ee8fbb149cbd147bd8b42558a3b3c6cf12a91d7639587558726595a39fc20705c9181e3038efe8e070e3437ed0a5108247b4a8046c98b0e181c5ff4605936a3f822f4c3370db1178e1c694d70cb651aa2adc57328ea51ca2acc33d1ab9151637380048a071b344b8437399ca387c420431d8af20c6ea27979685db0544af042af8a6a49fa14fc5731be509260ff81fd055e267c7f9407da01e39fc1198ff880e31b9ca4e85192895019e1088d7280670c7418d8378805b015c04a873e800b00cc831802d2066001421a904e804b22c40f74005804a001473e40258066336483140058066418c038800520d601f47fb803320c6357c6b0803f281e403465a827904960c2481040058066418c0169033201a093411a8241049639f47fb8fdf204200147878c87004a249479e4005879e41cc033803320c6357c6b08df9054241bc002904108a61bf2002d04f0066418c01680052065019e80680671cfa00cc38140678066418c03380719fbe09048064067849201f47fb80670066418c016803f201a092c038902120b20f3c9e4865d0bc216f42808c62849301f47fb80670066418c8068249048201c401f8fde8493403482c824900fa3fdc40e84d92ada019c0ff802d206600cc83185e31abe358433383b1011e02340b6891701ca3ea427f8f3d00ae12f43b380271ece32341b942498066418c01f882683a70b3ca83407d8066418c11a900c80a34c3c438403380663fdc3ee805100fa39f401690330bea00fc9e7904103a6416422e82491ece0a7c0d783cf011e18e483980630c22381479e909b20dd0a7e03e8e7d03a641649ed8033064d092603e8e7d03a641649ed803327e20c9a0e9c2491ece4fc40e94249a09e01f473e93cf208201440198ff7005a40cc8b487c7249a33bc85341d3a0420bec6984051883a01447ef85f503a64f3482041d3805a1b2203ec0331311014646b8033849239f48278d33049239f418a8fa900a200b48198437053e074c7b3803700fa1d549268e0520e600cc78793d71ab100ce01690330066361c7ef429f849239f40e98f67031a06043029020849300b481981d31ece00dc6af886d1fbe092414f900d1e7a3c3c827802d206611ec13485e901fe1d7411e87bd204200cc9be843320b10a7e1248f0f1abe21b47ef80672ab2074c7b38fdb201a41bc8278269005a40cc34a8007208211549a880e5053e41640d7823d20410a7e219933a849300b48198d5f10da3f7c2f680672ab20ec40e98f67007609247ed829f01ee32a499293990112410420e845d02be41647d4805f05d9092679e803b00ce55641d881d3209e0924281904108aa4e5c2ac45039f52015c01690331abe21b47ef85ed00ce074c7b38401083e0bb482c845d0a8a25a2176c5e10ecd09266af886d1fbe0c5417641d383fe357c6b0824909b2356c73e887f00ce00f490790592ab20ec42f0810f033e140c700831b004e0a2c8fb825f0ab60de405081d3019533be23c847b20d60fb4787424984924fc47ef8d6f2ab2019c6778e7c9adf413c016903304924fc47ef8039062a3ea430b8d5b1cfa21fc32e81a920b2107422a904100be10143e3924d2b964a6c835907319260bdc1a5861b0291356e12493f11ab333bc7ef4ceb88f2572c34693ae849340844b482491cf925a66af886d1fbe0bb6810823d201900b66758e7d12d2418c016932f1fed00b6806802d12d2418c6758e7d08b64d047d482291fbe4fc4176902092d300b44b48de520e525a64b48ceb1cfa116437e4ceb805a33ac8318cef1fbe4fc4699d021049309248064d318e0241ca677c23f201933ae12393fb1fbd1f763ee8fde99b3093480649698e7a00b237ec6fd20b1235e3ee8ff68ea718046f1402d805a4032038c24b12d100b646b8fdf0c021d4c94e802d20c61d4c82c88d71fbe01c41e78cd880e301c48314cd98dfa41ca3a9c7531cf924967ed906e91af00b41209062904f09047ef4753805a1c0e126906280e31c0c82c402da01a00b482093c31cfa249411f8fde805b209c79e805b201a17cc7b38cd90c2218e42008d5f083a116c22b8e7d20b200b4119818f1fee01f43a9928d080a1784038831511ae408411e8fde99b34234413c82700c601b473e89899ab63fda4b4c5452041209e413900c924b113492c4827904e3f7c4928e7d1abe235c1198ff6924b116c92c48278fba3fdc492900d104e08fc73e80410119209e806845b104d2496072976a904f08fc73e47dd84524032364d033083e) (ReplayFast.packedGroup 6 0x148448a499b8aee164c64948898a42266a3e8c889191a247c3e892c911dd1f462c981bf005626341e983d907aa0f5c2bf83810fbe1e7c44187730fa221043c097531982028c06680fd00f255e422449718b261f7a444c88912e2141c298946d1a3e248a698c3f907ee002cbb44971805614ec4448507191a552448f4905a7b2133a444c593037e0f641eb88890f5a15f43ef48898afa164c0df83d907ae1f7c4b8884110a6321c6cb487ba052414c98e903881170104034808a89ab129443d44c387a60f5c261402b9a6213541db88890d1224ac0158904925714bca5a4889805634c4495859711121354015891f191a141c28685250b6e16cc491889d0aa6102c04395930d521192698d68b1111347e1d18d0e87a31b441e84c6987a60f642bd812918d256fa687c3d907aa1b9ca4e858f2be12416491891f0a1a32321fac40b2ee24c7cabb84bb097a1aa4b54850307ea03ba444c8830056219c48284d5191a1494286885d11124b0c0b3894f8aa23742482c4d50a0e323444144d5929e13546878905110633b42868525111236f442e4d0f89aa34244a744d5920a00ac2c0894f10ce0f4c1ec891f0d9a514467688470a0e14943f4889d09aa021c08e813103760d2448649058056253c1e983d71a1e219c46885832936490c48280a3123215f4a6b865b10921f542444d0f929e342e3c583af1a1a218a677c50719db16041e983d928a21b349504ceb8e56599a4a7cceb12f2163c015891107b20f5c4a788e1037a16043ef884128a225ca4a7c6e70b1e0f641ea937f0a0e07c4271894f248a2154ac44ceb881624f401589110a5e4dfc470855119da25ccae488ae89d30f641ea86e709d11e1e19f89a88a9b06fc1ec83d70a9a1e1c0f14cc599162ffe06681e51b3a1e1436f88592bfa150620593352b2500ae2c9802b0a824b245ff8ceb037e23644774bff837e0f641eb8bff198a58843c08e4112e60e0c1d0833f196133165ff811d19d651040df96210f0233144b84bff8a822ffa675c541037e0f641eb85810fbe1e7c3b987812b5a58845ffc3d307aa06140c090292072113c73a49838b0616ca46ec33f2dc5226e2be86511be500ae5ff8541037e00ac44d85b70e56164c4b983d907ae15e428687df12f2210449e94510b06238244dc02b113523661e983d907ae15e4366940c9137165c2c98541037e0f641eb85b30ada160c3ef879f19d62104429898319de0e241c788dd11fe226ca6c8e3511b133be66c90a5137d260e4c18ca911c133ae4d088e9071e3362015c541005616da66cc3d907ae15e4669c7df2bc9324e1c181bf07b20f5c3ef87ad10825584380957480572ffc649854124fe15b42a985510b2e0edc3978cd30816564c979881909fa1aa433e86792d5200ac18c863c99a706fc1ec83d7136e33942c994ae9927150493f856d07420e0c0df83d907ae16443ef87ad108255d438083ba97ff2ffc2a083d5192632344db840b207133262c08cc58afa23a2649cc93193206fc1ec83d7194625cc395893d137e15b42c185930f522684477884b1953194465f4ca3837e325264cc1bf136e32562c987e2992715042db44c38ca2130a646c3d307b21b342bc92a119c9322e2058e28990f0e0c1d097a08a83141c29785350a822ffc46147e38af21f8a5ffc59107b20f543738c8709c5150629785410fce2ffc28385910a86321e92288552f2d2ffe28383d307b226dc4dac6cd0af213322a0c52f0a0e1fc44da85410a8615e44db49b58a5e164c3f88507037e150c4db87e387a60f641eb86cd288e1f8a2a1c3d907aa055c27244d389a6150c26b499f84ee0a424c4c25906ba0b3c1419225008a007a49ac93515d126068f891ed1aad25c61eb83d90f3d25a628f94731326212c2a387d70cc91b26037881a87b73cac1ed46078d92181a4aac13709411ffe030842126224c3c3ff494d80865a0c0a349418b3217762ee81ee925f0b543678669203d24961d183832f4615cc1dd86fb0e02513cbb3490faa5e330245ec2c92e2122c61cd81da8f671ecc3eb87ad23da0e8c2c5857312820a7a456c0e1055522a645488ad14de04c456448ad824e04ac59a48a996362abc0948c26911703dcacc4011802224ba43ac0111b3d21b60088e20904f00446e148018022392a3c5c0111bf51d9e008888a8943004425040fb802203ea001c01100051d660088d7c85c7004417146d7802235c236ac0111ad51a0e0088d468cf700446a1466380225f322eec0111a79176e0088d1e8baf004468745d18022342a2e4c0110d050bf600882fc8a070044669428b80223322077c01101dd098e0088cc48493004464c422b802219ea100c011192907fe0088c8a83fb0044651405d80220a2a015c0111001009e00885dc803f009c008c90f104e00442e88c9303fa172431c841d1d2e1aa47e588b12002401c804845b19d63ff200cc68d0d2e4472008c011003e1e2a008c1ff03fa098c41385d10b9218d435488bd03fe07f413188270ba2172431a86ab00560804008822b067a0cdc1a088a900ba22b2008c0110dae099400c422b849207fc0fe82630ba2172431c845b083a209c31a86a90d56420c87590e721da33ac872405da3ce0062015c02b10da0174726402b83fe07f402e8263104e175c2e4802b04560064ba886ab0cc508ae3ac802b03fa0174a16402b8456)))) (q (q (ReplayFast.packedGroup 6 0x5534403979507a6230a26ac02b0b160b7c2ba83d907ae06f429587ca87a7141c244434987a60d24015858b05be15d41ec83d72a9a06f43e585070f02214c48894ff09be3304b108d970cde25e4267c0cd02a21b7c3f143d3ad1621dc1a4c02b0b160b7c2ba83d907ae55340de87cb0f5e214c1c083a32ece1bec1dd402b85be00ac1a4897d07a6231c4dd852518d10f4e01583d30b26163c49389c12d82223a1e9c02b069225f416f833d07a61eb44d443d380560b7c0de83d907ae1f7c2bd89ba869300ac4dd802b111e0b7c0158349118e04a42bd83d307b213543f28525099d135601584d51a12249a433c0db23ed0946315820704a11fae379871886931b3416f838f0b0200ac1e983d928be59d4a29811d12ce211c1a487e9111e1334283852119d226521eac09b003d0b7e01583d50fd6249c16f89bb0a1a55244e047eb87aa00ac16f85931112231c433897d0fd6324a444c3d500560b7c29289ba90cf0f5401588f905be141c1ec83d7137614344e08dbd124e06fc2c988d91c8204744298c671b2e15442a794a089ab06fc26a47f3873602f40ee47e3aa7a423a2a6c51d123d0f5616f83d50a8714442a144df87b20f5c0df944909bd150e28e89b689bf0ea426f43d585be14741ea4541812e06ccaaf803b003d130e09f93cb29f212840b5807f03650f561ea858b0ae600ac1ec83d7098625cc39889251ac65472261c3d907ae36f448f81bf075215343ef879f02a22104429923d0e4a257c36f88ea87ab0b7c29583d48913214c241c7250e4e1b7c337854087ab0b7c28e88be85bf120c2a182df0fc50d461cd948085bf130c2b9858b07a60f641ea83d70fe612243e585a506a2201c8fa87191a72352469f844b2e524964694873d10ce33fc16f890c9107050c0774489910615cc2c5848891075e8c4b9487b93861692261c58b098626da244c4890b491f8e241802b138200acaa489270b2606fc01587e31375219e2ce83d307aa23941d797bb012e07bc3ac8047205213c48124863867224ba42ec17902da22723f9c3d907ae06fc2c687ca8fe312f40b8813b2735150e01588f90fe200ac47c858b07b20f5c2a1848311ea552446847f18ade23ba241c483005615cc3f5c57d135505a60af8169094107b60f680db81b6035400f47e1876a098c0f547d181b654fa2a1c1bf0f95142e1d9927a89d315cc695923c89cb1b9c3f044c39b0612264448806888f04ac6a1402b891215e42728489088e00ac27489910a4234cc64c84c289d31224286848389060d5468744e58fa2139445784e928da2442274c7d1075213a2272c7d1088e25e427288e1037a12242bd812907a600ac4b6850b07b2133c3f283d907ae163c3ef44e58912111c3e88979005625b428583d307b21fac27287f10fce26d2272c4470fa225e42c78489005625b428583d907aa150c272891102a2166466547eb8b0612243e8811d025642444ab4489888e26dc244802b131a247c1d4899a8913122468587d112e51f8619c870889d3111c4bc802b133625b2261c8f50f16248a244c7d112e600ac24484c30b1e06f41ec83d70b02120c3cf851510a613a23e9c6290e09130e24481bd2f6605442c084c289d35e5c48a44c387b20f5c2c787f309d1122622389b689070f641ea83d70b1e1b9c9ab44478fc2111c684848888931b340e84447888e130c2838ced08921f8422384c30a6222fc093942512bd112622384830afe06f41ec83d70892247c2c987df0ee656b226ac3d907ae25c2244c447090615fc0de84c30a62141c1e983d907ae220c42e95490252219c26789710fc9120e4d08449888e33bc2614447888e23a43f084470986141c3c5891919462682223c4470fc21654015844910c613542c188948893111c3f084c30a0e165401584490b065064633949b0b6a028c08e872b0906263425289be89070f4c1ec83d70aee133c3f587e90faa211c244865129ae251a224c7e10986141c3e888ef191a342464a88d0888f130c283802b07a60f541eb8447130e23bc47188630aee21ec3f587d30faa112424180792635261e3f0802b072a347c1e99026888f1f8426185070b2a00ac1e983d519921fac3e988e90b06261c22386291a2226ba44acd11112933262618507199221ec4774cc993421f842c18c67023a130c28383d307b226d62bc84ce91ff165468848898fce21ee1e983d913691f8626187d112e6141caa48ca31221130e26185950b661f44015896d0b06351c47044c38986160c97844c391fe21ec664888909861f8247fc87b005623fc44484a51a12238c0de898d122a0e3c2c98cd891ff21ec01584d52a1a225243dc5b70e5626bc395802b130e18a443d802b1a7a261a43dc3d307aa21ea444c02b0b6e1cac4df88ff111233b26a3c9731a67148467647e18fa2323401583d307b20f5c47188e910c623842528d0911a2164c32887e0991b06f40df886311c2342446847d19a661f446464d438da2134a646c9a10a42323269ec521134134ce01587d1130d137e2a684df1b2d347e39e93fd2f49266e28a8d0e8fa31f444cd8d331a3e55244db482787361d3c05b81d9017e209a699cc8d13371f444cd802b28da34ca4cdc7d100562634441852d0a2a22fcb6089b68fa31f444cd891f0056263428a89b70a5a22fc2c9947d0ada324a699c5210a4a22d24cdc02b1336) (q (ReplayFast.packedGroup 6 0x57409b802483fb07f446c80170d021b0a477c387039d23a61a3920091c749745e448e18d9e1b3461a48d987365ac2468d23128e5233e39692528e871d0c3fd48c78ae638542d348c38eea47aa45fc62b066e1c32452c38d0b7d22761c688298b1616fa3fbc6510ca62f62303c6810d62181c35946778d6e19dc41487f6911f1c3c93548278236007a016c583104d00ae015802c824700ac0914009805600223fbc02b0fed1fee01587fa8ff300ac3fc474380561d0a443c3ad07260964995937a8c0f192402985ef0726233c12c885f0cbe185c013870f0611161e30385868a870e6c2a142cd8b02388a076c38d105d039e12c839b076a070c33f82cd2af608ac1568e4501da039c443920c911311c4adb48878aaa0b8a42ec66920ad1b6e8ff811d0d8a1b6a42dd5e712a1215e1c497bc90a330ecaa88b4c905f16fc62842dd85ba169a3f2c39513491f7e91e8b2087c3489414083e105a209f23d9c45309351e7e2df8ad88f370d0c3cbd63710091e462b9887a8d971494366942f28a1150e2c1941503b2010c1604143873250542c1909102860b061d98941012e214214ec249131104b6160858b14be04b4502854313e20a743cb45438582162c52f812d0a86281235dc3a30576479471a42c1825a281435d8a5f058227c42a1c78b14820e8cae3854313b50b063c88a410d9629841d18889142e04b450282c110a638d4393925b144d1b2e35d8a5f025a28143658797a8da276a365c02b025a28144448a172ae2289c1d1838f0b0206f44438a530f0e0cfc0fb95c90f5e257417a88fb2c0e1b2c363864d08ee047c33a87f90f361e7a3c8c88f0d76297c0968a05075e33ac53081f1144e0b04b63476d867e0302264c2bb0f66132235dc76d0d7629023b6ca590b7e0e24a128a348d7704b450297a32b8e20ba2dfd453249238621a7c68f2b2d0b76245892485830e3c8fa88d0853b572452c42998f5a201442083bb2b661c04b66412d825a289c14c8a612a02214c8fa829d114a28d214ec29914c204b451386712aaa540442991f510b61ed42648a4102a2215c3cb82c10752294c852834f053a087c668429980560b040968a270b260ea40df888705ba2904aea8d9b07061eb43d791f123da588466087250e4e182414c867306b2042435d8a530afa5a6caba85e50b7e48f43c742dd85ba27c4a378a5314be15f42c98cf9105e16943b6880728ba28d216ec12d144e164c1d482dd23e247b4660872705321e4216ec2dd07261dcc4208ce32b5a22948ff8cbf0146047451a86c50c920d0c96f82868f230e3c1d481bf0756135451a921f241621044ed87a7068e5a7a26ac3430fc90b7616083a9142e135452095ed0f5e47d416e44d5942e04b45138593071a135453086532a021e4442980a323ea32fc2ff89f12832297a26ac7df146a285c44489f128de13523efca17111227c4a378a5f0ae61f7a3f2c3910592364c1ec42c1858228d40968a271302210445242c1825a289c4c082c1142e210416ed4d714a50b060968a270582298415d942514810b060968a27058227c4529857d05ba0adc52042dd825a289c4c088050b2651bc52f85a519f220ba160c397025a289c4c088410ee6338cad68cbf23fe028c08e86490d8a0a1c1b68301056e0d0c520412d825a227450b82c1057e2982160ca1705820b744618a35115e135652f857309a90b063f28a610582153452047e591861f9452f857310b9227609688bf146a0e2444e8a61118e09641d69681108223468528a52913b04b445f8a3507120b7444e88c7948209641d483b12d021eb4b27489d913a22bc52f48bf85ba0e6c0e0854d148222d41618a60916b09641d882a32afe0b344a4822504910b764f888b51482164c1d488c7142e096445f8a3523aa1c9c33788d1105a0b741ad89a92d021eb2468c781198203341d882ac918f22d4461c2bd148122fe1c0859307520e5c41688530f021ebc392962107761b7c0a8832d27a922d64f888872c6a285c2a68a3509be133e8f89621099e330226fc5810ee621044d18cbe825b137c0968a3514820ea41be83bd0f5e47d4452d69314a504b609683950382137c51a88a514be22bc53088b51c4e285a45ac3ad04b255fc9bd8d35061122be395861a914b137c0968573146a135691e91f519f213544ed489d8ae60eb412c8895ad02525a096c02b09be28d414683a9110e27c41c3889514820ef43d687af23e21dd4b108cc114a615fc49b9753024204b4016489593e258d4447ca1711135d1452944df8752153452095d50f5a0ec4164941f065a137a43bc7b32ba921761d69229105e1db23f2c3910e560d0c9d347dfa76e1db61d496d107ae5caa3b4cd411b5115361a196148a870cfc26fd6e314b1135651a920b13e21ebc403967d1262290452f9441023a28d419c86cf106a1db452c86690a4a1c340ce824d2015133e01586cf00ae482c90f945f1096041409683c102b6338c9c5876887b31e044298d972c420f5e36f815111d50d2625096ae85bf1dcc402884119c655e42d341f38a0e1f8a015c1f3069200ac2c582df0aea0f641eb954d037a1f2c283878110a6150c6de854d07a753fc66096211b2e19bc26741f389aa0b7c015857507b20f5caa688072f2a230c1e983a9074e227442e81f311490f4e26a82df005615d41ec83d7037a162c3e58527116a) (ReplayFast.packedGroup 6 0x14c66a8360918747d44614d3faa16287269cd50b13f515060b3979d0a8125a61c785be8a83059ca1285408e3f19bcaad4541910615cc334858b255a16946008805100e47b48fa95491a721c7c2a08d6912d20a5c8054969939e28944b48a1c9a7b15844c64d39a4e253fc1d389f89a6b37ac8e74d338b1a16fa695c59b0cce0c5c18a85049a53411c7f582352001230ea4688c28ba315c42e84d1f8ce232e2688c6712ef9343e126823321c11ce639c8c909a173b8c7e081811f1133fe34c91c699df1c3c124894890531acc358849b0bde102c20a863884bb1bac376825c8c83251c4144611990a0a022b4c6410c2215a2676c3ab111d0a76111829d07ba0de2400c8cd04462002168c68105a203ac9664cd58c923352168c3ad04b20e4c34092cd10be255c0788379053b0b44112829c99d71b345bc430d9f2e08cc7ca429185220a0212ec30d04b933661b6811b1909191620590a30c8933469b1959299974fec9e046938d26412a664c6f9000932f6a858b629947365c53e44bb99c629a2147c4bb051d32668fa877519c6521a322c59b1932126c97485050dda191264cc40b26d9074e0b981d2851f1bac1474c95a47a30b2649d63f050d32368298fed046a400a63fc389164931de9758e531cda064473a48c98b8235ea265c8c920ae132c8144c69a21e27048dc869323852706347869923751e260e2878893372dd46eb8b8e8e731ce465346879f023b5c0c08fbe8c8b191434345fb850e17ec14049578ace564c1ba40a1803e1f84050425d84ba009a414c5331ba11c76a75871c846f111421c8eba82cf059c51f851d046e27a4aa489fd0b1a360ca8b88068ef755cc92846d5871e20a22e8c4a712111406332924b1b1d098e22f804108c9059e74989c102ce359c928416782ce141c11b90792a92162c2d28807102247d43da82630742321cb9541678a021b7c749905b133608dc4e096f108161dec2e8832d02ce550c36a81b48a033a4c82d899b2de2102c28081670ba11dee4ab877b2ecd0b9e1fb85fd05cd30762a38e189823168429f9044937b514428e89bc95b315d42b78b2a94c304c447d49798b165eba2e8c59b0a0e220cb6f85d11c4a25e252fc1490abe3da21fac40b0b360fd410080e92ec929665c7851f1505123624684ec94a7294c52c84231b29296681d843d1ce1294e812902b086239ba520c6f5239528d692c8284944f0d6c9d04a17838a57ba502c1b918fe06d24f8ca8d0a3e2e8a2afc55f13de27640938a3293b7119423085f307fd174628385d12de1270e956901e937f0e6c0ec47518b1a1d424ddd2e90a0926d603c819c8ba3102c2e849878a3a2fda4bfc17b02e6007a4bec6cf0d9a30723bfc52b13ad1506501947313f508de2a082370b421cc42b996f112fa550c2c585a5100a201c8f891ed23ea098c6cb94ff2c421b7c33781510efe0d1448b83270cce54da4bed6f10b421cc470b4541846e07042a085332a8625f40b6840b18225b7c97a815112f125f611b81c10a82550c2c585330b421cc42b985a5100a201c8f891ed23ea098c6cb96210dbe0544aab87f112fa19a44dd497d873604fc9e589868fe315449e945418b421cc4ab9854105461dfa2a0c5731a46220c2c585a5100e47d4131880523da47c44da86df08165884a7f815112f908de3f880cd0b421cc411b85410efd1fc644185a10e62385c11bc40b046d15062b996f10fe2162c2d28805100e47c48fa8cc104c7280c67289fc846f033413182370a8225fc2ce91fc92ff26fcb6f8d9d0dbe25fa4dfc6690b421cc44ddd2ad23ad1506131899a846f098c2d08731137602dc05f823713364f2c4a38540937753e44cdc5a10e62416c441c51d0a562762131c5a10e62098c3bfc669137d098e06685070ae6220c3bf80bf016e1684398839b046e076413185510a9e57823bfc15113361dfcbd189fc84c726d413189ba846f19ec031806d1cfe3fe411b902305e608b47f048839106270633485a10e6226fe956907491070e6c0ea85730a0e033445885510a9e220c2c585a510221ed44dd86df0a0a05443bf892513f926ee2c585a5100a51841d48c9b13f9220e09d8882936f0b2419549b59936581450f49af8d9a1342175c03505d5266e05b899a9357124cbb84969825625a24d0c5612b25266e05f8200932b154c0504991a6121f8a4c6c4930a0926260b68916928f05ac4a3498783ba1f8605b87e092fb19bca9b49798a021b7c6ce80cd2aed25ce1cd8551097a22c40ec80bf029525c66249473183525b616a87312d2d098e2ce83b523ee07bc0b8826292cf14745c247f18ae655041ce954302ce167446c87f1240a04fca7c8551016e150400f850700de5784b95495f8da62e5a4abc51d13dd121e28e84868a37128c28d494782c2007a243c4a70ae21b34328928f108e212442587e90faa1f5c2d185490a8e121ca728e489113104c23045d1813e05ac98f417785020a142f7942881df1fc4acd85d101de05dc1008c85111125061d68e0c924f1bd48264923802e002c0a5491f803a04449fa4919a94a31dc56f49158a422446368870c921b1dd43d7967c91f3529466e448b891635d247ac52b19791f8605f801e841b0e041be8b208417082c106874282b7056c3b5c76b00111b0e2ba8571167d00961da82590736236401287e104c6175cadc91f6804b))) (q (ReplayFast.packedGroup 6 0x1694402880723e247b48fa89a12c42365ca8581510dbe23ac5f44201891208043ac8261139d1d662448201074e1c7e2c5838d29ae196c4208bc123da141c241975a89131c7c14f82011a1215c43ac83a909111c7e14f82011a120e9c24446d7932a1c7a244c58b0ae20e34a6b865b108247d45e091ed03e6141c2418a588403080425185710912059c5058a11139a0e9c2cd840b02ce14ac35696050e3e19bc36f89f712ae556cac985b9038605e469e4489853e12241008d090ae21b5c3acc58b1b1216944d088068daf34242518571075207cc411899b0dae1d624cdc3a9161e2ff453444898402122414f46d79bfa02f42a986d6932b162c5ff44898912128c2b883a70eb334244ca858b0b4a201c8fa950b0eb21c7ca128b528eb350945db4489894615c41d384891bfa02f42a997bb01fe040c01e86d701aa1d6236bc58b0dae2ffc3ee46d7af76040c01e80ff00c603349388d690cde564c06c899b00061b5a244cc111a12141c1d3858b0a5614746688a5909122992668ccd114e51226411848899a315c441181f29823162c25185710b4a201c4118d090ae2162c2d2880723ea542c608942515d130462c585a5100a47c41d392710cde581436f972319820544066955b11d62c6a4cac52b0a3a2a5a14ac6cd1605080614a820102ce15c414f858b0b4e201440391f5118e542c1d58bab06860b24a0f954916a1225e93c89e3112e283214dc667053523966c590a516fe246c57b459d819a0544b0544bb88160bb2100cc11053e0a546d785710b16169c4038775132a36241d7859d11ca03540f78201010a39cc08180a30172010c25d818f1ebd26868fa9549284a32f24cad4251b3d0a566088571052a141c2c583a70b4e26544024295853e30442c585a9100a47b41d387270cde0eac6688e0d052a26846954cd1aa92162c2d4880523da0e9c393866f0ae2340c36f880723ea36bc6688d95075650946c84cd18b36102c6684daf8ae216342d3872910092c5e4c09000961715c42c685a7100e47d40ef8b171952215c5854c7f871e31fa6d5c66124dd30463ee8c109b3f16a440391f52a9232f252cc52714b1362e1c78d8a9b2b0c5414a4d91a9ae48ac5728b53123629ea6c5c38915d10a56800904b052a3faa5f8cca914cd2dc6a6b8a9c962f2aac2d4880523da47c458b8b71112e58846cb83d717e12ffe28396eb19160ea45ff42eda3da47c42cd95392c42365c2b082ec9b1314ac53e4d879b722792688d05b0fbb14ac29394f285a3129c4ef429f9a220b4414f82390fba2b1a6b7c5bf15a132060c18c809ab72d0c2548b329963148c6b740a1990a02821a4c00f069124862ba8920938300dc9a442f98d362702175c2f905d5181e3958606888f149422343cb8a1e0f2a551c583055d222e0b3812c8117113c04545eb80c6222a110c5eb04410a469bd8259075a0d841c9829092bb0e044ae47e3874232c23b3c3970ecd14a656384a915ad0fa647a8aee853f0a7c168857107460e0c2c58528853f15c41f484a3053e34445518a8329e61f8a688c2d10746162c1c197a30532141c4cad1ed09050a7e1688d5b02ce273414f89ce92f3059c509476d87060302322c3830a5314ac3b642d18c8a25e44ca8bf517062af461f8529074a15cc2d08d692da203340a886ad2c0a19bc36f82d0932b25e41f4864509462e044ca8bf283e716344298781100e365ca7f96211982169436f866f02a203340f9499589462aec2d0852b1262201439889810a7e44624bcc9791ab628f24bcc3e90c8a128c6ad8a3a8c8b15cc1f4954912f219142c596d70b4a201440391ed23ea1ca42c585a10e622d945c283a70d9a265439346458c8a129c5fa8b830a5634426c1ca0f04c30e3432d82609b032ca46bed5c918911ca61d48728902b0e3c40a88068fc70e9c2d0960524e235a43f196d09377166c4dd4d798b4214ac3568d692da258143f1c66f019a054436f87e297fb14ac38f47298816166c8f891ed03ca078c06681512ab64ba433787290a0925e65508a81074e5b5c38fcd6924e2033438f46ad8a5649c2322cb8b17fa0e9429596d11ad2054406686448ccb199462443e987d21ab4aa4974b1af225e26bdc6512d3535e6ba583a30b160e0c2d388110f6a42c24bcc97914f935c64038d71102125e62c685a7100e20444bc8d71a3ea1ed464346ad87d255242c58bf515422d941d4857124e6169c3378807101247d43a586ac912347fc35b86568d5b1684398852b17ee1b3494786490ca22ff41a088910d59195e6718cbf0156029c32686570e8535be1f2844687d315cc16e85730b16169c4028d6f13021ef21f3c3e907ce1d0a17ec50305f935beaa485a1074e24249398b8b0cde1cc488986b3052e0a547a3976b21b135ae4c091128fc71f8caad853e85bb162c16e4d63820a00aa14fc39f053d35862c685710b4e201c3ba880523e2237cade80ab069a1d440f181530055357e5758e2316e50a2618286490511357655e88c71525356e0718d229ab336947118bb4853f0acc32d829e9a930e5c4614d25856e3492149c29321a1351e3eb96eb0b45350e07f810301be023a6a0c1ff01fd26563378cd7251d121e1cd84871709247ebb982628a8347dc1b389951b3111be237891e85a314fc3f1416782ce1504168948a853b096414e42d182ce02c42a082d119ab) (q (ReplayFast.packedGroup 6 0x2314100410b815202c40f980a9021608040588573043e201440391f524ba08e45e28c4f24222ca210fc58d0035042e0858d8883e70fa45c1410b815208042d087311aca55cc6c840a9815202c44eb85a10402042c05480b103e61f9453841f3816202a410088c5150a0ea42c5810b11720a342ba81f31a3a169c3a88a95100a201c1c591f10eea07340e796210062358a0f9c0b1150a1b5c29440a9840207c4100810b075a1684467858b0402042c05880a903e6042c295858b0162080410f84a905ba15d4128879b0b490b760588d5b167a15bc36b42518b1602c42ba8da10dae309210fc52b0b162d0c2ba8da10b4a1e6c61940a98b1602a40f9d4250eb102a6146852b0b522014403880b23e247b4b1b82dd0eea1e34b108cc1128a0cb41a18153043e07cc1288b1d12b22ee42ba9787015200aa128c91b16020afc1284469857e5a720f9cb43123630ca085c0b1040212e40858a85118a275a085c0b10972275c05882010972162c0858a7104c22a541c68d6e821702c410084b9075222e41d6828d0aea03942cd868129aa1f2c0f9925708d22b1c3ba8a952a9a149cbc38d692da202a4085802a899f487c2678840897308040f885731af2162c29584b90b491b5e1d486d68ff727b47118a308eff2bbc7118b768e7f1dfc58044b98162059c10087fb09710a7e2b9829e8973201c8fa880516b2542cb1b834317710b762c5854d24ba1d62058c20103e202c2168c339070a1cfa058c0b105a2272c16880b10402220c540858b0ae20b7454684a71af6351c42542dd8ae212e416e8a8091070b4405889cb05a202c46bc88830b862a3425386510b421cb48e3488384021684b3f44b9894612e454147298102040238fc6cd152d0b4605885710e3e1ca444182d102ce2642441c0b10e3e267440287290402168439a91ed29fe19bc2d082ed0f964c2468847298e3e02c439482d111051ca62c6899d100a231c25184a70e522b3a463c99d100a080440391f5075a5a0412c858d0b422dc446788c717e126762c685710402169c6d485a50946141c56780e5191526461d4858d0b4e340c6b88d5c910716342b885a11322169a38fcd790162059c1d4871f1399191632d8b60816302c44418645100e47d405881672e751e7691e8b528c8b20443da880523da47c4058816704021914b108d9702a21b7c2d087311b061e741c193d5065a5d32499c3b12569191632280b1072a08041d6880523e247b40b385a12c42365cb4081510dbe097c17693090fe24c6244bc9e1015e27da322c0b10c8a220e2c5857111061692322c0b102ce201c3ba97210b1a225c1d085710c89225e058889702ce360a44bc0b1112e1634403880502ce15c425194250e52325c64c48978162059c295858d284a225a439c0e5260502c605888730ae25bac6ba45fb8f12052a243c3b103820e6c12c80bd244a17ec44782490456539a058c239100e21cc49980b1133a47d4a6b848716a9267643980b1040233445c543e1876207041cd8259017a0f8492b429d806a0a72439c58d0ae221cc00d49918a0a2012439c8050b421412175cd2f05d621ca282d1ed1b2e1b7ca7f866f23e258840a88cc1019a264417641dda3da365c36f94ff0cde47c4b108151198203344a283b12c6e088cb40954b06960d7c33d81d3094207742a8854f0fe2141429f845301f924861c089f1124255843b9818b133932b63ba8aeb297a357a4f8d1e3070224840c89560926736546bc80b1126632b42c589f0995b201c3ba971d067e32b2499c2011b2a02c46bc8d9f10221ed440387750b421cd41468797201e0cb44998d612ac20dfc1618b089ac32bf415f8b30926736944d48bcd12662f1c2538d6093e315c44f84d9f8b1a15c400d4d95840202c42d095731af21cd46b28d9185461e724f8cda913e216926c4c20101ca166ca6a8ab181fe04042388ab09af333441004cad8a56162c2b885a5100e20443ba87b52e3a0e8c1dd8cad06fe2b9269ed27916a933460728681020203fc3e59535182300ec047479d8696408c36cc3350db102c63ce8201075a304405892528f3b08041d68c111c1a039434093752ab60404155865d18cd098612c879d04c11f2e072955a8f3b02f4148478f857e5302326ce231b4a2d4a25cc0e50d02556a16fc38f0ae20b7a23bc0e50d0220a212bc931100a201c8fa94d72a162bec1a19636823f482cae4838f2e8a06f429585710b1a24c440288070eea47d467181cd23fe32fc0538477023e1b1c32687cb0f3a12e412b878f07521e9a608c2010b423044396948b288a0e442e1906d0ca2196c4bd920b161130461008a5917ff0eb407286812a962ff607f8101156300ec0644a59875a268612c9526933750bc91e41e78b36102cac9955b0b72079a4c6c2550562081c2f141e78ac203340f3898c932b342454647798a061ac216cc38d0cb6369405787730ef256843d3879305b125e6158969c84c30e5405e887329265eea100c20104c21fec4bc49078b1616fc5cb47fb871a162c3e6c5bf14a11dfe7118bb8853f25e43bf89ed0b1616944038775053d12263e687fa853f241c528426184020a7c2448aa50b1609823accb771b422bba244c29f040215cc6848489150a07cc8fa950b284a2ac2244c5730b163424244852b0b4a201c8fa950b284a2dda244c573074e35e2130c5730a56) (ReplayFast.packedGroup 6 0x2fa41da87fa87d3006c0548c4b0152006c59f858b0a5636842d28c2f196e201a1e4c6c3003615cc3b4801b0b1615cc3a883910eb20fa41e44769821607ca1f4c2c90cca201c2d083e90e611d660858aee8ea3199440291f110de1d62361c0a90b16006c3618b3f189602a400d8b9907af0ea42958da12e565b441eb8c2e8e5311ec23a890484371dcc10d87768daf2104a59884684371fa40de821a8ccb16247074657a9621ea2326c9ef1b4a28522d4c5a111f1169e8fa877526650c2e185827c894f097c499436d817a0e6cacd88b103aa1f442aa813b190a455a12bc36d06be0c0200dc01b015214ac1db8256853f144c3738c9a83d7070415185391c71006e054801b03d604b428982578b42095a0f5c01b053e07aa1f0c47d1c9d0a7e054812d0ae2162c28985a5100e47d4085829f2e7607c440391f5100a47b4a6b958914150a7e0968513025a15c42c585a5100e47d440291ed07563834a1286e707e65624002866f1a7e0c5c42f41eb803607ac1f085130b1615c42d2880723ea0a7c41194d713c50a7e00d85a883d707ac1f085a7094e0a7c4fa45a787c207ac2c585130ae2168c40383930b4e153441689f510ae279a2d3c58b0a2615c42d1880523da201c32691f51966169a326c9f5121227920f5c5a907c2144c0f5858b0ae21694402880723da55c4411958913c916a60f583e1284a07c42c585130ae2168c40391f5100a47b42d3d5891a7d0f86054812c83d702a409685710a26042c2b8858b0b4a201c8fa94251a71006e2d381eb003602a4b45858b0ae216a4253864d0a26042c2d1880523da24e45b280e507c234f2326c4a70b1615c45c38da9121220144058bf90e9a49745e486550f1d16a65c5810b18b1169e0f5801b0531157607081ce853316841d588ce83d75a2c054858b003615c42ae8513021607ac14c8b8b0b4a1da42538909100e2d546568b6483d715c428985a5100e1dd408585a7094e07aa2d3caf71c4650945bf455d8b1615c42ae829918b22e1c3b484a71b5224245e4880524ba2fe22aec52b0b1615c42d28805100e1dd48fa855d174e32a4579455da3da47c41d585a12c42365c0a886df11d62144253893916165a041af89a483d7144c2b8810b0ae2168c40391f5284a23920e7c3b323ee07ac2a781ce897319f4359449fa86a2de21dace31137222b41af83152579073e3e8816f0942205c07c803d03ad047e06f808101f9006e08f81f10152006c08f81cf0b1614ac1da84870ae214ac2d2880723ea042ca6b8b54876b15c42c585a5100e47d440294d70971073e0e780e1093e38c42a78c672486043c25080650201073e13085710b16073c28985a5100e47d42b8810b284a535c3ce41cf8b160ed440391f504c2073a08fc5a10152047c29582578e62337208fc01b0152342408f85710b16144c2d2880723ea20148f6810b284a562465e411f8b1615c408f8257076b15c42d089190b490c1606f872884af201c8fa81cfa84a535ca858bbc823f162c2d089190b4a20243b780bd2f7604741d58e0d065a26d4081401b803615c4054811f039e162c2958b2d053216941da80e1100a201c8f691f507e619bc92b9782839f34242c5857114b2073c289810b0b4a385457241cf84ae2bca08fc01b0152047c2ae85710b1614ac2d288070eea369471188090e9620148f680e1076a070c2d385a91ab21b9ca4e83f305920d3433781cd039e26e408e80a306be0d04af187090c4e1b1418286af281e03f22d4d64124ad169e60f8bc90cfe0e5c12c9257111e08aa2aecd09023d14a6718849f0aba070c443411f803615c4054858b023e14ac2d28805100e1dd46d287750ae212e40858cad2e3912e64718b86823f047c70388070eea15c40858a59196e19321f4c391195d047e054858b051a15c452c852b0b4a201c3ba8da5023e2d7214ccb2d15d6042e1d48e32803715c4054801b05320fa40854299853214ac2b8858b1b421694402880723da1dd46d284b92b122eac65b8bac897334245e442998b1615c429585a5100a201c8f6877523ea369414c95db2b122d4214ccda50a5615c45ae8bb1127e0ea46b496d11b2e03440a986e51121006e2b880a900360a641f4c58b0a56169440291ed1a122cb4ac48b0c853315c42d0858b0a5636842d28805100e20248f691f50e960a641a683a71a121cc45f38bf90e360e5c46186e707e6192419694c32bc50a662c5852b0b4a20148f688071b420ecc0e185a10d5a52743378d090e620a6460f429f902a381a14cd483059209f4358401b8ae202a400d810b82162bcc573851904731b9cb02410b875238cc5968b13126214acb029723100e1b7c0a891f511d61f7a00dc0a90b1615c4085801b100a201c8f6877523ea388c14c958916ca08e465e4299970e08e45bd410b8ae2042c29588150b49042e2b883a91c66169c6819273100a201c36f860923e21dd48fa96211c4605440a981550dc2042c4758977112108e61a18d488217258432b40b18f5a137caf640a98162042c2b980a9157a08061c183a30b165e8c49282990f5e47b48fa87eb2ecd042e11c810b016202a451e41dd871a514c624410b8402231405480b1170608042c680a90162042c2d081dd100a1992085c10b01620a7a16ec3810aea16341d089210b4a030464096d084a3388c60d421f86fe0e04580410b8216)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47b44c087a70f265884660949d04e6042406880cf015a056a16ec2dd0a0a34244ee450595aa0b742898a8b0d9e0e242be831b247a2b7c28288408a27509455b42dd95aa02644ee85130aba15f4ab88ac31516338455b848714ee1cc46b382dc8abb144c5618a9b2e8a535c53b8841109a1ed42ae8a8b07be5c922ffd55d2991169e373858f2b121fd4a69446f873e0acc237451395862aa41cf8ac315b656ecb71446f8afa38ba1f4c49d093611c4207867a87af2ac424e430bac42330408280d102b50ba633886a08543038c07f42918a5e55a2128c69520bd08168bc91b108763b620f9c4670c2a118207dc33d1541026607d80990e5907ae334906881f7026456a8ae30ca2584c04c8ad515c619440f980fb0c362aa4338830a81f702640f9966915162b545718a772c6a0a4204cc1f303d6170c04c8a9515ae194c174409983e607ac2e18099153a2dc432d9745108229e48f891ed0f162a34b108d9702a21b7c4758add0cd21d6a04cc1eb0b86194407d82050b0650641ca878b2632028c04c8251139a0e34a6b88490f26536c4e74251939a272ca6b8841075a5a02102c651040903ee3288d531aaa09442c1941928820e543c580a305420f5c1c694d7108221248f891ed0f26536c53e8ca32c423304bcb94ff0dbe05440668aa70cde49fca9683ab11d654d423780fa87af19442be8a7b151e540442991f50e3e1c52150c2510ca2401c1ca92bd283235546a9862b20ba4c547ec8229047e41247f88e790d2a0a8483342518ca2094453382e9857e401a128c65119525d1439d80ab1082212c8f883c12b5a09441488d0914f50946450828d2876094453d4205818e3c244e480af139907ae0f589d703d6277c0f582e9040a1e2c4e5420583d60ba410289cf1392272c1c797b32d7e163c0bc812c861741b420c907085d308140f586510afa273ca80885323ea1c5436689d8840b07ac10282e9061600b44e5430b83e22992174c1eb040a4dec66a8259075a19441c9873b1396028cbd9924106160a02102c1eb19aa09641d686510afa5a0442096770e2a0f5ca2086cd15660eb47068259072613cc17441eba93607ac56b8a71040a2a941f484c99a122a121f4d50110a621643ba8785121e338a102d49b14e250ecb1a8a8483d708144ca83e91556526c0f591ed099107aeac48ae1284a07aa264d49b14f22104a288adc87d3526c53c943b2c6a2a32102d49b040a0fa46848a6487d332a442583c12b5a34245438131284a29fa102c2050ca215f4a4d8593052229a471a885323ea1c543668a728523164c328838f19521cecb5f8841109602ac45191f1078258846608d632b590816328805329360e4c1d6825928764dec19683d714ca0e3c654873b108e028c3d1924105220a041028a7e87af09641d696812c6a2104b3b854d14d50816102827d0d9e48d2091c10502450b761cb882d0ece1ebc1969724853f47d41c1945315a107ce0f9829f13a50aee3f0874e853f07cc16e829e83e70a7c0f982bb15862af4a4d86510b860f2215dc29f03e60aec56a949b152a170c32983c98e5e41b215dc383074615f432890a52f3637cc420884d05761ed41dd832d07925a2cb1b8a8b293629ea1e4caa929362a3a14fc1f315ae2b1457189df07060e8c2be949b153a2dc432d8841109a37cc3da82b307762aac196943b2c6e2a320f9c1f3053e274c16ec29913ad0a7e14f8ac3157a29b4654974510822a4c8f682dd150250ecaa48aa12afa2b0216ed1ed24ba5404550429f87460e0c14c8ad514e21604bcd8a95053e2a14a1d9549154a2b4c2c786ba853f0e0c2c986bb154a49743d68d8485330e8c2be8651058637ca128d6211ac633020f9cad713be07ccb458a8c83e729e4ba28a9d158a07cc5558d9b19ca2b720f9d25d0f5a0cf4b9241eb89b229e446584cf157107760858b1d02562cf2085c127025230b2073c5730216006c07380a90b42077412882990e66006c332880523da144c40391f5053e24e405485a10bfe07cc5e28bf503d6006c4b8429f8402313a14cc25101ce0a62128c0a90036039c08581dd0cca20148f688070a260a7c8fa877503860b7449c85ff03e62ca41288bf5178a0b241518397006a169a16ecc4f11ea2d0a14fc01b01ce02a408581dd0cca201c8fa8775100a47b42d0872d2cd20a7c49c85ff175e53c439f429f8b162d0c6d09425186507760968c731a12312c26481f11811042e2b9810b03b907ce1d188772d361a3c938410b8216006c332880523da1b0a0eec0a90036039c0ee8b99075231cc2d082010e5a312c356861b0ce230220eec57301ce006c0ee810b0cca2e74402880723da1dd449c877f16d215340f941dd8ae6162c00d80a9167e2e6416e83d71895039e2b98201053e0f2400d80a907d219940858805100e47b48fa86c3284a0774ac48bc501ce2fd2361d49d069a241a1f4d42518950f26054801b0792199440291ed100e47d42c5949d069a16fc64a43c98b1630bc1dac52b10f50a7e2b983b5003602a41e4829f167d0f2647a83b58ae6006c1e483e9076a16843328805100e47b48fa86c30e622ca41f98cbf0cde335a361c5130d861b9c60086cd16791b0e3328807100a47b48fa8775293a0d3436d81cc84a3094459443b58cca201440391ed0eea1b0c711958907e619bc1da8c1a8d8713a458e43b59c46) (ReplayFast.packedGroup 6 0x2a22473c3a5136120be1c7882e91cb0e0c2df8b48918f036424c40ed81da2f22332c8c711ca5e7433248c78bb605745b1858d118e2f9a472c5db11ca2eaa463c383118d23960ae8b630b1a0e3446348d99b8e5e52461c6950d361c82409c2c9073204fca7c816982d2204a2edd4250ae608044c3815d0cca23642c685730b4a201c8fa88c30bb6353c50f48d98e122d92091c0570246073241acdc71a4d199633280e7153d1996a128665015220d2461cb0d28a22fda2edcb650b1a176a41ac0e7154e5d2c41a45db97ee5b2c2df415dab8e1c240ae85db1a1219922edc15d0bb51996550801b17e9176e07389ce8b3f57245dd4541ab9230e21a8c23911150d262b988c48473144411c415dab8e05720b1c51d16550576b45815d0e12058c07389d282c7058caa483af025a0d24a5289d90d9a1dfc1968e0c869304b41d3858b293a2154922859f03de0544a8d8a7284731b9c2b9960482c7094c1d388c30ae619920aed68b01ce02a42ba812d13b2142411c40e381c6167c686880f06b605740b184a1069215042ed40a186a237f446c81370aa60282471d1ed0161233e29592d491970ecc16483452b0d231e2df8bea906b5e5441a88048e6b144409645a98e6a16a2462d7951187597c4024835a3da3512384c5730401139e3678709106620d43f791f509cd09d632d80af04ea535a45ec3952d75209e04181a9104d22e63969128916b51cc3698131247522c60af966a915b1604bcd45dd87661772455d2e304e1224e11b889280db199c113806d0935093e12788ab0486091477648ab9d6e091c8ae424fa12642cc1278e86846f22ac11b8204915710cc21f84411d7d229e82a8e79031e3d8a451cf611e9a062472948a19db25c342168ec891273af476b489180960ff2444c07302f9221e5af820716f9220e0428081003d217eb44916a8ec31d84190482d905a214616182b7182d20b65fd82b918b51bc637880048f3b05fc3ce45c981ca1724155481780fe14cc44447a58f4a245240ac0870205204eaff81b090170ea43738da68ffb214c3c08d568b9f1a042e740d781ae552a3fdd5d913511fb62bd8a608fd72434b1847e58da21dfa07cd2e5264e03e23efc34305925cdc31a8df10c26224a3e9c52512211f2e28c877e8f53081c19b862b2ca91e7628c89188f371b7c4c4478f810e51923c6c47921cd1dfe373944d2b111d6612c88e682830d140a041ed8eb2038c05d808301f1028605e80db03da058c0504777817a0e6c0ea813711b2322407c871f0ed3037c00f475b81ca17623accd0d101e0d9c0ae81630bae07fca5c4751a87a1fb446d47458fd2236c629473f80fe007a0a0c2c92c3504e609c8141003d1c7e12d94b88db714ccb0541fb896e14341e841f983f207ec3d346c38b1e1b9ca69924728a51aee1d4868a8d5b1b3c1c4831a8caf163c373951929a5191e20585b9127915761d385128ab312dc4d7453d896e334a289c53d293911d6abc8475295d14169ba938526d913260ff93bb0205026640780e32f1e019404c4359856e191a16ed7970dce145442a874b0fa505c60df85910a1a12dc32b40ad8cd2459a04cc1711a81008e04c82dd015a1d74011430b8d921272163c72b2cd1008e05682dd01320b1c4eb80ad05ba008c04c42c7858e22bc5ff42c780462a5455289d70e5651bc538900f09be260426440fb8dce2a62011c72b12a20eac929866901f6008cba28a90826b1ac43598ca10b7103ee53580238d9e008a056c2dd013202b407d8135157a0b1c66a830b2ae22a02185c57d04b20ec444a829f15590b1e2be943b150209641d888952afe2ab41118397002222d209ac135025e3354163957115090b1e12c83b12d021eb4b9287fd053f0e5c45a4135825e55c44e5868104b215f41d89681055a1eb442080cd190e3672097c2590762549a07dc2dd015a03ec55289d7293629c4097968b150904be45c812f15a103ee16e80ad01f6274c09a968b150104d6550949b14da22ac55f812f871e5314a29812f108247c48f68cc1019e076a07dc0fb139e15f41d1813484a755240964135856e15644ec40fb85ba02b4a4d80fb0706526c129833d074626a417a8cf70f5e1924051847d290604d41a5962d29b9094e5348a65056e0cf4409954914e903ee2be83a319c2094c14f80fb153e33dc0518134853f0e0c2be8d9b06161c6449b86c5023a0a7c19688bd0ff90a7e1c1830b19c6028c2be8ce107460a7c09a88a684a729a46cd8ce514e504d61cb9651037a0e0cb7182f512ba33dc1dd86490d8e02ac3d782870eea094c49b8359020e0b1c3a2813486170e8c3b987751302544214fc57f074633dc05580a7135223ec3d691f123da076eac4830a815b0b74056829f03b6275a14fc29f03b6274a1efc35f04be4c6214fc1db021227320edc1db28762a1455e83a315a23394b7183df1081076e0ed8a9328762a041d4974529ae29b4420858323e247b46608945293a033456080ff020224f411180b9011d076e08483a3152e056e19e96e281a315f406841098afa042209dc399212204ec25081da815b02b40ad89cf13a611bc4e640ad815a056e55e8a95154a0acc933829f0f5d02b6b45857d015a2a8454781098746034632d82bd1be502b60568a9314f6366c6728a96815b0e3432d825508de22ac54081bf074a535c420884923e2)) (q (ReplayFast.packedGroup 6 0x58c2b982df02660f441c2851b173d0e16367833729dd04ce0b195c705be15cc0998af10d5a2d12099cb3f02c6571c1c282df0d1215cc24084b70b121b441d497970dce213c429885510b204cc3f392450fae1334a8d84e329be05642dd44818b12571c39a42df8ae605fc240838b0e921b5c5bc895b07520b7a3a4cb7b0b1a230a36bc5890b7d120636b8ae8870b058c2b995c709021d242c6838510f716949168806870b571c0b18481070a389c5a44385ab8e058c24083850e931d247138ba28e930f4457744818ae612042c687490716169440391f528a6484461c47498ae61b5e58f8b21071a1c22240cb7f16f62de432986cd0b121d22170c2e102c612045da8bc72b8e2d542c6859d871216fa2adc6d10ae2542c36b855a8903167417084810a3a28fa2cec4810a0e0b840b185a12e06337c2ce80870cd225f483a865b0e6e41a43dec6ab2cf5146e2c6887a89030b84ae381630ae61674334897d20ae146c29984810f4b16343d2448189022e0228dc2e10b3a15ccae3851b0f4b38542d2459d85c2571c0b18b83183631241c2c58d070a16fa240d4d710921f5442587d70cb6120425192790b1a2e122a4c6d1066e18b43d294fc8a3716242c68b8685c3146c1708cfb02c60e0c2c685bf1775146e17095c716b215c447a81630f7a2d4a170c59d05c11206251857107ca146c2a4848085c3058cae382e10b1a0dfc67d85bf18590b865bb8b97114a211c3d186d306fe0af4103832f05c20d4c67848c38b7e30d2452d4d72d9a257c5bb46dd8ae61b7242dcd2d0f5903062c583a30181204e29981b289af1b4ca39929f09ad1fdeb1d87728fcb2dccb3a8b848f9b1f9459547bf96fe24e433247bd86fa162c1d1892c8f372bacb188b848f2f19445e2476d84aa0b660de82d887a358c43ba88070a3a30741e8473fa5225e22384c6cd0635176ebcb8d970f362cb20b1c2d502c6057400d85890e1215cc26c97310bb6169239acaf1114a2b92384c5730e11176e40291ed2b12176a384c2d502c6006c2ed83a51189048e8f881bf03ca07e40914677806a1f220b1c70902c619da1dfc7f717c5058e0b180770e7e0efc39a84c3868a204a1dfc73f0a0e01dc0b184c3077d1cfe2c680770ae6169440291f107525cacb1086df02a2245a2d5d7970259058e0f880770ae6058c2d594d904022d522d5c1630ae601dc2d594d904022bf22d5c1630ae608041c7858d00ee53642d546dd918621da2d5c5bf178d058e2b9820100ee53640b181f10b1616aa0b1c1630ae601dc39f94d9071a163436e85bf16551b761c682bd0db91cfe0b1807729b215cc1c5858d0b4a201c3ba91f50e36268c3de41638e7e15cc03b94d90402058a39fc5732e8a14743cb820118911b562c685a5100e06fc1c785bf110a0b7a253c6d515c90efe1df81f10f2e24142c689fc85ff0bfc01a84a68cef162c03b81f129b216ae5c288a516a90efe0f883bf2dbe0e842c6850707065b6cb7882bd077a1eb48f885ab03ca0544066960b0e690efe1df85730ed9122e398915a877f01dc245813f07320edc33b81f12e2e0efc19682c92bfd122e24587bf0b1a0e0cb6d873f0f991efe24581f12dbd122e83c848b0edb0cf43b6448b876e07c4b8b8ccc877f15cc24583be8cef01dc1a286768edb16341d0876c8f2f536403b467780ee19dc0dc85a10f2e416c0b687348f2f585439844a785924b7425381388ef744f427091508cef585433b44a7838e129a33bc50703e215cc2d08731201e5c5c2c687970b49193e3168704820b041411087bf138119363268a508a9b431c755823b223d01de03b823985aa08e42d0854d0e62193a175c3b104b20704175464f8a9a1dea2d4c07702ce0b5411c85a110b655cc15185a10a7252946a54349806a24ca03bc5a901ce0b5411c828d11f21a2405494a500ed03ee054834911d501de2b980770b1606fc2d28807075247d4938972b0c1203ec1c68bc10e32221432785e50ced24965aa838d28a62e122d4c0a9284a16a2490d62f100d246e21591a28e9315cc3a4928e923300fcb8549119d32343cb539120921f3da40c68e7e921b400412090469213117431d426384c6574a483c259072e339a47cc2d503e208e244ec67b03a920be7058e628473006c11c86648b5316842d4473fae8a1cfc4f747c58246078a39fc8a513c5006ea12801a8db7020c39f4485abce33f2076c875037101de53d889d150d006e242859d00ee12140ae8b8700361634417812d1a9e03b200dc01b1581121603b815d1732312c2c683830b7e31aa03bc077090a16762b88200890b121403b858d0cca0e9447c8507198a14742938c5c85bf0e3c2c68d692da21694925812280ef199424280770ae60e942c680a912121b6c2838cdf0a3a2cac16f91f103ca16740f146db874a16340df817f1ad25b442d280cd02a2201440387750db60e3c3e2888502451b6e2d086db120e2c9a484cc4912d22ca2483c731094635aa03bc573015201dc6a7888a80ef04fc1d2858d2796241490284c329f2154428384a11ad201fc0b580cd036234ac03b4905941e229451f44858e1205745c180a913fa12145758b83170a259c3e2d451108e1fa4366838f0ae226f42df87c528b512162618d4f29f214cc5c28b5501462e0425183e5090920be4178b2c91f315cc1c188e691eb14745ad48eb81ce) (q (ReplayFast.packedGroup 6 0x6c44540fb86721f2a054c15d005603ec054866504460d4453e422381f61994111802086a315cc2c583b481f702a41a883a701f50d461a88020869f15cc46c40a98ae602a446c812c82cf044c0a540a98152059c010422389d2222a107d2210009080690589f483b716fc4ec41d78b5227420b8c617064d04ce032817c825f4b94a1081d682433f241198e66816b251ca84801e81570d74bc240a78d02173c072977680ef173c07286810936176440e402b803600ac2c680a70152039c03b8ab507121e7a053c02b0036039c2b788d88057006c073968b00ee29fc05484e91511006e00d875b0055015e08e88128057006c04380b50aea00ac2c681030202028c06680570cca0e9439a40578fee23ba015c0212f3a02d42ba8057090208040154057804202d42ba82d503da08043f2402b8cca2dcc1d3834e803700842d0802b00ae59fc00d8057004202d446080a704b20dd42ba83b12afe089411180112802225405540a78aea029a060c69d20c9015e010979d00ae006e010801b00561684b3f858b0036230401580b50aea05fc29380c10952168c40391f5026604842ba817100410306293858b118202d42ba817f0b4a201c8fa8133018204861d486d4818308045c5401b841e00ac05a857502fe149c0ed84810cca006c1d386d48037162c2d288110f6a20148f680c12cfa351400d87be81832e2c68f8b648057008409780212f3a00aa055c2011831029e1008b80805700ac02bc481016a48fc2ba88c509e6029c02b8c190cca0e04473851d0c9d015e053923f07a2310402b8c5c814f48fc2ba88c509e62dd41e88b8e80af15d446283810b1606f4199967d2efe23ec3f196dd01821eb405380ab0242015c9a981f90ed500ae010812f0056083ebce802083b7149c2ba858b10f500ae01585a10e6202d429386650aea162c65c85a50cde201c35891f5291900ae01081ed016a149c1c38575039206f40bf858b0b4a2014403881123e247b43ba87b511de5e4cb3e803102421e6c1d48cc12c42221404a81db005505c610094bd16e504ce90f80b580421ddc2518021010e040c05d80b50fba176c0f685d9019a04cc57795af167d04ce2b884a30042083c0438103017602d43ee85db025e07b42ec80cd07b6174433284852f3a15c459695890266214c42c87e702e22caa242cae9090a2baa2e8c571041e128c04380210bb203340f6812f020602ec05a87dd0bb60f6cbce8b0d165a144419b87cc87b71f7c3b4953b0ba20f6a3b4c3830ed11f7e1d1858b06fa0cccb6e8af30fae2bc23b4cae706b22bca251c4a30042083c09781ed161e2bb4bce8b2729321da2251c4a32e86008410781ed15de04bc58887692f3a2ca23b4c2b7067a400cb328ffb019a384a251c021041e04bc0f687690b16128c2b8802103da149c2d18843101204cc3a584f32f3a2c643168337122a2caa3b4c4a30fbe162c25185710a4e168c402881123da1ed4ac484f3162e1da45744843af3a2baa40bc3450ecd1f7e332974112a51da61be82b710851b7693e82d2841f0084bce820e8c8312ec3b445db897a19022e8c51109e5083e10787770041083e2ed820f0ba22bac2c68b3110ae2ca22edc20f16321744575858d16620ea456c86dd165236a440291ed0bb51b761a78b188ba3083c4608b0d16621744594420f8fbe163410788e4869f2314279420f8fbe0e0c2b9858d10ee1b741a7820e8fbf120457b838315de162cbde47dd902a0c140ff44d78af2135a3ebc50d12251f4e1c388b484eb0e3413a47a586721f4a3a4c3910fbd15662bc85588e3f163ca8d42378a0e08da36bc7dd2c31130e6a784c28b5702ec483459d9182232a2b7c573004515263328bee89e70b5400d44bb816a1c7a073c17f01cd0976189825c894f0d8c2794481918205721edd5af16410e2e1ed8fd285c3039407c40218042571c1c58b5b05c2120467c8b028903058c5dd893b09d2133a1c5c0210716120467c82e0890316340b1859d0b1a25a457d42df85be4af21c5c2e119f20e2a1e9c3372dd10e2eae384a700430b8467c8020826716346e6402182c6571c0998021140616345199079247a13a4425812d0fae1694283884123e247b41e9402185c233e409984810042163470c880523da0e2c2d544818266571c0b186d6871712ec402402185c233e428e81332b8e058c2408021071634cc4fd81310a91008617095c702c627844f3950b108247b41d4949d1b2e0d1c1d5812d0dbe05b401044818ade27ac4ff8a2f071604c424046d793f60f444f0455b8ab63c6c1368f148ab742bc432911482670b8467c82e10266141c2ad80870bb2040c1a386d68e6b4ce4671455b8ab6058c09995c72932193c2888527171e262c26740ed81da06ea36bc08701da33a2327c527184d16ee0b6878e85bf0d7c16f455b8a3a04ca209c0870a66176408180970172251c0d98955102e104c1ff863108c9146e1c694d728a630b2240c58d12421692099d5c705c20eac099816d068e1e3c799837b06ba0c9436f84810ae63412271cb1f131e514a240c16309020cdc4b1448196f22dd4a2986cd108e1d2c3274385ad4206c21aacc6f0a92318216fc0e5288504ce09985710f4a0b8409995c702c633e416f835515e20e145cf43558b16535c42091ed287e2bcc25b949d06aa156a0b8c6cd02e104ce1708cf92b8e) (ReplayFast.packedGroup 6 0x3192462c01b18d9230e00d8ba09173006c56d48b58036303a452c01b17c1225600d8ba49127006c5a5488f803631c2445c01b18ad221e00d8b92910b006c57a487b80362e6a43bc01b16f9219600d8b8890bf006c5d448598036281a42bc01b1585213e00d8c4c9087006c62248358036316a40bc01b12c9204e00d8bbe9023006c618480d80362ada404c01b1841201e00d8c3c900b006c5714803803629da3fbc01b15991f9600d8a188fbf006c5af47dd80362f6a3ebc01b17951f3600d8be48f8b006c58347bf80362cba3dbc01b16711e7e00d8b408f37006c591479780362d1a3c8c01b13e512c600d84b08957006c2554785803627723b5c01b18151da600d8b148eb7006c60947458036305a39ac01b17f51ca600d8c748e23006c5a7470f803631ea382c01b18bd1b5600d8a4c8d7f006c61446bb8036300a332c01b17a517fe3328c3b0bfe2c94a1c8c388ccb17fc3328b248bff28e400d8c3d0b0637f42ff85c312f607aa332c01b187a165461c95c928a22ae442085311b6a1544a3e464f916205322ffc6cd187108de2c98cc4841f083c11b40178016005c4a145e18bc209041238c908bc3329c11f8dca8ba3243c81145bf8e5e510439645a9812e03dcb3745a58746200a2d1c6490cc2014c012457b8b064814127421b825215ec28784b70b2206fc10d872911bd16863878711004d16362fa86348b1701a420d4589a0ee09ac1368f128aeb123c276453d8b064242106c01b03da2cbc62b801b1842487c3a2884683db07b4106853d2ca60e8c1998b45057a33c229ecb212e8a30ba106c20d03da006c2ba853d0b1e1f5c5a3457580360e8c59188e329390836a3681ed19860dfc2ba81bd02fe0e8c373858f293a0dcc42988590eea47d4442878523fe083428f457586fe2ba437384e28ae717844ba80048ae3021c31d456fadc62cd21a4c0830a5507b60f686890e5e0b0c807420d871e16041d1857083db0d242b7820d177a15cc0f68b7a8ae730d4a2988411b3649745f6456f8dce15bc2b98ae90706138a2b9c17f07020e8ca4e8853037a221442c87850eea163c373858106e62de42b8c7c51b3915be0f683731775149e1b98c3886930d241d185272ca22c12293c58f0fae14f458143498a4e0d2419983a32ca62d1467882b700ee2c4a1a4c1ed0746527442991f50b1e1f5c29e893506922cf229ec3a32c51149e1998cc30a4d14ae0ff81028a4f2d343f68c7886a30234096954306a2550228fc6cf19d5147628e8d351bd6457c37d91de8a3b1b143db8deb23a21c048b04237a0ae08dc830451189d2142211bc6f70009081644982370a22081421b91828a23110cbab4509803619a442f450180362f2c1038c2089e7006c44344e980360cf419b8c208953006c45c434f99f2093a18ec6ab19250a7600d834f146d093e0eb81db8b060234a3e812c83af006c33496890e6241d20a0c01b2d6d02360468141011a0e640eb825903b507f64fd86bb146502360eb831d03fa510409e9419115e0a742c184a9025e588c2e1897b154618ec0468347049d12a60eb831d03fa51049bd81ad259107f614e81d703fa12a427483a303e22d4c2898b7689d30e845188513141912a60fe81d7053a306c5da81f10a260ea45b941fd83ae0c740fe831d090b1cbca74429d99f2330c18e946d0b06121437386cf053a2e145aa850d0af20cdc39f448583ae0c7424286cf2f2e214c8fa92870c9221543a586e70b0649fc28387050c4e4dca251c373174512163979696853b0e241cd81d9023a088c5c2829d189112062c881bf0af214f218ec01b146e33e4661801b03ae313400d857d0d5a570211cc3a30bfd075e0eb831d2a2a1214240878b28822d8c11c8bea890b0c74a8a81d709021e2ca20811d13f628cc1d2868a89030c74a8a81d7145a0dcc519431dab8e33e40eb83b5073204fc72186c501520e0c00d831c87b7006c52d43d18036314a1dac01b146d0e1e00d8c3686ef5eb4329865117ad0d461ad928883af571c0eb434fa8e6296a14fc58f0fad075e661834f053e51bc0eb434f869e2d941d3949d10a647d4a398b84869f28fc2bc86ac869315f4356429f99f20a7a18eca0700360c7452d429f80362e241c486cf063615e4629429d8afa0c6a115c6530f2d075e0eb89f91412280c2c788d11c69075e0eb822b143e51045128239823a1aea115c1d70456510408e85910712088c52e96bf14a108ae0eb8a3f0af229142c1923d0446212408e8793108a0764051839b1bd2283c12a880c844712dc286899283df14342ac41d780361b3c5318a5b28e61434423874b117d058e35f84c081cf006c89440a98036290a015c35b03dd006e00d823902c5008614f8377102d006e01580e70042006c51940218042162c0738a330a0202a40eb401b81ce147c284801b03ad02a60738021003602a49f2883513f5008601089e701cf00ac0738223045614ac1e889d88457008446740e78b161e42010c0e70041076e0e0813f068a0d243e4415d873607040ae402584b20ec4447822b004905766e78681004b09641d8888f2472089414e824905050086015802103ae162c1c481da804302a4010801b004a088c0ae94d9069e27ea0aec0a9004200940e085a10e62006c2c480210a2215cc2d288051ace0572111c4e90035057605491ed05465e5c4fd401b8042)))) (q (q (ReplayFast.packedGroup 6 0xd14397833d20450e76394826d0a4e54545a1946d09aa2e72136c2d504da0cdc293426d84da313c1a387c884db149c394839d04da2d0c2c1812528fa31ca1cec729076e15ec5a1967d0f5e1dd4b188c6e84db0edc29381c903da59441ce83a12a822e72092c26d024a09b42c883810dce0cf411c426d84da0594a3684a284471fd4a4e416582ca12f45468e0315ed059613681650ee2008c111946d1745088e3b88159053e149a0b2c1c9024b1dc409283731691049609281592936149c1b983a117be0ddc15e8dec82b35454011412587421c4440281251a9e1ca428987cc824b0e0c1db873711be149c19986cf0e1e142433484b70a1a088c0b2857919ca049424091d70dc61ba442381a70fd21ca47e384cd08da11ac0ac83e68ee312f4aed84a28caf149c0958b48897b5a2c100426d86e61c3a100c4bd0a4e1b3c1368a450402282452e857919ca211c3f4865713be54ac129465784022824a3688d8897b23641008a0914ba12f4a3689de897b09b45228ce510960f041008a0911b256fc0a189f484db509429386cf04da277c19c8201141203a44fa9549025a1464a77426d8402282407489f511b25ecc0a88dbd025a195c52e42018402277c25e826d19f227d2136c26d2cea297225ec26d148a12f44fa83330fda297225ec20113be09b416a824e84030804096815704da0bfe19c82fe840309b44368a4511b21b3c16a82010b06510408e84bd0a0e14bc3348a4f14ba413426b863b086a418225ed2f111b10df625e814a8663149409586d106620e841be967d0f5e1ec43b887a10e960b9412387a484db09b452283ab2846149a136c3a10a4e236413689f52a2a1ff44ef486d87421ff619f96e314b909b61d087fd04da21b23fec3a12ca109b62c0838f0a4e1ff43ba91f519c61c6c051826d0c92286c9e882b714551ff6293878107421ebc949832d0b26078c0a888530ffa1c9451586df27a921b69708a5c90bb0b0c15f87d690574494b5991208fc335243d747c590da16642c18955027a036c6cc44e7a4c228d2224c12908911216344848482bf06f4328815e85ff163c373851909cd0a5614a8ae52a922c0c17f87c514ce04ac582822305fd1f1614a8ae528da1f12223c6cd0af25e7a17fcb0305fe2bf414a8ae506e6552458242ff8f8a0a545728afb05fe2c142c797b302a21b9c4a8872b16121f8414a8ae51c6a111a3f0c855248a534c581444783e22be217fc2952a922b9216ec2c905fe52da14ac9e316061f1414a8b090fc22bf42238a6719ca0dcc4208b0502da47b4298947d1b2e1b7c3f8429590562bf416e8593088e299c1c48afb29b22be471a885323ea2c04328857d052a1c52415c38305bb20ac57f86891606217458286cd05b9217657f87c5088e299c58185210a622172415cb010b26111c53380872d7e4c5c57c40ed81ee03b23fac7f50e3d111e22383a90f8a576c58282378a5e08da223cb0310562bf43f08b0915fe2c042bc86cd0ca20f9438a8847284a1fa42238afa90bb2c2457f85c31602194425291b2905f568c0f1482b8742237458147e196061b343e2872b20ea254433447c9925e149a3cec6cf0d9a2eea3c5c7111c4e1e6a3bbc0050e771b9c096471d8b021c72272c51909c91a0e0a28e5d031a3d32322c645105e064c0c88e508c8b397c7de818f1e9d14e6328865316b114de3228b9c83cb340464181811a3505d6395944481d355241d7927b1a1204b4046816f02ea20ac684812d011a05bc0ba80230f1603a4bdd87e125fa0792106d01b1cf206347b141e58a7231dc1a1816881d305d4684812d011a008c3c580e90cf605a629c879d11f6217209fc2c929f204fc6a7839902d106b619e80a882d70b24046813f073204b43e496d302da1d5c19381b10a665c1a0b0c17f11e902ee2f985f90d69019e1cb83791aa2019c05d891482bf0e3c654875f0e76210401891f103f2078c6b181e482735e740b08777041a05ac0d684bb0202040c06f81ff0272057c0d84349a5d24e14178416b810e01fc25d979d191205841068683035a1b6c29b815f036905860d684bb02c21b6c9e5892082c312ec0d681612f3a06c408080df0272075a0b0c4bb02d6251c0b08348835b5e740d645dbadde4bea0d6c777035a0d1410642f984b203941d882a684ff0be463486950d3a47620d6c1ad02d6068c0b0852a835b24b408080df0a5609fc0d681d284ff24b408080df04fe14ac25e8011020602f40d997710bb61054677427f925a12ec0818101017602f406f801f002209fc4a481d30bb712f40d68585135509fe496810101ca040c13f80bb0976037c00f85db097a34ac31d8f92925b021c25d86db00fe4ca40e94921af3a14463988510922b0d74ac848278346209a412c3832955201e21b88248bff414c26e903a8a8305fc0e496708a4f245461d88070bfe2dfc2a08b250f16149c61149158bfe55245bf45419226150455c4913900e17fca368b7e8037006cb3c485180362142416c01b1059008e00d8022921f006c6d1414f8036053a483c01b180d104600d8410920b006cb5148fb80365a2247cc01b270d23d600d95ba8c3b006c30e48ef80362a2a446c01b111923ae00d8a2891cf006c5d948e580362dba471c01b155112b600d84ac91bf006c4e348d98036298a468c01b134d233e00d8a548967006c25948cb8036) (ReplayFast.packedGroup 6 0x5d4457837b09c62ba2085d42502160384a1d828d068e29fc196838f01ae1b7c24f410b81ae1b7ca1280e1075a0a3418b82691b2e47b46ce80cd054e0d7c0ba810b0a4d09a61468347284a09a412c859f152109a606b828d062e09a2146c0e1075a50ec06b86df284a4dec1e3920106be149c14682ab1b2e214c8fa879d23fd0aae29386df055503b629a8815010e03b4080428d96a6484432988490e9a0394156866f0c560afc350410b90824842070c10b05c250943cd80d70dbe038443b8d9710a647d4a2883868217038417080d70dbe042c3cf8d1310f5042eb4982df075a268442091ed01c2035c36f810b1b2e1f7a070c2e101ae0eb4070964d063d042e170828d01ae1b7ca1283ad02160d7c18f884123da1b3c6cb8356863f38c418f909686af196c1c4888509e61c741ab8274821721048f682e101ae1b7ca1283ad078e3ccc070810b1b2e2212170c2df01ae0eb470683170b9d0b6e16d881285bf5094254428d865a4dec06b86df284a0a34460833710ee204c6cb885323ea0b6eaef8386851b509414642ab931e4842146c33706822032134c3ad298d030682880c1201d097e293820716c1057e7fc82291fc1042e01185810392212c1e08e231289038607082ab0a52097c5fe40f99222506c43440d781ae072407c8347284a0524334810b02be09a447d82db051a0e1a16dd42511f619a40e48347029204a47c842ab876203845258315212d09a6085942504d25a52146c1271f2109a61d8810b079a0d7ca45943b02be035c0e480f9068e50940a4838f065a147c2db82150a0e1b3c13481291bce3d5c11f8f5484d32eec807968109bd057e07c83470045042e06b810b03920ec439686810b11042e07c80d70e560f14a12866903920d1c0a48581065a0ec408585270d9e48f4423884b0f460f040af87d305b604c4a1e82c51ef2345c68a8379048209a412c86cb1539057e1668adc821750eca12866903920d1c0a4832d0556008ca1282df10960f0408582cd16f1042e1468593075256b40af810a85bf487c9088b792c6a2eea155c0230d9a1b2c0948f850d3a3de206bc0f9068e0cb4a1283b105be50ec170872b05560c6c011837701ae362c3d58af086ef214c42a91f50e960ddcb3b947316790dde58f862b0a4a1b3438640d7a9fe19bc06b80e524ae2ff218dcb250d9e29e463f81490cd22d2432b852528a60f2c7c58847169a16bc3a5893d07a62cea155c2df05c21caca1d942504c216fc2c185c3023a0aac293826d07121b3c2be923d108e1fa40f58537063609b432d83bf127a2f7c7168bd4855703e41a3802304c20b7c170872b065a0aac1c4851b0f560dda28dc2ab0d9e0e2416f82e10e5603e413085c3065a509438b88470e964b2428386690e1a448c34e91c485570b7c170872b01f209842e185bf284a25ec835851b108247b41a3802304c250ec19694250dce0aac5a9838d0f562de2155c3470046160c130832d284a53fc33780e502020aac32e893d186a58445de451b81ca509416f82e101f20984395897b0b8641ac373887d28761e2c2df811d068e008c2c1810100f2186c155865d127a146c5de487d8a0e1bcc4c187170b2a0e345de478b96ee535c5a9461b8cde0cb4a7f88550ede06722c4c0d701ca4b345fe42e181f20d1c19694250762186ca4583cd052a0dec2c482e10f162c9453587ab163d1e2e3678669040e42ea10ac21525ca00fc0814323843a023a16fc2df064616261d8952907990c8e16f861b284a1e2ca45829485bf0b7c344872c85bf509416f87110a4e098445e86cf120a23e42e1866921710b7e07c8347284a008c668816881f30b7c07c8092854b162478b40f9a84a0ec495e835d06460a941c980f9128e25644a9887d048a48dc22a845d1031254e33792bd06ba0e4c1d889590e5650ec192815112a6555429b49539c4a14e2122c953048a421c12590b2848b091411e911a92b356a495e8393284a0ec41ae8323054a03e435484ae92a743ac8ae8241212512be257930a81bb0ec406e49478d4e170a4a2c8130f365d1440849438c2a54ca49fc765261924ee4f58a491b5a28ea32bc527024e195a49cc5b925dd24d633481490abe4ab47be493187460e9c39a492d82520e1a490c1f111d5207e1bf881f0775246e20b89ba92175b8c1ed48d981520f6c46c879102620ed246cc1ad0f22242c1ed41b78e7a0fe402081b6914715e42be88c4914320b4807432f865e203237ec38f0dfa2282144c3972ba237cc36282889143164c0af41f38c6a07cc31d486d9f8a3bc40c08f8e8ffb1fd42148ee48feb1ec43e4843f084e3b323e4c4430882246a3d8c8a12e1a11142179198828b0d2c36c81448e5308740a245099f4a142473c46e9882e103c29d46e399ea0792284c1811ec513b689b914d08f63c8a266c4ed2e01104620891d28327064c7d044b7914612dc0c0818f1f4112de73a81851cb9128e333976b08c904960928c788903154c85a446d83da25f2235c55327190f9e3f8947c873b14c41aacb31024a2d32136c39d189e0eaca11826d004611ac1ce8c4f0e520544bd98b9d02ae31cc29383e71686160ca20811d0402526c49e835517b911ae2358b9d0a4e0e24b10878123ea514c637446b8a4e0e7462780e916860f9e136920b00450e76136802307460cfcb718c6e84db0e74627826d0a4e)) (q (ReplayFast.packedGroup 6 0x27fc6c980212e265442077c099145e21e44ea837701de27fc25e833f012a0672077c09907460edc077893a86ef02641c183870259077e16186890c76559a091c2f3251502660ef84a902460e8c19f96e3171e317440f809917a1048e091802283bf048c26783a303be0ddc0ac8aaf06665b8c5644377824622cc0ce83c70129077e0ef819d07460cfc6d6898b0129077e0ef812307460cfc25e96e306ee12d62be8c5c8953048c1d184a91596237463144a987060e1c1b98ac88247138c2548123099e1654a3e85312a4215446da819d0ee61eb425a44a9899e0e8c09185312a420674b608b8f2dc612a4a6244e3899e138c28d946d17220dcc5c7451bad822e32271c4cf02461654a3e85312a4215446da819d18ba137e4209450899f1b5426f888707420cf426744dfad1a0e8c1db88f5099f5b8c46544bd874612f4b7188cb074612f4b718a4929362f445c780d118b912f61db88f5067e056225ac787126e4a4c01184a9823a0cb43ab449f823a51044544123867a0e8c1e996e318c502561c183a307761eb48f694ff0b2647c48ac87e30f5e47d43ba96e32b5a160465f91ff2ca2338c2f286c700621fec091815502a60254372863f0e850f4e373858f067a0f361c18238878f0cfc01140d1874203421bbcb8f19c2309a19ac89714010b1625b802282630cec19a88088037006c401880d026222e200dc01b125a1e6a0cec377164e0f1c0ce8b37058a29bc1e58b34858b1edc162946d15d90b160ce8b3707525e5caed885323da29bc8fa82c516690efe26e903e858b067459b86e7000a03e4345896f28a6493c08e8b1b06f6390a0cec19d16650a9e92c91fa833b1edc59a86cd0af20ddc593819d0e2a48f43288b1b16761cac4a8419daa921edc1df853114de2bb459a86cd0a0e0ddc593884723ea0b143b787a30e960f641968b1b11521c341c482a703390b161bb8b272a921edc1df853114de2bb41d58b35108247d4a0f83d9058a2c6c19c9490877f2ccc2be954915da0efc4208377164e48f41e3d42516350efe3db859528fe36d21c3c58f0dce0cfc11c437787460cf42b7435fa93615ea1abcb272b9231021a1c69d23b90c7e2928a3e8637072445495ac832f0e3c0cb42cd9506363c5c7422f8a4a2942104c22f0ed2487c42583c104120b344714209863e08bc3b4921f108247b41d588470fd20d1c799835d0412239469d8d9706361d6a104cdbd04110c7e11787690e6a24c4b28422f85aa075c07488e512da33e44718339072a1b3c1c482d50ed615f491e86ad108e1d6c3d187e90e960eac1e388b50cd204ac29284d10f4a0b9425a822f048234ac86342098eb6236c45a41fb83f6136410488590f22223418f84cf076907ee1ab83430f2204b44a881fb07690c7e18f835787b606b4054879113521ebc3ba8343204656fc46c83450f090d0e39887910412216418f83b5111a0cde69d84ce863f082442c84d50f210c6e0b6941c84131e4418d80a9070206b410482390dce094a0fdc1fb07b50c6e18f83b50f22160491e884123da0c6c490431f868647a218dd58904a50be649e837485bf1cac67942ab8d9e149a033c01100cd0a5e3df884f2e8a1f5a146c38f12060ee2138c383071a1f5a104c58f04a505861c682090cb209c209fc161027e149c1468835066624ba0b0c13f0a4e0a341d58e0d0e2259d4387413f84020a340b08711027e0be20b0d425106a0b24146831b10be0e840b082df055620142c996211982365c39381510dbe245c9f5874506b60a5c6c98e68863708042ce82f982c22012155c85323da0aaa16fc78123e20aae6c980b1072e1f32146c4bd051a20d446f885f04021ccc0b08805068a149c15581ed0e22136426742ab8282214415e87590f990a361a3828d10090a9e12382e482c30a3441a8161097a217c1d096e30e1d0a3614685270e5a2542146c72d0756494c905871082d70d140b542699eea1a5c7bb40d781ae008a130c68d200105d603f882682171ec43fa87c90ffa3b2a07cc5c511a5035e0a48c76815b02b4085942501ad0386aa3934a81af19a43678337203d02b606b831705f20d1c19680e1015a05d408580d70dbe03e414a86cf243e53b44258507078216dc39582cd153903e608586cf068e0cb407080ad02ea035c36f9425004603e4136857d0e7e141c2db8261063503e608586cf065a038406b86df0e5616dc283873f0ada50940708215068e035c18b872b29a203e42db93430c09097e6cb962f10a502b606b80ad26f60c5c17c40ad82160cdc07080d70dbe50ec085825f0d12170c367942504d2365c29c80ac84bf1b3c19682691b2e14e4943825f108d098609381d082eb042c1d680e12876035c36f8e0d04c20cb40ba86cf04d2365c29c92872592211c283883684d31b3c42a825f8e961c1a0bac0e1288204741d68e0d065a0984a1288af021650ec06b86df04da0e24367857d0e32210442391ed0f460b946cb825e821750940ba8527075a038406b810b1c1a0cb43158269284a05d4070826112f6170c293943b01ae1b7c6cb8b53057e4b2498b8909223509a636f88550e961c2c28392c88217042ca1280e128762ba40ba8527075a18ac134937b078e0a541af8653057e538c47e4269a84a05d429380d70dbe042c070943b15d2365c196834706ee29aa0bac10b01c250ec06b86df284a) (q (ReplayFast.packedGroup 6 0x235c46a907e883b107425644ab883a12ca1f5c41d07d50fc620e83f087df10741f74409883a1022203c41d080d100e20e8402880b1074202443b883a12aa010c43b004110f621e8020887310e401045218a420082296c52d004110de21b8020886b10d401044418882008228bc5170041145628a8020886310c4010442f885e0082216c42d004110ae2158020885310a40104427884e0082212c4250041108e211802088431084010441f883e0082222c4450041110e2218020887f10fc010456f8c5a00822acc6290041129628684a4800310a400043e78a620f9a00bc39b002d0f7e12c83de8a73115c3b24537886a4efa0b5c4c302d5139e9fe84e68a530e6444e402f805e201a111c3a30445148e0bf86d885bb0d1416e451b826e1f120f6c3b703d9073eaa281ce89e7185c2c6436386c619da23ac57d08e9138e2d08d76899f17cc44844338866008225ec2bd056e239a25ac523004111ce0358472895315cc48044a58d1615643668579069a1fa4a47449f8a7214da237c155092a1aca233c61508cb15d420d43e5867e28f21edc0210db20d2c0488d4c8647019419143b580ca45540be432f837631dc011431b876a0cbc34142c583660b12127c2a30db10266127831b01310f660ff8610876b191447b81850312395a0f9c1f304090d5e34d869522c9063e3438357030a063c73043779a9a00821abcf811ea2062472c4205840a119c0104163892615d40b1434f8aea5c021a4c4a500410cde5c5815718b10cbe0c1818b030e396a092c12518a90c6e34e869285c30ea4b61429d88fa5372128c58704da0944803827fa0921a7482e4251853a0942130d00704c2402200cc27f18d2006480342d18aea14ea166c34902350a7634b8699200109468159005208e1a6c23c826c849f40141289046842f124c080420b80fe4aea103c00b001e23b40be41fb827202a2000c4ab121e1f6c0008216824f049c0948bba83d7388c093942a832f278c4e68197142901ee03d8020826304c419788568217119408541dfac0e1efa085c10b004106762768f1f08f23c820aac46314a60082077c3e5004102a607780a902aa0f6c1b9825282ab03bc0d680a910b20e8448540efa84a03bc0fd80a9049e1e141da8f5307b503be07788eb02aa1f941da8255040e0ac42f188ce82ab0a740fd80ef11d621048f688cf01d22164a7f866f1b2e1b7cbce8785076a0ce436787cb025a164c423874b0fd21e8c8f88389074a07041ed866902561e9465882e5048200846ea81e681df03bc09f81fb02aa05743f24155876a1b3c1c481fb19f21e140aa856d0e320f6c423812b0f460b420aac1fb076a1b3c67c878518ce047416887a3108e0a72077c3b507b603bc3c2833907121eaa077ccf903f5033e3f09266814f509405388e505c22162053c7df04aa13cc15885e310f50266800869120110086053802114760084053896b108602640ce968b17020cdc60c80cf188631041ab94c515760474298956a819f0084053968b17020264a89819c814f03bc0678099033a029c6c7968b1491029e053802281df03bc06780a701320c6c0ce40ef81de026426a819c81df033c0538099059a0672067c0cf03be05543ba8099033a57245c783d9184d033eaa4968b0ee61fbc07780cf2f66054438f8a4883bf1df442680a7013251dc0ce415581de0b540538099093e052433494791ec903be04c819d014e1fdcae488ca814f029c67e80a70cd251e483a40cfad1604b2053c0a70e5651b407780cf02aa5e745ab41558132067426a815313320cdc489415387521bf2077c099033a26145c6833709aa3092067c0992e8a0672053c099033a1c14bce97450cc9026601081df1476077c010809917e630fc4b580ef0b06526c5e18255247e535c2be838d0cb6144c4208c4323e247b4a3e8c4100465a2c3668b810e42260417696211982365c33a86731156105c0aa8153019e1b84105813b1831026604c802103be311c07781eb0b06029ca3e8cd083d7077c0108a3a83bf03bca3781df0132293a0efc09901de526c0f58bd501d22e546309425015a30ac0ef8c0483d751bc077c021108603bc35d82e10da903be36a8021108603a444387050afa03bcbce80bd0a7e1b5c46584e7200640a478286cd130211fc420871481df008442180e9110e199407786bf03bf1b3ca6b88410cd2260480540ef8042509442140d186821eaa04cc0990042210ca1280990d7e008442187050ca2538442086d505c2008442191ed01d2221ca8086ba8133026407781df01a2535cb3b8a2f29362eda0efc84101de121407480990d12077c4ff8b7529361b3c2e181ea83bf47b48f880ef090a02641ba86891982540406681df0b86526c4008a2081df1214074809901de2e3406891f507b103be24280ef01d202641a7949b13fe2924a3883d8869f12140779419014603a4a2080990d12170c1a7884923ea1e4c1ec8b8f16ae1b341c6906929b60bdc4a08b66869f535c38a86cd17a1077e334947920d1034607787150d9a317204cc0992936194452340998ca2194c5e740218042026450881df13fe034452341df8132008450881f1144211bc52340ef8af212d2010c099004203bc4ea8f53149103be01082d501320e8c1a79651033900862678099145e03bca8a819d072e0e0c0ef820107460edca3682c9068a) (ReplayFast.packedGroup 6 0x4e447a8cf705ea11f482841dfa8a20f4207dc61b052a02a409c80fb0c82221440187bf07060cec2c997251bee077c3d688930cde47c492e82ed19820a6c3b44641ad1602a231fc5c30c5323e4892461b81f61efc15e80fb2ac50e968a59131084644f207dc3a501f50f2e36787ca874b571c4019549112650943cd83cb0f2d03ee05480ad01f6186c14a40fb910a5e7440180a9015a1da4a1283410b260e943cd86cf270603ec91e88931082211c8f891ed0e96365ca7f86df0cde54d44ab801103ce15bc296870c8c3750943b4879b04ca08544bc401b803623ec0a486691ec917fe0a48f8a8bf743fc88384251d59175681b90270846411a233c06f08cd0d0e34d83428b7b09641d882a30bf50286050884e8b631a6c01745ab8c161a5419945a387465b8a17fc15105fd0b6662482d91651167659580ef1651163673884211cdd157602192c08a935bbc28e4521a446407c37d90568a0b001471f86fb0df2414a046c08d0259137eb33839306ce324a259cec5083e3b4a224d17f233e1094770441da08e10f481343d99da2107c76f439fa06240fc211906086db165c1b69385273d0db69ce92b085d74dbc17542098412152207ec0fd01510d861b08441004243d21b0ce9d08663a82199c407255212aa175c81d064d0b96954841c853f1cdc845421fa056137c82940a1840602843b582b705ca0a7a050c0a10f3e23440f8887b067a0252050c0a905ca0a7c05082eb0665028605480a110f60b9414f8811043e008c3ac8333856e1daa10fc6cf066602f41c189c519c21ebc2b687a123ea1fcca70811d043d0286050836d2a92008c46288110796223a172c3a1073e21ec0f8876a853f4b84462421fad1e0b92101cbd70406008c1d188dc84070a7c3ee8203175e05fc0ac87dd28da2d6410f8d9b06c1080e0bf87dd03e20cf45ac829f02b20d1410f8202853f1f7419e8bb907b2548414f43d997720a543f68bd686c3514c5eb429f97b20a7c5eb42dda93a1294429811d23ea5104216945285b315bc36542c382a25eca146c6e909350626736901703123e62143c287051a055c43787810f061dd4922871f0c990afe2bc8708854f0bfc50e428d93f21574500428793ee202c50a4281944a27945118449141509761088a0113c211244fb425b8a5e102c2d841ef825207ba108ca0303ef04240fb8b85015a2dac5d182b90ce2033c28f86690c56447c96c9126819f096c5788211170a033c5ad810917461e540568b6a84b7230c0848ba3019e2d6c15f858302762e5c32a94d710921d3418284b2842304240fb40cf9186526c5789425019e2e12084c8c302122d6ca4d8af1019e1d745c2410991860424900825a8213084412e810912a22e1212ec25d11850846461821104bb1cac12d42118422096e5c2810982122e5a108c32d118602b45b585b70a0e2de412a83a711861b3c3bf8b9f29a22e5c2c182d915e1033e1d180cf2ca22de20fbcba305860e8c44d8b96819f280c2c08397019e2dac12c80dd0b560044499803512920f64140801d0146168c0fb87c305ba2a1a067c58107460e5c1538a87019e0cb415b828d104a1694108821305e619240518e0306c20a1c5cf825b12fe074c12e801f0c82246a153c8c3072e0b241a280ed054e0adc1d18b97067a20943c690e4819f0adc067410d821a1d02259c3490965132e1d092e089671564351444fa93a222a216c38f071a0a521e6ca2724ad0efe29881ec82eb0d1c0ba41a386ce591c5134175877e4c041df859d0c520f340ba84b3034606bc0d4844f00fe16dca3f8439272a1b6c216947d0fe20c5c2e780d9097620f4b6a86a9200910b619685a1085a176c2658af1170a22645cf444f835206bc1e6859d089d0efe2ce83cd035e06a404383bf089f0d1433484cb14050efe0d784b3010e16741e681a3089e17fc09683450cd20efa265c5bd099512a607c9336877f147c82b83bf1f4d10b6216903b20a6108481543cd879a186c31d81af2602141425444398a4210d421c90448a4340a421f90268a0b0f3439744df8866411a254d05b206a10e483243cd879a186c0ba84b3034606bc0d4927f0aa2154c9ca84a90c7e01fc36d85a10bc512a625981af0352068c93f8551272a165c1e6861b02ea0cb43f886df062e12a426f89e8895316dc2cb927f0aa21b6c06c883d0d5203fc64680a30a42338c6da8772879b12cc0d181af065a49fc25487f10dbe164c1e644a9835e186c25480691036106c19496ef041d12a625981af0b6e186c980817503464b2c21684a90d5214142ea442d8b1a10b421c90248b1b40e42119028895306bc0d1812d0952186c07c8f6d0ade163230dc175096606bc19680870c3604b42c8863f07065c94b0387ad0cde47c4a8791588c7f04b44f4862da87228fa314c1af296a12ca30dc4b3034606bc30844df8ff628fc6da84de8c23253c93f45ff8b2a113ca3f84fc8bcb17942ff917d084246d22ffc427083e461a2f2d1a522e210cc8ce45e38b2e231a2d0d3850b4117562368669231a473c21091a88b43036441e438b8716156c21385d48a0b01fc043927f28fe5bfc36d80d90a0914862908b2a82eb12cc2bd81a90b0607641ae8845035e02cca3f81748b3f0adc4f2459da8da12ca2c6c5ff1f451626002857381f23db211cc58f0dce08e2259c347068a075a256c66911f6))))) (q (q (q (ReplayFast.packedGroup 6 0x1a3c1304411a336109476d43e59ce6109481b43e18a5a0f66367899a86ff0bd423f8cf6856739bc2159024840710dc73c4071875201c20acc203178904de09b841f08563b0209bd16f086e3b3a031c137056602b40318d090b0637f40ac8bd9177a2d74a018bb085674b24a8a83d905f9056609b80ad0b0637f40318d0905660562166c0351b8a547c2498154856722f42344159985e2dec3818bec826f1214031c583026e424408e82fd02b2018c6fe94251792312c62885250d9a577c42387e909a60c140774137826e018c0bf946f06960564031813728de218c60f428d81ee3d0a0acc06302fe0edc19f81590cd223841a5901e82b3018c0bf82fd07b24b2209ec49502a904de2c18dfd17c604dc5d380e918b207c460a82b3074631e4031813d1bde149a09ec13702862e9a09bcc790b0637f45f18063026e31641369425015a149c4c68c14826f164c0bf837f06620cfc293960705fa19bc96480df0519018e01180630b0653a4105872f0b7e2554921406382b2160c6fe82cd026e04f4470866900c602cc4aa86db02020f84037853513b50b362c181d906ba2114059815911c219a41f280f70db6021c03f92c9034a0b321f2c5831bfa0abc1f0c101039a0a7403784951286106a031c1370206205407f80630db606ac2d081cd0bc90f66182853a877b0ef475c91530856110c8a3932322c50c4e0db83131cde10d473b431388860c4a1ebc3d907ae10dc21a8eb487b344c4758843d22950f5e757844322690ef675c913b086e454a1b0c1e50ae90c4e815843708390bf62c1813a85b30b6420f842b1d8d0b6676a843722e90a7614e919d1dbe10948be42bd9cfe40d42129042853b0a748b8842b1d850a7621b83d8851f043c667422f85563d92115c4311ce50676276829d033907e61158bcd0ca6196c13641b7883a39ca093c1270529065e76b83e11dcd05ee8e98443236d01260249189236e10dc7754049809246042208ec6809310cc0108ee2801b07e40db8267001a16bc0488048813b4c0414d404985da0af2006c1b7004600343b282fc801b06dc13380910aa207e413382d9076e16dc00681b70046087c21c854f009212dc27f894d0dbe1cbc355858707460e0c1f2822f046101260fc826705b20edc2db800d036e087caa4855302a205ec024832d01fa0a3c31d883f0c2a1aacb428197013a515a0cbc0c7135a065a024c5b7004631dc4a680cb009252d435589ad0b0e0a1450942d984ce07e40db8023001a0c4ca1283610b5e0ef4930873d27fa4c04b9c88a7065a14b416c904508fa3c121ded029096a28fa1b0c2bd062750940db8023001a16746be826701de28fa17ec3f70e7a4c04b9c85fd096e0c6410742eda0a210dc73f42bda06a41443b2930120ca110c73f426784ce07e406781cd0b5e0a6e81a9051083e410a133c0cf09de13c413393d50cce0c9a133c0cf03f216bc0db855104ce01a4a19808f007603fc24a813501ca18ec695860484cf033c0fc81cd0b5e040424a813504bf18ec0b9d03520ca10d482840cf836e00340678173039a087c12f9003208a40a421b841f1cea40e4aee93cf082a3f54133831504523fb2133d60d0c71097e0db852d004507369fe93010205033e0fc94252a9206dc006854f0aa213f427f86df296a099c24a893f019a5094011856d019e07340948d9d03ed073601181cd0a5a0e3c3af9045205211e412f8b82839b0e8c1c081cd0eea1ebc85840cf8536367406784b5067e111a14dcd9d15d5099ea1294b50b6e20f408086a92602087a0dbc1f90a620d149e5816d036e099c0dc86db0b6e036441e883f043d09be1b090f7221210dc751426783f214c40b685510a9e0d1427e81b90eae01a4a82421f8872087a0fcc00d0b0903f62a7855101f900562ea80152056107c81d4015886a10a4812400d8b0605aca1286d70a7e1cc4006863b082100362c181f9284a099c0b586d70a7e0b24137829b03a61cc488c8557001a0c4c37686eb062e00542e784bc802b02f46d584e2801b099c2c181f9284a05ac29f832d0732153c2a884ff02f605cc250800d002a25fa14dc73123110a3e2a785512df217d49e684fa84df0e6471e873d2df9099e2c1942502d623d436b853f091507e62c180a883a70f44077884e837b19ec0e980a9094214a2083d2f30632374200ac7310592166c36b853f22b6005407ed2c509f500568db9119082a005463e80fd1dd620b424a8437127e462200ac0411232462497d843523a50036261859b001a0054059847101b203f424c840b011d02c625e873505621f5a052d425017a36ac45183832aea1c6c3628649051e1cc43bc403187461a241db82d50392028400480a5057a00c2052c3a307061f7c452885b067a0eea018c0fb070206f405897450b020ef4ae88df30f5e1dd4ad68ce304ce1e9c08386b90f321f642589000801302a41d182d501f600c41c088ad016204fc00487af1b7d00c605480fb0b021904050838100621dcc3d688412b5a57544d491ff0e36047419686c504ae52dc1ad88f92a4e12f2018c7df0b3602a48f891ed198253fc066866f07ad00260de81f92e8a16043ba91f52b5a338c8ff871b023a00c4052826f04ce1b144d181d31f961e9c14781070d721e643a087b90fb2002411084b1009e43d4931860101b20bf2050c0fb0746099439880a10152) (ReplayFast.packedGroup 6 0x5c0118551265219a447d81690816041c786904d207e11640039030814307ec01888f510ae1cc40188809241603ec1cd80a9017a1b3c3448dfd03aa0f44334856d023a149426b8f31239214dc1ec4031876e1cc405086b30d6a19bc324803111ea0e0c1d183bb11e6581a018c3b70152053c0eb80a90c8203ec01881ec83af02a405080090a66021cb3d40a58d6a04041608102814302841c18641014a22540d6c33d0471029619e80a4829f130c0eb40a58b26029405083b707061cc41d180a90776581c3d7866f23ea1ac432482f50e3603ec2be84c3029d029605083b707060e8c05488f507761eb48f891ed014a3304a7f80cd0cde5c7c24d40a5870619044778387112902861db83830e620e8c0548689014237646ed9113014a0d9c47a83b90f5a47b41b4826706fa441c20a93230c7206b42f79119091a1ac21bec41f085643fc6ee8eac86d3136420584ab220e1f6494684030c1618343914367815200240b683450f1d02961db8731028102861b383b701521cc423b83a3016204e405088f52dc202921b3c3b701521cc423b82b704110d6e054841300110cd69c482dd80820b72198c6672ed6126a18ece5d1d4e06220c9c0790312061c0c942e585ca101a17fcf0d209a11ec81842e98bf24ada164c3f702a907261a48200835b444c21990fe829b00240a6800d28f905360048531019e05b40a681b90eae076cbd5414d801214c40b6817503661cf406783e7040a0c5cb7c8e1b04de4ab40a68e84819f0024298859b02da51fc1f388f1039a0a4c33380cf02ea09bc10296f91d0a18cc22084331d0608a4747414d8392111a067c59b001214c40b6947d0526033c10589830b6e06e43ab8083029a007408881ac852711ac05694d5296906b60e689830ec20d6c1b383ab296a06b4064831d043d06b61ad81cd034608540b586ab043d05ae4d6847e816b156c07a8158801300240d6817502d604e405a873108ee0b5205ac009035a0a4c0ba816b00fe05b43b08367059202d4a5c42c98db64f2c17440b5801205d40d6816b02720b543988293010601fc07b882910720b2404d80b501910b260b6800902ea0c9c0d6829302d601fc3b0836906ea166c24c84f726de033c174429382ea05ac09c859b05920b3c36d847101b2126416a94d50cce0a4a16ac733052f122c31f41ad801205d40b683ab05aa02a20b5c1ad2c2d002605480092f3a0d1c0b693f71e6606c465d8102801302a409c81d702d6002414b42e982ea144216ac07f015a0f5c79941718c723db40b841c9888210cc761415381c20804054872b039225444748a5e81c30e3c068857f015219448528841108e21248f6874b0e9a038439081532a920b544fc942513f61b3c713862b117e056c34f850726f60d24a3f810685ab03441c78651214a21243a6862b05720ba20a9c3f3025903860a986710cde03441c790a5108e1d2c2bf81c901520384aa489f9284a191c4fd8559054e008c1a388810f52056a153c33907c1038609680a9284a038401182d52f6607c40a882a685ab27ec36784e481c3509409680d10ca21a24054946d068e27e44fd937b0dce1b3c06385c3066a02cc0708f2e82a7054c068c0d1146210bc19e82ff14020e841be40d194a2034405482d513da15ec0118a3d05fe0cc450042d581a228f43f58a5081a30b5401180d1241627b2068c0a905fe28042c182d500460ea419c9441023a5b1409688ff04020e240688a5085ab294405482d503b627b216ac0a907120d1ca2988470fd221048f683ab05aa0bfc50081c911b604b4298816d0eae06e46cb803d0dbe193a17fd549025a12f45188411004602a41f78a3d05fe5eca25ec3ef085f509451e4411a8da02a21f7d549025a0dcc528437dadc6294216ec04702050b0e142815b942a0a5450783a302b50a56161812d2a9227dc1be829509aa0a540548a152a9227dc1d485930af20b7442091ed0e4a1b7c1d58a0d24162734298816d068e22c4502437d858604b40548a152a9227dc1d485930af20b7442091ed0e4a1b7c423874b28325104021942519f20fbc5068a15015216544e6837d0f4a13fc297856e87df05b496942dda47a509450642c387de283c50a80a905ba0d341d486c3058627da1f7c37314290a4e2748731041243c41498f4483a714fc36b8731231210bc1f782b703a50fbe3b580ef11690f5e1ae876086bf0f44ae4885686a314d401142c186de11ba0a1c0ef0a95038e21b8e7481ab10ec7b583ee8167295c2e1906a805703a406a80e306be16642c183510a3621140ec80b90166175c01540e381aa038c05440d58c82050c06a802301d20d2c1eb8ffa81ab134c20880bd03e20b0425e80d4858302e416044118152150c074841089a70a8401180e90cd20d2c25ac523138510460f896c8826f04dc20843d781d2148a0e7c34b07ad035607481f1096a1f440e7813b01aa153c29480b90bb912d63eb8735056220242808fcb283650c499394170a9a1b4c1e844b181ee1254357825089431abc00c813e8917217409f4485890a122c8d3841f2371122e21a8423233512168c5916f085245ea23fc58702b1111e223917c87cb0f948134439887243d2217d0ff220e108488c40218b1a0084217902488fb405c7368021202111a66fa872e882310448bd44479dbe00848da44399d421094880441da096)) (q (ReplayFast.packedGroup 6 0xbf6025925e82630bf4190842702610c86898842122790c768149039083e4112184c61f0a910bf689f9149083e44ca149c29322ee45b4214918285270a4c8cb842323610a4e20f843523450026149800885f311a4004406380c6002217ac2fd00110b7e1a8800885b70efc00442d58c220022167c2df00110b1e1b6800884b7096c00442c18bc6002215fc57b00110aee965800885734ac400440ed81da0022157c93900110aa61f38008846f08dc00442a79306002214fcc8f00110a5e2408008852351fc004428b88d6002213ad4b5001109ce1ce800884e314f400442678c8e002212ac2910011090e163800884770abc00442398c0e0022104d50d001107ee495800883eb24f400441e7a8de00220f0d4e90011077ea20800883b7480400441d9a93600220ebc83d00110756422800883a7206400441cba6fe00220e4c595001106fe2d68008837b14c400441938a5e00220bbc597001105a629a800882cf1cac00441618b6e00220afc5b50011053e2d98008828316bc004413f8b060022098c433225d021e0988087027e40e482281cd083e40a209fc131010e073409cc139206e10848134139884e10cc8124131810e04c40a6920e8263021c0e6821e823f20ac1a18cff2381044622091cc821b4aac0aa41078cc61b7207dc0fb020e3b8421a8eee820f10f421b91be81f7463c762844322fd02c6004804310ea043c1da893d0b06032a050d0072092417434e902d086a028482a845f030a131c37b8fa5000a13e428c8c78814340b408e9007209241740bf80a10a12083473c823b062a3fc2050c43508a640f430e85eb1e7500b639d80b28037059c2b540038012160c1cd81d90012000c058839b04b20ec43c482ba80070024a4d81db00060d2c01680a101624b6c00d837106d65f5c19240b18012526c0ed892301610286004839b0b060764004949b03b6248c00482bb0012006c001949b03b60e6c0e0800f2c4e044408783b12f620c5c07d852f014103ee1ba85bc81cf49fc00440a18012526c0ed80a100450306a518008817f4bbc00440bda5920022058c0090736528a054c6850c49006e004839b0b06006c0ec40a783920342050c193063901f63a78008809f00e42f683f08037002400d80bf0e9d006e004949b03b64b4c00480032936076c1a581c107620e6c19083710b79000e004839b04b20704a209419075a02dc05f8ced009e5a1c46680030922006c30c832b059e0a2a027c009115e0e6c12c937b0382129c184401b8012526c0ed8583038216544b982f90ad5002600d8009027e1cb4060403184823eca00dc0090e5a006c30b8009275613cc01888b70012006c30b93ab0c5200c4004813f05721d2405480ad041100c603e80090062013c098956e809f00c403e801b0c2e002447a86350e6e43c4154848a806300c4050800900361cc430b84f32756403c84f848a8063006c30b83150012554c398813f2f4e089c333882d062e013c018910722563ee489684f30c6a4eac30686b709c23f2c2ef9125081207d4325848881430d2c03ec0a900fa02b405083450272002439b848b02810286004801b0c2e01f431a80a9015a028415482d481430024054801b00fa02b439b84f3014213a48789099047e3ae203ec0a10036185c03e93f719f20d1c1139413070901f60048737003613cc050817f0c2e199ca098635105a3ee42f9829f1d5a441c87f82430c4243c418b912c8063006c30b8009105a18dc2f985fa803700c400d886b284a002400d85f50e6e01f494a96871141006e00d80090e66057c807401b80fa029cbce94250035029e00480a9073602f40bb407d80121cb403e8009052d02860048571015101f6004895101cd00860108e7520721094814405791924eaa018c0090e5a01f200bce87046641ea004c031284a00c400b805701f602a40568209074e00244a24057802e00c405085cb015202b410483a707560e5492996bb0d4e1aac02b8841109247b43c980a7293a2294a9a82270959029e05483952d761924104838d2a4a028c08197a70959028601880a9015a08241d38017014203ec05380098c82482c0118347001202c4b148894816302c43b68d3b111d02c669d88a48013002405440a7802e02844a240098b760022050c641006202a40568209074e005c0e0839519f25aec0538023037e015c420884923da1e4c0508817102620442c994ff1b2e0e3412a82b10cb6182433986e10f4e0584139910d0ff2043423a40a180ae21048f691f1074e25e43ee859329fe52746cb857d0cde229436f84a112ae189c0f382a680af0b6cb4989790fb900c6018805710ae005c398864110ca02a480795db111611dc05840578062041c05080fb023e16043208865075202a40a780a3020203340ef8841109647c48f683c103c2113c0e5815100ae002208fc64110ca0ea40548087019e047a0a7d3710151047e0ef9231089d028600b803101421f5a083c01700621f5c320886504e2028407d810711160afc1e841078062213c00b80310fae1cd412a827506ce1402050c64110ca0ea4427835b0a26222a00bc017284a02a405084bb002e07ec018864110ca215c1af95db01f6222c05e8dab037a002c20b811f07fe074a050c1fb006202a424380ad06be03ea00bc1fb0142006c1c983ab015207ec13286891c1a37f405e81d50206) (q (ReplayFast.packedGroup 6 0x5b422b86b50d5e059c7ed834b2b6905b601b8689002e05a40cf802f02da076c2f4901082db0404081834b02ce1ac435a8fdb2c7a05b20cfc101020603540b386b10d6a06367ed963d0c6503561a585e92029016e7af818d202900de0818101006e02b40b386b52c7a5dac434405188f20a4a01bc03705be19a473d95cf12f900de0b4834a806339ac0188169029207840b38689002e00dc22b834b0bd243940178050806f00c40b481490202040c0f081bf008604fc0e086af092a1244baf801b1f96091c6e540318d12005c0188e551ee600bc7b8844b08ae3dd4123975f1f9500c6344801700621ad422b80371ffa00bc8004051869617a487340379d423a7423c85e7006e0352018ce6b05be059c0b4818d06963fea00bc16900b6052409f80bf00b6014401880170e5d01460b4814903c2059c1a5805080b70b7c018810300b608340cf83c8841b00c400b419f8062067c0b381df0d6a040426f80970191067e01881690696083202dc031032605a4bc7821d0a1101462f4901a806305a422e845904fe0bc42298669033e0204042819300a246e48d38f4900b608543448031068508568dc8d5305560ccc35a86030c1a183c0b3906b21ba0d2c07c899704890146334819f04960904177821503b2052402882ab0d6a059c1a5914d228618747a040518d120142178c45908ba114c0c98169223644348828f3f120e1a2408f8031837e0504018427f81ee09fc87d911b221a3c74315853684ff19a413f905d049608d417882ab00321a747ed90d685e31abc35a8fdb02ce0d2c867427fa38a448c8ed91931e5e09a634e8536806300c4334819fa38a448c8d691db0c3a3d2a018c02305f201440cf814900c60764097851f05de41740ab803080a30aac13f90fb2236443488282691e7e0144be940179cf2401c00b824d20b9005e73c8101020658f4056976b002e43141168fca826f039496c411185e204443b2813685e304441788ecf1db610a477642f185e2110c21591a685e346e4218919a8407133c197411182220bc41018eda85e3044421b9048822340b4698830b05e21054088976f0e7a0b443b28f8d03023f0a088c765022246e2185c2f11d821d9477642f185e23b041858ee7087e3b6a185cd3109e21cf428482d085e3110c82442d1804606f469840a18b86008c0a4850920923d8c7d281850692077482a845d08b202842c342bf88b24c02119c449096610dc2159172843f0da488540e3936e0d2a067c1cd043e18ec10f813905d2038c067802281c714b40b086ab04664114071902884670a2c0b081670d520aec0348615279e5a1405e85a90169073e03c8d0b088621b208dc5e9039d046623c84352235037e0219763018e0afc0a5409b81be126c0808069037e127407f809b0076007c17882fd023203241198023037a06ac0d2841b02365bfc66c85c106ba1f3a119c49b020201a407f803b02fe023a08cc0df0936040403493550b7d037e06f863b039a005206fc23301be06fc0a08375091e0464249876307ba09ec0de881d06164a2a13dc6e300450466119811901b2050417e83750aca119c1a885c104f6003c1fe85bf019212c4081427b82820dd42b280df069d08ce06f81bf02820dd411985610aca044c266849684671cf40a082fd06ea08cc07b837084671cf406c80df0206010c00f81c50465046606c80df02820bf41ba801106da007c1be81190e7a044c119c4930c76055208cc2fd01be0db419080d9003e00440df814106ea046416884970ac24e5208cc2fd06fa0db4008814106ea06f40d883f90466348431d8155103a124c6bf8119065508ce31d810304f609dc0a082fd06ea00640aa826d103a124c08c8379078604940778233204e110c73742339d7e434c11990f886fb03dc14293fb06e318ec128436d801e1322190c0df002203640a082fd06ea007c08b8493064218ec2738154864303dc14293db27f6005217ec32100a71aac02992610029036e41880db0265067e700803d02df0ecc0b7886680a70bf4029819f26c10dae1e589e6833f1aac02982fd033e06940d3926102aa2074ac5405385fa0c84355926100a6008c1b5819f035e0bae175801486d70c84029802324c2067c3558155067b2074009405386da0c8417e81410d5649841b580150c92014c1ba8575082a0cf21b6d26106421aac0bf809106250dae9a782fc864349841904369a202108c87a432186420d9e31d801486bf467c8df842322fd0c86464832086a301bc232432185fa050432483750642014c1a8833d867a04021a4c657069207721adc2ab0cae3e121a8c0df08c90cf6034858b029a023c2ba93a486430c842c5814d01210c86053863b24c206da17ed26105fa087a18ec6ab24c2081217ec6ab0c750ba690786c9020104e609c831c855309942e180c7054902d614280b482db39bc7f3822d1f9d0486319887f002e05b4090429388763dacb0e416d847e08a41358e8f08f2056200bc017047e08a474a414d829a102c0b6416b850a05aa0dac9ad02b506ce230802082db06f40b682912ee106a64f484cb13dd067e0de8161067a06cc17e81bd040a06a40cf82a926ba06f431e41b3837a058419e81b5037a06cc0ba935d0a0906d60d98175037a06d41748161067a0c8422f85e502621c04149433d8d56015a190c4f90a3906ce0de816d0365) (ReplayFast.packedGroup 6 0x1c401d814d019e023406185a9058d01c6038802127d2042a038c14d019e023402ec0cf0186106c40d85c107f608142d4803b058d014e2ad815a805f014c0de802f011a05a40bf805d006e1d94031c11902d90176168831310361b241898177018603442c382fd0d4a0a5c24e4037806e0f92029c2bf02d2014c9b78015037a05a42b94053805e06f43bb402f82d206f4052805300e207340d7801900ba00bc2b991531482054a017c02f073e1bfc8e0405382d2073405281af00fe069400c81bd00a619a403182e90ae61624493914f1f761dec4704053814a014c0b481cd035e01fc0d581bd00ba020c031c0630029020e18180ab28220b2c0ff405d82d206f402e405382d2014c0e680a5035e076c041807f035600640de80b902de0176b7785db00b905be1818257240608649e280f900c600bc1af86f5073d02e60ea8019037a19a4236904c814b05a40de81cd014a0ba405c85db053902e60b78169039a06f405282e90062040c00c82bd02ce1aac236811103b202e4a8f8fd304d61e720b7c169039a02940b481bd05d215cc11986f5068a0dda08cc1190856110c81d416da06e08ac82341659d8e110c8c84159937e03140ea4153a32a46bc20f91c8818304740604109852e04220a5c04700960752097c50d02a627ba08fc5ef02ce232431a40fb829603ec9b4812f09e2047a0a5c12f037a01ec011412f8a7603ec9b481a724b24b9a095c177092d049607d936927fa040a07dc12502aa13c407d853b003206da092c0fb034a0d9401d82a1034a0c8c278801481f749d40aa84f1025a208437380fa823f39cc08cce77085239c2017c02f074900c60188438820b040407f8069182100de159841f006d03be0ce815881a7190c335407180d201c2017c02f083e10d48a040ab86020c0c1cb941080c74e14069807080bb162c00a401980320172017d135085244ba00cc02f00c6076c00c81bd02d20cd407781ab034a05c42f8960d0bea041416d80c10ae602aa082c97d214244e411e90fc81df05a40de82e9066a03ba031c1690c7601760b481cd005e00640de816900ba0694175405d837a05a40aa881d061d00be0de8169035e040c08080a3039a0d1c082863b068a0554037849502ee026c20d805d119200bc031410582d206bc0e681bd014a0ba4077c019056502960808155014a1254069c2fd0d5d018e0de81ed024a09cc293875118b100660b481bd00c6006421a841f2076034c0b4841f00c606f400c8037034a3e740d781ab02fe03bc2f88f5d207e041480940ef82d206bc0d2817081a705a40de80630032107c23c903c803310d4174881d04164e1420d86af003217342e0826d0b92046423c80ef21ba034c8ec410981ee0ae2038d20f270a1aca031c16905fa10d421b83e3037a018c77882e905b1018e0b482fd037a018c038858b09722322038c435083e46aa031c16905fa06f417487bb055d017609f815e806f10dc73840318062107c21b8e9e80633a7421590f2805f00bc01b8019020212540aa8017039900be018802f1aa6005c01b8485003201a49c2811f02820dd424640378d12005c31d402f805e00c600b9300805f005c017801900621a6c34b8dcb21f2047c6e4841f028200dc8814031802e00bc1ba80310d32411a01bc069091a4e12018c019043e37040349385023e0504246402f8d1218ea00bc1690326005c00d845d005e19a401880370d2e1a648884037a23e1a6c8de40318046047c31583410d121cbc684851f00e22382017c01b08b211742298017032605a416f802f0d6a05040b38669069617a4018803712fa1b3461a87131b6e0d6444f8108806f43bc89c914f22be451429b861d051a3c92018c5e9069619a4018812b0da23df489c914f029211e414981d9025e4252018c6690d9e44e48a785e708f210ec7b583ea805f0b7c29383390a0e05a40c9801b00f20b7c01782ab0cd21164042801704da00c40ec81490cae00da018c26d07560aac33485272f5a04ac0189253029200de1ad84791efd00c613697ad0aee141c0df8031093e202c03181eb169900c60b796a4805f0d2c2f48125006215e40174031824a00ac2a08354805f149c092812b005e316419b81992b0624a2017c527025600bc6dd80630a822d32017c165174d006e0b480310046005c0c981030202006c01781490086017409f806303b200ac097803702963f2c24f822d02ae3ebc7d88fdb0d1a3ed20a5c69b198d00de0b48149005619a4155849f02ae3edc11f8fac805f006c0b480310046005c0c9816d006e195c0a58f73005e06320a5c023047e19a40a582ab2c5a3f720c6cf7108ae58b47ba82471f9505b60808031002e05b434d869704c204dc802416d820200c400b841d092a3f6c09b81552c5a18ca00dc1690062008c00b8193003607e410681df0202040c0b68ea1083a06340cf416d82021a6c130813702d908361a585e91ce61a6c74d401b8202040c0b480310046005c0c98149008601740e0813f00c60764015801b0cd20aac24f81571cc9006e106869b0d1a3244756801b1d5108367508c9f0d1e3b8c00d8edc83f300dc32b8e52833f1a6434d8ed882db39547508ea50d2e195a0a5c6570cd20d6c15585b11efd044e08081490296044c68c813f03b20b3200dc1bf0922006a01bc06303be07643b881f8806305a401880370202)))) (q (q (ReplayFast.packedGroup 6 0x124a04ec1cd0625023e01e81c902a501a6823902b08f63c1a01dc16120a200ec22981090076116422e90651e2240d4134900e8077006404e803d09e2054a00cc0df0032008c01d80df025e3eac0b0829b02e601a49be93472046060c7b4403b819e04c401d8495011e1acc65086b0811f04bc12f403b81be04c407f803b00d2023a098c29b025f4c0406fc049025e39fc313843d0886460402880de825f04a4778876505da3b1a094d05102521d9421b9034825310dc024805102ca037e011873d039d0126024876501be04a48e084411de104a6222843f1dc5037e024876502f63baa02cc60f00b20b92025d6b91c550106020804b043a12da03ac021025e100403a80dd814206ca03ac7650802028408540118412008403a8a81170615f40948b8703920a9c575801116aa535c057884b03ee0f0445d401180ea08240948b870262033c06f83a716ca0d4c0108a8104b2037400881f729222dcc0fa8555054504a6104807501be0d340108129150104c6104807500420d045404129970a03be37386c3094a060ca1a40df841201d406f8b8703920a9c5758581019e008454080ef1082211c8f687e903ee1b34292812909a2151c24140ef841201d406f8b8703920a9c57594511709037e1048075293a214c3f380211502037c57581ef1709037e1048075293a214c8fa81d9124901d60fb83a300420f1cb714053a5ce563430b8053066204c406f8075076203bc0a0845124da4be46558375064a0d44afc40ef80a65634973833101be0ec409e813102ce1aac01080bd01de0a1492b80e50aba0cba077d2e72646008c1a0802308fa03bc20580c70192010c103831a827b03acaa540df80a605dc2dc814f25ce5634029849b066216e4bae88730262059c355802101be04dc3b380c7036904de2f4893481bf03c407980eb10e60084011815d05c617a409b814b07b603bc12a80df0e5104de9678159262603ba029d58d25ce1aa47ed86810cce014a098d58d25ce185c35885ef055e4f8c0b041258b46049204ac1f718a22d144d9833b012904be05080cf0121049e09281f72bb63142092d5c9165a202c57540f98cae008a076c72f122102ce1d880e28143014429d409b8bc21ce47e5824d10c1023e01e808e80af341c95682ab005a05240808633002618ec02b801b114e04dc34d8260812f02fc09f85a902c200b404b965707220e4c65d97810192003c02380a1013605f2050cf69017e04fc0b0802d0046049c0ee865b0a120284046813481370a7c2788036811b4ee409e4087862a4a2a029c297057100f601e805182d201440b48019037a013619e8062807b00840168274803300b4010872f007a021c00c9050807b00840b08169014e4142016c14d007a00b41a38169004205fc053804d00a60d9c80a920f0652332482340538c760c4a026c539057e0b44031403d868e01340168169004218ec0929331036200f4ac085c6809b024c0168169004206ac0d0810126623f6c04d403d815a2204010802d02d2029c2e18a57209100b60a6802d010e0234010812d007a3ccc1c98295040203442e180c714ae04bc7829115056a361a01ec02d010e05d49bd9615029a023401085c314ae4c9c01e84a9048900b60168347284a33e40dd828f037100b60168204807b170c06382950166014c37d82a8805b03e4010863b007a03b40b0814d00ae276c0f982dd008e0134142802c81f3008401e863b0be61182076c14d004218ec07c834708c232940dd403d829a0084028844d007a03e40f9403d829a0d1c01e877680a3008431d403d81da033a00ec05102ee04c416a812d0a1e039c09f818902fe19b47cc803d2bba055c00e85dd0421014609882d500a2143c407821102ae3e62028c1610cda06240b78005202a3fec098852500a238fc2908c79267a1f0c1ab416f851605840c481311f3205bc80a8ffb08aa404c02f85ab203a1aa409b82b882df03e4927863c80a31a240028e3f0a42116c35582fb2022406c0288fcc826306249808189019e05fc0988069268a19b2016c167005901c603889ee80070b8c001416d879a06d20a9c53b019d03be14282a501dd01ce1b7807282730324bc0926480e7011c080809700d621d417a80c9258e5162033c21d07fd00d6081817f0a765d7c0bf8035043a01cc67a888905ea4b6c00e8117019209dc0338311042e05042e8411980460464102962d017a052425b8c77062a3e4a08cc103002e0dbc0aa8e1d07da3e4a05cc021004502d62e585d30ddd02ae77e9019202a14dc8084077947e03440ad82811c7627ba038ca3f0f8228ca010c0710042053409680ed068a01da038c07100ee00841a280ec80ef008440a81690bb2021c167814d0cd202ac09f846d00ee128c683963d27f60812055c23b004102964fe8373140501c61e98021059e053404689e90c5a571c4fe4053850a014a017c0d10cb6056a010c0a5005e01c40b080b502ea008408586ab24b202aa05ac02f014a053405c8175016902e60b086c9107e075a05ac14d005e34c410240a583b60292055c0cf07160b0a052c02f019e02ac038814d014a04b428a80b5040a0c242c540b5a41e1854024863905fa17d405a40a5814a02ae055802f029a02e46ee82028173042c02083fd0bfa03e428e40ab829a34c2052c02f0271020e2c380d080ff059c3594071805e) (q (ReplayFast.packedGroup 6 0x54027805508a621cc003806f0d4e4abc0048689002a001425587d9251a00e40008f3920ba40ac7f7903b08f20162000c03300023cd44388ffe8003000411a8fe88003187400084791e7500ce8128ffd0c3a3cda003c0090d1200540bb814f009e0154229800509561f6c92688730072124407b86af0066016cb7785f72f4e099402b80071ffa08d47f3400780121a2401c8005002a12ac3ed924d00ae001c77d82351df1015e81580071e0d00ce004804f09221abc0bb805501ee00540a7845310e6159c182801f038a07d402b80090d5e0054002803904ca01cc8128ffd205640bc2d5824100c2017c7e78fe71f3632d413c803280e700243448015000a12ac3ed924d060a5a2c01e80071df63c2c7838f010b565f4c02f8ef325b63bd2003c00726ca40ea02dc0090d1200540bb814f08a6001401c805b04ca40c481f80071e19016e0048177029e0054229887300af53dc2e597a72515015601c80150202123c231404f802a0c1400f800902ee053c01e804f00de04ac3578453081a040c02a80c90276046202ac1c50492198432f8106809f05dc00494d5002a0c1400f815f02ce053c0fa8039007a008cb4586a7002e0bd46b9810d009e0154064842d0b0e36041a081ad0b46025202ac6a7038a059c0bb803d12920e5c2b59761022e12fc36093ff0a06084c69080e28073002400a8177060a0b749fd92c707fe17cc02a85f90d5e00e40a78459002e040408182f501b2124400f80c912924d7ca2c403980120b7400a83ff0176154c0a0803908160b54160897e8073002416e83ff0b8a170437780bb028217cc963820e8013002400dc0150326102c16a828b00360b04042897e806b39fc80790350b6241b2004c015060a002401d8161017e0a5c08080e52d16040c04b8015006a03b496c8451025500d633388390b710026397803d002a0c14b45800902fa04541d580ad038a00d42e188c904fa089c9d5928a806b00540bb968b007a0024a128669060a05f40e283ab022a087401c8023002e053c2aa80350206035c09c8315078a0de413b8056809f199c957812a806b5a2c01e80ad284a005400b828b006a05dc0a78555060a05f40e283ab022a013c9fd932704a20e4c9f9404f810e12ba01ac01508aa4b640954009807200f400a8177006a013ca128149002e0a441458009272a220c25d82c1264e1154333928a809f00d42e188c9284e02b4bd386ef083201bc07b94250726068cb228915065500d601c8101020600d4027836f011a047c04c404fa84a005401e8149002e0b1201ac039006a50943344039802a0c140bb813f03b20a9c09d85c3002d00d601e9425029203e4117401d80760054225845108dd006e0d9801505ba276a002c09d00e6005400281510036117c01a818b003a06147af9001208e1d4c3a3403580e6411200dc073208a40dc002805f02a20274039801b002a062c26e801d030a39cc7af8405019e116c9f887c7204e3f4c926804f0bda00e41f88feb098a554c826400581023e7c0398315000a442486a8035046a46c201ac00500e600f400a801b1dae021406580db021e3e0481b831521aa018430784070f8e4934884803508b60c4402d80f72aca45dc1e780d510d60b5c8da80f50441016e88480ff00b65592002c07303a640dc0588073002a006c7398319000a136c06583151fd6400401a80f71a5208a422d8fd30622409c06a886b05ae131c2c38c6a8197005407e81f48163006c0588101020621d472c40b1802a00f4065810f01624c1c44140cb819e0c547b98f6f045208d47e98f830bea0f3c99b8f850de63e1a040cf9f202a01cc8228073013a006c0c88e731ebe0054042803d0102072c0654081802a0214040803d25b6072415380ca81ab50446f081b2809f40dc00a845b013a013c29287ff045243d2027c0d5206e02742928061002a183c20487c7249a116c06f804f22fd037e03080150c1e10243e3924d08b64cdc2ef822921ea00e41f840d58a320272067c015010201cc04e80cf05ea400482280d5202a037c7cf81851ebe0bcc17b8fd3209a1bcc002831704523faa06fd015208a0c6418a80051fd61bcc82683cf2ac9035600a8085007a06440c58f5f01963e7a067c209007a0352039c01b1ce6005422e80732002092c8234073802a405422e890d208e34a47e98317079e4a6202dc0df2c7900d600a81c7038a220c64e401b802a01e402d809d020a040408180cf0212055401a836f038607a400d8073133e3782084c079020201ac0818315021201149e2963d07ba0c444cf410980f218ca067c0cf1f3d04160678f9f00b601e408581b300f20c542f993f90c65037e4cf9314806b00541b7801b032600d4039405b807a008c0678f9f00f20404081887500b5033e067809d030e4052067d00100f208fc7e9940b020a08fc7e98079019e060406f4105847e3f4c0a88079007a042c9f8818f0045037e01e8f5f05e6044a067c2df0029027601e8022811f174c357406f820200543d981d680534be400c4015802a18ec014806f0076023c07b9772811f005431d806f0076059c355803d039a350c01f816a80df073401b802986ea033c00a863b0142023c01e8615020a4f8c03784950bde036424786b10282285c233801f00521d8c021827a802b033c04e803b02820dd405081cd007a005408284eb0ec6) (ReplayFast.packedGroup 6 0x14b4088826f0bea056c068826b1fa611e484e4011800200840b086ab2646008c205812d0a32007400080f501a1002e0b080070d02002c30a82ba8017000400386810042002c30f800f8216126c13180908017001c00582250151002e0008167001617042e680070042188c206841501220814033970501661472005c1f1000f0004005802b0042001c121816701260ebc011832d181a5524096829505020344956855f03a20daa003c00b0022000405c800b0056009c000800b00560e8c00f80010702002c05c83a30042003c1a083bb0f5e252c01580192c4e57745128015000e16042d282b7025a028c068807706fe208c144803f27f60fd48c040198172002c01580190002009e4f4838f147e03bc12940198002002c01583a30032007e2cf92e113dd0066000800b01720e8c015800f00420d0400c894b07020eec3d78775002a2894003812d0b021694ad682b701460474ab493fb051201da00cc00b002300440a8850a802b0004701859f1b190046000800f032604b400580b9005600440008a1f0b4e28fa008c0011c06088c4f7400f801602e41ba800f0022000400a80210122002c015801f004e04b403a851700f6006476540278016348c00080210122002cbb58027064e24743768523264211f2013c001004202440e1834b076600344db86ed264213d40d9401f8016552400080210122042c015812d0a2e01ec00cc00101a20c7402e8196802b000401080910016004400a812d00ea145c03d8ecb10421cec774401582f2002a008d5490141003e00080210122012400c81790141002e00581670eaa0052005c0150042004400f8031005200cc1cb800f004e002a019c001026d00a6018801f001e009c010801500220d2c1cb800b8016089c009800102ee1aa42b4815f25a24db4228802880170004010800b0dd2030c6d580d107fe05542b485868063000400f8507001e00840118015002204fc03e89bf03c202dc08e86a900620cb41a582e30dd2018c0c9812d05c200da018c00f03c21a9c354801500fa02dc09f89bf0736007c0108023002200c417186e902aa4fec66582828063000433484b4803f003c00881610d52042c3338012801f000401080110062007c13380e70576075c09f97152d56051c007401f8022007c013806d0025007e0008031032604b42838033004e0084011801502ee0cc4228849b013e5c54035803525820e6c01b8157061a007a01bc001014900d601884510b72115c00080bf0d56020a019c03102ce01fc1048451055d00c600080330062009c00a817702c218e417e85f5050a0a2c66d403380620cc40138021002a004405086390bea198401992f90dd213bc01a8d2101c6014a01ac001002a059c1c992d1105100ce01380312642004401b4031802a0044018831301f601fc01080230e7a0b9c0a24031802208141fc80012e2a075a013c0110b8219f40188027059210540264031800219f42e080112b56587cb8a83fe804f00040bb86130c2a125c24d809f0ac25c54239938901b900560008011002a19f400d96c90b96250c357849b0c5e5c549c48030803719f40b385cb0d610056000801b002a079c0108023052a0ac4140401b802a059c104801b00fe005c358401b8022005410481670cf2006c01380312ede0062013c0010412079c010802303260a1c096401b82ce02ec1fb866b08ae1ad200ac001002205dc00d802705fa1aac3538015040a17e406983ff2e2a127200ac0010042008cb648141002a064c096803300ee097480080d1043606a2019c00102ee09c41cc928907d100561a58014804f0004b64802f200d007605e80c68037000401096c900460784063825d1df603440ad80af0351005e0bb85d30bde009c9f19366802b00043348523255a43ba008c0010042563c048801500220074096801708a6126c957867d057211c40118079003659bc976803302ae5b9c01a80010042024422e971a806b000401080912b1e005c229801d08ba126c15c8471255e006cb3780210696048c138403380020e6c283801f2dce3e5a00fc001025a008401183a90b22007c000812d0b22078c3c1876f032a066c08e85e9296e4d2c193401f80460cb4417401b80020084ac78091002e114c22c800109364db400d80be803b0004010958f0122005c229817726da059c0af40178002008404880170116103cacc81612b1e075c000801b81a21a9c2c3401780020084ac781d2802b000401096270122019409980890816096c0c9891e8023064cb05400f91120b12004c0012ec6011c1ea4007800201c44ec4005875208da000c00100720024002803b02c24144080846f006a007435285b8800b006c0048001027e00f4011968b02ce05040088127007a008c19f95db024a0252000c00902ee053c00a800108a221ccb45803d004607d40af816708ba0c14355801705ea049c1d18005000e007c318862f0d5247840138101019a189c283833b001e1b1416986df070608c2007c02306760e8c3868833107647c48f687b5293a34946608b6c800f002400a8177029e0004228830510e655640af86ab08ba040c0b3803906da0114090400182ee053c0028009002a07d401c803d00460c14000800f010a081c2958103021a01540478045008613040f2809b0ad500160bb801501b211c49ee8100800300240bb815f029e))) (q (ReplayFast.packedGroup 5 0x2400183b124ad000e00080070012096411c802101d603c4007800300161aaca2b800c8017001c005868102ee04d40af4003800e04fc001400f8002001c07880eb0012335411c800b0d021acc9b981410cc2000c0038021004a0e5c006c34b0065002600080210046002c2838007001203340798011002a0cb400680790122064c096804b04b90036000800700161a04007807f004200541a58009004600340968013062e1512006c193062603ec1ba8063001a1cf41b040158002003c0108011018e008c00a868925ce37841a080aa802b000401080070d02003c03f80090022005407896ad267e0c0c2fb86ae802b008401940118002001c00480f101d6003c0108011002a14a40ea933f28424b9a00ac001002204fc0e08007001203ac0798681001e01fc0108023001617ac96796992566055400a80012ec60d8c0b195f4802304fc003800901e203ac340800f00fe0084171834a8013001c340800b02ee00849ba849b002200240af40118002114c04840098002001c00581f100421a0424d86e902ee1274238800f00fe008c00892b3018e03140048271002b046c00a81448023001c00586810936003c00080d1005e00440c9844b00d2161c2fb80b50de20bfa008c2fd0221003e000800b000e1a0400793750936114430a86390bea17bc1d882ad07be031c0b6400f8002002c003800f01e203ac01080110d02056c0688017069600641578e7f08a24be409440198002001c0a086ab05c6031c4d685630b0d005e00080210046002c1a080d1002234dc00b814100361aac00c401b86ea1d9423383768033008400583410022115c0ce931500a5005e010800b0022001c34082af08a20ef200ac193043900460008306801f059c00386810d62002c00d80168017001c0f8800102c2059c00580070d0200840078259002235b4b5680892b325614142834b0d56092431e86bd0a0900460b08011002a1ef417e40158022001c007868126e60aec000816102ce001c66a868112ae0084011824f00164c8c205863908fa19fc1a540118002058400886ab025a00840118519002a003c0ae8006802b00040b08167000e003c66a89490042008c12782590d02075c80b945706950046003868100421abc10280230082497a007c011001e00840118015000214b428c967b02590056008800f040a378473a9053048e3f52007c0070d02003c06681d6801f000401080910022003c011816102ce102c096851900f2001c9b980b5002a5c5c1a0804a802b14643739116801f000400386810042003a008c0070d020aec0008021002211540484011800200840b086ab2646008c00580110c72) (q (ReplayFast.packedGroup 3 0x1944003857d001200b4011813f01d2077ca12811d255a1c54423874b01ce064c09684e503f9002e0008007005a4ab42ff40098002000c1008559014e001ca128669255a18ec8de4007800600040068a3f0026001c096800b00460344100831f0ca21b3438a884710921fa43ea80090021004e000800d01a215dc51f4007800200340058023002627a40038a3e8027000c000858f0016008c00680d1040232a41c788412d7e47c450f886f03e227f2005c00300150046001800101a215f41008651014e050a007c50701cd0036001800104020a64068400b80a209d2004c00303f5001e07784a506f60302001c0070d02) (ReplayFast.packedGroup 2 0x20024003802d0046002c28c812d000a000c000800d000e0804070800b13c204fc007400d80060004003820101c200b4011800b0a4a03a44f7400b800600040038009005a0804070800d13de5094334855f001612940c9812c801b000c00080d10402)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35484 : (runProg 6 (evenMask 217) (s35484,get4 s35484 0) p35484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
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
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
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
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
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
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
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
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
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
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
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
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h20 h60 h62 h63 h64 h80 h88 h91 h102 h103 h104 h106 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s35484 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3741,(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4775 u8 8) u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1765,(R Z5544 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2558 113),Z6554,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z174,(R (R Z4016 u8 8) u102 102),(R Z7500 u64 64),Z174⟩,⟨(R Z1142 u88 88),Z4926,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1945,Z5966,Z1945,Z1945⟩,⟨(R u103 Z2823 103),Z6795,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4176,(R (R Z7652 u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1356,(R Z5093 u102 102),Z1356,Z1356⟩,⟨Z2239,(R (R Z6174 u16 16) u80 80),Z2239,Z2239⟩,⟨(R u60 Z3068 60),(R (R Z6937 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z567,Z4538,(R (R Z7747 u64 64) u104 104),Z567⟩,⟨(R u29 Z1503 29),Z5258,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6380,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3462,(R Z7265 u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3811,(R (R Z7442 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z962 u27 27),(R Z4816 u8 8),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1820,Z5603,Z1820,Z1820⟩,⟨(R u113 Z2616 113),(R Z6616 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z244,Z4061,Z7528,Z244⟩,⟨Z1187,Z4968,Z1187,Z1187⟩,⟨(R u103 Z2029 103),Z6002,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2862 u64 64),(R (R Z6821 u88 88) u104 104),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z465,(R Z4228 u106 106),(R (R Z7677 u64 64) u88 88),Z465⟩,⟨(R u91 Z1407 91),Z5121,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u60 Z2256 60),(R Z6246 u88 88),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6984 u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z595,(R (R Z4595 u102 102) u106 106),(R (R Z7775 u64 64) u104 104),Z595⟩,⟨(R u29 Z1556 29),(R Z5293 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,Z6422,Z2435,Z2435⟩,⟨Z3564,(R (R Z7300 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R (R Z7459 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u20 Z1002 20),(R Z4853 u8 8),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1836,(R Z5710 u106 106),Z1836,Z1836⟩,⟨(R u113 Z2708 113),Z6664,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z294,(R Z4096 u106 106),(R (R Z7570 u88 88) u104 104),Z294⟩,⟨Z1216,Z5006,Z1216,Z1216⟩,⟨(R Z2133 u106 106),(R (R Z6042 u16 16) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2933 113),Z6843,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z499,Z4350,Z7699,Z499⟩,⟨(R u60 (R u20 Z1433 20) 60),(R Z5160 u102 102),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u45 Z2297 45),(R (R Z6314 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3323,Z7123,Z3323,Z3323⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4675,(R (R Z7807 u64 64) u104 104),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5439,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z6462 u88 88) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3639,(R (R Z7376 u64 64) u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3978 u8 8),(R (R Z7476 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R u93 Z1083 93),(R Z4890 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1866 u104 104),(R Z5757 u102 102),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2773,(R Z6771 u104 104),Z2773,Z2773⟩⟩,⟨⟨Z334,Z4147,(R Z7622 u64 64),Z334⟩,⟨Z1329,Z5043,Z1329,Z1329⟩,⟨Z2209,Z6080,Z2209,Z2209⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6861 u104 104),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z542,Z4445,Z7721,Z542⟩,⟨(R u93 Z1487 93),Z5218,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2322 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3385,(R (R Z7195 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R Z746 u16 16),(R Z4751 u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5494,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6502 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3703,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u1 Z18 1)⟩,⟨(R u20 Z896 20),(R Z4780 u8 8),(R u20 Z896 20),(R u20 Z896 20)⟩,⟨Z1789,(R Z5553 u102 102),Z1789,Z1789⟩,⟨(R u49 Z2586 49),(R Z6566 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4027 u8 8),(R Z7509 u88 88),(R Z188 u84 84)⟩,⟨Z1146,Z4931,Z1146,Z1146⟩,⟨Z1949,Z5976,Z1949,Z1949⟩,⟨Z2840,Z6803,Z2840,Z2840⟩⟩,⟨⟨(R u1 Z420 1),Z4200,(R (R Z7660 u88 88) u104 104),(R u1 Z420 1)⟩,⟨(R u91 Z1388 91),Z5098,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2243,(R Z6186 u88 88),Z2243,Z2243⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z6941 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z574,(R Z4556 u102 102),(R Z7753 u64 64),Z574⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5263,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2383 45),Z6388,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3496,(R (R Z7271 u64 64) u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z35,Z3821,(R (R Z7446 u16 16) u80 80),Z35⟩,⟨(R u20 Z990 20),(R Z4821 u8 8),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1824,Z5612,Z1824,Z1824⟩,⟨(R u60 Z2645 60),(R Z6624 u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z264,Z4070,Z7537,Z264⟩,⟨(R Z1196 u88 88),Z4974,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2047,Z6012,Z2047,Z2047⟩,⟨Z2871,(R Z6825 u88 88),Z2871,Z2871⟩⟩,⟨⟨Z472,Z4236,(R (R Z7684 u64 64) u88 88),Z472⟩,⟨(R u91 Z1411 91),(R Z5139 u102 102),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨Z2260,(R (R Z6293 u16 16) u80 80),Z2260,Z2260⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7009 u104 104),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z605,(R Z4602 u102 102),Z7784,Z605⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5303,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6430,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3591,(R (R Z7305 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R (R (R Z7463 u16 16) u80 80) u104 104),(R u65 Z69 65)⟩,⟨(R u20 Z1006 20),(R (R Z4861 u8 8) u106 106),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1840,(R (R Z5718 u102 102) u106 106),Z1840,Z1840⟩,⟨Z2734,Z6694,Z2734,Z2734⟩⟩,⟨⟨(R Z298 u102 102),Z4104,(R (R Z7577 u64 64) u88 88),(R Z298 u102 102)⟩,⟨(R u93 (R u91 Z1281 91) 93),(R Z5014 u106 106),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2152,Z6052,Z2152,Z2152⟩,⟨(R u62 Z2952 62),(R Z6848 u104 104),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z508 u106 106),Z4356,(R Z7705 u104 104),(R Z508 u106 106)⟩,⟨Z1451,(R Z5174 u106 106),Z1451,Z1451⟩,⟨(R u45 Z2303 45),(R (R Z6321 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3331,Z7158,Z3331,Z3331⟩⟩,⟨⟨Z671,(R Z4733 u8 8),(R (R Z7816 u64 64) u104 104),Z671⟩,⟨(R Z1654 u88 88),Z5458,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2510 113),(R Z6470 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3645,(R (R Z7398 u16 16) u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3984 u8 8),(R (R Z7480 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1107,Z4907,Z1107,Z1107⟩,⟨Z1871,Z5779,Z1871,Z1871⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R Z6780 u16 16) u80 80),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4155 u102 102),(R Z7637 u88 88),(R u103 Z341 103)⟩,⟨Z1336,Z5060,Z1336,Z1336⟩,⟨Z2215,Z6092,Z2215,Z2215⟩,⟨(R u60 Z3007 60),Z6867,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u91 Z546 91),Z4452,Z7730,(R u91 Z546 91)⟩,⟨(R u93 Z1491 93),(R Z5226 u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),Z6350,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3424,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3424,Z3424⟩⟩,⟨⟨Z767,(R Z4757 u8 8),Z767,Z767⟩,⟨Z1730,(R Z5512 u102 102),Z1730,Z1730⟩,⟨(R u49 Z2529 49),Z6518,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3710,(R (R Z7414 u16 16) u80 80),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,(R (R Z7434 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z926,(R Z4803 u8 8),Z926,Z926⟩,⟨Z1799,(R Z5568 u106 106),Z1799,Z1799⟩,⟨(R u113 Z2602 113),Z6580,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4032 u8 8),Z7516,(R Z192 u84 84)⟩,⟨Z1152,Z4953,Z1152,Z1152⟩,⟨(R u103 Z2019 103),(R Z5984 u88 88),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2846,(R Z6810 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z440 65),Z4211,(R (R Z7664 u88 88) u104 104),(R u65 Z440 65)⟩,⟨(R u91 Z1392 91),(R Z5106 u102 102),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u60 Z2248 60),Z6210,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z581,Z4567,(R Z7758 u64 64),Z581⟩,⟨(R u93 Z1527 93),Z5271,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2395 45),(R Z6404 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3527,(R Z7291 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R (R Z7450 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u20 Z994 20),(R (R Z4829 u8 8) u102 102),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1828,(R Z5620 u102 102),Z1828,Z1828⟩,⟨Z2666,Z6640,Z2666,Z2666⟩⟩,⟨⟨(R Z270 u8 8),Z4080,Z7550,(R Z270 u8 8)⟩,⟨(R u20 Z1202 20),(R Z4982 u102 102),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R (R Z2054 u8 8) u39 39),Z6022,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6831 u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z478,Z4318,(R Z7689 u104 104),Z478⟩,⟨Z1425,Z5144,Z1425,Z1425⟩,⟨Z2275,(R (R Z6300 u16 16) u80 80),Z2275,Z2275⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R Z7035 u64 64),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4608 u102 102),(R Z7797 u104 104),(R Z612 u80 80)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5425,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R Z2482 u104 104),Z6440,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3616,(R (R Z7335 u88 88) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3881,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u1 Z90 1)⟩,⟨(R u20 Z1011 20),(R (R (R Z4869 u8 8) u102 102) u106 106),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1852,(R Z5732 u106 106),Z1852,Z1852⟩,⟨(R u62 Z2748 62),Z6748,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z317,Z4123,(R Z7587 u64 64),Z317⟩,⟨(R u93 (R u91 Z1293 91) 93),(R (R Z5022 u102 102) u106 106),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2159,Z6062,Z2159,Z2159⟩,⟨(R u60 Z2962 60),Z6853,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z512,Z4380,(R Z7710 u104 104),Z512⟩,⟨(R u29 Z1471 29),Z5208,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2314 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3339,(R Z7180 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z696,(R Z4738 u8 8),Z7821,Z696⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5466 u106 106),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),(R Z6480 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3652,(R (R Z7402 u16 16) u80 80),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3998 u8 8),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z128 65)⟩,⟨Z1117,(R Z4912 u102 102),Z1117,Z1117⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5802 u102 102),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u63 Z2796 63),(R (R Z6784 u16 16) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4164 u106 106),(R (R Z7642 u64 64) u88 88),(R u103 Z345 103)⟩,⟨Z1346,(R Z5066 u106 106),Z1346,Z1346⟩,⟨Z2224,Z6120,Z2224,Z2224⟩,⟨(R u60 Z3054 60),(R Z6873 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z551,(R Z4526 u106 106),Z7738,Z551⟩,⟨(R u93 Z1495 93),Z5231,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2331 45),Z6358,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3437,(R Z7228 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R Z774 u80 80),(R Z4762 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1736,Z5517,Z1736,Z1736⟩,⟨(R u113 Z2550 113),(R Z6538 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3718,(R (R Z7418 u16 16) u80 80),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3771,(R (R Z7438 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z932 u84 84),(R Z4808 u8 8),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u103 Z1810 103),Z5598,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2612 113),(R Z6606 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4050,(R Z7521 u64 64),(R u65 Z226 65)⟩,⟨Z1164,Z4960,Z1164,Z1164⟩,⟨(R (R u103 Z2025 103) u104 104),Z5992,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2853,(R Z6817 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z452 65),(R Z4219 u102 102),(R (R Z7672 u64 64) u88 88),(R u65 Z452 65)⟩,⟨(R u91 Z1396 91),Z5116,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u60 Z2252 60),Z6226,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z6974 u88 88) u104 104),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z589,Z4573,(R Z7770 u104 104),Z589⟩,⟨(R u93 Z1532 93),(R Z5279 u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2412 109),Z6412,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3553,(R (R Z7296 u16 16) u80 80),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R (R Z7454 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u20 Z998 20),(R Z4834 u8 8),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1832,(R Z5634 u106 106),Z1832,Z1832⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6652 u64 64),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z284,(R Z4085 u102 102),Z7558,Z284⟩,⟨(R u20 Z1208 20),Z4987,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2107,Z6032,Z2107,Z2107⟩,⟨(R u49 Z2902 49),(R Z6838 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z488,(R Z4336 u102 102),Z7694,Z488⟩,⟨(R u60 Z1429 60),Z5152,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z6309 u16 16) u80 80),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3318,(R (R Z7076 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z616 u80 80),(R Z4652 u106 106),(R Z7803 u104 104),(R Z616 u80 80)⟩,⟨(R Z1628 u64 64),(R Z5434 u102 102),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6454 u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3632,(R (R Z7342 u64 64) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3885,(R (R Z7472 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R u93 Z1070 93),(R (R Z4883 u8 8) u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1859,Z5739,Z1859,Z1859⟩,⟨(R u62 Z2752 62),(R Z6756 u104 104),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u103 Z330 103),Z4135,(R (R Z7611 u64 64) u104 104),(R u103 Z330 103)⟩,⟨Z1316,(R Z5036 u106 106),Z1316,Z1316⟩,⟨Z2189,(R Z6072 u104 104),Z2189,Z2189⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z6857 u104 104),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z530,(R Z4433 u102 102),Z7716,Z530⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5213 u102 102),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2318 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3359,(R (R Z7191 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4744 u8 8) u106 106),Z7833,(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5475 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2518 113),(R (R Z6490 u64 64) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3689,(R (R Z7406 u16 16) u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z141,(R Z4009 u8 8),Z7494,Z141⟩,⟨Z1128,Z4917,Z1128,Z1128⟩,⟨Z1936,(R Z5839 u106 106),Z1936,Z1936⟩,⟨(R u103 Z2816 103),(R (R Z6788 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4171,(R Z7646 u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1350,Z5088,Z1350,Z1350⟩,⟨Z2235,Z6148,Z2235,Z2235⟩,⟨(R u60 Z3061 60),(R (R Z6933 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u91 Z557 91),Z4531,(R Z7742 u104 104),(R u91 Z557 91)⟩,⟨(R u93 Z1499 93),(R Z5240 u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6366,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3455,(R Z7235 u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4770 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5536,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2554 113),Z6546,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3735,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,(R (R (R Z7427 u16 16) u80 80) u88 88),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4777 u8 8) u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1786 u39 39),Z5546,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2575,Z6560,Z2575,Z2575⟩⟩,⟨⟨Z178,(R (R Z4023 u8 8) u106 106),(R Z7501 u88 88),Z178⟩,⟨(R Z1143 u88 88),Z4927,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1946,(R (R Z5970 u16 16) u80 80),Z1946,Z1946⟩,⟨(R u103 Z2829 103),Z6796,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4194,(R Z7654 u88 88),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1357,(R Z5095 u106 106),Z1357,Z1357⟩,⟨Z2240,Z6178,Z2240,Z2240⟩,⟨(R u60 Z3072 60),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z568,Z4539,Z7748,Z568⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5259 u102 102),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2359 109),Z6382,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3463,(R Z7266 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3816,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z31 65)⟩,⟨(R u91 Z979 91),(R (R Z4817 u8 8) u102 102),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1821,Z5604,Z1821,Z1821⟩,⟨(R u113 Z2617 113),(R Z6618 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z247,Z4065,Z7532,Z247⟩,⟨Z1192,Z4969,Z1192,Z1192⟩,⟨Z2041,Z6004,Z2041,Z2041⟩,⟨(R Z2866 u64 64),(R Z6822 u88 88),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z466,Z4231,(R Z7679 u88 88),Z466⟩,⟨(R u91 Z1408 91),Z5122,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2257,Z6254,Z2257,Z2257⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6987,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z599,(R (R Z4596 u102 102) u106 106),Z7776,Z599⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5294 u106 106),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R Z2456 u64 64),Z6424,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3566,(R (R Z7301 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z66 65)⟩,⟨(R u20 Z1003 20),(R Z4854 u8 8),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1837,Z5711,Z1837,Z1837⟩,⟨(R u113 Z2713 113),Z6668,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4099,(R Z7572 u88 88),(R Z295 u102 102)⟩,⟨(R u20 Z1219 20),Z5007,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2146,Z6046,Z2146,Z2146⟩,⟨Z2942,Z6845,Z2942,Z2942⟩⟩,⟨⟨Z502,Z4352,Z7700,Z502⟩,⟨(R u91 Z1440 91),(R Z5161 u102 102),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u45 Z2298 45),(R (R Z6316 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3325,Z7125,Z3325,Z3325⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4676,(R Z7808 u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1639,Z5454,Z1639,Z1639⟩,⟨(R u113 Z2507 113),(R (R Z6464 u88 88) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3641,Z7383,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3979 u8 8),(R (R Z7477 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1091,(R Z4894 u8 8),Z1091,Z1091⟩,⟨(R Z1867 u104 104),(R Z5768 u106 106),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R Z2781 u102 102) u126 126),Z6772,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u103 Z335 103),Z4151,(R Z7631 u64 64),(R u103 Z335 103)⟩,⟨Z1330,Z5047,Z1330,Z1330⟩,⟨Z2210,Z6082,Z2210,Z2210⟩,⟨(R u60 Z3002 60),(R (R Z6862 u64 64) u104 104),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z543,Z4446,(R Z7722 u64 64),Z543⟩,⟨(R u93 Z1488 93),Z5222,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2323 109),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3417,(R (R Z7197 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R Z747 u16 16),(R Z4753 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1712,Z5495,Z1712,Z1712⟩,⟨(R u49 Z2525 49),(R Z6504 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3706,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3761,(R (R (R Z7431 u16 16) u80 80) u88 88),(R u65 Z19 65)⟩,⟨Z900,(R Z4799 u8 8),Z900,Z900⟩,⟨(R u103 Z1796 103),(R Z5554 u102 102),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2587 49),(R Z6572 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z189,(R Z4028 u8 8),(R (R Z7511 u64 64) u88 88),Z189⟩,⟨(R Z1147 u88 88),Z4932,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1950,Z5978,Z1950,Z1950⟩,⟨Z2841,(R Z6805 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u1 Z421 1),Z4202,(R (R Z7661 u88 88) u104 104),(R u1 Z421 1)⟩,⟨(R u91 Z1389 91),Z5102,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2244,(R Z6188 u88 88),Z2244,Z2244⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z6942 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z575,(R Z4561 u106 106),Z7754,Z575⟩,⟨(R u29 Z1508 29),Z5264,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6392,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3506,Z7275,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R (R Z7447 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u20 Z991 20),(R Z4822 u8 8),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1825,Z5613,Z1825,Z1825⟩,⟨(R u60 (R u20 Z2646 20) 60),(R (R Z6626 u64 64) u104 104),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨Z265,Z4077,(R Z7538 u64 64),Z265⟩,⟨(R Z1197 u88 88),Z4975,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2051 u39 39),Z6014,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2877,(R Z6826 u88 88),Z2877,Z2877⟩⟩,⟨⟨Z475,Z4239,(R (R Z7686 u64 64) u88 88),Z475⟩,⟨(R u91 Z1412 91),(R Z5141 u106 106),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u60 Z2261 60),(R (R Z6294 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3310,(R Z7011 u104 104),Z3310,Z3310⟩⟩,⟨⟨Z606,(R Z4603 u102 102),(R Z7786 u64 64),Z606⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5418,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6432,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3613,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R (R (R Z7464 u16 16) u80 80) u104 104),(R u65 Z70 65)⟩,⟨(R u20 Z1007 20),(R Z4862 u8 8),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1846,(R Z5719 u102 102),Z1846,Z1846⟩,⟨(R u62 Z2736 62),Z6704,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R Z299 u102 102),Z4105,Z7578,(R Z299 u102 102)⟩,⟨(R u93 Z1286 93),Z5015,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,(R Z6054 u88 88),Z2156,Z2156⟩,⟨(R u62 (R u60 Z2957 60) 62),Z6849,(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨(R Z509 u106 106),Z4370,(R Z7706 u104 104),(R Z509 u106 106)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5178,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2306 45),(R (R Z6322 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3333,Z7164,Z3333,Z3333⟩⟩,⟨⟨(R Z693 u16 16),(R Z4734 u8 8),(R (R Z7817 u64 64) u104 104),(R Z693 u16 16)⟩,⟨(R Z1655 u80 80),Z5459,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2511 113),(R Z6472 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3647,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3990 u8 8),(R (R Z7481 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1108,Z4908,Z1108,Z1108⟩,⟨(R u45 Z1879 45),(R (R Z5796 u102 102) u106 106),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R (R Z6781 u16 16) u80 80) u88 88),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4156 u102 102),(R Z7638 u88 88),(R u103 Z342 103)⟩,⟨Z1341,Z5062,Z1341,Z1341⟩,⟨Z2217,Z6094,Z2217,Z2217⟩,⟨(R u91 Z3041 91),(R Z6868 u64 64),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨Z547,Z4513,(R Z7731 u64 64),Z547⟩,⟨(R u93 Z1492 93),(R Z5228 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2328 109),Z6352,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3427,(R Z7203 u88 88),Z3427,Z3427⟩⟩,⟨⟨(R Z771 u80 80),(R Z4758 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1733,(R Z5514 u106 106),Z1733,Z1733⟩,⟨(R u49 Z2530 49),(R Z6530 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3712,(R (R (R Z7415 u16 16) u80 80) u104 104),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3765,(R (R Z7435 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z927,(R (R Z4804 u8 8) u102 102),Z927,Z927⟩,⟨Z1800,Z5572,Z1800,Z1800⟩,⟨(R u113 Z2603 113),Z6584,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z193 u84 84),(R Z4034 u8 8),Z7517,(R Z193 u84 84)⟩,⟨Z1154,Z4955,Z1154,Z1154⟩,⟨(R u103 Z2021 103),Z5986,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2847,Z6811,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z441 65),Z4212,(R (R (R Z7666 u64 64) u88 88) u104 104),(R u65 Z441 65)⟩,⟨(R u91 Z1393 91),Z5109,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2249,Z6212,Z2249,Z2249⟩,⟨(R u62 Z3176 62),Z6948,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z585,Z4568,Z7760,Z585⟩,⟨(R u93 Z1528 93),Z5272,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6406,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3531,(R (R Z7293 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,(R (R Z7451 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u20 Z995 20),(R (R Z4831 u8 8) u106 106),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1829,(R Z5621 u102 102),Z1829,Z1829⟩,⟨(R Z2675 u124 124),Z6644,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z275,Z4081,Z7552,Z275⟩,⟨Z1203,(R Z4984 u106 106),Z1203,Z1203⟩,⟨(R (R Z2055 u8 8) u39 39),Z6024,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R (R Z2891 u88 88) u104 104),Z6832,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z479,Z4325,Z7690,Z479⟩,⟨(R u60 Z1426 60),(R Z5148 u102 102),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2277,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2277,Z2277⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z7068 u16 16) u80 80),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4649 u106 106),(R Z7798 u104 104),(R Z613 u80 80)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5426,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6448 u64 64),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3618,(R Z7338 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3882,(R (R Z7468 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z1042,(R (R Z4870 u8 8) u102 102),Z1042,Z1042⟩,⟨Z1853,(R Z5733 u106 106),Z1853,Z1853⟩,⟨(R u62 Z2749 62),(R (R Z6749 u16 16) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4124,Z7591,(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1299 93),(R Z5023 u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2160,Z6064,Z2160,Z2160⟩,⟨(R u62 Z2965 62),Z6854,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z513,Z4400,(R (R Z7711 u64 64) u104 104),Z513⟩,⟨(R u29 Z1473 29),Z5209,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3351,Z7181,Z3351,Z3351⟩⟩,⟨⟨Z714,(R Z4740 u8 8),(R Z7822 u64 64),Z714⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5468,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2515 113),(R Z6482 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3656,(R (R (R Z7403 u16 16) u80 80) u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4000 u8 8),(R (R Z7486 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1119,(R Z4914 u106 106),Z1119,Z1119⟩,⟨Z1925,(R Z5803 u102 102),Z1925,Z1925⟩,⟨(R u63 Z2802 63),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u103 Z346 103),Z4166,(R Z7643 u88 88),(R u103 Z346 103)⟩,⟨Z1347,Z5067,Z1347,Z1347⟩,⟨Z2225,(R Z6124 u88 88),Z2225,Z2225⟩,⟨(R u60 Z3055 60),(R (R Z6902 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4527 u106 106),Z7739,(R u91 Z554 91)⟩,⟨(R u93 Z1496 93),Z5236,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6360,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3451,(R (R Z7230 u88 88) u104 104),Z3451,Z3451⟩⟩,⟨⟨Z776,(R Z4763 u8 8),Z776,Z776⟩,⟨Z1737,Z5532,Z1737,Z1737⟩,⟨(R u113 Z2551 113),(R Z6540 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3719,(R (R Z7419 u16 16) u80 80),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3773,(R (R Z7439 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z933 u84 84),(R Z4809 u8 8),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1815,(R Z5599 u102 102),Z1815,Z1815⟩,⟨(R u113 Z2613 113),(R Z6608 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4051,Z7522,(R u65 Z227 65)⟩,⟨Z1167,Z4961,Z1167,Z1167⟩,⟨(R (R u103 Z2026 103) u104 104),Z5996,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2856,(R Z6818 u88 88),Z2856,Z2856⟩⟩,⟨⟨Z455,(R Z4220 u102 102),(R Z7673 u88 88),Z455⟩,⟨(R u91 Z1400 91),Z5117,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨Z2253,(R (R Z6234 u16 16) u80 80),Z2253,Z2253⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z6975 u88 88),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z590 u16 16),Z4575,(R Z7771 u104 104),(R Z590 u16 16)⟩,⟨(R u93 Z1534 93),(R Z5280 u102 102),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6414,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3559,(R (R Z7297 u16 16) u80 80),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R (R Z7455 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u20 Z999 20),(R Z4849 u8 8),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1833,Z5639,Z1833,Z1833⟩,⟨(R (R Z2679 u84 84) u124 124),Z6656,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z285,(R Z4088 u102 102),(R Z7565 u64 64),Z285⟩,⟨Z1210,Z5002,Z1210,Z1210⟩,⟨(R u109 Z2121 109),Z6034,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2908 49),(R Z6840 u104 104),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z491,(R Z4341 u106 106),(R Z7696 u64 64),Z491⟩,⟨(R u20 Z1430 20),Z5153,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z6310 u16 16) u80 80),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3319,(R (R Z7077 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z617 u80 80),(R Z4655 u106 106),(R Z7804 u104 104),(R Z617 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5436 u106 106),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),(R Z6456 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3633,(R Z7345 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3886,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u1 Z101 1)⟩,⟨(R u93 Z1076 93),(R (R Z4884 u8 8) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1860,Z5743,Z1860,Z1860⟩,⟨(R u62 Z2754 62),Z6757,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z331,Z4138,Z7612,Z331⟩,⟨Z1321,(R Z5037 u106 106),Z1321,Z1321⟩,⟨Z2197,Z6074,Z2197,Z2197⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z6858 u104 104),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R Z536 u27 27),(R Z4441 u106 106),(R Z7717 u64 64),(R Z536 u27 27)⟩,⟨(R u93 Z1484 93),(R Z5215 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),(R (R Z6338 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3373,(R (R Z7192 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R Z721 u80 80),(R Z4745 u8 8),Z7834,(R Z721 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5476 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2519 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3690,(R (R Z7407 u16 16) u80 80),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4011 u8 8),Z7496,(R u20 Z161 20)⟩,⟨Z1138,Z4922,Z1138,Z1138⟩,⟨Z1937,(R Z5843 u106 106),Z1937,Z1937⟩,⟨Z2817,(R (R Z6790 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4172,(R Z7647 u88 88),(R (R Z401 u80 80) u104 104)⟩,⟨Z1353,Z5089,Z1353,Z1353⟩,⟨Z2236,Z6158,Z2236,Z2236⟩,⟨(R u60 Z3062 60),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u91 Z558 91),Z4532,(R Z7743 u104 104),(R u91 Z558 91)⟩,⟨Z1500,Z5241,Z1500,Z1500⟩,⟨(R u45 Z2336 45),Z6368,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3456,Z7241,Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4771 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1761 u102 102),Z5537,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2555 113),Z6548,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3737,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3758,(R (R (R Z7428 u16 16) u80 80) u88 88),(R u1 Z6 1)⟩,⟨Z883,(R Z4778 u8 8),Z883,Z883⟩,⟨(R Z1787 u39 39),Z5547,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2576 49),Z6562,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z180,(R (R Z4024 u8 8) u106 106),(R Z7505 u88 88),Z180⟩,⟨(R Z1144 u88 88),(R Z4928 u102 102),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1947,(R (R Z5972 u16 16) u80 80),Z1947,Z1947⟩,⟨(R u103 Z2832 103),Z6799,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u1 Z408 1),Z4195,(R Z7655 u88 88),(R u1 Z408 1)⟩,⟨Z1358,Z5096,Z1358,Z1358⟩,⟨Z2241,Z6182,Z2241,Z2241⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z6939 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z569,(R Z4553 u102 102),Z7749,Z569⟩,⟨(R u29 Z1505 29),(R Z5261 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2381 u102 102) u106 106) u126 126),Z6384,(R (R (R Z2381 u102 102) u106 106) u126 126),(R (R (R Z2381 u102 102) u106 106) u126 126)⟩,⟨Z3465,(R Z7269 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3817,(R (R Z7444 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u91 Z980 91),(R (R Z4819 u8 8) u106 106),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1822,(R Z5608 u102 102),Z1822,Z1822⟩,⟨Z2626,(R Z6620 u104 104),Z2626,Z2626⟩⟩,⟨⟨Z255,Z4067,Z7533,Z255⟩,⟨Z1193,(R Z4970 u102 102),Z1193,Z1193⟩,⟨Z2042,Z6006,Z2042,Z2042⟩,⟨Z2867,(R Z6823 u88 88),Z2867,Z2867⟩⟩,⟨⟨Z469,Z4232,(R (R Z7681 u64 64) u88 88),Z469⟩,⟨(R u91 Z1409 91),Z5123,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u60 Z2258 60),Z6270,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6989,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z600,(R Z4600 u102 102),Z7779,Z600⟩,⟨(R u29 Z1567 29),Z5298,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6426,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3570,(R (R Z7302 u16 16) u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R (R (R Z7461 u16 16) u80 80) u104 104),(R u65 Z67 65)⟩,⟨(R u20 Z1004 20),(R Z4855 u8 8),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1838,Z5712,Z1838,Z1838⟩,⟨(R u113 Z2719 113),(R Z6672 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z296 u102 102),Z4100,(R Z7573 u88 88),(R Z296 u102 102)⟩,⟨Z1254,Z5008,Z1254,Z1254⟩,⟨Z2150,Z6048,Z2150,Z2150⟩,⟨Z2946,Z6846,Z2946,Z2946⟩⟩,⟨⟨Z506,Z4354,Z7702,Z506⟩,⟨(R u91 Z1442 91),(R Z5172 u106 106),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u45 Z2299 45),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3326,(R Z7127 u64 64),Z3326,Z3326⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4680,(R Z7809 u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1645,(R Z5455 u102 102),Z1645,Z1645⟩,⟨(R u113 Z2508 113),(R Z6466 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3642,(R Z7387 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3980 u8 8),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z116 65)⟩,⟨Z1095,Z4904,Z1095,Z1095⟩,⟨(R Z1869 u104 104),(R Z5769 u106 106),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2782 u126 126),Z6776,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u103 Z336 103),Z4152,(R Z7633 u88 88),(R u103 Z336 103)⟩,⟨Z1333,Z5058,Z1333,Z1333⟩,⟨Z2211,Z6086,Z2211,Z2211⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6863,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u91 Z544 91),Z4449,Z7723,(R u91 Z544 91)⟩,⟨(R u93 Z1489 93),Z5224,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2324 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3418,(R (R Z7199 u16 16) u80 80),Z3418,Z3418⟩⟩,⟨⟨(R Z748 u16 16),(R Z4754 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1723,Z5499,Z1723,Z1723⟩,⟨(R u49 Z2527 49),Z6510,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3707,(R (R Z7412 u16 16) u80 80),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u65 Z20 65)⟩,⟨Z901,(R Z4800 u8 8),Z901,Z901⟩,⟨(R u103 Z1797 103),(R Z5555 u102 102),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2589 49),Z6576,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4029 u8 8),Z7513,(R Z190 u84 84)⟩,⟨Z1148,Z4933,Z1148,Z1148⟩,⟨(R u103 Z2015 103),Z5980,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2843,Z6807,Z2843,Z2843⟩⟩,⟨⟨(R u1 Z426 1),Z4203,(R (R Z7662 u88 88) u104 104),(R u1 Z426 1)⟩,⟨(R u91 Z1390 91),Z5104,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u60 Z2245 60),Z6190,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z6943 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z579,(R Z4563 u106 106),Z7756,Z579⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5268 u102 102),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2386 45),(R Z6398 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3512,Z7278,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3829,(R (R Z7448 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u20 Z992 20),(R Z4827 u8 8),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1826,(R (R Z5618 u102 102) u106 106),Z1826,Z1826⟩,⟨(R u60 (R u20 Z2648 20) 60),Z6632,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z266,Z4078,Z7546,Z266⟩,⟨(R Z1198 u88 88),Z4980,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2052 u8 8) u39 39),Z6016,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R Z2888 u88 88),(R (R Z6828 u64 64) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z476,Z4314,(R (R Z7687 u64 64) u88 88),Z476⟩,⟨Z1413,Z5142,Z1413,Z1413⟩,⟨(R u60 Z2262 60),(R (R Z6296 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),Z7017,(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z607,(R Z4604 u102 102),Z7788,Z607⟩,⟨(R u93 Z1581 93),Z5420,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2467,Z6436,Z2467,Z2467⟩,⟨Z3614,Z7317,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R (R (R Z7465 u16 16) u80 80) u104 104),(R u65 Z71 65)⟩,⟨(R u20 Z1008 20),(R Z4863 u8 8),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1847,(R Z5720 u102 102),Z1847,Z1847⟩,⟨(R u62 Z2742 62),(R Z6708 u64 64),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z300,Z4108,Z7582,Z300⟩,⟨(R u93 Z1287 93),Z5016,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2157,(R Z6056 u88 88),Z2157,Z2157⟩,⟨(R u62 (R u60 Z2958 60) 62),Z6850,(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨(R Z510 u106 106),Z4378,(R Z7707 u104 104),(R Z510 u106 106)⟩,⟨(R u29 Z1468 29),Z5179,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6324 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3335,(R (R Z7173 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R Z694 u16 16),(R Z4736 u8 8),Z7818,(R Z694 u16 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5460,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2512 113),(R Z6474 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3649,(R (R Z7400 u16 16) u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3994 u8 8),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z126 65)⟩,⟨Z1111,Z4910,Z1111,Z1111⟩,⟨(R u45 Z1880 45),(R (R Z5797 u102 102) u106 106),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R Z6782 u16 16) u80 80),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z343,(R Z4162 u106 106),(R Z7639 u88 88),Z343⟩,⟨Z1344,Z5063,Z1344,Z1344⟩,⟨Z2220,Z6096,Z2220,Z2220⟩,⟨(R u91 Z3045 91),Z6869,(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨(R u91 Z548 91),Z4515,Z7734,(R u91 Z548 91)⟩,⟨(R u93 Z1493 93),Z5229,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2329,(R Z6354 u88 88),Z2329,Z2329⟩,⟨Z3433,Z7208,Z3433,Z3433⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4759 u8 8) u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1734,Z5515,Z1734,Z1734⟩,⟨(R u49 Z2532 49),Z6534,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3715,(R (R Z7416 u16 16) u80 80),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3767,(R (R (R Z7436 u16 16) u80 80) u104 104),(R u65 Z24 65)⟩,⟨(R Z930 u84 84),(R (R Z4806 u8 8) u106 106),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u103 Z1808 103),Z5573,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2604 113),(R Z6600 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4035 u8 8),Z7519,(R u1 Z195 1)⟩,⟨Z1155,(R Z4957 u102 102),Z1155,Z1155⟩,⟨(R u103 Z2022 103),Z5988,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2850,Z6813,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z446 65),Z4215,(R Z7668 u88 88),(R u65 Z446 65)⟩,⟨(R u91 Z1394 91),Z5110,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u60 Z2250 60),Z6222,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z6952,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4571,(R Z7767 u64 64),(R Z587 u16 16)⟩,⟨(R u93 Z1529 93),Z5273,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2409 109),Z6408,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3536,(R (R Z7294 u16 16) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3859,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z42 1)⟩,⟨(R u20 Z996 20),(R Z4832 u8 8),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1830,(R Z5632 u106 106),Z1830,Z1830⟩,⟨(R (R Z2676 u84 84) u124 124),Z6646,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z276,Z4083,Z7553,Z276⟩,⟨Z1205,Z4985,Z1205,Z1205⟩,⟨Z2083,(R Z6026 u64 64),Z2083,Z2083⟩,⟨(R (R Z2892 u88 88) u104 104),Z6833,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z483,Z4326,Z7691,Z483⟩,⟨(R u20 Z1427 20),(R Z5150 u106 106),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2286,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2286,Z2286⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R (R Z7070 u16 16) u80 80) u88 88),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4650 u106 106),(R Z7800 u104 104),(R Z614 u80 80)⟩,⟨(R u93 Z1593 93),Z5432,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6450 u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3619,(R Z7339 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3883,(R (R Z7469 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R u29 Z1044 29),(R (R Z4871 u8 8) u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1854,(R Z5734 u106 106),Z1854,Z1854⟩,⟨Z2750,(R Z6752 u88 88),Z2750,Z2750⟩⟩,⟨⟨Z328,Z4130,(R Z7605 u104 104),Z328⟩,⟨Z1307,(R Z5024 u102 102),Z1307,Z1307⟩,⟨Z2161,Z6066,Z2161,Z2161⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z6855 u64 64),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z517,Z4426,Z7712,Z517⟩,⟨(R u29 Z1475 29),Z5211,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2316 109),(R (R Z6332 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3352,(R (R Z7188 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R Z718 u80 80),(R Z4741 u8 8),Z7830,(R Z718 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5469,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2516 113),(R Z6484 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3675,(R (R Z7404 u16 16) u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4006 u8 8),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z130 65)⟩,⟨Z1120,Z4915,Z1120,Z1120⟩,⟨Z1928,(R Z5807 u102 102),Z1928,Z1928⟩,⟨(R u63 Z2805 63),(R (R Z6786 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z347,Z4167,(R (R Z7644 u88 88) u104 104),Z347⟩,⟨Z1348,Z5068,Z1348,Z1348⟩,⟨Z2229,Z6126,Z2229,Z2229⟩,⟨(R u60 Z3056 60),(R (R Z6917 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4528 u106 106),(R Z7740 u64 64),(R u91 Z555 91)⟩,⟨(R u93 Z1497 93),Z5237,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2333 45),Z6362,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3452,(R Z7232 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4764 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1754,(R Z5533 u102 102),Z1754,Z1754⟩,⟨(R u113 Z2552 113),Z6542,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3722,(R (R Z7420 u16 16) u80 80),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3774,(R (R Z7440 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z934,(R Z4813 u8 8),Z934,Z934⟩,⟨Z1818,(R Z5601 u106 106),Z1818,Z1818⟩,⟨(R u113 Z2614 113),(R Z6610 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4055,Z7524,(R u65 Z232 65)⟩,⟨Z1170,Z4962,Z1170,Z1170⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5998 u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2859,(R Z6819 u88 88),Z2859,Z2859⟩⟩,⟨⟨Z459,(R Z4226 u106 106),(R Z7674 u88 88),Z459⟩,⟨(R u91 Z1403 91),(R Z5118 u102 102),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u60 Z2254 60),Z6238,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z6977 u88 88),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R Z591 u16 16),Z4576,(R Z7773 u104 104),(R Z591 u16 16)⟩,⟨Z1553,(R Z5281 u102 102),Z1553,Z1553⟩,⟨(R u109 Z2421 109),(R Z6418 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3560,(R (R Z7298 u16 16) u80 80),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R (R Z7456 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u20 Z1000 20),(R (R Z4850 u8 8) u102 102),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1834,Z5643,Z1834,Z1834⟩,⟨(R (R Z2680 u84 84) u124 124),Z6658,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z287,(R Z4094 u106 106),(R Z7567 u88 88),Z287⟩,⟨(R u20 Z1212 20),(R Z5003 u102 102),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u109 Z2122 109),Z6036,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2921 113),Z6841,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z496,(R Z4342 u106 106),(R Z7697 u104 104),Z496⟩,⟨(R u60 (R u20 Z1431 20) 60),(R (R Z5158 u102 102) u106 106),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R Z2293 u124 124),(R (R Z6312 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3320,(R (R Z7080 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4656 u106 106),(R Z7805 u104 104),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5437,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2495 49),(R Z6458 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3635,Z7346,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3975 u8 8),(R (R Z7474 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R u93 Z1077 93),(R (R Z4885 u8 8) u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1864,(R (R Z5754 u102 102) u106 106),Z1864,Z1864⟩,⟨Z2757,(R (R Z6764 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z332,Z4139,Z7618,Z332⟩,⟨Z1323,(R Z5038 u106 106),Z1323,Z1323⟩,⟨Z2198,Z6076,Z2198,Z2198⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z6859 u104 104),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z539,(R Z4442 u106 106),Z7718,Z539⟩,⟨(R u93 Z1485 93),Z5216,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2320 109),(R (R Z6340 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3375,(R (R Z7193 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z722,(R Z4746 u8 8),(R Z7836 u64 64),Z722⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5477 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2521 113),Z6494,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3691,(R (R Z7408 u16 16) u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4012 u8 8),Z7497,(R Z163 u8 8)⟩,⟨Z1139,Z4923,Z1139,Z1139⟩,⟨Z1940,Z5954,Z1940,Z1940⟩,⟨(R u103 Z2819 103),(R (R Z6791 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4174,(R Z7649 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨Z1354,Z5091,Z1354,Z1354⟩,⟨Z2237,(R Z6168 u64 64),Z2237,Z2237⟩,⟨(R u60 Z3066 60),(R (R Z6935 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z560,Z4535,(R Z7745 u104 104),Z560⟩,⟨(R u29 Z1501 29),Z5242,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6376,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3458,Z7245,Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4773 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1762 u106 106),Z5538,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2556 113),Z6550,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3738,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3759,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u1 Z8 1)⟩,⟨(R u20 Z894 20),(R Z4779 u8 8),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1788 u39 39),(R (R Z5552 u102 102) u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2578 49),Z6564,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z185,(R Z4025 u8 8),(R Z7507 u88 88),Z185⟩,⟨(R Z1145 u88 88),(R Z4930 u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1948,Z5974,Z1948,Z1948⟩,⟨(R Z2835 u127 127),Z6801,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4196,(R (R Z7659 u64 64) u88 88),(R u1 Z414 1)⟩,⟨Z1359,Z5097,Z1359,Z1359⟩,⟨Z2242,Z6184,Z2242,Z2242⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z6940 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z573,(R Z4555 u102 102),Z7751,Z573⟩,⟨(R u29 Z1506 29),Z5262,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2382,Z6386,Z2382,Z2382⟩,⟨Z3467,(R Z7270 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3818,(R (R (R Z7445 u16 16) u80 80) u104 104),(R u65 Z34 65)⟩,⟨(R Z985 u84 84),(R Z4820 u8 8),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1823,(R Z5610 u106 106),Z1823,Z1823⟩,⟨Z2628,(R Z6622 u104 104),Z2628,Z2628⟩⟩,⟨⟨Z256,Z4069,Z7536,Z256⟩,⟨(R Z1195 u88 88),Z4973,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2044,Z6008,Z2044,Z2044⟩,⟨Z2868,(R Z6824 u88 88),Z2868,Z2868⟩⟩,⟨⟨Z471,Z4235,(R Z7682 u88 88),Z471⟩,⟨(R u91 Z1410 91),Z5138,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u60 Z2259 60),Z6286,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6994,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z601,(R Z4601 u102 102),Z7782,Z601⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5299,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6428,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3589,(R (R Z7304 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u65 Z68 65)⟩,⟨(R u20 Z1005 20),(R (R Z4859 u8 8) u102 102),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1839,Z5713,Z1839,Z1839⟩,⟨Z2731,Z6680,Z2731,Z2731⟩⟩,⟨⟨(R Z297 u102 102),Z4103,(R Z7575 u88 88),(R Z297 u102 102)⟩,⟨(R Z1278 u27 27),(R Z5012 u102 102),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2151,Z6050,Z2151,Z2151⟩,⟨(R u62 (R u60 Z2947 60) 62),(R Z6847 u64 64),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨(R Z507 u106 106),Z4355,(R Z7704 u64 64),(R Z507 u106 106)⟩,⟨(R u91 Z1445 91),(R Z5173 u106 106),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u45 Z2302 45),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3328,(R (R Z7151 u64 64) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4693,(R (R Z7811 u64 64) u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5457 u106 106),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2509 113),(R Z6468 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3644,(R Z7396 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3983 u8 8),(R (R Z7479 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1105,Z4906,Z1105,Z1105⟩,⟨(R Z1870 u104 104),Z5775,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2783 u102 102),(R (R Z6779 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z340,(R Z4154 u102 102),(R (R Z7635 u88 88) u104 104),Z340⟩,⟨Z1335,Z5059,Z1335,Z1335⟩,⟨Z2212,Z6090,Z2212,Z2212⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6864,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z545,Z4451,Z7724,Z545⟩,⟨(R u93 Z1490 93),Z5225,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2325 109),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3422,(R (R Z7200 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨Z750,(R Z4755 u8 8),Z750,Z750⟩,⟨Z1729,Z5510,Z1729,Z1729⟩,⟨(R u49 Z2528 49),Z6512,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3708,(R (R Z7413 u16 16) u80 80),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u65 Z21 65)⟩,⟨Z908,(R Z4802 u8 8),Z908,Z908⟩,⟨(R u103 Z1798 103),(R Z5567 u106 106),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2591 49),Z6578,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4031 u8 8),Z7515,(R Z191 u84 84)⟩,⟨Z1149,Z4952,Z1149,Z1149⟩,⟨(R u103 Z2016 103),(R Z5982 u88 88),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2844,Z6808,Z2844,Z2844⟩⟩,⟨⟨(R u65 Z434 65),Z4210,(R (R Z7663 u88 88) u104 104),(R u65 Z434 65)⟩,⟨(R u91 Z1391 91),Z5105,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2246,(R Z6202 u104 104),Z2246,Z2246⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6944 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z580,(R Z4564 u106 106),Z7757,Z580⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5270 u106 106),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6402 u88 88),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3521,(R Z7282 u64 64),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R (R Z7449 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u20 Z993 20),(R Z4828 u8 8),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1827,(R Z5619 u102 102),Z1827,Z1827⟩,⟨Z2660,Z6636,Z2660,Z2660⟩⟩,⟨⟨Z267,Z4079,Z7547,Z267⟩,⟨(R Z1199 u88 88),Z4981,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6020,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6829,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z477,Z4316,Z7688,Z477⟩,⟨(R u20 Z1424 20),Z5143,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2273,(R (R Z6298 u16 16) u80 80),Z2273,Z2273⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),Z7028,(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z611,(R Z4607 u102 102),(R Z7795 u64 64),Z611⟩,⟨(R u93 Z1582 93),(R Z5422 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2473,Z6438,Z2473,Z2473⟩,⟨Z3615,(R Z7320 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z88,Z3880,(R (R (R Z7466 u16 16) u80 80) u104 104),Z88⟩,⟨(R u20 Z1009 20),(R Z4864 u8 8),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1848,(R Z5721 u102 102),Z1848,Z1848⟩,⟨(R u62 Z2743 62),Z6724,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z314,Z4122,Z7583,Z314⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5017,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2158,Z6058,Z2158,Z2158⟩,⟨(R u62 (R u60 Z2959 60) 62),Z6851,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨(R Z511 u106 106),Z4379,(R Z7709 u104 104),(R Z511 u106 106)⟩,⟨(R u29 Z1470 29),Z5183,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2313 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3337,Z7177,Z3337,Z3337⟩⟩,⟨⟨(R Z695 u16 16),(R Z4737 u8 8),Z7820,(R Z695 u16 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5464 u102 102),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2513 113),(R Z6476 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3651,(R (R Z7401 u16 16) u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3996 u8 8),(R (R Z7484 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1114,Z4911,Z1114,Z1114⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5798 u102 102) u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2787,(R (R Z6783 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u103 Z344 103),(R Z4163 u106 106),(R Z7640 u88 88),(R u103 Z344 103)⟩,⟨Z1345,(R Z5064 u102 102),Z1345,Z1345⟩,⟨Z2223,(R Z6098 u64 64),Z2223,Z2223⟩,⟨(R (R Z3046 u124 124) u127 127),Z6872,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u91 Z550 91),Z4516,Z7736,(R u91 Z550 91)⟩,⟨(R u93 Z1494 93),Z5230,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2330 45),(R Z6356 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3434,(R Z7219 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4761 u8 8) u106 106),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1735,Z5516,Z1735,Z1735⟩,⟨(R u113 Z2549 113),Z6536,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3716,(R (R Z7417 u16 16) u80 80),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3769,(R (R Z7437 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z931 u84 84),(R Z4807 u8 8),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u103 Z1809 103),Z5577,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2605 113),(R Z6604 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4036 u8 8),Z7520,(R u65 Z221 65)⟩,⟨Z1158,(R Z4959 u106 106),Z1158,Z1158⟩,⟨(R (R u103 Z2024 103) u104 104),Z5990,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2852,Z6815,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z447 65),Z4216,(R Z7671 u88 88),(R u65 Z447 65)⟩,⟨(R u91 Z1395 91),Z5111,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2251,Z6224,Z2251,Z2251⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z6971 u88 88),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4572,(R Z7769 u104 104),(R Z588 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z5278 u102 102) u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6410,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3540,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R (R (R Z7453 u16 16) u80 80) u104 104),(R u1 Z44 1)⟩,⟨(R u20 Z997 20),(R Z4833 u8 8),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1831,(R Z5633 u106 106),Z1831,Z1831⟩,⟨(R Z2677 u84 84),Z6648,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z281,Z4084,Z7554,Z281⟩,⟨(R u20 Z1206 20),Z4986,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u45 Z2084 45),(R Z6028 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2895 49),Z6834,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z486,(R Z4334 u102 102),Z7692,Z486⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5151,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z6306 u16 16) u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z7072 u16 16) u80 80),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z615,(R Z4651 u106 106),(R (R Z7802 u64 64) u104 104),Z615⟩,⟨Z1606,Z5433,Z1606,Z1606⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6452 u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3620,(R Z7340 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3884,(R (R Z7471 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z1065,(R (R Z4872 u8 8) u102 102),Z1065,Z1065⟩,⟨Z1858,Z5738,Z1858,Z1858⟩,⟨(R u62 Z2751 62),Z6753,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z329,Z4134,(R Z7607 u104 104),Z329⟩,⟨Z1310,(R Z5025 u102 102),Z1310,Z1310⟩,⟨Z2162,(R Z6070 u104 104),Z2162,Z2162⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z6856 u104 104),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z519,Z4427,Z7715,Z519⟩,⟨(R u29 Z1477 29),Z5212,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3353,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3353,Z3353⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4742 u8 8) u102 102),(R Z7831 u64 64),(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5474 u102 102) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6488 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3677,(R (R Z7405 u16 16) u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z139,(R Z4007 u8 8),Z7490,Z139⟩,⟨Z1127,Z4916,Z1127,Z1127⟩,⟨Z1934,(R Z5838 u106 106),Z1934,Z1934⟩,⟨(R Z2810 u39 39),(R (R Z6787 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z380,Z4170,(R Z7645 u88 88),Z380⟩,⟨Z1349,Z5069,Z1349,Z1349⟩,⟨Z2232,Z6130,Z2232,Z2232⟩,⟨(R u60 Z3060 60),(R (R Z6932 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z556,Z4529,(R Z7741 u104 104),Z556⟩,⟨(R u93 Z1498 93),(R Z5238 u102 102),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2334 45),Z6364,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3454,(R Z7233 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4769 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5535 u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2553 113),Z6544,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3733,(R (R Z7421 u16 16) u80 80),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3810,(R (R Z7441 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z936,(R Z4815 u8 8),Z936,Z936⟩,⟨Z1819,Z5602,Z1819,Z1819⟩,⟨(R u113 Z2615 113),(R Z6612 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4056,Z7525,(R u65 Z233 65)⟩,⟨Z1186,Z4966,Z1186,Z1186⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6000 u104 104),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R Z2861 u64 64),(R Z6820 u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z460,(R Z4227 u106 106),(R Z7675 u88 88),Z460⟩,⟨(R u91 Z1406 91),(R Z5120 u106 106),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2255,Z6242,Z2255,Z2255⟩,⟨(R u63 Z3229 63),Z6982,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z593,(R (R Z4594 u102 102) u106 106),(R Z7774 u104 104),Z593⟩,⟨(R u29 Z1555 29),(R Z5292 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6420 u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3561,(R (R (R Z7299 u16 16) u80 80) u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R (R Z7458 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u20 Z1001 20),(R (R Z4852 u8 8) u106 106),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1835,(R Z5708 u102 102),Z1835,Z1835⟩,⟨(R u49 Z2682 49),Z6660,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z290,(R Z4095 u106 106),(R Z7568 u88 88),Z290⟩,⟨(R u20 Z1214 20),(R Z5005 u106 106),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u109 Z2128 109),Z6038,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2927 113),Z6842,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z497,Z4345,Z7698,Z497⟩,⟨(R u60 Z1432 60),(R Z5159 u102 102),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z6313 u16 16) u80 80),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3321,(R Z7113 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4659 u106 106),(R Z7806 u104 104),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5438,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),(R Z6460 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3637,(R Z7370 u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3976 u8 8),(R (R Z7475 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R u93 Z1082 93),(R Z4889 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1865 u104 104),(R Z5756 u102 102),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2764,Z6768,Z2764,Z2764⟩⟩,⟨⟨(R u103 Z333 103),Z4146,Z7620,(R u103 Z333 103)⟩,⟨Z1327,Z5042,Z1327,Z1327⟩,⟨Z2199,Z6078,Z2199,Z2199⟩,⟨Z2999,(R Z6860 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u91 Z541 91),(R Z4443 u106 106),Z7720,(R u91 Z541 91)⟩,⟨(R u93 Z1486 93),Z5217,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2321 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3382,(R (R (R Z7194 u16 16) u80 80) u104 104),Z3382,Z3382⟩⟩,⟨⟨Z724,(R Z4747 u8 8),Z7840,Z724⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5490 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2522,Z6496,Z2522,Z2522⟩,⟨Z3701,(R (R Z7409 u16 16) u80 80),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z172,(R (R Z4014 u8 8) u102 102),Z7498,Z172⟩,⟨Z1140,Z4924,Z1140,Z1140⟩,⟨Z1943,Z5962,Z1943,Z1943⟩,⟨Z2820,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2820,Z2820⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4175,(R (R Z7651 u64 64) u88 88),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1355,Z5092,Z1355,Z1355⟩,⟨Z2238,(R (R Z6173 u16 16) u80 80),Z2238,Z2238⟩,⟨(R u60 Z3067 60),(R (R Z6936 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z565,Z4536,(R Z7746 u104 104),Z565⟩,⟨(R u29 Z1502 29),Z5243,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2338 45),Z6378,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3460,Z7254,Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4774 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5542 u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2557 113),Z6552,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3739,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35484 ok35484)
