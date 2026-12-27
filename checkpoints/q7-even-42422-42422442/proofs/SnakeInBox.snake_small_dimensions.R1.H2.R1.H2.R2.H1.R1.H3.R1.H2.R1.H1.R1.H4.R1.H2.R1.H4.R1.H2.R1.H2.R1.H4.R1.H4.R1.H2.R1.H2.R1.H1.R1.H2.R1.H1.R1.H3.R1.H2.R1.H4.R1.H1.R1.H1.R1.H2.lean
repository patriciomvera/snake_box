import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s30461 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375473) (lf 891820483057057840) (lf 57349)) (node (lf 15637880997) (lf 954846691403137048) (lf 15637880997) (lf 15637880997)) (node (lf 126457193447558) (lf 138546787516494) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040943819) (lf 1071946878649925640) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624500363) (lf 810742495423397932) (lf 1153040265016705092) (lf 13624500363)) (node (lf 35737416622125) (lf 112157702848542) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327403610181) (lf 140754333843470) (lf 64327403610181) (lf 64327403610181)) (node (lf 134706483601589) (lf 882782497342357516) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 46732801155093) (lf 954842291477135376) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091735) (lf 9298167914032467279916) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287332425) (lf 108862053597232) (lf 53332287332425) (lf 53332287332425)) (node (lf 3416479) (lf 8707538824106122330132) (lf 3416479) (lf 3416479))) (node (node (lf 119307280507029) (lf 918817891967811608) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953559221) (lf 963870381587365942) (lf 12953559221) (lf 12953559221)) (node (lf 141302345490649) (lf 17181769883) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391803) (lf 1153012775078117412) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1089541) (lf 3441021) (lf 1062968266563715120) (lf 1089541)) (node (lf 8633859947400709554314) (lf 1008900880973791262) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 10402267144) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 129749620228104) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918813498284261508) (lf 107215269199936) (lf 1153040265150922822) (lf 918813498284261508)) (node (lf 7717969971) (lf 138546787516446) (lf 7717969971) (lf 7717969971)) (node (lf 119311307415701) (lf 85222217875478) (lf 119311307415701) (lf 119311307415701)) (node (lf 135805189939383) (lf 9076770938758344933388) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 954862087049461892) (lf 7084333429808762830864) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3825655833) (lf 95662746697774) (lf 3825655833) (lf 3825655833)) (node (lf 761939) (lf 1130512370469748792) (lf 761939) (lf 761939)) (node (lf 3244303) (lf 8781623037976501747732) (lf 3244303) (lf 3244303))) (node (node (lf 253977) (lf 7084333434206809341976) (lf 253977) (lf 253977)) (node (lf 516127) (lf 963875879145504832) (lf 516127) (lf 516127)) (node (lf 1990887) (lf 882782497342062600) (lf 1990887) (lf 1990887)) (node (lf 3227975) (lf 8781541981979301953572) (lf 3227975) (lf 3227975)))) (node (node (node (lf 882795696851353733) (lf 79172353679376) (lf 7969876246530466807864) (lf 882795696851353733)) (node (lf 130303739125901) (lf 918833285130780702) (lf 130303739125901) (lf 130303739125901)) (node (lf 14832738445) (lf 135250333057032) (lf 14832738445) (lf 14832738445)) (node (lf 7449731119) (lf 1098986069003108360) (lf 7449731119) (lf 7449731119))) (node (node (lf 95667176464522) (lf 1135019264605519939) (lf 1099005866923688024) (lf 95667176464522)) (node (lf 93091568025196665124454420) (lf 819749695013699628) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 47834326425623) (lf 882795697320525860) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056435) (lf 8781388847497343172622) (lf 2056435) (lf 2056435))) (node (node (lf 100615582834823) (lf 7084369458605781860368) (lf 100615582834823) (lf 100615582834823)) (node (lf 499763) (lf 963865985285799982) (lf 499763) (lf 499763)) (node (lf 1728667) (lf 1130534361507938372) (lf 1728667) (lf 1728667)) (node (lf 3522847) (lf 8707610882799672016918) (lf 3522847) (lf 3522847))) (node (node (lf 1368227) (lf 819738699897421848) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 954868681635692608) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 1071934784021839880) (lf 15638241477) (lf 15638241477)) (node (lf 3457359) (lf 891803990382477350) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13355901063) (lf 100060054863902) (lf 9076861034940148318264) (lf 13355901063)) (node (lf 25841409253391) (lf 105558351282206) (lf 25841409253391) (lf 25841409253391)) (node (lf 1671312) (lf 1062934733606715404) (lf 1671312) (lf 1671312)) (node (lf 13651122103080490516530) (lf 130857453862920) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 1543675923) (lf 6641512492847125954576) (lf 140753462165614) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 1008900880974020652) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653068487) (lf 882796796832153638) (lf 135804653068487) (lf 135804653068487)) (node (lf 210014103650366) (lf 7969885230639977381902) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1677910025) (lf 7896161305839299887120) (lf 1677910025) (lf 1677910025)) (node (lf 1466523) (lf 98963563282484) (lf 1466523) (lf 1466523)) (node (lf 14832804045) (lf 1130538759688732742) (lf 14832804045) (lf 14832804045)) (node (lf 3457325) (lf 8707754997987748134934) (lf 3457325) (lf 3457325))) (node (node (lf 8412526040113556504708) (lf 1008889885857742872) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943859833552900) (lf 1135023662652096584) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 747680004065902600) (lf 16577798375) (lf 16577798375)) (node (lf 3375457) (lf 9002983976757023670310) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1071964470836232240) (lf 1106053)) (node (lf 15570763942) (lf 9298122867041077215256) (lf 15570763942) (lf 15570763942)) (node (lf 40136939708425) (lf 1135023662652325972) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129722712141) (lf 882796790993436680) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 3020038157) (lf 107213927071788) (lf 8781713136357328388164) (lf 3020038157)) (node (lf 62125695688721) (lf 123151745400862) (lf 62125695688721) (lf 62125695688721)) (node (lf 102762089264516544363790356) (lf 85222083657748) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 134705544077493) (lf 1044936278015410188) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 83418980840614172431630340) (lf 1134986279256309776) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135801968320663) (lf 7822230230848925761582) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973385241) (lf 15570526256) (lf 5973385241) (lf 5973385241)) (node (lf 3547567) (lf 8707610881700160389140) (lf 3547567) (lf 3547567))) (node (node (lf 118757524684948) (lf 1008889885857398808) (lf 118757524684948) (lf 118757524684948)) (node (lf 16980091061) (lf 918834387058524214) (lf 16980091061) (lf 16980091061)) (node (lf 17248821469) (lf 1099008061853302892) (lf 17248821469) (lf 17248821469)) (node (lf 3350935) (lf 127554355068964) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3359103) (lf 140751984590896) (lf 4630585349)) (node (lf 59926403964965) (lf 819750793317302302) (lf 59926403964965) (lf 59926403964965)) (node (lf 12249052438445024641036) (lf 138001863180296) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1135037413930401964) (lf 17180262408) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 25840603766799) (lf 954870336271843392) (lf 140753059233862) (lf 25840603766799)) (node (lf 16308953267) (lf 7527055302971760164908) (lf 16308953267) (lf 16308953267)) (node (lf 134704470204565) (lf 972862741730230294) (lf 134704470204565) (lf 134704470204565)) (node (lf 1112522164304265398) (lf 9003074034455920082956) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 47830836387863) (lf 7895990169053459496976) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115288719541) (lf 95665028399150) (lf 106115288719541) (lf 106115288719541)) (node (lf 680011) (lf 1130534360702631992) (lf 680011) (lf 680011)) (node (lf 3277079) (lf 140753058824212) (lf 3277079) (lf 3277079))) (node (node (lf 4362330137) (lf 7895990173451506008088) (lf 4362330137) (lf 4362330137)) (node (lf 105565935550638) (lf 918839882334961728) (lf 105565935550638) (lf 105565935550638)) (node (lf 1925315) (lf 1098955282677071880) (lf 1925315) (lf 1925315)) (node (lf 3408201) (lf 8707836070477622345764) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2617319431) (lf 107212584501272) (lf 1153029269094957112) (lf 2617319431)) (node (lf 130304812884109) (lf 1008905279020367902) (lf 130304812884109) (lf 130304812884109)) (node (lf 61028197556295) (lf 698136016963354636) (lf 61028197556295) (lf 61028197556295)) (node (lf 131407344877742) (lf 127556636950536) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9346855575561) (lf 7516831811) (lf 9003074076237361938520) (lf 9346855575561)) (node (lf 134702322573461) (lf 819749697698054188) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215151126) (lf 972867689868099620) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1711436585663037500) (lf 1153012773601722382) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 118209782145159) (lf 819734304535265296) (lf 118209782145159) (lf 118209782145159)) (node (lf 417835) (lf 7084369478396991160372) (lf 417835) (lf 417835)) (node (lf 6510321741) (lf 140754334285892) (lf 6510321741) (lf 6510321741)) (node (lf 3227941) (lf 972859988790083606) (lf 3227941) (lf 3227941))) (node (node (lf 29140078338053) (lf 7896026202248525037592) (lf 29140078338053) (lf 29140078338053)) (node (lf 1614019) (lf 9298122889031309770816) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 675621309442588680) (lf 15906676901) (lf 15906676901)) (node (lf 3424597) (lf 7305793449980110340134) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9739988966106397196292) (lf 4832387102) (lf 9076897063737167347768) (lf 9739988966106397196292)) (node (lf 61026049777679) (lf 105560632983582) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728595) (lf 140754333827084) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 1099008059235991560) (lf 16309182643) (lf 16309182643))) (node (node (lf 10134659219) (lf 7822104113566684741648) (lf 9003083094431732973676) (lf 10134659219)) (node (lf 31339772698647) (lf 7822338316140471222316) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571222) (lf 1130522264866586662) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249042624) (lf 8707836058382994440206) (lf 17249042624) (lf 17249042624))) (node (node (lf 48929945346057) (lf 8265105194513416765456) (lf 48929945346057) (lf 48929945346057)) (node (lf 9224227824150015983770) (lf 98963563331636) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338127) (lf 1062968269717995608) (lf 6510338127) (lf 6510338127)) (node (lf 3178801) (lf 8781623039076013375510) (lf 3178801) (lf 3178801))) (node (node (lf 10847144907794593103878) (lf 7822338305145354944536) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 954875284410613892) (lf 1135030259721961544) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040911047) (lf 972859988789870600) (lf 16040911047) (lf 16040911047)) (node (lf 3514795) (lf 9003074048749571244070) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 972886377069330480) (lf 1597573)) (node (lf 3020251147) (lf 810742494416699422) (lf 3020251147) (lf 3020251147)) (node (lf 1477229061188665352) (lf 137998104625160) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 68726792429645) (lf 1071947978161569800) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 81000834017446539126980612) (lf 918841538044854318) (lf 1153052359644790852) (lf 81000834017446539126980612)) (node (lf 62126769446929) (lf 1008922871206674462) (lf 62126769446929) (lf 62126769446929)) (node (lf 134704738771155) (lf 138004279754772) (lf 134704738771155) (lf 134704738771155)) (node (lf 1103514964915290292) (lf 7969885229540465754124) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 99516071190661) (lf 7084324422609508073488) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076626847213796245654) (lf 819750794927980590) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509781) (lf 138004682096688) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227913) (lf 140747420860436) (lf 3227913) (lf 3227913))) (node (node (lf 1269907) (lf 774702703623634968) (lf 1269907) (lf 1269907)) (node (lf 4362592303) (lf 8265096208204882935862) (lf 4362592303) (lf 4362592303)) (node (lf 843843) (lf 1130538762373087342) (lf 843843) (lf 843843)) (node (lf 3547567) (lf 7305793448880598712356) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3473791) (lf 1108015258624950320) (lf 4630683653)) (node (lf 59926672416781) (lf 954858784151683102) (lf 59926672416781) (lf 59926672416781)) (node (lf 13758980293) (lf 138003205521416) (lf 13758980293) (lf 13758980293)) (node (lf 7584211047) (lf 127555697311752) (lf 7584211047) (lf 7584211047))) (node (node (lf 25840603750407) (lf 112163272884296) (lf 1153051260267364422) (lf 25840603750407)) (node (lf 31339638579237) (lf 810742495758942252) (lf 31339638579237) (lf 31339638579237)) (node (lf 9002984002601856041108) (lf 1130534358420930582) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986683961) (lf 6124994650483552600078) (lf 7986683961) (lf 7986683961))) (node (node (lf 30238650327047) (lf 7084360451406527102992) (lf 30238650327047) (lf 30238650327047)) (node (lf 106115288719513) (lf 954858784151945262) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810635) (lf 1130512371275055172) (lf 1810635) (lf 1810635)) (node (lf 3473693) (lf 1153055654958497812) (lf 3473693) (lf 3473693))) (node (node (lf 794649) (lf 6715425574329711493144) (lf 794649) (lf 794649)) (node (lf 141300197744825) (lf 918839884616663104) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876069) (lf 747675606019325960) (lf 1876069) (lf 1876069)) (node (lf 3375437) (lf 1153040262869221412) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4764852231) (lf 918817891968114712) (lf 1153030368606601272) (lf 4764852231)) (node (lf 1062952877763674252) (lf 100060390408222) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12322920488879339946054) (lf 747682759690207244) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 62129856946225) (lf 140750776483848) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 26939175854089) (lf 117655261069379) (lf 9076870059731589120088) (lf 26939175854089)) (node (lf 134702591025317) (lf 7822284272944942678060) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881991) (lf 1062939682415673380) (lf 122610110881991) (lf 122610110881991)) (node (lf 141304224719085) (lf 1098956382188994574) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7896026202252887867526) (lf 7896071233846752313360) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548459) (lf 864790089333997620) (lf 1548459) (lf 1548459)) (node (lf 8389369941) (lf 138004280164422) (lf 8389369941) (lf 8389369941)) (node (lf 3162407) (lf 7305739397988488773654) (lf 3162407) (lf 3162407))) (node (node (lf 10773348927598900822020) (lf 7527136356769936703512) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1613893) (lf 1008918473160097864) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 882786895388639240) (lf 1892455) (lf 1892455)) (node (lf 3424599) (lf 1153029267886997542) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9740205143287027277830) (lf 117653516083230) (lf 8781541999571487998020) (lf 9740205143287027277830)) (node (lf 91277957943850287122137102) (lf 116553870278686) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16309199059) (lf 85221681004558) (lf 16309199059) (lf 16309199059)) (node (lf 68727329415253) (lf 1108016358136594440) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14161207443) (lf 9297843639466133225488) (lf 1153056760509939822) (lf 14161207443)) (node (lf 34638307581975) (lf 1008900880974069804) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 1071947981182058534) (lf 1777753) (lf 1777753)) (node (lf 141304157438144) (lf 8781713106670514438158) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 5972893717) (lf 9298167898639304491024) (lf 5972893717) (lf 5972893717)) (node (lf 532541) (lf 1008905280094470196) (lf 532541) (lf 532541)) (node (lf 6376054815) (lf 129757942603884) (lf 6376054815) (lf 6376054815)) (node (lf 3375413) (lf 1071984264730230806) (lf 3375413) (lf 3375413))) (node (node (lf 15503581351) (lf 9298077831044803428376) (lf 15503581351) (lf 15503581351)) (node (lf 1630279) (lf 954875278705459276) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 1098960780235292680) (lf 15503777959) (lf 15503777959)) (node (lf 3342691) (lf 1153052357631524902) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1098987168514752560) (lf 1597575)) (node (lf 11611234443) (lf 918828887084204062) (lf 11611234443) (lf 11611234443)) (node (lf 99740291179273090748661770) (lf 90170355646472) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104127639725) (lf 107756703318024) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95117487743109) (lf 107214598111286) (lf 8707836089169320017990) (lf 95117487743109)) (node (lf 11216124835161333661712) (lf 117655261069342) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 134704470319253) (lf 1098963531162615828) (lf 134704470319253) (lf 134704470319253)) (node (lf 974935) (lf 1153030365653811212) (lf 974935) (lf 974935))) (node (node (lf 810731505810817156) (lf 8264916043329066860560) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737953558581) (lf 864786790799114286) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311374647448) (lf 17181138992) (lf 119311374647448) (lf 119311374647448)) (node (lf 3178765) (lf 7969876226739257507860) (lf 3178765) (lf 3178765))) (node (node (lf 761869) (lf 7895981166252251250712) (lf 761869) (lf 761869)) (node (lf 4228309023) (lf 1135007169977909302) (lf 4228309023) (lf 4228309023)) (node (lf 1990885) (lf 140754334679156) (lf 1990885) (lf 1990885)) (node (lf 3293509) (lf 1153029267752779812) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221601413) (lf 79169333739536) (lf 140753461166128) (lf 13221601413)) (node (lf 90673421238059478307651596) (lf 1135002771930857502) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886871693) (lf 138004547862536) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449960527) (lf 972885277557686280) (lf 7449960527) (lf 7449960527))) (node (node (lf 96216999387275) (lf 112155421147203) (lf 1153055658313941062) (lf 96216999387275)) (node (lf 64324987297813) (lf 8264952087519248678956) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106587207) (lf 140754333909014) (lf 48934106587207) (lf 48934106587207)) (node (lf 1693418338862694456) (lf 8781325797102559870990) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 84023517546404981246148614) (lf 7896017190651223769104) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416622745) (lf 1135002771931119662) (lf 12416622745) (lf 12416622745)) (node (lf 2056415) (lf 138004280148036) (lf 2056415) (lf 2056415)) (node (lf 3408159) (lf 747680004737122326) (lf 3408159) (lf 3408159))) (node (node (lf 10625756967207314849808) (lf 810731501045317656) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 1153027620231151800) (lf 1008911876090347584) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564517) (lf 891790796242665480) (lf 7852564517) (lf 7852564517)) (node (lf 3490125) (lf 1153052357497307172) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10134610055) (lf 1134990677303123992) (lf 1071984267011932216) (lf 10134610055)) (node (lf 26941189349415) (lf 1008906378532012062) (lf 26941189349415) (lf 26941189349415)) (node (lf 12322920488879339913230) (lf 891797947766325260) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 202317723713584) (lf 1098997064119549960) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 3288473613) (lf 1135030264486920288) (lf 1108015266275442796) (lf 3288473613)) (node (lf 9002857885867424759972) (lf 918828887084433452) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 140748495478820) (lf 135804250415255) (lf 135804250415255)) (node (lf 9335178535360133824700) (lf 7969876223440722624526) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1677910037) (lf 79172353982480) (lf 1677910037) (lf 1677910037)) (node (lf 1564843) (lf 864790092018352180) (lf 1564843) (lf 1564843)) (node (lf 1024093) (lf 1130534361642156102) (lf 1024093) (lf 1024093)) (node (lf 3309863) (lf 9076680872263355498518) (lf 3309863) (lf 3309863))) (node (node (lf 15369347237) (lf 9298023787849274884120) (lf 15369347237) (lf 15369347237)) (node (lf 46734412128261) (lf 7516831816) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986798663) (lf 1062930883167813640) (lf 7986798663) (lf 7986798663)) (node (lf 3440987) (lf 8781541983078813581350) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9597722763) (lf 7516741662) (lf 8707836088069808390212) (lf 9597722763)) (node (lf 1071952929991475342) (lf 138546787188766) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8929188018558074372242) (lf 138004279705614) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852433461) (lf 7969669056758351577100) (lf 7852433461) (lf 7852433461))) (node (node (lf 1677893651) (lf 819734300642754576) (lf 1677893651) (lf 1677893651)) (node (lf 93696104730989123407855638) (lf 954857686519414828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288983) (lf 101165472088112) (lf 6510288983) (lf 6510288983)) (node (lf 3219847) (lf 9076870019049658892302) (lf 3219847) (lf 3219847))) (node (node (lf 5972893705) (lf 810731499300306968) (lf 5972893705) (lf 5972893705)) (node (lf 8389107765) (lf 7896071254737473241142) (lf 8389107765) (lf 8389107765)) (node (lf 15101321431) (lf 134155989114996) (lf 15101321431) (lf 15101321431)) (node (lf 3408183) (lf 9076861016248450646038) (lf 3408183) (lf 3408183))) (node (node (lf 8486322024707295297670) (lf 83570400542744) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821735768159698950) (lf 1135019264605814860) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449976939) (lf 882795691481792520) (lf 7449976939) (lf 7449976939)) (node (lf 3162479) (lf 1071957873766367280) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 90119) (lf 3408241) (lf 972885277557686320) (lf 90119)) (node (lf 12349391012) (lf 9298113859841822457880) (lf 12349391012) (lf 12349391012)) (node (lf 1035945575395639430) (lf 963886876006727764) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15772246187) (lf 1098968476816801800) (lf 15772246187) (lf 15772246187))) (node (node (lf 7453250302387237781643) (lf 878307491996762156) (lf 1062977068562481220) (lf 7453250302387237781643)) (node (lf 26941189365777) (lf 1135019264605519902) (lf 26941189365777) (lf 26941189365777)) (node (lf 48933972254741) (lf 698140415546802196) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664461525) (lf 891789696731316236) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3556941829) (lf 963849490866094096) (lf 3556941829) (lf 3556941829)) (node (lf 101717107859607) (lf 1135001672419770412) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288981) (lf 138001997414448) (lf 6510288981) (lf 6510288981)) (node (lf 3449251) (lf 1153003977911222292) (lf 3449251) (lf 3449251))) (node (node (lf 119309428007063) (lf 83568118448152) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953559213) (lf 1008906378532159542) (lf 12953559213) (lf 12953559213)) (node (lf 17248821471) (lf 17181925608) (lf 17248821471) (lf 17248821471)) (node (lf 3440955) (lf 882795691481890852) (lf 3440955) (lf 3440955)))) (node (node (node (lf 872488965) (lf 3473789) (lf 1071975465952673840) (lf 872488965)) (node (lf 1417261) (lf 94565516541982) (lf 1417261) (lf 1417261)) (node (lf 59928551710733) (lf 16844718088) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135037413930598604) (lf 130849266073608) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7527046280383705464964) (lf 918839882200670272) (lf 1062977068696698950) (lf 7527046280383705464964)) (node (lf 12282405043) (lf 6641611587432091074604) (lf 12282405043) (lf 12282405043)) (node (lf 134704738771093) (lf 137998776008726) (lf 134704738771093) (lf 134704738771093)) (node (lf 135805928259798) (lf 1062977064804384780) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 954862087250813060) (lf 783705504831881232) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4362543157) (lf 954858784151896110) (lf 4362543157) (lf 4362543157)) (node (lf 761931) (lf 138004280049720) (lf 761931) (lf 761931)) (node (lf 3424531) (lf 1153040261795479572) (lf 3424531) (lf 3424531))) (node (node (lf 253969) (lf 783709902878392344) (lf 253969) (lf 253969)) (node (lf 12953575607) (lf 1008911876090298432) (lf 12953575607) (lf 12953575607)) (node (lf 1892547) (lf 891789696731021320) (lf 1892547) (lf 1892547)) (node (lf 3260743) (lf 9002902910864219226148) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1105927) (lf 79172353941520) (lf 1044942878038065208) (lf 1105927)) (node (lf 103915460010125) (lf 98961281417246) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906480269) (lf 138005219033096) (lf 15906480269) (lf 15906480269)) (node (lf 110620845065368920025317422) (lf 1107993268392067080) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 95667176464518) (lf 117653516173379) (lf 1108013066178445400) (lf 95667176464518)) (node (lf 93091568025198314593222676) (lf 7527091331768779194412) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426781003799) (lf 1130511269615927332) (lf 65426781003799) (lf 65426781003799)) (node (lf 2056427) (lf 7231871352502177021966) (lf 2056427) (lf 2056427))) (node (node (lf 118207768879239) (lf 819734301850910736) (lf 118207768879239) (lf 118207768879239)) (node (lf 499755) (lf 1008901981559586862) (lf 499755) (lf 499755)) (node (lf 1663131) (lf 1098986071620747332) (lf 1663131) (lf 1663131)) (node (lf 3178785) (lf 1153012774138593302) (lf 3178785) (lf 3178785))) (node (node (lf 1400995) (lf 7527091320773662916632) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 9298113881832055013440) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 1098956382188716040) (lf 15638241445) (lf 15638241445)) (node (lf 3539279) (lf 972868784883105830) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13356032135) (lf 105557613084702) (lf 1153051259327840312) (lf 13356032135)) (node (lf 61026049810471) (lf 954868679756480542) (lf 61026049810471) (lf 61026049810471)) (node (lf 15034056848) (lf 1071941932861472780) (lf 15034056848) (lf 15034056848)) (node (lf 16577896691) (lf 135255500439560) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422740499) (lf 7084234350616960499728) (lf 1108019664321953908) (lf 3422740499)) (node (lf 1499191) (lf 94565516771372) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 1130511269750145062) (lf 135804116066455) (lf 135804116066455)) (node (lf 1720439936224313406) (lf 1044943974731137038) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 3825410071) (lf 8265096187314162008080) (lf 3825410071) (lf 3825410071)) (node (lf 2056371) (lf 1135006070465953844) (lf 2056371) (lf 2056371)) (node (lf 16980353237) (lf 140754334302278) (lf 16980353237) (lf 16980353237)) (node (lf 3359023) (lf 1153030366324899862) (lf 3359023) (lf 3359023))) (node (node (lf 1368103) (lf 83570400493592) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 117655261069384) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257863) (lf 828744798566531080) (lf 15638257863) (lf 15638257863)) (node (lf 3408225) (lf 1153040263003439142) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138821) (lf 3506547) (lf 1098986069003108400) (lf 1138821)) (node (lf 15570763940) (lf 1008889886931681304) (lf 15570763940) (lf 15570763940)) (node (lf 48933166964745) (lf 1135024762163953750) (lf 48933166964745) (lf 48933166964745)) (node (lf 68727060930637) (lf 891803990382395400) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5167521805) (lf 1008913530458210348) (lf 9003074065242245660740) (lf 5167521805)) (node (lf 35737416605713) (lf 7516831774) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974726248130400632852) (lf 882790749048438804) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135041812513980628) (lf 8707691942095406694412) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 99516071190675) (lf 6420241635954756255760) (lf 99516071190675) (lf 99516071190675)) (node (lf 7010591510958326464662) (lf 8264952088618760306734) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288969) (lf 16846225456) (lf 6510288969) (lf 6510288969)) (node (lf 3383707) (lf 972858889278455828) (lf 3383707) (lf 3383707))) (node (node (lf 972878684850667668) (lf 83570400149528) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 16980091053) (lf 963870381587415094) (lf 16980091053) (lf 16980091053)) (node (lf 17248821465) (lf 1108015261108060268) (lf 17248821465) (lf 17248821465)) (node (lf 3375425) (lf 1071946878650023972) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 17181769776) (lf 2483134469)) (node (lf 33538393350181) (lf 864786790262095902) (lf 33538393350181) (lf 33538393350181)) (node (lf 12249124496039062568972) (lf 108862053597192) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9298226494919463764140) (lf 882806686598234120) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 43432789811215) (lf 963877535526600768) (lf 8781713137456840015942) (lf 43432789811215)) (node (lf 16308920467) (lf 7822203208151649861676) (lf 16308920467) (lf 16308920467)) (node (lf 9003002018649834406084) (lf 127553751924758) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 135805122822326) (lf 9076861010750892507148) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 47832447000599) (lf 8264925050528321617936) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639157) (lf 1135002771931070510) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154291384394) (lf 1130538758749208632) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3375389) (lf 9076861015148939018260) (lf 3375389) (lf 3375389))) (node (node (lf 6510092319) (lf 8264925054926368129048) (lf 6510092319) (lf 6510092319)) (node (lf 1581121) (lf 7822338327135587500096) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 1107962482066030600) (lf 1925283) (lf 1925283)) (node (lf 3424585) (lf 8781623046772594769956) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4764803079) (lf 819744752580083736) (lf 7969885253729721565240) (lf 4764803079)) (node (lf 846771849111306380) (lf 98963563118622) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61029271330887) (lf 698139315498287116) (lf 61029271330887) (lf 61029271330887)) (node (lf 16040935598) (lf 1062958370958917640) (lf 16040935598) (lf 16040935598))) (node (node (lf 1140973581) (lf 138546787237955) (lf 9076861052532334362712) (lf 1140973581)) (node (lf 103916265447589) (lf 9297978762848117375020) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215052822) (lf 1130522264732368932) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1711436585662906428) (lf 882783596853985294) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 819738705199775878) (lf 864770298124697616) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1414164371881738282) (lf 819754093060210740) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 8389402717) (lf 972886381565771846) (lf 8389402717) (lf 8389402717)) (node (lf 3260709) (lf 1098960780235505686) (lf 3260709) (lf 3260709))) (node (node (lf 10773132750418740527108) (lf 8264961083723387158552) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1630403) (lf 1008911877164236864) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 738671705165299720) (lf 16443547845) (lf 16443547845)) (node (lf 3473749) (lf 7969876236634862157862) (lf 3473749) (lf 3473749)))) (node (node (node (lf 79791760533807327459983364) (lf 112155286855710) (lf 7969885260326791331908) (lf 79791760533807327459983364)) (node (lf 91277957943850287122169894) (lf 1135012667535654942) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5839167571) (lf 698139315632504846) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 1108015258624950280) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 7895891089861657165840) (lf 9076870070726705397868) (lf 12013707411)) (node (lf 65424767508519) (lf 8265060173910305767468) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076770979996205891734) (lf 127554490163238) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304157438144) (lf 8781623034677966864398) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 48932092846103) (lf 963849492611383312) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548349) (lf 8265096207105371308084) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 1130533263338471512) (lf 794719) (lf 794719)) (node (lf 3211569) (lf 9076770944255903072278) (lf 3211569) (lf 3211569))) (node (node (lf 10847144912192639614982) (lf 7896125281440327368728) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1026932878448541828) (lf 138546787516488) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911015) (lf 127553415331848) (lf 16040911015) (lf 16040911015)) (node (lf 3162467) (lf 9076861025044543668262) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 127556636950576) (lf 1138823)) (node (lf 7181033515) (lf 819749693805658142) (lf 7181033515) (lf 7181033515)) (node (lf 1663051) (lf 85221680726024) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 1098969576328445960) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95117487743115) (lf 1008913530592428078) (lf 1153055658179723332) (lf 95117487743115)) (node (lf 11215908654132681342992) (lf 116555749425182) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307530389) (lf 1062934734143586324) (lf 119311307530389) (lf 119311307530389)) (node (lf 1135041811574325428) (lf 8707754992490189996044) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 117108257235077) (lf 774698305577123856) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651826838) (lf 7896026214343152943150) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441764505) (lf 134150821412912) (lf 119311441764505) (lf 119311441764505)) (node (lf 3293449) (lf 7969822183543728963604) (lf 3293449) (lf 3293449))) (node (node (lf 1269899) (lf 7527046284777389129752) (lf 1269899) (lf 1269899)) (node (lf 4362592287) (lf 954863184077553718) (lf 4362592287) (lf 4362592287)) (node (lf 106994141370981130044981282) (lf 140753461534830) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178821) (lf 7969876235535350530084) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 3506559) (lf 140753326932016) (lf 4630814725)) (node (lf 59926403915789) (lf 963865983540641822) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906480331) (lf 15570526216) (lf 15906480331) (lf 15906480331)) (node (lf 7584211023) (lf 1062950674377408520) (lf 7584211023) (lf 7584211023))) (node (node (lf 43433863667727) (lf 117660831105096) (lf 9003083073541012045894) (lf 43433863667727)) (node (lf 31339638464533) (lf 7527082324569524437036) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 1107970730551590934) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852466233) (lf 7231799294908138962958) (lf 7852466233) (lf 7852466233))) (node (node (lf 47832447049751) (lf 810727102596153360) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639129) (lf 963865983540903982) (lf 12416639129) (lf 12416639129)) (node (lf 1810587) (lf 972885282054144068) (lf 1810587) (lf 1810587)) (node (lf 3490077) (lf 7231862349700968775702) (lf 3490077) (lf 3490077))) (node (node (lf 532497) (lf 7084360455804573614104) (lf 532497) (lf 532497)) (node (lf 141300197728441) (lf 9298077853035035983936) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693637) (lf 78068546912264) (lf 7315693637) (lf 7315693637)) (node (lf 3391821) (lf 140753058955300) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2617434119) (lf 954846689523949592) (lf 1044953873154506808) (lf 2617434119)) (node (lf 8707709974640019669132) (lf 100060793061406) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322848423038629232654) (lf 85221546786828) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 202317723713644) (lf 127557845057544) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 3288473615) (lf 123156241973344) (lf 1153052360986968152) (lf 3288473615)) (node (lf 134702591025301) (lf 8265006130714777223212) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110881943) (lf 1071946881670430756) (lf 122610110881943) (lf 122610110881943)) (node (lf 9445872513900345131228) (lf 140747018207246) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 963870386017198214) (lf 8265006115321614434320) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1548443) (lf 864790089736650804) (lf 1548443) (lf 1548443)) (node (lf 761941) (lf 1062958374113345606) (lf 761941) (lf 761941)) (node (lf 3211559) (lf 7969876227838769135638) (lf 3211559) (lf 3211559))) (node (node (lf 88255274414894044026257412) (lf 864774696573861912) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 46734412161093) (lf 112157702848584) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986864231) (lf 891794094777597960) (lf 7986864231) (lf 7986864231)) (node (lf 3490135) (lf 7969885243834116915238) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9740205143287027277828) (lf 123151745310750) (lf 9002902928456405270596) (lf 9740205143287027277828)) (node (lf 131403384938639) (lf 117653516124190) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916691) (lf 882790748645785614) (lf 14295916691) (lf 14295916691)) (node (lf 8389566549) (lf 140753461166088) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161436819) (lf 774698303697960976) (lf 14161436819) (lf 14161436819)) (node (lf 65424633159703) (lf 94565516820524) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106603593) (lf 1130534359494672422) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162371) (lf 9003074035555431710734) (lf 3162371) (lf 3162371))) (node (node (lf 31337759285257) (lf 1134986279256981520) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389140541) (lf 9298167918430513791028) (lf 8389140541) (lf 8389140541)) (node (lf 778319) (lf 138004548878444) (lf 778319) (lf 778319)) (node (lf 3391797) (lf 1108013061749260310) (lf 3391797) (lf 3391797))) (node (node (lf 12282290311) (lf 954846689524039704) (lf 12282290311) (lf 12282290311)) (node (lf 47834058006599) (lf 963882477960216652) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870068535266164902) (lf 140747554865160) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195245) (lf 1153056755678101542) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1204363) (lf 3375485) (lf 1107994367903711280) (lf 1204363)) (node (lf 15772000427) (lf 94563234840606) (lf 15772000427) (lf 15772000427)) (node (lf 15772262603) (lf 137999715434504) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590605) (lf 108856349163528) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112709673787525) (lf 963877534855512118) (lf 8781623065464292442182) (lf 112709673787525)) (node (lf 1466419) (lf 1135024762163740702) (lf 1466419) (lf 1466419)) (node (lf 134705007239381) (lf 140754333892628) (lf 134705007239381) (lf 134705007239381)) (node (lf 974903) (lf 1044953870201716748) (lf 974903) (lf 974903))) (node (node (lf 954846693886673028) (lf 774698308261478416) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339772813337) (lf 864786791201767470) (lf 31339772813337) (lf 31339772813337)) (node (lf 123159866687640) (lf 17181925424) (lf 123159866687640) (lf 123159866687640)) (node (lf 3195149) (lf 9076680871163843870740) (lf 3195149) (lf 3195149))) (node (node (lf 1279072875734794252) (lf 8264916047727113371672) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 516151) (lf 918839882200711232) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 140754334695542) (lf 1876163) (lf 1876163)) (node (lf 3342661) (lf 7969885242734605287460) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074183301) (lf 864770297789153296) (lf 140753863868464) (lf 11074183301)) (node (lf 90673421238059478307602444) (lf 819754091852234782) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14832738501) (lf 130852286480392) (lf 14832738501) (lf 14832738501)) (node (lf 7449960495) (lf 127556502716424) (lf 7449960495) (lf 7449960495))) (node (node (lf 96216999387271) (lf 954875276826345539) (lf 1153056757825585222) (lf 96216999387271)) (node (lf 93089501971846011145191444) (lf 810742498443296812) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426915254343) (lf 747687708499165220) (lf 65426915254343) (lf 65426915254343)) (node (lf 206716105588792) (lf 6125057700878335901710) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 84023517546408279848181766) (lf 8264952072126085890064) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12953526425) (lf 8265096203806836424750) (lf 12953526425) (lf 12953526425)) (node (lf 1826971) (lf 1062957274601717828) (lf 1826971) (lf 1826971)) (node (lf 3440927) (lf 7231871356900223533078) (lf 3440927) (lf 3440927))) (node (node (lf 303139) (lf 8264952076524132401176) (lf 303139) (lf 303139)) (node (lf 140750441922748) (lf 105560633098304) (lf 140750441922748) (lf 140750441922748)) (node (lf 6778560549) (lf 972855590743293960) (lf 6778560549) (lf 6778560549)) (node (lf 3539277) (lf 1153056755543883812) (lf 3539277) (lf 3539277)))) (node (node (node (lf 11208351879) (lf 107213926793246) (lf 1099005864776204344) (lf 11208351879)) (node (lf 26941189316623) (lf 100063074762782) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644899552838074382) (lf 972862741059141644) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 202317723697200) (lf 1108004263508508680) (lf 202317723697200) (lf 202317723697200))) (node (node (lf 3288473609) (lf 684626310210977808) (lf 140753327947884) (lf 3288473609)) (node (lf 9002857885867424759956) (lf 94563235069996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116164807) (lf 140754334023716) (lf 135804116164807) (lf 135804116164807)) (node (lf 210014640652382) (lf 1044942875219492878) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 13745439023113) (lf 1134986279256653840) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564827) (lf 9298023803242437673012) (lf 1564827) (lf 1564827)) (node (lf 15101305045) (lf 1098987171132375110) (lf 15101305045) (lf 15101305045)) (node (lf 3326247) (lf 1153029266813255702) (lf 3326247) (lf 3326247))) (node (node (lf 12148056197) (lf 918817891968155672) (lf 12148056197) (lf 12148056197)) (node (lf 97926090784102505085681668) (lf 138546787237960) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986798631) (lf 1071938082556772360) (lf 7986798631) (lf 7986798631)) (node (lf 3473755) (lf 1153030367398641702) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11476770955) (lf 138546787147806) (lf 8781623064364780814404) (lf 11476770955)) (node (lf 1071961176664260750) (lf 954875276826345502) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 1062934733740933134) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 1153003977374351372) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5704425491) (lf 864770297587548176) (lf 5704425491) (lf 5704425491)) (node (lf 93696104703966975552176150) (lf 9298113870836938735660) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973401673) (lf 138001057775664) (lf 5973401673) (lf 5973401673)) (node (lf 3227907) (lf 1153052356020912142) (lf 3227907) (lf 3227907))) (node (node (lf 5973155865) (lf 819738698689265688) (lf 5973155865) (lf 5973155865)) (node (lf 499757) (lf 8265006136212335362102) (lf 499757) (lf 499757)) (node (lf 1843297) (lf 138005085749364) (lf 1843297) (lf 1843297)) (node (lf 3424567) (lf 1153052356557783062) (lf 3424567) (lf 3424567))) (node (node (lf 12416508069) (lf 1134990677303214104) (lf 12416508069) (lf 12416508069)) (node (lf 127008023044231) (lf 116555749425230) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040960235) (lf 891802890870751240) (lf 16040960235) (lf 16040960235)) (node (lf 3244399) (lf 1098979471933243440) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 155659) (lf 3441009) (lf 127556502716464) (lf 155659)) (node (lf 15570616484) (lf 8265105198911463276568) (lf 15570616484) (lf 15570616484)) (node (lf 1035945575395639430) (lf 1008922872280514644) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9224444023324234301610) (lf 140748494503944) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1155085) (lf 918828892922937388) (lf 1071984267817238596) (lf 1155085)) (node (lf 62125695688749) (lf 116553870327838) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327135043605) (lf 738675560972320788) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461493) (lf 972854491231944716) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5704425477) (lf 1008885487810887696) (lf 5704425477) (lf 5704425477)) (node (lf 135802102669479) (lf 810743595270570030) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385289) (lf 118757658394672) (lf 5973385289) (lf 5973385289)) (node (lf 3482023) (lf 7969732111551181389844) (lf 3482023) (lf 3482023))) (node (node (lf 119309428007061) (lf 954846689523646488) (lf 119309428007061) (lf 119309428007061)) (node (lf 16980123837) (lf 100063074910262) (lf 16980123837) (lf 16980123837)) (node (lf 15101305049) (lf 1071986464089030764) (lf 15101305049) (lf 15101305049)) (node (lf 3473723) (lf 891802890870849572) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409359877) (lf 3506557) (lf 1098997064119550000) (lf 1409359877)) (node (lf 26941055131685) (lf 1135001672419213342) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551661581) (lf 101165472088072) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930598572) (lf 134148203610120) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 918828891447050372) (lf 105558351306816) (lf 1071984267951456326) (lf 918828891447050372)) (node (lf 12148170899) (lf 6715398563727063498796) (lf 12148170899) (lf 12148170899)) (node (lf 134705007206597) (lf 1130504671606538262) (lf 134705007206597) (lf 134705007206597)) (node (lf 135805928259766) (lf 1099005861823414284) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1237015) (lf 783705505234534416) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 963865983540854830) (lf 3825639449) (lf 3825639449)) (node (lf 778323) (lf 1062950677531951160) (lf 778323) (lf 778323)) (node (lf 3277077) (lf 1062977065341255700) (lf 3277077) (lf 3277077))) (node (node (lf 532511) (lf 7527055291976643887128) (lf 532511) (lf 532511)) (node (lf 12953575599) (lf 105560633049152) (lf 12953575599) (lf 12953575599)) (node (lf 1892515) (lf 972854491231649800) (lf 1892515) (lf 1892515)) (node (lf 3293511) (lf 1153030367264423972) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1006706695) (lf 1134986279256612880) (lf 8707746009480191049784) (lf 1006706695)) (node (lf 130304812884133) (lf 954862082686615582) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886822541) (lf 17181138952) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040935654) (lf 140750642249736) (lf 16040935654) (lf 16040935654))) (node (node (lf 95667109314694) (lf 123151745400899) (lf 140753059381336) (lf 95667109314694)) (node (lf 101716973740197) (lf 7896026213243641315372) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426780905495) (lf 891802896575283236) (lf 65426780905495) (lf 65426780905495)) (node (lf 2072701) (lf 7969741115451901263886) (lf 2072701) (lf 2072701))) (node (node (lf 118209782161559) (lf 7896026197850478526480) (lf 118209782161559) (lf 118209782161559)) (node (lf 516147) (lf 9298167915131978907694) (lf 516147) (lf 516147)) (node (lf 9224371956932425629850) (lf 1130538759554515012) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178789) (lf 828744798566744086) (lf 3178789) (lf 3178789))) (node (node (lf 1466531) (lf 819738700300075032) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 8265105220901695832128) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 1107963581577674760) (lf 16443613413) (lf 16443613413)) (node (lf 3375445) (lf 1107976775717486630) (lf 3375445) (lf 3375445)))) (node (node (node (lf 891803995751956615) (lf 107215269134366) (lf 9076870042139403075640) (lf 891803995751956615)) (node (lf 61026049810447) (lf 963875879145439262) (lf 61026049810447) (lf 61026049810447)) (node (lf 1835152) (lf 1098963530625744908) (lf 1835152) (lf 1835152)) (node (lf 16443662547) (lf 17181769736) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570224147) (lf 684626313029550096) (lf 140753864818804) (lf 5570224147)) (node (lf 31339772796967) (lf 1135001672419442732) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571270) (lf 891803996086911014) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224555201) (lf 1153030365788028942) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 5972893719) (lf 954842293356625936) (lf 5972893719) (lf 5972893719)) (node (lf 1400987) (lf 918833287546896436) (lf 1400987) (lf 1400987)) (node (lf 16980353229) (lf 127557845606488) (lf 16980353229) (lf 16980353229)) (node (lf 3457327) (lf 1044953870872805398) (lf 3457327) (lf 3457327))) (node (node (lf 56628540203047) (lf 1134990677303164952) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111747289221) (lf 1135024762163740744) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257831) (lf 882787994900283400) (lf 15638257831) (lf 15638257831)) (node (lf 3473761) (lf 1062977066549215270) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1107993268392067120) (lf 1204357)) (node (lf 1400875) (lf 9298167903037351002136) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 1135030259722092640) (lf 48933166948361) (lf 48933166948361)) (node (lf 68727060930605) (lf 972868784883023880) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5167489029) (lf 107213927350316) (lf 9076861041537218084932) (lf 5167489029)) (node (lf 62126769446957) (lf 138546787237918) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726248130400518164) (lf 891797948303196180) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1135041812513980596) (lf 1153022669072302092) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 117108257235091) (lf 6641602564839673528336) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651925158) (lf 810743597954924590) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288921) (lf 129752774836272) (lf 6510288921) (lf 6510288921)) (node (lf 3178761) (lf 1071938082557001748) (lf 3178761) (lf 3178761))) (node (node (lf 118759605084310) (lf 1134990677302820888) (lf 118759605084310) (lf 118759605084310)) (node (lf 1564735) (lf 100063074959414) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942040) (lf 140754334613612) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408193) (lf 140748494602276) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 3408255) (lf 1071986461069115440) (lf 4630618117)) (node (lf 26941055082509) (lf 95662343831582) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124504285601153036) (lf 138001997414408) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1135037413527748780) (lf 891813885987192840) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 43433863553039) (lf 1008913531800387648) (lf 9003074066341757288518) (lf 43433863553039)) (node (lf 8929043885775664726162) (lf 8264925065921484406828) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8117540287063797563540) (lf 138004279771158) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986913369) (lf 1153051256375050252) (lf 7986913369) (lf 7986913369))) (node (node (lf 30238650327059) (lf 783705507516235792) (lf 30238650327059) (lf 30238650327059)) (node (lf 101717107974297) (lf 8265060175009817395246) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827037) (lf 140754334187576) (lf 1827037) (lf 1827037)) (node (lf 3391773) (lf 1153051256911921172) (lf 3391773) (lf 3391773))) (node (node (lf 204817) (lf 783709905562746904) (lf 204817) (lf 204817)) (node (lf 4362543153) (lf 7896125303430559924288) (lf 4362543153) (lf 4362543153)) (node (lf 1990851) (lf 666610811518697480) (lf 1990851) (lf 1990851)) (node (lf 3457353) (lf 9002983975657512042532) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1543626759) (lf 864774695835664408) (lf 1044943977549709368) (lf 1543626759)) (node (lf 1062952877763674276) (lf 1135006070465789982) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 52232104501263) (lf 698140415009931276) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040902830) (lf 1071965570347876360) (lf 16040902830) (lf 16040902830))) (node (node (lf 26939175854093) (lf 1008922877850550356) (lf 1153051261475323992) (lf 26939175854093)) (node (lf 103916265447573) (lf 864785691287486508) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441748167) (lf 127554355945508) (lf 119311441748167) (lf 119311441748167)) (node (lf 1711436585126035516) (lf 972855590743572494) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 963853893275631750) (lf 864770298527350800) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1564861) (lf 8264961099116549947444) (lf 1564861) (lf 1564861)) (node (lf 794717) (lf 1130522267014070342) (lf 794717) (lf 794717)) (node (lf 3309861) (lf 1107967979624464406) (lf 3309861) (lf 3309861))) (node (node (lf 10773348927599370608674) (lf 819738702581776408) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1663171) (lf 9298167925027583557696) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 747678904554258440) (lf 16443547813) (lf 16443547813)) (node (lf 3359063) (lf 8707745999584586399782) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9740205138888510980100) (lf 5235040286) (lf 1044943978355015748) (lf 9740205138888510980100)) (node (lf 91277957880799342247591950) (lf 112155286896670) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 7718215763) (lf 738675560569667598) (lf 7718215763) (lf 7718215763)) (node (lf 7852679253) (lf 140753326931976) (lf 7852679253) (lf 7852679253))) (node (node (lf 14161191059) (lf 8264825971336519286800) (lf 9076897092324469669996) (lf 14161191059)) (node (lf 65424767508503) (lf 918828889500385324) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061472918) (lf 138004279902246) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304157438144) (lf 1071984264193359886) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1677893641) (lf 9298122862643030704144) (lf 1677893641) (lf 1677893641)) (node (lf 4362575925) (lf 954862084565925940) (lf 4362575925) (lf 4362575925)) (node (lf 6376054863) (lf 1130534362850115672) (lf 6376054863) (lf 6376054863)) (node (lf 3244337) (lf 1153040261929697302) (lf 3244337) (lf 3244337))) (node (node (lf 12282355879) (lf 8265060162915189489688) (lf 12282355879) (lf 12282355879)) (node (lf 1026937276495052932) (lf 112157702864972) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781959) (lf 1062931982679457800) (lf 16577781959) (lf 16577781959)) (node (lf 3195235) (lf 1153051258119880742) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1204359) (lf 3473785) (lf 1062958370958917680) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 864785690750451742) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302231115) (lf 85222083428360) (lf 5302231115) (lf 5302231115)) (node (lf 110016382146554406048989228) (lf 140748628738056) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112709673787531) (lf 107214061568046) (lf 1153056757691367492) (lf 112709673787531)) (node (lf 11216124826914795126800) (lf 1135023662652096542) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 134704470319301) (lf 1071941933398343700) (lf 134704470319301) (lf 134704470319301)) (node (lf 2023543) (lf 9002902897670079692812) (lf 2023543) (lf 2023543))) (node (node (lf 117110136316053) (lf 774698305979777040) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653868811560468630) (lf 8264961095818015064110) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509721) (lf 135250333057072) (lf 123709622509721) (lf 123709622509721)) (node (lf 3326217) (lf 8781478922788425629716) (lf 3326217) (lf 3326217))) (node (node (lf 172045) (lf 774702704026288152) (lf 172045) (lf 172045)) (node (lf 532543) (lf 963870383332311094) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 140754334629998) (lf 1892581) (lf 1892581)) (node (lf 3195205) (lf 8707745998485074772004) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000375941) (lf 3539327) (lf 1099009158747635760) (lf 10000375941)) (node (lf 90673421238059478307651620) (lf 1008901980485435422) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980237) (lf 16846225416) (lf 13758980237) (lf 13758980237)) (node (lf 7584210991) (lf 140749836845064) (lf 7584210991) (lf 7584210991))) (node (node (lf 81604190059559036492267526) (lf 123158389325896) (lf 9076870049835984470086) (lf 81604190059559036492267526)) (node (lf 64325255864357) (lf 810742496161595436) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834291348) (lf 1130538756467507222) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 206716105818200) (lf 7969669057857863204878) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 84022336846697872777953286) (lf 810727102998806544) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953526453) (lf 1008901980485697582) (lf 12953526453) (lf 12953526453)) (node (lf 1827027) (lf 1130522266879852612) (lf 1827027) (lf 1827027)) (node (lf 3522845) (lf 7969732112650693017622) (lf 3522845) (lf 3522845))) (node (node (lf 794641) (lf 810731500642664472) (lf 794641) (lf 794641)) (node (lf 106115624304824) (lf 954868679756595264) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693605) (lf 828740400519954440) (lf 7315693605) (lf 7315693605)) (node (lf 3440973) (lf 9076861023945032040484) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4764917767) (lf 1008889885857439768) (lf 8707836081472738623544) (lf 4764917767)) (node (lf 1062952877763625100) (lf 954863182198259742) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12322920480632667160590) (lf 828747552983023628) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1657386792662171696) (lf 1062968266563715080) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1140957193) (lf 123152819290179) (lf 1153056759033544792) (lf 1140957193)) (node (lf 134702322458773) (lf 864785693971841068) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415303) (lf 1130534359360454692) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445872513900345000124) (lf 8781478919489890746382) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 963870385950048390) (lf 864770300809052176) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056381) (lf 7822284277342989189172) (lf 2056381) (lf 2056381)) (node (lf 8389369933) (lf 1130533262130511942) (lf 8389369933) (lf 8389369933)) (node (lf 3227943) (lf 1044942875756363798) (lf 3227943) (lf 3227943))) (node (node (lf 12148121765) (lf 8265006119719660945432) (lf 12148121765) (lf 12148121765)) (node (lf 42336097181701) (lf 1135019264605519944) (lf 42336097181701) (lf 42336097181701)) (node (lf 7449927751) (lf 972858889278226440) (lf 7449927751) (lf 7449927751)) (node (lf 3359067) (lf 1044943976341749798) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1006739467) (lf 123158389325854) (lf 1153030369411907652) (lf 1006739467)) (node (lf 855780147877691534) (lf 123151745351710) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309215443) (lf 891797947900542990) (lf 16309215443) (lf 16309215443)) (node (lf 8389566517) (lf 140753863868424) (lf 8389566517) (lf 8389566517))) (node (node (lf 7748434236364146507923) (lf 783705503086919696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 1135001672419491884) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973401685) (lf 1130538757541249062) (lf 5973401685) (lf 5973401685)) (node (lf 3187075) (lf 9076861011850404134926) (lf 3187075) (lf 3187075))) (node (node (lf 48929945329673) (lf 774702701744472088) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094074925) (lf 1135006070466281524) (lf 4094074925) (lf 4094074925)) (node (lf 6375989279) (lf 130857454231662) (lf 6375989279) (lf 6375989279)) (node (lf 3424565) (lf 140753058840598) (lf 3424565) (lf 3424565))) (node (node (lf 15503515783) (lf 963853888912998424) (lf 15503515783) (lf 15503515783)) (node (lf 98531217785703672605851654) (lf 1008918474234003532) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638249700) (lf 747687700647411720) (lf 15638249700) (lf 15638249700)) (node (lf 3244397) (lf 882806686598234160) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1597587) (lf 3391869) (lf 140750776483888) (lf 1597587)) (node (lf 11745452171) (lf 954857684640038942) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 91269867290632) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590573) (lf 118753161773064) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112711552868493) (lf 1008913531129298998) (lf 9002983994349209714758) (lf 112711552868493)) (node (lf 3691421747) (lf 123152819290142) (lf 3691421747) (lf 3691421747)) (node (lf 121510599237781) (lf 738675561106538518) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986667575) (lf 8707836057283482812428) (lf 7986667575) (lf 7986667575))) (node (node (lf 954862087250813074) (lf 9297933711458680799248) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3825655861) (lf 8265006131814288850990) (lf 3825655861) (lf 3825655861)) (node (lf 123159866671256) (lf 882806692436803640) (lf 123159866671256) (lf 123159866671256)) (node (lf 3244301) (lf 8707754996888236507156) (lf 3244301) (lf 3244301))) (node (node (lf 2080563215) (lf 774702706307989528) (lf 2080563215) (lf 2080563215)) (node (lf 4228243487) (lf 105558351347776) (lf 4228243487) (lf 4228243487)) (node (lf 1876131) (lf 76969035268104) (lf 1876131) (lf 1876131)) (node (lf 3162439) (lf 1044943976207532068) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 79170072240144) (lf 140753998102576) (lf 13221666949)) (node (lf 95119232770189) (lf 864790088797028382) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906480325) (lf 138004682096648) (lf 15906480325) (lf 15906480325)) (node (lf 7449927759) (lf 1062957271447273480) (lf 7449927759) (lf 7449927759))) (node (node (lf 79174434898054) (lf 1008918479804039244) (lf 1062977069904658520) (lf 79174434898054)) (node (lf 93091568025198314593337380) (lf 9297969755648862617644) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 90170355744804) (lf 48934106488855) (lf 48934106488855)) (node (lf 206715971371064) (lf 7231862345302922264590) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 100615582834835) (lf 810727105280507920) (lf 100615582834835) (lf 100615582834835)) (node (lf 864792845495992472) (lf 954858786031042606) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1728715) (lf 1130533261996294212) (lf 1728715) (lf 1728715)) (node (lf 3473695) (lf 7305658333195195957270) (lf 3473695) (lf 3473695))) (node (node (lf 319523) (lf 810731503327019032) (lf 319523) (lf 319523)) (node (lf 140750441922744) (lf 1135012667535769664) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906709733) (lf 127552878395400) (lf 15906709733) (lf 15906709733)) (node (lf 3359055) (lf 828753594659766310) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355835527) (lf 95662008287262) (lf 1108013064030961720) (lf 13355835527)) (node (lf 61026184060967) (lf 105557948629022) (lf 61026184060967) (lf 61026184060967)) (node (lf 15101173905) (lf 127553751842828) (lf 15101173905) (lf 15101173905)) (node (lf 1990771) (lf 140751984590856) (lf 1990771) (lf 1990771))) (node (node (lf 9731956877) (lf 6346364587667236257808) (lf 1099009166532313198) (lf 9731956877)) (node (lf 9002839869819446395028) (lf 954857684640268332) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211661586583) (lf 91269867372582) (lf 118211661586583) (lf 118211661586583)) (node (lf 210014640652350) (lf 8707745986390446866446) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 31337759301653) (lf 79172354031632) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056383) (lf 918833285130944564) (lf 2056383) (lf 2056383)) (node (lf 15101305037) (lf 1130537660177088582) (lf 15101305037) (lf 15101305037)) (node (lf 3326251) (lf 7969885235038023893014) (lf 3326251) (lf 3326251))) (node (node (lf 15369412773) (lf 83568118792216) (lf 15369412773) (lf 15369412773)) (node (lf 97926681079912863791333380) (lf 1008922871206674504) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 140747420631048) (lf 6912794663) (lf 6912794663)) (node (lf 3490139) (lf 8707836071577133973542) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13624254603) (lf 783720904101576748) (lf 9002983993249698086980) (lf 13624254603)) (node (lf 1071961176664227982) (lf 963882476215304222) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135158341) (lf 1071941932995690510) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664576213) (lf 7305649320498383061004) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3556974613) (lf 79169669283856) (lf 3556974613) (lf 3556974613)) (node (lf 93696104730989123407757334) (lf 963864885774172204) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106505241) (lf 107762541953072) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293443) (lf 6789077440436839301140) (lf 3293443) (lf 3293443))) (node (node (lf 48932092846089) (lf 864774695634059288) (lf 48932092846089) (lf 48932092846089)) (node (lf 8389107757) (lf 864791191529979958) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457348696) (lf 135255500742774) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3506487) (lf 7969741127546529169444) (lf 3506487) (lf 3506487))) (node (node (lf 15637733541) (lf 7896161310237346398232) (lf 15637733541) (lf 15637733541)) (node (lf 126458200121538) (lf 117655261069390) (lf 126458200121538) (lf 126458200121538)) (node (lf 15906726091) (lf 972867685371379720) (lf 15906726091) (lf 15906726091)) (node (lf 3285391) (lf 1107986671322202160) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 1062957271447273520) (lf 77978150488493595035746308)) (node (lf 127555698213028) (lf 963853890657894424) (lf 127555698213028) (lf 127555698213028)) (node (lf 48933166964805) (lf 9298167936022699835476) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941613) (lf 91262686642184) (lf 1941613) (lf 1941613))) (node (node (lf 5167489035) (lf 918841537910636588) (lf 140753059217476) (lf 5167489035)) (node (lf 62126769446959) (lf 117653516173342) (lf 62126769446959) (lf 62126769446959)) (node (lf 102762974726248130400632900) (lf 747682760227078164) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664330421) (lf 7969822179145682452492) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5704687637) (lf 79172353638416) (lf 5704687637) (lf 5704687637)) (node (lf 135802102669463) (lf 810743595673223214) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972287513) (lf 138003205521456) (lf 48933972287513) (lf 48933972287513)) (node (lf 3514795) (lf 8707601874500905631764) (lf 3514795) (lf 3514795))) (node (node (lf 101165338640532) (lf 963853888912605208) (lf 101165338640532) (lf 101165338640532)) (node (lf 12685058221) (lf 1135007169977581622) (lf 12685058221) (lf 12685058221)) (node (lf 141302345474265) (lf 1130534364192292972) (lf 141302345474265) (lf 141302345474265)) (node (lf 3522875) (lf 972867685371478052) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483101701) (lf 3539325) (lf 1108004263508508720) (lf 2483101701)) (node (lf 59926672416811) (lf 810743593928343582) (lf 59926672416811) (lf 59926672416811)) (node (lf 12249124504285601153092) (lf 107762541953032) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1067481769849749676) (lf 135247849455624) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1171471) (lf 107215269249088) (lf 1108013064970485830) (lf 1171471)) (node (lf 12282388627) (lf 783720897994670124) (lf 12282388627) (lf 12282388627)) (node (lf 121510330671253) (lf 882790749182656534) (lf 121510330671253) (lf 121510330671253)) (node (lf 135805928128694) (lf 140753058758668) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 30238650343447) (lf 7822203192758487072784) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362543129) (lf 1008901980485648430) (lf 4362543129) (lf 4362543129)) (node (lf 778315) (lf 1071957876786708536) (lf 778315) (lf 778315)) (node (lf 3162391) (lf 1071984264596013076) (lf 3162391) (lf 3162391))) (node (node (lf 794655) (lf 783709903281045528) (lf 794655) (lf 794655)) (node (lf 12819292335) (lf 1135012667535720512) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 1062926485121237000) (lf 1990891) (lf 1990891)) (node (lf 3342663) (lf 1044953871812329508) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1543577607) (lf 83567380250648) (lf 8781532985775163473976) (lf 1543577607)) (node (lf 130303739076749) (lf 963869282075574302) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 17181925384) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407344877742) (lf 972886377069330440) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1187857) (lf 123158389325902) (lf 8781713147352444665944) (lf 1187857)) (node (lf 101716973740181) (lf 8264961094718503436332) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151174) (lf 1130512369127571492) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1711436585663037532) (lf 8707610878401625505806) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 118209782145171) (lf 8264961079325340647440) (lf 118209782145171) (lf 118209782145171)) (node (lf 516139) (lf 1135002771931398190) (lf 516139) (lf 516139)) (node (lf 1810525) (lf 140750642962500) (lf 1810525) (lf 1810525)) (node (lf 3195173) (lf 882787994900496406) (lf 3195173) (lf 3195173))) (node (node (lf 1351717) (lf 7822239225953552613400) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 963875880890449984) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 140747017928712) (lf 15906676933) (lf 15906676933)) (node (lf 3391829) (lf 140748628820006) (lf 3391829) (lf 3391829)))) (node (node (node (lf 40133852209157) (lf 4832124958) (lf 1153052358839484472) (lf 40133852209157)) (node (lf 34637770711055) (lf 1008911876090232862) (lf 34637770711055) (lf 34637770711055)) (node (lf 15034056848) (lf 1107970729880502284) (lf 15034056848) (lf 15034056848)) (node (lf 16443662515) (lf 1071986461069115400) (lf 16443662515) (lf 16443662515))) (node (node (lf 10109185075051545919507) (lf 684626313432203280) (lf 140753999036534) (lf 10109185075051545919507)) (node (lf 31339772796951) (lf 918828887218683948) (lf 31339772796951) (lf 31339772796951)) (node (lf 8191327264458147414166) (lf 1130512369261789222) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17249042656) (lf 1044953870335934478) (lf 17249042656) (lf 17249042656))) (node (node (lf 31337759301641) (lf 9298113855443775946768) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056363) (lf 9298077846437966217268) (lf 2056363) (lf 2056363)) (node (lf 1826911) (lf 138004280311896) (lf 1826911) (lf 1826911)) (node (lf 3522863) (lf 8707836062781040951318) (lf 3522863) (lf 3522863))) (node (node (lf 10846928735012479320070) (lf 918817892102406168) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1026937276964839618) (lf 123152819290184) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16577847527) (lf 891795194289242120) (lf 16577847527) (lf 16577847527)) (node (lf 3490145) (lf 140753058971686) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 140750642249776) (lf 1335429)) (node (lf 3154485291) (lf 1134990677303492632) (lf 3154485291) (lf 3154485291)) (node (lf 1477229061188665412) (lf 85221546491912) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 62129722466349) (lf 1062940778772611080) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5167751181) (lf 878301994572759086) (lf 1153051260133146692) (lf 5167751181)) (node (lf 62125695672337) (lf 963886874261880862) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311307530437) (lf 127553751908372) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135041812513849524) (lf 9076680866765797359628) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 117110136283283) (lf 6715389541134645952528) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925142) (lf 819750794525327406) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973286937) (lf 130852286480432) (lf 5973286937) (lf 5973286937)) (node (lf 3211529) (lf 1107966880112836628) (lf 3211529) (lf 3211529))) (node (node (lf 118759605084308) (lf 7084324427007554584600) (lf 118759605084308) (lf 118759605084308)) (node (lf 4362592311) (lf 1135007169977630774) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 1108016360619688046) (lf 843877) (lf 843877)) (node (lf 3522881) (lf 7231952429390097743908) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 3441023) (lf 1099008059235991600) (lf 2483200005)) (node (lf 59926672416805) (lf 95662746484766) (lf 59926672416805) (lf 59926672416805)) (node (lf 12249124504285601103884) (lf 118757658394632) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1957999) (lf 972878680487821320) (lf 1957999) (lf 1957999))) (node (node (lf 25840603750411) (lf 105560633008192) (lf 9076861042636729712710) (lf 25840603750411)) (node (lf 1482805) (lf 783720900679024684) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406036) (lf 1062934734277804054) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986913337) (lf 9076870017950147264524) (lf 7986913337) (lf 7986913337))) (node (node (lf 47832446984211) (lf 9297942718657935556624) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953526455) (lf 918829989012013102) (lf 12953526455) (lf 12953526455)) (node (lf 1810643) (lf 891820488761327684) (lf 1810643) (lf 1810643)) (node (lf 3440925) (lf 1153052356423565332) (lf 3440925) (lf 3440925))) (node (node (lf 532505) (lf 9297942723055982067736) (lf 532505) (lf 532505)) (node (lf 11806208975238779568176) (lf 8265060184905422045248) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8929278100447367282850) (lf 738668406630367240) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244363) (lf 9076770951952484466724) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2617368583) (lf 83567716098072) (lf 8707755016679445807160) (lf 2617368583)) (node (lf 1062944631225090188) (lf 864791188308672542) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028197523471) (lf 738675560435449868) (lf 61028197523471) (lf 61028197523471)) (node (lf 131407344877742) (lf 1098987168514752520) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1140973577) (lf 1008923977362178134) (lf 9003083083436616695896) (lf 1140973577)) (node (lf 101716973625493) (lf 7527136367765052981292) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748119) (lf 138004279885860) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020088509751603462204) (lf 1071934784022118414) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 963870386017198226) (lf 7822284257551779889168) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1548467) (lf 819754095744565300) (lf 1548467) (lf 1548467)) (node (lf 6241820749) (lf 127556637646918) (lf 6241820749) (lf 6241820749)) (node (lf 3326245) (lf 140747555078166) (lf 3326245) (lf 3326245))) (node (node (lf 10773348923200854310916) (lf 864774696171208728) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1728707) (lf 1135012667536048192) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 828743699054886920) (lf 15369543845) (lf 15369543845)) (node (lf 3408215) (lf 8781532975879558823974) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9740205143286557491204) (lf 116553870237726) (lf 8707755023276515573828) (lf 9740205143286557491204)) (node (lf 91277957943850287122169870) (lf 5235081246) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430150867) (lf 747682759824424974) (lf 14430150867) (lf 14430150867)) (node (lf 7852679221) (lf 1099009158747635720) (lf 7852679221) (lf 7852679221))) (node (node (lf 12013723795) (lf 684626315713904656) (lf 9076897093423981297774) (lf 12013723795)) (node (lf 30239992635415) (lf 9298077842039919706156) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 1062940781927301158) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248813248) (lf 140753058775054) (lf 17248813248) (lf 17248813248))) (node (node (lf 3825410069) (lf 1008885488885170192) (lf 3825410069) (lf 3825410069)) (node (lf 4362575917) (lf 963869283820683316) (lf 4362575917) (lf 4362575917)) (node (lf 778327) (lf 140754334449752) (lf 778327) (lf 778327)) (node (lf 3309873) (lf 1062977065475473430) (lf 3309873) (lf 3309873))) (node (node (lf 11745419399) (lf 918817894384107544) (lf 11745419399) (lf 11745419399)) (node (lf 8412670172895966150788) (lf 1135019264605536332) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 1071939182068416520) (lf 16577781927) (lf 16577781927)) (node (lf 3309923) (lf 9076870032243798425638) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1071965570347876400) (lf 1335431)) (node (lf 11745468587) (lf 94562832187422) (lf 11745468587) (lf 11745468587)) (node (lf 5302214667) (lf 85222217662472) (lf 5302214667) (lf 5302214667)) (node (lf 139104127639757) (lf 101158828245000) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112711552835723) (lf 1008913530995081268) (lf 1044953874094030918) (lf 112711552835723)) (node (lf 11216124835161333678096) (lf 1008923970718318622) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 117112149942421) (lf 1130534358286712852) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986896951) (lf 9076689873965052117004) (lf 7986896951) (lf 7986896951))) (node (node (lf 117110136283269) (lf 7822194185559232315408) (lf 117110136283269) (lf 117110136283269)) (node (lf 1515577) (lf 819750797209681966) (lf 1515577) (lf 1515577)) (node (lf 123709622493337) (lf 138005219033136) (lf 123709622493337) (lf 123709622493337)) (node (lf 3457291) (lf 9002839851673342902292) (lf 3457291) (lf 3457291))) (node (node (lf 499725) (lf 7822194189957278826520) (lf 499725) (lf 499725)) (node (lf 4228309039) (lf 1008906379606097974) (lf 4228309039) (lf 4228309039)) (node (lf 1925349) (lf 140753864188020) (lf 1925349) (lf 1925349)) (node (lf 3227973) (lf 9002893903664964468772) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074117765) (lf 684626312694005776) (lf 1108016358136594480) (lf 11074117765)) (node (lf 90673421184014633310388236) (lf 95665028186142) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 112713566560397) (lf 129752774836232) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856700463) (lf 891820483057057800) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 81605370723237347941498886) (lf 138546787188803) (lf 1153052359779008582) (lf 81605370723237347941498886)) (node (lf 64325255864341) (lf 7896017206044386557996) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 140747891458070) (lf 1761367) (lf 1761367)) (node (lf 206716105818168) (lf 8707538820807587446798) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 84023517438318590189256710) (lf 7822230214356251344912) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115288703129) (lf 95665028448302) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827019) (lf 127556503429188) (lf 1827019) (lf 1827019)) (node (lf 3359007) (lf 1153011674626949142) (lf 3359007) (lf 3359007))) (node (node (lf 794689) (lf 7527082313574408159256) (lf 794689) (lf 794689)) (node (lf 1153027620231151800) (lf 963875879145553984) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564549) (lf 882783596853706760) (lf 7852564549) (lf 7852564549)) (node (lf 3457357) (lf 1153051257985663012) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4765048839) (lf 1008913529116033048) (lf 1153040264211398712) (lf 4765048839)) (node (lf 1433647) (lf 963870381587218462) (lf 1433647) (lf 1433647)) (node (lf 12322920488879339945998) (lf 882790748511567884) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657386792662171696) (lf 1071975465952673800) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 26939175837705) (lf 123158389456992) (lf 1099008067020685420) (lf 26939175837705)) (node (lf 6936804533563976614036) (lf 9298023798844391161900) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 1098968479434702884) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445872513899808129212) (lf 7305793436785970806798) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1253401) (lf 79170072281104) (lf 1253401) (lf 1253401)) (node (lf 1564851) (lf 8265006135112823734324) (lf 1564851) (lf 1564851)) (node (lf 761933) (lf 1071965573368102982) (lf 761933) (lf 761933)) (node (lf 3260711) (lf 8707745990788493377558) (lf 3260711) (lf 3260711))) (node (node (lf 11611185285) (lf 864774698855563288) (lf 11611185285) (lf 11611185285)) (node (lf 55531042086981) (lf 123151745400904) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927719) (lf 127553281097736) (lf 7449927719) (lf 7449927719)) (node (lf 3391835) (lf 8707755006783841157158) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9814001136676590682123) (lf 7516479518) (lf 1044953873959813188) (lf 9814001136676590682123)) (node (lf 1071961176664260774) (lf 7516782622) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134419) (lf 127553751859214) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 140753998102536) (lf 7852564533) (lf 7852564533))) (node (node (lf 1220629) (lf 810727101253795856) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 8265096202707324796972) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106603545) (lf 140754334040102) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195139) (lf 9003083042754686468110) (lf 3195139) (lf 3195139))) (node (node (lf 3825410057) (lf 783709901133430808) (lf 3825410057) (lf 3825410057)) (node (lf 499765) (lf 864791188845625398) (lf 499765) (lf 499765)) (node (lf 778271) (lf 138004683096174) (lf 778271) (lf 778271)) (node (lf 3359031) (lf 9003074039953478221846) (lf 3359031) (lf 3359031))) (node (node (lf 100617059360903) (lf 1008889885857792024) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 9298167931624653324364) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925227) (lf 90163174998024) (lf 1925227) (lf 1925227)) (node (lf 3309933) (lf 1062950674377408560) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 127557845057584) (lf 7158066364012550996100)) (node (lf 15772016811) (lf 963864884028997662) (lf 15772016811) (lf 15772016811)) (node (lf 1053954476615417994) (lf 137999849668616) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307497500845) (lf 15569649672) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552835717) (lf 105557948653632) (lf 9076770970644182138950) (lf 112711552835717)) (node (lf 3691405331) (lf 1135030259721961502) (lf 3691405331) (lf 3691405331)) (node (lf 134704738771141) (lf 1130494776001740822) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986667575) (lf 9002983962463372509196) (lf 7986667575) (lf 7986667575))) (node (node (lf 7822230218758660702340) (lf 6715398548333900709904) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362543159) (lf 864786793483468846) (lf 4362543159) (lf 4362543159)) (node (lf 778333) (lf 891813891691561016) (lf 778333) (lf 778333)) (node (lf 3162383) (lf 1153030366190682132) (lf 3162383) (lf 3162383))) (node (node (lf 10551960982613777367054) (lf 9297933715856727310360) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 516143) (lf 954868679756546112) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 828739301008310280) (lf 1925351) (lf 1925351)) (node (lf 3211591) (lf 8707755005684329529380) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221798021) (lf 1008913528579162128) (lf 7305793459875714990136) (lf 13221798021)) (node (lf 130303739125925) (lf 98960878764062) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758931085) (lf 134150821412872) (lf 13758931085) (lf 13758931085)) (node (lf 7449927727) (lf 1071964470836232200) (lf 7449927727) (lf 7449927727))) (node (node (lf 783705509597364358) (lf 112157702848579) (lf 1071984269159415896) (lf 783705509597364358)) (node (lf 93091568025198314593337364) (lf 7084369473998944649260) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254295) (lf 828752501791981604) (lf 65426915254295) (lf 65426915254295)) (node (lf 2072827) (lf 7969732108252646506510) (lf 2072827) (lf 2072827))) (node (node (lf 118207768879251) (lf 9297969740255699828752) (lf 118207768879251) (lf 118207768879251)) (node (lf 516157) (lf 8265105211006091182126) (lf 516157) (lf 516157)) (node (lf 2056403) (lf 1071964473856475204) (lf 2056403) (lf 2056403)) (node (lf 3490079) (lf 7969741119849947774998) (lf 3490079) (lf 3490079))) (node (node (lf 1351843) (lf 7084369463003828371480) (lf 1351843) (lf 1351843)) (node (lf 140750441906360) (lf 8265096213702441074752) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443580645) (lf 1062927584632881160) (lf 16443580645) (lf 16443580645)) (node (lf 3408207) (lf 882796790993518630) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11208417415) (lf 98960543219742) (lf 9003074058645175894072) (lf 11208417415)) (node (lf 61026184060943) (lf 918839882200645662) (lf 61026184060943) (lf 61026184060943)) (node (lf 1835212) (lf 138004279689228) (lf 1835212) (lf 1835212)) (node (lf 7986913395) (lf 129757942218760) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731948684) (lf 6420151563962208682000) (lf 1108016365787070574) (lf 9731948684)) (node (lf 9002857884217955877012) (lf 963864884029227052) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116164759) (lf 1130504672680280102) (lf 135804116164759) (lf 135804116164759)) (node (lf 210014640521278) (lf 8781532962685419290638) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 48929945346069) (lf 1134986279256702992) (lf 48929945346069) (lf 48929945346069)) (node (lf 1466539) (lf 1008905279020531764) (lf 1466539) (lf 1466539)) (node (lf 16980386013) (lf 1107994370387132486) (lf 16980386013) (lf 16980386013)) (node (lf 3391789) (lf 1044943975268007958) (lf 3391789) (lf 3391789))) (node (node (lf 99517413499013) (lf 954846689523990552) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 116555749425224) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 738672804676943880) (lf 16040927463) (lf 16040927463)) (node (lf 3318163) (lf 8781623047872106397734) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13624270987) (lf 878297596391964716) (lf 9076770969544670511172) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 1008918473160097822) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 46734814781461) (lf 1130534357884059662) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664576181) (lf 7969732107153134878732) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5704458261) (lf 79170071937040) (lf 5704458261) (lf 5704458261)) (node (lf 101717107957911) (lf 1008900882047959084) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973401625) (lf 138001863180336) (lf 5973401625) (lf 5973401625)) (node (lf 3350935) (lf 7969669061156398088212) (lf 3350935) (lf 3350935))) (node (node (lf 101715094462613) (lf 83567715794968) (lf 101715094462613) (lf 101715094462613)) (node (lf 1024061) (lf 100060793208886) (lf 1024061) (lf 1024061)) (node (lf 15101321433) (lf 138005219967094) (lf 15101321433) (lf 15101321433)) (node (lf 3359035) (lf 8707610890496253411364) (lf 3359035) (lf 3359035))) (node (node (lf 15637880999) (lf 8265096191712208519192) (lf 15637880999) (lf 15637880999)) (node (lf 117661100425350) (lf 123152819290190) (lf 117661100425350) (lf 117661100425350)) (node (lf 15906726059) (lf 1062939679260966920) (lf 15906726059) (lf 15906726059)) (node (lf 3342703) (lf 140749836845104) (lf 3342703) (lf 3342703)))))))
set_option maxRecDepth 524288 in
private def p30461 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c2e147870aa46f17ec3235155851e455291ac6630d193a961d3830a9d133a9474452338b2a165c323475fa4661d7a752ce9b0d663a920e7c1bb005608cc0e746ab81d201e400f46a78d4e168435551d3873e0dfc89b829d0696474c40d5233903e20b2918c1c103f317bc0fc522f835a068c4c5522d874a4622915c359049948a61e4855b0aba0fba910c1b52441489e41a878786961e443c3522585f2488e417877b90261dea910c1ad0346262290fc5950c8d487635286a30612139a90dc30709cd48660d981ad034625f290bc079014148560c980a0a42701e405e52118386086400f51e78096479a907c33b023148362ef8644a4170bac0f55209874a0ed2903c2570c91005e00b85aea40b17741fac3c307e9480e2f48644a4030f0c02b83f6a3ff012402b8e4ea3fb0a8c1b451fb8d5e1ab482951f986a60d9412551f7838217ac2d74fd58092012c7ea51f5837a0584179806923e707ac8f8c64b0e1947be07884cf08f147b61a9854492cf095c061493f92ce24fc339893692cf19d433c8966a3d701b43a3c74723d32064387476d901a1db23b4c8170ed1479e1e183f523cb01b48f1c79d102e1c32414c82910561f128f0c21704e9477e24391dd90421f2640987c8a3b725548ecc1a5120d475e4b781a315394756190832716ed474e415877e83a706ec8ba81d2a3a30e441d7481190421ae4381c70310210f761e083dca39f205c3ce51cd8376073a77ec16d02c205dc77e51cb91b6069447151c984ea19228e3cc8f02da30ca641cc83182e056460a4c8382da058464151c58bbe17d28e0c6c12381470e38e8748a38319942a251bf8d0e1b5236bc6830cfa16ba291c6990db510be1be86130d9910ae2158523085d0efe8bc873a8247159436b411d823a003409143bd877e0d341de46f9807a0fa237bc0070df21bda8dec601083d028e03e8435014510160308404a37743fc3f044058796138c2f68404a37317041f351a9879646a2201c4d50805129624a84a50a890aa61548368a36f0e241c581e087ff0f2c1ff51b5879206fc01f801ea36711bc2a24c7f842e092a3fcc8170ff131f663f8c7d0a8946c62e7803f07d51e663ef8798a35f20643a351ad8cc61aa21ffc4d707fd46ae2f191a2a353135c201474f81d60da237fc6ff0e9d020e0c98082a34f01fc05e51a587960ffa8d1c3cb080146862f4919f8be209da8cac3cb232946760eb801ea337006c0aa51998c5e09ea4a1c4530e7b1c1439e47c192861f028cbc5fb0c8946562f88400a32707040fc519181de052a8c7c0e9029546360868113003d462e2d3868ca313085c13d51878ac212b28c2c3cb0809460e1e585f1080946060e085f103f11e5e3cb871d901a1c723dec82b0f791c963fe87248feb20343fa517f8d7e1b5a8bec8190f291f3641587cc8e0b1c143e0517b903e1d7a3e9c7e90fa545e638187d0a2ef1f4c3f4877ca2eb1e643ef874ca2e715942235171870645028b7c77510261cba8b6c193017945ae33a83790d9545a62fd8624a2cf200432b51658eea204c41051638bce456435251618bce19128afc21704ed45762f085f48c3f085c30f81d90499456e2df868d0b4217d287dc5950d491c062848bde876343ec37283b108ba1c028acc5a10b4e19128abc5950b2e19128a6c573221944ae2f386a492af18cc889914a900320a44158800903b18cc8aa47018e0225640d18a768e0345344ab8633225645548ab881d11fa0e0c0d083b511ca0cdc38091371265455e0d681a312fe451451f8701226d4556489860d1046195c403c705100d44ae4ad81a314f1244e1bd912a903b244c0d18a168e03207438088030cb1255e4ab81a314dd454e36f9151a1fe206a8a6d14d035a068447e514da29a255c4ad88fd11ca15cc31983a1228a1b84499914f905a441489b514d83460a3c4bf9147142d452e2b986330db545261c183b4a26f0ddc89b514787060cec1da5145866e43da87dc45d0e0e43ec4a55143838607141b45141842e094289fc751102e1e4a89ec41d0a8944ee1a88276a2731afc1c586210db144de2ac86750d9544d61c791268e5b207c396513383aa0e1c1254e879d0e05e46cf4773903e1dca898c3cd079e1512897c29d057d44b627a910788d6122a32dd1070cb544ae2ac860d0d9944a6882878ca1f7068c52e470b86fa183432b880110061c2c38087bd103a1b3428f90fa8e0f06cc3835127853a0be2892c3330319448e2ac86caa24304540c7511f8b7e17d239fc5cb07d919363a2864b902e1d42061c64b0b3e1932060c0c10026030a1d8c45d0b160ec439f81a30b1611741d8873f036629723c7c835075e1c26384878e8ecf1c243b3511d8c6a1a6c36e51178c6615cc34d86da8fd715cc37046f58dea1fac2c94943901220c239fc94b0e0f069447e43b1871a0ec41d183a5222e25644ab88fd1286248c2ba863301661b8441987070e7e067c0928127031a239288dc6e1223309bc418876590121d9288bc38d034629dc5168a6f051218dc88ac5730dc2444e414870b10021962888c635221f15dc370510d8c661b823b1c82b0ec5442e074801ea21311bc25751079006441640f881c8e6f20ac39b5103906644063f4873ea1ff20ac41450fd869e0c3287dc52308ad43e619a90f787020ed2399c7070e6543d614386370cb143ce30283650a89) (ReplayFast.packedGroup 6 0xf7a965d08d0b821f72964c5bb239a45d41ef52c787060ed4962c35904a14b0e91386dc8e9746bc0e847258e4a1d2a08fc03307be074423d811ea56b00c495a449d84e617ac8c94493893a124a960c2af02394a7602a929c84830cc41da41c3848217fc0e1472187460eda028c05124c6097c39052bf85460b5a95ec21f0b5d4aee25483eea573167c31141c380f6070a95bc5df246d1e5e2d98075005a08c4048879707b94ad624183daa567157c36952a78ab612b2951c1eb24a60fda943c34d062949e62e083ea902f096c40b5267834e2d7a92ec5e124cd49564a4813312d5493e254873ea48b1074041521d998a331c2a251f58dfa1d628dec5bd0be9204e40991bca37f171c1f55135a2b21a8a879d157238920ae8ac92a6903f20b488289129033177c8cb4817816e49140f448138f4e1d6c0f4480d93aa06944c4480b8bc64612404c5c5249d1fc689892a28fdf17bc90e47e9808e47d209bc055026d1f9e2ea925c8f43015c3d047df8d8643ca3eec3c925651f6e0c292548faf194494347d580924982389c0570e251ee602b92788f6f1afc8df45238ade148a0e6c1bb0399072e0dd81ca83a306ec0e843db87820f6a1f0c3c107c11e4618c913483cf06f40f343f787860fda0f4c1bd03d10fe61e183f88e831e443a047358f221cd23aec7e90eb91ece3f487e68f131fa43dc42158f12085238ac7890e291bf63ef86fc8f4b1f7c3d24077901201da3d7c8090f6d1eb640487ac81cf204c07347ab90261eaa3bac8130ee91c8e40f87228df7207c37d4785903e1eca3c0c82b0f011dde41587768833203420c471b90321c6a379c8170de5198640586608b271fc42c947838fde164a295c7db0a551e063ea852a8ebb1f7429547238fae14aa20cc7af08310d2e3c1834a8e2f1e141a546fb8f020d2a10ac75d0429039e39180e680ef1c5c03b40078df6001a379c6f3000d1bf637e8006a4f717a41fe526380a249ea91ec05724c51fb620587ec85c30f2c1705205837e48f20e7c5b5039d47be1e791eea37b015c90251b9879a46f2091c6bf02451be61e486f8a2930e948a443ff80c20ffa8dbc1bf236d46a61e491b8844301848d440f5832203d20e1c1c30441107e1e6841e83c306fc0f043e987920fa21f7c3c907dd181636186048dab1afc36a46d38d7e1b4a156c1c5055911e61e784788db31afc36c512386fe448a1f5c3c907d50f9e1e483e6a303018c8c051b1879246c289cc56522714ace21f83eaa56309cc061425588de1392127c24f06a20952957c5ed23454ab62f491a2a55717ec31144458b8e111208fc2af023d1d6e3c4875aa55314bc27252a78bce1a8a952c2ed098a2e02349c5ed0d251f1e40f87c6a53b0f0c94e52a3a38215140788478a477018c8c144a7894e48ea950c1bd04d207a21efc3c107bd07ae0de81eaa4bb06f493d826924b94a7e064806c83f3017c0e0830903f14a7625e83f6a4a306f4928529b8942061428c47d9a4960c423e8c52b0fa2204c3ec529980ba461294bc0d700d94a562f786a2a52717f42a2529181b601b2947c6d10c454a368f88068a4e71384939527780c249da945c16100d1124e249854482bb014c0ae52898ac212ba3f9c8190fe51c7e40b871e8ff720343fd5287846216cc2128614a50b05b403447298096056c0708728a5071d4414a472985e6131439492628ed306f43b45281893e14623ffc6430eb61e243ff52658b82499209ac00502690a5e1d68296a4cb1284932477f90561dfc1a5527f8bc6054a93ec1bd01a2096c00091f103cd49860de92608f4312f43d040718b7a01c293dc5d5089e0fd23d0c3c30bba1e8493cc2e924c512d633186a4896312c429784b4a35b17848d643ed87920fb23d0d25307ed1c8605b87210f411da60f482970ea31da43a84727902e1c9a222c3c908890b3616984a30d210b1e16682c706d101ce0de80728c2b17e430a413981c204e293bc5e3235149d62d185a5003d1c4e1e182f30e26498c929d2530f49111601c844507d549ce26d854488070f2c2f08402a4e305140c647ed8096496a3cac8190fda164a035c79500d5482e0de804900e7176c90540718bf6189a000c071000201ca937c5df0c91493e92786d1042e44cc316526587924992926d24d0c4549b63968738a3d3087c1b44795a3d21e52935c02909d949a60de85db05e607aa933c6630d45499601e83eca4c706f42ee81eaa3e706f40b382e923e601c2930c25b03d1497e12b80c4a4bb1e9492981e8a4b70f0c2ec84bb07ed496600480190b96127c1f6479d8f3a059c40b870d00dd495e250811a8f3f45f43cf525589460b4c08f52538fbe1d62269c5e72256169c32744cf89a6133c2a2525184ba07a2927c6d10c4a49362d3868a89db0f042db848107bd13ae275853509d9492e0319194a493144c3d1c46f09d11cfe1e4873e826f0f0c1fb813708021e8a389c5d9098a0fda189c7df0e250c4618883570625491e026819d026d49163aa8721901a1c82921c00d0012052a3fec00902990ff61e583fc82bb06f4070815d05d207ac394c1390eae10063fe872885c3017420042dd85c20d3c16e469389aa0ff20a9c5c10be9053e0a98015029d1a3e07481188c5b1a4c2cc868e8c5318b42cb8628a483208c3b0c8090ec148fe33a8679178548f62e781e0a477125c2a252398c66)) (q (ReplayFast.packedGroup 6 0x43b607582ac893b016c24e4ef58e363aaa4b3c0ed02311ee606a80008e3701e406e80be89db0174956434b896e0b8c951413b8c96259c0f4411f8e0a14aa073c13b01ce0d2c7da40e79cd6039c84680290e363bd4022930500da1c3c8be813b25c2047c0c290cb09da4b740bf8f7902ae0c5c8d780f725963fac8e681d106ea40c4112927d05de0bc43bf8771057d047e38d8e6b1dea0114073908d00524c14036870d0c964b2c7f5930b02761c6c7358ef5008a039c8468029260a01b438791af22fa4b849658feb0b1e177485790d904023ed481892d71d5600d408f8015235504ee830871b1cd63bd402292cb1fd605dc09d8f7905d21ee209dc13b261e39ac83081770e363bd402292cb1fd60b8c3dcd27d206104ee830871b1cd63bd402280e7211a00a4982806d0e1a1c9c32592cb1fd643b47bc87b905d247cc85785d102ae067409d84b707f943b638d8e6b1dea0114073908d00524c14036870f22fa4b840748181219613b487692dd253a4b8c98653118b4e1a42986d2e1261a0482987d2e101d21c6c7358ef5008a039c8468029260a01b438691cf25963fac0a5814f00c212dc85785dd07ed4a7696e871b1cd63bd402280e7211a00a4982806d0e1e46bc97082af25394c3673580e7211a00a438d8ef5008a4c14036870f22fa0f748d792e1007600d47da8eab011e473296ec71b1cd63bd402280e7211a00a4982806d0e1a192c9658feb0b1e4c2a94ec1d105aa3ed238dcef51cd6033c05b8e6b01ce423486c85df081242bc1fe84b7081a432c93b8f7925963fac77a80450e361c3438f872702c206749238005016a096c818471b81ce42347358409215e103486590d924ee3de40148ef5008a4a2a1a5c20121b1039e0738eab08924362073c0e721b10a7e0c2811c81cf4b8493290cb1cd64b74857840b25963fac2ee83c30b823bd40648075004600f407b81bd008a0fac210929f0e1e1c3438d86f70c96473c04881e9247a4a741fb837b04c2099c14f84b901ce0d2a981c06109d14b769709265219602dc77a8e6b019201d40118045235601847bc80c302d2095c03490310e1e1c3438d864b25ba4c0c83052cd804a1034966530ba4c240c2983c2b303954b869709030a6074b2c7f58e6b1dea011498181e8a5c33cac73592e120c205cc9658feb004a3bd402280d104b601a486c870d0c964984981c1e70bba0ba498190aea5c33cac97090d8a60b4c1477a52f38b9e4bca970ce6b004a4b2c7f58ef5008a02dc2ef930725c242bc2ee903101a249843ac831300da4c26204815321194c1e73582011f6a009477a80452062034497890ed0b7e471405b5305819e39aa981d2ed1ef14bc62dc82b900d21d1c0e852cba1b24b2c86c8e6b20624c147da80271dea011406892f10e1e46bc318930321d9047e2dd811ea60b07f486c53038b7e02dc2f585f4a5c739ac014847b09464b8c1ef46678cce0ab2980c03502414bfe2e787dca5fb00e41f452fb8b9e00fc1f752f98746451297bc07d237104d60ce8134a5eb169c2cb8690816f02dc86c529f8046011494f52f3807e0fb2977c16100dd134626884cd0a89042608481d0a5d3017406e9212a49f128437c50eb8b9e112a05bce6b2062036c05b44498b82112a05bd03121d639ac05b90af0096112496d840b08123aac865908d00464994795924f0e1e1c348d7864b0e323fac0fe8fb5045a072c15992cb83fe4182927d2651e5639ac75580232509112687580b7215e1754735804b2062112484685c1249e3fac12e81e90eb20c4c225806d00463aaa927c449211a02dc8578e6b009607f42e0844b1d5640c47358fb5004e01b438791af045a4b5c0e585b903fe43b483082b31e56479e01e924e889700e43ee4449a1d602dc85785d51cd6012c818802923ce01b4224844b0e1e1c348be91af0c96473c38c83f71fd607f47da85bb25ae0f7c1ee854f08d6498e21692518f5e14aa05bd2eb016d1c662eb9250816f40c48758e6b1dea02dc83087190c964b7c0ff8fea8e3302dc83082971cd640c4068804521d61c3438c806d00d24b2c755807524c63cac97090af0baa113c0ff88171fd5498e9658eab1cd64b748468409081a498c85752dd852e170401e820107d63ed4210822d01214b2e96d90af25c23cac01a92cb25b642bc735840d24c7432c93b92dc852f39ac01382011f6902de73580b71d560a5c010802700523ed484685c30fb90a5e05b8eab1cd640c406890eb008a4bc438691cf24c60a5c8575263a5b6498a96fc5d70fa918c615a92e8852f40c4875825f1cd6034402292f10e1a1c443b682970c9618c493092df1fd502de735903101a243ac12f8045004601d4978870d0e3e4bbc05b52f19cd601b4034817d02ce05cc8658f791e5649dc93290af08124232977ce6b2062034402290eb089e4bbc8578f792356059c03180691fd61c342eb864b0fa94bbe22790af25db01848d552eb8bc60b82973c5d70046032497352e98b720742302c41b0c091c96151830e82131c9408452db9cd64b6c204803921194b9e13492e580da47c40f452e3881a432a970ce6b02b605d47bc927721954b7e03191aaa5bb05847bc52db9cd6102496552d98842117a14cc3ad05314b5e015822d23994b5629684e8a5a7045488452d1827e03d2967c3a521f104d6026871f0e4e04d405a52cd8906) (ReplayFast.packedGroup 6 0x2bcc5b48375053a0c7415f80fd077a3a1e19d89f89cd719041f990b49abf1a7c2b7836b04520e14372855f0daa45fc2e2845d0c4e167c2d386a507361eec2fe86bf21fe1b8c5f18d5f0e6b1cd459b4d5f8d3e15bc1cd90ff0dc619045798b69041e0dd486c4be397b2190459447bb874a0eea39ac3f31abe1cd42bf84fb213d1cd62c6873189221512395c3f3099508a61b5845d1d0e1cac5c48bed16ca2fe42b9822889e715cc1f9869f09e611ac263422987360dd414e831d0cea43dc4168773220a0af436482290df51cae7438be3082a39ac5ba857306d62e641cd83750aae023c3988c090ab61cd4216842907a21eec395819b01ee03f45078517095a11a42378723181620b48b7c69f0dbd1eee2ad836b17320e6c1ba829d0eee1e043bf846904521eec2c585170a220ef45078c0b062e1a6c09582f88f7712b425580f70cd6066c8b782c08e6b156c1ba87b10f761cdc3c0873508d2066c07b80fd141e145c25784ad0b96112c06f8189014e04940cf8aa09cd72f8c20a8e8706d615543098e6b169e15cc047842d0f62466687f90f69cd70df43098555082a19d473586cea26b15cc87bc39b21d31a6c36f50d9853a1dfa5f1c36b18022da45c6831d0cea2f8a744c5791d111cc62a783750e62184c33d86cf104a1ccc86547318a9e2fac1e9808f21961cc421450cb86ea153c04790af820e066a845c5171deb156c2c64ef186760ef2744c5110b193a1e1b5845d15da2b245798b03157615542b98dc187361a6c8a9916a8e7b1cf40cf47678ece1f0a5f1c69b21b2237e35b870310410dae1b5858b1d0d1cc63d7873086d70e8c6e08ea906d611745f186e50b12160c19783b5069e0d441a9835507063bd43148e8911be422c829832514963bcc778508ba15e283a46fc45d07460dac7548dc117c61b942c48583065e0ed41a7835306aa0e0c1a88ef51d1218a486590d91036422c87f873715e6288c2ba83a11d2a1b848cc88dea1b31554217916b1575432e6008aa117d615d41d08f65024a051460583f30d321b7c2658eab8fa620ca744ce8921963aac5f58a0f09f649c46054eaba15e3aac5718abb144613ec89b83a10aee2bf440d814521fe0c3c34a86dea197104c20a854517b213ec2828bfd08de2fea857c555137a27e44ce916b082a184c735508d8f122092744c50f1d112f8e1de833117c616342ad870121893d96773819d1ec9422e30990bc97c715e45f190c4a0c3107c2a24dc1874637041c19031865e0ed27f5c24b0436188a7dac4af09563de601e91be8e031c044f1850514011c06287870092cf00ec4b34be397c6278c27d8a0697c713fc2878be29e33065478c4f3d8b8a1a34795c5a70c453a7e4f18e89834229da6e0c45d06d603746e08e870b121b942c580a71d520e8c197820b076a46c41a78f2b1d121c5c0478f3d0aea3a7a795c62d0b9a0784346803b0cca12b2754c3a3065243da6e0cdc11d0f0cbc1de4dc188ba1b945fc8559065e2fb42b980a707460ed41a7838116ca3aa48b5436b8746117419783bd076a162c3728589069e0dac1a883810706370405380dd25d63a1c5f68bf916ca44dc2b98ea990361cdc87f8a811d2b0e8474a4e87814e456c3148f2b1d0e1c5c2ba808f1d3f2c0c55d91370742206c39b90ff1d2b067c36f81251d171a541874e879d163a1c3098ae3157619d474f8da908163a52743cc0116ea15d42ab8e870742283c0c6818f024a03dc0cf926d03353a2e7458e9d0d663aa2795d15b149618a47958f3d811e288a795ce871e5607b44c5830b061a09dc0a285e122693a1e1928e869e57030c51b8a8b1e56288a6e0d15b08ba18a406f808508923bd477980c31b8228dc5458a2314963cae55086410c2619d48744dc19b823bc60618b0d15762dd45b480b30c82184c7784ef383da09d26e0c0c31b822bcc59b8c010c2619d481790e904be3bca6e0c0c30aea10547958beb168e1fc43208eeb1dbe10346e04f2b8aaa45ac40d88230f021ebc2348429085a12ac3098ae307a62be277aca8117da2fe45b28575226e0e8440d90ff0dc218bc320827b165d3aae3098555085e39ae41187af1c17023c21648df955e02cc57947f1980202cc5a3471795e6023c5f6441780c246921fac3a306620ee2178c2f107ea015c02a8de087eb0bc470580531bcd0bc6023804900963cf2177c0490816177403791e307ed0a5e2dd92d68457239c46f80b311b504be2df85c12115039e02280d100d102de29784990fe101de05b80e721b213b485780770bba3fac0ff906080ef3ed47958eab052e02dc07384ed215e49f486c80a71cd63bd47bc903123d641840ff8feb25de06ec1e1870f0e1a46bc32591cf239a48f41fa83f70456089417882ef025e1c5c37b841700ed41860738eab038e02dc95882029deb40c405b80e709da42bc830870d0c964b2c02c8fb51e563aac14b927d1cd647ac77a50619e5640c414b927d252239aa7dac0b721b2177c2d885f49e5702dc07384ed215e43642ef93091cd53aae7da80b721b21e862e191c4852f02dc07384ed215e43647358021004e00a40128023052e3ed48468f2b1d5641840df81fd0792499403c92db1fd6432c3d08f792217016488552cba4fa039c05b825704e63fac951c5dd03d147ae96b80d723d54a760748120a4fb02dc0738e6b009613b485751f386d2))) (q (q (ReplayFast.packedGroup 6 0x2da408e8663020e3c6a43bc3bd10ee068474348778aee08a41de8383074a030c1c6835b06b211ec211821506d6117443b808501ba02641f48b4f082a2db43f8917f0c0e10b439ec7b121fe1cf25b6c4151dbe115c1e987bf17d61e148bf860708592d3e96585790b1a14540d089ee90ef15dc23d824b04a217243088877082610545fc92cb0daa15e416891c10d2121de22b870510621cf634d86e28c23029c06f4423842a08a41c1845d0a8e16242ad855f0f760eec6048c0117f22fac5508d5f06b215cc20a83d30fe2115c3df8785084e21dc214421584520e0c1b5845d0846151c2c4855b0f760ef41dd8359042a184418b83830aee1cf45c68b89169e2e4c58b841506f219ec08386410166115c3df872d0ee6066c1618085137b071c125473d8aee1cf243bc0850c0e094239ed0f7105a44148b589bc8c23108c2c49290842b0e0c1dd838d077a296c5458335150215cc53b8a9310ee21e41118a4b053a0852211c22906d61174211873d0b16160c5b68a5b0c2215cc5454bf38c821b825b6c559074215dc6e08f3117e61a6c36f882d220a15645b6916b082a2da2798cb4f172a45ac34c91529b8315643088b8d17122d3c20a916b103643fc3c086e10dbe11a431786410d2a2c5c27484e5074a085c13b806103e2468a308c55917e618446e08b6897e737045b24611882a2db210ac379082a19ec1e991231036208c87f877f0f021ebc370846d084e10a431c86410c7a184404382150b252db62ac90f7105a44148b58bf3137b448c3398b6c8e7b108c114838306d611743dd873c928715d409983f31286067a39ec38307760e341de9165137a4b2c39e8a5b14ee2a2c51b8a9907e610542b986410d3e280696d8450937b1b142bc8e890b1a18b428a89bd1402047433a81071e611cf6965833b0aee27e44d689cd140e105432080b302661cf422b5165877a0c5c2ac81a11496296c571c29d06f219d48b580fd22ca0afa380c82d0a4b44148b54423a5222b8c114836b08ba162c2118525170a2e345c9841507a6141433987009e331b845b7c7c108ad1c062aa91231042208c3e487af091a2f4c21480f71e311496571822908ba0dac2c584230a4a15cc34d90f7105a20bc41887030e0a1c02301c60708d2180a380d1050f0a15cc571841508ba0dac114858b0b06108c2aa837f22461c8c366867308d22dbc380833722922cf4549864123c702cc22b4b6f97be181c22e8229082a2f4c1c1860316de452418b86ba96df15cc0618b3d0c8211442048e568c0710a469a8d33010a151412880810c06107a292c55517b22fec282867307a6448c40d882121fe1f2487b8525090d108e1c18b6f171a108c2bb8a8a88470dfc2aa90f7105a1cb48828bf322461b34211866b0c0e066c07b84b123620b7c1af824c96df2dbc20a85550ae648ac8f184af096211a49288bd2a457155433591231036208c3c087af08d22f4c25691e3822a27340d08a5a96df10542aa83830ae643dc4168785220a2f4c5b7866b0d8e181c3918469095a0b4c16a922b07692f4e1e88bd30c0e109a5b7cb6f09552fce88287850aaa0dfc89187230d9a19ac234860709562f4e1e891b1085202141274ae384520dac22e8b8917a62fb42ac837f17e6478c2b9869b21ee20b4417872d220a45e489186cd15c619ac30384ab095e46c407b824f256302140cd527d84520e0c1b5845d0f763a2496551e384520e0c1b5845d0b1614443dd92ca97e711745f6836b17122fc4576c69b0ce615cc1cd86df0e2f4544891422986d6117411492b10b161b942c491e30e2e2e245f68aed07360df434d85730dbe20b48828bf317e2382e2a886730d952fce2b98b8907361a6c36f882f22f220b4882872d06fa2f4c2ac91230d9a19ac57184ab095e46c401e80f7022a0fac0cd89ef0b321654119850f0d4a3eba571c46908de2fcc1f984fb098d1c5e2aa927d15c6184c217881b104643fc3d78e0b171a1c5c87b85270859382e309855515e710547054ae38aaa2b245718af3082a0dfc2b9869b25de20b441791050e461c0c36584690cd612bc08a899d0a1e0c8435d527da5c62bcc5fd87170c260df493e52e3a5c6208c3d7881b21fe155420a857325de184c70552efa1ee2b22971c555085e2be4970c6732245478e6008bf917d62e6458184150ae60e6c34d86df105a1e149708c090a9e0f4c8f152e18f0a1cb42ab837b011e1c8c214819b08d20f4407b84aca5bb115c96dc7c10dc54b2e5c48bd317da2cbc5f98a81073215cc32083f30d3e02cc37187c108b14ac61149291866a0ef293ec5550ce61b3c41187af085a10ac20a83d317b149b68a886caa3c7023c21450d98d72427e381882e9abf30043208b468f131e244194b6f88d21c8a57ec46b0dc61cd63ae883284530dac22e82290abe1b941c286d522fe171431385a70b3e17f42fd87bb15fa1a445c68b850abe1afc3528e8907fa2e5434c873495fb08a4372838508ba157c36a917f0b8a189c2d3869104521b942af8e8904520e14372855f0daa45fc2e2845d0c4e167c1cd87bb07fa357c5a08afd17fa2dbc320820f0ae60dd414e869b1cd5357e1b58229070a1b942af86d522fe171422e86270b3e169c352839b0f7617ec2fe866b0d7e15bc34f8d5f0ee2427c39a8b6115c62ca45f18375053a083c735d2270dc51cd67358734a13f) (ReplayFast.packedGroup 6 0x75415282d691cb15ac87b44cb8d361ae223ec1a111ca06944e7860308fa132c5d38f1b101e157c1c58517173e154c28a8ba108d615c427883a10d321b7c416872312961b64798c66b0d69252e310894b17353c6e28a8ba10ae243fc58cc3a117d9132e28b8b9f0a2a132c5d0494b882a2e72265c57107421a648a992e088fb068c4a5860308fa2e9225cc099259511f623e845d17362e742ab84150aee18cc5e9882d105e20c439187030e0a11a4228845707e2029c0598b19042e132c5d0869909721ad2265c57909ca139c0a284cb0b32168433191590bea4372265d12b0fde09e223ec47d174e0dfc2ac866b0cea3c6c339857716a2132c798510da1fe2f4e2ba83a1221911f6335838b0abe117436c8ba51736181c5ce8557082a0e842bb86330dc220b43c28723084e2f4c234847d09562e7a93ec20b24fa080a971c1d505ad2f8e1518be2a5bb17942fa52db8c6a1b82965c093003d49f62f282170bea16f4126526783aa080a920c217074e07b4101820904ee07648e2522b8eba20924dec20d1379478e2bb90f6a2ef182c894c3af22521b32600d08d084d132e600881b0995459620a84269e632e7c08a84ae9e57200432944cb8d9a11742654f1b8ab6157c5cf8673174d3b7e14e8b4e9d0f078c17b4b4f86f22d3a39dc3990ae204cc34e819f05f21dec39d4e6b8b960faa6e0c5771abf1a6c36f909f0d6d302e0d281a3129530065ce84690f02105422e8b9a97f711cc07a4bf9817609d25f6c6990dbd2fae40d916a97c72f5c0ea820b0406179488f4bdf8aea02cc0cf4b4f857e1dd441086ca92670cec0c641f983f20822472c383169e24cc1da83a306b20d5c1de86e716c22e64933831d11c92e660ea8bd70da20932472c38312662d3c1da83a316c215dc1d0869b0dbe20bc381877b06ae239435d86b709e219ac5eb8b9924cd2f5e0ea82d897330a7417c812503192d3e472833112662d8418b893317322d3a5d1c3830f752e662bb83a1171b1a6c36f882f0e061adc335913908bd2e0e23784e696bf069c5934b4f926623945a78331066e2d845af8b829713069c5f34b4f97062d3c1c183b507462d845afc57721ee20b488281a7226e2d7a5a7c383076a0e8c5b08b4f1707069c5f44b61834e2e0a5a7c383076a0d5c2bb90f7105a441497081a717ba448c591c1150cd60b6a4acc1a3042a2562499c8e512663bc2582c5790a2a1632499c8e506761b942bb838312662fac1da835707462e1487b882d220a448c89b866b0ce62d8416d811517bd24ce8a48577074224cc4f186e092671b944169105160a18d44994b05a2920e0c5959123226e19ac3398b05164645144adc11506ae0b6a499c8310e0a1b942bb89330346256c5a7809d17aa2f6c0598b46969f20c438280df08ba029c5ed8bd5168f105422b4933905a4414499837f0ab21b3430392c69267021441691050e5a0e0c1da835716da2d3c04e837f0346448c89b8559033619ac5a3893296db15543058b6986fe1b325aec11505b52d3e882872d224644dc1bf8559033619ac5ae8b4781ee0b6a586c6350ef9278e31a86331641276e2cc8f2a936b036c6e348e5834228040d089e307060e842bb81a311ca2c344ed83bb077a1eec1d189a31382030c3709039105e1dec4168317066a1a6c4da829d06ee1bec597c25905ed276e58686e513ca0dfc2ac86e1105a4414366860b08ba276a586c63313b928060d389e090ef027412847f18aa245aa3e1c0b317ad1df68b386e08ef31e1421647418e8206bc0d2897e8e83273c0d08a5c8c07069c0d28ba289972e943058b9a898729dc3058a6c846b18344899241046912363b2826a88471a7c14e8e6a86d70e7c1d08a2c84cb0e143dd42298bda0ff210ac45d06d608a41c18215084609945c28b8d17122e6420a86e522fe15cc2ab87bb0776181c58b8a5b071a02cc32084570f7e1f0c38287850e461d044188427033e1b8c1e984c317263a245ca4265842a1174132848d0dca155c5fc448d88ba108c132848d0aae49f2246c5570aa62fc2132c2290706108c10a845d091a180c3dd83bb071a09945fd8bf1167a2a4c20a8573016621da132c2290706117410a8423091a180c3dd83bb071a1fc41de83170f6e49f474484cb15162cdc5b48bfd0d3615dc1bb829d02660be43bc877d0ef61bec880882f033e099437144cb882a132c53b8a3715321a6c2b9864107e628024a1c7c108a1132e2ba894301662ca45868b410d360a7409983f309f60be48bb84ca928715d443b8b2912862d0243bc69b0c824b723f8cc0117f22fac6048b471542105474480b31286302a301c58b0dca30045fc8c090d3615cc20a839b0dbe20b441887730f0a1c8c3828bd308d212ac256860322922d1c6af91e31541180e07b866b062e0b4c5ba8377225d123611483830846085422e848d0776162c372858318022fe45f5869b0a0a15cc20a83d307361b7c41687850e462f4c3018426891b0e941c6821508ba12343728c0117f22a846af87f10e7b15cc279c4151e3112361d2838d04520e0c211821508ba0ef4246887715422a0453b8a8b22fe10541e985730c0e1cf4213448d87062f8c6af86d522fe18743358607169e1904597841507a6109c3d887b50f9a1f242798b410af216342788515091a03fc4d64b4f88f60f9c5f683d308f61a6c19a833b0d22)) (q (ReplayFast.packedGroup 6 0x28b62bb83a1041e18d437088310eca09bc0598bda8efb1df419d83850f871b9c1de477d945a1df4303860d0c1e1f0c18b833116c2069c1cc8bd117d2159436c866b1b811f0e90481a7164e0e74142820f0aee18d437088310eca1f0c137477d867648245af839d0aee1df2528c39d222128b60d38ae08ecf02cc137876708ad28061d2914493bb1b9436a917f0b8a4c4431349a38dca45fa40fc5550d99204634d829d244e1b7a3c8c22505751df61428b0c86d73a7c0ee808d06d606844c8877d13ca244c40d90ff17a627723bec3a1070a1b943dd89dd13c6268c8a6820f050a02cc88c47638d32204489146b98d72427c36f474182661b8c39dd103033d130e059873a86d7068450041dd83ba29da1a0c55b1d1107760468a1703ba29e41a08a5d06d6130c86e46c9905e208487b851f0d99130e18b860d06fa19d436488210eea0cec197897f14a203f4897436b83ba29e40468a170682297426183b5074a0e8c528881f0d360daa261c08d142e077453c891310361d8c87f834d069e130c5288741061a1a548a58a6e86d728b41b586350db91d060f181ed145a0dac10782850e811c1e0f682768987023450b81dd14f2244c40d90ff0736130a2a4c675063a1a6c35b41dd811a285c1bd81dc8983179c32341dd868229741c2808d142e13043728a7514ee06c44bf877d147e0cdc2a483b51d520e341d28a51145a1c1c1078635105a20c437d876504d6078c172820304123fe40ee91c48efb0d0452e84c10dca29d40d8897f070a023450b833b076a09041c683a514a228b4383829d041e489a2a4c285076a0e9451644c189820d0452e83850aca1b543358549145a1df41b5834114ba0ef41a08a5d062e0cec19a832f12fe28fc528869b053a1b74416882f0ee61c0c15f81710d711e3606190e08a93099452e44c1868229b4260882d0a9229d452e86e5070a454c528839b0d360eec1d28a2d0dba1df63208a6e8e8318d41354549898220b41a08a5d036215244bf47078ad643a22a4c3850482239452844c1811a285c047834114ba1e1438386e514ea29dc2a4860f098108e6107828504711c1e1a08a5d077a0cec4bf87070abe06c453a4707811a285c1a08a5d0e0e29d41a08a5d077a0cec0d8897e8e0f1cb41c286e5011e155c0cd83bd067625fc07e80ff147e1edc538434186821c1a397d0ff229910be2aa842e86830d045c644c1885a1054537447d882a10b21a0c08d0682285a1c7c46b09ea13221a0ca6f08ba29b453b82c3851a07963078137872a039631985730ef902360f283ab0e82079438381e508fa2e3423e81e514ee023418b83330672294422e8a3f14da155c14e838f02ae29bc34d84c30c6615cc20a882d105e20c4391877b0e0a1e4417b845101ca13042ee8136811b11f40f2808d14f22fb40db8a7506820e2c39782c3072a29dc22e80df14da029c5378415098618cc2b98b6e8e5f0c8c5f18a3e858729dc2af809d14da155c042839506e2385c1438a2d248229443c682c3147e1cbc07b8107031e145c538472f8716066c3978775057e0aec33581c70db2082c101861d25b91e363c5878d0eee1cb40cd80f7031e061c28a812514e61a7417c4e17872a0dc4890434188fa07941a081b714ea3c6c7ff8a3f05861e2c87f83451c2d3ffe191829d1ffe2942890c3af0f1643fc2614fff94ee49040c68a2d0b160a1c7ff4f1b86820d1423e81e514ee3c6c51f8323053a29440a28a730ade1a6436f88350e120ebc143924114593c6e1a0834508fa0794161878b21fe385e2618a7697db1c1c0f24ba183ee3a92046c1e50e0e2e840f2837308fa02341098a7125c2209c38482c3870e29dc5f182c3050e28b40ea927c97c70c7c5f18a5085870e541d742138a2e4482046c47d174215640f28373044628fc19191370cea208441187750f5e2fb423d821308ba29bc5368415085a109c0ca808d25920b0a5f6ca77147e19d419185590d8a29c431681071ff62d3c143829d145a49045284ba183ca11f45c6c1b714e923f62b78bec91bf19ac8914867872a1b7a261d14d14dd084e22e84c283cb11f453b847d11fa29d452e8383036225fc0da824114a215ac46f8a79171a0d5c1ac83a5145a0cec1de81e5173228fa0f2c39b0d361b7c41787030ef620b4434886706ee0a7418e8ba10df60bdc33b866f0426079412c87951c2e1c3c0004b8d88fa297447e8a75036225fc46f8a790ad60e0c1208a5107360ed418b8b8c84830e8c12048fd88fa29741c188fd14f21b942af8a770daa19ac78d8a5122a70e8c1dd4f1b974628b431a836b0d361b744178703077a0c5c35b4ba1863a1ada47ec47d14ba23f42ac837f07062e848a483b5145a0dac1d18a770c6a294434d86dd105a44143668607098602749634ba188fa297447e8ba112fe15641bf8383062e3c6c5288329147e03f433a916b104220943ba87030e660b0c35b86bd0336071c34c8509010a29cc53891f9049615e42ad846f06ce086410d845d20c13c6e23e831714ba2e844bf8f1b21bb0cd451f4f1b8ab22b8a47ec47d14ba23f40d6897f174329dc46fc5590706237c8a483b5145a0dac1ab83a30c6a294434d86dd105a44149709123226e29c43358b5d147d237e18b8331066e294451f869b0cea237c8b548039d5613223bcc77d0cae149c3bc8802973f0a7418e8b4e9297) (ReplayFast.packedGroup 6 0x1f5c660803d190a174c034804b1105174e0c8815702e6056c65f8c9d0606052a14cc85b06a60d941288755164e1c7432885d30fee306406b82990ea232ea14cc7550fee174c60c80d706a60d94128885b0e3a19445938ccd03fe32fc44287110eda0a62442c0d70042150c29d85330a82221403687b90096011c0be921d193a49dc664488581ae00842a1853b0a66150444280e700d231b402592eb243922160b9817d02ce32146648c9d007a49dc66084091989220e170921c9103179466647f78ba60d4c1b2825110b61d5438e8b270ca2073c3a487f50eda1fdc3eb819311020314639488190b600f40c980c5032a31aa3efcb8d01bd174e1a9836504a2216c3aa871d164e14cc29d85430a821f7c0108c4f181e16d48e687450c96174c628887d80921c622e9c5f90ca2313c2da8021239a1d3418987450376003c008835306c231742f281ff18aa21f462b83c10ba61bd432e85af0b7e319416c82b51575174e2e985d518ce316420192eb18b631240be80e690fb315462781bb001e00441a98361007a170462582d70b5e0acc32e8881154618fc37a47fb808e056c09c47f784be033414a471d964e334c2da8c630042073c3a4874d0e3a0c4c3cc87f7007a30ec64a85430a7614cc2a0819302da039c0628c7c8fef318c01085430a66111c69f8425155228641ee8c3b0a8614ec299854101ae10240488d571aea02bc9758c7c8eab216c01d875518c6065464a47558a66150c0c98191236a111c42d835306ca0944328803b032606448da802103b61d5411887f7184e035c3fd8ce10ea309742eb8049052a1d440f447fb832606448da8b4a8fef08c421285b30fae2aa455987f704ba1e641f08107190e07f464747558ca217e401d8193032246d40108c57181e312c2d9875510fe31423aac19304ba175c02481e90ea61d543ac917d0ff60c4c966864318b60314624844f01ce31640ad83ff1899216e1a9836504a2150c0c8835b0a66064c443887d037e071c8da88b1003e111c42d888304622cac6318c5104ee194412e8894910714cc2a1844706ca0d6c6308d85110609dc677825d011e2242441c1fd1ae1216e1a9836504a221f40c98191037e007c2cd81e106b6220c42d487d910e0d4c1b2825103220d6c0c98b8716fe2c9c442887d04ee070400f888916be318c328888c96bf10945d2488998c22d7c668487d964e06440c9887d173a22246c28cd104ba33bc0e08b5f003d222643e8193018a06440c98b9b0382007c1e48888974b0f2444686511a7d2e7643e819318c6097c0628c48964f2e745938c6096ff2e1c443835306ca09442a1819106b614cc0c984470792007c0e08277171a2e6c43e8b9d16fe31825cec22d046233425cdcb9b04be096c6784b9b8a8614ec299854118de097463e4b8d832603125c3c88706a60d94128854303220d6c29981931a1a314c6878cbd170e08cc22383c9003e070413b8cdd10fa09a45c4c0c518e12e1e65e82330322064c442842519fa0f2400f859d07d522c66298d0d0a8606442998193037e46d400f844719fa0f2c2128d01116210246104b7f98a23124627825b045e21f25b7c0570bba303c014840916c3064c062916d04ae031c9724883a1f2069444148878322064c443801f0b462d82443c5a50b561912442c19103262214443801e91132224443885b016631cc2128c4896c707a492f8c7a96c316a43224b5f879234ec2dd802d0796354c61b8409009647aa595c3c9165608c4443842519822d2e0fe8d369657313c43fc1fd18b921f60c8819310fe21f400f4b27845e313a592c0c722d91ede2b183890f6d2c660f683330411062e08a833903151cee2e385c509551b3e2b5854d0e4519fe16a8ae48c07087413d45378cfe1a142d743438b421654348423b8a7a14dc274423784760d0c11b44f7834e23ea17ac5510cf61b3c8ee82f4891717f420f42f588d613dc24541dd87421cea046c2f503ba02343014b0f86a20d340f78bf895cb17340f04ae183de080a13ec33303e6080a13cc27d06b209e256dc57116312b360f6831095830c8c18f8b4a954f10948244a79824a029c0cf49598b8607821c7c699071d023617a81dd011a256253ac69908d610542a787350dbd25660d28acd18162e9422e8b9d1736183c2ab808f082a10b488687b085eb077417a89589347157c4d14a6f874a09da4acc959171129b623b80f4945b0e1437283f48efb0e148bf4741870a152637283ba86d715dc1d0869f0e810bd61b581dd011a1df417a854893c70e0419b83b88a93278c5728a2d154e18d41d8882d105e4414381833b14da2b042a48ab104264b8456e4a6d9d5244dc5584a2d8742278c5728a01156219d4891881b0e5e2b6a4f1c6e51de10bd677882f50efa278c372882d220a244c52e8b2b050a28b252ec33b2411278e4f183310aee2f4c87b8b7e93c70bd490489e307610bd63be834d06a20e141c0833b077a0bd4489881b0e6e43fc52e858b0319297609283a10aee1b7c1d8819f0d3218bc31a80a704f62c940a290f7161d0ec61d0910e85eb2d8c1d0857707620a145958a5d0dc220b441788330f8e1dec8808a6d024a067c05382751de6078c5c3831d053a0bd2536c18d030e13c428b851501ee2f845f285530cf2441a1d8c3b114bb18cc5ed43b18aee0e843708831100e0ec432b860f17a9)))) (q (q (q (ReplayFast.packedGroup 6 0xf742f385eb007635f46758c8f0e5201b4655870d0532473c25b83f69163095c3b68292912b2064035489180d6223640c8c329113064c0c891b5255a22248e28c329113222420491c51a9d22268e28d36910f0d941ad8193018a467c17048858e1e01a2441c49f07cd2206047899c80a301d4066844f00a121fe2fd85c7087a189a42dc5e9232d1fde90381e887ef012c1fb47f3807604823dcc5fb23ed02f605e8d088f2f163c67e4305860a1a923b7c59f0c4d1d460c884d70299163e2e3843d07d50bbe025817d00dd02f605e82ef07bb06440c99274817b02f467e8c5306ca0d6c17785df0bca178c6878cdd04ee34046108057032610249738b8885df46f403540bd80d616f401f803d017a17d46448c2106ca0d6c0c985d10bbe17942f185e11a1e337413b8d011a2a01243948ca1053212dc101818324860b8c91e87590f4a0fe42278b88853306441ad8361029a05540c1830c817b00f46448c21004234140ba81530bca178c2f08cdd1a02345425d82ee80d7216c05e8d0d18a601ac67e82991a1200fc65e8d0d18a6073c3a683130e8a192c01e8c89184200841ee81531a0217942f0804b19ba345491e872900e60b8c6508cf90306490a1eed27725d6328463880c90ba50a666108d050532102c1ee44838e8e01a214ccc21007a32246828175007e32f43a881ce80d702f46298d0d10b601ac119829919790f762418d08853300ec14c406b8a66150c1e88447017a314c686842510b60d4c1b2825100d600ec6108c8907ba33e40b989930b1e076c559458f99120f442998541020e2b645748409095a144c684880b1a010f761008d0880d714cc2a183d1088e02f46298d0d084a216c010835306ca094465e8c2100820f74035811705a62ba436c876f1a250f766108cbd084a16cc0e7874d04161e641ee8409090746ac680406b884a16cc2418157030a05fc6828ca1081a011c06a806b07b9120e21285b3023a11ec1f0879b0dfe073a14cc195191102f605e8c37017a0d4c1b2825110b60a6469d8c6100421e5c668803b1ae234ec24184092356354a241cd3b0f2e3344649858f0e1e1c348be864b0fe6120c6a987b9032617743ea8b628907120c201807703fa080467780731a49120e6498d3b0a6615046b484ad256a120c0478adc8fe701243dcc1fd19dd163e06b858f0ba601b46b48caf009649dc6a9479781ae0a5c3a683131ae246ac6a9804b081201b214ccc61004200fc01e8b2719a230dc64980d70532163c6b48d710042174c65792771aa6012c94245d3808e056c034458f82ea1ee4073840b18f6354c9758d7085331c3c38691af239e47340e593070b1e16e41578d711a4a36242e98d69053249fc6a945d3893e0d0c0a942998096102c0ba87ed07ee26446c58333096e46b205ec0bd0532303c2e98425184e1dac61945d3853202f442d835306ca09446078797255a30ac61782310ba6150c29983d1080e111c56c479785320d4c1b28251181e08c42a185330f2e0f44212844714320d4c1ad81a7034a2bac56787d78b160eea3cbc85b0532303c2e9cc27007a065460a4299817a0a642e992ad18b1174e14c80bd10b6174c6248c5d0bbe1e5c204815318ad1e5e01080d118ba012c036870f0e1a46bc325879703fa31442ee92608f2f313c2da8b27239a313a2e9cb25009600845c6825704e631442ee81e916de1d6462b8313007a01a40b68c4a853302f442d80210ba61d54025829918ee2e3412b827319d617740f48b610ea610248d78d37039e00fc666429980960f0c06b802100ea0a6469b803f007a333464781bb039e1d143a686f3062603e4034429981ae102414c4755a55a353a3a8c74d06261ee22e9c7510b6a4b5c3a68313017a216c010819323561d548f5929f0096012463a85d319c91d563aa85df0f2e102420587d702a634ca3ebc5330bbe150c0a984471a8e162c22f47978a660d4c36c85b525ae1d343cc823100420d941288d5b0a8614cc0a984471a5e10941f0876f8ce62bba3b5c5df02a51d4605e823110b60d4c1b282510322064c3a891b50076076c10087550a66150c22383530a821b64259876b15662bbc574867b020e32623b5c4251a3a350c64582b71576182c55e475184620d4c1b282510a661d5436c8cd70ea2177c2a185330ed6054c223476b95de054c33a867300822acc08b8ae88eab16fc8e247518bbe10940a98cc08e23064c2e9c27301890a662128796817b0d941ad829904f6095c42d81930ba602f461d8711181d1c768d7876a8e23194411882950ed61fcc8d787d7039e309c01f8c188ba70d941ad829904ee09ec12b885b00421c4459385d30b6a47343a4876d0e3a0a543288d7518c617949758d57009647ac20481531a7d1c761b2835b164a09ea388c36506b60a6413b827b10b60d4c1288543032214cc0c991b5088e1c4405ec0c701791c4601d8193032246d412b80210e3a1d4432887110eaa08c414a876b0ede1fcc18987d700d2322c0ab815b02e6329c68e830324851d5662b84090ea91c46328806d0e221db414a823110fd1d466318d3f046210940ed81ed03f62acc561831d1a4d1c760c98191236a012c3aa87510e3a355a3aac71d18b11d463288231052a1dac3f987d71a5e1c762f882e08ba700842a1853b0a6615045938c4f19a6035c3288881052a1dac3b787f30626) (ReplayFast.packedGroup 6 0x1b323eecb251a761bcc021800916bd18465a58b251a761bcc00487dd0c212d7e03485d302ae05a4649871d1ad11f7622487dd0b9e0812065c0c70e3e032c6304b4b811a2c9469d86f30086016c031805f18f6354c61b8caf081635c46b4844924ca49646308c931b12008c064815b03fa4bc46684b2b8c9607a2592c08d186e1024014840d1aa635a4379805d18f6343406886f300c232bc00c80090b2233bc34980770fd3176c3f448838b96220a379c6f31ae1193632691cc8e3f00e421f92148de730dc8d58d53005a11243ef8d3a8b2306440c981c100c6007a05ac1bd0e3e192c0f481e7016a164409686f295df14541fe4ae995d229840d089d295d306bc0d2898295bb00240624ad9834e297a564c05b01892b0e0d08904957f15645b44aa582661a7c659481782c201aa38ec19124ad0a5638e82948a8705dc034413b805a150c609805b183a016460b8c330276080461282e9181e308440b8c3704620d4c1b2825106c20d6c1858923121e02ec5528ac9050e0ed455f413b805a30842a18c1300b6205c0218923186e303c1188ac300ba30ac60e85dd1832073c09d8744958730746108c3b111b19445544817986600b42a18c1300ba016c60e805918420d941ad85bd111a30ec13b825d22ba205a554c25d25061c6240bcc17183a30ac29d835b06c21504620831509de13141798b128a8700b42a18c2b00c2305c6108063183a096c1ad80a706ca09d45614543902e308456c825f18762aa461783c3181e01d42a181fd1865150e2f5802d00be305c6078c210086150c1b283530a660d841258c19045a2b7460a8ae9184a082c9328c27223e206461f82d9186e111c15a842515652ba60ff8c3295bb00ac11681bb01c21bcc3a29307186607fc6124ad9805a205c0f7802d102e017c60b8ac3814e248c06f819d11e92aa60538923005a037c554805f102f205c60e4aa989e20fc429d8541182e139c0ce84bd1205205e053802d03c60d6c1b282751842177460780751246010c40b844f018630ea491c92318a60354610492381b60364607491b8342237244ac9111123069447942f59a6e0bd46a748898b36167400f4809834206bc0d88a6685eb101c6b242b7834e22b214cc10105e90a5e63b825b19d503e61b2835b056d035e42b81a110e902f619c8202810f01b48f8871880d701249468718805b02f414c802d18ba35d4619806b010e465467580490e321d4c8d791a307ba00f401d8d37052e3332043c06b005a30cc05e8c5d01ae0a646ba836503220d4c1ad8193110e09ec63b825f010e46d41258ccd045a037c4854087817a00b4619806b0532221c62e8c771aea323c69b8087232a33aa043c3c100ea011401181bd25ce1c6420687531aca1bdc1ff80e1195501ae0168c33017a317414c806b06ca06441a9835b0326353c07c8277038220241e485c7236a10f400f824b007a021c4418d6510ff102c04648099a9e30cc69b87df881202323ebc19100760b3c0c2811881f300b461982991aea317405e87d7038203e469b840900a22e3463b40f9817a3174035836503220d4c0c983c90b8e46d421e801f049600f404388831aca102c02880c518ed021e6478ccd045a06ec02583c301ae008c1a983611af20b7c2dc82b925e24b5c55980f90e8a021c37947d7853200b46ba85d51866012c05e8c5d01ae008c0c8819319d609740f48759062601b42048d37236a0812016c06b06ca0d4c2de802d049617d40eb83dc856f09dc5c640cd804600a462b402d80d602f4066802d01b60a6403585bd06ca0d6c15b92dd04ed19c656981a7142917de1a9835b07690ade14c806b019a00b42de80bd056e1f7c5c6835306b617dc49186710bc617d2338c35306b61c443eb8464856f2e3405e80df056e19c4488828512a919c6140828712350ade48582b7125917de5cd81ff076916ae8c58624856f0a3449040cd8b7a10f4313859f02a500b614c8c3b181e02f41b2835b005a307413b85d7171a304c03a80cd009e205c22791ab185500b605e829900d616f4607887f0c5218942fb8193032216ac2d4801f056e309c0168193032201ac2de86250b5616a400f85a703fa01046228809022e1a32016c421005a2e340fe8c13183201d4066822d0b764b5c048d1c301210ade6138c3b06ca0d6c15b8671182609ec12f88888ce310849758c2b0baa07fc0fe8c25187e16dc01683c106a60d8460c82d9037608b415a92d7157a1d143a686f50f3219c41f04889987e0d4c1b081fd03fe306461282d9045a0ad455142b7984e30fc2db8c3b06ca0d4c1ad853306c2150460e827704ba2e34609804f111200ec1008c1509660b6c15b8c249113307460c92d70c9a1c6243fcc2710fe08046128c450da230fc8de85e10d5e310215bc485056e2c2243fcc3b237a30642e885e50bc63074615825d00ae0a5c32681e88533225414c47118e22102c2048d328e2334bc2068d4a853301ac14c887f017a31746198d370046035c4448ccd052e16ec3a683130eaa47ac94f804918ee1c44675475588121d52444cc330b9222248cb85d10bd217ac7ea8ceb00da1c345b088908cff00ec33f48918c961f5463b429980d602f41b283530496224444a8c5d0bf61724444829901ae008c8b08d650bf635f44c892031a9d264602591e50fd90a6606b8023255a353c02591970ba2)) (q (ReplayFast.packedGroup 6 0x16aa138c2a706d109b6138834704d9315e89b915111f931562e1824e983b307489b4c538b2a1a32628c559189f1c048f14c4d8b7e1a32625c39522993126004811a81cb0e6c0724c4584f609dc02d921297bb0e2434385630db1045e1f28117230d27862b084470a7a12ca284c9e10a1e14245ee49e193fe14144f04c418702482261fc61317e930ee02f8278986f45345444c2b8b921892613c1f104f1309634f86e298431b0c8f44c1d903615cc8cc415188de054260cc5612365305e33190fb0d15305675584c6982711dc2a24c0f85ae173416d43b987720b623bfc5c922d11dde02c814a872f20b45f24263872e43fc3bb82630efd302e2f2919284df0e7c31a826e89931a7423584f5026613225fcc5ef0d491de6144839f0c6a1de25f9c6ef22fd2fb62b98f18937b02144de4ba182822e82299c6bf070e2d2c126853305a21b625f4d0ff17cb0e5c88e43b986ae0ee25f1c63317711cbe1cd872e97c3057c6ee426185ca09825edc35f04952f5e07b82d697ab17843524bd1873e23f25d2c64117fd09861cb82eb04c24b0a131c2630db92e7608a82dc97330e245cc4b9b824a061a5c6c57317e52e2601c84ac86930f4c21541c5838a2da2131c34904c60bda1c9c68b05b50e461c8839314692e1e2fd824c96ff00d408d4b6186be0d441b28b6091af0d7c1a882d891a7234c46b85ae96df18345754b69854a007a5b1ce8704ed2d868a192bd06d12d2e1c38b4a96bf077c1274b4b849a0b16162836896570b3c127481f8c16207a593c21d0ccd2c9610b824c816f14f405b423586fe08d2551c39b1abd1f9e2b287e685df102c1774991881626422dcc39f25b516462dc859085330de414c49a3870e2f5a491c04f24c110661e284188fb715dc3ed475587361d52444c05725451d460308750825f16f40974693881a49aa321c3cb0d250b2622786510baa097c2fc864281d70b2407546498b961922413c3851345204e01f92048fcf1afc21e843123da45fa3eed1b1088a092a3edc3a10dbd1f5e1c481150d0e0b6a3cbc1ed1d491d562b7916e8e3f0d641a6824c8e230a1c8e84667874e3bca1a2c35f069e075412642fd80b648c2091c62102450bee17e834505f503ae07586668c9300f495d4611806616ec1ef40e38322064c07145d38b8a49322c8c2b903a10f7600491a2827701640624051834a2eba000c051000230ca07cc0570ba5033602b87e680a3032c2de92dd019616f48e280011842014400480430002032c0c9813b187630742228719184e1d4c22191af014a088c1238c19010f00cc2dd91cc80a3032c2c880cb0b7a0f742fa40018196000438f80cb000220640658649011a021c06680f90eaa1e5c12e805081f33394204858f19c103362c7871080a3032c324808d010e1e5c3aa80010322163c02880f9019a102467280490e3201ac3a98157235e05b40bb8c8d1a3e1f6c08c82011ab60abc66285b703a103e60638610819b33841b2835b04ee01ac3eb80f900b203323ebcd2f18e6113c0d08a2e8f2f355c204858f1a7d03366708d3f102e329a028c0270052064c2c780cd00a2330200bc019002d1d560658649010e340404684090f2d021e000808701951c7e2f291bc8c93032c2c880008ba717744094591801200b42de8443237a167c313809908861182260c00923550a5e08380ff11c1021e2f191bc8003023400080cb088a34240c98d370812353c1e58443010e16440528139848e0812043c40d1aca10246a7802906ca0d6c0048035010e1d546478d75110e31dc13d8045052e01a4035870d19d61c9c2f891832302088425b82e3027232aa14bc15702b61d4465540e3837e00dc00f4087818e03448b68c7680a3091c22180a4800300b4028805b01c6032c00085d3005a010c4918d0918ba33ac6ba8023010d038e00080cb0ba6014406585fb005a016402d80010086248c6a78c5d19d632ac01185dd0e2601b46be870d01c61302028c0011a9e00b402180091246032c6848c5d18ee008c14b806d0e1a192c0288cab00be33ac2ee87d480a3342463b8c5d005a000409280650196002414b80511aea17ac8cb80ca8ba700b40048d4f052f10242c78d36800300b4031820506b600b402e836500c609d403080431246032c10486491a120a5c63b80010e1a192c67592df1ae90a5e065878718ee033462e8cab19d60a5c69b8075081a02d46b2870d0fae174c647400180024a7c38f4787887a46c2324c5fb0bd2192238ec03d0e391c7e0b08c4c8c23184449142b7834a0ada379c865036e21d2308c44324290d863208b8a84cf068447f4253a432472a0ccc191032622220cbc4070119038e12b8b2a81971bcc0048b251a7602340658c7b00ba01646a98c37195e102c6b88d6908921704932925918c20fb46498d8901c6008c23d80e102b63344084c5b905720422065cb4b19de02345928d3b0de600241b2835306b60d8405380cb195e018461b8d53081635c46b4844924ca49646498d8901c6334412982df0572343413a825b164e2a8a071d26508920d941a983610402094416d920481972c9469d86f30012032c61b80270046334497f8c6081972c9469d80cb169633bc0de8b251a761bcc02183530a66184438f8c6100ea067441c8197032a066464991e70db2242461b87dd0e1e1c3437b80b501c6099c1308787104e) (ReplayFast.packedGroup 6 0x5765898055037e30d42e18c67185a057481882f082bb307c2ee805718460d9c1ae83630bc2177c1868c4304ee30f403982eb04ba1d6458b815d0f4a12dc31983f885e3319c6168c1f0d861b042d782f118860d2c61484d90d450d2e2ee80570d821a8c1a586a485e3308c60f86c306ba0d8c34a830d111e0bc2633c6c30d820f2c6334b85893e1abc6ae4b298bc60822589c8b31a5903e612e80f9113318cc594488f86ce0d74317825d04ee1a6c44746458d5e1ac46bd8d67093e1a2a178c645187901561b1835d061614e429f820917aa22642e885df0bc613bc02a88b31b350156178836706ba09dc1b1830b194a0d8402a8c3116264a9464f4b1385d61c4c5c2815d0c6a32c21b0c36706ba09dc6818ce71ab20bac12e815c80ab0d9c1ae827700aa327c67982ed098a0d840ae405580e60bac3ac87a500aa32c40ae825d1945057634c8b1280ab0bac2628055172a05743588633192e49946b64ca586ce0d7413b8363061633ec66f8ca51a4234a417984c5215d30c64598d63113735242048c46913306fc1b1835d061608242e18bd50d861b0481885af0a7214fc1e584ef06c60d7418588991862226c6218d610812351244dc89b05d60bcc6524c31983e339c2048ce291371a6444d48b386aa0d7435f83b50dd1226629c853f079613bc1b1835d06162264459869f1a5633d41748cb4985330a46188d4d081234d2614d0dd1852102c69850dd880e10346164bd58d822f52251c4a30d1542be12e8b1292a713dc6508905034a254a406cceb101a41de0d081af14cd413634f8f1a8d8f19ac30386c6a087165435150318d861b040df83c90b9e16ba07cc25d01f13ffe6a88d39081230d26c5c3851b153fee11791cc9b83156c6e04e7f845e39fa268c58509a13fde2e58d888b67177c2f5820480ab015426283f887bf00a42d983de83a716ec0e94fdf9fbe3fdc72844e189c208a27fbd075081a42827efcfdf1cba10248404fdf880e102c7224fd580464a5a036c04900d93c6e2ee92009c2f00cc70b4f198baa1bd2779d041081238ba755c63313f53a9670c84071c353a7e71584071c5914c629e853109552fc657c861317e13a562bc8b82910322044f74e898ac212aa0e9c1d307c1312600a8c489d0f02741274e85806618c470bd17507c10ee61c083b89b8312ac29a858c9b171b9436a4d898ab61444884473b8e76188c361929298db0a746364d85866e1f0a5aec2a3065a2d726bec38304810ebe14683ae8d07178c1fe461786461d7a302c6170c09186e30d86830db135e62bd8d718dde048a6b4c20f244e16e26afc3a1033d13262b884c8910f13b444342ef804e0bba660c399198104f6199813c971b0e7c5c64591805e16426adc3650002181c1a9825093bb15dc74a40b58abe2772026c04d0169108e1cd842290230e6c40842ab83220aaa424c1a7036221226abc1b112f5334e16c91e705ad33466688ec51dd609747664cd199a633447e14d4f8af6353a6a9c01300120292152c10b0549353e15b81b710c9352e1d483689a8f01848c24d438be216ba69fd0050812404a69dd04308124132699cd131ca534be29e8531095d349e1c486d89a4b0d5c1a682d89a3f03b408d4d1d88e605523b4c25d0ed1344e83b8409212d0a9623b82a485bb46c41f386f90b960b72686c5bf0b860b62680c12509cd1da62eb876899f317041f64cf187460e948c04cef834e15ec91081b111b514de1c485370db11cc604d801e854b0a94968449b89361cc256cc1b715b133ae0d381b7036225f2672c5c707cd338615282de859700b42a242c585960b1266ec3450672268a66bc5a108f113de0da81b709ed2da68a18b6906d1334e12f825b1fbd33461349022999b16842ca868a817b075405e4cc99d0a08cc7c34c0f85b6198c1c9cc0f072526f61bb872d0ee61bec0cd89bd0575331600a8009024133062b88133033d1d7e1ca878f11f908e611c875f0b7132fe51081a1133532f6307808f046d32ee2dc9151103d1b368a886cc987f19ac61f4c87853a321a659c5bd22d1324e2e6868c98ef324c63b8b72992719d46494caf865e0cd41564cab8b9207820edc33903b6080a653c56322fd32261bb8553215d2fae6448bea98bb031c232413d827a3172650c1b30346299a279c5730c6613ca64ed09f0d75326619883bc8b5704cc2d54c958d32255a612c39b1849324e3398b6a991f0a6c7524c8d84d23f1a18ccb0b06322c52645c3730d9932261bc826281eb11dc07a83630a89321e10783750df530fe07b82be97ef45a42fd921e96df2dbc5fb8b010c1e30325b7cc3f0c162dba61fcc3f15fd048e1c58122813f075c04f4c8587160da263ec24b0bf617243114c7ba11a11f263bc679180d027e04f824a98eb19a423b82ac969b31d45a68b5698eb0c8c18e8b7a857b0a7415e4b4f83da0e9c8af42ab8d820aac1b4467b8036003405041018cf615440808b4e98e71b9c5d14c71874640c2612c56f1849098e14e8262974b2e945a18c6f8c662cd25d2c635174931b609585aa84c71a6c1314c61a07a458c81c467787863182337c66f0cee164a635c1070cf20afa633c5e30b5d31962358488969b0c7c5a64c638cc60d0c3524c6180ae47d44444c5d854e1e5a62dc47308e20ab21a3cffb068e3fda62cc27706a20ed22d5c39b0d3e48943aa43478b8a))) (q (q (ReplayFast.packedGroup 6 0x4b1a008c5ad0b36168c2d488d305620c5c1e58893017a225c1bb839300220f24197889d053a0afc5f4877080230074008920e87930f241e7866b0cea19e446c88c711990ac62d6859b0b4616a446982b10fde23641c283cb112602f444b8393003a00443238635079a0a2441f8b13117a155c2b3885702320c9478a45678796224c1cf80bd112e0e4c1208875113a0ec414e831d137a20b21e6c635112e0e4c00e80111e1a3fe408c831d1afa2272158c7ef11b21afc1e58893017a225c1bb83930b52168c2cd801d00220f342d683cf1116078446982850c8e0e7c31a8f0d1ff2343c7c581210562158c6b485670a891fbe05e88970ab20f2c449916b103643fc3f743cb919e02f444e83a50b4616b4352869b07960cec06b43cb876a0e141e548cf874a0cbc31540bd87020cd4904929111260cd42d485a30b3600642d68ea92326233c46c80d7017a080c44581c711a608d610782850469233e754889d07020cd41da835906ae224c2d485a30b3616b45cc88d30c8e1a9444586350d360a1481b43938726035a390c3290e410e4e1c982b6918f158c25948b58d32453c3ed43cb91b2166c2d688970d1a19d418e9068872730a41c988bd0b5a166c2d185a911a60f2c4668107112e280444986470c6a166c2d183c9116a17d41e99084879716b42cd85a313460f2c4634393872623642d6859b0b46268c1e58c9f112e041c46688c78a2622d42fa88cf0d461a6446390a6993f2c4c44585ad0b36168c2d488d31402224c14285a30b360f2c1e488b50bea193a589c3cd0792188404e9172872703dc3628b13193e23340838897066e0e0436285ad07260d5c1da4c9f8b3616b41e483cf0ac212cc6c2868c96271b142cd85a30b520f2c1e48623162617d445a90a32106102472f49a3955222d21a2c3451345325e64b91310b46166c2fa8d80992f0f2c6b183c911360232649c6a3139d324687f914a98f346ec2be4c5f853a16aa621c57909cd30c6554808c985321d40d1883e980340547c282331d052f661d291e0909316d47fd47ff845e021a05fc273017d17562ea87fe81af212406b4b85845a3a72561d00308124042554c3c907962b0c5548b779a26102c206906c96a3101c71d4b179bce101c6f248a787e6229a0e9c03303a5231e1f988c6962716a42d1859b0b5a234c45e860b11b12b0e2d1859b158617d47294ac38b36168c1e58b13080e2b0a589c59b0b460f242fa8e3a958717d47244ac18b02161c2a247ff80ae09743ff87189553168c2cd85f493830a8c1c392e291db15646008abe911f201c32947ef971a231a3eac38107751e7624283e08f0f06945d8476f8bf617fc13d47138b2a1dba379c0c900d101be023802702ce01ba355c2af0d1919de33b868b81b6034c6dd46779d9a033c70e464f9a7e387a322c4ad1cd612ba315c3bd076a17be1c286e6856f0adc37945e78abe362a2e8cd591b2212ec6b645cf9a06345c25d8d0687ef012444643df897633d2182c6c10bde0c121edc6410c6a2f621b0c58b06c10ede024865101b62aa21b0c6bf0dcd06069108cef158623b202ac1bd0ced0096012924b00aa00940fe8d5082e71b0c36083cb1a85015602a802503f622cc623405587e200940fd81fd06aa0d8c0b9840b1ffe4bcc6b3849f09420b6c02a4173804a07f436186c102e617442ec85d51afe35dc35281ed0c9d05ce01281fd03f6348c02581730b9a173c6bd8d390d5e1acc0148d7f1ace057425b84d907ee1e746564173804a07f40fd8d2300960fc436085390a7e060469c802902e635ec3578d7f02ba12dc1fb87a70e2a01bc3f784d902ce32b20b9c029004a07f40fd8d230d861b0435f8c930d16075416a847b192205cc037870f22fa0f7c1ed8d73084218aa0c0c02503fa07ec69186c10d7e40c42f786451afd0576360929480db1b042f684d50d450156409803f06ce0d540c0402580aa08040df8d0b186a33b40ae83b700da0f2401f90310ba217a42f38d511afe1c4c65683610eb21f5463c80250d550d86024836080db01541008c351a7200a41db815d19da342c3558759062601b2355c0490d861aac6bf85db03d207ac12b864f0bd2354482687a70e2a01b2355c6c30d82179c895864f05c6095c0f343b782ba01541008c3519da01246858d770e321d6418983b71a7200a403643b799da01246858d770e321d641b0c3131faa43ac62f402580b2008c0128c5f0d5632420aec055040230d46768d0b06ce0d740ae8d391ffe10346b3836104ee35dc12e8ced06ba0d8c1ff8643195a0c546bf82f3162218cc58b43618d860d9c1ae85e9069713b48e4415d80aa080461a85cf25e605746a8840b1ace12842258c91032a317a0aed03100aa08046768c351a1605742f488131aee0b3c06d8c91004a05b40354181a1d6163c128406d81b601b20aec5cf02ba112c62f415d86ce0d54042878704a10156104815d162601541aa853906ba0d8c29f81bf0b86319c17885e10bbe0c341a589c109ca22cc1db8361111e1b041aa86bf06c6144c0c08392938322cc4e08b81139f1a646cd49c18d36366a447d1d513820c7c4e7436195822ddc18e8b5086970d8c1ae830d037e170c63385390a7e30c4979834b1ac20d845c284e48697102c459803f06ce0d541b18d6f24ca127c2c7844905b6094440942f18b8617d20eec57703b9) (ReplayFast.packedGroup 6 0xd4008436380ba4692011c04500461bca12ac57904a90d862e586d8869717f403e841e80230044885430f802214da0e2c01103890c360088b68861700445b0430780224632182c01109710bbe008921085bf00448fb427f80221b5a110c0110b5d007e008801e83970f0c78c415da346167c20f4017802e0574559860b15750576309860d16c9005e5b38abd0c1e2dd2007c00f1166005c0078c351a16072c1828d7f249635440ae8025199e009c06d899083970094102415d86c2359a07cc1a111dd006600c8cbe80df162c28d406d8cf2074200bc1ff001e0094361836706aa0d7400b85e300de0d8497581530bea09fc2de824d01f2072c046815d081a35b46658ce91ad619dc024806c82bb00946718cc31a82057469e41cb804a307c60d8c3d1872057612e8651045e2aba07ccd0719fe308c039c40d011901be2f1834a80db08bc4464017801e0d84361920d001e005c03786bf0a720d541b386c3004a01b4039835d04ee14fc27283170dd203e40b9832f066a0cec0ae4073804a0d9c1aa824d0a7e14e42728d11187a35b42e8807308162b7a0b9c1730c8218cc5a04173966618d45fe415d8b9e0fcc0ae825d07be33a20aec9a7162231b458340f987b622645904073804a33541178d8680df005c6738d610bb6009466386c306ce0d5435f8c2d1a06009c024806d1aaa16d411791cd0e8a192c0f4871904ae49bc6ac406d8b7a189431184430495005e29c853f17aa01b4183836109cd003e6c1800f1ac601bc29c853f00e60c145ea806d19ee0c1c2ee801709cd01ce6c1800f1ac601bc29c853f1b36176403981ff09ca33dc00bc00f1ac6015c00b8d83004a336c623889b1a36009c2e092650896326c634822d01f21d1432581e90e32095c0618d9481f3009466d86c10d7e16440e586ab1b3101ce6cd80171b06003c6b1806f00e632e407c8d6f03fe33dc623889b0e524a6c64d40f98816311a039c073002e360c0078d6300de009466d836706aa0d8c623889b1a36102c2e08d6f03064a0494d844b1b32326c16f8c6904960ae41168ab680e7360c25b89cf00db1b042f086a2802f005c25b806d19ee05744e7406d9b06005c0368d950bbe12dc3608c9280db18bc0f1800f1ac60d9c1ae8d1b04ee03e200bcd83001e358c03780171b2a01b43d3875b03fe33dc02b87191a3501b678d81ff19ed005e6c1800f1ac601bc2ef86c303fe33dc2ee80571e361e9c3ad87f6801f00440368d9b00de1b0c360835d06c601cc6b781731b06178c93b85c124ca32e40ff80170b5e326c67b83151016003c62382f307da056c289884a82e7360c0128cdb1a9200cc0398d6f0bc649dc65c8c4725d646f46408d8d1a361ffc066c74d06260584073407380da366c29c835d06c614fc27880731a92033465c84e9097e48ec67b831505e62e042068c46819b4bb46c1407380e6178c6c140739b061b0c36085c1002e468a036c08d1b0601b46b785ed255e1b0c3608017188e17042068d4880df01bc6968d8317aa366c35786b11b32128c6b7406f9b0601cc0e080cd1ac605cc2f8806f1a5a009466d8c47004e0d741b185bf0b8236646a486310e9a1e643498d6f0806088418740cd802201cc0e08d2d004a336c36183670d820d541b18d830bca16bc2df85c10b7a34346cc889b1b1a346c12682b5045e2ac2039c2e31a5a009466d8c47004e0d741b18cf7061a0c2c2028d63247a1d4c3ac91af062618c41778d991ade13643d2406f9a5a009466d8c47004e0d741b1806f05c601cc0668cf7061605240308d63247a1d4c8d786311b321e9692e8d82819b07cc037407386ba0d8c186805f061d01be69686c30d8214e429f806f00c6017c6b18cb900e6366c27782ed098a2e040fa889b002e17046c140738d822fe2037c06f1b362f546c1406f99ee010c696802519b6311c01386c300e61d4c3ac91af0f4a18c46cc806f00b201846408d630fda03346ca920d040d01be696802519b6311c0138cf7008601cc3a991af0c6236643ac87a5062632e4037816700d21fb46b1805d1902034468d47ed988e1fb444d92591add128e01286c106aa1afc1b185bf0946313241fc46f0a2212aa3fec01104a2093403c919c8f2f085c33383a706d21e5c00080590c0e038c12640d781ae19c40d28a208e63004404a87308f733bf46e781591bc50f3600885c90f71038e00880e300590bfe00687fc856f063c17f818880a32b640288a7e81af069c0db8a148033069c0d88974802320fc15b80d70032228455484f1117a004428a8517115622a42b7869908d621943ed882f22f20f3426348bd8032353a456c7c90f69229e2b186f08b7331e42dc489d85120e7c58645a38746168a44bc56b0b71224e7698c8d2071222e1d2915e90eb0e0c52e485798f2239200cc01901af20fc06b47258c66148a2d1c3290e49166e1cf8d688033006442b8ef080330cec2d1859b00320e1452e8241232617d410448578dce20fe618858b18621614618857f192d1fbe0ca8f2c8e43454421744a389460b5a366c3810e41195e0f0820a8b5b0df42d4c6cd07610fd628a83f50d4d159e1478656867f0cfc40f4525804a0d9c1aa824c879f0dcc40f43cd9156229c45043cb87e611421e4c57d0a4a1f8a008c2b7002222b215bc3ab056d0e4e2a9867922590ac608c84b2817b34ec718401d9656)) (q (ReplayFast.packedGroup 6 0x23aa2a3c96d0ab20dfc2a386cf12720e047549145066e25141ab890323c620b488292e10d962c8c4b046cf920644dc40d90ff0e6e31441d889450c5e0e8c1208331069e0d444ee896b014e294413d89288a8f23ac0d08902878f0f1c4b445219c16454447243c7834e240a1e2c00d08f10f0e2e583e6823f047c0d881b7034e15341e383c510c6211c2b586cf0eba20b441288e510c20f0c43d837f226e448c705885f0cd621bc1c08b5c8787047c0d381b1108e06dc43183c7078a1b3c41688e510c20cc41c2920910ba225c43c43c18652310208fc11f10e60e8408f88d51366231208fc735078e0f0c08f856f0d320f0444f84fb098e45e441788af229622921e0c11f0a8e14841e045478ade0f1c1e285590a8d148608f86990ade0f1c1e185e70cd6023427d84c70f9a203c35a43c1823e0f0c45b887b09f614841e0411f823e21c408f88c3128623422a3c3c10e4613ec4168adb10d10f061e383c3078a15bc455411f823e145427883c10f02151c07f88368f03047c28a85110f010f0608f85150a220f043c0c853034221ba1e0c7810aae047c27883c1078e12243e285470f96268c43d4837934621622a3c5470f011f2e3c08557078e210a3c0c7cb023e14543c08837034220e2422c6e502451e0608f85150a2213c41e083c7078a117445d88510aa603fc24487c50f0222e2421c3c5139d151e2a78547023e13c41e083c7078a209c2f386070cd6109a3e5c11f0a221f2c28a89908f97047c27889a310861f2c3d6811f0a2a13c40d683c10786103c42748438aa6151c08f851509e20f041e38489090e03fc33585e710b120ee38088830da5151e39a8863023e145439a81a11099047e41d8579023e151c0d1886b01160f041e383c5119a236241dc735107622bc41d8215108520ee2bc811f0e6a20ec452811f0af2232441ec55f0dca163241dc83d0a8f151c41d858c907b18cc2b983c3078a22cc3df845090771cd441d86e50aae228a41dc5590aae230208fc5790e6a15742c6845d11da047c0d1883d107615d43728845119e2f4a08fc735078e0f1443186e510da21ec2b9811f119523b622e8843034621e239ac8ed0e6a29b23c0c5730f0123b64768735036620f2432c57910c922fe183801f07ca12b239ac73508ba22fc47688b8955f003c2a248ed8ae60f0c1e288ec95530ff48d2859500120faa53fc3eb0fed29b60d98842919b15dc46647358e6a069443c49cf8aee1e02456c3e719ca172c3694735834a1cd2213c427115a121a39ac557072a21b41e383c50ae61cd24dec699182a23f24d9d14d0f82232a4d1c55907820f1c970867323bd26460d68852919b15cc43648cb8ae60f0c1e2863308a1047e2ac811e91930f041e288cb1172233446449438aee0f0c1e2894291db23b4625494397a623b6319894291b3494421448d38c0e45c2467c82d0ab222ca39ac7352299233630588ec8a43233429048ab8e4622aa466d179105e2b6a455c7cf1155231e17984b8847b08f416248bda10e102485448b3878a0f1c39145218a42147c455c699098d200632c8801076122a618f8321063a26ca3cfc55f0db1184602b840724b61e7c3084701887a33921d7c36f075d152e2a5870111c9223e447882283ef312c3198f2a83cf096c02781e6837f06fc0fb4271837e09c21edc1bf07b51ff60df87fc8e6306fc3984011837e0042450c1bf18cd0c3e0df830e860f06fc1834305837e0c1213fc1bf04fd08860df8220803f06fc00f405380a649a2070c19d131100be01780e08793152c28585690791226e1cf911a91330e243484887816609be107826e80eb01d40154877a4da2b6a432c46f0a2213a20ecc1d91649212e2b286d883bf1a6447e84ff193907160ef81c4907f492c1044295854e29b2084c849045e0a52070c0e10211146e03e8435237110ee2b185bf0b7a1b4a154c3eb07da10ec218848f0a8909c60c883051ab507de1d3821704ea07dc35f838b05520c140c8827085530e2c35f83a7042e356c154851a89470094251464d8a2619321c9c10707251e76018879c9017102c5a840b78a6a02da12ac51104a91fde2ad883e8c37159430d46f38aee357a185c359061510e602e8886869710e41a5426184d2098205ac3850169108e2b78422816f150405b42c5804a0b122d2c1b519410c2e1b3830a8b3b0e2c310887683831bcc77d825b1fe1024635f8c84805700ac04891cc837f16942ce81c1037e17d410247eda2ce0ec23d3c2e51fdd1e96374834082030a7408043df9cba3db40ad8f2285db1e9417683df1e890bb617982ed1f791e967fe82ed1e990dae32080b306d51bce317889304be097476446d7853a166a0b7c16f1b9105ee36b817102f205ec6e746d78dae38bc0b78dd48daf05dc0b68f128d831b0436b816102da3bfa36bc6c11baa05646f446c182e205e40b28dc88d5f05e40bd8e9e8d5715d420a92628d27075c101464d8d0e4b4a30bc69b128d17662ec90550d5a417a2ecc6af0d624322050c013001202822e8c133063a1a741cc91268b9f04546c445af85460cb416d45438ada0fcc22c453786da185a140c28123a10f3610b83cc8a37085c8c483cd84ea45041e6824a89cf0e2436a44b9804e012432681ea894708fc122836888070114067854285db0bb41748fc487bf3d341758f38817f016c05f43db80f2) (q (ReplayFast.packedGroup 6 0x18cc1ca8bed014e06fc4eb831f03ee181c3cf866b15452b665748b8d1062201c87a49ed834a25da4ebc1a512f5263e4ba808f08fa260a0f2c1e513a21ec60d2898083cb0794231c46313151e0e2a784150f0507960f2898f0c1e274c319897d0f230e84795914c83cb06944ba828d03c91c7e0d2898c8d8f18d4251c415160d07964c5897d12ea07944c14463834a275a22bc1d5066a43e438f86c71a490f2e07b92b085f715b420a83ca858b488c56f429b90220a743c840e188c620343d88383141627b457083a5042e452418b855713ee10540708a0d0c160dfc5b680011042208c3ba87af08fa02140ca9171058a092c4dd81c70536128a070d149062e282c2b9863315b220bc418877b0e0a115c0538bd9037e078c4e5869b01c20bea570c9ed13ee10545704b0781662fb2570ca0b135627dc1cf863717da02cc4c44adf8d360c7444e829d165d1ec650589ed1336183c2ab808f13ee11f43d890ff15b32f4c4c447678aea1d9a565c699133126a634c89a8957b156c257478b957a0ff2131c2630f1522761bb88108ef313d463242658dca099228fc89d0a3e1de2562c38b0c3a16fc36c4abd86c62a5a550c40d21092a5e2f4924b04f129b62bb8aa291d718d447549df93a62f4c8a88b6c8d3f3aac507412b8eaa04ac34f407b80f6277a52bc12b025223e24eecbf11811200e0ea8bd68d3f1a7c40148cb8c1e2f3a2fdc8a513ba107a2e4d1490706085c2e491711196188c0fd85fb111528be5118613154124e6319893893bf0e9c8fe407180e2189c4eec21f04ed273e05c80bb003d0a6e14d82ba9273029c49c49bf8362069c4bb4767850a083c1ce84150c6e1d9a4d9c9f913f60dfc65d46e18ad21b8236dc56b18f21b6a4d8c39f190d26be0d8898292ff2074514450d8a1614344bf49a38c16183c4cf49918c16183c512496d8c16183c565496b873e25da4b4c633145d2586286850b0a06277a468c03d11a1218e237886281eb064407a4887850a221a4a5c387129509be142826e8f3b16f48ae4667842e199a2dbc5b70f3902de29f80b6858b452410b83a51ab60e0c16246fd8a4a2d2a1ecc60b19150f5e1ec83d70df9086e10c821b083d256e8828b6c92a326bc5b689ac928b03fc5aa49438c0e194a140c36f050124d618291328dc30e7c3208c790dc1231e34d89be8fbb257431a89248c3f18d45dd43cda2b2229497b83cc8bd7178c27242aba3621f74126409f8bb6231a04bc383042e027c30f83a5245a2f6404b85eb03f60aac49a82209127070444949398ad22d1a49bc2ef04950fe62ee83f8926b086c5c349338676082204bcbd903de025a494c0592321240e33c8a9491db0c1c0c742c5858a092a475c633134d23a62de8c5491af166487d48d580360462468d1bf23ce1b6214ad24b11a1051e0a3829491a32ca4178c20905e2080a3d0c2090f42080a466c0a9119922e645c9024919f165495c48718a8221c2466c0ab16711d3e0c8874e91973fac12748c9815a2a12462c0a9015a260a2e4c2510b92092a438c53f18ea0da2326c5630c991a263448870918711bc27280610f4523062f184ea917b0b8427748bba5e6093a45ccf0b090a400a431c38b0a5e11d436a886322fd22de0c88c1290df00f40c4409790de025c00f4297852e23a407e8936916719d449a48af815202ac59848ab8bb616ec46348a98b9a0812452c601114701fc20f4327864e22a4451432791520c9a0a4c149028e007a193c327064626c2451c9bf064a2d2244fd23f16b619cc5aa487b91ae092a43cc52f25a921be437801e90e722f4732487187c63a22437c2ef248921b692584ed22bd21ae00d847720c121a619c81d515c121760a1885c90c71874348485f883e169c2cf86a484b3069c12c42ed828624ca12cc57b12a606041c18a5d0af606044a9833b036a15ec4a9818110be242412c88f721f23bc41ab83591731096648388f5112e20bc3bd8635073e15ac1bb8d7d11f21a6c408829d063a0be417b812503c6096417684d389a63fe242fc57b12a606041c1824111f22394416910525c2217c8918901066e21868a2866b12b5217e47b854b11f1217609f801e863719e4472869b063a4362080c31b0201164e37f859290b3142c2be4857870a0902367c289101e1b94367485383aa44cc12786d111ad21461a58544909f281c31989f4909b141433c86bc908f187430c82208e6b18dc5a34289878e1cd414481a315320a3c50f48438d362de23e2c3a70e0d0a263e2880f0706297439a83c703460a2241bc69b172920762b58856851328cc1448a988e6b1cd41e381a315351cd61e38735106e068c50f881d150d20e62ae8583155d1cd6407873510ea1f1239ac3c70182030c39a81731d9d20de0d18a98901f0f1c0d9880e8f1f0c7c3c79134901f0f1c0d18a648f070f4c21445af870e16ba367c3c70d9e068c54b46fd8dfa1e0a3e6c69b15891cd639a8a33015a2a1a337cc4b150d0f161e283ec823f047c3374007823e001a3c1c11f0f051e5608f87948b27047c2c946f5823e1bd237ec11f0df91bde08f86f68f971a6c5c547c5878e1cdc3c0c1a3130d1cde0d683c6867f182c2aa847d0f621ebc87f8823067e453239ac0a901562cca385c637015a1c2a367c1b5078d151e34d8a56878f0f1c4a881a512050f1e1e385470dca0ef448181a10676) (ReplayFast.packedGroup 6 0x83c342462786ea26244d589cb0aee1b5a2e8c03708ff0e1463842c1858226ea21dc1a1146910b62bb88108583068452440378e7a00dc37b815700e215942d685d117c6299c1d8883322020ce423f80a7017202ec31386f2806f16b4533857707422d5c56986f706f62f8c1d88037105a20bc5bd8b4d0ee61dec14e869b0b561d9c17c8bc5177e049428982c1085a0a6a160c6ef18c100de37785ad14ce1cf45ab8ad30dee0dec1d8882d0e5a1dcc01b8bc5028a1d3c5df81070cf2322421d822d058207b41998c8e8e9f1bdc2d68037178a051428991248877041c33c81ed06663c4481d867f040500de2d68a67076220cc880882d0f8e1bbc2bb83a10e7a2d5c37b8393177e07b41998b19040610ec0f080370226037c53c81868e5713ec395473d8b5a2ee40618b1d15a60a1431986ef20711bde2d6907713a91a162b9889c87130e2416c820b04061a1496e439794b226c41cb46558c6a31ba246c48d106116b63a785ad0756035a2d6c1af0b5917461c48bf28b5b06941ca83ab00e22a24319914d1062201c41a87090dee29241c48565051a0eac377917f0c0e1952251c4fb0d7511fe22180de885b03dc0c4427d84fa08642e443bf89920efc66043d9984a1f0417d43718d3243645e84239830e13640c7407180a208e4533807104722f345e5837f0c1615545f185a8847301c40d28a9d153e15541ec8789103504de1d6906682170ce42d6810b129501ee049885d031901c609b801d00e201ec533869316f60e641c586ef0d361f6c416882f0ee61dec8bc84a3178a1e0c5ab8b4d06ee0a743b382f9177e04942b185130daa30fc0c4407b826e299c09b8bcb163a0e7c3638bb880e3299c11c8b1d0aae10b45e58ad30c1e1bbc0388b7b0d361f6c41687850ba101c600086bf074e0ccc0f6813d1632080c2e180711d5a354c01b801f03c246dc03d423994ce2b4c5e5860f0aee10b41bd8238826f04dc3a7838b072a1bbc0d2855706e22a2420a8c4b0ae618cc39e882d014e1cb43c2872301be0214214819b08fa11fc3038ca7152104de3a781a514420a34307813715111e4631a88008f1343fc6258a888f070a942d647798c6a0a1c81c476786ee31aa2e8c47d1771128e2e884c909451a4e0f6813d0cce0ccc349474f834a2a7239ad033075a418a349c0bb01721a4c00f45ad842e16b238dc57501661cd2388c7090def0c8c1d7469f86461c42317c6f71109189e5cd85c98216044400f45ad90d224d2251cbbf0f6e2d5a216c08f15a5007600e846086f30de42d443cd863a2faa055c8c5134e02ac4bb43cb9b6e034c70c43c1874225aa070c4150c82038211ec67506f221da0fbc8f1034626320f2d22f11dd03862a7869915f900760f280e1042a07dc0f280e1047a26041e089f113ce2f4c416872d220a1c6c4c98abf0c0e448c335837f0ab219cc8b589e9136e36241e5801c8783099441388eb134a181c7958a50847b03840fb81e5085a0f041c1857909460e945d19149042e16242c5800f055608f423784ab095a0b4c3a78f3d023200d48a0423d811a128c1c185ad001e128c5d18589074a0e0c00086270aaa172431783cd047a15144c1846916da10542b9922a8b9348b406e85c88b5b181c305914113f62634501808517a61e243c1442d8af2157c13285e70dca20f43a088eb018619ac1a083bd10760e8c18b808d085a0f4c848442d930a29b44e343c18782268c31480cb0af2003c313855506fe1a7c40f85ad1046156c23787af100e1514209842d0f621c8631986528d3f15541bf881f1036208c41290ff0f5e1ccc4c78bd30fb6265434d90cb138a3aa44dc45ad930a27cc2d689968c4f1a7c4fd879113190f0613288270dca23ac0618713237a438211ec37f0b5107de0f280e10c4e08540fb83830e420e948a482170ece27ac4c089e713e218cc1bf85590b5221dc303867522e209344db823d0782053c3538aa513851d9e3b3898d1306261c5b686991922206a3b3c7670ef228223b3c7670ef30dfc3058555103e16a440d863321fe20a23b3c69f13f60ec4418870505f62792390c4a313d626044f389a513e20dac1bf8559138621dc7548675136d128e251898d130625dc1bf85731975128e475857707420ec4416910512a2128c4d941f784ca1b943a080c3074607dc503898b13f226b41b589cc83ef1a9c47590f10d3207da313c1e501c2189c4f789931302279c38dcbd3105a20c48828765110e2694132891313e1189e313871b140e262c3908a0e8e37268c38d8975131a260c04787788e37268c38d89991412213c1be85550b511c6e4d18adb0e4220b44fd899f0f0a155c579462784ca209c2f386e50e26171431385a70d46030c3b38a07131622044fc89ad0d3219040598eaf1df2354c38d476791d643c434c8acb1352261c3b389f48b5b18cc2d6482993062b6c4fa472187422b6c390882d12b626723d8c08f13291de6217855518f51c8639088fc8e3f21cc04641f78d3627220f2c0e103ee0792231c8fd10521de20fbc25308c607dc38f89d113be25f238fc1f70f620dcc40f881b21fe312c57441f783ee27444ec89d312fa0e84319841517da029c05989a1037e15dc8a688310e0a1144403882f0e06155c41687850716231c329860722821e7c042866b0852023420386b483ef1c7c3d88ad913da0e2c57484150ae6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x184c18d8a9314aa1a6c37d431b870a0c6c52d874f0712294a3a7c7e121fe225c52e8a288c270e14525874f0c2628ea3a7c56b066248242dc82da8c271a6c3094725863a317a37dc2a31509184e1518a4289f3184c46544f7a53a06320f7ca4b112e0b6a0d5c1a708da15ac0d5854d14d213dc37d84f90afa144c3f081ef21fe445c5278711828a449237dc56b0afa1f8487f872503dd14060c986fa835706ac37b80950e5e15ec06b81ef072a4534388883489ef069c27b874f0a0202323a7c0950af6035c397856b0a9a15f43f187e50e5a201c0d386f703de13dc3198c890ca608c432c472f836e069c51e44f9834e13e237dc5610a8a107416f46db8fba1904319892c8d0b0ccc566463d8e5e206a151c6330db502562a680950af60a8c4064095855e02542e844f7836e298a0f7c1b714c1025637d868509ee0ce404a818f031a17240f787a10c791bee27b813d0df51cf60ca8ea68df7069c15184f1036e207452746f7836e29a2370c69b14b51b5e09d8d5323360292363c1b714d51a162bd845e89ef13dc151c2af054617441c09209062e3aa40d38d570a1a239441787030d361aea334d15125c119863738ef085470abc50085d083b718cc400413d86720a8c0f6813d1742076c00f80b9164d19369708a628c7b016461d4095843a02e420e8095010518e61d2862a8c5f182c23e462783de019230fcd3316ee202c7244605a3424a62115d23b045609e2185d01f217e194485e422b84ea45648ab85e90615045e2378116815702ac11546018ad616e22e8c1a705b6153404685d11516142c37045d18ad6142c2dc41b5836a241a1edc3db031916b60d8898c8b571b84545459d8362262a2b2c6410c6a2a2a290c0b30152257a27cc1b714c911b6285808c854319b423686970542198216dc2db034e289a16dc9bf09f215940d3833707020904514914506ae0dfc29088e5146220b408a910511be0b6a27cc9bf09f215922b4c1b511e913e60d384f90ad24be451445698a9a20722b2c1a7036e28aa27cca3909f2140c519864d1461134e2d08c52855b19a4156449f8c82187a21dc6991085106619084ca872f15a442c43898ad215f21a4c699106d0c3e01a80de85fb13c435e42f78a2623b2173c39d17bd0b7e2b088be858b18e431e879485830d3c943413b801a00240aa412d807a0faa038c00b15b900de01b838b08be188489c82c11d0e16741ac807105a20ed2038c03708be0b042ce8219227218841c5809d22822e940388157058a0b7c06f80a7018a04ec00a800902320cbc360849f22e6104c09681a107362fb454442df806e117c160859d06b20e2c1da42c5806e117c2ce821907160274310914100e2055c08e80df0276147436042c1806e35c422f42bd81322d7a15dc0dd04f10a6e00481188503376c0bc8f2084d7086c2a2426388d61f442644071806e01c422f809d0c4244e42ce824f06b209ac13182d10c5509ae01b859d06b2451a131c03700e2117c2ce820d071627dc4dd83770ae6204463889ca84c3080c96e820a84730c7456f813080e300dc6b88070800f106400342258c020b7a0e4cd53014a0c1c5c44103834a292202ac37504c60a0201bc03703922e5c57f805502060dec2d68bcb14022d0c1cf820f066e43e41ab8a9d0d361f5c3ed882d105e20cc37d87032202089417386f301662ffa112cc0517ce141435d41c9806e16b45e58857020501562d680371796040c57f8b7106ea0e1452e8c71168601545cb4103806e2a7401b81a1141501561078bff0ae6204201bc037070a015452e8055006e0e1419d83b506ae0e3408181c9155a288431a857714a220c4419880722020e2457880b30d8e067c5758125030e0b544a1884a83930e1419d83b506ae1f5c1c6835918e2072451a8b1516761a6c1bd85530fb620b441788310e5a1e148bc880709922cfc1c4822504c22cb42b280c30caa181411c90650ca6181c113830f21be1bec2f287a6847315941c28c71067608e407b82d50336349c04280df05fa1e7449942618c1e023c1a4808c844b071c3ed882d22f632f459685650186195481b823905aa349c30387ec83930cec1da838d06ae31c41428635041e1e4452c837b0d362f94418876504d609bc0f1826112663ff4686915c820700dc1c2805506760ed41c68c710186195408181c9050a2c2c51a8b15044a0dd414e857707621a6c2d5882d20ca2cfc3b9823901ee0a6a081cff9044a040c55c831d158d0896585831d1629072655c8aad14422b1c2bb82c514a1040e3c883971491015602a8037259e006401b805521f20e3419a8103039226244d589cb0aee2944142820f0c6a0dec34d889b10621d94108c26b04c204c20e4c12d06421a6c21d82850c6a04c62698ffc825b068452c4103806e3aa402ac019006e17441c29209062e0e9422f86bf05820dd4638805503422a2452c810301fa15cc88b869b22b22044416912b041a1dcc14d8d1523e63c3a081ca8914b215cc88b829d07361a6c408882f041a1dec5b1405586ea095c2b2898910aa272c1d08577053a227434d85ab041a08443ed8a0510e220b441787730ef61d9c17b82f913fe078c098812d0c3609dc8ac912b03920af415d866b01ee040c42584b300aa216c8e288131f39072610880c7039208943178e268ba3006416085d10c4e068451a8a8914b2) (ReplayFast.packedGroup 6 0x46c44e7861f028e15fc2c284730936124c2594147823a051c28c40a1969e028412181ed040a16cc8ab85f488a306bc04740a1969e199c0f68217074e028405d8271060a0a9c1b4915725561492050c0a10cf6485c3fe81d7255616f41024429842e31f48a0408f812a2f340478429179214544ec81a114d510a65358bcf177a2e9c1f9808f09e20f661d086330d3210a2047cba7011e2f2427d808f07b110a62b686e3105e20c48bc87050a16131a1eccbcf177a18cc5e486e90d320e76869882b21a9023e04a8bcd0af22e9c1ec8bc30dd216341ce8505011d0e765d383d91786141404a8bcd0dd215e42c6839d174d0f6604a87a517990a8e419910110621c142ba80b30c820b9c2e8845a811f02545e6855d0ab64bec97e8ce5049e02545e6855d17662b5c151808f1d390e7604a8bcd0b12156c5e1855d17660f4c840427d83aa0e1c899827d257d0dbe1a692c486db130c2b2431f812a02445338b1d073a2f1401b8b57012a315c5e642fb812a30da05ec0bd011906fe20b91a5020733140c440e1939e037a048c0e101220e5423f8323034a2a1c1d78a9881c3038404a803705f6025408140e181220384146853701c20244146836f034a0e5447e875f105e0c5c8bc81bf148a0e3c092818701ee117423141bf851a0dbc3af831f14760e5447e882f22f21a6428b9125148604942dc8a3e81c30db419181a5072a1a6447e882f0e06128c53b4091812203840df859d07b2069454d43d98b3a44dc40d81a521fe19ba0dfc09502060244070847f037e0e5447e882d220a2db40d2842885f702541ca8c57034a2a7a070c0e106d906fe0d28a4c81c31674300409185f606fc23f836d01c211440488095006e11740d28a43148228ec31983d9147d11461ca88fd1062201c0d2845081c3038423fc1a5148d114651382870c6a1962070c0e108fe0e540d28a430ade291453a8a4081c3025401b80e1034a289a070c56f072a06945218a4501c210a622e8a4086db06945254091812a00dc28b8090837f184c2ce8601034a025401b851708ba0e541c58a870cde29f42b98633082a13cc2ab882d105e20c441a80a70e461e1438187050e12037c234845106da02145198429037e023425784070a8e3cc2048c1bf017609c404846138b3a186c2ce86128c37069453946138c0206941918a8f0cde427c4264601834a2a622cec323072a1a6447e882f0e06128c046457d834a2a4a17dc57d15762adc04a839511fa20c43828037156a18cc17d845d15650bee55a82fb156115f61ca81a5143e1a6447e8323105e1c0c2518a168af7025455c8b010fe22bda2b5c56b148a19cc526456b8cea240a2b2ce25019e3b422a6c54d2182416c35890e28a9b47ec86186b320b9152e3078a5e875f453441a8709075d143621f92fc8987036c0698dc288db3dc40ce8eec88c729045228a3f072a0f4c2a7846285472f3c56b860f1765096634c83a10d7106de306860b159d06c68768d4a83570a7418e84c2834f2ee404ac1ab034e06c4151825908da02544bc83a5036e15ec315854b065e184a236c1ab19d50a8e0d581b108da06dc36281a70a9a25dc2be860084b306ac67741b78356069c2a6857b101a15942ce838518e215ac34d89af0a1a0a8a0d5c1b704b206aa2bec81b21fe2e344d7449f893e15f2309c1b712f518068b5898c8bb302748b845af9526312c54245ad8d362e3a2becb1f0c662c6a290c57d120102a648480a914710a2e4668520815b0a2c1488a22815302b40548a8c877f25941df89488b57179418845218a4224ba2bec8c9146115ae0d38d568acb069c2d6456381fa2512294d1a500bb017406f450b8a52114223fc09d0c420e2c8a0446d834e11fc4bc4389a20a1cb41bf8abf0336181c04292c6856f159437d8a368123085c1d381bf012202e405d8307056d06de046846d036e21d40d541b78ad611b42a6850b0ac620742be87e3220a0e240d581b7034e1b1c52791370c9a448c39781150cd616ba1c4c54d0ad615f43f087bd103a1b140d581b7034e0e2452781bf127229822b1c1a70ded12be2b184af11a212aa236c5d9035635f40d3850b0a9a11b42d58a368bb3142c2a681b7034e29a43008a2a817b02f41d6864e8ba30fc4680450186e645da16fc50105bd16760d3859c8b7315b4395405586460152095c56f025506d60da91d68ad302ec313438f8ade0e3a1b6c36d0d3d14264b0850885b70b6c585447f855e1742156c0f305590f260c8886a872f18cc88a43898af601440d381b714d635e40d541efa2ba13aa0d5c1ef034e02540d58a171422153450d83c9072e28943f090ff08fe239450941ef834e06ac0f7857b06760e2431c8568871306d444b86351062201c14286588637176403b41ef8356184c0f781ab070a0e2418d8a370ad6083c44e8c7114b50c6e1c4831b0ac606ac1c28095067631c430d874f09e216e40c7461b8416080c2f2919300b6037c2fa861b1aa51d3e0d5838518e2153423645b9822619fc65586d888db15ac2dc897e87131d3c0d541ef812a06ac309854d0e9e11b40f7838910651d3e1c28a5c8df715944b441b5834e06d2281c503199208c473f45039f522e1481043db87b6063a18dc1a70636140c2858a708a07140c18d43898f660e24521431b83560c6c309c57b0cc10c6e0d381ab070a31c404a81ab0a9a)) (q (ReplayFast.packedGroup 6 0x3c2a2841f0b4e165c34685468bf7043408980e084f70e943a08707006a029400d80b90c064b3c08c833b0a2e06348ab91590dae1a343d840f5877a0cec22e83a507760d443838b0f0faa2e8c13d835506a60ef407a814f2486052c00d80a501be1c7c0ff85fb0ef212a67ef808c81eb0e9400e84a907760d441a783bd0d8216142bf884d03fe18ec13b8275139e22945fd80f50a3121361d283bb06a22c3c3ea827b0e3d1f568d091a28c7709ec1d284a907760d441de81ff109a09d228dc0fd0342284213dc45d0a361c1c1d284a907760d441a783eb07d20d040a78bfb139e455c13d451b8e0e0e9425483bb06aa0d4c1de800b248600e406f845d003a1b042c2857f0a36123c2a285fb03fe18ea28dc7070952490c22e801d235218ea254c3a50952146a2a3c12d095512a61d283bb161e1f5408e83410e82134c254918522b61c7a28dc7d5023a0d042ad83bb06aa0d4c1a883bd0a8e1174442858d0f16493c28d80b90bf607fc38f451b84f6146c06f45478a6a1c1c1d287d5023a0d04353855b17461d042bf8215095611747bc803d003a0fac8ab85c10616225c04681a109fa151a44bc077034220da447c1611bb1221608e84931de922062cc904290ef04740bd47a18cea19e46044707874a07b41978c7106a21e8438348718c9e1b1a42fc1a108fd143e287808c9083157c01b47d3834218820eec1dd17a5193e327860d07211f3e0d0874e8f631ec453f47c78bae4a823ddc16d02c23c0a3d9cddd02b237ca3d8c7f7007a36223c6ce9121321094835436187ce33941b04787866a0b5a3bcc585099d05f6954858c82d718b408e8297127e3c5a0b3c16b1eba412c0b38e4682d705ac7a881691c5905ae0b5817d1bcd1d8e07f867a8ea31bb43fe80c30ef11c5e19589c08c7f223c55f463b9eea39940ad8f288c6f13b40d081af15d218dc51545cf834206bc52f45cb880e39322d1c2b70352127a2a9c75119050dc60d08a6506e228aa276c1af034229a2263c21318050f5e2e5879e877f1ff43c6438f8ab216a2135c36504d50dae048889e854311bc0a59243231e0f24256859707d5098e540826307561e1a131cbb104c6001c0d18a8084c708542764213834a084a11ec4f508d626f2109ca9308d613d41ca856f0d3223f44179179098e29dc1f98a8a820b00dc3d840fb89fe1d8a003c90701f6001c4b940fb820a03ec1e391db070a084c3dd892c8427476c3d981a111de28b442f8948800f156407d83c7047a001a082c0fb078e476c00387b30dca22d44b940fb834223bc3d991db000e02bc28a897318a22524058c33124e102be2bc85151079001e8ec80b112aa001c057882d220a1ecc2f389730722068497088ef0b9e2592058c0b112922554057882f22f21ecc1c883c7099225940d088ef01f30cdc10940b187223aa44aa40af8722478c057400792aa0e4400380b10fb61a5434d89490b46051407c40b18f66001c2bc866b105a44140d088ef0a2a20f48918972815f3aa44a440078cd61ecc1e380070dca2b6c38b8972800f0f1c34c866b074215dc1c886cd1292495443889730d0e25941df838f0f9e45e43e987c7105e0a8437180f909ea11ac1c886cd129215dc42089e3074a154c496912d04c6121c1b580af016218fc31d810501f60f5c003487192921c5c8f144e78abe139a42fc36b12b91f5e42f8671050e1f5a435c0370dcd21a637387d48ef340e442f87d70ef219c242fc285051a13ca42dd071081638fa42cc8591d4a387242ccac3081a102c80048579c3e404c205901e8c7b18f4489485582f2376a3e5c6990f95213e26f885f0a89213606e804104020ef42c5817a9087117400e483b8c02183423f416f8f723bf40b74837932228643068a82906b28bc5404731906a06441a989cf017600b463880350e621ddc641801c906b0cec41a465b8c1a196c4894835874a0d4c1da480b8ce6184a186c0370de107161c38369061a071404c880a905311fc0d28708903b1cb40d286f68aeb14dc30585749023187c046480b869e2f6a400c09506e644a2231c3fd24762ca2213c54f084d0e4652581a508c62d6204ac09507211ff604a8ba48cab025432a4037812a00da00ec0950039185e04a86168fe3025463b47ed812a2dba18cc09506311f9604a89888fc702544cd47e1812a251a3eec09512551f5e04a8aac8fa3025451a47c1812a26aa3dbc09516891ece04a896e8f63025460647a7812a2c523d2c09516f51e5604a89628f2302545484789812a27fa3c2c09517211e0e04a8bbe8ee702546034767812a2f120dcc09503711d7e04a8a588e9f0254524472f812a299a396c09515391cae04a89048e1302545e646fb812a2eba37bc09517951b1e04a8ab88d3f025449d4693812a26ea33dc09516d519be04a8b568c9f02545b9464d812a2812315c0951395189e04a8a0a8c430254506461b812a2462309c0951601180604a8a208ba3025457b45b9812a2ffa2cec09512e115d604a8b2c8acb025459f4537812a2d0a285c095166913ce04a8b1c89db02545fa44c3812a2e5a259c09513ed128e04a8a8888ff025454f4463812a2dc40d182151279116e85f8f65056d090e46b915c828f333488f40a181422d3c0a385df11d217d20a3c0a1169e10a41aa8d5b042e44cc0468667169e22940f684ed08be1184349820503ae) (ReplayFast.packedGroup 6 0x1afc29a853d0a820a0425283c2850313bc140803710820e2c2618665020a19ac18b827f011a187c562915d238a0804592869104aa12641b883330122127c21d821b1ce2102c85a4371806e09fc22e801d0c6e0dc4263885489df0a0401b8665020a1174925853709de1a4229bc46f0932105c0b7c18902dd13be4208ac511510a0601b838b0986041413f845d05a60b44126821701860ce400e85a30502131e0b681711cad130e29a8105006e2104368858c869706bc58f421b8186127c21d90d0820b00dc22e884107161afc2c5857f22fe181c30c861d000207d424d91c1020a1a44423821705a2092c06e84ee83eb0d2c20f807f01bd0416420838b006e162c8bf86070002187422e857f04fe1afc0618105043609ac0e1849b238247bc06f82cd098e11e428a801d03ea1eec73941f58c6e0072082c841071600dc2c5917f0c0e000430e861908ba220c2bf827f0d7e04141e484c301ba0d2c18291c10ef2134403281f5108d130e420838b006e162c8bf8607000218642bf845d0d7e092c06f82d110c6228c2a24105811a04141258529040221ca082c6070002024c1a585450936470428c84790d22005419683a9020909fe01b845d10820e2c41384c30e8218741ac82ab04fe02641a58247067614da22dc0c31cc22a8422d45378e820e8c1ad83570bce1b94046801d0a6e16342bc814f0d820b4c08c8565802a46947ef455f8abe05e40b28dee8abf3da40b08e568a6f179c35f857f0a8a126c8e08d1f0f0e1a4213fc38b006e179c261874106b20e8c413861901de030c372845d0496037c16884c700e20cec10081fb003a04643bb86c10afe09fc28888630686318c45e427f8d4e14a428c85f304fd14960ea82608a17053c36044ef8b66309a094c2b7025205ca263c01b002a0312261c0370dca0ef2246c099091912ae0eb848d98fe01c2214c1af17810fce2638bc086e306bc1b843d78cce053c2b443d3a37e0f5c1f543b3806e09b21d3c8410abe09b21ccc3f301190da61d38c58845708ac3db43678d320f1a118cc01046239f41178e92846308b41188f9e869f0f4c04642598ae209621a3d0e521ce1ab4862416f8d820072083c7b902c605ba07ec0fd0d26041c3c440fd81fa1d8a18dc1a114c90ba69798cd285cb0fac7fb83e8845708ac3e082ad83421f42115c2a1226e206c87f82ad0f4e0e8c1988241069e1f4445a87db04561592156d1350a150a8627981a50fa109ee3ec84ee8447088c306828f068d0896112826d98ba04c211cc4a3171a1f42112c0370cc1060609081888263254c0c0827b0b3a0e140988a5d0fb904c6395895304f616740c0826d01663bc430b87db105e1dec2bb83850fc20e6412b863506760ed41ab83590262186c5cc82390d3d04c631a825706f6083c142859b044a0b94098427b86fe156413687e10302254c3958c4f23c61a7c4168381066e441497086cb10c21e52136c18112a61cac19883a31d520ed434f834f070a16741d18331226e206c45a90ff078e1f6c115c1451d1508961cf848d0dc5087e3d08390838b1554317908d079d06d628a8188826f0694251410584e20712040c08106d102ce10f81b5020a02cc11284c30e5a207419b8c51072102ce40e80b30c7214da059c1370e5a02cc2dc413784ae1ff411581b504ae030c01b826d0dee1bb409b426d806e1f0a115c22b0e5a095c11284c3076220c44198765220209b437980c305d23fe2115c2570ff9089611280f31039089640e8331043f189c0d0872c843b0cbc079c3bd0bde31c2041c21d0c06020c13a915722b2089200bc0ef01c203d41d287410e0e037c22e8589042a162c2c18731017202ec0078629014e4b3c31680f30296063c0c68125002204ec427831b002e20dc37981dd0e72440488288330fb644dc2d6414b90ee0072079d2cf074a0ecc19d801d023a1b040a7814b232230841e440ef874a1d041c18217229203bc12581fb08ba10a413b40ef801e0e94383874101ea0e0c96791490676038408e809d01e608ac2cc86070002007410b8369055a32bc0778607000203d436085810b0e2142079d1490676027400e809901c24b3c08e8217070603d438383a5049a14940fd827704ea229439880bb139e0da48c880f3043d08ae00e86070c460004361876f0bfa308449482ad043f2b0436040e181ea162c0709149042e0e0c2ad83a50e821c1c10f857908de117415584ad09560b4c26984b510ca230c19d918e843f156c046800f01c2085c1c183a50e821c1c10f827b029e4b3c2b4827106d2316c22e822b0556456c255422b88ba08aa13dc87501c108ae155861e843f181411540e184f6087410f836706ca156c07a870708ba162c2c1841f0a8a11cc23782a101c204ec089818881c3029407042a18ab609ec1b280f50b060d9c10f821d08ba107c2a2846f0e0e053c00e878b0d4e11cc1d287410c52162c10a92cf0ad2007c44b86c1094e259c01a85a684f703d41d287410e0e09ec22e858b0b06003c2fd801d259e1b042ad814f1b120a8426984b5118517ee07a858b0a8f0cec0c7427b88ba09ec2a380bb01bd151e13d83a50e0e17ec8c7801d0e8203d43148547007a00ec10a858b0b061f545c186a7112e169e2d3850302f2059458b808c8b4f1a643e64547a59e156c13d83a501be02e401680f50e82273c076858b0b06))) (q (q (ReplayFast.packedGroup 6 0x22c28f40e581ca2a120afc211148a0b4c52a829d07362a4c1328a9504de287430682c314c60dd42b586c9063a1a6c3ba877b0e060be415f84cb02be03dc278854713090b4e5498265152a09bc50e860d0586298c1088707146218d4142856b0c5a40d45fb902e84cb2a4c1378a1d0586298c1328a31050a030c15b87910dca40e2161c211148a0c8c1378a1d05a62a4a137c79100360f3c53180ef14620e0c54a85590422291463883cd14a9084654982c3152a0f54531838121f20cd463892cf071a2954518869b17ca20b441891050eca084450e855908ad084631a837d041e0a14108826e87ab0f3c161c79107aa0b0c53143d58dca4a42161c79107aa006c50e8a9305862a12169c2d315090f5e00d8a9515261e4430583d4879f0eac11f8a93152a1e4422e8a7b079e206c87f85ae87ab117453d43d3806e11fa1e4c2df07320f621cec5790b060e721b8c879160908fe1b8823f12010dc60d18370875f156c32243a9836629821b8c1b314c50d868029013032e407a1afc91f124a249c576892e86b30244047866f0ece22d439743158e7a3ca2046c41101190c46207808c80cf019c046430f8a0a023217ac3d501190bbe27e808c85bf13ec046426b8a2609aa16ac7bb0f6508f61ca823c84fb0ce413e42d3872a0eba168c04f0f8d0b3e27383b284cb099401b42c7874e349a15ec5c102590a6e00a829a8517023442c91a910ad02a614580a8855711642938454852b141c046428187220d1456a427fa2fe226436942718d9e203c3be828884d711bc46187a3027e0b7a11fc1a5129d08660d28940830f06944a6417d834629a20b3ce4702ee412a0a5c57902f904162a1808c812710d460c407b906e20d2020d219035e068447d401b803601042318841071600dc22e804100f602dc4688093003609fc046861f158a45742fa852504c217942ef81d7020a052c00e868f0d5e059c18883271de5052e0868091093e041e4e78278820b0a0442d840d0b95024e03d8041006e1174420838b0126160c8bf86d50c3a02dc187810509ee052a082c2d504c1024e4208037071611741b0807b00361afc04986d90c0e186430e800103ea15140d881c2812701ec020803708ba024c05bc18f02f60072049c1050da200dc420838b08ba0d8403d801b00821afc049818d016e09ac169824d05a20b541a14093820a1b4401b807b00821174420838b0d7e052c04982d501da09ac1264105908200dc2c6807b8036010401b845d10820e2c35f858b0afe45fc36a86070c3200040fa8545093647048f7847901da061c083801c8037010401b845d10820e2c35f85790036162c28a851122fe0074303861900020f240fa87790432041a00dc0370af2010422e884107161afc00d846f095e09ac16982ab052a0234272915d0c3d006e4208037071611741b08579011a1afc03d801b002a0f2445b85970b3e05742fa861e80f700dc2bc88410b1a01ec049c041006e11741c5801d029605ec08d809900760af4368887a80f700dc2bc88410b1a0e2c020818f061e048403d8852808309fc01b808d08ba21041c586bf020a1b6436a86070c3218742c1858b000207d42a2809306c206c40e18475108e010411f818909ba050c30f830501be08042558936847f0c3c19c81208083162c22e81b1038600740208219861e046a020c08d0d82137430f91c50bca0bd4100821901be092c020805905dd086606e82790b45070e66b82d0836303b4078816e812700dc1c58841020a1b542c186d90c0e000435f845d0c3207d42a2858b0c3a09fc3d8847308e2211c0e182ab0962024c10c824b01ba0c140d88a9707ad086616789668363026408c82c706560ea2049c2ab0126181c000808d022a02440bf830703621a0c1b1878b093e116a0e1c8410716041436c80370daa160c30380010d7e117430c81f50a8a11c442384730c3a1ec413f8217038608fc06f8529043212348df4219842e030c10c835906be11743d8858b011a187c258915d0bca0c540088271031600742d1855e862b030c089801d0b460bd614081790b96216a140d09b1cae102483d42718186004408c8315012210ec10d849f216a101c42d410584fe00dc046845d10820e2c35f810505020b4c138867d0d0e0bd42bc858322fe0dc410b81c3047e037c294848d07a63f7a1b8c5830af2023422e82ab095a0c3c2b28370861f00ec246830e86e315e422e82ab012614ec08c801f0362492c2948683027106c60bf83330ad206c2049c08d0026024c8d2824b0402187a17ac28105a609c43438105006e1174420838b0d7e09ac15584ad05ea181c30c86d10002422c2a2841f0016235217ac281108204141698271006e11741c586bf04d60aac256868704fe0234128824d0402024c04c861f05ea0ff48d284170f1608a493d859f002a107c08c8545224a024421d849f1b1d0bd617a859f07f60f2400f42f5a346005446181190e2212d2169c03708ba21041c586bf0c3a17348bf824d0b0609aa138c841006e0e2c22e8361020a09c42bc82d106860b4c19c87170a160072168c08d0bea0ff430f4271908200dc22e8281020a1afc13582710a8a163401b845d07161b44128824d01260b4497a841e84e300dc22e88410d7e09ac1c58361011a0d6c13880010c0e0934299820106861a4417a83fd0cc64c0a140c03708ba) (ReplayFast.packedGroup 6 0x2060408544865b0ca47258e55032e38f2194c31d20f221fc837431d80e61f7c84c40fd81fa420a17ec5a10b2a1c4c13f42f1834a01ea109c2130186127c5dd8399216907ce2cb83e3083d06de04781b703e62b520b6c2f102da05646f642f1911e3c020f9c60d09f2098a0bdc17b03e6157414e801d0a1e1624862417b865607cc2ae829d003a156c296852f02f631248d58c4309ca1a8418482f0854b06840af429d83e614540a2832d031907ce0f981311d52169213dc52d0a5e0a720f9c31d0d9a203405983a705fa0c7436682a5027a09ec35082f103e61d44182827c84f7051417e852d0a5e09ea18ec3a70dcd0bf6194832d10190afe3ef8e34853b486c272426d806e1c245b6881b0f7a1c6c0d341f781ba23a2080c037026103f60cb90a281b303f4080803701b103f607e80b30c561e243498377053a19e418e82bf0ee243fc88b84b28203040431581f70c4104063e780fd02021fc43b987850cf615641908ede820306b40d0813107a604043af425185be407a125d00f203a1f7c714421d88de15842ac8675226e0c7476f882101ee1c0c17e84ac83ef1e2433985590d2603f45cf4105841a0074082898303461174473410583ca041410e81f70c1a0dfc3199155071e236a0fbc1e5041a041410e83a90c66148c418880703ee209c303856704950876421820c820b083400e845d041a079400e821d108a0a24125820d003a211414481e50c66068c4c686990a4620b441891050e0a44dc55f89790c0e041405380ab245a0e94620821710561bf40698d14843b23740d18974841b087431583b30c4208343f184b30c7a0792106c20d07661882106c4b30c9a09b4106862b0e0e1f041cf8ea918ae1a4a106c01d06fe027436283830eaa20b48828abf0c0e1764128836f0f820834320842310d21a4a1d4c781078d0da647381a31305092e1e488da83cb079442180b283f70e9410b8383111631140fd824a85db0bb45d1825285db030c06080ab03ca23ac77d42318a0621fc11842d79c3a0b4e3ef9002848721fc0cb8e1883db0cbc0f6836881b306b409840a386de457a045cda11b46065c6d24083810601cc43f8ed723563b6a041ced90fbe3b9c8d58ee080b345141c083571a4a0b5c08a81468023020c1218c5d067617dc1de80d901b60acc0c6818f04060f6c02c803b01d200941698d9f002205542c1858900fe151426f86b11b55020e12180a318ba0cec1de86e50bee036406d82b3018e016c0c6818f07b6302c0748c1110ea4b3c0aa808305da022a121c0a30676034c06d82b304861a2c6e286b11b690c1e0d182b681470cec104833b05663174183818d00be063c07481550076009406383a910ea075491880a302410ea619d82b3060e063402f818f007619fc2a688d724624b3c0f043078676082a176c1a30ad5028e2bc826b08c1020e089855b074a15e4176846f0a8a0c1c051807f01050df66c48d1d15790ace17c82b304490dd634c86ce85670be419d82b282fb06cc0be42f98b4a145417c858b01b6031c40782db06c60e6472842f981a6036c2c58dc6812701f40494291851e0a4433842db83460ea20f5c1eb17690b4e06d80d91b490b0e11582da8567162c1de42699d1e3a5c0cb8ea083d70d3c5d4411f8bc6468c00a8013012649cc980844106720072049c435083d008e11b81bb004607fc08f81eb10fe01cc80d80931f8240042df85db08921dac80e8e83202e447c2cf8269202a08c42da81cf0bf212e43a286970de907ae1878e071c36389c30886ad1c3238a471285c108921dac88f8d9d1c46167c0f58e2104d310f494741eb8bba015c0dd85b5039e17e43a2864b03961a5c0f5411f846e06ec2f0879d023e381c70d8e2100ae17740cb85b51c3211243b58d9d1c46073c2fc87450c96072c0f5865d05c61a9208fc5e110fe01cc0a9900081274064356901a8047178c11b81ff0046381c93f8e19006616ec9758db30bea165c2de85bf1c42389404992031c45024e0dd85d705a217e43a9875b023e1d2a011c1ff00e6008c93f8fbe80470acc03985e30a1e08dc0dd927f25d63b2c2fa85970b7a024c74092030045024e2f1911f20161ab480685f50b7a401c2cc92eb19fa07fc187850f05be024c134801d0a1227f421a84db107109a67658339066644ac80482790bae0b4413485f90eb6047c584409389c2178c2fa8599223e003c2988093003a0cec19986a924e61fdc4534093801e024c34142b380e649fc807402380461c3c38691af0c96073c168902c846f08dc7c38df710fe01cc7c48f8524fe3e0a0c3c18711fd0a0e2bc8c1884df0cbc3774237846e3e34132c86b08c908de2c58f8c8447069450c419b82c239ca091c66911f903961a79086811718b46d44089811228741088a6301ca2a540458a9281cb08445318089143a0e0c6388a551526048c4c2833b14ba451c51883570ab22f941e6882d148a200c1c4408982be240404480e5152a2a4c3858a8481cb08445318791104e181c372838502be2404044828322a62a4c0728a5481130844531879114620e94044874115290226549860d02be2404147837d0d8a08445318a31074a15644898089035a208c41289850ec21ccc8a2833b046e066c522856b0566088a108c15f03662402091c15f035a2402045c15f12021e4441386e50246181c5d18a7b1462)) (q (ReplayFast.packedGroup 6 0x392c3ff874d0f3200cc0188185063a162c728431d8b620e1a14fc031004607fc2e185bd0b62065c14f831d1c1a37d4707818500661ffc3a68799070e0fe60ff858b1c290e1e28e847b08ca01541f0429f8f261d1401880230b8616f42d88237070e00cc3ff81d107c23954157847b053d0e1e6ff8dfd070e43cc70043878ca202cc2c58e04863b170c0118057032e00c432588890e32095c9198e01057300cc01185bd0b6248cc72b8e67030a1ffc3a68799046e0f8423d851d0b1639ca018c02303fe170c2de85bf063a00c415c843b1c9e384c734884923fe1d1432588890e32095c9198e6e863b374c6e68dcb1bb2015c01988490e8a192c444871904ae48cc6ed42b9863a121401185c30b7a37ec72582b9045e08dc0e9431d890a00c401181ff0b8616c411b83e10f261e6c32586ff0b2237d402b88890e32095c9198e00846f108402a846082b7015c1fc411f9112021e12b9232805f12140ad802e80470c742e180230b820e1c2cb85bf0b7a16548d1902900460e1c9768f49046e3874013868325d607fc7e180491a0e400c8128d05071e1fdc22a8677011205843f488b900d2409c387811f235e140c043438f88ca00dc378833b066a1fc414d84b0863b0f5c1c783b724664bac18e84118ffa40e2206d2b3030211921ebc58b04c90ede97581ff21e609e21c7c5c1071e162c125438f8b821194435824a870f008c16bc2d720210d463ef9010867b00dc4258466863b07fc2cb82770b16003c2cb85950d06468c18e801308ba107c22b431d9c5249dc2ca8aef1da63d3c0b080aa84ef480c13c41d9a4e608a2070c22f076d015696c80e1066a16fc2de82c700aa0d3c13b86e90b7a16fc16383350c160cac0ff85c122ae0c74474838703b2037444981df14710c76307860b08422bec4b6838f0fee18cc34d840c84ef4b6421080e1066a003c2df85bd058e1ba42de80cb0b82165c2ca83cd1cda1a0c8d180730026433420f84d084d336fc0398ee883b7162455740e18842076c070834f0b8216fc2ca845f0fee468c9768cc5011206840da801c83b7038402a834f084207fc2e085bd0b7e076c3078269006e006c413879f03021fdc568834d06a2455c145828704ee2aaa134c055084203840ed860f0c160d3c2e085bf08be1fdc57d83d70342007419d81df834a023a0edc5c10b7a076c22f4181806e162c95940e180aa07fc2de85bf0b2a038401b92b30302162c1fe8128830316542cc86a3069e183c30481810b7e16f401b92b30b8616542c583fd22ae077c3288023204d077e8688197216906062df85bd006e4acc2e1859503be19440c082690b160ff48ab8fab032e3e82134c5db006e16542d881bb010e1d1437a865f0b160ff48ab90cf0c2242ca0c0c59507fa455c0c041df806e165411b81bb010e1d140ef8e070b1601cc3ef83fd1fa5077e32585950b62176c02986f50cbe3d2c712858b1a8e01cc3ef909c81c301540ff85c30b8216f42df85950b3216c407086e90d46077c307860904d208dc81d903d1f8e06ec043865f0bb6164a134c60b011e1ba432882690d322a6c0d4841084d343cc20641df8d060f320edc1290337162c1e64129863a392c0cb8e5481c3108422f833b00aa0cbc0a78421003a16f4341812901c2146408e86c0825316642ca86a90b2e191c0cd81db02c204a473341db9bda1f7c7b0419b8336194409482b703b61f2c7a6419b8abe162c0cd8f7a830338443ef8fd880ab02cc10a834f00aa0ccc0f28317030206bc5e381df14d1060605985c10b7e1fdc2144055830202cc06382f503fe170c2e085bd0b2a166402a833d0d520d2403b842522ae09e422080dd0b1609a222cc33901210cf6059834f0b8216fc3fb81f78afa2f0202ac181069e0bd4059842103ee162c91980b30b8216f42df86e900360b1c1c8833d00aa1fdc048821a80ab2f045c98b3d00aa2be20fbc0b32466031c0ff85c30b8216f42df92b3079a235c22087f7167a27740fb889288830d24206903d1f763fcc12e810888773e8c3ef8e02830302cc1a784210b8617042de85bf0b2e1654007843b03024bac8d583fd25da004c3fb841f15261164220845b1e6a067475f445b8b163364268445988aa162c22bcd1909a11156766819d1e9111060598a93045e068457c81e519ba1454081418189e202cc2e085bf0b2a46ac1fe92ed002a00243fb850f03ca0ce40c0443b81660d3c21085c10b7a16fc2ca844100e64bac1fe92ed1b7e1fdc21d8dec888316f4065800f016617042df85970b2a4bac8d583fd25da004c3fb841f09a22a4c7b3819d1dd110ee0ce8a92886b37e470c84351c550a061178280886b0eb411782b50502108c1c841df8742077a111c223159d108e69290f88823023c0488a08863706bc18d438f871e2fbc3078af4881f04b4253859503e6004c8d14377835e06841bb440da1c243c4440915c88171a648734409902246fc1e741b988123b6a09ac19d026a1d0c0dc44099b7a1f7c77144079eaa3d7c3ef8dea87c741ec838887f1c7d0f6e34c88fd213e1ad21ecc1330d3a3dca1eac7010da23ed21e7ce5f217a21fc85143cd9cda42c43ef908e8767431c855887f1ccd06ae5e38a6917762df458f81ab0721086e353849f0876086c738887f21690ea672f908300e642f21cfc6f906590e3e306860b15cd0dde50a854b14d1) (ReplayFast.packedGroup 6 0x14c73382e3225601da002c057009e00c401181ff0b7e16c4069822b00661ffc3a2874d0e4e1e6402a80730d064bb411b84b707c2120414a8e131be2491c12d800500990156027802304561ffc3a2864b045e023406880550b12015c069800f006207fc2e085bf0b2e16542d8868323464bb411b87f700ea040c79f8ca91cf2248c04985db24e63daa081c19d020609a40b08c2f1c1a3694029809324e6396a134c01d08ba236a081c339020508ae04680550046015c069804f006207fc2e185c10b7e16542cc822b1bfa3eb47be80290d06468c97687f7002a002479a819d0fd205847d7826900d60ccc8958faa84d3046c3608f05090a2612115c0731c06120434192ed0fee377c0f4c19d0111015604680d10046015c069804f006207fc2e185c10b7e16c4098803700aa1bc41d5833b066a07a413480730456380a134cfad04570e3c8d541e9826200dc01987ff045e1d243a6876d0f320a4c1f0825b08f614243f88fe0811b008c02b80d3009e00c497581ff24ee0234014804503d21ffc070874d02ae1e6418e81610b2e162c13b8f4304de48cc7bd41e9809e023401480310046015c06992eb03fe170c2cb81e90b1609dc7c0826f24663ee20f4c04f011a00a401892770046015c06981ff0b8607a47c08f370fd2190c7dd41e98062008c02b80d3026202cc01b85c30b7a117c3788e8706760cd400c864f076e0a14115408d806249dc011805701a6170c2de808d1c0a377c2c5845f033a02cc0988e87006e20ea046c03107e213c404687ad102a1ea488292770046013c18b87ff0e8a192c0f4858b07f237cc02986ba83d3013c01187ff0e9a1e64117803300ae034c2e185bd0b6204c401b805507c211ec28e833b06720144743857a81a3034402780230b8616fc2d88e051cea397401987ff09021d343cc838681a3013c2e180731f62015c011804f00e607fc0688fe30062165c11783f72406434a037c45d04c5015e027806f0052015c01892eb03fe16f40f48ec704d249dc75b82918fd2190c03b41e9809e01bc014807300ae00c4975802303fe170c0f48ebb1d8a1ffc93b874d1d620c4c023928a84df012414841e980de0124027802900e6015c01892eb0046170c976826f076e07a4148c25d0ca201ac3b481a9146d09be75f8eb502c203820f4c03125da01bc02792eb0046170c32183b724663b0475c8ef9045e22aa037c04f00624bac01181ff0b8616f42df85950b6236c46d78dbf1b8600cc3ff87450e9a192c3cc91a3046e010c1f085b70e3212046d683b70571015e027803125d6008c2e185bd0b7e16c406380db06da36bc6df80330ffe1d343cc89b5046e11941f0858b090236ea027c023009e036c027803125d6008c0ff85c30b8216f402b8ebd1dba3b0c02480e102c24bb47594057809e015c018802303fe170c2e085bd0b2e01bc7ca8fcd004e07a40bc806b240642220f4c3f1062241e43d5858b24ee20140598f57102e194a037c04f008a015c018802303fe170c2e0859503d209bc01380e11092055c0b087450c9601bc2028d4709ae41fc7e585db124501be79d8f53124601bc2ed84d51eb109be7c9858b24ee04c4799803702c20674378833b0fc907a601885952346008c2e185c1009e01140bc80e10b7e3e5c01880611e66067401884f100ae17042df8683071e1fdc0e6c30f0111038601384831091013e01892eb004607fc2e185c10b7a165c6fc8e091c7a36dc117804f01a622349018e3e80af1704722802301b6015c018802303fe170c2e08fd11f3208bc1fb9091076e48ca02bc5c10b7a423a018c0570b8200c471b85bd0b86008c070906f1f22009c42487450c9621f48799070823f021c14940578b7e16f42e085c3004600c407085b1023e37e47208e3d045e09bc0f480570ea646bc2c881cd2582374202bc05711121c6412b92331c7d07a60cd81e90b161704018811f0b7e390419988d71c721ab4721426f8b7e17040cd81e90b161fdc08f80311c7239042cc85950d5a1a8c72141e9804616f42e08031023e38f4059865121e638fa08fc19b006217042de887f023e41e42c584650336162c435411f90fe066c2de85c10b86008c01880e103d2162c7c980db004e08bc1fb8849023e41ea0f4c0230b7a16fc05981e9067a00dc1c2838b052204c20f4c6e7033700c42e08e4520ea16f42e080310336423a08fc7450c96047a0cdc0310b8617047cc85bd0b82008c01880e1004e21243a2864b111221f412b9233212103860ff8fcd1fa207fc7e48e0910fe3f2c2c580b30ca243cc7e74031804607fc2de80310fbe0a7c0708fd7033643cc7ec419b8ca202cc2c58fda81c30a7c01887df0046170c0cd90f305f2162c7d280e1216d066e0188049053e00a43ef85bd0b32066c17c8465216248cc137803704ae01dc37885db067607a489f831c833716f414f85c103350be60188049053e00a43ef80230b8616f4059843b0e1e1d4c43e90ab08521d343cc831d02ae0cec17c8068887702cc14f803100521f7c01185c30b7a16fc8be91af085242b47cf831d0b22061478e44298ffe19447d0426f84de44aa14fc0310fbe01cc01181ff0b8616f40948fd31f361ffc3a2864b10fa43cc84d40318046170c2de85bf0b620a7c6fd8e4f1c9600cc3ff874d0f3200c47238481070f08dc1f040318b860a7c6fd80230b7a)))) (q (q (q (ReplayFast.packedGroup 6 0x1fc4046406da0a20afc8244059834a084202bc1a50ebd015628b82dc809b162c019404b989618cc8894045886200f42538cf88087000c2fa403381fa42f2015d091004f42dc3ef8e72800b068403d4003806600142e185c10b7a16c4026924b000604c422f80370842009c1e6832d0086011423d802b1c66413c3ef90448057012c742802a80973e7c6ff87df1f290116378851d00b21fc2015d06f1c7a012c0bb80da804f00cc00181310b7a170c22f8e87009a492c00285c10b7e00ac013804520e639048058f97009608bc070804f83421802013c131006e02cc8248e2b1f1e3fd437880271092194411783ab0e92411c3b6811e808b00dc00285c30b8216fc0228613009e0ad411788710496108c378404f8dce3e62022c0b3000a170c2df860d0cea19cc2e886c7173a203437383b8805700cc00181310b7a170c22f8e87084200dc026924b000a17042df85b100ae011402a82d7005604a46fe402b845e202c01540458b7e17042e180050006013401980b307ae013a015ce170ffd000e026924b006600142e185c10b7e000c2c5802b008a01b4027d24b04960234328806f009e1f7c85b8273246501be71a8e051ce60eb411787ff246622c43a4406d849641247cc8e4502ee03840259074808b162c2de924b0b820f32021c5bd0b7e010a015c0030b1601342de924b0b8200ac1e64043a15a04bc3ef8e68805700cc003845d04c6000c2c5804d000a0ef42df85bd081a492c2e185c1049602340158425008638d470283ad056a0a02021c04f0fbe037474c402b88ba098c2c583bd086a412402181770a2e0072001c5bd0b7e000c95985c1009a492c02a80050b860ef46e0802b084202dc145839f0086182c047806d075a415a021c421043e0d144ee834f008608bc27c83ad1f1d010e3398b02805701349258033000a170c2e085bd0b7e16c4879802b00de001a001c04d249600cc00285c30b8216f42df85b10b12010c001800708c2108403c80bf005700ac02b83e3008a38643288e3c808b0ca443f8651200100ae0e881030652039c328804b2135000e2e085bf00aa00142e185bd0b62117406e88e9008a01d428180031c7237f472a808b056a109455984230445000e2818103065205dc04187df1f363a443c680e1000600aa041d06b1f26012c07040458b7e170402a800501a2021a021c5c1009a492c01980050b8616f4021845d0106021c194887f02f201cc8008ed71f2201140704087800a17040438e2b032e38b2043c5bf0b821acc02a4083a49601d40418e1d1c8e36ec71c8dfd1caa0eb411787ff0e8a1d243fc876d05920a4c0438e568107492c03a8103065205dc00e818d00be020c02280e10375010e2df85bd0b82170c2d88461084203340e980e70086011404141d3800e455c0e840cd80aa033402b80e710fe011476b41d19c3a39543288e568397143c05540cd80ae0332073c05501ce01d40bb80db03773e4c094c7df1f35039e02b887f02f240fc7c880db804e120c318408d811a39d2027c0290fbe3b948288fa50c621d1c20140338b82013c01980db01cd040e169901081cf039c925824b01a626d2073ce15019e3b2206dc033009e031c230842108ca00142e185c10b7e16c42c580db01ce3b140678e0c81cf039c34192ed0fee040c7048e131b62378424081e8820701cc0678ec281cf015c76180cf1c11036e2c5924b0cee015c1e580db10fe4002019c04f018e1194230855d084200142e185c10b7a16fc2ca85b105c201e407381030066162c02a80750252016c05f81d11bfa391c70e8e5703760ad411787ff0bf2074c3a2866d0395074606d835080b73f4c3ef8e0c8067040c2ca82e1009e00cc7ed87df1c2900ce06384650b7a1704230855d00b600ca081c59505c21704081824b01b63912081c0e7018e11942e0858b1c72036c80140e78b2a0b842e080e7020638dc06d9000820716fc2e084f10b2a0b84073800500aa21fc06640e78b2a0b840638461084200142e185c10b7e16c402bc07309e2015c02a40d180e621fc359903e819b1acc7154057832e12046fd8e851c59015602b805480f301fc03c8446811b424c3ef90b880eb38bc82087df209501b6036887f00e641d2036ce51032e391202bc0571c82065c727405790fe01cc8394055a0fa42743ef8e58809f00142e181e30405013600285c3040500ce90991a7088d00c687986e90f3e0d3489d4023874a0ed4879913a800b008c02b80d3000a015c0278031004607fc2e185bd0b7e4bb411b804d006600c49768595234616f40028057009e008c0ff85c30b7e16c47078fdd1e823fa47bf8029005e3c240c2829b055e03340e840338b7e16f42e181ff004600c40278057000a4bb411b804d0b6200cc014805521920a447bb4055809e16c42df85bd0b8600c400292ed046e07fc0118057009a00cc014805507c21e4c3cd864b0e2a248c07385db00ee190c0b08f6680ab16fc2de85c303fe008c018804f00ae001497682370b2a468c026847b090a01547b3806d1e010156027848508f616c42df85bd0b8600c400292ed046e07fc01180570b2a468c02680330052033402a8fa91e0e01b60c28c4880ab00a42d8806c806737fc6f68e691caa00cc321807700a61d4c8be91af00da0f82026c5990b6201cc6ff8e0f1bda39a4019848107c21e4c32582d103ce) (ReplayFast.packedGroup 6 0x17a4024c05d234500a602480508033006402887070052068430080b318ba040423f875f0c7a128a00cc019055a00a200cc0b3009e0a1400c409b834200a200cc01918ba0404373902a80af00a462e810110bd013e02780298166317408080290c421f9402880490d2644dc40d90ff17a612ca028c0291019012619a81028053089402b809b0142317409880fb016600a409b804900a2027413e402981f6069c014827c814331740808131006e0d6204dc019016631740808b190ea100a60598c5d0262021404e80288033006404ac5e5008501be16b80f904864002014c33f0df500961d190fd04810066037802500520064112832f066a0364100809b062e02c41128c5d02620834315801d0d263a1c21e821c803302540508019018a026e62e8101013611fa062c65b01650286059828500330cec00c409598ba040419a82c280df00a40128317016601bc3eb80fb101a035c2ac82a106660ce43068801041e1e948e9866e80df31740808829004a00a418b80b300de181c55f881b21fe02542798a510e5d02562ac80b310020a1c150406f862e3174098806f04023a1a037c0b300de025402882a1050e03f2037c0b318ba04c4279872f04da1bea014c02518ba04c40808029040201bc7438b2501420e0c02b406f98ba0404037882918ba0404037847f004a026e19d87d280df00940378265009e1f8c778833300ad01be0128201000600a4059860d04ca40cc7db822d1d5a317409885f50bbe0aea014c5bd18ba04040148cb30c4a17fc537809a80533174080802918e6015a014c819169d009662e81310052080c012810300de0314123824503ae037c02b89cf054e1e5a062cc5d02021dfc61585ff01371f1402b406f820600a495b8c5d02021bb4098820300de091c0eb80df0b1e4bac3fe802a80df040c0598c5d0202080c0e3882901ae08d415040298406317409885c3005201bc04e836f258e17d440685df24ce457c18f803700ad01be0818c5d02620c3403781c7017e20340598c5d0262040441480d7046a183415090631fda1cd403b813d05d61e92037c0290b863174098881303c2039c00580090136037c8d580c50c7231740808131061a456c4f0806e8053317408087c30216317408087ed02620c347f690331cda1cd4404808f0df619c42aa842f10461ebc40381a7016631748b2802900d6194a085c10324ce014462e8131061a02cc080805701f602842aa860b05863fb4819828704ba1cbc1bc866e8207317408087c281f30b5c12180731c3502c62ac81a10f9e2b8c3af4075a26e454411c405781f603e41b98c5d0262040405986ed00ae1d4406180b10caa0a1c3e885590b52181c2ba8e87077e0754100831920cd015e07d80f906e601d402b8103034a1e3c251410381f202cc146805718ba203407d81310206128c300810b183a1d3a081c1a501f1015e02b80f981f6317409887a5034e1cbc07c8767026602cc31e804903ba035c37d80a7013a037a07cc0fb0ab20dfc0d387a5101a44d460e882d0cde441470586cb0f0619ac289846f022a4a2407c40fd8aaa140405940fb98ba040441440f998ba040409880f903be0f4a07cc05100ea02cc5b6881b21fe0bec0d28bd3034d03ce6f981631c69039e10182090076256206dc3310dd102c6061841080ab05f4003403780aa02c406d80f3006d02c60a280e701a203e428a834108ba2c141b881b50df205ec3508cc5016103e60a280f901a30ccc00180d081f32c641df40e781ce0d0464c895281cf05142328515160a0dc40da818d04f60a743508cc523450386039908681b70cc401b40d1817e16ac2fa40378dd600dc4a940cd8df20fac0f984a6817f000c8ae40b1a3462042034d1a301be1ba400d8d5280ab1454388404986fe207c41188070c161c82023cf63097e42ea017c5171ca2011c01790750a1a02c406a8e98805f055c014802f21524144001915d0bea42ec2f28fdb0092482c3ac8313017e01a2023ce5102ae031c80e804700aa41d401490a9000643cc13090b703fa01ac7ed4055877a11742c285170a2a220c456805506d642e2023d01d018e145c728815703063d8c023802f20ea1c0497990b101c23e92017c1851e3e060c7b18517215208047d2819b067200bc2fa8343217102fe159901c8163143438092f31f4a3a648588233049e022e44a808381060f1c058891d01160e142a481308163020c1e380bf0262245c47980cd121e068446e85150161033633491e2817f020c1e388f3026202fc487891b0a2202c205fc57721ee20b4882808b226e0684486914511b9022e098857906b60d741c683a50746242c479890f0aee1a6c04586e50dbe2474416910525c2245c2ad851108de151420982a31229022e0988341122e0c3c47983a51216001c528882d220a022c970891c811723cc1d2890b14a220bc38183a3121e04c42f380af0cd6106446e408391222444041890d0116245c23584f5019a1b3405f890f074a242c47984c922f220bc5f28006819b04c4372891d02460e8447940bf8106243436689e3121e04ac46e408b91222444041890d11e6246c07c81308107020c48e88b511e5020e04188dd026228b4487872511e5020e19284ff010609644794087864a03ea041c1310cd619d42f3891c80f7173491a4079842e21b413a407587420e54397406f8c5a)) (q (ReplayFast.packedGroup 6 0x232052c01b01b201d45748451054a173c276831b038a154414c86ab14790166028809901b201a406b80350a8214fc07e812b099e01d402bcd1f05a9014606c8d5300d2035c01a85410a7e0144095817b092611cc03a814d05a9014601a853f0c0e036403480d70c5202746a991a300721504234808500a2069c02b80a500b207aa052c45901790166034860700b20d3c5d6806d8732006202cc0891756155c35540578072036480280a500da01645da855700ad02961318223051a2eb45d4839920d901b627880850856153c3da87c9090e19ac167809100ae2edc1c98b5280af00e406e8085082a06e4836844d11b101462788039010a036403a851915d20a942e784ed099e153c1a7847d082a1ed421387c90cd61224167851b0ac605641468f46806b2abc0008607155e015c06b8353032600e406c806d003606146a980a5006a05bc25680b700a2010c0668343065604ea028c0e300a22042036c19301b201b405286e906a60d94126803901de17dc09480c3040200040ee86511ae901b600080d901321ba400281a90039015e557800106a60d6c06c83d7077645fc02b8099041d015e557835306ca064c06c80a5049a07541eb806d02f62abc0c8835322fe00e402b811922b60592036caaf06a60d940c980d9014a09340c883d722fe0d6c1dd803902e201d408d815f1906059410081d50a320524193806c82e30d4c1ad83d70776069c0ea836b0c5a365a0b2caaf238e01d202bc17b056100e606c844b25fa46c401c84450b2e03ec04980570216123c557835306ca07d40cc4067825213b202bc03901b211240fb840925fa112c2ca8597012607c40f78075236203740338e491ca630cc61a817102ca375c6f584a701d2047c058814f029a015c366829a80cf05e40338ee71f4e425c42487450ff20b248ab90be83ef112c2cb80930b2a11148d892fd23462aa408f812b08de076c1a9836503eb09346a941f181f6342c6848e1f203e21fc80991a31552018408f92730f4507be06c81010041079e06c865103c6112497e8039020210220f1c0d903c60f5c034832c83c703641e6809d095200648de81e19cca1f7c843405780ae0c6a0d4c33b0bed057e2a9801c80d30f5c03441518ada498a07fc1a1056e022407f8f268273057c0d48bc080d311840a8806901f2233c02181390c51054603480f9119e010c0a8881080d311840eb809d02a22044170806882a3181c8d88ce51ef246fc0f1816f001a002423081d7013a081400091a306060784010815083c73de405b41e1818a0f5c058870107aa1cea09cc2e1249604e406f41dda00a407c0398e1e83af027402140418082094a0e7c7df1cad072684d83e300e639320dfd153074643f202ac1870c6601520d5c5b5039e08cc3a287490c961fd444486350c29061e16d81868313047c42e84df020d05fe8528651214504fe0838460821b03f40f7408f929a023c4a0863d1221041e05081932279033608f8043017e17aa03fc46f03c501ee02180bf1181018e271854c80bf0c3c11f405d81fa008401b91a3013a004a028d24b0409004e028801303110146010883f02fe1014030833b0672003c92591a3082e08142ca811f027e13748d880e30752078c1a1805103c2002c0ae8545074e083a028c0e303ae0c1400f80df00fe076c1a340138042063419c833b002616842ca85e90bda17c40968205075200ec0f0801b0d1a01740868175020e0d8c048808f03560144305807b04a22eb202ec1bf0242047c0d884e8802700848d1818d06720084009801500120174031820523620ff402f812080f70ea4328846c80bf047c07d846f039205d4924801b00f5008640891b104160ce4199833b001e07d41e780210df204b40bf80cd021a07a404881b7049e0c142b492330435008640891b104160ccc19d800f03ea0ce40c488112362081402f81550376002c01c80df1592095c0f8802082ab04ec0aa83e90362079a010c05f079e20448d880c70376008401c80df093a077414583c304220e4408481f70cf20c3c7d64211879e0c2c32890a510fe39820eec1dd096a05da0fac607237e1c047bc809b00020034004886f03ba055408f84a4819b0e9c35f86f923ce234401e849703ea0d4c05880cd0a8a01fc03e80de841f0bc40db420d8e7e15320ffc3ad154e3a32017d0a9218a065c8434019805e00620fec2690031076e0ed801883eb4acc00c404d809a0062018c031003107ce1ce801883d33a5400c41e7875e00620f1d2a70031077e141801883bb0df400c41d3908a00620a5c14b003103be077801883770b9400c41b58f62006200bc017003103d607a8018815f02bc00c41a7960a00620cdc83d003106163cf801882fb219400c417ba11600620bbc255003105d63fb801882c70fd400c413d8bce006209bc4d1003104ce3a0801882632bbc00c412f904e0062095c341003102d605a80188253085400c4123a452006208fc5790031042e2bf80188207144400c41018a2e006207ec515003103ee2ad801881f31b9400c40d988ba006206bc58d003103162c480188167161400c40b18b060062050c55d00310276389801b119d026e2fe81f480eb210c00c405787322ba2028ca5f0c1629a2014c3df00522f846f9402982ea05a4781401980a231740148019020231ca014c057013600a403a874e809f) (ReplayFast.packedGroup 6 0x36400c83e7049500be000802101b200641f3802f00671944015402f8042036400c83e70799008600b801b800a4bac06f40178002017400b801b07ae00e4027401b81b200641f381dd002e017406c801907ce000401c830b0752194484280731cc1005e02e80d900320f9c00080670066008403a802f009a005c052801b06ed005e00280170185019e06c801907ce0192030ce5f21061f7c851405d81b2027402480d900320f9c034871e809f013c86d40198002455c00c8003009e165486d870100921c7a027d0e10ca240aa00cd1570b2a000406c83d700d2012400c8043009b0c2c02683610ca205fc0cb9084803346a4108828a80030004027805d00720062027c001009e0f5c01c90f30e3d0176879800080b3492c03c404f800200e4879805c8073001402740359c3e21fc809400180b2000401c80490033006400280d9004207bc07e83e707d216642cb800d08f200d202cc039000204a406c8263009201841eb8067003a07bc0494049800a012201cc0590166165406c809d00fa0f5c2d0827f000a04a408580390002098c048801d012703f407283f281230f5c09480d904c604e4052834f211d01f602c8101003101ae00281030a5201961eb871e80c3000402ec0d90042006202dc11f01f611bc55740598002006406c8005004214a41fd805c8033019c03a400181b2010c2cf800501be228c09480190166042c01c83d7013a17942f18001155e016c01583cd00b2001406c849f014606da02dc3d70166036404e85950b4209fc248818080b3036400281290166042c01c83d7013a178c2ca85a104c6092c1e681ff0402093c27682f1003a040413f4001800a03641a980011ab645fc1074035821602cc01a40398b3e16541f383eb091e00d60058009001e107c1654019808603642f085e30b2a00640a584a9025a0fac0b780b70012055419982fe8033031405881290086001406f80a701b2178c2cf859504c6006405d80b9005a107c5578469006a13b45348bbb003a0e8420a85730aae1c8c39c87bf033e114c0928399021a2f1a01ac00501be036405d802d018a02c42cf80b9083e2abc23480a701b204a4276801d04c606942ab8a8b082a15cc3ae852b10661c14433845307322a6401b86e0803301c493c8085093e069415b4005800a042c01c811f00321a0c05884a880330014058810b0031001600280b3018a00e401a8057895201462f18042806b02cc06280198072004e73280e12189001606c8005012601f42cf801307ae00641ff864302ba0ff40988015001205f403a811b05a90066002801307ae024c2cf803900861c7a009c0930b3e00e400980431021004e049859f0b2e036497b809b00fa00e406e815d24960ff40308279047645741d481dd00ae016400e40058026014401a85410a7e00e406e80430bc6177c2f28279000a03c400c807500b60f5c2678099079a092c0e0802b0ca20d2a02dc0dd008617942ef85e300720364063806f065a02142fc865100d6098c17a80b50a1e33440b3810904023e6a00cc035000a037400980430bca177c2f185a100a200e40ab801907ae078c03280850bf2016c035c08500de09e40358279017a21fc76c8cd1012102f66db8e09089e1752035d06b1dae0c3c05e405b8072021406c826300de037413c80c7069e0bd405a80d100e601ac02d40d19c8e36e405ec2df04be2d042378b3c816b09e40cb87df19a236ec048c44f166d02160e483e3032e073a032c03900de079c0e483e3032e1f7c0e8401981ae05ec8f7400581ba004c02185e50bbe09e42f18595017e00d401c8005021a034400c817b1de2092c01581e702e60d241094019807203641eb81b10386062c0c680910676086a002c0130086179406e85e300ca177c13c8051006a00e406c807500320f5c0d8832d0abe0c14002812f0c6d006600c80750026010c2f280dd0bc6019402880350a8214fc06c80d70a32126c24984730da605b41828004803301d400980430bca03742f1806500a200d429f80d908de22dc03d830507ae0bf40028b7f02d9004e00c83d7006a150429f8013026e0212052c0d90b9e13b43058450813303641de814f060205341dd83831aa5004e009801907ae021601c871e802700641eb801300ea00d42a0853f07fe0ff48d285a1002a11e424982d48033004c03a8051006a00e41d481dd1022006420b927b0f16015e2af86510252168a00cc039102203640d8846f09ba2dfc0b7401380a200d401c80d90032035c0d888112496015c0428479082e08a40b78013031a1264160818501b5021606c8059806e004a02bc59908e211d40e1401980720f5c02b85a10262006202bc0fd02020f5c01c8479002a469400cc1e10031014601a803901ba03640638069013a035c02c805107560ef407a8129246e0214314838300ae055c0d381310306058c0158173056e0f640dc84070c6a04d202bc0d90c52026403a80690c520e0c1dd83a30a8214fc02b812b0926053c16a405793b601a48f78056810b00d406c806901ae0164028809d01ea48dc1de8541003604f424891c10b8a0b3405a833701fe01d202cc0d903ad0146028801b01b201a4303803508d2021402c80a502f601d457484510b9e0c6c20a855502a1029606c809d07fa006c4ed8247049201a4303846908f203b42e980390036021467080a506d6))) (q (q (ReplayFast.packedGroup 6 0x26000803f0012011c728816900f6012440780bf001901260058104808f13040234009808e00248d590a0808f015c00085c124f210f4091805100f602fc0068270807f3dd401f80511ec500fe7ba801b084232dc65c8df310fe1f7c0018f6d1eb6042c2248153087a43cc1548e7b0bca00547bd803f1e8606ac79b403b898a12ec7b64035806a18cc03240358c660da2012c80f027a0a22011d23d24a6056a00fc01f017e43cc07e800b0002203c34c802300aa363a011c00b01fa00044078699003e010c2d08051000602fc08080b307ae042c2308017078a012200fc00107ae002c07e880f030e01b4005880f0452102a00cc00b001e0b7c02f880f00c6044c08f806a8023002c4078c95030d003602390a08017002c1eb8ef08017008c499800b00320042005c0230016000400c80350d4e0032005c019006a1a9c29d8539004a008c00080b100161e2c93d843d00e2013c1a490f080330cc41de80b1004a0cc40c78ea9007a06340748121092e050400f824106aa000409f4011804600d4000923b00b60172006c00d003200441b34025806a008c408923b1265008e01d802306620254012402380a200d419d80010076010c87985e5004601c403a801106ce42d4738887f21a100ee01a86a7066209040c7818d07060c2475480e6806b03f401a803b067603f406680430bca11dc00282030fe6063a01ad2cf0069018e07e811f00fe0f94035403b8676003c07e811f031e06340a1803b00ce0e042e4801b0142041c0d384dd00e620441ab82e8807700ec07e818d031e02bc31680e9024200f40318810807701dc07e818d031e03a4007811f0076044c035403b824200f401d88112496081a039c0fd031e06340a185c902220e040a2800f00f201cc0c4820c80f3064c08f881109ba138c062854d01d6020203bc0fd031a05140c780731022138c2a680eb09ba050c007811f01f6045408982f7032601dc040838315ca082a03bc0fd00e62044678820880e703f40c68145031e192401e854d00e6045446b8077074a07e203bd1470cad01ce01e88d707dd00d600080710002030475480c300ce01cc00890231d9e0c3c01a4073a28a0d5c19b80010702019c03b82e900e501de19b8001000e45141c6835701820ef407c8ea901860e040338077182e303c16c80f7038e01e476a8ef70d663baa03cc3bd01f202a436e882d06be156411a8389010501de19b83bd01f2030c03390d120ca1acc86f814721dd01d635390231ff21ac481b407380e20cdc1de8375066e030c039818d028646ac042407381860cdc82c86b1217d01c618386da80d7062413540698dd2035a033c101022a0ce40c74065835a099a030c675010d0176407819b0511011623780cd0089016e35386990033006486140218e3a0082024c431155d0116081804900fe011423780fb023e2abc219829b020605d440880012346134c0978040808b05d4340846f020603ec0878689022e047c0668811008a2abc024cc331aca01cc69b40458836107411083fb003d00d6457852080630004060402f8002010200ac015000200bc1e7806108c2032c0108f25087e06547514021801e02cc085924f007a128421882a9155e166401080ed01fa11e2017c015006200bc196403391c604bc47840318066005402280d500021dac024805b002a00cc22480cb08c21b6c21880350162076c02e80430bca00c424a92f3117608c4045405d808617948b8802301160804118405b802a0eca024d26507ae005401987ef008b1124749887f1d3a0f5c7564035a16221fc86640338066005419683cf089230e40658045006a02c473640459b4e06546ec4035808a0af2019c3d71cd9008601e8d1e802b00541e8805107520f5c86d4015803600d4019804900a200549258fe50142032c00090bd0862008403b805b082e09c425f8f6e80b7032c25b811f0a8a13747b782f300a61d5c20087fb0d5a3c948f390d68093014484140398206312200dc00108c1002e554811f003606ec0058009234605742ca83e7094a06d201acd731a7a170445040339c7a397c2e085e300660f741f540338b8230e40658683235600241f6843103bd00b627080210bda08a400d91a3001206ea010c0a10862076200ac0cb0029006e20786f8802b02cc085843100362abc26691a507fa005466b40199cc621fc8534017a12a42ec3ef8e76801b00d480f400588de0332000c001000a036406f8019001a005c01683d7004200cc125402181b2000400c800d000a037c00b802d0042010c04e802f87ae0f32016c06f095201a40264021800a037c00b800d0042204200bc017000a036402485290872167c451805a804300340358016801b0064000800d0b2a17042e3804900420f5c027400d8032001406f80170002036409683eb0016002400688a302ba122c2cf802d07ae010c027402d9a5e447c010c211006a0c2a006c00501b20fac004802d025a005c02d801b016e05bc006833302a9003606c812d002e00141f58009005a006c006805b029a05ba00dc0fb0216123c5574019a1e600e400280df01b2006c13982052362006200dc039000a037c06c9233003201c41f5401980ca204200bc01721e6006406c809d0086005a00cc017003600841eb80d900320f9c000802f009b0cb43288084805f0f5c06c801907ce01ba010c02f0042) (ReplayFast.packedGroup 5 0x257a00ac001078e242403088f680130cbc1eb83bc800b00141eb80010206002c366800909b2047414b8f290086179401140058026028406b8001000e002c07c800511e2236c2ac88e717a620b4882916b1d522382002c0f90a1e3aa400a832f0002002c829800502d500560008325034223da007c01301f2002c081846f0fce0112006c001002a00344a080011242001c47d8a51106644044188765105e1c0c2bb894d110e0b9c4888127002e238a006c0010016003436d80c3001e0094002800380f60144001924307da0212012c001018242fc0e58eec801f000406186db001e0f5c218800921220ffc013400f801a003c05083d70012364c267401580020054012800b128223ec02a8577076220bc014c703002f004c00080a1003e035c00586e90d3644e43358aa30d6a0c5c00c8016804b000410b8007008200d48a483a5001a2e8c0e9838303f6456489590f300b205dc012863f0c0e093497983d7102100960008909034223c200ac001000e00940208035011600541d88831100e194c303860d034200ca00ac001000e236c47f88f90c7a143c2b9839b06421a6c48480150d71009600080070016253447d8bd31062201c41787030c6624444a0808f06f61a6c32c86530c0e089c216893100ce0b1c02f8f30801b00041b3800c80470cbc0df40218ade08f200bc01f0319004e00080170046001c009800b006a0082011c11f002606b40244021823e004c024869909fe042c0f940178002047c009873700910056335813c80270004017811f003e203c02a869905be07ca006c00d0002012400981ad14ad004e0008736801b002c0a786a70092143c7b583d7007d002601f8009003e000400685950026008422582d503ca00543b58051017e179401a8f2f1fe242dc87887291ce5005600f80210629004e004801f002607940068001002a1c7c2f4803521c10056004801f00260794000805121e600d40154013801a16542d08009007e0b5400a8051017e43cc2f280170056058472280f31ca2385410082cd098a06f417980531c0a023401187530b76197c162400d8012007c01f8043001a1c7c170801305aa0ff401c91a2802b058473240139cca3bbc067819d03f900360048043003e008416a801d087e0c52004c009218a002400680131cca21fc85440139b02004c007802c801b00940048013000200fc87384bf001a047c27587a325e61c042868015249639947d98ea71fce16d4119809e804b002428790c48013000400483f10952011c01491e7007a33e40f4802505de00ea023c0090002011c03d800d007700ec05f90d4808f0024000803f097a01ec006c049101d)) (q (ReplayFast.packedGroup 4 0x43cc026806e80034ba4000801f00321504005801d0092033421f8d65006a0732000c019003e002c0f2898300260224015898d25c2000440d800521fe25d43f583c1003e002c003801c8027007c024846f001600740508045086e004a019c0190066005450a403582060112002d1550009004e0098aae8003000401a40118002004201dc00100a900e600082ec806702b4002402d8002203a015c0130335009e91c80048047000405540218192001200fc1ad000900660d18004802f06cc0024015851e0012004c0d30009001e04b9148800b006c00080050756061c00a8009000200140038c4b1062201c41787030ae618cc00b81af21ea236c47a804b0ca60a34303808b17ba44e447b866b06462a8c35b86bd11f21a5400c8684802f06940024015802a007c0008021000e00141d58253006e061c6258573105e1c0c011801711f1008e0008037000a0eac00b82188043000400288910002001c14683ab0096061a004c013001200141d580a100d1007e0d78004802b000400a83c7073200140d28021011100560008005034a23fa006c8310e0a0aaa004c001003e00141d58040800b0004006800500120f1c003894d079223ea004c001001a001401b8040800b004c0008005078e012427f800903363aa400a8001000e0e841e483db1166) (q (ReplayFast.packedGroup 3 0xb401b8017149d001600f801900020014016801712fa29a4530803b00220e648a580090019001600b801f003200044be8a69003600dc5308a4f229615cc4ab882f005200ca001c02f0003007c00c800b13060794000863307ae00e44ba8015000a0e5c4c6838d0265000600c801f000e002c0f280491306000406690f308de0224187863300063bac0f680228003007c00c800b000e260c0f28001003a0124009830f0112003c4c68633000a18fc4ba860722e2030c01240139ca63b9c0108e9a800f007c00c800b03ca029c0008983006200ac4c68633004e18fc46989748003007c005801d03ca10fc22180011022) (ReplayFast.packedGroup 0 0x10032000c002869b0d32)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30461 : (runProg 6 (evenMask 217) (s30461,get4 s30461 0) p30461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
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
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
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
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h52 h60 h63 h64 h68 h78 h79 h80 h84 h88 h100 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s30461 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3826,(R Z7643 u88 88),(R u1 Z3 1)⟩,⟨(R u84 Z1030 84),(R Z5038 u120 120),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5833 u103 103) u120 120),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2719 113),(R Z6802 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4319,(R Z7753 u64 64),(R u65 Z239 65)⟩,⟨Z1203,(R (R Z5281 u79 79) u120 120),Z1203,Z1203⟩,⟨Z2150,(R Z6168 u64 64),Z2150,Z2150⟩,⟨Z2982,(R Z6972 u88 88),Z2982,Z2982⟩⟩,⟨⟨Z475,(R Z4777 u79 79),Z475,Z475⟩,⟨Z1392,Z5501,Z1392,Z1392⟩,⟨Z2253,(R Z6458 u88 88),Z2253,Z2253⟩,⟨Z3331,Z7183,Z3331,Z3331⟩⟩,⟨⟨Z595,(R Z4928 u79 79),Z595,Z595⟩,⟨(R u93 Z1527 93),(R Z5666 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2467,(R (R Z6670 u52 52) u64 64),Z2467,Z2467⟩,⟨Z3591,(R Z7500 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z35,Z3876,(R Z7668 u88 88),Z35⟩,⟨Z1091,(R Z5217 u79 79),Z1091,Z1091⟩,⟨Z1924,(R (R Z5982 u68 68) u88 88),Z1924,Z1924⟩,⟨Z2780,(R (R Z6824 u68 68) u88 88),Z2780,Z2780⟩⟩,⟨⟨(R Z295 u78 78),(R Z4516 u100 100),(R Z7781 u64 64),(R Z295 u78 78)⟩,⟨(R u29 Z1267 29),(R (R Z5308 u79 79) u120 120),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2177,(R Z6246 u88 88),Z2177,Z2177⟩,⟨Z3045,Z7020,Z3045,Z3045⟩⟩,⟨⟨(R Z510 u78 78),Z4815,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u60 Z1423 60),(R (R Z5543 u100 100) u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2298 45),Z6500,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3385,Z7274,Z3385,Z3385⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z4968,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5711 u100 100),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2512 113),(R Z6721 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3645,Z7535,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4033 u120 120),Z7690,(R Z87 u68 68)⟩,⟨Z1131,(R Z5238 u79 79),Z1131,Z1131⟩,⟨(R u104 Z1965 104),(R Z6022 u68 68),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u63 Z2807 63),(R Z6845 u68 68),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4615,(R Z7820 u52 52),(R (R Z350 u79 79) u103 103)⟩,⟨Z1332,(R Z5444 u100 100),Z1332,Z1332⟩,⟨Z2204,Z6362,Z2204,Z2204⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7091,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z546,Z4838,Z546,Z546⟩,⟨(R u29 Z1469 29),(R Z5573 u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2324 109),Z6556,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3467,Z7327,Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4992 u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5734 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2551 113),(R Z6744 u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3684,(R Z7569 u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4207 u79 79),Z7725,(R u65 Z129 65)⟩,⟨Z1160,(R (R Z5260 u79 79) u103 103),Z1160,Z1160⟩,⟨(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),Z6082,(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120)⟩,⟨(R Z2916 u61 61),(R (R Z6870 u52 52) u68 68),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u1 Z408 1),Z4738,(R (R Z7839 u52 52) u64 64),(R u1 Z408 1)⟩,⟨Z1359,(R Z5468 u100 100),Z1359,Z1359⟩,⟨Z2232,Z6410,Z2232,Z2232⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7138,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 Z570 16),Z4883,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1494 93),(R (R Z5613 u100 100) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2360 109),Z6596,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3531,Z7365,Z3531,Z3531⟩⟩,⟨⟨Z934,(R Z5016 u100 100),Z934,Z934⟩,⟨Z1737,(R Z5772 u100 100),Z1737,Z1737⟩,⟨(R u113 Z2603 113),(R Z6766 u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3758,Z7615,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R Z7648 u88 88),(R u65 Z19 65)⟩,⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),Z5045,(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨Z1822,(R Z5848 u120 120),Z1822,Z1822⟩,⟨Z2737,(R Z6808 u68 68),Z2737,Z2737⟩⟩,⟨⟨(R u14 Z261 14),(R Z4340 u103 103),Z7759,(R u14 Z261 14)⟩,⟨Z1211,(R (R Z5287 u79 79) u103 103),Z1211,Z1211⟩,⟨Z2158,(R Z6186 u88 88),Z2158,Z2158⟩,⟨Z2992,(R Z6986 u52 52),Z2992,Z2992⟩⟩,⟨⟨Z483,(R Z4782 u79 79),Z483,Z483⟩,⟨Z1406,Z5514,Z1406,Z1406⟩,⟨(R u60 Z2258 60),(R (R Z6470 u52 52) u88 88),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3339,Z7222,Z3339,Z3339⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R Z4932 u79 79),(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨(R u93 Z1533 93),(R Z5676 u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u104 Z2475 104),Z6678,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3613,(R (R Z7506 u52 52) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R (R Z7672 u64 64) u88 88),(R u1 Z39 1)⟩,⟨Z1102,(R Z5223 u79 79),Z1102,Z1102⟩,⟨(R Z1946 u40 40),(R Z5992 u68 68),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2784 u120 120),(R (R (R Z6828 u64 64) u68 68) u88 88),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z308,Z4528,(R (R Z7786 u52 52) u64 64),Z308⟩,⟨(R u93 Z1293 93),Z5422,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2182,Z6266,Z2182,Z2182⟩,⟨(R Z3049 u124 124),Z7028,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z519,Z4820,Z519,Z519⟩,⟨Z1440,(R (R Z5547 u100 100) u120 120),Z1440,Z1440⟩,⟨(R u45 Z2306 45),Z6520,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3427,(R (R Z7282 u52 52) u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u16 Z783 16),Z4973,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5717 u103 103),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u113 Z2516 113),(R Z6728 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3653,Z7547,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4056 u79 79),(R Z7696 u64 64),(R u1 Z91 1)⟩,⟨Z1141,(R Z5242 u79 79),Z1141,Z1141⟩,⟨Z1989,Z6030,Z1989,Z1989⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z6850 u52 52) u68 68),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z354,(R (R Z4635 u103 103) u120 120),Z7824,Z354⟩,⟨Z1343,(R Z5450 u120 120),Z1343,Z1343⟩,⟨Z2212,Z6374,Z2212,Z2212⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7106 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z558,(R Z4845 u120 120),Z558,Z558⟩,⟨(R u29 Z1477 29),Z5587,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2331 45),(R Z6568 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3491,(R Z7336 u88 88),Z3491,Z3491⟩⟩,⟨⟨Z900,Z4996,Z900,Z900⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5741,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2555 113),(R Z6748 u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3710,Z7588,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4215 u79 79) u100 100),Z7730,(R Z162 u20 20)⟩,⟨Z1167,(R (R Z5264 u79 79) u120 120),Z1167,Z1167⟩,⟨Z2083,(R Z6100 u64 64),Z2083,Z2083⟩,⟨(R u113 Z2939 113),(R Z6875 u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4744,Z7843,(R u65 Z434 65)⟩,⟨Z1368,Z5474,Z1368,Z1368⟩,⟨Z2238,Z6424,Z2238,Z2238⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z7153,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z574,Z4889,Z574,Z574⟩,⟨(R u93 Z1499 93),(R (R Z5628 u103 103) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2384 45),Z6634,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3545,Z7379,Z3545,Z3545⟩⟩,⟨⟨(R Z959 u20 20),Z5022,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1760 u100 100),(R Z5781 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2613 113),(R Z6772 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3763,Z7624,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R Z7653 u88 88),(R u65 Z23 65)⟩,⟨(R u29 Z1050 29),(R Z5209 u79 79),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z5956 u68 68),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨Z2751,(R Z6814 u68 68),Z2751,Z2751⟩⟩,⟨⟨Z270,Z4388,(R Z7765 u64 64),Z270⟩,⟨Z1221,(R Z5293 u79 79),Z1221,Z1221⟩,⟨Z2165,(R Z6212 u52 52),Z2165,Z2165⟩,⟨(R Z2996 u124 124),Z7002,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z499,Z4802,Z499,Z499⟩,⟨Z1410,(R Z5524 u103 103),Z1410,Z1410⟩,⟨Z2269,(R Z6480 u88 88),Z2269,Z2269⟩,⟨Z3353,(R (R Z7237 u64 64) u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4956 u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1555 29),Z5688,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2497 49),Z6696,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3620,Z7522,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3884,(R Z7680 u88 88),(R u1 Z44 1)⟩,⟨Z1111,(R Z5228 u79 79),Z1111,Z1111⟩,⟨(R u104 Z1951 104),(R Z6004 u68 68),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u63 Z2792 63),(R (R Z6833 u52 52) u68 68),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z317,(R Z4556 u100 100),(R Z7790 u64 64),Z317⟩,⟨Z1309,(R Z5433 u100 100),Z1309,Z1309⟩,⟨Z2186,Z6280,Z2186,Z2186⟩,⟨(R u60 Z3062 60),Z7055,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z529,Z4827,Z529,Z529⟩,⟨Z1445,(R Z5559 u103 103),Z1445,Z1445⟩,⟨(R u109 Z2315 109),Z6536,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3455,(R Z7291 u64 64),Z3455,Z3455⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z4979,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨Z1639,(R Z5721 u120 120),Z1639,Z1639⟩,⟨Z2522,(R Z6735 u68 68),Z2522,Z2522⟩,⟨Z3671,(R Z7551 u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4087,(R Z7704 u64 64),(R u1 Z101 1)⟩,⟨(R Z1145 u88 88),(R (R Z5248 u79 79) u100 100),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1998 u40 40),Z6050,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2844,(R (R Z6855 u64 64) u68 68),Z2844,Z2844⟩⟩,⟨⟨Z359,(R Z4679 u120 120),Z7828,Z359⟩,⟨Z1348,Z5457,Z1348,Z1348⟩,⟨Z2220,Z6382,Z2220,Z2220⟩,⟨Z3195,(R Z7115 u88 88),Z3195,Z3195⟩⟩,⟨⟨Z562,Z4853,Z562,Z562⟩,⟨(R u93 Z1486 93),(R Z5598 u100 100),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2335 45),(R Z6580 u52 52),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3498,Z7344,Z3498,Z3498⟩⟩,⟨⟨(R Z907 u20 20),Z5003,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1712,(R Z5756 u100 100),Z1712,Z1712⟩,⟨Z2575,(R Z6754 u68 68),Z2575,Z2575⟩,⟨Z3719,(R Z7596 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4231 u79 79),Z7737,(R Z166 u20 20)⟩,⟨Z1173,(R (R Z5270 u79 79) u100 100),Z1173,Z1173⟩,⟨(R u109 Z2115 109),(R Z6122 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2952,(R Z6879 u68 68),Z2952,Z2952⟩⟩,⟨⟨(R u65 Z447 65),Z4749,(R Z7851 u64 64),(R u65 Z447 65)⟩,⟨Z1377,(R Z5483 u103 103),Z1377,Z1377⟩,⟨Z2242,Z6434,Z2242,Z2242⟩,⟨(R (R Z3316 u120 120) u124 124),Z7163,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R u16 Z578 16),Z4896,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5643 u120 120),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2395 45),(R Z6654 u52 52),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3563,(R Z7384 u52 52),Z3563,Z3563⟩⟩,⟨⟨(R u84 Z969 84),Z5027,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1765,(R Z5798 u120 120),Z1765,Z1765⟩,⟨(R u113 Z2617 113),(R Z6776 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3774,(R Z7629 u64 64),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,(R Z7657 u88 88),(R u65 Z27 65)⟩,⟨(R u93 Z1076 93),(R Z5213 u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1894,(R Z5974 u68 68),Z1894,Z1894⟩,⟨Z2769,(R (R Z6819 u68 68) u88 88),Z2769,Z2769⟩⟩,⟨⟨Z285,(R Z4476 u100 100),Z7777,Z285⟩,⟨(R Z1227 u20 20),(R (R Z5299 u79 79) u120 120),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2172,Z6222,Z2172,Z2172⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7008 u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R Z506 u78 78),Z4808,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1414,(R Z5532 u100 100),Z1414,Z1414⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R Z6490 u64 64) u88 88),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3372,Z7250,Z3372,Z3372⟩⟩,⟨⟨(R u16 (R u14 Z686 14) 16),Z4960,(R u16 (R u14 Z686 14) 16),(R u16 (R u14 Z686 14) 16)⟩,⟨(R u29 Z1565 29),(R Z5703 u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2508 113),(R Z6708 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3639,(R Z7530 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3983 u79 79),(R (R Z7684 u64 64) u88 88),(R u65 Z68 65)⟩,⟨Z1119,(R Z5233 u79 79),Z1119,Z1119⟩,⟨Z1960,(R Z6012 u68 68),Z1960,Z1960⟩,⟨(R u63 Z2801 63),(R Z6841 u68 68),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z329,(R Z4591 u103 103),(R Z7795 u64 64),Z329⟩,⟨Z1327,Z5438,Z1327,Z1327⟩,⟨Z2191,(R Z6292 u64 64),Z2191,Z2191⟩,⟨(R (R u60 Z3075 60) u64 64),Z7064,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z536,Z4832,Z536,Z536⟩,⟨(R u84 Z1453 84),(R Z5564 u103 103),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2320 109),(R Z6548 u52 52),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3462,(R Z7320 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u16 Z802 16),(R Z4983 u103 103),(R u16 Z802 16),(R u16 Z802 16)⟩,⟨(R Z1655 u80 80),(R Z5727 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2531 49),(R Z6739 u68 68),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3677,(R Z7563 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4115,(R Z7719 u52 52),(R u65 Z125 65)⟩,⟨Z1149,(R Z5253 u79 79),Z1149,Z1149⟩,⟨(R Z2002 u40 40),Z6066,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R (R Z2865 u40 40) u52 52) u64 64),(R Z6866 u68 68),(R (R (R Z2865 u40 40) u52 52) u64 64),(R (R (R Z2865 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R u16 Z367 16),Z4704,(R Z7835 u52 52),(R u16 Z367 16)⟩,⟨Z1355,(R Z5464 u100 100),Z1355,Z1355⟩,⟨Z2225,(R Z6398 u64 64),Z2225,Z2225⟩,⟨Z3209,Z7130,Z3209,Z3209⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4864 u100 100) u120 120),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1490 93),(R Z5604 u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6588,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3505,Z7360,Z3505,Z3505⟩⟩,⟨⟨(R u84 Z922 84),Z5010,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1730,(R (R (R Z5764 u100 100) u103 103) u120 120),Z1730,Z1730⟩,⟨(R u49 Z2589 49),(R Z6759 u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3737,Z7601,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4239 u79 79) u120 120),Z7749,(R u65 Z221 65)⟩,⟨(R Z1197 u88 88),(R (R Z5275 u79 79) u100 100),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2133,(R Z6148 u52 52),Z2133,Z2133⟩,⟨(R u60 Z2962 60),Z6925,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u14 Z460 14),(R Z4772 u79 79),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1383,(R Z5490 u120 120),Z1383,Z1383⟩,⟨(R u60 Z2248 60),(R Z6450 u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3320,Z7168,Z3320,Z3320⟩⟩,⟨⟨(R u16 Z583 16),(R Z4924 u79 79),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 Z1507 29),Z5657,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2409 109),(R Z6662 u52 52),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3574,Z7390,Z3574,Z3574⟩⟩,⟨⟨Z988,(R (R Z5032 u103 103) u120 120),Z988,Z988⟩,⟨Z1791,(R Z5812 u120 120),Z1791,Z1791⟩,⟨(R u49 Z2682 49),(R Z6796 u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3818,(R Z7639 u88 88),Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3827,(R Z7645 u88 88),(R u1 Z8 1)⟩,⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),Z5040,(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨(R Z1815 u100 100),(R Z5839 u120 120),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2726 113),(R Z6803 u68 68),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z244,Z4328,(R Z7754 u52 52),Z244⟩,⟨Z1204,(R Z5283 u79 79),Z1204,Z1204⟩,⟨Z2151,Z6170,Z2151,Z2151⟩,⟨Z2989,(R Z6973 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u14 Z476 14),(R Z4778 u79 79),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1394,(R Z5504 u120 120),Z1394,Z1394⟩,⟨(R u60 Z2254 60),(R Z6460 u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3333,(R Z7187 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z601,(R (R Z4929 u79 79) u103 103),Z601,Z601⟩,⟨(R u93 Z1528 93),(R Z5667 u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u104 Z2469 104),(R (R Z6672 u52 52) u64 64),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3593,(R Z7502 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,(R Z7669 u88 88),(R u1 Z36 1)⟩,⟨Z1095,(R (R Z5218 u79 79) u120 120),Z1095,Z1095⟩,⟨Z1934,(R (R Z5984 u68 68) u88 88),Z1934,Z1934⟩,⟨(R Z2781 u120 120),(R (R Z6825 u68 68) u88 88),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z296,Z4519,(R Z7782 u52 52),Z296⟩,⟨(R u93 Z1281 93),Z5418,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2178,(R Z6248 u88 88),Z2178,Z2178⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7022 u52 52),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4816 u100 100),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u60 Z1426 60),(R Z5544 u100 100),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2299 45),(R Z6512 u52 52),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3405,(R Z7277 u64 64),Z3405,Z3405⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R Z4969 u100 100),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨(R u93 Z1580 93),(R Z5712 u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2513 113),(R Z6722 u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3647,Z7536,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z88,(R Z4035 u120 120),(R Z7691 u52 52),Z88⟩,⟨Z1138,(R (R Z5239 u79 79) u103 103),Z1138,Z1138⟩,⟨(R u104 Z1966 104),(R Z6024 u68 68),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2810,(R Z6846 u68 68),Z2810,Z2810⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4627 u103 103),(R Z7821 u52 52),(R (R Z351 u79 79) u103 103)⟩,⟨Z1333,Z5445,Z1333,Z1333⟩,⟨Z2205,Z6364,Z2205,Z2205⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7097,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z547,(R Z4839 u100 100),Z547,Z547⟩,⟨(R u29 Z1470 29),(R Z5577 u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2326 109),Z6558,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3469,(R Z7331 u64 64),Z3469,Z3469⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4993,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5736,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2552 113),(R Z6745 u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3688,(R Z7571 u88 88),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4211 u79 79),(R Z7726 u64 64),(R u65 Z130 65)⟩,⟨Z1161,(R Z5261 u79 79),Z1161,Z1161⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),Z6086,(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,⟨(R u113 Z2921 113),(R (R Z6872 u52 52) u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4740,(R Z7840 u52 52),(R u1 Z420 1)⟩,⟨Z1360,(R (R Z5469 u100 100) u120 120),Z1360,Z1360⟩,⟨Z2235,Z6412,Z2235,Z2235⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7139 u52 52),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u16 Z571 16),Z4884,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1495 93),(R Z5615 u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2361 109),(R Z6600 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3536,(R Z7369 u64 64),Z3536,Z3536⟩⟩,⟨⟨Z936,(R (R Z5017 u100 100) u120 120),Z936,Z936⟩,⟨Z1755,(R (R Z5775 u100 100) u120 120),Z1755,Z1755⟩,⟨(R u113 Z2604 113),(R Z6768 u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3759,(R Z7617 u64 64),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3840,(R Z7649 u88 88),(R u65 Z20 65)⟩,⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),(R Z5047 u120 120),(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨Z1827,(R Z5858 u120 120),Z1827,Z1827⟩,⟨Z2748,(R Z6809 u68 68),Z2748,Z2748⟩⟩,⟨⟨(R u14 Z262 14),Z4352,Z7760,(R u14 Z262 14)⟩,⟨Z1215,(R (R (R Z5288 u79 79) u103 103) u120 120),Z1215,Z1215⟩,⟨Z2159,Z6194,Z2159,Z2159⟩,⟨(R Z2993 u124 124),Z6987,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z488,Z4799,Z488,Z488⟩,⟨Z1407,Z5516,Z1407,Z1407⟩,⟨(R u60 Z2259 60),(R (R Z6472 u52 52) u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3341,(R Z7231 u88 88),Z3341,Z3341⟩⟩,⟨⟨(R Z615 u68 68),(R (R Z4933 u79 79) u120 120),(R Z615 u68 68),(R Z615 u68 68)⟩,⟨(R u93 Z1535 93),(R Z5681 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u104 Z2478 104),Z6682,(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3614,(R Z7508 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R (R (R Z7677 u52 52) u64 64) u88 88),(R u1 Z41 1)⟩,⟨Z1106,(R Z5224 u79 79),Z1106,Z1106⟩,⟨(R Z1947 u40 40),(R Z5994 u68 68),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2785,(R Z6829 u68 68),Z2785,Z2785⟩⟩,⟨⟨Z309,Z4532,Z7787,Z309⟩,⟨(R u93 Z1299 93),Z5424,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2183,(R Z6270 u52 52),Z2183,Z2183⟩,⟨(R (R Z3050 u124 124) u127 127),Z7029,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z522,Z4821,Z522,Z522⟩,⟨(R u84 Z1441 84),(R Z5549 u100 100),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6528,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3451,Z7285,Z3451,Z3451⟩⟩,⟨⟨(R u16 Z787 16),Z4974,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1606,Z5718,Z1606,Z1606⟩,⟨(R u113 Z2517 113),(R Z6729 u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3654,Z7548,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4074,Z7698,(R u1 Z92 1)⟩,⟨(R Z1142 u88 88),(R (R Z5243 u79 79) u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1994,Z6034,Z1994,Z1994⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z6851 u68 68),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u16 Z355 16),(R Z4643 u103 103),Z7825,(R u16 Z355 16)⟩,⟨Z1344,Z5452,Z1344,Z1344⟩,⟨Z2214,Z6376,Z2214,Z2214⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7108 u88 88),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z559 u79 79),(R Z4849 u100 100),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5588 u100 100),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2332 45),Z6574,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3493,(R Z7340 u88 88),Z3493,Z3493⟩⟩,⟨⟨(R Z904 u20 20),Z4997,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5743 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6750 u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3712,Z7590,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z163,(R Z4219 u79 79),Z7734,Z163⟩,⟨Z1170,(R Z5266 u79 79),Z1170,Z1170⟩,⟨(R u45 Z2084 45),Z6102,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2946,(R Z6876 u68 68),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z440 65),Z4745,Z7844,(R u65 Z440 65)⟩,⟨Z1369,Z5476,Z1369,Z1369⟩,⟨Z2239,(R Z6426 u52 52),Z2239,Z2239⟩,⟨(R (R Z3313 u124 124) u127 127),Z7154,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z575,(R Z4890 u120 120),Z575,Z575⟩,⟨Z1500,Z5633,Z1500,Z1500⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6636,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3546,Z7381,Z3546,Z3546⟩⟩,⟨⟨(R Z960 u20 20),Z5023,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1761 u100 100),(R (R Z5784 u100 100) u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2614 113),(R (R Z6773 u52 52) u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3765,Z7625,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R (R Z7654 u52 52) u88 88),(R u65 Z24 65)⟩,⟨(R u29 Z1057 29),(R Z5210 u79 79),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1871,(R Z5958 u68 68),Z1871,Z1871⟩,⟨Z2754,(R Z6815 u68 68),Z2754,Z2754⟩⟩,⟨⟨Z276,Z4404,(R Z7767 u64 64),Z276⟩,⟨(R Z1222 u20 20),(R (R Z5294 u79 79) u120 120),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2166,Z6214,Z2166,Z2166⟩,⟨(R Z2998 u124 124),Z7004,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z500,(R Z4803 u100 100),Z500,Z500⟩,⟨Z1411,Z5526,Z1411,Z1411⟩,⟨Z2272,(R Z6482 u88 88),Z2272,Z2272⟩,⟨Z3357,Z7241,Z3357,Z3357⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4957,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1556 29),(R Z5689 u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2505 49),(R Z6698 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3632,Z7524,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R (R Z7681 u64 64) u88 88),(R u1 Z45 1)⟩,⟨Z1114,(R Z5229 u79 79),Z1114,Z1114⟩,⟨(R u104 Z1953 104),(R (R Z6006 u52 52) u68 68),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u63 Z2795 63),(R Z6834 u68 68),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z320,(R Z4568 u100 100),Z7791,Z320⟩,⟨Z1321,Z5434,Z1321,Z1321⟩,⟨Z2187,Z6286,Z2187,Z2187⟩,⟨(R u60 Z3068 60),Z7058,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z531,(R Z4828 u100 100),Z531,Z531⟩,⟨(R u84 Z1447 84),(R Z5560 u103 103),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2317 109),Z6542,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3456,Z7310,Z3456,Z3456⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4980,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1645,Z5723,Z1645,Z1645⟩,⟨(R u49 Z2528 49),(R (R Z6736 u68 68) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3672,(R (R Z7556 u52 52) u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4095,(R Z7712 u52 52),(R u1 Z102 1)⟩,⟨Z1146,(R (R Z5250 u79 79) u103 103),Z1146,Z1146⟩,⟨(R Z1999 u40 40),(R Z6054 u88 88),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R (R Z2861 u40 40) u52 52) u64 64),(R (R Z6863 u52 52) u68 68),(R (R (R Z2861 u40 40) u52 52) u64 64),(R (R (R Z2861 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R u16 Z361 16),(R Z4694 u120 120),(R Z7829 u64 64),(R u16 Z361 16)⟩,⟨Z1349,Z5459,Z1349,Z1349⟩,⟨Z2222,Z6386,Z2222,Z2222⟩,⟨Z3205,(R (R Z7117 u64 64) u88 88),Z3205,Z3205⟩⟩,⟨⟨(R Z563 u79 79),Z4854,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1487 93),(R Z5600 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6582,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3500,Z7355,Z3500,Z3500⟩⟩,⟨⟨Z908,(R Z5004 u103 103),Z908,Z908⟩,⟨Z1723,(R (R Z5757 u100 100) u120 120),Z1723,Z1723⟩,⟨(R u49 Z2586 49),(R Z6755 u68 68),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3722,Z7598,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4235 u79 79),Z7738,(R Z167 u20 20)⟩,⟨Z1193,(R (R Z5271 u79 79) u100 100),Z1193,Z1193⟩,⟨(R u109 Z2116 109),Z6130,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z2958 60),(R (R Z6880 u64 64) u68 68),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4769 u79 79),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1380,(R (R Z5484 u103 103) u120 120),Z1380,Z1380⟩,⟨Z2244,Z6436,Z2244,Z2244⟩,⟨Z3317,Z7164,Z3317,Z3317⟩⟩,⟨⟨Z579,(R Z4899 u120 120),Z579,Z579⟩,⟨(R u29 Z1504 29),Z5645,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6656 u52 52),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3564,(R Z7386 u52 52),Z3564,Z3564⟩⟩,⟨⟨(R u84 Z970 84),(R Z5029 u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1770,(R Z5803 u120 120),Z1770,Z1770⟩,⟨Z2626,(R (R Z6778 u64 64) u68 68),Z2626,Z2626⟩,⟨Z3811,(R Z7632 u64 64),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3873,(R Z7658 u88 88),(R u65 Z28 65)⟩,⟨(R u93 Z1077 93),(R (R Z5214 u79 79) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1905 109),(R Z5976 u68 68),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2777,(R (R Z6820 u68 68) u88 88),Z2777,Z2777⟩⟩,⟨⟨Z286,Z4492,Z7778,Z286⟩,⟨Z1254,(R Z5301 u79 79),Z1254,Z1254⟩,⟨Z2174,(R Z6232 u64 64),Z2174,Z2174⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7016 u52 52),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4809 u120 120),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1416,(R Z5534 u103 103),Z1416,Z1416⟩,⟨(R (R Z2293 u100 100) u124 124),(R (R Z6492 u64 64) u88 88),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3373,Z7255,Z3373,Z3373⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4961,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5708 u100 100),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2509 113),(R Z6712 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3641,Z7532,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4007,(R (R Z7686 u64 64) u88 88),(R u65 Z69 65)⟩,⟨Z1121,(R Z5235 u79 79),Z1121,Z1121⟩,⟨(R u104 Z1961 104),(R Z6014 u68 68),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u63 Z2802 63),(R (R Z6842 u52 52) u68 68),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z332,Z4595,(R Z7796 u64 64),Z332⟩,⟨Z1328,(R Z5439 u120 120),Z1328,Z1328⟩,⟨Z2197,Z6350,Z2197,Z2197⟩,⟨(R (R u60 (R Z3077 u52 52) 60) u64 64),Z7082,(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩⟩,⟨⟨Z537,Z4833,Z537,Z537⟩,⟨(R u84 Z1456 84),Z5567,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2321 109),Z6550,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3463,Z7322,Z3463,Z3463⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4986,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5728 u103 103) u120 120),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),(R Z6741 u68 68),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3679,(R Z7566 u64 64),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4196 u79 79),(R Z7720 u52 52),(R u65 Z126 65)⟩,⟨Z1154,(R (R Z5254 u79 79) u120 120),Z1154,Z1154⟩,⟨Z2003,Z6074,Z2003,Z2003⟩,⟨(R (R (R Z2866 u40 40) u52 52) u64 64),(R Z6867 u68 68),(R (R (R Z2866 u40 40) u52 52) u64 64),(R (R (R Z2866 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R u16 Z370 16),(R Z4734 u79 79),(R (R Z7836 u52 52) u64 64),(R u16 Z370 16)⟩,⟨Z1356,(R (R Z5465 u100 100) u103 103),Z1356,Z1356⟩,⟨Z2229,(R Z6400 u64 64),Z2229,Z2229⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7131 u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z567,(R Z4866 u100 100),Z567,Z567⟩,⟨(R u93 Z1491 93),Z5606,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2356 109),Z6590,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3506,(R Z7361 u64 64),Z3506,Z3506⟩⟩,⟨⟨(R u84 Z923 84),(R Z5012 u100 100),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1734,(R (R Z5766 u100 100) u103 103),Z1734,Z1734⟩,⟨(R u49 Z2590 49),(R Z6760 u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3738,(R Z7604 u64 64),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4247 u79 79),Z7750,(R u65 Z226 65)⟩,⟨(R Z1198 u88 88),(R Z5278 u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2136,Z6150,Z2136,Z2136⟩,⟨Z2965,(R Z6931 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u14 Z466 14),(R Z4773 u79 79),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1384,Z5492,Z1384,Z1384⟩,⟨(R u60 Z2250 60),(R Z6452 u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3321,(R Z7169 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u16 Z584 16),(R Z4925 u79 79),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5658,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2435,(R Z6664 u52 52),Z2435,Z2435⟩,⟨Z3575,(R Z7394 u64 64),Z3575,Z3575⟩⟩,⟨⟨(R u84 Z1017 84),(R Z5034 u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1811,(R (R Z5819 u103 103) u120 120),Z1811,Z1811⟩,⟨(R u113 Z2708 113),(R Z6797 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3821,(R Z7640 u88 88),Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3828,(R (R Z7646 u52 52) u88 88),(R u1 Z12 1)⟩,⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),Z5042,(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨(R Z1817 u103 103),(R Z5843 u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2731,(R (R Z6805 u64 64) u68 68),Z2731,Z2731⟩⟩,⟨⟨Z247,Z4334,(R Z7755 u52 52),Z247⟩,⟨Z1205,(R (R Z5285 u79 79) u103 103),Z1205,Z1205⟩,⟨Z2156,Z6178,Z2156,Z2156⟩,⟨Z2990,(R Z6975 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u14 Z477 14),(R Z4779 u79 79),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1395,(R Z5511 u100 100),Z1395,Z1395⟩,⟨(R u60 Z2256 60),(R Z6466 u88 88),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3335,Z7208,Z3335,Z3335⟩⟩,⟨⟨Z607,(R Z4930 u79 79),Z607,Z607⟩,⟨(R u93 Z1530 93),(R (R Z5668 u100 100) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u104 Z2472 104),Z6674,(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3594,(R Z7503 u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,(R Z7670 u88 88),(R u1 Z37 1)⟩,⟨Z1096,(R Z5220 u79 79),Z1096,Z1096⟩,⟨Z1943,(R Z5986 u68 68),Z1943,Z1943⟩,⟨(R Z2782 u120 120),(R (R Z6826 u68 68) u88 88),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4523 u103 103),(R Z7783 u52 52),(R Z298 u78 78)⟩,⟨(R u93 Z1286 93),Z5419,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2179,Z6252,Z2179,Z2179⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7024 u52 52),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z512,(R Z4818 u103 103),Z512,Z512⟩,⟨(R u60 Z1429 60),(R Z5545 u100 100),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2302 45),Z6514,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3417,(R Z7278 u52 52),Z3417,Z3417⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4970,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u93 Z1581 93),(R (R Z5713 u100 100) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2514 113),(R Z6724 u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3649,(R Z7538 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4043,Z7692,(R u1 Z89 1)⟩,⟨Z1139,(R Z5240 u79 79),Z1139,Z1139⟩,⟨Z1969,(R (R Z6026 u64 64) u68 68),Z1969,Z1969⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z6847 u64 64) u68 68),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4631 u103 103),(R (R Z7822 u52 52) u64 64),(R (R Z352 u79 79) u103 103)⟩,⟨Z1335,Z5448,Z1335,Z1335⟩,⟨Z2209,Z6366,Z2209,Z2209⟩,⟨Z3158,Z7100,Z3158,Z3158⟩⟩,⟨⟨Z548,Z4843,Z548,Z548⟩,⟨(R u29 Z1473 29),Z5579,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2328 109),Z6564,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3488,(R Z7332 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4994 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5738,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2553 113),(R Z6746 u68 68),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3707,(R Z7576 u88 88),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4212 u79 79),Z7728,(R Z139 u68 68)⟩,⟨Z1164,(R Z5262 u79 79),Z1164,Z1164⟩,⟨(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),Z6090,(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120)⟩,⟨(R u113 Z2927 113),(R (R (R Z6873 u52 52) u64 64) u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4741 u100 100),(R (R Z7841 u52 52) u64 64),(R u1 Z421 1)⟩,⟨Z1362,(R Z5471 u100 100),Z1362,Z1362⟩,⟨Z2236,Z6414,Z2236,Z2236⟩,⟨Z3306,(R Z7144 u64 64),Z3306,Z3306⟩⟩,⟨⟨(R u16 Z572 16),(R Z4885 u120 120),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1496 93),(R Z5621 u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2363 109),(R Z6630 u52 52),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3540,(R Z7377 u52 52),Z3540,Z3540⟩⟩,⟨⟨Z954,(R Z5019 u100 100),Z954,Z954⟩,⟨Z1756,(R Z5777 u100 100),Z1756,Z1756⟩,⟨(R u113 Z2605 113),(R Z6769 u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3761,(R Z7618 u52 52),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R Z7650 u88 88),(R u65 Z21 65)⟩,⟨Z1042,Z5049,Z1042,Z1042⟩,⟨Z1833,(R Z5864 u120 120),Z1833,Z1833⟩,⟨Z2749,(R Z6811 u68 68),Z2749,Z2749⟩⟩,⟨⟨(R u14 Z265 14),(R Z4356 u120 120),Z7761,(R u14 Z265 14)⟩,⟨Z1216,(R (R Z5290 u79 79) u103 103),Z1216,Z1216⟩,⟨Z2162,Z6198,Z2162,Z2162⟩,⟨(R Z2994 u124 124),(R Z6991 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z489,Z4800,Z489,Z489⟩,⟨Z1408,(R Z5517 u120 120),Z1408,Z1408⟩,⟨(R u60 Z2261 60),(R Z6474 u88 88),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3351,(R Z7234 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R Z4935 u79 79),(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨Z1553,(R (R Z5683 u103 103) u120 120),Z1553,Z1553⟩,⟨(R Z2484 u80 80),(R Z6688 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3615,(R (R Z7511 u64 64) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,(R Z7678 u88 88),(R u1 Z42 1)⟩,⟨Z1107,(R (R Z5225 u79 79) u100 100),Z1107,Z1107⟩,⟨(R Z1948 u40 40),(R Z5996 u68 68),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2786 u120 120),(R Z6830 u68 68),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z310,Z4536,Z7788,Z310⟩,⟨Z1304,Z5426,Z1304,Z1304⟩,⟨Z2184,(R Z6272 u52 52),Z2184,Z2184⟩,⟨(R u60 Z3055 60),(R Z7030 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z524,(R Z4822 u120 120),Z524,Z524⟩,⟨Z1442,Z5554,Z1442,Z1442⟩,⟨(R u109 Z2313 109),(R Z6532 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3452,(R Z7286 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R Z4975 u120 120),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u16 Z1623 16),Z5719,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2518 113),(R Z6731 u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3656,Z7549,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4079,(R Z7699 u52 52),(R u1 Z99 1)⟩,⟨(R Z1143 u88 88),(R Z5245 u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1995,Z6038,Z1995,Z1995⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z6852 u68 68),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z356,Z4656,(R Z7826 u64 64),Z356⟩,⟨Z1345,(R Z5454 u100 100),Z1345,Z1345⟩,⟨Z2217,(R Z6378 u52 52),Z2217,Z2217⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7111 u88 88),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z560 u79 79),(R Z4851 u103 103),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1484 93),Z5593,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6576,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3495,(R Z7341 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R Z905 u20 20),(R Z4998 u120 120),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5745,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),(R Z6751 u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3716,Z7592,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4223 u79 79) u103 103),(R Z7735 u52 52),(R Z164 u20 20)⟩,⟨Z1171,(R (R Z5268 u79 79) u100 100),Z1171,Z1171⟩,⟨(R u45 Z2089 45),Z6114,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u60 Z2949 60),(R (R Z6877 u64 64) u68 68),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4746,Z7846,(R u65 Z441 65)⟩,⟨Z1370,(R Z5477 u120 120),Z1370,Z1370⟩,⟨Z2240,(R Z6428 u52 52),Z2240,Z2240⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z7159 u52 52),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R u16 Z576 16),Z4892,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1501 29),(R Z5634 u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2393 45),Z6640,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3547,(R Z7382 u64 64),Z3547,Z3547⟩⟩,⟨⟨(R u84 Z967 84),Z5024,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1762 u100 100),(R (R Z5792 u103 103) u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2615 113),(R Z6774 u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3767,(R Z7626 u64 64),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3862,(R Z7655 u88 88),(R u65 Z25 65)⟩,⟨Z1065,(R Z5211 u79 79),Z1065,Z1065⟩,⟨(R u45 Z1873 45),(R Z5962 u68 68),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2757,(R (R Z6817 u64 64) u68 68),Z2757,Z2757⟩⟩,⟨⟨Z277,(R Z4408 u120 120),(R Z7768 u64 64),Z277⟩,⟨(R Z1224 u20 20),(R Z5296 u79 79),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2170,Z6218,Z2170,Z2170⟩,⟨Z2999,Z7006,Z2999,Z2999⟩⟩,⟨⟨Z501,(R Z4805 u103 103),Z501,Z501⟩,⟨Z1412,Z5527,Z1412,Z1412⟩,⟨Z2275,(R Z6486 u88 88),Z2275,Z2275⟩,⟨Z3359,Z7244,Z3359,Z3359⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z4958 u103 103),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5694 u120 120),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2506 113),(R Z6700 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3633,Z7526,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,(R Z7682 u88 88),(R u65 Z66 65)⟩,⟨Z1117,(R Z5230 u79 79),Z1117,Z1117⟩,⟨(R u104 Z1954 104),(R (R Z6008 u52 52) u68 68),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u63 Z2796 63),(R (R Z6838 u64 64) u68 68),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z321,(R Z4572 u100 100),Z7792,Z321⟩,⟨Z1322,(R Z5435 u103 103),Z1322,Z1322⟩,⟨Z2188,Z6288,Z2188,Z2188⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),Z7061,(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩⟩,⟨⟨Z533,(R Z4830 u103 103),Z533,Z533⟩,⟨(R u84 Z1450 84),(R Z5561 u103 103),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2318 109),Z6544,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3458,Z7313,Z3458,Z3458⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R Z4981 u100 100),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5725 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2529 49),(R Z6737 u68 68),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3674,Z7559,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4101,Z7713,(R u1 Z103 1)⟩,⟨(R Z1147 u88 88),(R Z5251 u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2000 u40 40),Z6058,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R (R Z2862 u52 52) u64 64),(R Z6864 u68 68),(R (R Z2862 u52 52) u64 64),(R (R Z2862 u52 52) u64 64)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4695 u120 120),(R Z7832 u64 64),(R u16 Z364 16)⟩,⟨Z1353,(R Z5460 u120 120),Z1353,Z1353⟩,⟨Z2223,Z6388,Z2223,Z2223⟩,⟨Z3207,Z7124,Z3207,Z3207⟩⟩,⟨⟨(R Z564 u79 79),(R Z4855 u120 120),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1488 93),Z5601,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2337 45),Z6584,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3501,(R Z7356 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R u84 Z920 84),Z5007,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1725,(R Z5759 u100 100),Z1725,Z1725⟩,⟨(R u49 Z2587 49),(R Z6757 u68 68),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3733,(R Z7599 u52 52),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4236 u79 79),(R Z7740 u64 64),(R u1 Z195 1)⟩,⟨(R Z1195 u88 88),(R (R Z5272 u79 79) u100 100),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2121 109),Z6134,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2959 60),(R (R Z6882 u64 64) u68 68),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z455,(R Z4770 u79 79),Z455,Z455⟩,⟨Z1381,(R Z5486 u103 103),Z1381,Z1381⟩,⟨(R u60 Z2245 60),Z6444,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3318,Z7165,Z3318,Z3318⟩⟩,⟨⟨Z580,(R Z4922 u79 79),Z580,Z580⟩,⟨(R u29 Z1505 29),(R Z5648 u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2397 45),(R Z6658 u52 52),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3566,(R (R Z7387 u52 52) u64 64),Z3566,Z3566⟩⟩,⟨⟨(R u84 Z972 84),(R Z5030 u103 103),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1788,(R Z5807 u120 120),Z1788,Z1788⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R Z6793 u68 68),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩,⟨Z3813,(R Z7633 u88 88),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3874,(R (R Z7659 u64 64) u88 88),(R u65 Z32 65)⟩,⟨(R u93 Z1082 93),(R Z5215 u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1906 109),(R Z5978 u68 68),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2778,(R (R Z6822 u68 68) u88 88),Z2778,Z2778⟩⟩,⟨⟨Z289,Z4496,Z7779,Z289⟩,⟨(R u29 Z1255 29),(R (R Z5303 u79 79) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2175,Z6238,Z2175,Z2175⟩,⟨(R u60 Z3009 60),Z7017,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z508 u78 78),Z4811,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u60 Z1417 60),Z5537,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R Z2294 u100 100) u124 124),Z6494,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3375,Z7260,Z3375,Z3375⟩⟩,⟨⟨(R u16 Z729 16),(R Z4962 u120 120),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1567 29),(R (R Z5709 u100 100) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2510 113),(R (R Z6719 u68 68) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3642,(R Z7533 u52 52),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4019 u103 103),(R (R Z7687 u64 64) u88 88),(R u65 Z70 65)⟩,⟨Z1127,(R Z5236 u79 79),Z1127,Z1127⟩,⟨(R u104 Z1962 104),(R Z6016 u68 68),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u63 Z2804 63),(R Z6843 u68 68),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4604,(R Z7818 u52 52),(R (R Z348 u79 79) u103 103)⟩,⟨Z1329,Z5441,Z1329,Z1329⟩,⟨Z2198,(R Z6354 u88 88),Z2198,Z2198⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),Z7085,(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩,⟨⟨Z541,(R Z4834 u120 120),Z541,Z541⟩,⟨(R Z1462 u124 124),(R Z5568 u120 120),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2322 109),Z6552,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3464,Z7323,Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4987 u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5730 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2549 113),(R (R Z6742 u52 52) u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3680,(R Z7567 u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4199 u79 79),(R Z7721 u52 52),(R u65 Z127 65)⟩,⟨Z1155,(R (R Z5258 u79 79) u100 100),Z1155,Z1155⟩,⟨(R u104 Z2071 104),(R Z6078 u52 52),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2893,(R (R Z6868 u64 64) u68 68),Z2893,Z2893⟩⟩,⟨⟨(R u104 Z383 104),Z4736,(R Z7837 u52 52),(R u104 Z383 104)⟩,⟨Z1357,(R Z5466 u100 100),Z1357,Z1357⟩,⟨Z2230,(R Z6402 u88 88),Z2230,Z2230⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7132,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z568,(R (R Z4879 u103 103) u120 120),Z568,Z568⟩,⟨(R u93 Z1492 93),(R Z5608 u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2357 109),Z6592,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3525,Z7363,Z3525,Z3525⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z5013 u100 100) u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1735,(R Z5769 u100 100),Z1735,Z1735⟩,⟨(R u49 Z2591 49),(R (R Z6763 u64 64) u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3739,Z7613,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4314,Z7751,(R u65 Z227 65)⟩,⟨(R Z1199 u88 88),(R Z5279 u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2144,Z6154,Z2144,Z2144⟩,⟨Z2978,Z6950,Z2978,Z2978⟩⟩,⟨⟨(R u14 Z471 14),(R (R Z4774 u79 79) u100 100),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1385,(R Z5495 u120 120),Z1385,Z1385⟩,⟨Z2251,(R Z6454 u88 88),Z2251,Z2251⟩,⟨Z3325,Z7177,Z3325,Z3325⟩⟩,⟨⟨Z585,(R Z4926 u79 79),Z585,Z585⟩,⟨(R u29 Z1509 29),(R Z5659 u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6666 u52 52),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3578,Z7494,Z3578,Z3578⟩⟩,⟨⟨(R u84 Z1019 84),Z5036,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z5824 u103 103) u120 120),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2713 113),(R Z6799 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3823,(R Z7641 u88 88),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3829,(R Z7647 u88 88),(R u1 Z18 1)⟩,⟨(R u84 (R Z1039 u68 68) 84),(R Z5043 u120 120),(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨Z1820,Z5845,Z1820,Z1820⟩,⟨Z2734,(R (R Z6806 u68 68) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u14 Z256 14),Z4336,(R (R Z7758 u52 52) u64 64),(R u14 Z256 14)⟩,⟨Z1210,(R (R Z5286 u79 79) u103 103),Z1210,Z1210⟩,⟨Z2157,Z6182,Z2157,Z2157⟩,⟨Z2991,Z6985,Z2991,Z2991⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z4780 u79 79) u120 120),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1396,(R Z5513 u103 103),Z1396,Z1396⟩,⟨Z2257,(R Z6468 u88 88),Z2257,Z2257⟩,⟨Z3337,Z7210,Z3337,Z3337⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z4931 u79 79),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u93 Z1531 93),(R Z5670 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2473,Z6676,Z2473,Z2473⟩,⟨Z3596,(R Z7505 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,(R Z7671 u88 88),(R u1 Z38 1)⟩,⟨Z1099,(R Z5222 u79 79),Z1099,Z1099⟩,⟨(R Z1945 u40 40),(R Z5990 u68 68),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2783 u120 120),(R (R Z6827 u68 68) u88 88),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z300,(R Z4524 u103 103),(R Z7785 u52 52),Z300⟩,⟨(R u93 Z1292 93),(R Z5421 u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2180,Z6254,Z2180,Z2180⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7026 u52 52) u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z518,Z4819,Z518,Z518⟩,⟨(R u60 Z1432 60),(R Z5546 u100 100),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2303 45),Z6518,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3422,(R Z7279 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),(R Z4971 u103 103),(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u93 Z1590 93),(R Z5715 u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),(R Z6726 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3651,(R Z7546 u52 52),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4055 u79 79),Z7693,(R u1 Z90 1)⟩,⟨Z1140,(R Z5241 u79 79),Z1140,Z1140⟩,⟨Z1975,(R (R Z6028 u64 64) u68 68),Z1975,Z1975⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z6849 u68 68),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z353,(R Z4632 u103 103),Z7823,Z353⟩,⟨Z1336,Z5449,Z1336,Z1336⟩,⟨Z2210,Z6368,Z2210,Z2210⟩,⟨(R (R Z3179 u61 61) u64 64),Z7102,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z554,Z4844,Z554,Z554⟩,⟨(R u29 Z1474 29),(R Z5582 u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2329,(R Z6566 u64 64),Z2329,Z2329⟩,⟨Z3489,(R Z7333 u88 88),Z3489,Z3489⟩⟩,⟨⟨Z883,Z4995,Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5739 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2554 113),(R (R Z6747 u64 64) u68 68),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3708,(R (R Z7577 u64 64) u88 88),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4213 u79 79) u100 100),(R Z7729 u64 64),Z156⟩,⟨Z1165,(R Z5263 u79 79),Z1165,Z1165⟩,⟨(R (R u104 (R Z2082 u100 100) 104) u120 120),Z6094,(R (R u104 (R Z2082 u100 100) 104) u120 120),(R (R u104 (R Z2082 u100 100) 104) u120 120)⟩,⟨(R u113 Z2928 113),(R Z6874 u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z429 u13 13),(R Z4743 u103 103),(R (R Z7842 u52 52) u64 64),(R Z429 u13 13)⟩,⟨Z1363,(R Z5473 u103 103),Z1363,Z1363⟩,⟨Z2237,Z6416,Z2237,Z2237⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z7152 u52 52),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z573,Z4887,Z573,Z573⟩,⟨(R u93 Z1497 93),Z5623,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2382,(R Z6632 u52 52),Z2382,Z2382⟩,⟨Z3543,Z7378,Z3543,Z3543⟩⟩,⟨⟨(R Z957 u20 20),(R Z5021 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1759 u100 100),(R (R Z5779 u100 100) u120 120),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2612 113),(R Z6770 u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3762,(R (R Z7622 u52 52) u64 64),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R (R Z7651 u64 64) u88 88),(R u65 Z22 65)⟩,⟨(R u29 Z1044 29),(R Z5052 u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5954 u68 68),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z2750,(R Z6813 u68 68),Z2750,Z2750⟩⟩,⟨⟨(R u14 Z267 14),Z4376,(R Z7762 u64 64),(R u14 Z267 14)⟩,⟨Z1217,(R Z5292 u79 79),Z1217,Z1217⟩,⟨Z2164,(R Z6210 u52 52),Z2164,Z2164⟩,⟨(R Z2995 u124 124),Z6999,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z495,Z4801,Z495,Z495⟩,⟨Z1409,(R Z5522 u100 100),Z1409,Z1409⟩,⟨(R u60 Z2262 60),(R Z6478 u88 88),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3352,(R Z7236 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),Z4955,(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨(R u29 Z1554 29),(R Z5685 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2490 49),Z6694,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3619,Z7512,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,(R Z7679 u88 88),(R u1 Z43 1)⟩,⟨Z1108,(R (R Z5227 u79 79) u103 103),Z1108,Z1108⟩,⟨(R Z1950 u40 40),(R Z6002 u68 68),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2787,(R Z6832 u68 68),Z2787,Z2787⟩⟩,⟨⟨Z314,(R Z4539 u120 120),Z7789,Z314⟩,⟨Z1307,(R Z5427 u120 120),Z1307,Z1307⟩,⟨Z2185,Z6274,Z2185,Z2185⟩,⟨(R u60 Z3056 60),Z7032,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z528,Z4824,Z528,Z528⟩,⟨(R u84 Z1444 84),(R Z5555 u120 120),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2314 109),Z6534,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3454,(R Z7289 u64 64),Z3454,Z3454⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4977,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R Z1628 u64 64),Z5720,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2521 113),(R Z6734 u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3665,Z7550,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4083 u100 100),Z7700,(R u1 Z100 1)⟩,⟨(R Z1144 u88 88),(R Z5247 u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1996,Z6046,Z1996,Z1996⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6853 u68 68),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u16 Z358 16),Z4676,Z7827,(R u16 Z358 16)⟩,⟨Z1347,Z5455,Z1347,Z1347⟩,⟨Z2219,(R Z6380 u52 52),Z2219,Z2219⟩,⟨(R Z3183 u61 61),(R Z7114 u88 88),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R Z561 u79 79),Z4852,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1485 93),(R Z5594 u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2334 45),(R Z6578 u52 52),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3496,(R (R Z7342 u64 64) u88 88),Z3496,Z3496⟩⟩,⟨⟨(R Z906 u20 20),(R Z5002 u100 100),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5748 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2558 113),(R Z6753 u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3718,Z7593,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4227 u79 79),Z7736,(R Z165 u20 20)⟩,⟨Z1172,(R (R (R Z5269 u79 79) u100 100) u103 103),Z1172,Z1172⟩,⟨(R u109 Z2110 109),Z6118,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z2950 60),(R Z6878 u68 68),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4747 u120 120),Z7849,(R u65 Z446 65)⟩,⟨Z1374,Z5479,Z1374,Z1374⟩,⟨Z2241,Z6430,Z2241,Z2241⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R Z7162 u52 52) u64 64),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4894 u120 120),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1502 29),(R Z5639 u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6652 u64 64),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3550,(R Z7383 u52 52),Z3550,Z3550⟩⟩,⟨⟨(R u84 Z968 84),(R Z5025 u120 120),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1763,(R Z5794 u103 103),Z1763,Z1763⟩,⟨(R u113 Z2616 113),(R Z6775 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3773,Z7628,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R Z7656 u88 88),(R u65 Z26 65)⟩,⟨(R u93 Z1070 93),(R (R Z5212 u79 79) u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z1886 45),(R Z5966 u68 68),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2768,(R (R Z6818 u68 68) u88 88),Z2768,Z2768⟩⟩,⟨⟨Z283,Z4452,(R Z7776 u52 52),Z283⟩,⟨(R Z1226 u20 20),(R Z5298 u79 79),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2171,Z6220,Z2171,Z2171⟩,⟨(R u60 Z3003 60),Z7007,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z505,Z4806,Z505,Z505⟩,⟨Z1413,(R Z5528 u120 120),Z1413,Z1413⟩,⟨Z2281,(R Z6488 u88 88),Z2281,Z2281⟩,⟨Z3366,Z7245,Z3366,Z3366⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),Z4959,(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨(R u29 Z1564 29),(R Z5698 u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2507 113),(R Z6706 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3635,Z7528,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3975,(R Z7683 u88 88),(R u65 Z67 65)⟩,⟨Z1118,(R (R Z5231 u79 79) u120 120),Z1118,Z1118⟩,⟨Z1957,(R Z6010 u68 68),Z1957,Z1957⟩,⟨Z2797,(R Z6839 u68 68),Z2797,Z2797⟩⟩,⟨⟨Z323,(R Z4583 u100 100),(R Z7793 u64 64),Z323⟩,⟨Z1323,Z5437,Z1323,Z1323⟩,⟨Z2189,(R Z6290 u64 64),Z2189,Z2189⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),Z7063,(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩,⟨⟨Z534,Z4831,Z534,Z534⟩,⟨Z1451,(R (R Z5562 u103 103) u120 120),Z1451,Z1451⟩,⟨(R u109 Z2319 109),(R Z6546 u52 52),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3460,(R Z7319 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z4982,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R Z1654 u88 88),(R Z5726 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2530 49),(R Z6738 u68 68),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3675,(R Z7560 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4104,(R Z7717 u64 64),(R u1 Z104 1)⟩,⟨Z1148,(R Z5252 u79 79),Z1148,Z1148⟩,⟨(R Z2001 u40 40),Z6062,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z6865 u68 68),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z365,(R Z4696 u120 120),(R Z7834 u52 52),Z365⟩,⟨Z1354,Z5462,Z1354,Z1354⟩,⟨Z2224,Z6390,Z2224,Z2224⟩,⟨Z3208,Z7128,Z3208,Z3208⟩⟩,⟨⟨Z565,(R (R Z4860 u100 100) u103 103),Z565,Z565⟩,⟨(R u93 Z1489 93),Z5603,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6586,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3503,Z7357,Z3503,Z3503⟩⟩,⟨⟨(R u84 Z921 84),(R Z5008 u120 120),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1729,(R (R Z5763 u100 100) u103 103),Z1729,Z1729⟩,⟨(R u49 Z2588 49),(R (R Z6758 u52 52) u68 68),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3735,Z7600,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z218 u13 13),(R (R Z4237 u79 79) u120 120),(R Z7748 u52 52),(R Z218 u13 13)⟩,⟨(R Z1196 u88 88),(R (R (R Z5273 u79 79) u100 100) u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2122 109),(R Z6146 u52 52),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2961 60),(R (R Z6883 u64 64) u68 68),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z459,(R Z4771 u79 79),Z459,Z459⟩,⟨Z1382,Z5489,Z1382,Z1382⟩,⟨Z2246,(R Z6448 u64 64),Z2246,Z2246⟩,⟨Z3319,Z7167,Z3319,Z3319⟩⟩,⟨⟨(R u16 Z582 16),(R Z4923 u79 79),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5653 u100 100),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6660 u52 52),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3572,Z7389,Z3572,Z3572⟩⟩,⟨⟨Z979,(R Z5031 u103 103),Z979,Z979⟩,⟨Z1789,Z5809,Z1789,Z1789⟩,⟨Z2681,(R (R Z6794 u68 68) u88 88),Z2681,Z2681⟩,⟨Z3816,(R Z7638 u88 88),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3875,(R (R Z7667 u52 52) u88 88),(R u65 Z34 65)⟩,⟨(R u93 Z1083 93),(R Z5216 u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1920 u103 103),(R Z5980 u68 68),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2779,(R (R (R Z6823 u52 52) u68 68) u88 88),Z2779,Z2779⟩⟩,⟨⟨Z292,(R Z4515 u100 100),Z7780,Z292⟩,⟨(R u29 Z1266 29),(R Z5305 u79 79),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2176,Z6244,Z2176,Z2176⟩,⟨(R u63 Z3018 63),Z7019,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z509,Z4814,Z509,Z509⟩,⟨(R u60 Z1420 60),(R Z5538 u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2297 45),Z6498,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3382,(R Z7264 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R Z750 u13 13),Z4964,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5710 u100 100),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2511 113),(R Z6720 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3644,Z7534,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4032,Z7688,(R u65 Z71 65)⟩,⟨Z1128,(R (R Z5237 u79 79) u100 100),Z1128,Z1128⟩,⟨(R u104 Z1963 104),(R Z6018 u68 68),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u63 Z2805 63),(R Z6844 u68 68),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4607 u120 120),(R Z7819 u52 52),(R Z349 u103 103)⟩,⟨Z1330,Z5443,Z1330,Z1330⟩,⟨Z2199,Z6358,Z2199,Z2199⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7088,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z542,Z4836,Z542,Z542⟩,⟨(R u29 Z1468 29),Z5572,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2323 109),Z6554,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3465,Z7325,Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4991,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5733,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2550 113),(R Z6743 u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3682,(R Z7568 u88 88),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4203 u79 79),Z7724,(R u65 Z128 65)⟩,⟨Z1158,(R Z5259 u79 79),Z1158,Z1158⟩,⟨(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),(R Z6080 u52 52),(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120)⟩,⟨(R u49 Z2895 49),(R (R Z6869 u52 52) u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),Z4737,(R Z7838 u52 52),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1358,(R Z5467 u100 100),Z1358,Z1358⟩,⟨Z2231,Z6408,Z2231,Z2231⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7133,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z569,(R Z4881 u103 103),Z569,Z569⟩,⟨(R u93 Z1493 93),(R Z5612 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2358 109),Z6594,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3528,(R Z7364 u52 52),Z3528,Z3528⟩⟩,⟨⟨Z926,(R Z5014 u100 100),Z926,Z926⟩,⟨Z1736,(R (R Z5770 u100 100) u120 120),Z1736,Z1736⟩,⟨(R u113 Z2602 113),(R Z6765 u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3756,Z7614,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4316,Z7752,(R u65 Z233 65)⟩,⟨Z1200,(R Z5280 u79 79),Z1200,Z1200⟩,⟨Z2145,Z6156,Z2145,Z2145⟩,⟨Z2979,Z6952,Z2979,Z2979⟩⟩,⟨⟨(R u14 Z472 14),(R (R Z4776 u79 79) u103 103),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1389,(R Z5499 u120 120),Z1389,Z1389⟩,⟨(R u60 Z2252 60),(R Z6456 u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3328,Z7181,Z3328,Z3328⟩⟩,⟨⟨Z594,(R (R Z4927 u79 79) u100 100),Z594,Z594⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5664 u100 100) u103 103),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u104 Z2466 104),(R Z6668 u52 52),(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨Z3589,Z7496,Z3589,Z3589⟩⟩,⟨⟨(R u84 Z1024 84),Z5037,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5828 u103 103) u120 120),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2714 113),(R Z6801 u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3825,(R (R Z7642 u64 64) u88 88),Z3825,Z3825⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30461 ok30461)
