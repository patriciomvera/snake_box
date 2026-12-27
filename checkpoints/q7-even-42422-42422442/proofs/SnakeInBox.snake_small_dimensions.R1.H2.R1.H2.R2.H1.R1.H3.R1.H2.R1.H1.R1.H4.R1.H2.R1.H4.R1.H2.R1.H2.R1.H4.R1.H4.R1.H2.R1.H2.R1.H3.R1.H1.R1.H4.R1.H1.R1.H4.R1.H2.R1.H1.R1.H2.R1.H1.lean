import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s36896 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309929) (lf 1107994367903793222) (lf 57349)) (node (lf 11611234443) (lf 117659824472116) (lf 11611234443) (lf 11611234443)) (node (lf 5436416009) (lf 738675560569667598) (lf 5436416009) (lf 5436416009)) (node (lf 15906676941) (lf 972852292208951304) (lf 15906676941) (lf 15906676941))) (node (node (lf 1122313) (lf 13087801408) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 7527172394363048755240) (lf 12282388627) (lf 12282388627)) (node (lf 14161584277) (lf 1130534358420930582) (lf 14161584277) (lf 14161584277)) (node (lf 136905775538359) (lf 7969741115451901263886) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1220629) (lf 819754099167117364) (lf 1220629) (lf 1220629)) (node (lf 1116998273120780468) (lf 1144009971320078382) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1810643) (lf 138003205521456) (lf 1810643) (lf 1810643)) (node (lf 17249067257) (lf 891795194960723990) (lf 17249067257) (lf 17249067257))) (node (node (lf 29140078370853) (lf 7895981168451274506268) (lf 29140078370853) (lf 29140078370853)) (node (lf 17248559295) (lf 698136016694919176) (lf 17248559295) (lf 17248559295)) (node (lf 1925283) (lf 135250333057104) (lf 1925283) (lf 1925283)) (node (lf 3424565) (lf 1153029267886997542) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3252619) (lf 9076897092324469669996) (lf 1335435)) (node (lf 130303739125901) (lf 123158187999296) (lf 130303739125901) (lf 130303739125901)) (node (lf 1053954476615417994) (lf 1130533258372415502) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911023) (lf 738667307924226060) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624254603) (lf 15033172035) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025317) (lf 9371909852132142661672) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254343) (lf 90170356006948) (lf 65426915254343) (lf 65426915254343)) (node (lf 9372063017957968232630) (lf 8781623034677966864398) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10256777044238822162438) (lf 963875884313002048) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564843) (lf 9371864822732938641460) (lf 1564843) (lf 1564843)) (node (lf 15101304989) (lf 138003206307928) (lf 15101304989) (lf 15101304989)) (node (lf 3326211) (lf 1153012775078117412) (lf 3326211) (lf 3326211))) (node (node (lf 8412526037914533249156) (lf 7896125283639350624284) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940561512800755778) (lf 1130512367248523272) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15906676933) (lf 1130538762238869612) (lf 15906676933) (lf 15906676933)) (node (lf 3506497) (lf 135252279214128) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9463472261) (lf 3441023) (lf 9463472261) (lf 9463472261)) (node (lf 61026049810471) (lf 16643981390) (lf 61026049810471) (lf 61026049810471)) (node (lf 990904631520952460) (lf 101165472841748) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577880243) (lf 140746883989516) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537246853) (lf 900812289283219496) (lf 10537246853) (lf 10537246853)) (node (lf 11437512784544503578646) (lf 9371810775139363586092) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804116066455) (lf 91269867372582) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956283577) (lf 140747420860436) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 153937533648904) (lf 1117004865827602499) (lf 153937533648904) (lf 153937533648904)) (node (lf 499765) (lf 8265060184905422045248) (lf 499765) (lf 499765)) (node (lf 1585320401457315920) (lf 1130522266879852612) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244303) (lf 1107986674409717796) (lf 3244303) (lf 3244303))) (node (node (lf 127005875364007) (lf 112161460944936) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821735768226848834) (lf 1130481581190922252) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6912794663) (lf 828743704423596040) (lf 6912794663) (lf 6912794663)) (node (lf 3391821) (lf 1108015258624950320) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2617368583) (lf 1008895937198424092) (lf 2617368583) (lf 2617368583)) (node (lf 26941189365801) (lf 7084333443002902364200) (lf 26941189365801) (lf 26941189365801)) (node (lf 12396644407632502292552) (lf 747682760361295894) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 69827109511283) (lf 6051198666989325418510) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 11745222791) (lf 900814494413422636) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925158) (lf 9150395804158429397038) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691900407449987498056) (lf 1098969578946330662) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 208914994790460) (lf 7305649325995941199894) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 8117414155484147122316) (lf 100066027552796) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523341879) (lf 9372062992111659581512) (lf 8523341879) (lf 8523341879)) (node (lf 843843) (lf 1130533262130511942) (lf 843843) (lf 843843)) (node (lf 3162407) (lf 1071946878650286116) (lf 3162407) (lf 3162407))) (node (node (lf 3288670217) (lf 139649520484396) (lf 3288670217) (lf 3288670217)) (node (lf 4899528773) (lf 1130512367516958732) (lf 4899528773) (lf 4899528773)) (node (lf 16040960235) (lf 74772159791112) (lf 16040960235) (lf 16040960235)) (node (lf 3375457) (lf 7969885260326791331908) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 548871) (lf 3162479) (lf 1153040265150922822) (lf 548871)) (node (lf 8633859947400709554314) (lf 105565330604086) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502125705) (lf 85221681004558) (lf 119310502125705) (lf 119310502125705)) (node (lf 1067481769849749676) (lf 1153040260990173192) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11342520455) (lf 13423370312) (lf 11342520455) (lf 11342520455)) (node (lf 1482805) (lf 9150485872852442087464) (lf 1482805) (lf 1482805)) (node (lf 14564237461) (lf 140747891458070) (lf 14564237461) (lf 14564237461)) (node (lf 136905775440087) (lf 972855590743572494) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 99516339626131) (lf 107214463942708) (lf 99516339626131) (lf 99516339626131)) (node (lf 516157) (lf 9372062977818008420398) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 134150821412912) (lf 1827027) (lf 1827027)) (node (lf 17249067201) (lf 9076861016248450646038) (lf 17249067201) (lf 17249067201))) (node (node (lf 99517413531813) (lf 7895990175650529263644) (lf 99517413531813) (lf 99517413531813)) (node (lf 17248559289) (lf 1130485978969063432) (lf 17248559289) (lf 17248559289)) (node (lf 1876069) (lf 1062968269717995608) (lf 1876069) (lf 1876069)) (node (lf 3506487) (lf 1071947978161913894) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304812884109) (lf 13422411848) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388872717) (lf 1130537656418992142) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144045712696983726) (lf 738667310071709708) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1155085) (lf 16643981379) (lf 1155085) (lf 1155085)) (node (lf 134702322458773) (lf 783720898397323308) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 1062939682415673380) (lf 65426780905495) (lf 65426780905495)) (node (lf 2039929) (lf 1153055654555844622) (lf 2039929) (lf 2039929))) (node (node (lf 117657878806662) (lf 1144019869408149568) (lf 117657878806662) (lf 117657878806662)) (node (lf 1466523) (lf 9371909858729212428340) (lf 1466523) (lf 1466523)) (node (lf 1826911) (lf 138004682702958) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 90165322580004) (lf 3514795) (lf 3514795))) (node (node (lf 30239724199943) (lf 963856087936253980) (lf 30239724199943) (lf 30239724199943)) (node (lf 11953940561512599404548) (lf 1130522262853320712) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15369543845) (lf 1130537662861443182) (lf 15369543845) (lf 15369543845)) (node (lf 3195205) (lf 140750642249776) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000375941) (lf 112163272884259) (lf 10000375941) (lf 10000375941)) (node (lf 91277957943850287122169870) (lf 139652339056726) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062970472097415308) (lf 891797948303196180) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8121131109) (lf 882782498147827724) (lf 8121131109) (lf 8121131109))) (node (node (lf 13758603405) (lf 92369916117032) (lf 13758603405) (lf 13758603405)) (node (lf 101717107957927) (lf 9150485875051465343020) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076770979996205891734) (lf 882796796832153638) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153058410315284664) (lf 1062950677062189076) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1286299) (lf 117660831105102) (lf 1286299) (lf 1286299)) (node (lf 12953559221) (lf 8265105220901695832128) (lf 12953559221) (lf 12953559221)) (node (lf 193520556769360) (lf 1130534361507938372) (lf 193520556769360) (lf 193520556769360)) (node (lf 3424537) (lf 7969876235535350530084) (lf 3424537) (lf 3424537))) (node (node (lf 8486322021408760414342) (lf 136350717116456) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217821735768159698950) (lf 1130485979237498892) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781959) (lf 828744803935240200) (lf 16577781959) (lf 16577781959)) (node (lf 3211601) (lf 107764488208452) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4765048839) (lf 11543273516) (lf 4765048839) (lf 4765048839)) (node (lf 11215908654132681343016) (lf 7895990182247599030312) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1728595) (lf 137998776008726) (lf 1728595) (lf 1728595)) (node (lf 69827109511223) (lf 738668407435853838) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1171593) (lf 107213927071788) (lf 1171593) (lf 1171593)) (node (lf 9076653868811560468630) (lf 7896026214343152943150) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509769) (lf 140748628738075) (lf 123709622509769) (lf 123709622509769)) (node (lf 1720444884563509310) (lf 82468741185558) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1843393) (lf 10469621788) (lf 1843393) (lf 1843393)) (node (lf 17114341567) (lf 1008923970718318670) (lf 17114341567) (lf 17114341567)) (node (lf 106994141370981130044981282) (lf 1107994370387132486) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326247) (lf 8707836070477622345764) (lf 3326247) (lf 3326247))) (node (node (lf 101716168335497) (lf 109962840309806) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120453641) (lf 1130522263121756172) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943787) (lf 972878683709308936) (lf 16040943787) (lf 16040943787)) (node (lf 3514795) (lf 972885277557784644) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 1071975465952673872) (lf 1204357)) (node (lf 26941055082509) (lf 117659958689846) (lf 26941055082509) (lf 26941055082509)) (node (lf 110514207752328) (lf 1130511268139532302) (lf 110514207752328) (lf 110514207752328)) (node (lf 69826438291535) (lf 6051171644292049518604) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 110512261111941) (lf 1335374) (lf 110512261111941) (lf 110512261111941)) (node (lf 11363716799950764785684) (lf 9150503887250951602216) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 16443285653) (lf 90170355744804) (lf 16443285653) (lf 16443285653)) (node (lf 140204310421687) (lf 882783597659455502) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10537312389) (lf 1116991674574110772) (lf 10537312389) (lf 10537312389)) (node (lf 417835) (lf 7896071253637961613364) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 17180262427) (lf 1728715) (lf 1728715)) (node (lf 1157564758855778496) (lf 828753601907441700) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 125906229469349) (lf 7896026204447548293148) (lf 125906229469349) (lf 125906229469349)) (node (lf 581699) (lf 1130494775062216712) (lf 581699) (lf 581699)) (node (lf 827429) (lf 1130537661385048152) (lf 827429) (lf 827429)) (node (lf 3473723) (lf 9076861025044543668262) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483101701) (lf 3391869) (lf 2483101701) (lf 2483101701)) (node (lf 1062952877763674252) (lf 139651399532616) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12248998395249496195084) (lf 140754333843470) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 17181819116) (lf 9076536751577721241612) (lf 17181819116) (lf 17181819116))) (node (node (lf 42333143932933) (lf 17047249022) (lf 42333143932933) (lf 42333143932933)) (node (lf 9002839869819446395028) (lf 7379508371979579588652) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748119) (lf 1098968479434702884) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131097) (lf 6125057704176870785044) (lf 8121131097) (lf 8121131097))) (node (node (lf 963870385950048390) (lf 109962102161480) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056347) (lf 9371810780636921724982) (lf 2056347) (lf 2056347)) (node (lf 6376054863) (lf 138005219573878) (lf 6376054863) (lf 6376054863)) (node (lf 3227913) (lf 1107975676205858852) (lf 3227913) (lf 3227913))) (node (node (lf 88859811084653856798556166) (lf 9150548916650155622428) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490495621) (lf 1130534357481406472) (lf 13490495621) (lf 13490495621)) (node (lf 974951) (lf 1108019659154571380) (lf 974951) (lf 974951)) (node (lf 3342661) (lf 140750776483888) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221666949) (lf 13087506460) (lf 13221666949) (lf 13221666949)) (node (lf 131404458746023) (lf 6420241649148895789096) (lf 131404458746023) (lf 131404458746023)) (node (lf 52232104501263) (lf 1062934734143586324) (lf 52232104501263) (lf 52232104501263)) (node (lf 136905641320629) (lf 8707754992490189996044) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 7527046286980775231620) (lf 1116999921246863400) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135802102669479) (lf 963864884029276204) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769431) (lf 91269867634726) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153058410180837560) (lf 891794095449096212) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10478020865789331144716) (lf 139651063988302) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12685058205) (lf 9372062987713613070400) (lf 12685058205) (lf 12685058205)) (node (lf 17248821469) (lf 1130538759554515012) (lf 17248821469) (lf 17248821469)) (node (lf 3473693) (lf 7969885242734605287460) (lf 3473693) (lf 3473693))) (node (node (lf 22542605918217) (lf 100067101294636) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575462789314) (lf 1130494775330652172) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8120770601) (lf 738665108900970504) (lf 8120770601) (lf 8120770601)) (node (lf 3359063) (lf 1107994372333289542) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355786375) (lf 12080930868) (lf 13355786375) (lf 13355786375)) (node (lf 1369129474381414440) (lf 7379508369780556333096) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1728659) (lf 1130511268676403222) (lf 1728659) (lf 1728659)) (node (lf 69826975260727) (lf 738668409583337486) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1543675923) (lf 1116999921515298860) (lf 1543675923) (lf 1543675923)) (node (lf 106115288719529) (lf 9371810776238875213870) (lf 106115288719529) (lf 106115288719529)) (node (lf 16711950553) (lf 16845832240) (lf 16711950553) (lf 16711950553)) (node (lf 141304358953183) (lf 891813891356016662) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 319523) (lf 139648446742556) (lf 319523) (lf 319523)) (node (lf 1144019871287656622) (lf 9372062999808240975958) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1876163) (lf 118757658394704) (lf 1876163) (lf 1876163)) (node (lf 3457327) (lf 101166210220070) (lf 3457327) (lf 3457327))) (node (node (lf 92919873962120) (lf 123156980039726) (lf 92919873962120) (lf 92919873962120)) (node (lf 48933703852101) (lf 1130534357749841932) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315742765) (lf 882780299124572168) (lf 7315742765) (lf 7315742765)) (node (lf 3228003) (lf 1107993268392165444) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1204359) (lf 3195253) (lf 140753326932048) (lf 1204359)) (node (lf 90673421238059478307651620) (lf 109964048269376) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663051) (lf 137998239399950) (lf 1663051) (lf 1663051)) (node (lf 13503516619794991923246) (lf 6051207673089068548108) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1006739467) (lf 14362632278) (lf 1006739467) (lf 1006739467)) (node (lf 103916265447589) (lf 1116985074618318888) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098997070428668052) (lf 882795697320525860) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 140204310192311) (lf 1153030365788028942) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1237015) (lf 918839888039215168) (lf 1237015) (lf 1237015)) (node (lf 1548459) (lf 8265042163909842763828) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 138001864130628) (lf 1663131) (lf 1663131)) (node (lf 3219847) (lf 7969741127546529169444) (lf 3219847) (lf 3219847))) (node (node (lf 125906229436549) (lf 9371810766343270563868) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630403) (lf 138001058430984) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 1071986464089030764) (lf 7852564549) (lf 7852564549)) (node (lf 3375425) (lf 12348686384) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630618117) (lf 3539325) (lf 4630618117) (lf 4630618117)) (node (lf 26941189316623) (lf 136353133035596) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960629957) (lf 747682760227078164) (lf 130306960629957) (lf 130306960629957)) (node (lf 7852679251) (lf 891789696731316236) (lf 7852679251) (lf 7852679251))) (node (node (lf 81000834017453136196747268) (lf 810740302842593320) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 65424633258023) (lf 9371756731943835041836) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415255) (lf 140748494503963) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303956299993) (lf 7305649324896429572116) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 5972860937) (lf 112163272900684) (lf 5972860937) (lf 5972860937)) (node (lf 4362575901) (lf 9150548930943806783542) (lf 4362575901) (lf 4362575901)) (node (lf 17114603743) (lf 1130512371275055172) (lf 17114603743) (lf 17114603743)) (node (lf 3195149) (lf 101166076264484) (lf 3195149) (lf 3195149))) (node (node (lf 127005338443943) (lf 95668786282536) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630279) (lf 1130538755527983112) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 140753998102555) (lf 7449927751) (lf 7449927751)) (node (lf 3260743) (lf 17180524592) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1543577607) (lf 819744752848519196) (lf 1543577607) (lf 1543577607)) (node (lf 1071952929991475342) (lf 7895981175048344272936) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535523156041) (lf 1130538756333289492) (lf 44535523156041) (lf 44535523156041)) (node (lf 16712114357) (lf 140746884251660) (lf 16712114357) (lf 16712114357))) (node (node (lf 1216014781350232070) (lf 810742501865848876) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 135801968418967) (lf 9371909854331165917228) (lf 135801968418967) (lf 135801968418967)) (node (lf 66526963769417) (lf 1062940781927301158) (lf 66526963769417) (lf 66526963769417)) (node (lf 25502318700) (lf 6125057705276382412822) (lf 25502318700) (lf 25502318700))) (node (node (lf 12684861589) (lf 1144037463741677664) (lf 12684861589) (lf 12684861589)) (node (lf 4362592311) (lf 8265105225299742343240) (lf 4362592311) (lf 4362592311)) (node (lf 876645) (lf 138001997496390) (lf 876645) (lf 876645)) (node (lf 3195173) (lf 9076689887159191650340) (lf 3195173) (lf 3195173))) (node (node (lf 2751782921) (lf 11543363628) (lf 2751782921) (lf 2751782921)) (node (lf 1035945575395639430) (lf 138001058463756) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282196221107966115880) (lf 828753600028393480) (lf 13282196221107966115880) (lf 13282196221107966115880)) (node (lf 3391835) (lf 17181376592) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11208417415) (lf 12215148598) (lf 11208417415) (lf 11208417415)) (node (lf 92487031301390908245950482) (lf 8264961092519480180776) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14564352197) (lf 137998776270870) (lf 14564352197) (lf 14564352197)) (node (lf 69826975031351) (lf 9002749776382260445198) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12013707411) (lf 918841538044854318) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184565) (lf 9371846805035894243374) (lf 136902151184565) (lf 136902151184565)) (node (lf 778315) (lf 138001997414448) (lf 778315) (lf 778315)) (node (lf 9445881521099734106302) (lf 1107986673470193686) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1368227) (lf 7895963154052764991516) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702576) (lf 138005219033115) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892547) (lf 130852286480464) (lf 1892547) (lf 1892547)) (node (lf 3277107) (lf 140748628820006) (lf 3277107) (lf 3277107))) (node (node (lf 1400875) (lf 105565196386356) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 1130538755796418572) (lf 48933166948361) (lf 48933166948361)) (node (lf 13429720636300764741676) (lf 7969885227341442498568) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3178857) (lf 1153055658179723332) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 90117) (lf 3342697) (lf 140750776565830) (lf 90117)) (node (lf 15772000427) (lf 123157382692916) (lf 15772000427) (lf 15772000427)) (node (lf 5973286921) (lf 1130493675953225742) (lf 5973286921) (lf 5973286921)) (node (lf 15906676909) (lf 1098953083654373384) (lf 15906676909) (lf 15906676909))) (node (node (lf 2751537159) (lf 13422362659) (lf 2751537159) (lf 2751537159)) (node (lf 16308953267) (lf 900812289685913640) (lf 16308953267) (lf 16308953267)) (node (lf 16443482329) (lf 1107970730551590934) (lf 16443482329) (lf 16443482329)) (node (lf 140204444672231) (lf 1153012773601722382) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1946329107) (lf 864790095440904244) (lf 1946329107) (lf 1946329107)) (node (lf 1116994424628740264) (lf 9150548926545760272430) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1810635) (lf 129752774836272) (lf 1810635) (lf 1810635)) (node (lf 141304358969569) (lf 1153030366324899862) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 88255274378863047984037892) (lf 9371720694350722990108) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559225) (lf 1130481580922486792) (lf 12953559225) (lf 12953559225)) (node (lf 1990851) (lf 138005219033168) (lf 1990851) (lf 1990851)) (node (lf 3359031) (lf 891803991053746214) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597579) (lf 3277175) (lf 1153056760375722092) (lf 1597579)) (node (lf 103915460010125) (lf 136352327729216) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 1071941932995690510) (lf 1679437) (lf 1679437)) (node (lf 17114718383) (lf 828752500785184780) (lf 17114718383) (lf 17114718383))) (node (node (lf 13624270987) (lf 15033983072) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025301) (lf 9150593959243499175976) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 137999715794980) (lf 48934106488855) (lf 48934106488855)) (node (lf 9150697582724241866934) (lf 1153040261392826382) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 118209782145171) (lf 1008911880586788928) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564827) (lf 963869282075787316) (lf 1564827) (lf 1564827)) (node (lf 1810637) (lf 129754721378412) (lf 1810637) (lf 1810637)) (node (lf 3350935) (lf 101166076002340) (lf 3350935) (lf 3350935))) (node (node (lf 8412526040113556504708) (lf 8265060165114212745244) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953832472922519257092) (lf 85221278613512) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906676901) (lf 140753327317100) (lf 15906676901) (lf 15906676901)) (node (lf 3522881) (lf 17181376560) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000343173) (lf 3506559) (lf 10000343173) (lf 10000343173)) (node (lf 34637770711055) (lf 17046683726) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062962225558880396) (lf 138001058529300) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9224480056519836713138) (lf 1062950676525318156) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11610988677) (lf 900827139132686376) (lf 11610988677) (lf 11610988677)) (node (lf 11437512780695877238806) (lf 7527172396562072010796) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076798002144061571270) (lf 137999849750566) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641107641) (lf 891813891221798932) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 153937533632520) (lf 1117004870861127756) (lf 153937533632520) (lf 153937533632520)) (node (lf 4094009373) (lf 963875879145553984) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457315920) (lf 1062957274601717828) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260687) (lf 140749837729828) (lf 3260687) (lf 3260687))) (node (node (lf 6715398561535624495238) (lf 11274928168) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 98530627489893313900199942) (lf 698139315498287116) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577847527) (lf 7305577260705321746440) (lf 16577847527) (lf 16577847527)) (node (lf 3457357) (lf 140753461166128) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4764852231) (lf 1144003926019784732) (lf 4764852231) (lf 4764852231)) (node (lf 35737416622125) (lf 7379481348182792060968) (lf 35737416622125) (lf 35737416622125)) (node (lf 1513254010252525640) (lf 1130494776001740822) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 66528440377399) (lf 6051207674188580175886) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 95667109314694) (lf 900814488306475052) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653869361651925142) (lf 7084369475098456277038) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272279) (lf 1130537658029604902) (lf 15101272279) (lf 15101272279)) (node (lf 2089087) (lf 738672807629848598) (lf 2089087) (lf 2089087))) (node (node (lf 1581213) (lf 105563585773596) (lf 1581213) (lf 1581213)) (node (lf 8523341871) (lf 9150548943038434689100) (lf 8523341871) (lf 8523341871)) (node (lf 843811) (lf 1071965573368102982) (lf 843811) (lf 843811)) (node (lf 3211559) (lf 1098968476817162276) (lf 3211559) (lf 3211559))) (node (node (lf 10920688686960707141640) (lf 98967723868206) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 40136939708425) (lf 85221547048972) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 140746615554056) (lf 15906726091) (lf 15906726091)) (node (lf 3408225) (lf 8707755023276515573828) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211631) (lf 9076861042636729712710) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 109963377180726) (lf 1417261) (lf 1417261)) (node (lf 119310502109321) (lf 137998239137806) (lf 119310502109321) (lf 119310502109321)) (node (lf 1957999) (lf 9076861008551869251592) (lf 1957999) (lf 1957999))) (node (node (lf 13490004103) (lf 13691543628) (lf 13490004103) (lf 13490004103)) (node (lf 64324987412517) (lf 9371846801737359360040) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443449493) (lf 140754333909014) (lf 16443449493) (lf 16443449493)) (node (lf 136905775440055) (lf 140747018207246) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10537312403) (lf 963869282075574307) (lf 10537312403) (lf 10537312403)) (node (lf 499763) (lf 7896026217641687826484) (lf 499763) (lf 499763)) (node (lf 1827019) (lf 138005084799024) (lf 1827019) (lf 1827019)) (node (lf 17249018081) (lf 1153055655092715542) (lf 17249018081) (lf 17249018081))) (node (node (lf 95119098552453) (lf 7527082315773431414812) (lf 95119098552453) (lf 95119098552453)) (node (lf 1153027620231151800) (lf 738675560167014408) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 893029) (lf 1130533263338471512) (lf 893029) (lf 893029)) (node (lf 3359035) (lf 140748629082150) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 846771849111306380) (lf 117661166649416) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928820162573) (lf 1107970730014720014) (lf 59928820162573) (lf 59928820162573)) (node (lf 17248936173) (lf 7969732107153134878732) (lf 17248936173) (lf 17248936173))) (node (node (lf 24740957888523) (lf 16644595832) (lf 24740957888523) (lf 24740957888523)) (node (lf 6936804533563976614036) (lf 7895990184446622285868) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151174) (lf 1130533259848810532) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147509) (lf 1153056754067488782) (lf 8121147509) (lf 8121147509))) (node (node (lf 117659959222418) (lf 918844280247222307) (lf 117659959222418) (lf 117659959222418)) (node (lf 2056371) (lf 9150593965840568942644) (lf 2056371) (lf 2056371)) (node (lf 6510338135) (lf 134152767889524) (lf 6510338135) (lf 6510338135)) (node (lf 3547567) (lf 972867685371478052) (lf 3547567) (lf 3547567))) (node (node (lf 56628540203047) (lf 1008892084881047580) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758963909) (lf 1062934733338279944) (lf 13758963909) (lf 13758963909)) (node (lf 1099008066820014244) (lf 1108016360619688046) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3227973) (lf 108857020432432) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074117765) (lf 136350381572163) (lf 11074117765) (lf 11074117765)) (node (lf 96218744414351) (lf 136354475212896) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028331806791) (lf 1130512368053829652) (lf 61028331806791) (lf 61028331806791)) (node (lf 8121131061) (lf 1153029266142167052) (lf 8121131061) (lf 8121131061))) (node (node (lf 13758734477) (lf 107213658636328) (lf 13758734477) (lf 13758734477)) (node (lf 101717107957911) (lf 9371846803936382615596) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061472918) (lf 1130511269750145062) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445854497302812229816) (lf 140749837598740) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1269907) (lf 123158389325902) (lf 1269907) (lf 1269907)) (node (lf 12953559213) (lf 9150548936441364922432) (lf 12953559213) (lf 12953559213)) (node (lf 15101321433) (lf 1098986071620747332) (lf 15101321433) (lf 15101321433)) (node (lf 3375389) (lf 8781532974780047196196) (lf 3375389) (lf 3375389))) (node (node (lf 8486322024707295297670) (lf 139649252048936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023060679) (lf 738675560435449868) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 7305586267904576503816) (lf 16577781927) (lf 16577781927)) (node (lf 3244369) (lf 140750643200068) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9597689991) (lf 13087637548) (lf 9597689991) (lf 9597689991)) (node (lf 1369121227842879528) (lf 8264925063722461151272) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 12470512451469747699730) (lf 101165472858134) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528440279127) (lf 828752500919402510) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 1155209) (lf 1008900885470511148) (lf 1155209) (lf 1155209)) (node (lf 106115288719541) (lf 9371765740242601426990) (lf 106115288719541) (lf 106115288719541)) (node (lf 136904298930391) (lf 140754334040102) (lf 136904298930391) (lf 136904298930391)) (node (lf 1720444884026638398) (lf 972859988790083606) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 15033958556) (lf 117658213859356) (lf 15033958556) (lf 15033958556)) (node (lf 12819292335) (lf 1117010363385823310) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 1130538759688732742) (lf 1892581) (lf 1892581)) (node (lf 3457321) (lf 8781623046772594769956) (lf 3457321) (lf 3457321))) (node (node (lf 101716168319113) (lf 112161863598126) (lf 101716168319113) (lf 101716168319113)) (node (lf 5973286983) (lf 1062934733606715404) (lf 5973286983) (lf 5973286983)) (node (lf 15772246187) (lf 1062950676256882696) (lf 15772246187) (lf 15772246187)) (node (lf 3539297) (lf 1062957271447371844) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 1098997064119550032) (lf 1335429)) (node (lf 59926672416805) (lf 123157516910646) (lf 59926672416805) (lf 59926672416805)) (node (lf 972888033719779464) (lf 891797947900542990) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 69826438094895) (lf 1152999579327774732) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 13490266249) (lf 639043) (lf 13490266249) (lf 13490266249)) (node (lf 101716973740197) (lf 9371864816135868874792) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269854691524) (lf 137999715532836) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 135805995245751) (lf 1153029266276384782) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12147990677) (lf 918834384642531382) (lf 12147990677) (lf 12147990677)) (node (lf 11584834534455200006170) (lf 8265006135112823734324) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056403) (lf 17181138992) (lf 2056403) (lf 2056403)) (node (lf 3162371) (lf 7231871364596804927524) (lf 3162371) (lf 3162371))) (node (node (lf 125905424130181) (lf 9371765730346996776988) (lf 125905424130181) (lf 125905424130181)) (node (lf 614467) (lf 85221278351368) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 1108004265991782488) (lf 7852630117) (lf 7852630117)) (node (lf 3506491) (lf 1153052357631524902) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 8707709974640019669132) (lf 13690847308) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871749) (lf 698140415546802196) (lf 130305886871749) (lf 130305886871749)) (node (lf 2097390) (lf 1153011673955860492) (lf 2097390) (lf 2097390))) (node (node (lf 42334217805837) (lf 774711505823563816) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857884217955877012) (lf 7527082324569524437036) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881943) (lf 1130537657895387172) (lf 122610110881943) (lf 122610110881943)) (node (lf 1693419988264583256) (lf 738671705970737172) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1543675913) (lf 109964249645128) (lf 1543675913) (lf 1543675913)) (node (lf 9224227824150015983770) (lf 7896107283534492270646) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523604055) (lf 17181376667) (lf 8523604055) (lf 8523604055)) (node (lf 3293449) (lf 140748494602276) (lf 3293449) (lf 3293449))) (node (node (lf 88859811120682653817520134) (lf 9371909845535072895004) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15369609413) (lf 1098963530357309448) (lf 15369609413) (lf 15369609413)) (node (lf 843847) (lf 1130538762775740532) (lf 843847) (lf 843847)) (node (lf 3162439) (lf 118753162035248) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221798021) (lf 756694358065217564) (lf 13221798021) (lf 13221798021)) (node (lf 131403384938639) (lf 7379472340983537303592) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197523471) (lf 1130533258775068692) (lf 61028197523471) (lf 61028197523471)) (node (lf 16443662517) (lf 1153030365653811212) (lf 16443662517) (lf 16443662517))) (node (node (lf 1171471) (lf 1144006675268616232) (lf 1171471) (lf 1171471)) (node (lf 135802102669463) (lf 1116987273641574444) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288983) (lf 137999850012710) (lf 6510288983) (lf 6510288983)) (node (lf 2089211) (lf 140747421122580) (lf 2089211) (lf 2089211))) (node (node (lf 1279055281468424212) (lf 1008923977362178134) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 12684992669) (lf 9150503904843137646664) (lf 12684992669) (lf 12684992669)) (node (lf 17248821465) (lf 140750642962500) (lf 17248821465) (lf 17248821465)) (node (lf 3490077) (lf 8707755005684329529380) (lf 3490077) (lf 3490077))) (node (node (lf 2751782949) (lf 105564659515436) (lf 2751782949) (lf 2751782949)) (node (lf 963880284776317062) (lf 85221546786828) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1621361843396968520) (lf 828752500516749320) (lf 1621361843396968520) (lf 1621361843396968520)) (node (lf 3490135) (lf 140750777417798) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10134610055) (lf 12080144436) (lf 10134610055) (lf 10134610055)) (node (lf 1466419) (lf 7379517376979811090472) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 891797948437413910) (lf 16309215443) (lf 16309215443)) (node (lf 65428660084791) (lf 7969732108252646506510) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 3422724115) (lf 1144008874291871788) (lf 3422724115) (lf 3422724115)) (node (lf 136902151184567) (lf 900815588220796974) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711885001) (lf 107762541953072) (lf 16711885001) (lf 16711885001)) (node (lf 141304358953151) (lf 101165136740374) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 352291) (lf 7379454319987958022172) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 16844718107) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 138003205521488) (lf 1876131) (lf 1876131)) (node (lf 3178801) (lf 91264834207782) (lf 3178801) (lf 3178801))) (node (node (lf 828755251310133384) (lf 136351119769646) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5436416069) (lf 1098963530625744908) (lf 5436416069) (lf 5436416069)) (node (lf 7315693645) (lf 7969876220142187741192) (lf 7315693645) (lf 7315693645)) (node (lf 3260771) (lf 140750642348100) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1335431) (lf 3277173) (lf 140753863868496) (lf 1335431)) (node (lf 90673421238057828838834188) (lf 112163071557696) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5302231115) (lf 972862741193359374) (lf 5302231115) (lf 5302231115)) (node (lf 17114718443) (lf 828744804203675660) (lf 17114718443) (lf 17114718443))) (node (node (lf 5033271307) (lf 14362001475) (lf 5033271307) (lf 5033271307)) (node (lf 103916265447573) (lf 1144006672785195048) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269451923604) (lf 1130511269615927332) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 135805189939383) (lf 972855590743834638) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 5838659591) (lf 918841539252813888) (lf 5838659591) (lf 5838659591)) (node (lf 1548443) (lf 9150485879449511854132) (lf 1548443) (lf 1548443)) (node (lf 9224371956932425629850) (lf 108864000450630) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227907) (lf 8707610890496253411364) (lf 3227907) (lf 3227907))) (node (node (lf 6641602578041397330052) (lf 7527172387765978988572) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663171) (lf 882790748243132424) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 1130534364192292972) (lf 7852564517) (lf 7852564517)) (node (lf 3408193) (lf 118759604551728) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483200005) (lf 3359103) (lf 2483200005) (lf 2483200005)) (node (lf 61026184060967) (lf 139651667968076) (lf 61026184060967) (lf 61026184060967)) (node (lf 121509793800333) (lf 1130494775867523092) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577896691) (lf 76971183046668) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537246859) (lf 819747502097350696) (lf 10537246859) (lf 10537246859)) (node (lf 65425170161703) (lf 7896026213243641315372) (lf 65425170161703) (lf 65425170161703)) (node (lf 118211661586583) (lf 140748495478820) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956299961) (lf 738671708118220820) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 153933104447496) (lf 963882483530252364) (lf 153933104447496) (lf 153933104447496)) (node (lf 532541) (lf 9371909859828724056118) (lf 532541) (lf 532541)) (node (lf 17114587351) (lf 107762542051396) (lf 17114587351) (lf 17114587351)) (node (lf 3244301) (lf 972878685588357156) (lf 3244301) (lf 3244301))) (node (node (lf 100616656707719) (lf 100066832859176) (lf 100616656707719) (lf 100616656707719)) (node (lf 47834058006599) (lf 140747891343368) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927719) (lf 140753998405750) (lf 7449927719) (lf 7449927719)) (node (lf 3293511) (lf 1062968266563715120) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2617319431) (lf 864780749122306076) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664260750) (lf 8264916056523206393896) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750412365) (lf 140754333892628) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443547829) (lf 8707836057283482812428) (lf 16443547829) (lf 16443547829))) (node (node (lf 9961593105863866925062) (lf 878300894926897196) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 135802505322663) (lf 9150593961442522431532) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288969) (lf 1130533259983028262) (lf 6510288969) (lf 6510288969)) (node (lf 208914994790460) (lf 738672805482364950) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 12684861581) (lf 94568469331996) (lf 12684861581) (lf 12684861581)) (node (lf 4362592303) (lf 9150548940839411433544) (lf 4362592303) (lf 4362592303)) (node (lf 942181) (lf 972886381565771846) (lf 942181) (lf 942181)) (node (lf 3227941) (lf 1153030367264423972) (lf 3227941) (lf 3227941))) (node (node (lf 26940786647049) (lf 117659287601196) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646665) (lf 882790748511567884) (lf 1646665) (lf 1646665)) (node (lf 1621361843396739112) (lf 747672310303211528) (lf 1621361843396739112) (lf 1621361843396739112)) (node (lf 3490139) (lf 1108004267937939544) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13355901063) (lf 12214362166) (lf 13355901063) (lf 13355901063)) (node (lf 12282405043) (lf 9150404808059149271080) (lf 12282405043) (lf 12282405043)) (node (lf 16443449555) (lf 1130522263792844822) (lf 16443449555) (lf 16443449555)) (node (lf 113038991888536552793096246) (lf 9076536752677232869390) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12013723795) (lf 95668451000366) (lf 12013723795) (lf 12013723795)) (node (lf 136901614280873) (lf 918829986730311726) (lf 136901614280873) (lf 136901614280873)) (node (lf 778267) (lf 10402529328) (lf 778267) (lf 778267)) (node (lf 9445881521099733975230) (lf 140749837615126) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1400995) (lf 8264898035527627112476) (lf 1400995) (lf 1400995)) (node (lf 175926223028272) (lf 17181925403) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892515) (lf 138004682096720) (lf 1892515) (lf 1892515)) (node (lf 3309875) (lf 1107986674543935526) (lf 3309875) (lf 3309875))) (node (node (lf 3154485291) (lf 109963242962996) (lf 3154485291) (lf 3154485291)) (node (lf 4899512329) (lf 140754333827084) (lf 4899512329) (lf 4899512329)) (node (lf 15906726093) (lf 9002902895471056437256) (lf 15906726093) (lf 15906726093)) (node (lf 3211625) (lf 972886377069412422) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 286725) (lf 3244397) (lf 8707836089169320017990) (lf 286725)) (node (lf 11745452171) (lf 136351522422836) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125765) (lf 747682759824424974) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906480301) (lf 1107960283043332104) (lf 15906480301) (lf 15906480301))) (node (node (lf 4899282953) (lf 13423108168) (lf 4899282953) (lf 4899282953)) (node (lf 16308920467) (lf 7896107275837910876200) (lf 16308920467) (lf 16308920467)) (node (lf 14832836757) (lf 1130538756467507222) (lf 14832836757) (lf 14832836757)) (node (lf 140204444672215) (lf 101164599607310) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1946329093) (lf 918833285130903604) (lf 1946329093) (lf 1946329093)) (node (lf 1116998273120780456) (lf 9371909855430677545006) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 2056413) (lf 138004547862576) (lf 2056413) (lf 2056413)) (node (lf 141304358969537) (lf 140747555340310) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 88255274414891845003001860) (lf 6715398554930970476572) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 141300197728441) (lf 698139315229851656) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990819) (lf 17181139024) (lf 1990819) (lf 1990819)) (node (lf 3408183) (lf 1153030367398641702) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335443) (lf 3342711) (lf 1335443) (lf 1335443)) (node (lf 130304812884133) (lf 139650862661696) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551710733) (lf 1130534357884059662) (lf 59928551710733) (lf 59928551710733)) (node (lf 140203773485231) (lf 7231862344203410636812) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13624500363) (lf 16643981347) (lf 13624500363) (lf 13624500363)) (node (lf 103915996881045) (lf 9372062974519473537064) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426915254295) (lf 972867689868099620) (lf 65426915254295) (lf 65426915254295)) (node (lf 9372063017957162926262) (lf 9076861011850404134926) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 118209782145159) (lf 1008913531800387648) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056383) (lf 1008905279020580916) (lf 2056383) (lf 2056383)) (node (lf 1810589) (lf 138004548485228) (lf 1810589) (lf 1810589)) (node (lf 3416479) (lf 882795691481890852) (lf 3416479) (lf 3416479))) (node (node (lf 1368103) (lf 9150503880653881835548) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 137997836746760) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 140754334613612) (lf 16443547845) (lf 16443547845)) (node (lf 3547567) (lf 891820483057057840) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3539327) (lf 11074084997) (lf 11074084997)) (node (lf 61026049777679) (lf 123159664394326) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097464460) (lf 882790749048438804) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007157) (lf 140749837533196) (lf 2007157) (lf 2007157))) (node (node (lf 13758472325) (lf 918841537642201128) (lf 13758472325) (lf 13758472325)) (node (lf 11437512784544503480342) (lf 900814488709169196) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8191327264458147414166) (lf 101166211096614) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956054201) (lf 101165002522644) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1269787) (lf 1144026468625399884) (lf 1269787) (lf 1269787)) (node (lf 499757) (lf 1008911876090347584) (lf 499757) (lf 499757)) (node (lf 193520556818520) (lf 1130533261996294212) (lf 193520556818520) (lf 193520556818520)) (node (lf 3277079) (lf 7305793448880598712356) (lf 3277079) (lf 3277079))) (node (node (lf 8486322024707362447522) (lf 117659019165736) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 98531217785703672605851654) (lf 1130484879725854732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911047) (lf 666607517010395144) (lf 16040911047) (lf 16040911047)) (node (lf 3359055) (lf 140753998102576) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2617434119) (lf 11275624488) (lf 2617434119) (lf 2617434119)) (node (lf 35737416622121) (lf 7527055300772736909352) (lf 35737416622121) (lf 35737416622121)) (node (lf 1513262256791076936) (lf 82466593529878) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 69827109511271) (lf 1153003977508569102) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 9597722761) (lf 918828892922937388) (lf 9597722761) (lf 9597722761)) (node (lf 9076626847213796245654) (lf 7379517380278345973806) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384969) (lf 1107976778201088038) (lf 14564384969) (lf 14564384969)) (node (lf 1720444884563640414) (lf 1153012774138593302) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1843357) (lf 109961632350236) (lf 1843357) (lf 1843357)) (node (lf 12953575607) (lf 9150593979034708475980) (lf 12953575607) (lf 12953575607)) (node (lf 876579) (lf 1130534361642156102) (lf 876579) (lf 876579)) (node (lf 3227943) (lf 1107975676206120996) (lf 3227943) (lf 3227943))) (node (node (lf 101716168335525) (lf 100067235512366) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933703852103) (lf 137998105182220) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906726059) (lf 891813890416492552) (lf 15906726059) (lf 15906726059)) (node (lf 3440993) (lf 8781541999571487998020) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1106053) (lf 3244399) (lf 1153055658313941062) (lf 1106053)) (node (lf 26941055131685) (lf 112162400469046) (lf 26941055131685) (lf 26941055131685)) (node (lf 118760746303684) (lf 138001058480142) (lf 118760746303684) (lf 118760746303684)) (node (lf 69826438324303) (lf 1153055654153191432) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11342520453) (lf 13690830915) (lf 11342520453) (lf 11342520453)) (node (lf 64324987297813) (lf 7896125290236420390952) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443482309) (lf 747687708499165220) (lf 16443482309) (lf 16443482309)) (node (lf 136905775308983) (lf 140749837549582) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12147925139) (lf 963869287243235380) (lf 12147925139) (lf 12147925139)) (node (lf 516147) (lf 9371765743541136310324) (lf 516147) (lf 516147)) (node (lf 2056415) (lf 135250333057072) (lf 2056415) (lf 2056415)) (node (lf 17249018049) (lf 1153056754604359702) (lf 17249018049) (lf 17249018049))) (node (node (lf 125905692598437) (lf 8264952078723155656732) (lf 125905692598437) (lf 125905692598437)) (node (lf 1597507) (lf 1130493675550572552) (lf 1597507) (lf 1597507)) (node (lf 958565) (lf 1071975468972752984) (lf 958565) (lf 958565)) (node (lf 3391803) (lf 8781623047872106397734) (lf 3391803) (lf 3391803)))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 1062952877763674276) (lf 123158724870216) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928551661581) (lf 1130538755930636302) (lf 59928551661581) (lf 59928551661581)) (node (lf 17181819116) (lf 8781388846397831544844) (lf 17181819116) (lf 17181819116))) (node (node (lf 42333143932939) (lf 17046986878) (lf 42333143932939) (lf 42333143932939)) (node (lf 9002857885867424759972) (lf 8264925065921484406828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151126) (lf 1071946881670430756) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440393817) (lf 828744804740546580) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 963870385950048390) (lf 918844286085726280) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1400987) (lf 9371954894725486215220) (lf 1400987) (lf 1400987)) (node (lf 6510338127) (lf 138005085356148) (lf 6510338127) (lf 6510338127)) (node (lf 3178761) (lf 1071946878650023972) (lf 3178761) (lf 3178761))) (node (node (lf 88858040197222780681601030) (lf 1116978477548552220) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125907840344261) (lf 1130533257969762312) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 1130538762373087342) (lf 1892455) (lf 1892455)) (node (lf 3260741) (lf 972886377069330480) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221601413) (lf 10940022812) (lf 13221601413) (lf 13221601413)) (node (lf 131403384971431) (lf 139653010145376) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535523106831) (lf 85222083919892) (lf 44535523106831) (lf 44535523106831)) (node (lf 13724918087124272316468) (lf 891789697402585100) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 95118293049477) (lf 1008913530189774888) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015777091751) (lf 918828887218683948) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 891803996086911014) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1121531563521802424) (lf 882786896194338836) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1269899) (lf 136347495546947) (lf 1269899) (lf 1269899)) (node (lf 12953559197) (lf 9371909865326282195008) (lf 12953559197) (lf 12953559197)) (node (lf 17248821471) (lf 1130537660042870852) (lf 17248821471) (lf 17248821471)) (node (lf 3391773) (lf 9002893903664964468772) (lf 3391773) (lf 3391773))) (node (node (lf 1384489) (lf 95669054717996) (lf 1384489) (lf 1384489)) (node (lf 118210990497927) (lf 1130493675819008012) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503777959) (lf 675614716265152520) (lf 15503777959) (lf 15503777959)) (node (lf 3162451) (lf 108863999836230) (lf 3162451) (lf 3162451)))) (node (node (node (lf 10134560903) (lf 11678277678) (lf 10134560903) (lf 10134560903)) (node (lf 1369129474381430828) (lf 9150368779262130241576) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1761491) (lf 138001058545686) (lf 1761491) (lf 1761491)) (node (lf 66528440148023) (lf 7231862345302922264590) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 9530605704) (lf 1008913530458210348) (lf 9530605704) (lf 9530605704)) (node (lf 101717107974313) (lf 864786791201767470) (lf 101717107974313) (lf 101717107974313)) (node (lf 136903762043081) (lf 12348424219) (lf 136903762043081) (lf 136903762043081)) (node (lf 14093884494345342271550) (lf 140747555078166) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1335331) (lf 123155772080156) (lf 1335331) (lf 1335331)) (node (lf 17114325175) (lf 1144031961552699470) (lf 17114325175) (lf 17114325175)) (node (lf 1925349) (lf 140750777180230) (lf 1925349) (lf 1925349)) (node (lf 3457325) (lf 9076861023945032040484) (lf 3457325) (lf 3457325))) (node (node (lf 828755251310133384) (lf 11677581358) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 48933166964745) (lf 1130533258238197772) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941613) (lf 1107986672530669576) (lf 1941613) (lf 1941613)) (node (lf 3162467) (lf 1071964470836330564) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 140751984590928) (lf 1597573)) (node (lf 59926672416781) (lf 136351656640566) (lf 59926672416781) (lf 59926672416781)) (node (lf 118760746303624) (lf 1130512367651176462) (lf 118760746303624) (lf 118760746303624)) (node (lf 13503584176538450182222) (lf 666609713886167052) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 900812293645844612) (lf 1597518) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 99517816152213) (lf 963862685006020648) (lf 99517816152213) (lf 99517816152213)) (node (lf 990910679371776148) (lf 101166076878884) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 140204310323415) (lf 891790796914212878) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12147925125) (lf 963870386754863158) (lf 12147925125) (lf 12147925125)) (node (lf 1564861) (lf 9371810779537410097204) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 17181925424) (lf 1728667) (lf 1728667)) (node (lf 3187075) (lf 7305658340891777351716) (lf 3187075) (lf 3187075))) (node (node (lf 99517413499013) (lf 7896071240443822080028) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 137997836484616) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 1130538760896692312) (lf 7315693637) (lf 7315693637)) (node (lf 3522875) (lf 107764488110128) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409392645) (lf 3441021) (lf 1409392645) (lf 1409392645)) (node (lf 1062952877763625100) (lf 117661435084876) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 112713566560397) (lf 738675560972320788) (lf 112713566560397) (lf 112713566560397)) (node (lf 2097388) (lf 1153012773467504652) (lf 2097388) (lf 2097388))) (node (node (lf 9887652997285959254020) (lf 878296496611885096) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 9002857885867424645268) (lf 810742496161595436) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415303) (lf 1107975678689460260) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956300021) (lf 828752501322055700) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 5972877333) (lf 1117002666804314179) (lf 5972877333) (lf 5972877333)) (node (lf 4362575925) (lf 9150485880549023481910) (lf 4362575925) (lf 4362575925)) (node (lf 8523604047) (lf 17181925560) (lf 8523604047) (lf 8523604047)) (node (lf 3326217) (lf 882806693040783396) (lf 3326217) (lf 3326217))) (node (node (lf 88859811120685952352403462) (lf 9372062967922403770396) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758931077) (lf 1130537656016338952) (lf 13758931077) (lf 13758931077)) (node (lf 843815) (lf 140753864188020) (lf 843815) (lf 843815)) (node (lf 3211591) (lf 129749620490288) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1105927) (lf 774708756574732316) (lf 1105927) (lf 1105927)) (node (lf 855780147877691534) (lf 7527046293573482151976) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100949364644900102929465414) (lf 1071941933398343700) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16712114405) (lf 972854491232206860) (lf 16712114405) (lf 16712114405))) (node (node (lf 43433863536651) (lf 783720904101576748) (lf 43433863536651) (lf 43433863536651)) (node (lf 100617327796375) (lf 8265105209906579554348) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973401673) (lf 972868789379727398) (lf 5973401673) (lf 5973401673)) (node (lf 2056435) (lf 1153040261795479572) (lf 2056435) (lf 2056435))) (node (node (lf 1279055281468424204) (lf 1117010366271782998) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 864795044384964764) (lf 963880277192065096) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1153045214564942040) (lf 140754334285892) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522845) (lf 8781541981979301953572) (lf 3522845) (lf 3522845))) (node (node (lf 26940786663433) (lf 109962706092076) (lf 26940786663433) (lf 26940786663433)) (node (lf 1035937878814244998) (lf 137998104920076) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1621361843396968488) (lf 738665111048454152) (lf 1621361843396968488) (lf 1621361843396968488)) (node (lf 3277145) (lf 118759604551760) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11208351879) (lf 13087703092) (lf 11208351879) (lf 11208351879)) (node (lf 3691421747) (lf 819747496393097256) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 1130512368188047382) (lf 14430134419) (lf 14430134419)) (node (lf 69826975162455) (lf 8707601871202370748430) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 5570207763) (lf 819750800632234030) (lf 5570207763) (lf 5570207763)) (node (lf 136901614297257) (lf 7896107279136445759534) (lf 136901614297257) (lf 136901614297257)) (node (lf 136904298930377) (lf 138001863180336) (lf 136904298930377) (lf 136904298930377)) (node (lf 140204310388959) (lf 972878684648833046) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 417827) (lf 7527028272577902870556) (lf 417827) (lf 417827)) (node (lf 1441187619047702576) (lf 138004682096667) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925351) (lf 129752774836304) (lf 1925351) (lf 1925351)) (node (lf 3244337) (lf 972868784883105830) (lf 3244337) (lf 3244337))) (node (node (lf 101166412513416) (lf 139649654702126) (lf 101166412513416) (lf 101166412513416)) (node (lf 44535120437257) (lf 1130537656284774412) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693613) (lf 1153029265873731592) (lf 7315693613) (lf 7315693613)) (node (lf 3309923) (lf 1153040265016705092) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1597575) (lf 3309941) (lf 9076861052532334362712) (lf 1597575)) (node (lf 95119232770189) (lf 12885540928) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772262603) (lf 1130522263255973902) (lf 15772262603) (lf 15772262603)) (node (lf 16040943791) (lf 1153003977374351372) (lf 16040943791) (lf 16040943791))) (node (node (lf 9597722763) (lf 14362894422) (lf 9597722763) (lf 9597722763)) (node (lf 134702859493557) (lf 8265105207707556298792) (lf 134702859493557) (lf 134702859493557)) (node (lf 1098999269854576788) (lf 891802896575283236) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 9372063017957968363734) (lf 1071934784022380558) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 5838921751) (lf 105564055650368) (lf 5838921751) (lf 5838921751)) (node (lf 2056381) (lf 9371846808334429126708) (lf 2056381) (lf 2056381)) (node (lf 1843421) (lf 138001998348358) (lf 1843421) (lf 1843421)) (node (lf 3293443) (lf 8781397866791225835556) (lf 3293443) (lf 3293443))) (node (node (lf 8412526040113757855906) (lf 8265042150715703230492) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1728707) (lf 1130511267736879112) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 1130537662727225452) (lf 6778560549) (lf 6778560549)) (node (lf 3440961) (lf 129754720993328) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 61026184060943) (lf 14362001486) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886822541) (lf 85222083657748) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662515) (lf 972854491231944716) (lf 16443662515) (lf 16443662515))) (node (node (lf 11610988683) (lf 900812289282998307) (lf 11610988683) (lf 11610988683)) (node (lf 65424633159703) (lf 7896071249239915102252) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976533143) (lf 140754334023716) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775325369) (lf 101165002260500) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1261056275651919880) (lf 1008918477656555596) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 4094074925) (lf 9150485886046581620800) (lf 4094074925) (lf 4094074925)) (node (lf 139653010940118) (lf 138001863278660) (lf 139653010940118) (lf 139653010940118)) (node (lf 3162383) (lf 1062950678135930916) (lf 3162383) (lf 3162383))) (node (node (lf 127005875314855) (lf 105564391079976) (lf 127005875314855) (lf 127005875314855)) (node (lf 56630687948871) (lf 140754333794312) (lf 56630687948871) (lf 56630687948871)) (node (lf 7986798663) (lf 140754334695542) (lf 7986798663) (lf 7986798663)) (node (lf 3342663) (lf 1071975465952673840) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4764803079) (lf 85767142006812) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664227982) (lf 6641611585233067819048) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750412361) (lf 738675561106538518) (lf 53331750412361) (lf 53331750412361)) (node (lf 1117027414004498612) (lf 1153040261258608652) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1216014783430647814) (lf 819749701120606252) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 135801968320663) (lf 9371954890327439704108) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120967257) (lf 1071947981182058534) (lf 8120967257) (lf 8120967257)) (node (lf 25502318652) (lf 828752501456273430) (lf 25502318652) (lf 25502318652))) (node (node (lf 14832345229) (lf 95667980976156) (lf 14832345229) (lf 14832345229)) (node (lf 8523358271) (lf 9371909869724328706120) (lf 8523358271) (lf 8523358271)) (node (lf 827427) (lf 1130522267014070342) (lf 827427) (lf 827427)) (node (lf 3309861) (lf 972867685371740196) (lf 3309861) (lf 3309861))) (node (node (lf 3288670245) (lf 123156845821996) (lf 3288670245) (lf 3288670245)) (node (lf 44535120453701) (lf 1130511268005314572) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621361843262521384) (lf 1153012773199069192) (lf 1621361843262521384) (lf 1621361843262521384)) (node (lf 3539291) (lf 1108015263054217324) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13356032135) (lf 12886237248) (lf 13356032135) (lf 13356032135)) (node (lf 12148170899) (lf 7379562412976084877352) (lf 12148170899) (lf 12148170899)) (node (lf 14564352149) (lf 1062934734277804054) (lf 14564352149) (lf 14564352149)) (node (lf 140204444672243) (lf 1153011674090078222) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 14161207443) (lf 107214061289518) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184553) (lf 963865983540903982) (lf 136902151184553) (lf 136902151184553)) (node (lf 1558297153620230170) (lf 16844980272) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 9445881521099197104318) (lf 882787995705966614) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1466531) (lf 9371702679952213475356) (lf 1466531) (lf 1466531)) (node (lf 175926223011888) (lf 698134917183275016) (lf 175926223011888) (lf 175926223011888)) (node (lf 1990891) (lf 134150821412944) (lf 1990891) (lf 1990891)) (node (lf 3375413) (lf 7305793449980110340134) (lf 3375413) (lf 3375413))) (node (node (lf 7181033515) (lf 112162266251316) (lf 7181033515) (lf 7181033515)) (node (lf 5973352521) (lf 698140415144149006) (lf 5973352521) (lf 5973352521)) (node (lf 15906726061) (lf 9076689871766028861448) (lf 15906726061) (lf 15906726061)) (node (lf 3228009) (lf 1071965570347958342) (lf 3228009) (lf 3228009)))))) (node (node (node (node (node (lf 90119) (lf 3309933) (lf 8781623065464292442182) (lf 90119)) (node (lf 15772016811) (lf 139650057355316) (lf 15772016811) (lf 15772016811)) (node (lf 110514274869385) (lf 1130494775464869902) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307497500845) (lf 140746615816200) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9740205152082650513412) (lf 13422362691) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8929043885775664726162) (lf 8265042157312772997160) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443449541) (lf 140747554906134) (lf 16443449541) (lf 16443449541)) (node (lf 140204444672183) (lf 78070694674446) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 3557007381) (lf 918841538447507508) (lf 3557007381) (lf 3557007381)) (node (lf 1116998273120764072) (lf 9371954891426951331886) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1810587) (lf 138004682096688) (lf 1810587) (lf 1810587)) (node (lf 17249067233) (lf 1153040261929697302) (lf 17249067233) (lf 17249067233))) (node (node (lf 88255274414894044026257412) (lf 783712102304301084) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17248559293) (lf 698140414741495816) (lf 17248559293) (lf 17248559293)) (node (lf 8929278100447367282850) (lf 17181925456) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424567) (lf 972868784883367974) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3424633) (lf 1597587) (lf 1597587)) (node (lf 130303739076749) (lf 112163608428616) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162629) (lf 1098963530759962638) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203773452463) (lf 7305649320498383061004) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7453250302387237781643) (lf 16644333688) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702859460757) (lf 7379481350381815316524) (lf 134702859460757) (lf 134702859460757)) (node (lf 47834326425623) (lf 1130522264732368932) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372058511608756486326) (lf 1153052356020912142) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 100065692762246) (lf 1116998271643877440) (lf 100065692762246) (lf 100065692762246)) (node (lf 1466539) (lf 9150548929844295155764) (lf 1466539) (lf 1466539)) (node (lf 14832738461) (lf 130854233006190) (lf 14832738461) (lf 14832738461)) (node (lf 3449251) (lf 891802890870849572) (lf 3449251) (lf 3449251))) (node (node (lf 30239724216359) (lf 9371864809538799108124) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953940559313576148996) (lf 972862740790706184) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547813) (lf 1099009161364930670) (lf 16443547813) (lf 16443547813)) (node (lf 3178821) (lf 107757508788272) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221568645) (lf 1335363) (lf 13221568645) (lf 13221568645)) (node (lf 91277957943850287122169894) (lf 136353804124246) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854107422429315212) (lf 1130511268542185492) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121131123) (lf 7305793435686459179020) (lf 8121131123) (lf 8121131123))) (node (node (lf 11611119757) (lf 92364211552291) (lf 11611119757) (lf 11611119757)) (node (lf 93696104730988573316399126) (lf 7896107278036934131756) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061571222) (lf 138001058676774) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058410315284696) (lf 972878684514615316) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 237595) (lf 117658683621454) (lf 237595) (lf 237595)) (node (lf 499741) (lf 1144019866924728384) (lf 499741) (lf 499741)) (node (lf 193520556818512) (lf 1071964473856475204) (lf 193520556818512) (lf 193520556818512)) (node (lf 3408153) (lf 882795692287361060) (lf 3408153) (lf 3408153))) (node (node (lf 8486285992611741450374) (lf 123156577386536) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821732469624815622) (lf 698140415009931276) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 1153002877594271752) (lf 16040911015) (lf 16040911015)) (node (lf 3178833) (lf 891820490707484740) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4764917767) (lf 11544059948) (lf 4764917767) (lf 4764917767)) (node (lf 35737416605737) (lf 783718699374067752) (lf 35737416605737) (lf 35737416605737)) (node (lf 1513262256791060552) (lf 85222217875478) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 69827109511255) (lf 6125057700878335901710) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1171597) (lf 918841537910636588) (lf 1171597) (lf 1171597)) (node (lf 9076653869361651826838) (lf 819750794927980590) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885015) (lf 1130538757541249062) (lf 16711885015) (lf 16711885015)) (node (lf 1720444884563640382) (lf 101165136478230) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 15101075613) (lf 112160655638556) (lf 15101075613) (lf 15101075613)) (node (lf 12953575599) (lf 9372062994310682837068) (lf 12953575599) (lf 12953575599)) (node (lf 942147) (lf 1130537660177088582) (lf 942147) (lf 942147)) (node (lf 3309863) (lf 140748494864420) (lf 3309863) (lf 3309863))) (node (node (lf 92919941079177) (lf 105564793733166) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436416071) (lf 972862741059141644) (lf 5436416071) (lf 5436416071)) (node (lf 16040943819) (lf 101164197216264) (lf 16040943819) (lf 16040943819)) (node (lf 3490145) (lf 1153030369411907652) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1153056757825585222) (lf 1138821)) (node (lf 59926403964941) (lf 12214452278) (lf 59926403964941) (lf 59926403964941)) (node (lf 972888033719779464) (lf 882790748645785614) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 69826438324271) (lf 1153056753664835592) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 13490004101) (lf 13691805772) (lf 13490004101) (lf 13490004101)) (node (lf 11363464594523139899412) (lf 8265060171711282511912) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 14832672917) (lf 1130494776941264932) (lf 14832672917) (lf 14832672917)) (node (lf 140204310421719) (lf 7305793436785970806798) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 99516339626117) (lf 1008913530995081268) (lf 99516339626117) (lf 99516339626117)) (node (lf 516123) (lf 7379562419573154644020) (lf 516123) (lf 516123)) (node (lf 1826971) (lf 138005219033136) (lf 1826971) (lf 1826971)) (node (lf 17248821441) (lf 747687701318516772) (lf 17248821441) (lf 17248821441))) (node (node (lf 99517145063557) (lf 9371756723147742019612) (lf 99517145063557) (lf 99517145063557)) (node (lf 565315) (lf 747682759421771784) (lf 565315) (lf 565315)) (node (lf 827461) (lf 1130534362850115672) (lf 827461) (lf 827461)) (node (lf 3440955) (lf 1153040263003439142) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409359877) (lf 3375485) (lf 1409359877) (lf 1409359877)) (node (lf 1062944631225090188) (lf 136352864600136) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12249124497688531386436) (lf 140747891392526) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1949932) (lf 9002749775282748817420) (lf 1949932) (lf 1949932))) (node (node (lf 24740957888517) (lf 17046683715) (lf 24740957888517) (lf 24740957888517)) (node (lf 9002857885867424759956) (lf 6715425585324827770924) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215052822) (lf 1130534359360454692) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147481) (lf 1153003977911222292) (lf 8121147481) (lf 8121147481))) (node (node (lf 117659959222406) (lf 918844288233209928) (lf 117659959222406) (lf 117659959222406)) (node (lf 2056363) (lf 9372062981116543303732) (lf 2056363) (lf 2056363)) (node (lf 8523620447) (lf 135252279517302) (lf 8523620447) (lf 8523620447)) (node (lf 3211529) (lf 1098968476816900132) (lf 3211529) (lf 3211529))) (node (node (lf 88859811120685952419553314) (lf 1144000075715428380) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15369576645) (lf 1071941932593037320) (lf 15369576645) (lf 15369576645)) (node (lf 909415) (lf 140754334629998) (lf 909415) (lf 909415)) (node (lf 3293509) (lf 1062958370958917680) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074183301) (lf 10469531676) (lf 11074183301) (lf 11074183301)) (node (lf 105015105872015) (lf 139654620758136) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028331806735) (lf 137998642053140) (lf 61028331806735) (lf 61028331806735)) (node (lf 16712114419) (lf 7969885229540465754124) (lf 16712114419) (lf 16712114419))) (node (node (lf 112711552966797) (lf 1116985077504344104) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107859607) (lf 9150503889449974857772) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 1130512369261789222) (lf 1777753) (lf 1777753)) (node (lf 1153058410315055288) (lf 1153029266679037972) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1286173) (lf 136352529055822) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 9371954901322555981888) (lf 12685058221) (lf 12685058221)) (node (lf 15101305049) (lf 1107993270875504708) (lf 15101305049) (lf 15101305049)) (node (lf 3440925) (lf 891802891542118436) (lf 3440925) (lf 3440925))) (node (node (lf 26940786663461) (lf 98967589650476) (lf 26940786663461) (lf 26940786663461)) (node (lf 127008023044231) (lf 747682759690207244) (lf 127008023044231) (lf 127008023044231)) (node (lf 1108016365720617126) (lf 1153003977105915912) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3293523) (lf 972886383511928902) (lf 3293523) (lf 3293523)))) (node (node (node (lf 11208302727) (lf 11677491246) (lf 11208302727) (lf 11208302727)) (node (lf 1369129474381430824) (lf 9371729708147047514152) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1990867) (lf 882790749182656534) (lf 1990867) (lf 1990867)) (node (lf 69826975260759) (lf 7305649321597894688782) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1204243) (lf 1116987276527599660) (lf 1204243) (lf 1204243)) (node (lf 136901614297269) (lf 8265006131814288850990) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101272265) (lf 12349300784) (lf 15101272265) (lf 15101272265)) (node (lf 141304358953199) (lf 882806692101259286) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 303139) (lf 136349911810076) (lf 303139) (lf 303139)) (node (lf 17114325167) (lf 9150593984532266614870) (lf 17114325167) (lf 17114325167)) (node (lf 1990885) (lf 140754334302278) (lf 1990885) (lf 1990885)) (node (lf 3359023) (lf 9076870031144286797860) (lf 3359023) (lf 3359023))) (node (node (lf 101166412513444) (lf 117659421818926) (lf 101166412513444) (lf 101166412513444)) (node (lf 4899528713) (lf 1071941932861472780) (lf 4899528713) (lf 4899528713)) (node (lf 7315742797) (lf 7305793433487435923464) (lf 7315742797) (lf 7315742797)) (node (lf 3195235) (lf 1098986069003206724) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1138823) (lf 3178869) (lf 1108015258624950352) (lf 1138823)) (node (lf 59926403915789) (lf 139650191573046) (lf 59926403915789) (lf 59926403915789)) (node (lf 118760746287240) (lf 85221681266702) (lf 118760746287240) (lf 118760746287240)) (node (lf 13503584176538450182190) (lf 828743704692031500) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1138699) (lf 14362001443) (lf 1138699) (lf 1138699)) (node (lf 134702322573461) (lf 1008898681950814248) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098999269854691476) (lf 138001058660388) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 140204310323383) (lf 7969885230639977381902) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 810733704834072708) (lf 1116992774085738550) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1548467) (lf 7527172400960118521908) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 107764488822852) (lf 2056395) (lf 2056395)) (node (lf 3195139) (lf 747687703466000420) (lf 3195139) (lf 3195139))) (node (node (lf 125906229502117) (lf 8265006121918684200988) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 101165472743432) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 140754334449752) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 108863999754288) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3506557) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 123158993305676) (lf 1433647) (lf 1433647)) (node (lf 130305886871693) (lf 1130493676355878932) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986913395) (lf 101164465389580) (lf 7986913395) (lf 7986913395))) (node (node (lf 9887797121270128132100) (lf 783718705078321192) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1499191) (lf 8264952087519248678956) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 1130538757407031332) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775554745) (lf 7231862348601457147924) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5972877321) (lf 112161125417036) (lf 5972877321) (lf 5972877321)) (node (lf 4362575917) (lf 963870381587415094) (lf 4362575917) (lf 4362575917)) (node (lf 15101321431) (lf 891820488761327684) (lf 15101321431) (lf 15101321431)) (node (lf 3178765) (lf 891813892295540772) (lf 3178765) (lf 3178765))) (node (node (lf 100617059377319) (lf 94569274638376) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412634141899923931268) (lf 1107970729612066824) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986864231) (lf 140754334679156) (lf 7986864231) (lf 7986864231)) (node (lf 3227975) (lf 130849266335792) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1006706695) (lf 783715955829489692) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176664260774) (lf 774711500119310376) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100949364644900102929465358) (lf 1130534358286712852) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136905641205941) (lf 1062926485121794060) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1215997189164187654) (lf 878297596391964716) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 135801968418983) (lf 9150548925446248644652) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120901719) (lf 1130522264866586662) (lf 8120901719) (lf 8120901719)) (node (lf 2056427) (lf 9076861015148939018260) (lf 2056427) (lf 2056427))) (node (node (lf 10537312397) (lf 1117015865977405536) (lf 10537312397) (lf 10537312397)) (node (lf 1564735) (lf 1117002666804363336) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 108862053679174) (lf 843877) (lf 843877)) (node (lf 3178789) (lf 9002902910864219226148) (lf 3178789) (lf 3178789))) (node (node (lf 3288670247) (lf 112161729380396) (lf 3288670247) (lf 3288670247)) (node (lf 8486466154191170060422) (lf 101165472776204) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1621351947657871400) (lf 747672308155727880) (lf 1621351947657871400) (lf 1621351947657871400)) (node (lf 3359067) (lf 134152767570000) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13355835527) (lf 12214255651) (lf 13355835527) (lf 13355835527)) (node (lf 3691405331) (lf 7896026211044618059816) (lf 3691405331) (lf 3691405331)) (node (lf 16309182611) (lf 85222218137622) (lf 16309182611) (lf 16309182611)) (node (lf 69826975162423) (lf 8781388847497343172622) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10134659219) (lf 918829992434565166) (lf 10134659219) (lf 10134659219)) (node (lf 106115288703145) (lf 9150485876150976970798) (lf 106115288703145) (lf 106115288703145)) (node (lf 1117015867454570696) (lf 108862053597232) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 9445881521099734106334) (lf 1062950677196406806) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1351843) (lf 756690504540028956) (lf 1351843) (lf 1351843)) (node (lf 175926223028284) (lf 138005084799003) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990887) (lf 138004547862608) (lf 1990887) (lf 1990887)) (node (lf 3309873) (lf 1107976775717486630) (lf 3309873) (lf 3309873))) (node (node (lf 101166412497032) (lf 100067638165556) (lf 101166412497032) (lf 101166412497032)) (node (lf 5973286981) (lf 1107970729880502284) (lf 5973286981) (lf 5973286981)) (node (lf 7315497005) (lf 891787498379329544) (lf 7315497005) (lf 7315497005)) (node (lf 3342691) (lf 9076861041537218084932) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1204363) (lf 3162487) (lf 9076870070726705397868) (lf 1204363)) (node (lf 130303739125925) (lf 117660629778496) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 1062934733740933134) (lf 13758980235) (lf 13758980235)) (node (lf 17114718439) (lf 6125057699778824273932) (lf 17114718439) (lf 17114718439))) (node (node (lf 11476770955) (lf 15033720928) (lf 11476770955) (lf 11476770955)) (node (lf 101716973625493) (lf 9150548923247225389096) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 1130512369127571492) (lf 1761367) (lf 1761367)) (node (lf 9372063017957968363702) (lf 140747018469390) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 47832446984211) (lf 107215269249088) (lf 47832446984211) (lf 47832446984211)) (node (lf 1564851) (lf 8265060178308352278580) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 16845832272) (lf 15101305037) (lf 15101305037)) (node (lf 3318163) (lf 9076545771971115532324) (lf 3318163) (lf 3318163))) (node (node (lf 8412490009117514285188) (lf 9371846795140289593372) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 891797947497889800) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 1108015261108060268) (lf 16443613413) (lf 16443613413)) (node (lf 3473729) (lf 130854232637488) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (node (lf 25841409253391) (lf 15033172046) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062970472097464516) (lf 137998641790996) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16577880275) (lf 1098955282677366796) (lf 16577880275) (lf 16577880275))) (node (node (lf 13758472331) (lf 900812295390167080) (lf 13758472331) (lf 13758472331)) (node (lf 11437512784544503578662) (lf 8265006130714777223212) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804653068439) (lf 91262686642203) (lf 135804653068439) (lf 135804653068439)) (node (lf 141303956283609) (lf 1062930883168043028) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 153937533648916) (lf 1008918479804039244) (lf 153937533648916) (lf 153937533648916)) (node (lf 4094074909) (lf 9371846814931498893376) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 972885282054144068) (lf 1843297) (lf 1843297)) (node (lf 3211535) (lf 1071957877390688292) (lf 3211535) (lf 3211535))) (node (node (lf 100617059360903) (lf 109962437656616) (lf 100617059360903) (lf 100617059360903)) (node (lf 47834057990151) (lf 698136016963354636) (lf 47834057990151) (lf 47834057990151)) (node (lf 7986798631) (lf 6124985639985762959368) (lf 7986798631) (lf 7986798631)) (node (lf 3375437) (lf 140751984590896) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1543626759) (lf 963859940924637212) (lf 1543626759) (lf 1543626759)) (node (lf 8781505959233624260750) (lf 6715398561528040243240) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395977) (lf 1130493676490096662) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 9076861010750892507148) (lf 2023543) (lf 2023543))) (node (node (lf 11745222795) (lf 864785697394393132) (lf 11745222795) (lf 11745222795)) (node (lf 7010591510958326464662) (lf 9372062976718496792620) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901705) (lf 1130534359494672422) (lf 8120901705) (lf 8120901705)) (node (lf 25502253116) (lf 7231862349700968775702) (lf 25502253116) (lf 25502253116))) (node (node (lf 14832607389) (lf 98966515908636) (lf 14832607389) (lf 14832607389)) (node (lf 4228309039) (lf 9150593976835685220424) (lf 4228309039) (lf 4228309039)) (node (lf 942183) (lf 1062958374113345606) (lf 942183) (lf 942183)) (node (lf 3326245) (lf 1062939679261327396) (lf 3326245) (lf 3326245))) (node (node (lf 2751766537) (lf 136350985551916) (lf 2751766537) (lf 2751766537)) (node (lf 48933166964805) (lf 891797947766325260) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449976939) (lf 101164196954120) (lf 7449976939) (lf 7449976939)) (node (lf 3318163) (lf 891820483728162884) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7305658333200028598407) (lf 12885450816) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16308936883) (lf 8265006128515753967656) (lf 16308936883) (lf 16308936883)) (node (lf 16443400389) (lf 1071941933532561430) (lf 16443400389) (lf 16443400389)) (node (lf 136905775538391) (lf 747675608838094862) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 7748434236364146507923) (lf 1116988376039227438) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864792845495992488) (lf 1116988373153202222) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1827037) (lf 118757658394672) (lf 1827037) (lf 1827037)) (node (lf 9408965512754617893054) (lf 1153029266813255702) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1351717) (lf 7527046286976412385308) (lf 1351717) (lf 1351717)) (node (lf 141300197744825) (lf 1130480481410842632) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925315) (lf 138005084799056) (lf 1925315) (lf 1925315)) (node (lf 3391797) (lf 882796791798988838) (lf 3391797) (lf 3391797))) (node (node (lf 11745468587) (lf 12080234548) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852041) (lf 1130485979371716622) (lf 48933703852041) (lf 48933703852041)) (node (lf 130307900154029) (lf 1153030365385375752) (lf 130307900154029) (lf 130307900154029)) (node (lf 3260777) (lf 1098987168514834502) (lf 3260777) (lf 3260777)))))))
set_option maxRecDepth 524288 in
private def p36896 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe5c02691bca36f122424591b71e8d472e25c91c985a604aa8e3c2a3060d471616983048bf3177c2fc51c3893e1a828e0c5790af600a28dfc391057a458c8d09185a30a1eea8dec43d076d10ee21d84350a3546ee1c88763237320b43d483a6a36f16647b151b58cfa161a16dc05d23250b5e16b82db066546ce0438137027200ac8b28f391dc63aec0ab82a3229146c63cb88248fdf20b43f785688f5f05e40e4471f8e3e1eba40fc82b103d46be3dd86190fbe20428d6c2d1039146ae24f82b7025946a625c90a8a34f0e3c01983a6a34b081c19951a3806645ca8d0c1710b8206ca265c4cb1ec1467e24483a71e8d46762448f46a33708e40d85199846e038a8cbc0ef0259465609b8ee2a3270e442de84a1078d46462a984f6a2d345a43b4518f8d5212e48c0d18109ed463609c8ebaa31704741e35189874e461e83987b4a30b1f7c3b351838d8a3d9a8bcc7bb22f2174a8c0c5531ecd45fe2e186a722fb15f431444b1896612c428d517ba2ee17628bcc7df100145de87387f8a2eb08ec0d85173871e16641d344cb8dde3d9a264c4c90a12132a8b8c07d211945be23684c6a2db18ec2d28586a2d70af48ad51698f2e200c2ea516787b610142ec858f1e8d4596018802d1c51458e2de84a9078d45863ef8732a2bf01b404a42e78b9201c41eb42e585ca0c7c173515d80be0264005515b82e245428acc171047206c406b91578eca1d064108740a2ab00440068126a2a7003409451518b6a01940d9514f8c761adc35143d187320f423a2c80f0e890ad603b83d485630ad418b82b0a0e301f4838514d896a0f42097c50509fe0db437d412b825e0064095448d8d0e12328a5c1770096066a8a4c0f7022d1db640a876ca28f16cc2ec51458b52068a240c4810a35450e31d865ca28318ec89fc5a50cb944f6314862ea2770dac16f513981ee04a289bc7971005060e0b78037042e060a7ebcfd50d623f5a89ac63b224d44ce08982aea263178430446a58da61c42350c6a10aee1a92897c1790397172c0e5512d86ce42023cac3130f4a1e52895c2c1225321043c3c8290f0d449e2e186ef0d3d449634f869d05ba1312891c46f0c8544863fd8819905a206288fc17b040200a2881c05d2205447600d8586a23717041e2c391078944661c88069078d206e407881aa22f09ec199511582f2171c2c351138f461cb287fc3e921fd44460f485c700de071a3acc0870eb220b4397510f8ffa1dd64108774a21b175c885c1b122131e8c3fc510790561dca87fd0f521fe021a882d0e70f8d440e1c883c52203021c3d990ff90561cb287ecd0b0d56343a87dc40107ce2e8287cc1ff04a943de2c386d50c7e146a87ac39102e21d843d981b30cda0f1a879c3130f3220f43c5483186b60dd2392c8310e4a43c63f18544a1df0d6c1bb50ed86720dda413c8350d661c9e39388268db70cec36d43a5871e0e92875c391078143a63ab90e790561eca872c5070a321102871c16f030543861a086daa1bf0e3c2c783f30749437639d875aa1b7163c1fb85d8a1b3106c21850d78a460eac22050d58da614ec34c86faa1a7199c37250d1868a17dc36f50cf8fce1fa43d050cd86d21bf2865c177008a169c15081eb03411c6600587190e2d43262f38420a17f01ec85f50c78da619f437d85090c8543162a390c38dd6430641d87e08e9320a43a450bf873213042e483d8a17b0dbc37f50bb8b5e176a85cc591030512361b686f888ff11fc246851aa13319ec2ad85d8801300240009098a16f0a0c19950b58a461112859c6590d9942c613d82e0a15f12dc1ec50ad803e04a2855c82b0ff1425e0a49096a15303dc09646ff8da61bfa853c39702ee014c01450a588da146a40ec1ff0455202641588088e3f1c7c40e4c23984a308c28d50a3a13a1fea850c5a900a60eda84fc7df0f5d42764168758a1370a24180475f81f20cca391c7230ebd029e0a680a6a133163c2ec9065074d1f5640787d4a12f146c18e8160a12b0e641e9509387320f52846c3992119424677683891dcd423e36981cb0b8e172c37f508d8b9a0f52845c5cb039142260bc81caa10f03ec093508581ee049a841c111021600a2840c1ff04b541fe2918494a0fb0e641ec507b873241e62e683d8a0ef05e42e681caa0eb1eac39dc8210e751f1641e87c4900b20844025073905a1ea2838c5cd03911f4641e87d0a0df1d343f1506da05e1f8a3e9c7e90fa51e263e987e90f1141ae3d787df0eb941a61a59052a0cf1e04414874e8df31b4c37c50658f5220b43fd50638c960d0436e50618f0220a441a505f83fe095a82ec37d106d416e05485ed20a541662e1869ea0af20ec417504b867e412a82ac17b02fa0cca829c1ff046141463b0882b0f4d413e20f851aa09b0c6412b504b8c961b72824d03506ed411e3cd874d90661d32822d03506e9410e0c49041869e08aa3bfc8330efd40fe1cd839d0a3540f60808645092d40ee13d903983fe0d3c1994153828e054a81bc64b06ea1b6c81ad02f0f352b961ad835915c91fb613a82c08f4720ac3b0472b8e561e8a38ac7150fda15a23b8c8150ee11dbe41e876ea06703dc014503188da125a817c833106120ee41e883aa05b02a4118502b862e0b82814c34f0459409e1bc8753907620f43cc47298a5a29021bec7290ea50dee1be830906f540960a3833902a5) (ReplayFast.packedGroup 6 0x7a490987bb0fbe200491d8f5d23b63d9c1c483050d823d8c2c685d2a47748e42e9521387b248dc7b28f4f0b660e441e39163093e484a91cc58d0b1e3d8c2438f46a45b456c15b922ca46f01bc0f491aca46316cc91852358f2e1da2919c6ef0d4148c60eb85d6a3530f64036848b1ec61aac7b282d3235146ae0b883910ec21ecc0d991ab078d48be0eb8f28a24f154c31a41c98392185e16483328963449c7b08f2902e216cc1c881d7047644340d885590ed21e5c3de8813078e12c430b510b83ae05c485d823b221512c624f84b0a45b05c40d8823704763d842e186ef22fa449a915c0e907b137562e18dd4a45316cc40185d6a21b05c411d910ca44f44242eb5225808e102c8af51db859e476a911c3890609488629d90bca37700f48dd521da2121762845c17905ba422a906d1770bad47b633d855b0ba547ae11b80dca3cb0b4435e8304a39305e416885cb038946b60bc91aca3231b148c8514d8b9245321d3c38f0b1e0e9a8bac39122e9123e2e582d1229d1206247848087b30f647945195871e0e9a8c1c17103653756377869c89631b8c35041cb80f205e416e81ca87b337540f084b108060f6424f91831e9e3ce48e491e5232a3c5c09b8ee300f613047b286af02723aec84c91e3856e421284cc5b502e206cc3b487971006209484c51958e6646528e4cf391baa12c41ec849f23063d3c0f8807d026e3b8c1678139210a3aea8d9c6a90d623d8c7b3863b224e1a7c7b086e30b5e185c2ac85d6a307100c0f083910b6601741e387bb0f661f7c41588010e5a41e48d98f62a2cf055c08b50798b1a1ac48a343d99baa12c420181e123063ce483c91e5026e3b8c03d87331e2e16d41ec87690f2e200c09c8ebb21520b4c7b286af21b617647a390718b1a12447b1473382f241c21ecc5b507320784399916707b141e68c1839903e201f483c51839baa12c42678f4f082a3ce48c181f103c2100c54284a11eca128c8e48ee2a31b14742aa5183a31a04dc7718079059e42a28bac4a3078d12c67ae84b123063ce28b3c5cd0b8a3c5c7b0877782e245d2258c7771eba375425883fb1e8e459c25b91eca2cf3d7425883db23011cce03e80771e2e466c73844b18eee3d746ea87331d7612c425b91ea896337547ae84b10eee1ccc75d8f3923ca00bc0f081331dc646048f18f6522ce021a8f2c05b241a05e478b5167a2ce1cd28f1c07b0b9247141698383060604b48a780fb0565459e3cb880323c91cce3bb8f5d096237540f08f390e6612d425b8f651dc616c402c921b1512478c8b3521b8d563d8c7b3920f85460e2418347339eba3ce43bb84b11baa07843998ee300f603dc09682b7059e0b4c78b8f6502e216d402d81b30ed21e5c40191e51512122c904c6ab1ec547960f092088e67078402c92151e2e1ccc2e485c509163d947b08f630d5645ac88490ba8e6707849078733010d478e90e84051e8d1cce2da87330fbe1d9c8f291e2a4231014849520d80b6016478b8ee320e30b3c838519b8b6a466a8f2c07720f9467e2c790af8b5e175a3bbcf5d1baa07847a783ef0eee3ce435e86c31eca3d8c90d88010fbe1ccc85786a9233d478e8cd8e70a33f01741f781e1091246dc7a3921d228d1dde6ea8f4f00ba0fbc2d98391096207843bb8f171e72467c24f83c70f761f7c3b391e52341467e79c8f4f1baa0fbc25881e124223b8c8cf8ebb005e460420891e31eca483490d84871ec5486e2c686ab228d483602e83ef2435478e8f191c48eef3d3c6ea805d07de16cc1c884b103c205e479c9221093e0f1c3dd87df0eee48347718079059e0c140e18373046e09ba906cf4f1baa017491081331d76139490651ad8b9646b2910cf392422484e8b28ee2a42337540998ebb233f48448c044b183ee460c25850afa4423aea258c1f124263b8c03c84b10732173485744b183ee484c77181f11baa3d3c25884e522cb0b3c09544b180ba0fbc2d98391059e01e40bc812b093e0f1c3d9882b0e5a488475d80f7096601746518ca1090a12c481f919f005645940508028a44301741f781e1243f00bc043518fa31e3d92909c1f11baa078402c921300fa173484983db080a3d1c2c79215096a3d942d885d7243b00cc90dc1e12433200490bc7df0e66021a90ac07d20f5484e6ea81331d760164906921189121042906d181241a483e019919ca41b3d3c2d9839107de127c1e387b310561cb4905c1e1010d467e2d9839107de460424f919f078d48262028f470b1e481e1ed85b10bad44de39a91370bad481689b8734a4071ccc13587df0eed48063b485690f2e1fda23ec47d0a3547ee1cc91faa3ff0e6403d84c107ad47f62918496a3f70f6c1ea50c58a5e43127afcf5f1c5147e62cc864ca3ef011c04a473d90561cf2406c821101947d610a8595085a17e2883d10704d547ce11b826aa3e305c48d081b1056e08dc09391ef803e038a8f6c4891d7647ae0998ee2a39f05c48e751e9808602523c5c83d0f160c4a8f3c3db0129479615b830523c70e247b351e1869e0aca8cdc17103aa466a8efc63b0d39467e3da882d0f5246dc8cf51dd8b72114c1e251db826a3b8a8ecc17920e146c633d91b10ed1127634682e489331264280849c9ebf08547af51d7878a475606d87410f6d474e1938254a3a303a473851cf836209bc883d1070ec147362b7869ca37b)) (q (ReplayFast.packedGroup 6 0x6c2419c5c7038d20b61f38eb8905717341eb45bf8b7e43fa414c5cb2249208e0309158904316d483848158b6a442a407c179211d1fde1f590788feb015c8cd47f3872e45b23f8c069237d1fa61c891628fcf05bc85c47df8a66434a3eec45b21b1061e0b78186830b05bc0c24155828e05520a8c14702a10e861c783a087470e3c1d143a9871e0ea20dac171036906b60b881ac878f0e441e341b182e206c20d7c171035d0f0e1c883c287930e441e447a587ee43d23aac7a50ea91e4e3f487928f2f1fa43f347218f2e1c8239ac7970e691e3e3ef878e8e3b1f7c38e47bb8fbe1eea3e1c8150f851dae40a876a8f0320a43c0479190661e423bcc8330ef11f0641987c08f9b20f43e64783907a1e0a38dc80f0e351f6e40788228f9720843e54739905a1ce2235c82b08d51c4e41587128ad31fdc2b447d98fea15a23ebc7f30ad11f3e3f8856889fb1f7427e47cd8fae13f23c9c7db09f91e463ec84fc88d71f34235478f8f9e11aa189c79306251e363c783128ef71e4418947798f1a0c4a13cc77b04f11c6e3bc827880171c6c00547138e26002a38ec71d00151c86390800a9e9f1704034844d07893d1e2e283d09e73018c8ee4f2980d24682173c39905cd0b6e1f682da856b0e6415a4f1782ee4512771c17922213aee36a91228307165c0c14e7180d2446a714c39b2191328e36990cc81ff052c07f46438daa190a104c17b04111bde36986f68df71b4c37d46fd8da61bf20e3c179038d07160bc81c488430e6c2104161829205820d1c177034506860bb81a0833b05dc0ce419f82ee067a0e1c17903850f5e1cc83d6850f05f4143419b82ee066a650c3470db90ede1cb83b6902701e484548038b9247fa3d4c36d21a91da603e90768ec30e5c85044b180c601a473343d3864e0c841704235846a3d3c258806319450f062d9839122f60f0211ac3d9046a0f4c35488131eba102465043d387b208d41e988251e710f562e6880287a73c5c91783d907a6101c7a384091eba0f6c78b85b502e2436c3fd87f9105a20ac3d48761074e000401c81b11c523ca411c80e51ce10f4e78b839907b208d403683d307aa12dc25d84bd0ad617147ae8f61245e1da4651d22b1ce1328625b9180900701b4849476987b216d40b883991942328c030824503621da43b087971056200c3b990db1e8e011c1db85230a363ca421a84331ebe09aa412c1e90e65204e11a86af0d623ce47b28f630acf13042e482d3229d06ce2da8171243a06ca14bc297066508d62b38f38845f08bc18c82348acf0f642b3806f10263d7475d882509613aee1ec88131eba159c0378ee300ce3d3c412c5cd0812424a409c3d91dc6204c02f91d090270f642b381e900de3b8c25881351d7647a41ed8407231d1c5e20390928acf3b8c1ec8f1702e216d403284b100e2159c7ae8f2903ae204c8a887690f2e200c412919d23121c5a8cec1d7096216d41ec83db080e3d1c8c5c58f0bad204e1ec8065096201c479481d70ace3d742da8171056e0af47b285c9245639c411c81b10ed21e5c4018813212617241ec83db080e46cc86d8f468e2f424c2e48f650d5e19ec2ad85d48acf0f648e883d900ca12c42658f650b6a0af479481d722b61da43cb8803104a46748d486ab1ec6159c3b1882d0e2e462c2458ebaa35348e42ea518b87b205c407880eb231638a22b3c38f0ace3d1c33d8487241146761ec840900e20e6424f83d2a3130e648c483d8a31f3d1c1ec84b100e23ce40f480eb1c5203a473880990072163c1c781790b9a071c11b80d723721cfa8c4c49f094a0b9c7b2515d80e2424a886c09901b543d601e83a6a0e3075c8864f6780e215962e29092899710241cc84b505cd12c67a790710aca12c41ed83eb07c23d747a384871ec61aac8c744b18aca41c43548f4f07b23ce42658f5d0d5e1ac47b28f631ece48dc169863b09623c5a265cf2920e248e47a785b309963d948ae8f1703ae43d441587f90bad45762b290711e7246a475d86ab1ec6121c7a3803d24723d3c1c891892425132e91c8f390aca41c43548f4f0b660f6491b84b905a63c5c35081d7221a132a2b2d0710d523d3c2d9839107b23b8c8ce8ebb01e204d479c8f5d0aca0f842e88f47090e3d8c3558f651ece48dc78b817101d203ac7388e29006a457438e8f290fbe1d9c91645658aca3ca2408d18707891596771919d1d7604d47ae92391e7203c483886a91e9e16cc1c883d9194632848ed8f17242648dc0f487b50f763d9441687df0d561c5c4088f671ec60e2424383071e8e0a7401e81c91ec203a40758e711c524574229823d0aca18628cecf291e9e46ac1f583e1233a3d728d5cee323563c5c8de91db9e9e075c2d9839124521e5c3b491a1023a0f1c3dd87df100248c28d5d0711e721aa41ec81e9246e486c7b250ab8b6646ac8559146a37b16342c78f6309223d1a838d0711e5146de2d091bca0e30f647a7907103ae16cc07580e91c5239c404c9158a31700d48ae47b382e216cc1c891470ff220ac3b087b3231606ca81dc36b207541c67a783d91e2e01bc83883db07c23d1c023809503d23ce2838cf1723b63aec79c92130f761f7c40091b707b201bc0f491e9081a3d3c2d990710ba546de90987bb0fbe20047a785b3236e174a0e4c1e900de05e488885c7049a09440e451db87b23c5c7a785b31e72) (q (ReplayFast.packedGroup 6 0x163c2e952398a7e05aa917d185245d39d60eb8e74a45f39d47934eb7a0e6018c1c88eb71c4a03c404c922f0e3145a67a8807122d148ce03892329e93109c86f4f459e9210247a24f499ea2101c7a45233889e41f435785c90b8a3dba918c36d066548be85080351d6d48ae2c59178a43b162c2e9519780da44e28c8c5c520f945a6227907d0b8a3daa8a8c2a30925448e049800aa223147424a4f6580c23d927a2c40b1e8943d635d9232a1ab1fe48c5508b80c23d647b28f309ebf43548924e75a24a1e8c8dc47218c761ad46ea41ad9cf243d473e40d7889e41f42e28f1c801708d40d6800b0e4201bc41580d71cc639bc73a8095008e01047368e1100ce461c2548e7b235a39aa73ac1e91cd5035e390806f1056002c0d682352116017c73a80950056011c020804301ae11347af91110b660f143db90e70f961fe4232853f09ee1aa436185d30b1a163c7a65111a22216cc1e287b5223741cc1d351119d6e04d47a44f5f9c46204479a48bd9e4a204471040d780be3d147138eb9071e4284214809901e21e9c3d5873d0e261cec45e80b701ae09847934e75846a06b400587212116017c037882b039a07a479b844d011a03ac88885b31cea0f143548f5ea2233cec2d983c51cea1edc26e9122a1ff043407f50a18072428287ac63b1ba9422e037882b2116025402380411c31422e0f48edca0ef036c39e87c708c51c8600587211cce39a40eb89bf0e42399c0f781ad1cc6002c73481d7046a467473785b500ca03ac7089077094604d41e391871cc2439c73684910ff21fdc73c50779ce6464473e482d823a0f1a390c00b035a08d48ce882d01d641dc2268f151e4e389c8c28720a0ef0b9c02f8a83230a037470f85b301320f143db874101b120b68ce800b035a08d40e6882d089a3c548a88f271c4e16d489287650f461f2c3fc918b0bae176c7a2858d008e3d5c83b848708ce13747a8482d85ce017c0f781cd011a03ac416908b07861edc87387cb0ff2037470f85b3230e3c4c85cc4630bae108c915508b80be12a4251908b01ba3c7c2d986bd078a3d7e27b87b70a7e448a416cf151e4e389c2da83c9813248b2173cee1089a487208fc2390361002e11a800b023e399c037882b2221047e0d6800b1cc63d7c11a911121ea01c417385b5008e121c73d80951cf20af435581cd0b1a45a48ad400b801601bc41582351d62011c04a81e9223608d2005d19d1ebe06b411a8eb1232e017c91c81710b6a42e4075922f21fe461404c82390722113406d87410f6e1d941e481b5023e002c01a8489105942e62da82351ebe3ac42439231035a465c02f80eb245e43fc04c8239245a06c422687a30ff216342ea86a9217213da91cc3e71e2948c61f38f56a45f0f9c713522d84723d827afc235233a3d7a915c589076d48a68bb85dca43b487476c5151a30a454290ec0611dc23b6c0eb9078a4373c440eb8f22a30f00e42d990a1230e0f1a909c523241312548ffc5110881204601c90a10b66204270cce191dc23b7c8eec5b3089a018c01c88112141476e22684a316a9474625184a51eb146fe3e587aaa37b0edc2d28496a3731fe42eec5dd0aae176a8d9ce19094638aa8d5c0f1006a026438c51a98ff2174a8d0c44f089a3d528cec0712129466e64e8c9f0a35465e1f38ee09e9f3d3c3db518f88520e928c4c3a50aae0f127a7c7cb08c506b603681ad002204a206ec0631e9e1edc3a080d901ba026411c8e20a30b3c540eb8f26a303387c2148f12a2f741948c550d5a212462a84ccf350852388a758c3e707e63d120d6c06d012a01b484a8235039a435407581ad03d239ac79b80630b66113473a83c516aa1aa43db84d70f963cec232853f09ed06b60e681ef035a3ac422690991ce645ec2a98e7ca2f713dc17a812aa133399c25881ef039a04ac15b82d31cf61abc25090989d6339bc78a8eb11e4d10d605084351c5145b68c5858f007a458e3fd9159a0e646528a8ce6f1e2a3c9c2da91250f461fe42eb918b0b163d148db8f52a1ab07340369095046a444488d90ff03d203ac8a8844d1e2a3ac671387218b6a026441141ad839a06b439090d51cea456429f86a909ee422a390cf0f0e42434c75882b72151456686a84dd1ce91c8625883911cd23c3c71081711ce2434c04c80350f7a0adc8cb8720a2af108c231515187ce06b286ad1511cde399c86a8e70a2a311943e387a321ce449478a84b1228b16cc1e2512580c208e42da81b0a2471f2c23251218b8a0f5a88dc3e71e6d44461f38e6ea2171aac2ea50ff87ce3c9a87ac3f31cd943662d983c521ab441423250d39ce243368c28f28a05740ac1c550c98aa63cca85cc5531eb515862268239013217047b041ad9cde389c04c8f151e4e08e4030856101b603dc3a0812d0eca0adc0d650a18852437a847c6d10c761b3a845c4b11ce63cac78c90798b8208e441ec83d1ce139d62d985db0ff21ff487387cb078a118c03184231c2210a42158e6d0e7e39d283bc423085210ac7a28f530e7f16841db45619e4e39bc78a8eb91c4e05c411c8061006a026406d873f0e821d940d681b1056e158409680ef0e3141c6890864c9ebb3d7479540bb817600a2758c4b11d6639847588f659e9e170411c883c9ec70adc3534e77889a112c73b4f6181b6455c0d84f5f87fa0f9c7a84f5d89423cc241ec7bd246a) (ReplayFast.packedGroup 6 0x22f607588bc9cdb0f6c203900b158f113486c48bd9d4a398c0bf901d1f82397c11782111cda22f480b8ac700e2011c80e8fc11fba1244810809503d23e441fe86b11ce92b1e08c901d2016132425183e5158d39b67e08e5f042205fc11781191cc6407420380932016132425181dd14b1398e7fb803f0b3a40747e080e901d63a9480b8e5f07e20844214809920e9398603485c10eed38c603082390b6a473a111c2230335176e1ed8fc1080e3fdc80b81d70bb538b625183e5078d389645e8f089c331ebc0e381a12076067a708c5a9034122f609a8ed6907b0c84118480d8b52067a3a2c04503351d062b2901e8e7b12247fb45db8b6a039406c8e5e8abb3fdc23e8ea5090a3f022adc03f232912162da8f5e88fb075c7e044498b6a07640d844438886140c22442218b8201a411d844b10790486302862e81df16cc1f383c50f6e439c3e587f92171037612985c72111036e129883281b345ec85040d7890a11f2005c06722e9000e00180d700160f6c11a8f131cde036473180670126036c73984a301ba48dc73d85bd0fd21edc3dc90e70f961d143fc80ef1cee119426e8e7d04422daa077cc03180201bc2e381c90f5e0adc09a8e6100860a6c0ac811701de048206ec0031cd5036e11a800b01ae000c7898e6f01b2398c03383db081639b473592371cf612a48c380dc81b3000c06b9123102639ec7898e6f046a002c06c8e73094216f403783db0d5e036c73b90eb16d6439c31987f91cd608862e986c10b1a39e206cc06f07b6102c73680d91cee036e2e387af059e39aa06cc0eb1c2210a49174003846a1cf4226806300160f6c2d983c50f6e1d043da90731d72035c03781e901d60ee478f80d90816386445e82210ab63b8c11b8edf01b6000c8ca455b889a018c2d983c50f6a41cc2ad8e251c5a46540018ee08ab7113403185b3078a1ed4839809921423b847a5422181d615742c6858f1e9a122c75b40d9846a113403183db0b660f143db874103d203ac91b822101b2176c04c8ee101b6156c11b8ee28bb738ac3578e308ab73dbc3578f6a81b3018c2d983c521ce1fe43dc87db0f6e20343a0923703d201bc2e985590ab63c5406c85c71dc61ebc11b82b701b6026471891b30cf5036603183c50f6e1d04716809901b1088603185b3078a439c3fc87b90fb61edc3a0806f1e56176c7ae8f311c42174c04c855b01b619ec11b82b70385027e11085e5013d3ae611a800b07b61cf475c840b1e753d461b2838a9e8b15143c887e29e7f118c3e487c720e6439c8c44f3b80c611342d983c50f6e1f2c23180eb21313b860318f39047a475275cc73d0016018c11a844d01ae01bc1ed85b3078a1edc3a08f3b1d72171c04980eb038e08dc06d80991c453ae611a844d00c6002c1ed85b3078a1edc3e5846509ba018c2d983c521ce1fe43db880d0ba615647918f151e7d399e13d82aa8e87172c0e3473d81ae01bc00583db046a1cf426784091e8a03ac71390a108521eac3e58f272116118c7a9907b0c563d6a39ec0d700de002c1ed8235234207a491b8f131ea210347ac85b10d5e1cf483d85c70f5e0adc1678ee123a204d475c84911eae163431b85d30cf61f6c3ff473d81ae07a40758e27013248dc7ac86af0b623c9c11a800b07b61cf47aa823d1cce118c232842308563d4c7ad85a107121d0c8f682ff060a0a2432c8f570b1a18dc83885d2a3db0b3412d820703fe18223a1c4d315f91cf691b8f590d5e16c40f4806f0b8e3b8c3d78237056e0b3c770805f23a2036c3a1873d0fb61fe48f651eb85063aea8d0cf131e6d443641f86ea9dbf3b7c712805f221946061038586a2f318ac2d550d5a0ca177283dd07b2341434e3fd85d29e3f0b3c8f581c29e3b439c86a4f1ba2f20f1278ac23d0c313c4e06b806f20f5399e2d787c70f9620243fe86190ab2174a70fc5e9013f027c10445db8d5e3c8c91b8f3085cf1e940d6d0650ba5035e06b8e67046a002c70f8e6f0b8239a41ed81ad1ce6102c1738e6c835b035c73382350016448c70f8e6f096239a41ed81d71e2639dc0d681d70b82176c3fc8e7d0b821e8c87391830362464c15b82371cf61bbc8bf4f139ce2434c87382b70ff239f42ee8e6b0d52488a0d6c6a90d5e1ac40d68e7a9c3f39a41ed84071cda16d4173c1d723161fec83990a101bb03ac70840d780160f6c11a80d7089a018c06e82e71e32102c2d983c50f6e1f2c075918108c50b9e00583db01ae08d4226806301ba448c7878f131db2128c1e187b70f96119426e8f0f05ce02640758e1e9e270f6c0758e1f01320b9c3548f110d5e3c7c790838923890b9e031844d0b660f143db90e70e821fe406d921d047a3c6c78e862b1e41037600583db01ae08d422680eb01b9035e00583db046a0b9c78a8071080e035c0758f132302387c917c463230b46fc8505169a0e60e82845c595013200e410a9075816e41d41d242e7846a002c891916905cd41de11c806120ed0b9e793823900c20f6c8c285b5245e44948e786a90f460dcc3fc85d7231616347a28f571e6e1abc183830521160a8c1698eb9026a0b9a8b4c06107b6102420380eb246638ac7959169013216d40eb922ca467018491e85b51cea075c9199125245a1e8c04c87f92316389283bc099085241da91ecf251c4216d485084290f561f2c91d923308c548ee85090730ff6)))) (q (q (ReplayFast.packedGroup 6 0x8261ea8e0b1d4a015c10481cd0f6e402c83d82c88f6f1edc2ac85c700fa41dc3db85590b8e01f48fd81cd07aa382c714916110021774358902109223d7a714c1cd07aa382c0438031059136862c88e728f6f07341ea8e0b1fee0fec019858f1e75158e8ac872e859342e47b64223814238a2104cea51f820f5470581e10ab2171c02b8da11b3e3f7410481c523b21ebc128824d20160064006907b1eda1edc1998293050e15bc0d042099fba0f5470581e10ab2171c02b8da11b3e0b3c16682c91e12082411b824d037e0ccc111802b23123db40258053009e397c7fb8ed701320e3c1fd858f01e2021c39791610e3220042b185d6a31300ac1ea8e0b03c2164483d900b21260f6c8c442239fba0f5470581e100ae1edc805909307b6088c7b680310b224626043872f0e62458484e87751002061413785dd05120dcc354830684470f5470582230532397c0cd91370416480a8bdc77504d51ede1ea8e0b00ae41ec7b682230f6e397a83dc5b307de41ea104c2c9059a15642e383d51c16015c0e38017001a01f480583ef0b6608247b6907b8062407e2c8910e841336846cf82090f6e397c111907a8f6f16cc1ea8e0b07de00b4881844d202d08260cd819f053215b410483328ab3407c39b85591cbe3d743db8f6d1f8245d62c885af0e8239ca89bc02d00ae021a3dbc7b70e5a1e8c80f873707aa382c89b8f9100b61ddc7e051378f6e45844008f5d203e16bc39b918b0bae3fdc2c4858d00a640847ee82a103ca0682891c1e50e651ede3db8f091eba156472f901f0b5e1cdc1ea8e0b2246015402d805d1f22402c80b80d91fee455c89b901ca2af12dc202882aa26f0f5470581391dae3f741679084a2473d741ea8e0b0ab2397c0168737010d1ede7ae83d51c16156472f802d0e6e016404383d51c163c548b088011eba407c2d787370bae462c3db5113805a16bc887d137010d3d761ea8f5d1c1515661ea8e0b0ab23d7620090169eaf1cdc1ea80871c153c5609b901c8ab33d7439b83d51c16039c7528057010e039c752901f0b5e1cdc3969161101220047e085d70ab23d5c78a50b983ca3f7284cc245089141ee10e8332a0ef484480e4f5da03e405c7ae844f01ce3a927aec02b07aa382c0188f6d00663fdc0178ed7092240842c68f5d2016407c2d787370bae1ff43e5846308461d84202901d026e3c247ee907582ae03dc7b7c29f022d3d7680f85af0e6e0f5470583b900ba3d74881802b006600bc7fb8ed7202e39e4077858d082a122c8104f6b892240743fb90209ebf04e476b4e798b5e112c73c4f5d8896405a39ec3d51c160ffc1fa873d20391dde2dd87769eb30ba41804f57889e405a7aac3d51c160fd480b4f4d853e06827a5c59d231d3b7e2dc802d1dbd3cfe13d82e29e7746543d88735010d3c7e0438f13a22606c276fc44b22053ae609c901c9d6f04cc7844e7d87aa382c0998fdd053e3b5a73dc5cd038d22f61f490168e6f0f5470581e11f81088e14c822287ab03ac1ea809307aa07347ee81e91f223f0473d8f0900ca16d40f58f6d1cbe00dc10887e70eae1e8c08f8ea500d606c411d901f213a1fec45e85652016405c2b0c3e70bad0f5680b8e5f07aa1cdc2b08e7d012a0f6c204840b20163fdc2d980d89cfb1cdc72f8fc1008e01147fb8f6d045e084473e45619f820154038806f00d6402c7c885611d491cde7e083d50e6e011c205809500de075c7c847379f82397c73d8f091fee0e3c01c84291d6e03a4752809900be1cdc038806f20163e441ee844d20ed1cde73d8f091cbe3f048f480951dae01140788f6d02de08443898737016d3ade1ea8fc107b61024805806703ae3cfc7c8844b089a01bc80f80db1d4939ee72f8fdd07aa3f040368e7b244a3fdc75b83db0812402c80b85b3085242843d580d90f96075c2318f9108961134167901f01ba3a9275bce5f07aa39ec9128ff71f82457c0228f6d045e077410890171cfb10a42218a549cf73f741ea8fc1039a07ac0f48f6d1f22164410885b51ce61d6c84e87750ff6405c2eb826b07b60f9c11d900b203e12dc7a34e79a41a0f121e4c061079139ce01b821121c5389625b919c917b0f542c787b78b1a3fdc24390208bb7169c0d0455d84f60dac17143d59fba1edc80e83d51eda176c2ae8f91053e2094712481184d6443c2ee45db8aba3e444088fdc8abb1edc7398407117a176c2ae48118f6e01c41ea8f6d102201140d0856b20fa39cc20385a7104a11b424984ff098d39de2b590929ce71edc038881107aa3db4737c045012939b61a790529cc7032c22148bd8f6e01c440883d51eda01148f3481187aa3db40f58fdc8f8f01bc04a47b78f8e402c1ea8f6d203a03a40758ea5202e397c03183e5089a16cc1e288110f6e3fdc3e591570ec11f1e805840d01260f6c1ea8f6d008a3f046d08d9f0b5206840cf9017069e16cc0748ea500c611341e287bb100203ac3e38e5f03ae02647ee8f911dc2072480f47c787aa3db480e87f72042432c7ee4741a13a1fec2eb43d581d2405c7e088bd1e1207747528e63203a1d041ea900b07ca11347e081dd09a613742c883c087ab40747e084db09ba0f5473a8f9087ab101c1ea474180da1d0403080631f22402c2e687168e8301b473687c7089a113c3a0900a8f8f40747e083fd21b2119480587c70f4644947c888251fb9) (ReplayFast.packedGroup 6 0x9741908258a4e746848685271836e0b92937c70724db188c933526b836e0f4c12b52698e5613f2933c36f0df9499630581a506ce095a0e2c5cb0389498e28084c6a4c301d40e1525f8a76328a92ec5a3033d46ee08091baa4b70a8c32e5259904e328292bc079038549562d1819ca4a706dc12b428b8a5e0a2a928c7010c461232927c30d0521493630586eaa49706fc89d52498e3a1f62923c6910d2e491630185fd0b0d47be29991eea4870d743745241818602f4014523f831207b291ec50b0889411682286dca4670dd481a86dea45f125c911c5110889485e1609211a2521ba2811c34120461b72906c5c7038947ee311836f04ae01d412d51f1837e038412a51ef8cce1ba28f6c22b23cf168c0d0514f8b86453a8eac3470bda1b7a8e8c1890559473e23684c4a377191415751b380ea00a28d0c8370f2e15028c7c1eb1cdd42e630280cb046141d62e483d0a0c3184c3755033820e054a811d06105214086159901d864e08b2805c5351f213fde3c9884288f711ec28d4fdd8cf21ba27e0c11d05813e461b0828b8cd21ba210dc28b04353db639388348e8f1d1c09d47d38fa6210a7b5c5c922b93d5e32f86e89e13169c0ce4ed78842146a3a3c74d0e8d397e028873e9c17013c0cd47b7836e09523bdc19d033615ac00681c68ee301ec84a473d8b3a39ca39bc045033d1566039903288fb03dc85343d58b8206c2121c49f1d7103561ea8e0b0ee23db406a805900b601747848f912016448c7ee40d58f6e402c23e8ed70ab2171406a807707aa382c83e873d08fa090c76b447d87aa382c3db900b08fa1dec72f802d0ab2171406a807723f61cdc0438f15a2c220042ee477b8ee23db4027855901aa01dc256839902ee0f54705809d005203dc784877b1fee101478a477b8ee23db402781770732035403b809d005203dc78485590b8a47ec1ea8e0b0066163c3bd916110023daa23ec6a91fba1dc47b6804f0f6e402c2ac85c501aa01dc8fd847d0e6e0f5470581e5053e3e447e085b520421fe43fe88010f461dd48b09183056e0c041b98f5700664072810c47d0ee23db40f28f910b6a1edc80585590b8a035403b91fb0e6e462c2eb8ff70b1a1244810501d9fee3c5c1058270a02f03e41434f6b8ee23db42ac85c501aa01dc8fd847d0e6e17642da90b91f211ede1ea8e0b202e00cc0178ff71dae3dac2d983d51c160fbc80b80331fee00bc76b901d078e1fe43d187b6a03b1eec4008f6b8e6e12247b5501787aa382c1f785b31eae1cb43d190e70f6e0f1a7aec6a90bb93d5603a80dc9d7301cc8f781309d6f01cc09447b7893e1dc47b6847d0f6e3c2485c87371f223ca4752c2b702551ede23e8737023a3f7479481e51f211e262c880310e5e1cb484e87a30fce0614224833d03f609223acc0310eb236823b8c3d51c161dc4805805d0f111dc606a877101ce397a3bdc73707aa382c02c80868ee315642e280d500ee47ec1ea8e0b006205fc23e87371f8236840fb81f10eba03748b082cf010e016478442498b6a016c2248249230511f623e8fc0849309d41af82490ee21dea23ecf5d07aa382c2ac80d501b63e4402d873708fa3db401880870e5e42743db8da11cbd39f62da88bd8b22175a3dbc0e701a91e2639b907a895b01dc2b2447d8ab20f5470584ad08fa0f6c2b288bd201511f6256855908fa402c2e2856520fa13943c48ed7059240841ea8e0b0ab2035406d8f910b1a16d40278737203a1ac42ec87fb20e6468c7fb85a903420a7c7ee4789895a11f480585590b8a41f41ea8e0b0272407439ec4b71d6d11f67ee855901aa036c7c885c1095a0f54705805b0e6e11f473e829f1e123b5c8f883d51c1600bc2ac80d501b63e4402d87370e33485c3b3447d8ab2035406d8f910b820f54705805b0e6e11f478487191dae04e480e873d2042169c36181a10606014c15b8ff72306163c8dd473d9e12156406a80db1f2217041ea8e0b00b61cdc2c6873d0342014c8aa8ff7056e46ec8c1473d8b821cdc2d4916d1fed1c66256817701aa013c07b87b70342066c2b88029223e0274118447d87aa382c2ac80d501b63e4402d873702663b5c027847c895b0f54705855901aa036c7c8805b0e6e003403b807320163c241f78fdd1cfa11f60d085890f661aa418383892045082601983a681b701d406d40d588fa12b41ea8e0b1d4a015c06a8ff70066021c39687a304123e4438c84ad07aa382c752805701aa3fdc01980870e5e41cc2ab91948e33047c7e044ad81aa3d547fb40d581aa11f42568489203911f6104847d1f2112b606a90170e7a1c642568e5f01aa01441ea8e0b1d4a015c043813700623c247ee90751ed91c661048f9107aa382c752872d0f461fd47e044ad81aa08247c88ea507aa382c0ec85b5092240842c684ad203a100c3589137240a1762256c48901a91146025819e81ab035476b4243a03a0f5409c8e0a81ab0f5470580d51d7103c684d818481ab0f5470581331d4a0f54705802f00ae08247c881d91eba021c39687a3089205c42da84cf2306090c06a900b0ab21714784807b096e41f206ac02f00ae021c39690e70e5e0e4488183c708a2035438c80f101ea03cc1608789095946261b98300a2b316742ad5077809603b27afc5a900a63862714c079059e1eba3dbc04f054a066c1a991488593013c2d382a90341)) (q (ReplayFast.packedGroup 6 0x2f4c28c8507072e0e64679844119ee0fcc214892f082242843d587cb08520fcc0748463089a30221d8c14b029a47020cec5750c11064e39185688107064c1d8808319e60674029805117a6340c6488217187a0c6c19682310a32141c194844519f610ac2438d0905660a34559492b8266319a0cec047172601440ce8c3c81070ec45e98d0303260c6c19682310a32141c1cf8595085a111c4bf8217192201140278b93187a020c0cec13919fd020e027804517260e7c01585070a2a020c1fd83a50f4e1e8c495819d1e97169c24d492b809e30f40228b93029607340998c6719de455409481e5056e12dc6608f2919ed020e0228b9307f6063c0278c3d008a2e4c1c7802b02920e943d38f4b12562a044cd808301564b2a7a5c04f187a01145c9814b029204cc6338cef22aa04a417584e902d525fe2838519073e111c1d88bd31a060c6c1968231085a275a1d8c3b103264a6c5d58045195225fc6a18beb005607747a583f31ae93d2e39e875d213e3d2a94dc3b1032625fc6a18beb00564a6c654804f18a207841fd92bd259e4b346cc52cfa53e094c9678cd8a59b16bc8b652bd8762064c4bf8d4300562fac1fd81e10b1e307c2b19136a537076c39e875d22c20fec89b808722ea307c02d8d99253e094c66c4f4b9e9635d24bfc02b00a6011c028929b19522eac62881db027236240998c7d0fce1d5c3d1814b22aa04a469182b7096e0b3c6af8f2919b10ec60c9897f076214542839285808e010c24a43b192fe064c317928507624b3294ec099016d0ec65d3821506360cb411885190a0e11145d1842b01da4a741d8839f082d0ec61d88b9aa53b2b0c25683e5173d25fe18d832d0462064c3179285259a085401585190a0e25fc2228ba3085603b494e92bd17364b4456184ad07ce2e7a968c597080a2e7c0ee85b30ac2428c0c1529d842a10ac0a4814d0b2a4a741ed83a50f561dd4071823704da0dcc277816aa53b2b0c25683dd173d25fe96685190a0e011c223897f257a011c10a929d011a077452a497f8a0e146402384470086011410a842d12fe30d4626808d011e295456181cf07ba30e462485c72526071a4bfc08d011e2b0c0238043258e05244bf8a55020e2acc32c85d1159d4b360158b7d008e01145ed929b179607743f3875d213e3d245f152858c5e4b3496c8bdf0b8a064c0a58507029a4b44853804f21264a1483e52d1a59a02040c9802b25362f2c2cb81db25a24b5a96cc19300564b5296bd29b21c62f2a96ac05d0b1607841f785b3221d4b4e66481e1259d4b3610a808103264b34215929d00a6078411a8da125a31d6c3ba826b046e4a7c07652cd8a32141c222831b065a08c496652cf80b616d478f52cd842a275a965c1030e254b260838c40a58f141c28a849aa58b0534961c25301c5422e216908aa58302040764807900e427c1d252bf81d2096a95ed2bd00a6011c5c552bd9736011464c517ba2f61d6a95dcc45026631bc68b92b9859e455295bc2cf024d4ad611e826aa5670174958c087240a462a94dd2b125362faa958c211042a32a2957c23b18454a7e0a680e283270c6c19682310a32141c0c98d0317a64a7c2228c91042e23942158cfaa53f2f4c681831b065a08c428c814b0a0e05340bb90a7233200a42238cf3039a0e642168595007233dc1f0892f074a024c3d88b930e6a4a7a951ccc90472303a8ccc14b029a4a8a0c9d19906360cb411885190296141c0a68193042608545e58177214e00a42238bdb073215c45ef819f253a2f8c1ee892f255b024c2084f1f829a038c11b8f1ea547067c0bb85710051064e18d832d046246640c985070a32111c94e88e58296053447288e700514a7694e842b084e2f6a94ecbe3085a34ea0c9c31b065a08c494e814b029a0e5c853802925464aa44598093116616042bd8585029605340c952aba556073c0ed8b8ea55732340ea8b8aa55307740eb8c8ca54705340a58397005215cc28c85072555466618d832d04624a7428c814b0a0e05345f58cd9233200a40bb8573195208440e788b32546350c95492ab888a0eda954c5810af616140a5814d0126064a951c31b065a08c40bb8ca917d6084428c8507073e111c95188e4a54b024c0f8519986360cb4118929d19b22fac0a683970732350c6af80390b8201a49528ca9042216740e790e323321d5a952c571254a067a8ccc7a3023e06c48cc8c1ea54b073466c83991abe0e5c6a1803907c2163c952909f23294a962e088010ac235d294ec5190296141c0a6817900520e5c2b88447253a2fac9528ca9033e4a9e0f28d22a54b0e5c6a1821111ce4a8e2148d74a53f0174043529d8a0e14641cb8447253e4a72950c1dd0e821f9a94fc5070a320e5c223821311ce4a7c5ed842717c54a7e1cb929ea53b15c41cb929d042a239c94fc42d085634ea94ecbcb033e07945eb48d78296053446b88d500514a6e1098bcaa53306ec0fa52978542067294ac0b302a9064e0f881770052064c2c352938c42424a948c5fb0c02161a947c5a10b3e124a946d0490dbd4a2e0dc85cea51305ec0bc8254a50f14bc0a38790a50b11b42728494a507081412d5281872e0e6c21f527f8a5e0a2c8608544969b14ac2978b4c85170d84145527d8796103293dc52f144949e60db8258a4ef15ac2ba86090c5d49d62d381a284bb1a1429d86fa84b3) (q (ReplayFast.packedGroup 6 0x2e9c3ba827106e605ac2a98bba891f052c0a6840303c20fec20083ef1a7635c45f18d79046a355c1cb82111b421d6c3ba826b047633440bc9157005231dc0288133189906b66c6919f1a7d063e25680ec81bb024424781e1035a0534619802d18ba063c06e85b300ba32d48818235089611346568c011e3e038c1298c8c81bb078428c850f0a0e14548cd875922ea016c02b80591ac633346098c7301b6037416781f6933734dc65a8c98831f00b40f085190296141c0a690a7088210440c78d371a7616cc8818edf089a351c60792c325a5063e016818f1aae16cc959418f82ee052c0a4814d085203644978a81133616cc014818f009e2c5c0838c4898bb123c04881ad1866052c2838515029a0e646378c89194a05dc8538c5c991307843ac917500b6015c6c68cd5258a306a637c083012206b42478c33029241ec65d863318de154c0b58389192931be0418091091e06b46198cbb0732052c0a68177214e00a40278c89188a25d40998c6e8afb15f43044c898732078464487fb20e64544850813312ea31da644d19f231616b42d88c891b5532ee83d8399005a07840a5814d0bc218ac2e291370e5e45848398801197605dc2d190a70b0e354c850918b22e616c46be863b1b0145460a5814d02ee429c014804f189a42846225137805a44dc043805b00b225d463092c517f941ee0f082111b421d643ad805700b21dd4135823712ea4a7c5fe4c3383c22f9c83d925b1796164401891510e5e45848398801251e175c5ed85af0b6210145f78c33096a4482947cbcb006216448ca5151810e01648a8525b83c241ec1cc814b029a05dc014804f178604cc8a8c975178d41ee0a5814d17be3b842d9805d214e2f6c78ac03325613b865e58bdf196b017483d448f996a123c5cd8b7d02922e8c31990a108521eac3e58b9708ce14fc94d4dbb80d22082686c09908a63b8265ac92b0105322625a907c984f07746d0448f96fa0244041814b029a309a104c4b5091d06b60488083029605340d6820916fa2e6c613d0a7171607748ba8baf125718ac5dd420981220784104892b17b6309c2ee4c5d8052013c24a4c27805a07843fd8801213a45846d08087193204dc02e805b1a2e31bc69b9123199124ae04881e1029605240a690a712562f2c2c880310bba1fec84e8185051204dc09c8bc7178601448a4492b925605340a590a703c23c54016814b010e04dc02d8c9518ba4adc646492b83c2368484e8c88841302440f084cf0106052c0a686a90d621abc10490a7186624ac5f98d2b19621d648ba805b00ae369c6708c2705a20372619c1e117ee32d43ac917500b6015c6d58ce5258a30aa495c4910c7605340a590a70b420c6c194865d0556052c09b813918660b4c09342098a0e145468b8d4b1256353a0d6c4cf0122020c1cf81ad0d521ac43578d0d03c20822686c5070a2a2e5c5d98bb71257167c31d925b0929082610490730ff6462c0488083035a082483987fb233e1abc354839f099e141c28a85b30b6a124c94784951a1a24ac6d58d270c76496a686c50f0a2a358c6b48d6d199a1bbc31d88289257133c31584171b76200c4954d0980ba0f1a0d6c1ad03c243541044c898ff61772495c137191106b62c78b7d172e00e449581cd03ba075c5c58b8f035a1e948b98b8505922eca0d6d1ad176e16c40d6492b925616b42d885b5176e2e3c16891ad2112079411b8b8b04222042495c0390b1e458c2ec49118bc24452048c09119dd1ece0e98c90812302440a587b30252049c15b82cf05a63304686892b25b24b5c96886af0366470402d87fb172641cc488492b8a2a133c28784c307323434357814b029a4b6c0148177192216440e981b300b601845c980e918111ece048814b029a319c4958d09072e1ecc01481791981342626792cb02960524283851522a2045a3d9cc6700ca024449592db029605341cb90a7005232442c881d3110a04dc09a8b93187a101c2488cf71a121ac43d952db87fa33ea495c92b01214b6620183f71726011c67952d783a607646488045172524ae633892b00864b2e09a8c3c925724ac63351c18b621abc2ec492b826e2e4a488c047008633cc3d28c3c81232f4c4888091238233dc2d9892b1726011c0228cf319220f840e98cef198233ec91b90a1257234343d38c6721ce019c25483c69257077c0ec8c9119de33040278c3d257224aa8e0c09112224b2c5c981df238232440278c3ca59702444888cff008a102464881d3211a33028e0c1df03b232446778cc1224624aa048c911012247045c9840119f547060238cf307e633ea4bac14b096e04a2048c91125a200ac5e985190292141c8e08047008a010c6798c91187a33ec22090a108521ec43918185020e25d4048899aa3832444968802b19fe2e4c8e092cb010d4b462c7859119e6014c64852cb8e5e4274839802b232a33cc02992cb19214b3e0ca822aa383052c02e805b00b233dc6608c67096e04c41678cee9223244467f497f839a077c6778f4d192124465e9814b029a33ec4bf802902ee05e46488cc1006e16442da81d3238224442eb87fb213a4b2e0c28489090e30f41468d08922305dc64883b106360ca41ed840107ce2e4c67b8489090e132c1eb8c3d0566342468684e7051a1aac48852bd8aa64a6e1c4816aa38333ec5e98cf315670fcc06c497f99f6) (ReplayFast.packedGroup 6 0x1464196831b0292141c1188bab088a08542158a55158607d420a92bd0c69235e5c08075171e2e4c0eb8077173e17040398055003606c43b187650f4641cc3ba87f911ae2eac07088e511ee2e8c0eb85c10ac20884850858d175e2e6c5d985e10b861fca47bcb9f07ce2e8a472cb87171e2e7c2878323065214545db82e9099a12a415e8ae891af085413548b581a603b23a0c68509851cf60a58149005e31247b78bc2876300fc2ce88f70e7909b6263919c81bb15c42b98028812302441d891370105024606e88b502f24a6c048814b029a235c13681cd03ce1d041cc88e491ef41ac1d247418a32143c283851511aa1d0485080d90f6216cc3918c2723351d0669b8c990b66309c2c8874084db037445a8179253623dc13688d587ce0fcc69b426d91ee22d41d885c7038e08dc46b860b01ba05e494d81a504da34dc6d085b300c6026422691d684db05340a588b502f22354014857111ee02441d885c7038e08dc3d780db11ae146428380dd25361104041831b0292143c19185150852428446287ab0c5607743ba87cb08ce14fc0b58373071609b48d68e2905d6082c26681a30005235647b8091116a03740bc929b0762036c46b832d0636011411588d5085242843d587b10f961c8c2318c271802113464e48f7916a03740bc83b10b8e052c0a68399159a00a246ac04511aa36040478a5291af024445a83b111ae036c5df85c70f5e03740bc929b17b6020c0a58149029a0fcc47b85a3008a0684014839917be113403190d90a7e05ac1758bd691ef05e494d8bdb07e62efc0a5814d1796077447b802907322f7c22688ca91ef2f2c0ee817925362f6c0218bc317ae46b45fb85b122d9235e06e88b503d22f5a1d8c51901ba22d42838179253611041d8831b065a079c1158083011a23ea1d8c0dd116a05e4048814b029a235c1d88be311ee0e6473d8029046e011411a81dd126f45ec61348f7876235e406e88b502f24a6c69d8be30122355c1f08d0d22ad0ec606e88b5065a0c8c49b8045076223da49bc09101ba22d446b85190a0e05e494d844101060cb418d822b11f624dc2e68acd811e424a49bc5190a0e110449b8acd14ae360421481dd179536060ee8c98926f41ec49b8429011e0fcc56149379a6e112c6a348fb8296053401485710afe182246bc20b126e23ec46b4937808a466247dc179253623541f98179253623540a5850f0a2a053447d88c9073217340148043126e084464a8733235a41f48498409098d24de5e58bef1786077496648fba53623540a5814d077223ec5e5907b03ba232c541808f005123ee1088429195a46146c048f7a57e071a46bcbe3042208d246ad2b117b522d692d88b49193146428785070a2a2f7c108919a916b232418d832d256e08ac46b80dd0122020c47d88d5255223dc01b8211184e1d6c3ae873b213e22d485092a2916b168402388b501260edc211929d1826011c1d8871691ef323411c8c0091ab024447d8323065a0954464831b256e08ac06e8149126e15ec46a8857042202cc64e88f70e2e439249bc8d7012223ec191832d04aa232418d92b70456037428c814b0a0e053494d8441126e440401492a9256608441f98c98a5670234528529b829605341cb8047005124de46b809106460cb412a88c9256e037428c814b0a0e0534220910100524aa4047808d14c523ee191832d04aa232495b88d701ba02445ef8bcf177e2f2c0e782390732052c0a688fb076200a48498093116d23ee28c8507008e1104047808d14ce298c22c8a6491934adc46b80dd01220cb40a58323029a4a6c92d825511922f3c5df8bcb039e113411c8a6711f62396046802891930c8c196925b04aa146494d831b256e08ac46b80dd0122141c1f388c908824acc21488e5126e08440478ac2926f32342588c010b82113404c823923ad23960a5814d00522394965893691930f9c0a5814d008e00a495488c9012623849658930919322cc46492cb8422113460052b39932303c6648211089a08e45544cbb865a0c8c65d529ba4b64a6a958c21119314a6e19692b70a32141c1cb844111ae0244191825525364ac495492b319924b0e2d983e701b14ade46b80dd01221464196814b0646141c0a68177214e011422080292202496c12a929b25624acc6028cc923bb0f9c8ee52b38b8208e460783dd03ae0362958c8f911fa10a42268c0ea5372f3c5df928f889a08e447e525b81d20372880c39901ba02445ef8d37085203a41cc8ccd065a0c8c12a8c13047223e246bc0dd029605348808d570732235c8a8c177008a00a246bccd117c60374048832d06360c8c11582350422073c0748255182e08e4528808d11ad440666880dd012244040eb9150a45b432c24d515781d2305a8a8cbe30122454404148b58296053445988b5005145462e08069029a038c60b8099245a114c6bc91378c563612880c32d064643760748254a0f72f7c2258bee9b43351c60780db1991360622584629afb04e466a4cbb84ae4a7a644c02d00662f6a637d0dd016d317617782ae989300c40168bca891f017488082da831f2e7c1f08b9a81bb123c06e83db18922e8c1f3818f173d312606e848f07b610041f7818f1aad123e06e814b029a123c8538c3398660fec2008d3a98672e8c1f98b9a891f03740488149091e2df45c58ba3042207746d083fd0eb6))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc0a4814d01a2082c11387e704692f2e5e3875917961cbc043805d00ae039c6094bcba0e642745e783a717952f3e040875900fe14640a4850f0a0e14540a6843d236e034420a84870416089c3f3919b196201742d9858d010e48142b04bcb8eb201fc4cd8d3702fe16cc88180e7089a1cf25e3c04b009a1d645e3872f010e017402d8059199a31cc95c8d1a978f1d6488d899a9787108c21e8cfb21be33ca4bfc149029a25fa5d9c7e721d20f12554c43d1a751cf60a4814d181e1cf4600497f805600cc0188cf319221cf621e822701a116fe3ac809112fe4b0403a85bf19521cf45e78ccd19ba3b7c668473da58216fc4bf8ca90e7a3224016802f17a62f7c5f78bc31b7616342488bf28e7b16d404880550eb2021c39687a308921cf411d8cf71766440a39ec09100aa1d642da80870e5a1e8c8c182b721ce0c8c039850f1ac631fc5e587f1078e36ac24f8d270d7a1a8455486fc8b7f01fc2f08091258201cc03a897f00aa16fc5e380e10e792f1e04892c100ea25fc00d801d01021d6403f81492522161c2d085a30c06104465481f11dc225cc52980b3150116fe3ac85c30b7e2f7c6668c731aae35a401684010e3245aa2dfc759178e00b42d683ef010e1cb48b090e7100217742eb918b0b1a2f5c6308c770b7e320a5ebc5ad0fd2002c6c98d4f090e36c25e3cbc7179e2fdc1f787f08e7b02440068cc1005a1cf45eb4cc192fe01fc3158cc11ad920b63d190e7105a3ca2660c57700fe18ac2f0809100aa1d64287832307de16cc0439161100218a42eb86fb0b1a18ec6da4c2f8c5630ba654c3ef0802355a4bfc091010225fa61eccdd233e33224bfc07701d923de6688239182d1d6603f875903c21d6447b81cd187a2fac048807912fd30f60f081df19211d663ac81cd01b22e4c5f581dd171525fe0e68c6703be32442d18beb012200344bf8133187931f60f08cee97d7012c5f54c51a556330464881d11725307e21e80d08e3f1c7c8fc4beb8b46089c0cf4bab81161eca3acc759175633bc0eb8cc4975701bc3d94afb81ca02423acc7590f130034020809081bb052c0a680dc8eb31d643c487b381d602423c4c06f25521ecc6604759839a168c0d0819f044e1d64048808b0c0a1cfa3acc29f21964b1a03fc07f1ae905161ed919481070f6c2b1407f80fe020c0758bea80ff2eac2008d2301062fac3ac804d00fe32a468181db028a307c02b8031072e021c39687a30f12357c579912519b12bce0a5814d02f201f4014478980fe32a40188d0303b6051460f8057010e1cb4873844d20f2440c79c83c319b216f46cc849f1b3e368c16890f48eb301fc6548d430b3a00fc2838519087e051460f808317d61e245d583f500ae1d6479d4aa982924af23c4c32d063605240a68041045a03423acc07f03be32a203fc08317d6052c0a6817700961d6466c878900fe429c0148d430732357c03485c11a062aa40728bab0066075478f4aa981062fac0a6804b029601fc681817700520e646af875919b20cb41918c1f04aa4a3a03fc07f18fa2bcc681407f9552357c3c4875919b204640a28c1f00fe340a579caa91abe1e243ac8cd900e601b460f8bab03aa3d9203fc32d0646034c226823900fe09540458af2955301543c4875919b2020c5f5804b0a320524283814d00e201dc5d58c1f1552350c21f803301a2082c681823903aa480c0434aa980f631f403b8c1f00e22eac02a87890eb2336419683231552340c12a823903aa298c20281371b112aa660f87890eb233640418beb009607346918d0304721fd43b287670eea45841358087041600bc78b829f18a11e2673d878900e20f9c6af478981062fac0258177029605348538aa900511d660a5814d0eb21e245d5806f15f6429c554c3991a860f746af47898eb2052c0a683e907ea357c6a1807d214d1d663ac807500de01f460f92a71a062eac0f08d5f0b662eac2268a832206104420a802f091231423acc08317d6012c0bb814b029a00a41cc8d5f028a307c2268933029a052c0bb808317d6012c0148399214e03ac20841458106039c5f5408381522aa460f8f611ede36345d5808303aa340a041cd8d175600b402d80870e5a439c3d1872f20e6020c5548c1f029605342da90a12306350c853807700e6357c4168c7c810736345d5802d15520514654840103be16440418cd900b6444c04387590f11020e5548c1f015201d40414f6f99b201d40484f619b1a39ee2008baa9b1b2aa460f80a91b192bee0a5814d22a12aa60548e7b17562aa42268d5f00e2020a554cf6119b2034c28c850701521114196831b02920c8c1188d0304aa08e44c38afb01662aa27b0ce7b175602a403780829cf7034c05492c08b7709142dd844f1ec136860e884010b6a407a6c6c06b0105360603b929e993b46fc1d24c49809e46625edc58b03b2175a5e5cc7f026e36325dfc4ef0aa92eee1a386de976733ec2258cf696fb01f473d4acd8eda1e7a563c44d14cd23ee1f38ac691ef07640f08cc091cb08e452848d787d23b7a45ac23b220e1dda06cc091116a2e0403b8b9f00ea2e3c2e08073170e2df45c980550036075c46b823b175e2e8c1f387f101b22edc5cd85c311ca17843f98bb30b1a15843fc87a321ce3ca41e38b97056e127c87a8bba91cb024445a8b8100ee2e7c5d183e7172601d45c781d716fa) (ReplayFast.packedGroup 6 0x44c62e4be9868e1d348178153237632825f3c1b722752f8e2998fdc82a310fc22185110152126c080815097bf1a04345929097af14e41b686fa97a7147c2aa4bcf8a5e15125e5c659092d2ede0dc862120bd2ece3848ca2975f14ac2a24bab97d22f9c28d4b9f86420c541164b9ba09a0e2a5c9c54521821ba23dbc36b0f6d2e3e86785469717095c12d809d23652e1e1a782fb031240748e84b858c0a08c25c0c36f0c461be25acc68323692bee063835303120bec82181f7064e022404682ab0212447a563c04b044e068a21cc4330872146a554c59f12210b16019916285870b1418682c28893016c224499ba0e645624bfc06f0b963d7a498c11d142924ae26f84dd09ae2d621ecc14b029a0f6247bc4b50d4123262d886ab0bb11d6614681848e6b01a473c45198cde1fba0d6c3ab082d063e91381b081b301cc071407f8a3206b45d187351702063c5d380d90eb201fc1fe88c9173e105422680630b6646dc1e28f1d173523260c781ad0a322e9c5d183fd17261cd45c080d90eb201fc0a4814d073223245798b8f047212148928b9b0eca10f43ba80d111ab082c13548c9974e2e8c1fe8b9301b200340268b9b082e12148468b8e8feb163c1fb88208e6b06b439a85198a3201ac57d451986460cb40c787b300de095404480710eb214646ad8cff1836335411c8ac71ae1146628c87b300de022403680710a1e14540c784c506460cb412a875907fa355c3fa8c77094629a239ec73d1ab6355c1f88d368e7b1cf469f83e51a751cf61ef83dd1ae114663ac87b3011625d20c7c519031e01c43d94519835a1d6428c83db031e10145cd83990e7a2bcc06c8049170a23249668bae919306b4495807e8e7b10145cd8b9307b62e3c2da848523162e043fc80770f461cf42e28d8120fa08dc25b81b100ca2e1a39ec077197514660d680d900fe46dc61981ad00fe03648db8b9b1726063c1cc87590a322bcc5c780e7090a2e0228cc58f001a23543fd919f0bae2ebc2d89121096a2eda0c7c519035a1cf403f80d9236e063c5cd858f173e16cc3ac8ba30ac21fec3fc90e711922356839858f00564652464c1ad01b2232402a88d50789232646488d5889a23da28cc5190f6523260a5814d126224cc014478991aa355c1f08d3a8a331e2439e875900fe0c6c194806f00d625fc28c8ccd1aae304c89282390eca25d43ba88d504d6168424391b704162324244819f034607ac15745198eb21cf44bf806f00d6143c28c807f0a0e14544cd8c17180a0f9c1108c2f1845266e3ac873d12fe01bc036805512ea0e443ac807f07c20f9c69d8cd118ee46dc0b8912509122f8c3b191ab189925fe67b8cfb07ce25d604489be8e7b2eac1ed81ad0eb203645c98b9f17461cf45c78f6511ef039c5c047f591ee33ea39ecb9f0b6605e41ed875900fe052c0a4814d08222e8c1cb804d087a00a4068805500ea1224105822717022e145c5844d00762eca39ac0e701b116fe00e911c8ac7039c04841ad810201fc2df81ad07b646dc61943d982ee012c0144209889a440a0d6c5bf010201fc0a4814d035a0824015803300622aa41ec4209835a266c2df82090ac61cd41cc8af3009a34ea2b1c75900aa01f42b14209835a266c3ac82090e7a01542b1c07719f6158c668473d841206b439accd100b633ec3ac85b51e3e158e60b87190fe90e9e02d882084131d644cd858f035a158c2c7916300fa021c10492c5233e35e2104c057182d06b64cd85bf0eb225fc39e800d009a0124025897517960e9c96292bb0b1e458c8cf918b0bba32b462a85b10d5236ac69382d1225e08dc0d687ab0f621dd4391826f030a0dcc84d41ada33e45cc3d28da7041206b21d3c04d009601241cc875900fe0e9c64c8c45181e164402b80870e5e458484e8801030a175c14685b10b5e352c6a78bcf1a8d0e9e3ac83a70f6241cc39a87fb010e462c02b80590b622ff461582dd22a92f3e2f0863b0b3e44525e5c5bf12fe1cf4026875919e64b440738c0900ae3cea4bac5bf0e7a0124006897f13361d645e5808700b6016461c8c6112ea35f25e5c5bf0e7a012c026801312fe266c3ac916110022f2c5e7805b1b412f3e8b088010e5e41cc1cc875900fe332461e85e10b8a45cc8c58ce10b62167c672863b0b0d2f2e64c8c8d178f163c5e1c5b50bad1cf64bf899b073216fc3ac807f029605345798bc7084610f45e58bcf010e1cbc39690730f462f0c86f8c99199205dc3fa802900ee1cf25e7c14b029a015402d802902ee32325e5c5bf12fe2f1c4cd839915e61d645e5807f087a108c3ac872f22c241cc40090df1cfa33225e3c99b07322bcc4bf85bf0eb205240a680d104162f1c3f3875d22c22f2e043805b00ae039c6024bc780fe05340a480d1044e0e6457987591922323402d85b5010e1cb48b087a310021fd4224918b179525fe4cd83990b7e02043ac807f029205340158033006200bc4bf8af3178e10f48db80d1080a082c1138ca5186a32342488cb10d6239d44088bcb8e7a08dc6c04bc7993231142d18beb044e068c14f81f4933716fc040875900fe2f1c0158033006200bc5e5843d133631142d1822703460a7c68b4bcb829205340688227193230d48db848908290f66068822707b12f1e5e58bc70eb201fc6ab805d010e1cbc8398bcf08460e8c5544bcf8eb20174043872f213a)) (q (ReplayFast.packedGroup 6 0x44ae1b091d70cf2047489552fb9c0e3b4c0998f0496d314cc29a8b68835b13cc0d652f9866a4bb28ebc53323ad368e13a8da2a5c3054c650810125c14bde8948c4ca5eb05dc0bc81eea5e70bcc1c552dd862209cc96e52f18e1a4b9a96cc11d25b14bbe273916e9b4719a46d152ed86ba0dda975c60b04bd4ba631d869ea5cf0bf41c54f3b86da3cea972c36505e20e2a3c6c7810f194b7e96f87b6a5c71c1437d52e18c8a4562815c3650e0a1a1c81552df864e2f9a8ccd1990e9d4b7617081a5048d4b169628c4ca5b713cc36852d986c219e48958be2a5af06fc12a42d585aa0952969c28325a3193c75d52cd8bda18d23a3c1070e8d4b2e2f68442a58f066428890d6a58b1d5441c904aa58319543278cd8a0b71e6c7ee4841868e1d34817905a8e4f09d441f88410efe1e1c3938291058204d435952bd8ad6197282dcc2f20b61b7a95dc0531c214ae63a78781051d3d0e0c08f42a56f0d9c1c552b399424ac641b837d18994aae32a8586a5530d1c8808c2ea54f012c02482aa84330cdc10c4cd98c4a3362951c2af009e0ab2223c523088e144424d51b98f460f6c8dc529f8796105294bc44d1f614a5608e8a44a51f13942368199875641fa087c10f03320ac292dc5cb0d45493673e86eaa47b05ec0bc8256a44f06fc925807304b148867ce8f23042e38da228c35119ba044c228520383be377a8fcc2ab230a067a8ebc6790dd9194613d86570ca232928d2c6d72349474623684e52377148c1d58492a36b148c8ac4d238daa348a8d9c25b04aa42962e387ae9f83148c85247d38cda3f02255c7d3095546ae23a851aa3531d4c8d1c33706f146663a4813e927b24f449f80289b1319646c451758cb214948ba4451a30a11441555187905e1b7a8c2c2ab0b4e0aba8c0c07b025945d60899158a2c71fec2ea41ab83de07dc0379088835306ac0d492489b470d7c41d87831b461e2a8acc4e72061455e34382e2a2a340d4650514d8a4610fa89dc74f0e9204f289bc5c90d3d44ce1b48709071544063aa9100a25f144c2828494a253411c1bb4dd79bae07640ef8f0ea24b01ac03782549baf37440e98dd6a0f30d3c0ca9078a23b0d1c0a94d638c8a0ab263ec4730cfe19446b14b9798fa2e5a88dc3e11bed39d61a38e74a22709ec16f508d81524232883cde322073b040998eec9cf30d1c73c4dc7826a371a880c8390dc143d60368126a1d30c9c1154f6fa2523dba656c525195943962e58075038d43661b191ee8e8f0d1c3a38152a1370a5419950998f061d2a846c37d185d41ee13d868705c141e6020822a838b48340e286f8a0d701bc3a1506180de1eba826c3db0bb140de0fb81ef00de44ba819d24d04b133762928cdca03f10ac36f501d8ce219dc38a91a89e3f09ec6da903b0daa3c7a7eec35906ed3dbe08e867905853d8619d86dc9e771a6437f4da39b461b9a0f1c1a703c53c7e13d903b06d61b5c6524f1d8b861a9a78bc189045d189e31390bc9df718141174ee18a6a418276fc1b705c139f666688449cf705f46ab4d3783fe0dbc3118b811a6e172c82f4e798dbe41746174e75a05e1d3461786df015217b47364e3189fe48f2716c6d704060cca6dac34f032e195c1564db18c1618ba6a5c0cf1a9536ae380848c9b4f02a485a4da38622090415f4da1829609f481c4d9f868e054c82e8ca09b33191436e4d938c6e1aac38f4d5f80f2071a084c109021e00a26a7c36d04f61c046af848d0d0e353c3d4861b0c3e0b8417185bf222a009c0944d8d8756110a6c4c351226536061ad89f09afb0d3c1938295045535e608e813e9aeb047477d4d69864e0c641968d429ac709fc321471f8e3e306a476c8eb11da161a6afc27f0ca2431a6adc6852441355e13e80289a9f195c3644cb18a460eac65884929a97149c0b04cd58d2e335269bc2571a6e096a6a3c04d082d350e82a9181066534fe1ac8a129a6f01d43d74d27860a06240f84d2384fe0cca68dc3970732103268bc3af0cb616aa681c56f0ad61a8a64ccc99056533fe03c880e99f7065c1174cf7834e3de2679c417081a01c483e4cef80de070a149c2930665339640b864c99c3193440d87d68277046409d4cdd8226058266cc6270b0d08ce149823299ab1a442c34cd186b24122666c72b06ed332665081010c8a1262660c353019e08c265dc6230c5932d608c81409963144421f4cad869e044c0678160832306440fb4ca983fe40a2652c587191a07041704c99864e08ca646c6810d16161a644c1ff0459320e30e86210b0d2fde2928bf697370d9c5cd497f83ce25fa39ac3e70e6916ee03085ba97b716d45ed4c7f86764a32247c3ed091d31de0ee8e7c98e70f9c73c4c6183ae38c22b0c5b30ac112161f9848498bb0f9c8c34bef8cb22fba62ac5af243923262c688c88eb3166c3ac4c4d867e40ca622c1dd22e930f60338e2c9873077c65a4c3580b6426208fc061023d1e3e1ca878e88d70e54235427982ea09e238dc1750e3530ce1a1929497c70d845f14c2f868e05521eac06907a930ae2d3929698470fe48d14c1b807a45ca60bc1d72249304e1cc914c8fd3019c3f44c0f867640da563c5a3158d2bce1cc8af2901b014c406482b80fa20aa604c0531e2d30161b786270372417a600c33f09ba1514837903297fb1d848db822a97ef2fac2d181a117e704440b04bef84f6) (q (ReplayFast.packedGroup 6 0xc9416f8cc718da347462182bd09522c2c0838990a7c74fac68e426da7e24f5c1ed850d0a264f8c13653f787ee0ff469e53e3a7e24f5c0f581e7039a01c41cc80450dae0cbc28b83250da60cac289817701d603a412a80a7005203fc24493fb27c64fda9fdc3f31a3d4fde6658bdd1a7a30446a480990b754fc69eb83db27e24fdc9fcc4b70ee14fde0f58d2127ae07ac9fac3fd1a3d4fce3578d30a7e34f5c0f593eca7df4fbc1f383f31a714fbe6ac83e11a794fb668e83e71a3d4fae1f58d20a7d31b5c36993e2a7cf03a460a53e581d230b29ebc0e903ce07ac9eb8cf10f46331c60b8c0ca7c7171431453e18d5e3482712c4091c494f5e0f58cf10ff207ac0f381cd27ad4f7e2e18628a7b71b5c36a8177072e16a42c353d98b26109c1d053d78dae145c198850d0a0a05dc9eb8399178e16a487b93d8978f331c5e38d18a7af4f5c9ed93dd231634629eec5b30b6a333a9edc6d70daa05dc1cb85a90b0e170c9ecd3d91a621abc2ee53d99a4234c424388c91a594f5e68e8d29198e088468f4c1d99ae340460b8c1ca7ab163c2c68d4c993b109c2ca8c9d08cd4f4e0eb8069031d4f4603081d70472063a715c2131c554f3e2d29030a79b1c3417c92b6a797171c0f853c98b6a17628ffc52323fe126a0c7c5b5031d0b5619382d4a78f2f3c8678fdca74b0d749d2429986d60a62971c36925c54f1618382e2830f00ec2cd8186a78701b48f453bba776400c7f383f120114eee9dd8ff507ba40529ddc3b907ca4eea9e0c0c908854efe15b87a31e5147d601691f4a77b016c8fac1d5010d44662e09118900f10b401c880723e94eee7f983df200539f673e9242a66b14bc99a9242a773147424953b783023c8a281c5110a06124a9dac537239d4ece2848554a76337ac7ce81db1e794ebe2918492a75b01bc0e353ab86924db41c550318a3a138c8184c99869e062464c4233869e0c9c11953a98a8241b465052cb8fc61d348178c2f177602a496552d984ea4b629d3c52f06760d749d18546a74b0cec5e793a3999a1faa413c8271ec14e8626e8548a65f0ddc99787a0a73f0dbc37c539d830208d29cdd0cf25d94e66279840ca72f0cd41bb44d18a5613442a25395867e054a9c9c363172541ee177907a9a9f0bbc6a748fb80c623ea242c1d709092da62978b68a26b1ad489a4ee186c63b825f7c35117dd1d6601d875888ef0a1423b523d865a01fc2f6831b046109260ec8248a15701a48554b8ba47a2e2a9c8c351021239ec1594ae386c22b8a894c3392251430e29790c30a894e3e25b9378a71b0d741ad835915d548461cc8179242137ce1f98df29f7b13742698ad69f1b13744ef4e89855a12441554e819f1a3a04750823b1d113e367c68fbd1ee94e2e1a286dca71333740b55387868605529c2c31505c54e0e5048be3144944a68948154a70314bc2958a48a6ff121c157537da0ba43429bdc74d185e02a41a78231064e2fa2816cbe9185e0c9c816537980f60f5a9bbc5cd0b0d4dd602683b6a6e7204c261535ba6b24d6c6f953718a22140c24b5335a66a210a9b7c52f24854db618f831505594d760bb935ca6d713cc20a53699bae0a4c5ca936783b2330a9b2c35d21894d869b08cf099bb0d4466e53478802311213ec47104f904c6238813084ff09fc9a3536387f63fa29b0c1e117314d7e35f82aea6772fa43f14dd99bb24cea9aec17b04594d6e1f08df8a6b30fbc1fd8fe0a6af168c30453558bda01fa908c5cd2521395e10982111cad0b1e90882c6a6a741b436e535186ca0d9c3b44b938a5e2e4a6ecc1e103ae37622bec56f0af94d3e1a88e7b055e0ab40bb810883db05dc0f6534d93a630cc4b150ff818a00a213ec27d21fd1cde2d18736833b15ac0ce534b808e0eda241c76109054d2632d82aca68f194c75d534589ba134c26d8b5a89071254154849288f7120c23d5343862a1bfa0f6c17903d94d067fd83ef1c0140861a79020a67f0cec1bb429999aa1bfa149c299052548c6369827b24614cf678881d303be3762788cdd303b23c4299dcf7103b2377a99cc07300ea444a99bc3510292355e82a8d5706654cd63cb85469f1b08f411c8f8c9f7b09147de504586764112999d02f21a138f671e82171e554cc60eb83d493734cc44dc8263136d4cc6132826713994cbe3cb8548a65b0d642fb8c7e9697134c26e8b4aa557193c955532b9866411c8d1532986ba2932993c07909894c0e1a3874d205e30bc36f80a926054c2e322930aa64b4a5450953238b4e1972990c2f5036e0f4c3db42d98b46068a07dc2d901f54c7e0be8025003604a417440fb81f64c763208286a3af051c4b64d4ba06a20c25f9c3531a9503362928353019a2fca784c36123ad111e7849255229630247058446a6371a3409452f386ca4bca98cc2451ef14c5e32284cf26254c5619d86de9b4720ec6d184fb1f214c4e32f86c6a61f19fc98753118cfe1a24922530f8d124a4287bc5c921ed0cf60fd833d0ef133063028cc0a61b15ac2d181aaa2fb15dc8be530b82020a42984c53d0a351b2e34684e70d954c1e17a82e0831b06341175305831a07ba051c0a308414bbe34292eea60717b4117530189ae35e231ec63d0cb9419e8338c4ca5730cfc08392b91899181e0c68607045d4b9e1b4870525cd4bfe1ae92f6a5fb0a0c170524d86ba493223bc4770c85) (ReplayFast.packedGroup 6 0x6c23b1c43d04da2ec45de826d27ee10f45ca81cd08fa1fe43d18777000208ec3b182fb00ca1ff43ba87fb20e61b045da9173173a23546044065887a09b45ca847d0ff21e8c60b8b8300ee07341ed84ad17621ddc0328b8916122ea457bc4b721291d8e0e6826d0b6a10f49fb8b9508fa1fe43d18db3056e23dc87387670ec62ea47308ba115ee2c261fe8ba495ef14142898af727b6124a57bc2b71d4a2ee45ca832f064a171412b8bb1161208ec1e58af69d4b1b5436991369cc31b4c03483eb232644648e18bb88ec709b421e93f7039a16d45ca847d0ff21e8c60b8b831b6623dc8738763177245ac5c48e61174201a4752849f18ae0f1a730c073096e4644584cb95065e0c943698257176208ec5848679160536ce0d78f29046e08ec5d093e9176123de23e87f90f4609b49fb843d172a07343548767176a1aac3588bb917521d8e3b182b705a6456c5c447638daa1b4c47b9059174239845d8447d84da4fdc21e85b5039a1b5c28b83310a1a14140bb847d173a0e5c2d487630d521d9c5da858d0d56175c5dc90f718af43ec5d247678daa50523b1c1cd0bba10f413693f70b6a07342ea858d176a30d45d283fd175111f6136843d0b6a07342c7847d176a17540e6876317521b5436986a90d562ee43b383e117422b1e2e484b50d391d9e0e6918a8ec71ac486d447d887a16d49fb826d039a1b541509323186a4faa21ed3f708fa1d8c839843d281611f43d187f91eba0fbc0e6843d0b6a4f542eb443d9eba0fbc23e87a30ff216d49fb81cd1b6610f462b8d0a887b4fdc23e876722c21e8c3fc8f5d07de36cc3dd9119093e016c8fa8bdb039a419456386a927ee073436982ed087a1a842c686ab0ac2360a563d3ed0ac216345fa8ac71b394fb66bb8ac717c941960e685dc9b671b541509323186a12443608db31b2d3d7623e87a30ff21d8c83985b527ee073436a90651eba0e7c6c882a12646124435486c11b6635cc9f68401217536ce09c8c5a9b2316a41cb86d70a2e0cc4286850502ee46242c68c7b1ace364420090f70bba1abc6d94f5da8164f54a088f5d1a9a1ac46a054118b6a1752a05c6d505424c8c3608d55243f163c7ae506588fa1e8c3fc876722c216d49fb81cd02ee30d483283970b52487c8c454079ace1aac6b5521f80b6162c2c68c7b1a16359c6ce840123ea10148db8bf4a313462420085d6a3131b5c28b83310a1a14146ac8d7f21ee442c6c15065a7ee30d423e87a30ff207349ea8bc308020fec69e4f5d87f6469a23ec1cd08fa0f6c20083ef1d73016c642ccfd182e1ddc640cd7b1ab212b460c4c7b8b1a35fa61ac6d505421b0c991447da7ee073436a847d18f60a8499186c11aaa00cc61a4c7b839a4fdc23e8c7b190220048b0941100b607349fb847d18f620048b087f921ce1ddc60b85b523060adc22482371a923044642916b18e201cc9f48d392232127c8548087005e311a642cd490dae1b4c9ef8d5099034f540e68bc298f716d402d8cf5006630d46858c570066486261ac58f0daa0a8499186a9232a41949e4447d839a11f45a8cb510b6a315c61a8d0a98af16342eb4c358922121c61f81391a012d469ed85b500b6460c15b87f916a2341c2e285c319f2343c8b5940b18d12d4661a8c0b1002458402d8087005a039c5ea447d80b616d49fb81cd0eee11f45a882a1053e36a462b858d005e30762eb920527792d4602d8777182e30942d483970b6a460c15b86d70a2e0cc428685050da605dc60e8dad21ee359462c91f517e22b1c6cd8bdb0ff2439c88c811d190201cc5a84c598e5a458487388012232177424f86a90d41307602d8777182e30949ed86d50cbe45ac2e78c8100ee2d445f891f522c2200446485dd1b521aa49914b5180b62b1c04e8d9b214e2f6c07b880118ae458490f447d982e4f6c0e685b500b6460c9fb86d50b8611f4a0b91f518b22d445ed88c9087a31ec5638c1d17e931ee36a8d9d183b3d74991443d8b521b5c15081891b3a2fd421e860896a307349fb85b500b6460c60b93db0b8611f42248237282e31648b591f5056e1b4c3fc87fd21ce1dd488c9413093e19b433c8c1d05f6062417b8adf04c62d4260ed3f7039a30241058c7b1d722f046428c1c98f731ec5e48c85958e18d413886c52311316602d91f5056e30b45fc8087005e316414f8ac701aa2f6c3fc90e72232127c08e94071909505e2da86d50e5a45848738801223217742eb86a90cda1634a0a8db288fb4f6c2e185c5182e1b5460a8d6b22d631d423e9161100223242ee8d670d525056150932288fb01cc02d91f5010e2f84017809d08fa312aa09d119093e16d4005813905b6321462c94071859504601993bca81f0e24352540d8dae0cbc19286d30b8a12b412a8628a817439c88c849f025550263628634a80f01cc85454058daa1b4c34e869f093e0adc866d0cd2231500e36b8517066214342828d511a720e6487b5401805a00bc5e253ff80f612dc2029094a7fb1aac9f084871a594fde13681f4a7e310b41d253ed9aba35046c785c527b54fae35490db17514f5e25a86a6961719e4698426d83d64f5c1ed826d1ed62c2a9f1d3f71a820fcc6b94b0ba7c6132c9f6426da7e24f5c1ed81eb03ce09b49f18b0b1a3a0f8468c4b0b8a1a144c2668045063a0cac2d483b7090e122415781a317e634c418e832b055e)))) (q (q (ReplayFast.packedGroup 6 0x2c22339c3a10ad6162c2d980550bae1fe48738101056a002436987e90c2a31c46658e29161114661dc8411008a10341d0858b0b6601542eb87f921ce17b415a80090dae1b5418e86d30656068463d8d510e721fa463885190c2a332c88a85c711a238a49af86348c2b439c3d1839102e23ca488c86730cf21c542f78a928a33162c2d98d3d0bae1fe440487fb0722352422585df0c2a0f04463851898f70ee420685ed0daa18d431786b909ca375262bcd4908962a0a21ed12f186a347a1d0c3a100aa10f261dc4f309de2a8a21ec5b322d90e8663d92c318f630ec02a858f18ae109c1d090730ff610f262bc0090b1e015436b86d318ae2b1c14f856b0b46382c1058d050ac21fec3fe90730eea46540008c731b3647cc3144c5798ae349402a800917d636cc5bf4d41801236745f58bf498f730ec63d8d770b6600241648d7f0b3201542eb87fb20e6469c6428d41174931ee02a8c7b174a36ce0d8843c9a9b03ac1184d4181d62f92642c03927e131ee0048beb17ca33f463d8d7b0c56361a63dc0551a1a03a460c4c638442366a62bc0eb17b130ee2828513093644bc61a8c4297130024213842918a62fac5e24b85975a07846824b21a36633ba1ead0e70f461b5c36a86d311862a2c2c385cb0b86332c6a48e710c260f5258bc6c5281d2bde36a86d30b960b4434f4aeb8d56342a573cc211a8a018c2c78f1a958f013c7a648f78d5636da002c00523291d9e3b385130a0a124a3b3c009059244ba15ac009056a2fac28b8505087d0ad600485170a0a0ad44068440856b0cbc18e8b8484bf43ec5d283ef1ab1015602a93ef07b600244068761065e0c7485c41b5836a097c6ae83dd1ae5097e1f883df1ab106d669c8d3d07ca350202ac3db00aa097c0da426d80120cbc18e819b0342168c118425f801209b202ac05507b61004201825f0ece0ad40f081d911ee45c466548f782ee16a440cc19119851d9e354881911ee1aac9fe87671afd23de286839902ee141436b8517066216a487b8d8290331aa436a86d31a821ce45638d508e731aa43558d190ece35322b4c3990dae145c198850d0a0a05dc6a485a921ee121c1e7cdad0d5636a215ac1771a7a16a40c88cd327b616b42ea805b0ff21e8c1dc8c8484bf015469e8009257631ec15084871a4106d602a83db00122e744068761036a162c3028bac836b05dc02a8b9d0b5206445c8850d0732141436b8517066243dc5dc8ba527b616b400492bb05120ff45d48487176a1aac31b864d10321fec2ea81d7172901561cc86d7065e145c36a83310a1a0c9428286d3065605dc1c7858f07f60ad40c890f70b0e16b42e2856900aa01ec03b8071079e2e24174825f17062e445dc8bb1057a09140b88ae915ce2bac0da860d0cde48022b4c3fb07b60fcc5d280091cdd155e0eb806111690ad61fb83fb07b6169c2d1856b0b1e0e3c192832b056a39dc02a807b00fa01c45c48b9117522eb45da8b830b6a50345d885df048a155c5dc82db05be02d22abc1710c6e0af42b49235036909b60388e6e816b1b5436985c927ad002600480b507b645c457b40b5801202d40f28d1e816b1ce400481e502ee02d42d3826c816b23dc00481e5039a05dc05a855715ee17340c893db0b12175c3fd9073125e3462584cd1922da310a57bc7390012079468e492f80663d222abc00903ca155c2d18d248aaf1ce400481e502ee09b668e81918dae1b541cc9376816b00240f2873911ee16b49ed826d02ee02d436b86d50b5e34942d18587073235943158d6e816b145c28285ed087e16b40e686d70daa346421380b50322161c1cc8411125d02d628b85050bda10fc2ab8033084e0e943d6907310361fec2ee8d2d0c96157c2ab85050da6144c3268b21162e1aa4332849309ca02d469848f7801207941368b988e7300240f2826d0e722e6223ec4b908f923562e386d70da61134314825317051d8e244937e8e73002439c93db0b961b5c36a85a9072e44541f785b300ba07940e68d291a624ff42ee87f921ce0f142258d1e8e730fbc2d9805d001207940e68f151a3111f636a86d30b960b7435340b58daa1b4c05a443d8b66462a05ac5cb0d39002613681cd27ee00245c880b519960fec12193dd23161fec839800904da2e4405a921f1995090e1fd824319ae30d467182db19ce06c446442db8daa1b4c35e8ac684870e641fd86d70a2e0cc4286850502ee090c67390f70b4e338c61186b121a9090e1fd858f238206c63fd9073243d02d6136800917224fdc0e681b1199e334c04bc50d072e05dc2d485050dae145c19890f719ce100404b8cd7186a10142448ce318762324017880122c204cc0438c6300aa2bda04bc40127b6171466f850d072e05dc2d485050dae145c19890f719ce014c35790bb0ff61ce409b813918c630ec07b807b053e045c8538c09029e055c04b820b17a200b405a41b1a7b6014c136800917224fdc0e683b900ba0fbc0328cd7082a334c077844b19be170c67386af24520b6a032ccd3186a338c2c683ef00ba15844009161010e00bc2448c3a801309b421e800918ae10f413681cd08fa1fe43d18b9500122e84034877717620f5411b80650b862ee48b58b890b6a305c5c18db3056e439c121911880cb1b5c3698628801323dc21e826d08fa1fe43d185b5039a01943b185c527d24f6c11b8b9d0012) (q (ReplayFast.packedGroup 6 0x1e8c3fd8767152602d48578b08816b163c3b385d307aa01545348cdb0b6a016c9e49183056e19a405a80d494d31d9c2e9805502ee06442d38d9d1192035416d8d24918f0ad402a80090ece2a0240cd17119b51d9e3b385d307aa05dc68281d90b4620623b3c1e107a9174e1ea8081000a0ad41368055001234e420885d31ac22fac5f08cf90852078454045d384da34e400283d50102104415a80550012109c54081e119f10f561368767174209b40048055000a34e41ea8d6119f2174c403c0eb17c1174e2c788072116231c6b280db18290f561368d390b1e001415a805500122fac2318be119f2082c01c842921421eac839873b0ff64a7460a88c701b635942d785d31a3a0f5491b9406918f333c9ee8ab28ecf00140048177118e1d9c5d68b9d17d6168c5848b7f03222e542d78ab317211d9e534876696130e6400280090dae1b540bb8beb0b4606442c385ad0b8a2fc46838cdf1567075c5594ae787321b5c36a81771a8a35242d185c50b0d29a60388045001229a2463c8c70bda0e6400486d70daa141428981770c5e17142c385a7092601c42828513081247a424d4acfa7b21ac483987fb243929a62048094918f20242f68399000a0ad402a80090dae1b540bb8bb1173a162c2e284270b0e169c5da881f118e4874468d1690ff5231e2da85b117222ee403e91ad26c22a0454884170d7218d240fc6ab0d622ee45d482db173120262f68db08e3f076438f47e983c24d9a38fc05b031d157e69086b11a590f5600482c907a9146611b823b16fa2e4221eca830c16184c8b8825714c50f3e0ea805b1e264ef2002c26d00aa002436b832f0a2e1b54198850d064a141436981771ab234f41cc83cf000a35dc2d19245032243dc67e85ad0b8a334c12b8d831af6075c11d919f14de298c3fc83cb0f4629a433c81ae800b347c1368d59087a35fc1d08d3d0b1e0154004851919a6476403e9123056e0b4463c8d830c6e16c40028d7b01b633f460c805f0ba61fe4400881f22c219ec24f84a5224235cc2048ba50066482a002c5b10c6e163c1c785df18aa1fec83980050fdd14661368d59087a35fc1d08d3d0b1e015428c87fb20e632145f28cfd27a2039c60c45198b6a174a21ec009059210f21eacc35225d0f3e1368d59056a0f3c5f284631aee0f5428c8d7e87ab0f5468f44638dae4d5a1eac3a11a7a10b432285050a26361c1ea86c509250f56567821519f90f3e1368d591a7a0154004804b2296067c14485a71afe0e8468f829f189e163c60d871f20e6157c86943a18d561ac46c18d1f05b635ca136c3a107aa0f3c2318d7f0fd201540048beb0b4633f40f081d7174a347c6698045246e2b1c1368d831012313a3f4c62f079e0e841ea84631afe163c2d98055001233f40f081d7174a347c66992370b8e360c71486ab18f2174c8bb87e888c7118c67e4519801230ac68f446383c22e948658d1e879f0f3c1ea84630852002428c8beb0c562fea28cc3cf07aa118c21488d10b66109c1d080551a0a2e1446381d7089a349466d8ae7246e432c06a86ab1b39118e1e780550012118c5848beb0a3223445e04b09879e118c1d0805511a21464463c5b300aa002461088c71816171c0f08b83181a48dc8658e29185a30a45ff86ab24561fa2468c3a10012036c4688b09198607840728b9096130e840ec81d701ca2e52468cbd503ae2f4228cc44d1e9e19ca231c3cf07aa0e8428c846311a218d2499c5c70c5123468ee805500121b546828c0b0b2a321446880db0f4e1aa466190e703b244645ca8cf1093e432c6ea90fc88c714641ea91dd01520f3c1d08055001218d446886a903c242840eb87ab0f96118c233853f0d4a24cc06d85c711aa3034830804505d609b2499c389198d14661e7862b0a3123462d9923a8a330ad42d183cf0012146467583a103ae3452463cc0b03ae301a28cc6d501b6244449c844d18610f3e1ea83a100aa002428c88c31b362fac5f88d0703c22ec42d9858f2142075c8398d2919be1fec8659237079e174a461c5ed0c5d146615a83d50772112c02a80090dae1b54282851302ee18bc5f585a30c1214649228933127210442148bd9158e48b228cc3d500122fac2d183a100aa14642148bd503c2075c5ec8b7f17a22b1c86580450b962e245fa81a117f220261448d928a330f542c7805510120e9483985189013168c0048beb007a00e45e287c9958e2f6228cc44b00aa1f2423143d59a7a0e8402a85b307aa304433987bb100233d402a800903c2075c68c8b9d1996432c03791ad27aa354439c85d287ab0f542d983a100aa002467a81e103ae34645ce8ccb00d6432c8d693d51aa21ce42e987f921ce43ac3f4849f22ca31c21eacd3d07420024225844d1a92304406d8ccb03ae33d21d0c05500120e8469e83d5188e0b242d993d50a322f742eb87f921ce19cc0738c108ce7018c22691448a3302a41d083d5188e013c136829f1a310f561d083b900aa00241ea8d4517d62f7467a8519082219cc6a48d0d01d2304228cc5190ce718ac6aa451998ae34f21eac10107420ad402a80090dae1b5436981770bda16cc2c585d70ff21464461862f0ce60f5488a8d510c2a332a339c5050a263d2a28cc3a10b1616cc02a85d70ff21e8c08083b90daa1b4c20684110a3215ac3398d511012332ca028f2909da3d8a404c101246e) (ReplayFast.packedGroup 6 0x154481f47638a5a14ac4a44739868e1d34817901f185d1cc63a6902f19924472397d05d17751c7e1cb839d0a3a1c7c24a872d8c8a04046cf471f872e0e749dc47198da614e481f461787360e5c94084410bda18560548e788b9f0e641cb83ff07da3f7a2dfc0411a8d169e075859b9caa08d41088fb285cf16c41fb858f0d5e0b9a166c2cd0c2d15a603791e880af015c2008086876305e42c385bf002a386215ac4290761090e2ca8c848443166c108917b1ce501968de849480ab07747cc40098b2207742b0400580aa347c0328009000a4aec2d485050a261c6204bc68909850196004800525760c74195876307aa361c02ac00500122034197831d00ca015420590b90ec1015600293db012e090c2e5826d000a4f6c12185cb0b86172404b805519e2331c68e82211a51090e04b800527b6002495d80550a1a144c8598243056a146454f8a890796130a28cd3e127e6365215ac2430012001495d8097216601949ed82b50a1a144c69093f304da17342618b6b01d2169c68e4463868e41245dd42b5812e00149ed85c704db09b46784243812e00149ed82430a32118c1218097000a16a40bb82b488c7173c24f861508c50ad615a8d07032209b228cc5c50b8e09b41504243812e173c9f98009000a4aec85980650486015428685051512146420383ab056a15a4548862b0aaa2a6422d8aa28b9f348404bc065000a16a400485050a26025a28cc005093e18542318d5d0896182c9ed85190b9d185603280050ba7101c8ce44638c160194121800527b6002495d80550b9e118c2b48beb0542174c6b586af094a31d4074860b065e0c9412d8c1519de08f416790b315fd174e2508bf91a1a4f922b4cd610942035228cc0090da62a6c121800527b64aec3178beb19ba25dc5dd882f10762f8c53a81c114ce436454c848f85de42ca231c0650896113c9f342b59aca36b42508d8e854333e468784a11a0109b60eb8cc6812f432c15a4065891e002400285a908c62b1c95d82a100ca4f6c2d6880d04160e5c02a86d70daa05dc04b8d67189616340178cf903c209bc8c48ccf0ffa44543ba8d6504d64ad40998237182a31d41679260812f05dc00285a90322123c2318009257609b404b800527b6171400492bb091e05dc2d4819104da118c1508065048616b4406820b073e015402d8615010e45844008d910bae17742c68569116a342a247c009000a4aec23182a100ca203410593db0b5201540bb8ba1176a06442e28b9517222ec440f81d70a322042231cb9900ca00149ed84630b9a3472231c065048600246928beb1a3a00149ed85ad00aa17142318cf11a52231c6634065877200142d483970dae1b540329115091e10542e9471985420ad22e9c009000a20340908760891f123c00280650dae0e5c36a85a9222a1c649b08d29000a121c2e94719891e1b5c00283970daa16a4032911500124aec15083d51a2a07846d785d380ba090c46b8c730b1a3502247c3b90dae00141cb86d50b52019488a824300124aec406831d0da60cac5d686050c661d8420a936b09de121c244871107120aba1eac553162d019602a806507aa2e545c88bb103ae08821eac3b9000a4f6c2e7824300124aec02a86d300ba09b41ea85d3010e00b42478beb18c634122e9c72d277e3162247cbd504422fc21eac2430012336c66f8beb11ae2f42032c243000a4f6c00492bb0b860f5413685d319b6339c5f58463091e335c0328cc68ba7002400292bb04da017412180550c2a174c38c8b508ba701542e993bc8c2b00142d48009005e118c5f58c53158e34922e9c00527b6170c02a872d22c21e8c87388011e5244642ee866d282e34c2231c0050b52002401687c928010f5600293db0b86002495d828900aa2e545c88bb903ae2e641508bb50c6e1aac464858d20e1090e00293db0bda090c2e983d517420024002880d0bda0cbc18e823100aa4f6c12185d30b162e542d686d307721c7c5c8846303ae170c2eb8bb90ff2032c30a471f800a17b42d483970dae1b5488a862e8ba70024002880d0bda0cbc18e8d4c8b4f11342258c2488c72e845ca8bb11722177c225823b235e39c21d3c4c50d41090e2f68243000a4f6c1d383d58b8a18ba1d3c009000a2034197831d0462020420a80cb0ec10cc656391fc856b2b1c24b426d81020cbc198832526c207849b442438bda449c00285ed00124aec18e832b090e12241578b170c6900162e9800500fa17341ea808122e241f42728416816b13749d24005816a174c1ea80550b16001467a8ccb00b61c7c410823727d23522002c005016a01541ea85d3125e41cc3fd8bdb198607841218bc6816b0f5402a80b51a8a00cc2c7826d19b63414137c1d90b6a3072136c0b502ee1b5436b85d3073209b46cd85c50b0e169c6ce83d51a8a00cc02a800916fa036c11b87671a0a308402b80870e5e1cc48b090730eea2004611826f1192362c1b980d523ca3492136cdb1016b02d42e9839907aa001415a805500121b540bb8beb0b46118c92281910b8a09b42148bf117aa2f442c783a684db05dc2e985a303220f54136805515ce500c67a8ccb0e72016c40a40b58ba60ad4004832f064a05dc05a8d4515ce168c305819119ea1d9c12b8ccb04762992463c23b079d02d61ea80330102174c00288c7082e0ad402a80090da6163c86f87a720e6))) (q (ReplayFast.packedGroup 6 0x19aa397c27b06da455a38fc669034e3dea38cd04702a51c4e7f9842d1cb119ae13d82eb055d185e19d8fdc8b9f09ec175836505bd16ee22d92728b3341bc2a44583a7362f3a2bfc363218515e60f487ae8ae30db483d4541a18215022a7c50f0aa911ee0a485210e3106d61cc8397081a06d444444538a6e130a1f8c53709890f7e7d78f27042e38e21d4c36721f1079e21183a8836b079c22981b483cf06d41ef83f103cd114e1cc839707d60ff47ef43f98a6e15520dac397036a0e641cb8fe107e63fea138c2111cb506d61f383e11fd1046e2019358807b0d248994015807a0054011c02307320e6c1ce81b50236154c2a5854f07ba35b46b7851a836b0e641cb81b50e7a09c20dac399072e06d2138c399072e1d9c9dd402387320e6c1cb839d00464eec2a8854d036a1cf428d4023872e154c2a5854f1aaa354c81f4015807a005401183fd03cf0e641cb83f71fbd008e1f5803c802b00f400a83f3004503d615b869e804700541fc8023007a0e6407a80eb029f0fec88d40f5807a0e6430b80f50eaa20e45dd842d07c2393207ac61707f2053c2bf85790ae2160c88e8c33020223b4626890f03120d3c821832705560bdc0b54023839a00f41cc83970a921f8c3a6902f01ea44746178ca1177600d405485990bda110c1d487b10e46060c11a8c4d120e0624473821507c23eaa00ac397002a0e647ef803d004603ac0904023872e00541cc8fdf007a008c090c3ef1be1008e1cb80151fe60e647ef80e91d22008c2f6862b17763fb441b84530f2e15244a54023872e00547d38e491fe60fe47f58215004615243f1874d072e3e9c62683971c923fac10a844307f209c44748f171211008e1a3802308f64b144ab40238afe15e42b8858311da3c5c487401587f200f41cc839700463f9c2008def01d603a4723801507320e5c090862b1fc900561cc83971c8e00f47f184430856005449c4121872e0e6474780991f4a10046f781cd0c16113c2dd894b1efa117c0f389391d62048410888e880470f9c01e4015804e007400a802308b2117449e43f9807a0f6c00e8015012a00f41fc85ce8c7337bc1f28df08b9f0e641cb85cf223637c22e7c3f307320e5c1f38dee87f300f433586390fc60fe4200854887f30fe42e74639807a0e5c3a6902f0c7230bc5dd80a90bda110c04288c48cd700f404288cc8c7300f41cc83970e7203d41f78fde89f31cbc88e447b8e021c344ac92ff124911ae9be8c3287630d2c973438d8a52151a138c397007a136c2a487e30e621d34617902f177608542f68ca10b2644740818c4d0fc20d1c0a3852d071a0ec413889071286239c2e88f17118909c629684db0a921fac39587e1083649cc3e6863908d61dcc40b864d0ba209c4877826a87631aa4273893b08361f3431c846b19c90e361ed8399072e127c1dd84f71fce1b147e3424382e605d43bc418786924f3208dc5530a96153c6c28d87207d00f6444803d09de1c7a06bc523088102c61a4827b01370bac5f4403d914619ac444809b016200f41cb92ca816302c406b87e301eb1d348178c2f085a2eea06bc66b1112026e2a485470a5a026c26e894e813714a406b403d8cd600f423d85470a52061a01ec849016219ac444838d072e1f843f187c50fa21d34817911d185e32845dd803d0486166407a87310f4e1eac4a184cf09ca201439d86471276040c2958939023602dc04c809b0bf2115a0c3c399073a15242a384cf0a5614bc49d8741128902c6058888907320e5c9cc40d787320e74295852d0a5e252406b895081eb13cc39840d789da1d02058c66b07360e5c06b80b1185e1d443a687550f861f8c41c8547177613e42f68431229a11ea058c0a911120e6c05880f521ae24e207ac66b01ae02a405880f507320e5c7ef8889071a14b42a387e30fd61d34817872b223a32845dd9063020200d432285930c8e17b42218849120e1cc4272893b02060ef41df818711ce02ac2f89248830f0e5c2218d3b1a7a3fcc64c88c51f920e24182891b20760dec13288f881eb0e5c4a1894f088614b42f6854720da2eea058c0a90cd6035c44481470ae2005405880b3015a061c4a788f10ec614b420d85470fc21f8c3e687c1205e4c0c2178ca1034217bc31c828901e9061e33580d7274202b405980b101521f843f1902f19422eec8318647084a17bc07ad02f177617b465085930e9a447433583971fe6035c44481470ec61f2407a88cb11d23e9c9bd8e6d071223f4132891e81eb0e641cb8fdf1a7634f42bf85790ae20e342c1852d0f9a03d40c3823507623dfc0b880690b8249220c3c0f502de061c3ab8713077e11aa3e4c571002a068498188da8ec70e641cb92ac8de30e249bd447ba742250a06bc0d71a36222206bc88909ca19ac3b183990b060e5c7f98fdf0de2035c748894b08a63fb46ea847b1fe1035e1cb8d3b1a7a009c1cd8eb701ae3bf4766813301d237c223dc3970de234ec69e8957073611ec3558fee8de30e641cb8fdf12a6009c00e86f11fe212a40948efc8de315e42c186f10d391d8e1cb87158aa63fca335c8891a3619ac27788a28cd7346c267866b0e721f8c3b1466b9a3619ac3f187c88cd70e5c3a68c2f015240bc5dd85ed0886223a08dc0ab0be21c4c38a811b077e19ac25747c9899e1d8e27287628c2f24fc29186168ec71d8c2a247678a9a) (q (ReplayFast.packedGroup 6 0x84c65b8af7191d22c66c18af719a5200e1f993ef27c60b6c6c147f18b2a141428b843f000a0cbc18e822d0fe20f841f993ef07f608d448d8ba5007e07743f380710eae1d6c3d18805100610b45f280e50082306404a811f03d2334a401c91b14aa17e40f48c81023e334a3f8c595000a1b0c11a8427158608545e687f103c203ac5c647f191a2175a361c595007e084c95040d5800a35dc655859d03ba0fcc3f886c10d8616c42da80d515ee336a3f8c015000a1b5c36a85ab0fe216b42da858702f2336a3f8c00519561cd62ce86c3a316156e2ad87fa8d7b45c469c46b7842a2f32306c5130a1a130c68082a119fa341c1f2844b16a906ce0028caf0426366a096ca5714a60eec52c4059839e345201dc0591ade0e4469a8005197a05bc28686d30a26164401d8d9707d606cc6d7812d1b7a130c25086af16ba2d6c3618a8507820bd4306901d166504b669a8005197a04b40e981df19d648dc5de412d836636bc02c8d6f0076365c69a812d15ee33ac02c8d6f036636bc01d8d9707d6001465e85910fe104b61f585b3000a32f42c886a90d6e17646db87fb0ff24274873875900163ce462d8c8b186203dc1698073215604b4675849f246e34245de41b380b235bc01d8d9707d616cc69a8005197a1b5428686d30a2606cc67585c70d7a20a416892370d6e1a9c5de8db7093e077c68491770fed1af600a86d700b235bc01d8d97036633ac2e3817907d614342898dbd098612843578b5b25561b1a0d9c3eb000a32f42c881d300d206cc6de91c122ee464a0d9c069000a32f40e983eb0b6616442e194050d524f240d987f9056e439c458403b80b235bc4928d3500761af457b8ceb0d86001465e859100b21cd46b747f19b76345239ad4050b8636bc39a8d86807701646b7803b177a0fbc0028cbd0d8616cc45e83ef000a32f402e8031243100ee6de86c31a6a1fc401d81e9059e45548af403b80b235bc6758d350d863454401803b1aaa24dc6c3403b80da001465e8591090e36dc47b88c921561fec07b909d0076316a401c059124a35ba3f8cdbd00b235bc286851319161334254880319d61fc4492c3e71b0d200e02c8d6f1a6a07a40378a85012a0f840238d548d87001465e81dd1a2901660028cbd00b2074c53440599a6a24946cb8059000a32f42c88a8118b600ec84e87fb100636f42d88005197a164424388f70ba900ee0028cbd00761b540c28759051236dc361913e9503016449284891b2d156e839855a80b32a445de8d151502001465e8d550b3a00fc4928d97100636f42d8826f231633ac400882b22c212dc043805919152a465408d551b0e345449bc005197a0ad449b4a819aaa0fcc6c34a7584762202492c925100636f40028cbd1aaa16c435783f721b6266e4cd87fa924b133c4018dbd000a32f428685130b2229d48e087f90f46249464584c722d620ac6754925900636f40028cbd0b2229d48e087f90f461fec84e807b15022ef401887e7152233ac0bc81910b422492548c005197a36f42c891c10ff21e8c2d8805b0272460c8f18c5a950334d40028cbd104a33ac68a8c17184e30c40728bfa94eb0ff46c348038b92200c8ae8bbc9007200c6458d3505b604dc6cb4a69a2e233aa49bc0eb17f522c62e186d50da61a9c24f83eb078d228e23684e30925225600a836b03fe09ec81d8da1029a48f4953802926724b5a37ac6f50d39222619383190555014e029880d1cda3842440c1dd042224da060c015017e43fa05dc015018202ea428c0150b46244223dc01507b202420dac01122a5008e19c8fdc803b2f3c8678952802b008c00a847b0039008e0da8851114613bc011888890a3214444088b1099e0d7444a853514cf0cec532d3a30a8925de1ae933e92b30d8c30990c292af14e437b495386724bb24a8c36d0df9007600e88a2858f09d4163493f86ca24fa4a7c2eb2161252e26e859892933a2c98c8fc2928b0d9c82f4943818e08aa2a0c541051524fe1758f3e9213486c0ee8908927b1c34367493b86d21be249cc70d0c6124be10b82111f690b3612582cc924b36941098d14923f1c9436f491b800a08d41098cfc918f0cbc463490f87ce10046f7490983a63dc2483c35d22511cf61a4873c91fb084c71948f99e66075c79048f186c243122ccc5991899236e0638160918f0014116489d868608540aa488f866a3f72435c2f524e120861a48820873b0da434382f305c60c5c1cdc70525e50e661a98398872f0dcc0b5401d802a0e7400e81490da60e5c292903e872f2254294839b073a1c044638397111e227422d84d30676150c93987e310d640bc06387130dbd22ae8178f60873b236c1cd888f11b6149444a88ab073a231a474c87509ba151243ac33b27451dce1b78772873b14b422d85470fc640bc1cb839d1ec2418c32288750226126a473c45b0a8d236e46388cd86e648e2465c34905f244ca463c88110a3058c00ac01510a123168378c4c916b148c24d48498c0a398a410c2f90715207e0c0881784ea4ae240ac2eb00791ff60028e188733031c829402782861d243ce8376803b0e64013801d073a1c043d4853b0d0a049c26647c9a04620e41868ccc87370e6c1cb8525019211023c6c0c919b90a3e3c6828e8ee7188c12d4767863e0e2a3b1c527019205823a0c36f20bd1cf61758f508e63031c66e466b8692) (ReplayFast.packedGroup 6 0x3d9455382131ac103be6678063089a03ba2c5cc21042627522acc12d007e064c17381dd12e90b16669859127a104b601d803f03261564173807100de15840e7832f064a01ac12a850d00da05bc28980890b160b142628a51025a08e460a458b81120cbc037832500d6095403680050dae0c74369832b0d8a121c31786290b860ba424482b30605156601f8559032515a660c83e71829158666783e719a515668fb81e9008e1b5c1978517064a141436980eb01d2111412a83b70ad644f2162c2c504260ff46c5443f90ca21b41308866887b1594317442799a60ff41ea8cd68743145c28685050a2608e495742e7808e05bc00285170a1a141428982351956162c1d0919b00e20b9c1fe8ca705b6121c04a8cb7196607340f485b10d56323c2ea87f90f4645ac7128c5e85cf144c28b80050a1a14141d0919b00e232ac2c5809503d20b9a1d0c005074207340eb87c7191d0e86002823507ce32ac2c585610ff2439c3398c03074203940f343a1800a32ac11a85170a0a03942228bcd08562b0a0c9c03f02de00ec0028193009a0e84213823519562e3464f84010b1607842b08a530c5e1fe40f890e70ce60ad46014427800a1b4c12f81dd0b222b2c52981f1084e1fec3fc909d21ce1f9c0008031174a2e84639914511aa2ec2213c1dd084e35642d988bc884f077400485dd117a1aa43328af71ad50e86026816f0dae16848db86090c5600540d980050daa1b4c12f81dd11c22b2c5298ac5252207c42d681b9117a2a9c3fd8613213a309c5f841b3800a06ca026c005009a46dc315809d036708d45c68c9f179a32bc0f088d6813b08445bf8c3917c1013600282c5084e01346558c391ac1013600a842703ce01340028213193e10040f0858b0ac216cc02e92d50ff231cc077802f0366113461b8c03013a0ad40f88c8f117e20b42ac8c5e856b1b5c36985c704a618a20c9c03f0076064c15a83a1084f00145c6821317590e8601d803f03260ad4162800508020e846558591006209bc40c43cf87aa131a1d0c2c5080200142c5821322e20b9e64793d10c5e12b460142c5923635da15ac3b9000a0b1411a8ba503ba164401887e70eae42743d187fb1d72334c0bc81910b4a35fc1d085d50b620ad2162c193058a12b431742c5800a05bc1628b8d03ba45c45c18005065e0c940f8825511ca2e42162c00508020784529917103e1079e00281e70d6e32aa0f3c21304222fb20c9c16f000a1b5c36a85a1236e1824315921103e2064c11a8be51af629d46694193865e0c9412b81e703ae064a0f3c0051722323c66f934717a1064e00285b50326079c5c68caf179a100411d802d079d079e2c882110b2a2dfa0c9ca5314a2100411d8bb082df0014197831d045646dc46340d58d82197201fc0d5007600140b782351a7a16740ee862b1af610fc002823503ba18ac6bd81930b5e34f42ce803f064a0cac9f793e307f60b6c3628ba500e2079c613818517ca0a24020809501ca07a460c8cd3233a318425b83731eb1079e00282350b3a00fc36b875d213a427c3fd85d5074235fc2cf81e70c11064e002823503ba34f401f832f063a082c11587e70eb642743ba87fb233e0fec5d2819319a608ec13542b59b061aec458416f81aa00ec0b782c50c560fcc00282e7195e077407582b485cf0014213843d039a075c6478569246e30dc65b82e70ab70f54653443d8b5e0fcc2828513087a0f54249443d800a1b54360859f0cba0a8c8b68c36884f16bc1f981dd0e690ad60028caf056a2fc2162c03b01aa05bc1f982c5084e18ac5d84427800a2e340ee858f087d0b1601d80d502de0fcc2c7800503c2109c3158caf058a467a213c03b084e30e40f083f30b1e18ac21e843f8ab6467a21ed1711ac9109e1f98005065e0c9436981f1084e323c5c881dd151630e43158ccf087a337a213c3f30b1e0014197832503ae18ac12b8a63047632bc5d8803f04dd05be0028c9b0b2205bc1088bdd084e332c21f8b9d0b2b10042abc03104dd10fe66580051936164421f93d101ca304221fcccb27de4f8c36280e5182231841b986a509c64672213c005193605bc1088bdd084e03ac5ce4427800a326c61c86bc82df001464d859102de2e74200803104de30e435e8cca82df0cbc18e800502de08ac3158d490326332c07285571821064e00a80410656144c0bc81e90ad201bc8af80ff248105be0028c9b03ba05bc5ce87f1065e0c94529862b03d23524665825704762a9a0b7c0051936100401887e70c5642746a487fb0b5e22f206ac03b000a0cbc28b831d0a0a1b4c116843f01aa34f464d8d4502de165c10981dd0b2a16ac36087f115962b0c4718a53159217bc2158bdd084e07c45ce8af7006235443f385b10cc2064a213c1e9084d16562ca87f187aa4f8a2cac015000a326c0ee8d450426165c69e85050a2e10fc197831d045a1b5c36a8ac311c2294c215862f0b0e4f2c5ee9115084f039466593d1182103562828517087e00ec00280d50b2a1fc42d58803084e08d46bf891b007e077436187e727de42741d09162884f005400286d70daa109c1f986c3125a18bc6598587159e170c6538cb70d8a1aac5a94803802a141428b843f0dae1b542d6858702f216c42da880319a6109c49647f1807603542828517087e0014197831d045a1b043f885b10b6a200c45884271586)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x164400380ef03ce0a840ef819302f2069400286d70daa0c7428686d30656144c15681830b42161c2d685cb0bb2130c36687f916b62a245b08b1b21ce14cc0de8d1d00162cd42508361058d060e0038d25000a0cac18e8007055a164407781e70542077c0c982b91a3a063c2d9914700a21fec3fc909d21ce060c0058bd918da0aee07b916685730014195831d000e0ab407781e703262c6c366865f0572231c55842b98da6064c58e803b04261c2c3868b19161e14bc1ae91a924850a860038d2083bf064c077800703be090468c81e71a3a0a8415ac1dd19e10a862c8899b228d079e36a850d0da6144c35488290a31077e8b880ef800e077c0778d2108062e62077c00703be079c0778cf1000a325c5cc8557198d079e003826d000a077c0f981e7151200ec192832b0c8a1ad41708a730e1a29f4134c33b19a23d820f3c007000a077c01d831d06561aa428c855f03ce07f624882ab2281079e0028d21192e33c45cc8cc71a3216d402d87f50d8634a43158d2483bf001c00281ef04da020428b831d0a1a1414195851303be046403693c301d60aac04a9097008e4f8c538874712e5077e0ef8007000a07bc136803b064a1b4c19582df03fa1c2c0c98a731516079c5438a7d0cbe4dbc19d8249908a1cac7ee4193800e064a120c005192d07f6192832b05be00140f7826d0a1a1b4c28981fd0a32131c0f38aa514f62a7c33c8d9507fa360a0efc03b0e1a001c00281ef04da0c74195824100da4f0c04a82ab03be011c0c793e314e1090600281ef04da0c9419582df03fa14644e441fd8a1a1b4c2898ea5074d079e3698a8b064a0cac16f8a730a1a144c2638b0b1509077e36a85050a2619742d28494835f1ad48a0849483274fd4690418f800a325c696828d188503d600281e719262f5410b8d0481e3009409340b9800a07740eb8c8e80c301bc1978325164100c60028c92800f001400380310b22324a018c1df0076001c05c81af0fd2092466182b7000a01845e187fb0ff242743d190e708920d7c1c480f1196e2de401881850fce0a2413a833d0f0a0c0416081370d8a3652078c0050da61aec0c786a1093e446464f803101e1018600380b9035e077c3f482491986018400286d301ea1fec9e4866903f903d612080f5000e02e466185b502e242740c987ee848302e40d781df0fd2018400281f1118103d601d8007017203d40d781df0fd2092466182b9057616d436986370cc619c42ec8b6115161fe436082fd0f462ddc6d48b3f0892090419d90f306e9064e01d8007017203d40d781df0fd209246618061000a1b4c0c981fd83e22a2a0c9c5b5000a19a42ec87f910021e8c8b084490c1e07f46bd8caf16ea00c40c287e700ae064a124c03b000e02e407a8d0703be06bc0038005049202e40038cc28493016c64985af23061e8c3fc88bc83bf01840038b94831f1aec7524061835e00ec00380b901ea03a40028cc31926341c605859103a60914030818e835f001c0d781df19fa0ff468041df99fa00fc1f982db19ea343c2438aea835f02e40038005198633f464985b503a60ff41f985910baa340467a87fb090e42746858759091230fa07accfd01ea0ff412440f5800a324c66181d319fa1b540d781df01ea33e413490cd093e37541ea82a084d333f40d781df0daa1b4c15b90591a1e1abc124c3d51a0103d60028c931986074c2da86d50da612b42e28c0b00c20f5445e8d010ff21abc3d18d0f01ea460a0efc1af000a324c2c88cc303a616d43698a8916c217640f887f90f46439c0ef8f6719f1077e36a8069078e3ca424f86791baa343a0d7c0051926164466181d30b6a182c35486c10d7617646858d0f0ff61fe484e87a30eb245ac61f8c6901ee06bc9e1806d05ea049a0d7c80122c21fe43d187fb213a001464985911986074c5b98b950062112402b87e7030a07ec0c9c345049103be00285910b1a32ca05cc007007602e41ea80150daa1b5c88a85890b8e0ad467e8d0107fa14342898c0b032603bc7148cf918d213148ed419387fa001464981cd03d22e54018805722c220042ee91c10d522bdc68740b98076001c05c4191a6661e6a05cc0b9000a33f46498d07032233e422581931506077c5ca923707aa18320c9c005192616440e681e918e601745ca41919a0e16bc05c8179032203bc0e681e9172a064c67a85a10c5d064e0028c93036222f2077c07d105614342898733235a0f3a05cd171007f33f41f38cf8800f00ec01f8193008e03bc2f691b70e7e108c31582c5025a00141978517063a143419285050656144c12b8007179a2f445f28bf10ab208ec1fe8bab0d8a0b6c243848917f20acc5fa8bc50d560a345704007800a162c003823507fa156a003c1dd084e309c3ad87750e761d5c3d185af042200dc11d8777035e09a4003835908c602e22c5c0051af632bc66f81dd0b220ff41f38c270b6a363c6b2909d05b6121c3fd8dad221636a22accbe507ce2f82162c03f01de46dc01d862b0326011c09682c5065e0c9412b80e913d208f41d08c0685cf42141769148858b00146578bf119be309c8518c76825b07a43e340ef807e064c023855901de07a404a40ef825a00fc0c982e702de0cbc19280ef046e095c12a84ad13aa084c6b08cdb0b224f4a077c03f03260b9c0ee8559025a011c0b780e90b160b1421e80ef0472) (ReplayFast.packedGroup 6 0xd9c691807501c21af203ad12d00ea251214ac1ff0a2e0d241b382951afa48f4199429581960a52154c07700fa095214ac36703fe1f9c81483490a2e0a54199825f224a062415485070a2a4d7444a80e702d209548ec87f109261fd42728789172e26fa3fad1d9030e104427b47f1a3b2122420a87608fcf07fc1b383490a2e01246d082b50c560e2a3aec75d24063c8a3aec1dd03c2374a28bc3490656001415582ad06ce0e2c36b832f0daa1d7408a8491021a1ddc28b87e701ea18bc00286d70daa01840d987e983de242445947e781ce0ad403082548a2f1b5c19785170a0a182431582b508811dde002832f118e08ac31582b48ebb0cac00293488eb709ec925474386b6098c99547378c16431239ac26310611c6634a868f00991c5e2698bae8def0d748f7875312a51b0e19d92328d7b07fc12a905310a208aa35bc3390e32254a339c74d205e4b82331c53b0ded19461ae860d866a4bda2eec74d205e447481e86dc8bb3192c413459d904a1032112c2cf19dd087e10f82250665165e1f586af2452464a05bc215016d16562ba82ef04f615dc2b581c28b17203439b84428b0f1a1c5eb456980ee42522b0c443181208d22afc4f50d8d156e3858632853340d430b40a18bc602842104015802a0a622acc015269d155e00a939088fb005473d4449802a355a213c015266d042600a810887b3005495543d5802a4c3a1e7c01526210f0600a8650874f005466c43a1802a4b0216dc0151a850b1e00a8d68858b005478f42c1802a335215cc015248d0ad600a8b8a854300545ac426d802a2f7a12fc01507b1090600a891083fb005455441e7802a2bea0efc0152489070e00a8ca4836700546414193802a32320c1c015252105be00a908281df0054920409d802a447a030c0152229013600a858680530054014403fa12615d4210403b8a761a1437b400b80163a8422690068017112c2278e96801301c438b40078b62163488540018002002c00380e91732100468f4001809a002c0048001000e00ec002832f0daa0c940f7825500c2027401f8cc3180e08f466f8dd5096a158201fc6d501de302c1228d071baa12d401f40ef8daa08e41d08dd5096a15a204ec65f000e00241368001099e00ec002831d0da60cac5378a6d013a07f41568a5d0c9603ba04ec007013a002a077c0ef0aa629aa077c52f172615141849352813b4fec68c4061865e0c9412a800503de09b426786d306560b840308487198e33c42a9809d14d629bc536927f14bd027611c8c1107e63062030c325065e095400281ef04da02745368cf1198e08e4606404d800e00241368001099e00ec002832f063a0c94369832b0d721afc17082ad03de09543868cc7181a33c42a9823914de29ac52e8a5f14c20d049e3400b8012001c00281ef000e00241368001007601343698007001209b45458001099e0c94195852f0a8a1f8441d800b0cbe0b84539927f17c62a242738a8480171b4c003800904da2a2c2978001099e15143f0883b00160cbc19293930dca4bac531400b8da6001c004826d000a002c0f98a8b0002133c01d832f063a039c1158a5301ea0d142f68041009b154c54340418a5e247a005c007001209b4000803b000a0cbc36a831d065601ac0f791e9055629c40c786bf0cba167c1168a5301ca03d2004c007000a00240fb936100c226fa004c06f00c20134003800122e20c9419580410016073407780eb000a00246498d0719f233f40c18c68801300140b78d65195e2fc46bd8193001105be002816f046a31145f2416f800a145c28685050a2605bc8cd8bcd1a1a03a4601416f8b2231145f0816f1791060e2c8816f80ce31ca077c04d030501060c1847d22e201040e680e901de33c40b78d2883271fec84e8c2682df00140c987fb02de427464f8c27100d064e00288bd192d05be00287fb0ff242748738f391806309c0758bc0808301bc0e3915f244a0104197831d000a08ac28b8505088249da04ecd2d0d5634c2030c007000202748b880050a2e0c7428685050656144c01f93ef090e05bc15680eb091215640c789cf042201820c1c6d70da624ca04ed17104bd01368b8809d04be005401d800700020134002809d03ee4d840bc84cf0dae1b5418e86d306562a245458553150e14bc93f854514e61f8c0e0902f0b0e418c9a48a70813b00ec04e8005065e0c7419280eb045603a412d862b01ea275204ec23722e2001428b850d0a0a144c01f80eb0ab22204030d19b07ce08d2026c0150306000401d86bf0d72001c8b880050dae1b54192832b013a445406d804d00c20b8c9129178809b000401d800726c21afc6788005065e0c74315822d0b56097c0268a52813b060c002831d000e45c4197832504b603a49b080e704be08ac5298cf1013a06ca0c1c007000a0cbc19281f7257e005436a86d702f206e42c381b7007618ac3058007000a07dc000803b0d7e0c742d58c890e160014195831d000e0ab400086d301d603d4244818f15622ae455a8aaf156e117447840ef8b6216bc6d640018002001c00282b5192d002e3a182e3038500060779171000e090400a8591000e03bc0f381930daa1b5c0bc81df001616942c385ad0bb21fe487387fb213a144c28685cb0986191415086d31a6234748c984a100022a145ae83c10fce06e49c58af5105e20ec770400b802a)) (q (ReplayFast.packedGroup 6 0x13bc44283d706523ee41f38fb08653098c194469f8a6e138c2aa4329865221b228cc3370aa2154c28c879b06ee1c1c3c445198e9a40bc619888b1776447461785ed020202a491744c989c6132228ac351087d144e88e8505820240c2245c05910f910fe0be817702260aca122c245047a3dca19ec05910fa4bd417a887925ea0bec0f982f50b0e227c012801b024e05e41ac8fdd0f321e6c41d887110ce09d4245886d087e047444c833d056a22b219ec26304ea0d649b7833d057a32fa245c17906ae22b4245852f2065122e0bc817701d207c221fc26303f631943c5435782f205ec1b7820d8c46095a0f9c335066e23620f6cc4d10ad073e1d5850321ad056e7598e15042e3afa078c17b02fa05dc43388710c960dec685879b066640bc0ad81ed21c1016602c8365041a03c418a82f906ae058c0f940f180b20da4456858500b20da41b2857b0d3e0d5c106836701e20bdc21f8865039e19a445341cf82f23ddc0d3886c81e3161402c836906ca15ec34f835702f2073c0788fa11dce0af47b840f1803603c20e7c17700b20c54106817d05560ab42c2836906ca15ec34f835706ce05e424581cf0a0a23bc38f88b2839f05e40bb88ff116e19a47bd81cf1e81141613085188917122c1064357841a01641b2831502fa05dc46e835711760bdc15682ab0202191408986be86af0d941b388f504c20d5c0bb8f3306fe3c8a1abc36506ce23d413081d302f23de41bf8f70841b083402c836706ca0d5c433887110f221b413a81fb068a144c3c581470a09144e1a2877d0522041c282c16310990e060c082611e650d363058949047a08ec741420d869a083402c836706ca0da41ab817902ee219c43888ad10f221b41a2852f04ea07ec1c0882f0dbe1414375883f067a32e41098d108a0b184c448438190761e2c3758d11047633a21a6c38100b108360e88587113d0746453864b10e101660e8834d00b2058c0128013022e083428a85730b0a19742828513002605dc0108cbd1a2a08441098bfb1b4a307c24d4515804a004c0b181170ae6161432e8389031e21c2106c34d0ae616140e880590cba14546db870f02ee0d342b9858503a2016432e85151966342c0bc8ce3039e22cc47786d311e62364475852f20c64bd441782f110763e4446e405983a21ecc17e87e9041a0164459420d83a21fa41a687b305fa0bcc106805982f205dc67580591979083636981771172234c45d834104ea0d845bd8cbd1a2a0834109878b230d1fa61c487b383a20c74386838a8a33191408081131b3e214a1a6c48b03a205dc1a6870d05f219649d5448b85ee4bd21a6c0b9063a05f40bb834d05d6058c15682ab0e5a214a1a6c8cf0da60c742bd858502fa05dc34f834d055a0aac2458518869b22ec2c286d30af61a7c4698669071236f205cc17902ee02e464981d3198502e60bc80b883a30d340e8817b003605f41c187b2869b0d340bc81770fd10d360e8834d02f6006c0be87b38f660cca1a6c38703a20d340758177105a23f4720882d82ee085c10a8f3283db07b410b82151e5d07b671782131c7d07464168383069207b443281d110e120b60bc817b02fa05dc1998c5103e221921a6c07f069a4152413c1d71e3120660bc817711f10e9e79e8f9d0422390a1a6c17902ee20641c1890883a30e0c1a6834902f205dc1d38f111bbe07447b843a782f205dc78880250026045c0bc8181039e076c1d38dbe903321941c192f490234ac43704807a5622eea401c17b02fa0d2c9ae935506651fd600d802502511d4e770875310611fc6981905a8f130d7445646bf9b3e21622c3c58702ca213435ac10710e1161e0b2884d02d221c443e833f0ca24474456874d0e06161c3cd8fdd10f1132628e83f8851b1474278855483e7145c438884d020e00940098517022e3b2c01280130a2e045c146817b02fa1afc19984c903e61ad4328838110f91ad61ab860d070224a20f9c4c903e6218a264c3690f1107ce96c885f06ae09d42bd846d09ce13248ac8499206213fc430852f0d6a00240f946b58986131432f8119242d1326273846d0af6006c01286b503e61324004849509fe049c26344c98036009409384c883e705e40bb933d03e6214a3f3c8390e564e5a35fc5130da61434621818f0002041c35a86bf10c6348489792d90272217c5cc840709851e26381816a856b14ec977428d802600940a48517022e1e24438802500360ad4093817902ee331464a8c6b18820af41468d2f1a561ad46994789804a0ad400981490a2e045c42c92c912010ad61918179003600940be82b48a2f05f40bb865905591456477864b11b10e9e46c810710a90ca629c926c856b0b7c98d82e08563188c37f42a98d3214ec75d83a721790a560db90b084bf052c0a680290ac64a2203ac51706ce0d241c58237041607fc6d0829500ea1454194850f247a4a9c15582af056a05dc0c4825f112a44941549135172e34bc0b480cb01ce095403c84cd056211f435e8a8f14f24c9454b84590cda204463346bd9382116c4e142b1951a2a5454e845b08f901d628b8367069241540ff82b12052065c69180751b42012c0d982b488fb3bcc76281331bcd0ac603a836703fe0d246918295044e0ac42cf80e70483096c120825480eb145c81d8367207207fc1a490430456065403a847d01be46ca03ac34903fe) (q (ReplayFast.packedGroup 6 0x3374089835108a20874155404b83fe0c5c140822d20a6012c01043f989d60fe22bdc1ff0ee61c045c080e70d0619f40bc82308ae7313484c87ec8abf148c6cf8ca1020220dc84692088aaf395c2af451586d60bc493545058c0a41a2250c4a509423bc21ecc70512750f567788ef909423bd20c2c1dd03090f3e2c881dd0ba9004e00988528783004c42343a18026161a154c01305510dfe0098718858b004c2ca40bb802602ea060c0130181005600980148583004c2ab41098026042215cc01307b10a8600983d484db004c1e741df80260f020e7c0130741070e00982c48367004c160419380260ae20c1c013054105ee009826c82f3004c0ef41778026070a0b7c013036503c6009819281df004c94d40b98026060a02cc01302dd013600980ee8053004c3f9402580260132010c0130051006e10f819e8027004c05c80590041004e05c80590a0a004c00d87010f120dfc177817702f60094289816a804b009405c80590b0215ec2b9858511b223b446f88f3066a1b0c4048830803702e407881cd00b20c1c0bb802502f2375c075886702f605dc820401381e207340bb802502f2375c05c805900260c1c0759388802703c40bb802502f2375c00d80b9039a03ac28287010d821b141058515002602542c0857310ae073c317451581e205dc01281791bae0dfc0bd836b21b9009605c8059004a21f21bfc0f1039a02e402c83050a0a1c2c360837f05fd073e0e7860886ff14540b540b981e205e40bb890880b303c405c850506fe0162012c0f104ce0092432c4a11f61218e09a8ee68a0b141407848618a6e41f2010c02110f903c643280f10416009226cc4d90a5a11748d090628f131e2443e402182ca008237ec3230a1e1bf201bc099006d217e28e8bbe90b7085c11a485986b6192c82248578b0215ec314485588da138c263485387b214940b7915890a347649b9484d8c66178431a43f98e160fe2425c1f5008a07ba3e3c5a9158d0cc6023840b0f8d08261f4820883d7432c0f58330908f052c077923c906314bc926416d82da3132416c22f10334aec221405580aa08d2401c36b0daa420436b81ff04aa0184301877c8feb3b1c0998de88fd30dac19382830481157e4978e3a87830bbc1e0454f8e16157a10fc005043d141e283854e829f0fcc0a742d5863e0b523eec00512fd1f0e1a592b685630dbc15847b386ca253a397c51d11450aee02482ba886f0bbc39742c786420b1a050c43701411df618e88c6835300145c6417182e206a20a8c52302a11c7e18692dc83870dac0e143c186d60f02162c2ef05891afe9ed8f5e8527001414946a585e640aa163c32f058d161e29d87190df512c6141864284bb0da4382825c86af07fc66041ed81963bea012c86703da00921a6c34d1d4e08e47c941ed869605ec0bb822b018e05ec0bb834b045602a49ae85ed1cf22132012c86703da4d741a984b102ee08bc054935d06a6216c6178755107205ec81480cb10e2418c4938ca10c8a1d443e193030fc624642c389230026009408b87171242139c24c839f0fba24720f6c35710ce1a942f6817b02ee144c42686bf1cf22eec054883704560df41a781ed10e11afe0bb817b0a260d6c42685ed08c51a962f688670d4a02a473c80c710b51a962f6886702f605dc1158353069e216c403890286af0d5c433817902f605dc43e834b0d4a0ea21abc86702f605dc289884d067205dc981879b06ee0d5c3c446b586de0cca352c0e704551a8e1ae84628a270d4c4a14037806e31bc871450582f220640ee81d31ef101664018058896300841cb416d8e9a1f8c38b402182da213401083390f120ddc28c879b0c8a1d3428942df8a6a490a13cc6450a090746931855482fb0a74818416d8cba008642682df0d4a14e438384d1114e0ce40a3857b02f205b400d858502fa05dc01092c503a2211c436835b0a320ddc89484630c8a191c3cc879b0e9a4474080803502060acc35f831510ce1bec1078217015641f407186a30f163d6c258871d056e09e20e8c3390d6a20e40e886dc8d6b1d5435a911c8d7f05f40bb91e08d4b0b7c34fc7030a720a3214ac2ed0529145e156872d05550b7e34f85870af605e400d80250b0a05f435286a705de145c18a812905bd1a9634f85870d4a213419c88990f1222b41bb879910762f8c43c46a582f20bbc35f469f909a0ce40b6869f115a0d74352884b12aa14cc328895308c614643cc859310761bac92185df0cea19bc67046bf8fea0b92352c8ad06ba16142bd869d067205e40be81770dee146435b86450c96040448682b3062a4c7a34fc84d115a0d744a9879910761a7c8f789152016251a34fc95517c6245a106c5390419197628e84e30a721c1c2aa44d18a7249ba245c70b17a508363838bd283e741b426840f1a5ea03c4322865d05f60bd4245820d03e6176232ec0f10ae6161432e805910fa4bd407882ed0c8a0cec10685d986ee22ac3cd4519a2a20dda21fc64519410f5e26e927e867b137400e43299c123c1c0998ed4841b0d6443c40f18916219c19e88a725ea01640bc801302f6006c01083290292059444f83d70d4a1c4421f842701e2098c106886c887f0c541b6843f06010f5e45384dd274a22b428a88a702f20c04438836d0f52176432f931e865305ac42685190a3a15ec00d869f11321bdc45685390aaa) (ReplayFast.packedGroup 6 0x7c49e59088835f06bc24b44518a76203c3b4932683a7114479581d31ee9025e236863311ea171404b48f58c6a213413682b90d8d23ce0ff834b23da41a23afc14b0ebd23be319884d0c5123b66f081d71bb523ae11885a3045523967c581d51c0d04960df81250939238e42b931d1c590a4613a81070521238620183f71be1235615c88d491bf1034023841491bb01841e948db832e345a46cc2fb216522be32d88ae91af11b4261807b22dd235627386850e021b1a469c35d06b2285a396d1d10e5a4a3a429c53b10a523464bb8a06919f011c39f48c9829646aa35ac6d303fe1ad2463c231045e013c04e40a38bce028a460c9f920c6288a45fc1250246008245ec26506f50a1e14385770f5d22ee13d82e89173107c02c48b789021102459c005213504860a781211fbd22c61ae836315c500fe01f851a915f0ecc9d7464388e6190a456c01f08ea3b5a455c6231ab522a61e6840e914f028498443d98306187c1ec489789ba291a405c28100410e5623883948fdf3014311836f0e0232ec37c867d02f118661b592528b270b5c320925a8467164c11945f99076164c9b786eb0c6e16dc2ef86191016225c3f74233846617e2451c52927022286384926c8e3b1c743ec489f8a8e226e83690d091331d3481648958a5a28f2449c5352499206e1ae8359167520162c9864d8c9a206c3eb47db8daa42da3e7c35d149119ee31b867b0fb61f5a119c8050f9d05c611981708f9f08cc3e747d984661f623f7c2330fdd1f5e11987d68e3b08cc38e489186b627ba446c1b711171edc443c0e903e9221627a86d090ff0d2c1c9487d8c0a18d243dc605019e38c243cc40d0b9233ca36cd02f0c8a1b62372c605019e3632308c6110dca16f422a4873819e3bea218c0a9073e10c2436cad708d62d8a434c4dd16d512ae255911c90cf182c47847ed89ee4dc23dfc70d10411e4e3118dab166d1a0e34186dc8ee309ec5f446b389ba1aca025c1790095145e1a7818904f6145a3a1c61324991c961ae83371dc2098c81346b38e4a418a2afc27b05d64cea27ed0d120da239a124c33b04923e4221fc74b105e22745dd4395821606621c9c70d25e50c263a587e1105e30bc80f85468467157c3a187710e86157c11984dd115108ce1c98309115e08cc21f887f067243bc35943938466157c0a3839507261cac449852d09f910fe21f87430abe1dc426e87be8e87157c11983950726051c3f68f44887f22bc184c55f0a5e08cc1ca8393250e1f8c0a38f45099e137426d8309126a2534473850312810c262af8233072a0e4c0a3852f1e8a136c4338755189a10fc44382330abe219c3aa830902aa02a40a981010e8614bc1ca8393250e1f8c2a381471e8a133c3c98837258e21b4434901f120921b6119855f10ce1d54184815506c214bc1ca8393250e1f8c2a381470f2620dc80f8912887f0e541c9855f04664a1c41f852f0dd2197c0a38793106e10fc43648718dd621be305863290db157c11983950726051c2978f450e86133c38686c68e871d0c2af48698cb219aa433c2330abe051c1ca83930a5e13f22a1c45d0a85217615c86c890af1a2433f802490ab0bac03a48538d320ac2427c64504d1211e299924c8b0f0d4c46d42338466161c45048438406080476b47e78fce4c52418c6cf054218d23f9c7010075161e2c3884e8ee3134c44d45878ee21fcc2c347c986761f247b04827a19e185a3f9c4dd099e134c45788a90e02226c342803b0c2a1b1c30d82b88fdb14b444947bf84ba22a23b8c1630e8721fc38cc52f06ba0cec381d24d101231fa35bc5ed0731161e2c3884e8b7714b42dd45878abe058c43f833b112614b42c346b38d0a14ec158886e8cbb43441318d4a8c2b187c01d41f383e6418a2c3c395072629941878f448b03199c359455f84662282298c1a7058508ce11987028957040433543f9883a0092119c55f0466221a13cd02f0e9a447413c8ca08467224c1ca839307f205944278147067208cc45784d10cba1d0c44d83770a6249a2119c2330d521adc25543f989be08ca1c8c53710a908ce45484f10a3a16044578233111a18540b2855f0722213c278814707f2226c38586512012161c439917120ea1dc443d82ef05c90fe628f83f88c2b157c28e888709aa0fe444d459587a242542b5800d076d10be1db872e871f1c1c1e890750e3108ce1c785390e0e08cc8c6438f915e157c44387ed105e1d2c1c7845902ca0cec80f8c2f10b90e3e2ca87ed0f7e1d2c1c78393085e10c42f680a902ca18541ca83930f26210c427889318661944770886910e639b443747ed872a0e4c449853502ca1f3430ac147109d08ce30a8233115d1d0e1ad886e8467059442784f10a72154c936855f10de0d6c894846308560ce4211838f115221bc962835b0e8644a423185191fb23fcc4398869015217b432282330ec212248f04789a59a118a38cc61f12ad185626784f109c612ae45484ab1135161e1ca83930a663fdc5f1455f8abe14e4383885e8abf224c45785350e060e541c98165109e051c2c344ab86ba0e541c885330cce12ac8f745038756157c3228cb10a0617b430a90d68d6f0d7419d86b704f21462381c16910fd1a0e32286df0bda32c22cac5351125161e93489528b0b044c81845818a721c0c2aa44eb8692445a004c5c9001111460ee8826843b)))) (q (q (ReplayFast.packedGroup 6 0x20ec77087e30e9a253c2cc49c38b8e18ca262c3891f3109160698245098a270c3f189c10a91270e4ab89c189b627a24dfc87f1399255e0b1874d12ba30cc4a089cd12030d2417c8898898b034c12284c504ba24044a1c4db146124061b190c50c26221626d8a288b3327fc6268968898b15243f180d3048a097438684c50692208417c831f02c616645f489708b3315243f0883b110a1f8a262c16304ba166449d4245929a091406985490fc61d344a184c512fa058c4ae897f186630bc4fa89cd015214ec65189bf0eed13164a185490fc640bc12280d312ae13141a489010a760da465191330df61ddc17b91c9133626fc86889b713aa17444ef49bf8c0633ea4cdc0e7124124062a487e3205e285c52790d113c224040b18970920340bc3a68bbb223a30bc6509303020617b42f785f3006a10b405686470ec206240b889011f0113164ab85490fc640bc262853b1946058c4a5c77712ea43444a549758c0618d2262c5490fc640bc2624943848a034c39e897d0e7a1ea42a487e3205e1f8441d84c51dc2250a122c94d048a034c384897513ea25fe4f2854113e525f62a487e3205e23d24bac0d302c6034c1228957074225ce1a485490fc61d343848971126a0e2444c43a18a921f8c81787090742418c50349578a921f8441d8ee112ab283c2a08a40848b09144a6c4dd09b628ba122c0d302c609124a1c9ff20c62902122c2450a921f8c3a687e11076034c384894d06920bac4a1894f85d60d24442494d8a921f8c8178709098a16662a487e110763b842cc4945868e25122ccc9ff0b3225a24a5c95b139e252c4ef4943926a22644b848858e9a3b844a1889912d10916069816301a60e242a487e3205e034c4ae88f506921dc211dc885048a3a1c11d8e7e8bd717ac21049498b8e357a4a3cca10dba25161a0895e928727646198968928325742cc89e2927725c42cc8a06926f045401041cb8396130a39bc3630e6e18ca49ac9e1186625c248dc4dd13e5240e27290148bd717ac19948db8a5a239a459d0111f6608f474d48859f6e3e2411c8e9c831700340c5401b8b46006a3aec3890eb91dde38489028aeb180c46d4291867e0a42152c2a511650f662ba83d88deb1c2c44241858b22061210ec327043913ae1b284ea8ce7170c37a433183d20cc2112c1e904490a561b58294858b0dac1624519868e19ca192c3250eed0c8e19c851884bf0c8c12f426f880209ba19eca3912ce0cf451d487586b627aa413c35b13e51d0e1ad835d13e9034e4138a33104e034c3a1845d144d209e069845f0e86116c514474390ea28cc4138875126a14b44f5891b06761d0a49ac52d147227ac1ad88e8923721d401d8a3a90eb246c41380d309da116c4f6835b067624d4521852f10ea25a48ba89ff101320243f349358d0a1c0436387a90c8a09a4507491b81a6246c4134925a59a4c5248dc45b13da29041ad865d0676276463f837708561e6c894902f12d2418c0638cdd13fd238e19b88d589ba2992463c33914c921d6894842b08c5209e0698a1b08b6287233dc4dd218514a62f785f30cf5034e0698529104e4e9c4fa482793ce14a6413835b10ea14a49b286130a5e151c3f5872b272e27fc8ba852f0a8e1fac395895312d114a6413887501a614a23e4c97d1306264c4c78f6103120bec13d834f1ac514a61ad8a3b0cba278491c8149018e0d4c8ba8a0708da139c29293970fce05843d085ed0202042c3cb8231045e1f24463854706421914294849311ae16a434688e28c2b1f8441d861490eb209c9d3882701a60d6c48d8a4e904f034c93d85470fc220ec51286159dc228722d5c7eb0e5643ba069c0d30b5627ac1ad833b123228e43808a330f5214b44928a0c8b57034c30a85ab0e0227b43d4852d11ce209c4f245ab867614ec4f984dd123215241ac87e10fc627943e2902f0f523cec34c88f521a21b74305861f0c3618ac4f6846d04f62734322852d0836190c22a80250772065c2d584c30912408230ac0d310ea00ee380803b0c2a186c46a487586b60cec48c88750e52151a499c0930829249e10082030841034e29d89270f523cec34c80d288af03b40a1c0c702d5034e30589290a8e1f943a487e3205e1f843e2853b0a7e286c50e889f0836115c4e9845501a60ee438088c114460d3c26e816b018e03b40408cb50285249e49485470fc6286c44f89d30fe6187c30d88d5124d1fce3f98927a05e2304493873112c5249e1a79303124e2262497c963125b31344fc49298a5a2872493c189060924965c78616924726d456f846b16cd248674f8f8b04723ee248fc34f11312476569846b1359246e19d891989ba4cba48bc7eb0e5624561ad933e8fb30cdc7ee478f8f1e1f6239ac3370e69197619d865c922713742a0c52f0a81195e32b936c90132024926465798fa195c012404b83fe012a488c4e522dd22668178898921b0114021888920f122668ea8898920b1d845fe822c9207186c1434901a41a18b21a6c34d129123964728fb887432cbc2cc89b4850f0da41d0404b837e012c23d8332831700440c58286899b01cc843404b850607040254293852608aa0a1c4cd0a020584080814291ff14ec79d48fd846218bc10193de91f3182c88648f780da01c48e748f593c6418c4f944c5940e418c527447388e623d20e5c1cb098923d634984b0901f) (q (ReplayFast.packedGroup 6 0x34c2c4838d146611742288a2681a70e3406980970a8228ea069c38d01a6247651c83d71419034e297891d01a6151426e8a38923b14bc13b458982c6162404b838d030e150451d852f0a8e244e3f1874d1207240c4b3458982c60e3404b85411476162451c89131419162629785470fc640bc3a6858901a7034c3f14589920616244d24903989a27f213bc9fd04ee28e2376c60b0c3a1bb415c931291e311a43e648eb812603b2455c7e311b51fce297835d11a904460888a5112e51ade4ef9063139d117e1b5911687331884319438d92ae025c1cc845f0fe60e3429d88ab05621a3c34a897d0d6e116c507932d13b11ade2a4854709ba1ca21c6c8d3071a116c5218bcf09ba290452c86b718fd238e1a981ff018e23aa289c1ff0a251fce22f839912ae025c3f987eb0e56238c22d8617141d238e45582450fd61cac4718617113e2742471c7e3205e25fa3f9c7eb0e561f8c81787f30a760ac4347869512fa247430b88d193a216ec50747f38fe6116c5078a411486240c93f47f38fc640bc3f9824511a624744d688e311e11fce3f5872b11a64e5c0638cdd11a119ee15a88d7115a049a22fc7f30cf6117c04b88ab129d1fce33d845f12ae025c3f1902f21a2274c1a980c720a617b436f834122ea27e233dc09708be0e6433d8a2309ba24a42a2467b9412288c3f0883b051628943f1902f0c461fcc52a439992ae025c1cc867b14ae214c066838d08b6290c1ae8a5993b217dc8ba87e713fd295e1cc809710a6295c22d8a4312062f3a52bc5490a8e14bc4aa49ad9f1a4e944f0467b94b20e644ab845f012e033452b89d3099e136c50c89ad08da14948ba89bd0cf628744fc845b273929661cc845f1446137452bc09710a649ec2a2439987321fac39587e3205e255c04b8853019a25dc1d049bf86ba293a10fc8e913bd03361b5814906a607fc063851320a60904066821e8733255c22f80970fc640bc4df81c386d6052486889d306a607fc1cc81c30a261f6c0bc8bb717ed26fe3f1902f137e295686889d294a70444528c10b1393037c0708020937f0dac0a481ff0732144c10f827b118126b617a898b836e024c0fa40cd819a202e06f80e11015012e002804a93074344560497f873217b498a424186d605241a981ff018e0e643ed88eb048125f60bc839892e70dac12c9283037e01624abc45f24711576177855c92971f8c3f5894b0e56234c99f494fa4f6239c50e494b8e9a258c73a892e923b43447c6491b92d211ac4ec445f82c6117a478c9df0e5249ca450c74d10e3313461989ce86130d1c184486f989a2c3222fc45f012e0974438886f12e2256c297889f08b625a2437c70d10fe25c44b4896108b621bc4784871830e0974235873713c2273c2978c4d0e9a1f8c47389d88e6f1c341a5887f108220fc3f18689848a239c5218a0f06c221c222fc09708be150629d88a088bf025c39b84dd08be13742a086890a5e23e62a287e3205e1d46868895a8a8311ac96289cf069227842a089d90a5e09ec175933b11cd117e1a5845f0fc640bc420906312e2257c93f807505d6258239bc0970e6e248c3a8891c88bf15142a4852f08bd1db64b492c513fd1d46297845b113e277a39bc72906961cdc4738a408e6f1f8c420896e8db3098467b454193b2277c7c689d108b61502344c9af0b76260a10dc3450bee30cc059874b0ea24aa43c5876d0435114627684508cf7203470584948b13418c4c544518d1a114213bcc0112cd091e9668bba81a70d240b182eb04f602be5f48966812f025c4f580d3012e19ec36c867b0d1207ec1a280d3012e28cc2968a3b0a760da40b1870917661ddc39b86fb0c16162432f8a3912ce283426e814706be151492c87e10fc6191c3b7878b0e9a40bc13b93870dbe02ac05785f1042a05c41234689812e1a244f546d984ba28ea344c67b01a6025c51d89d70a761c245288bb28cf70d8c29786e301a6025c33d870d11f213b4319863511de182c2f686890dd61b1c36c883e91f30d8c5198a270c261174862467b86c628cc51c86130cf51146179893c812f034c228809708b611ac0b1896890cf20ec438445188a2025c22d89ec88a3025c069845110ce116c12e8a4290cf0d8c069809708a2058c29780d30e1a025c22d89690e7223e431947378e121ea2228c45108b62762228c45102c61cdc433845f88b6117c4b48a43145214ec5d992c50eee15d44ff486788b626b439c87e30e521512228c16308a21cde22d890288a314bc22d85450fc61ce429785450fc640bc3f0883b135a0a2c8318961129e257a1d0d0d113c10e362a382458a5a14bc521409781a6025c122838d04ba27d21c6c91b048a15243f1902f13ea23d4868853b02c62ecc3bb89cd12ba065c98142458a5e151c3f1902f048a246c868870d137e18cc43389e4848b14bc2a387e312ae25f44bf834905d609ec0b18be912b9025e069824507420974276870d0c6a1cdc2f6816312e239e40598bbb13c220dc04b879707190e8606982450742252c4b984cf12aa11b429d83690e122ecc3bb8451075e2484074841692e70d944aa853b0e1227224aac4dd149d252e1b190c50c26240e26e8a408743034c0b180d3048a25541d0897312050e862a487e3205e0e84319894b127529464ba877693931a6437d49558a921f8441d80d31dc225540b185490fc2) (ReplayFast.packedGroup 6 0x15143f1870925ca40bc3a689450dbe07cc4af83a102a910c64b78c4d14090e8698180a907374aec38942c5839e22542a288e710d22d0c154c34b0735073e3f1874d039d078e4ca8c4d1621064629281610862126a058c1e3055202c404b8191058a292429584d30a8a1fac395833793c21f6450b42c58e62234c162852b09a6299419a8a06858b2ca49c082c48323078c15480b1012e11440c883a115b24e0419b87cf11aa2fbc5b84191812e02c415481e308a206441d0c52b09a615143f1902f074106462288ad916521f3c0c8939688a3114429584d30a8a1fac3958549037603344fa88bd1395152606684510a56134c2a287eb0e56281c2a3c743272d114606393810f9e0b1466e8b288377031c1768189208622241008109011206ec91f42c5a72e1e843cb88e716d9078e15480b1012e078c162852b09a615143f1874d055224d2162c2c51365078e2a3845103c614ac2698971067215143f1834f14ca21049c645418b5615120f1c451069e26cc40d8b3b06723f74894879b015240bc36f81e30bda414c58241e386723f743cd874d204a04043d087970f3e1dac81782690e721b7c32289190a9217b45b88139170e4084550817f04ca078a228c4510a56134c2a287e30e9a15041ac886f1325114640d84508a8f151c52489710a56134c2a287e30aba0d3c42089f48abb0adc2a287eb0e5622f41ad87e3205e0a2410588c70f9223a44da45478a8e14ac26985450fc6157422d8739135d1576269893a8a8f2ca44d98c4d0e9a1f8c46d8b6c8a8315143f5872b272e43b44c74451965218344d942a98162114415445298e361f5a154c2a90162025c29789770f361e84817879711ce070a154c2a90162025c228852f0a5225dc3cc879b0f421e5c473835d0a5e40bc63f85f91ec114a61ae852f12ee1e643cd87a110761e5c9b786eb179e151c3058731099e197c05a85290a821ce446c89788a830d7413288c30d85079e30b8b3903ce29da294c73913610aa605880970552114626993a485530aa422d8b2306ba14bc19a880885530d7429793350a8e4d942db87e30fd640bc39592f912160cec47486170dbe14a436e42a5913e27320e7c96b189a28020e1d0d115a102c604b80b1039e0aa40b18b4d08a2134c2a287e10fc620ec8178163054a260c0b18be303862822152c163054911460b18a1e855302c404b8163169a289450f84d30a8a18544f341cf812e02c40e78163169a2d2c2a28a1f0552025c5a583098a8a1f8c8178a5485531f8441d82a5819a4e0a0e7c097039e2d345a585450fc220ec5128a1f13ce436451141cf82c602c604b81cf01620a944b1809706110a9615282a908a21c5c3f1874d269911462358abc8553287c38b87e30552252a152c1870e6e0a9421f8716854b4e043868187054a10fc2a38739107e1a2221fc8a10fc50a969c082a511ce11ac56842cb88b61662058c1cf012e02c44b1897127020b2c4b584d311f10b2e4b584d312de49fc4b0885503e6257a058c1cf0a7e05ac165871701621f8c817843f074102c638b87e30e9a30cc3f0883b17c610fc4e880b110e1026e1a4809a887f0d2c42042cb812e292404b9381059621b426e85450fc61d3415a42cb8596291c26e927f14210b2e1a5938110aa0b2c473876d16d50b2e42087e2839f025c0e782cb12c60c269c0896b09a615143f087e3107640bc4b88be312c2434443f895a8597025c0e793810596292438b87e30e9a40bc62683a1144a240450342cb85961c5c3f087e310761d345f18c4d18660aa44fb89d112022822154c74d18660c244e982a9125d0c26386887f0e7a21c2165c2cb143e1c3450889ef06120d7c43342cb8a7e0a942a38545099e05ac38682f30e7220fc367865f0dd20d8c4f742a58fc61d346268c33054a2af458882a985de247a152c87f13b5073e04b81cf054a4e044b784dd0a8a1f8441d897124fe261486c8990854b025c0e782a90d4204ac9c082a5149e137460085450fc6292450b8a07144a0474336834f11320e2478642a5854a137493f85450fc220ec50890d913c90a9652387170fc220ec5f18a14839f025c0e782a905490b162358ad885534e04154892309ba15143f1874d12690aa615484dd0a8a1f843f1883b0e9a30cc15a90d913990ad661989da855321b438b87e30e9a30cc4ef41cf812e073c152c97112d625740efc96f09ae199c9c941cf812e4e040e78a4f12aa289460085450696281c0ef87e2839f073c2a28717112d073e3f087e310761d348178c4d054a0aa486c89e7039e23d2154ca1f039e2802152ca23039e28120efc2eb1131073e175891e824b27cc3098a4081a71e6421f91a2812f1504228809701a6356c31281250d0a14ec36981490a4a139c33d41258d0a356c29d846d0a4a139c15a81cf0986235c2498565075e1b3416582a881a70e3451d871901a5043e346836b02920d4417782c504f631f42ae8125234a009409181df230a043c01082ad040a0a922c4c205063214940b0897301c201622a0c38d01a6150404b891d14761bb431185888ddb0d6450645898c5e17b463f454181a60e3404b8853067628ec3f9838d1471034e069838d14350cf619e8a1a88a348e4069c163012e15041c68a3b012e034c2c4870d08a2061c1c68a3308ba14bc4818a27141a1d2c276863307320d8441d86ec88a3))) (q (ReplayFast.packedGroup 6 0x129e06586051059116e38486231735115634b869108a302e41de443f8e0210de3118632851f09d41af828e88634954316441b9e461d143bd8dd887f308d492a8560877f17b46d343bd888642d41d983f887630ec406cc3fd11c101ce03990ad01b10ed69a083eb1bed0ec66f98e00874301441db421f93ba087c50140e3801e038a1cdc08f0116008213bc27712562dba19ec5c300490c3e00681168613037c94142cb934626ac22c899c858b099c1318a6a843b030410e42a99812110a152c7270dd107660ec802484ef135426b8b5e843f06044e3421d888611141da841f004108660fd8735159a08620bad1d305d105ce0b981750f15079e0958eec83b30dac0db82f501e24bf20e7c51d092d06ce1a385dc83271c1c5eb81930c6906860d98bd6820b04141e8417184f60aca082c5690209046e9ad811b0c7104162e2917104b1038e00680e28177192c19140af82e2313204ec1a1017602bc04e87170fd61cac50d8617141902ee08280bb1196026a082c0af013a025c08281cf146904160b18104839f14ac51c8a1b06761bb446a4105812e02740578a350e2e1f943a487e3205e1d343f087d10f06134c29581cf141a259c51c8347223a1b7433681050c920b0c25781410b8201a41f781d9221d02ee0f380af012e027451a89fd02c6286c37680ba839f047450640bb89a614ac19a8a64815f09dc0e780af0292026c1a89231013a025c6a78a35143628e419d821f0c463374073825924f206fc10e80bb059e09f20e7c09b013a025c13b8a3509a614ac0e786870e022e044fe89eb14360d042a0427782c602ba0e7c1cf13f9095e1de83bf0e3902be0579238843f14ac50d887511a902be04b809d146a079c175827b06921c5c05787e283cf025c04e8a3512261c5a0f1c4d306c219e45c9409b813a28ec04d835d0a5e027404b8a3503ab134c533409b813602740b18a1a839f07cc51c409b8136027404b833b039e26844d3852b09a60d7453241cf946a28ec269801c83870d8c9c987950cde19d4294409b8342027404d871712ce1f843f1883b0e9a240c50d8a3b069206ec5f18a0c83770bbc3b8409b8342027419e809b123a28ea04dc09d012e4e0413b89670e7a09ec38b87e30a7e026c38841a1812e027451a418b891a15c44a4843682e3041c8cc410982120582097c2b9016313cc36340ad8cb24b6a04ec09701620274056812f02e21e6c3d0902f0f2e236c38b81c282e305c429584d30e2e1f8c81787010676185c86888d113b21a1c22d8b8121de0a920b8c8950c2e05c43c9862308b636ac44f8aba82e30cec4488376825f02b404e80b1012e1c0409781e30f3504be0b88701122a27bc29584d305521512056c097015a04bc29584d31136151209fc0e70b1104be44a812f09ba16ec51e412f89fa2daa056c0ad03aa027404b8fbd13b614ac2a287e30f8240bc35b821f13b20d441878f610836116c3228791022604ba056c0ad013a0754058809709a614ac2a287e3205e0d4c0a486d3039e04fc39888f4815b075404e80b1012e22540c587a10f2e02b20c5c89506a6052436981bb03ce04fe0ff836f0a26238c066813f0d6a188c8fd82570ee6062c0d0863d0b2606e406f802108ee25f20f3c89111d22c0a0ddc35b117a4e5c1628b270376079a162c35b112a23a20ddca9f03762c9a15ac61f00490aa63f181e3a05e24920eac8cd0139073e29584d30323245c2a241718e02188c3f78dab1a6d02760b8809d012e075450f4171832202740b881630162025c38484d3102a04ac48d845b1e0a04744684171813a025c0b1889502e2239c3f1874d056a25aa0c8c1cf013a06440b181d58a56134c18441cf8322058c04b8a1e8323027404b81910a56134c2a287e3205e10fc3a8419585e61a943438dab0b8e186c42e41918322236c0b84191887e25aa0b8cad108d626a2056c8db10d2151204ec0ad0e620272097c4690321027609780ad013a48e209fc6d306de36840ff834f0ee647ec06f83c1009a4b3c224409d82c602c404b8171027e134c29585450fca1d240588369069e1c2489982f7038a065408e809c832b025c09584d31dda3b940a081d50d7a3c1204ec9e5012e04ac269852b0a8a1f8c817834f12c2283c4dd845b17764c0c4cd85ed032e065413e82310e2602741db808b11c904fe058809702e202c404b8369069e1c2489982f7038a28444f78a3d138a116c0d38f8a815b04bc04b80ad027e287c063852b09a615143f2874906a614940b081011af2282209fc3a1027d02b605680b1012e05c60ff834b06d21b4c31187090e821bf437c857b0b261ad2056c163025e025c05881cf09a614ac2a287e30e9a1664269852b0a8a1f943a4845b12821c243f1902f0e9a1f843c18369128a251c36f85ed0bde17cc0568431076207144cd839b045d02b60f9864713ee257c08e866d2602041461782c3020602b40b841cf82c622540e788e7147904be0978731247204bc40a80b0827f078c3a688ab168504be05880970552058c50f8353018e0b14343852b09a615143f287490fc21f146d587010c1604bc0b08101027e287420d845b08aa12a42538db90f990b1629584d30a8a1f8c81788c0855302c404b82c507420aa416543a18a56134c2a287e30e9a24ba165c52b09a615143f1874d059614ac26985450fc61d34218834b0a56) (q (ReplayFast.packedGroup 6 0x40bc36f85ed088a107471893c103e60cdc0b18a2309a614ac2a287eb0e5607cc0ea9397142a209c1d986230029129e19b834109a614ac2a287e3205e1b7c2f684af24710e363808634866f0d0414484d3013a14ac0f985450fc61fac817872b0dbe17b430a80c902c6129c527854706ae0cdc5608529071a155a19bc35705120dec19b89e104ce15862fa89ca8a8f134c29585450fd61cac2a38a24894f134c29585450fd61cac30a83410fc640bc36f85ed013a058c06481f30512078c97c8a0914462874253852913a6286422e85578aae158230ac34109a614ac2a287e3205e1b7c2f681f302da18544b786178e1a18d230ac16d12e2134c29585450fd61cac0b692f912c518461cd81ac8beb0d5c0db82f503de164c60493c08b6f1b1479944a7819218142538e6317e60d4c17a8489092210dc366435f91622bc41af8b308b334e5c81a906283db18140f681df019639b210cc263043113160e68598843b148c10e41df894e111a061c0c303bd0f662b583d8813f0a2404f4437a0a623f220cc14b11590c9618e832487f3155c11a427184e238f410a8e2a84e33da41388fba87af23c40d9438d967e11745a342e986da0ba21a1c18107f10a9e3998412852f188c3808630852711e421c428b854e0a5a03ac53f0512027c145809d09560d3c0ff836700ea032c91e8292851702743c6828a862714b43078853141d0a2e91c81630512027c0c3828b09a613744a6896f0e5a291a145c289013e0d240c3828b04f6205417580bf0686228c2a2838d0fc21f8c41d902f17d225bc4ad897127161f7c322860b0cd64a8c913831286870a2404f80bf05d6205413d8349048a15143f1902f17d2256c9c586450cd64a8c08688bf0c290a2e144809f05160c2e384843685170a2404f81870a7e0a2c45185450fc60e34121830b12c20f5c4b8428b8512027c0c382450a8a1f843f1883b0f8a40bc1458a15149e277c452896f06c24e2c5dd90c3172617d42f885b706850a2e817874d048a0a2c4b889e11776328432284c4851740bc3a6849f051625844e88877141e1cb488e8c2f177632845058103015217b42fa85f10c8e117485a8419250e18443c74615a49600822b1c0e10ac502fe10280df083e02fc053460f8a5622522fcc1b523f1049628584ff018a049222fc27b08be001415645ab89e646ea08dd35b07ee046a2bfc3ab0819156695185588af7405478284a3200515c628092228abf3ee494b8e8a8abb0e642b84543808a41da12dc20704b50c867df88651f890c4e086802083bf07fc1a792ce82833a8c804844d202904960768047088103ce2b7856b0d4d027e2d581bb024a027c079870d0e7903ce04e85ab0376049404f82f909a60d2424f812b02821c3419081df062625844e880f3142d0c4e38b87970fc60d7c0f1811d13c225c464381fb068a2fa4139831283bf1c3417c83490ece36220a0c8cb013f02741a4814104f60bac04f8cad0a86077a04fc14105d609ec1a48815013e077e38b87e317d2077c4b8409f85d60d240a48cdd0226399c00284eb1c3e027c31745438c0a12be38486348283127c095809d09a614ac29f855f0e2e1f843f187e50f061f448178749048625840a0896e861728540f18a4e8283150c1af811d0cda1f4c9808141095e0c2c01792d50dbd150e08e909089fb2fbc0b544ab8e6205aa0a9c3510ec5049609285ab02a612ac9c08163013a0e34190c3210f7d12ae0b188cb112a0e364b5838d0139054e0dd85ab024a157c4b5809d13b60d240a9938114920d8c1c682f90e1a19641c5831f17d220fc7ab86c8871b14fc2ae824321e1054e1b487090b7620544e281c50db22842092c12508460e32092c5ab03760494386809704ba0be41a4816310420c7c2bd81530956133c32c86d0895714bc2a2857f0fc6184c5f4896882a7025c4b88943146213f43a687e3048a150c52141258b5606ec04b81630be6054c527896f0e5a2534092857e82a717cc0b184dd012e09142a287e10fc620ec25585f906c64e4c2bf8ee10cca1984307815312d117e64f089710c0a1bc443e44ab848a15143f1902f0e9a1f8441d834527161b7c32284c524fe3b844b484ab141d131604b8a4312e2474444e8a3108ba13147dc45f3812e1c2429d8ca30bdf15043bb45bb869216ea28cc76903950c861908315217113f627e911c868719c432641bb93c60d0c2d5809d069214644fa852f02c6257429181bb0bbb1c5c2ee85448a331c3417c825d1a9e27bc4f2812b1ae906ee3f181bb0a3227bc0f189e48bbb270439689ee8abf1e3404e43438b5627cc0b1834312ba13741a489f50a5e0f5c2a2855f13c90d0e0b1895d0e12137404e853f13da14b42a285230fc61d348178243223a328492f846d020219141a187768b770bdc89945ab813a1e3491c45778aee4af22ccc9090e8a37622c9c1ef10960b622bdc4ed10610d0e1d9849a8487148c3a6902f223a30bc650857b177508ce26d8958838740bc29441538a5e15143f1902f2186051c1a380410dba090c11940f386c607ec1a18147175e430c9c980410fc21f8c3f5860f0cf217d43c5874d0486070c07981528af702a408086450bda11146c687ec89fb040427e4571817218d22aec4cf0a064d122a4c4db16ad150630086348a5313cc34145138d024b4a27ec65923690756295835903a9) (ReplayFast.packedGroup 6 0x4c233446580261192270c01309c114a60098ad48a0b004c52244f380262d22272c01314591376009896c89b7004c51b44d98026284a269c013140512c60098a4a88bb004c5a0444780262ada1d8c013163d0e9e0098b128737004c595439580262cb21c0c01313b90d0e0098abe866f004c56d43138026296a137c013138d09760098a7e848b004c4cb42338026263210fc01312f507160098a8e8387004c54341ad80262d120d5c01315dd06660098a3e832b004c592419180262d3a0c6c013149905de0098b0682a3004c56e40f9a58a194452740d98c06063206ac5ed0c0601fc02540cb8d2a189a05ac6d50dae009204fc315107902761d38213042a388a04dc0330b1e09ba04bc3b101b210049b140758026087a020c013144100763468ede802b493c374401380ea027c04e81ad002a025c0098347016a14bc00e872d13fe273c4fd84db08ba151402093a90fc617b4322874d02a2026c617401d803a004c50040b58026065204dcc0910b5025e009809712bd0056065850480270054267809d0136140c00984db189a19443aa8839177617b450c86171299004e04e809b002a133c28180131285026e00a809709b6259400a809d013e134c05a8341017e133c04b83ab0d061844206883908e21cac0cc93af01f21954327816f0aba0354317870d0bf602e40bb83cb01364bb44ca40b5812e13744b7409b812e004c4c9899904ea223c19a84d309b61e6c4d981ab133d00560c8852f013606440e180b504660d840e280148467025c4b041c5a186182c1a080410bda24e20e1c1910a5e026c0c880b5002a0bcc2978097068215143f1902f0dba191400e870d0d9625aa00ac097002a25ba05ac191012e02d20d6c097247102d605a8962832306440098c4d0e9a1f8c2a2852d1485064604b801312e1026e4628544812f01d404b809b03224e9404b8075032b004c503419182c6025c03a89f88137004c04d84dd09b628140d689fa812f065419a8013048a025c1ae8702812f027c009809b048a00740648357032a0cd403a89e11492025c52189431462299426c845d11a6293c0c88560832b058c0ca41bb87123cca0d5c77f251e4c2c8e841958026026c0ca84db035606b450c4195813e004c04d83570682065400a8075008217b4064801d278230245118a1f13a6139c13841ab8026026c26e84db1696025c59e419582c6004c512404b83fe0dac3ed816f03fe0dac3ed905f0382012c0bc822c832307341a1416d89e61b3205ac3350b05027e009809d013e06ec4fa852f016a2574626874d0fc6177205ac013013e27d4297809d02c6279c3a1801d13de025c4e08a66813f027c04e816d016a06444af801d14021cb40e24191813e02d44a2816d0a5e027400a801d032a25a40c88613249a070a0cac0150a5e31343a5874d0eaa20ec3f188391dc215140ca85291109064600e809d02da005405a801312d225bc4b582330e1a06ac4b240b582da027c04e8163032227e405a8a05035a07164fd823313fd064604e80c902c605b41b1852f068200540e181910fce136c92685ed0c26363451441c3943a288c7708233107e070c50c416d813e02740098a07048a07144b8816d189a29243a6872d0fc6250c2a241c58026091404f8a07013a058c51285470322292404b89428357139c1d5927d11dd025e06481c4802b14bc359401380ea004c00e8097087e00545008a0513fe214c26e852d13ee0d645334097803a004c50080970076281204bc013037600541ad88e90a5a27fa00ac013012e27e2009c1ab013a0c4c12e8015087e004c0d6860f1122299c26d8a2a8627097404e831300271a1429d81490da611b47e084e70986107420f88d7002601642e293430ec50c4e04b8015143d09a621d907e838b435c20f81c484bb09741348313066e0d64413885314290cde04e834106ee1e6c81786dd0e52191453391d112990c4e04b8a2284d3097400e8a4684bb137483188370f2e1514296864b012e28742cc826906b60c4c4f641c5a51e13941d58395073622a402c41ab812e48e20cac72916d615143968548812f058c258825d00ea1c241b4809d003a065421f887d0356111c0e28097066e26244c0838112f10cde4e283371556207c57444b180ea12c404bc709003a025c50044b1803a17cc4b592c5148d12be27983ab10f224f2094c06d0251025e92f85ef012d129e0748002871b002c2cd4337938a276c0c082611e1e069c5084247862e4e120bdc17b0c6906ae17e86350c66164c2e381aa83e73b6c0eb8ed8835706ac2c9930d0346003484441e3875e33ca0eac61f0c6506b606481ad075613cc86b857f00e222e4909401d802a01d40f1816313f202740f1852701920054269852b0a8a1f8c817801d00ea07547b0931513ee19142f6836d278238c422283b30a22107422a84b1056a1bfa0f1c01509a614ac2a287e3205e007403a81f30e02091c4af401d802a01d400e816313f2134c03a833b0b06281a00ec01500ea07cc00e8a07002a134c29585450fc640bc3a68075013a078c4fc895f128a27dc3868c2f19422eec43f86450bda273c0a8889d042e3024799401d89a601d4503801d12bd07ce00a84d30a5615143f18075013a127c29f824312bd0056269852b06820cdc2a287e3205e1b7c2f6838d013a129c29380c90682134c29585450fc6))))) (q (q (q (ReplayFast.packedGroup 6 0xdbc6d0814b003e14ec0b6816b02a6109c076820702ba10620b6c53b0da603b40b280d10876147c24a40fb8a760b3c1b482f719fe032c71440dda2ca05b429d82cf06d233fc369807907120e0c93386fb049a189407d837f0666455406e416d859e0c0416780790e0205b40f28633087e203a0b6c079214a204c9cf925682b7039c66e4151833214b4770818c823719a41b0827510761e0c6d1878b0dce0afc29681f924c9045630181970cb6408207ac6370bbe19dc40240d580ee4642062c33b068a0d0a052c0a5074e0ce411940a5866a0cfc1224061814a0cca02ad0670521010e1da862708020f9c6fc4015823a283a002c16900c2134c00a80050d1a1a2c1c98319002241f4179887f02c6151c02a806109ba0e0413780750332141495c810706220c34021821b1e6e136c1dd84af09c9005603084d3002a418c25840158682058c18580050cbe20bc41a883b0f02063425884dd0332192c08385350029015617880d5018a015206ac2f1036e0d9c1c58319111501561788367000a22341938be7040a0e1c0db805500c24bc406a888724f103562e181ef1096068c45f91cc818b06dc22d405586960ea407380df01aa41a2021c1cd04164954705914b0336067c70b82151d7900160b48043000a01841c492cd09f2041c269404382d2058c26e400582d2058c26e8169000a1c34207816900c2134a002c169000a145403087c308620e042698f4304dd0016030836b02c600143e1816907160c5c17081b704a609bc021838100aa3d0c08d40a7813a488202ac1c50335010e05f836b000a0e2c18b82e104a607040db82e3063a0c6c0b487c302b60044030861d0c46077c291885d0086015407682bb0182031494780fd0756229c9d880a71ba608d479a81151d69029e1cd81db042637b40a886670a51015605f8253036e056c0088055011e22fc0ee84a680ab03ac9498095008e029c02a404386d601840ad8011000a0e2c18b82e1036e094c0ef80f52526010c02a40c58576031406088bf01fa14f427b826881eb0dac030815b002200141c5831705c206dc129852303be188c05f82e3063a0c6c0b4855d075611bc07a4115805e15fa07ac63501ea03b420b8411096e229a07ac055011e22fc8c88042814f07747118e6b1e6e477479a40439f2e14fc742400582b600441c3800480230dac8f8400582d2058c03080050022029c07a811b0c56063c0db825302da1c340e2875d00aa010c047811505964b1419b41c5a2960114076419f9f3a07740f08f3d008a37aa0c7c16906d6058c0ad825501d207d46ec816d8626087c23581c482b709341e940f5800a0044315821c814f01343159052800b0dac0b18061000a0c9c1418281022e00844e480bf04aa0b543db80a701ea013447940f582d2066c08d862b01ea025408a815a81eb18ac07a411581d604520adc95b258a05b419b41158c5a087c083809d02b5029e0b485db03fa08b407a80eb012a029c28581148237111c119846b076104560b485db01ea05a44888075094d03d63ae85dd062617dc0e2400584be05a41b5816300c20b8417181b704a609348a483330fb6001440184d3031e191407a80eb0eba087c083864c81eb19140fe80f512b64acc223406186d621541a4827b05d6058c39e8169058e040408d87b3052a06fc08a824d033e1914164864d0eba03ac04891a50fb6196c030411582361ecc0e08115127d046e08d82dd0b9e046c0db81bf058e04040b4873d02c60bac1a4885506d609340cf8645059218ec32681fd0eba05bc075804301ba0a2c07a8d9f12b5067e0db81bf04f60ab4624845e82370b1c0b4873d05d609ec1a4885506d6444c16d847b02361c848cb81b5055a1bbc386869d03ea15bc0cf411b86d6444c13d8693098212e40b7811b01d2010c12a8205117d046e08d85a91d1111ee13d82eb058e045416dc5c30d36489c89c42c785d60d2442a836b08f60b1c2e185cb04b203a427542c7869209ec23d82eb055e18ec8c282ab06d60b6c163863d0ac64b5a275c27b0d36172c88981f50bf111ee1a482eb1cce0aac3d9893f037e070423d84eb049a045613d82eb244e0d241b5863904f60bac913836b061244e408a88be8c9b367c10f45cf84f60bac913834906d60c242e781c10c7a09f449b463d84f60dac31cc2ab1cce0abc8c2847b0ca60b6a316c0eb013a4eda0bac36b02e910be21490a1237e119a0c8c191085d0e567cd88631d7906463978051206105de0bb81ab06c606420bbc35d06b605da0cac39511260652313c3fd076902c632c80b0876b0ed420193408c2b10248ce4611860e05c61a7817085670acc13d8304894312847e8414f836a457a090c121029e243a196c32d1085183e1ae83230c8a1b422fdc10109f1095e12b8fb127f2467488343d7828e1e641eb879a8beb199c2f9c35d1cf917be212879087370cdc0c0839a8b03135c2c045dd9dee3b240998dea8657372477a81391d590aae19580050555166e26e84d3081f4b14258411b881e046a0e1c5a10c69046e08d81f51bb2070a2ccc31721d115fe1fa857e8027004c6c042cb80260b2a13bc01304ed0b1600982c48b07004c61d457f802632722b0c0132529155e00993248a93004c99445478026475a2a2c0131a7d14fe00988fa8a5f004c556452d802627c2230c01308c114ae0098b6488cf) (ReplayFast.packedGroup 6 0x2df403e80db059a18cc36283850e22214c83e405d805e0ee408484a7005e0ee408482bd012600bc1dc8109093e3c9411a805d1cd2018c62e80eb1c41017615e849f0b66039471090a118ba1e9c03490e71e1e0aac06d844b1e5900be79185b7057a102c6e884051e4e08d424484871d663cbc01781330b1a3b6c02e81bb061901766e8805d0b6607340f8820918e60b3c7348f551e590c3615e91c5060a3cc416786ab1bae160a15ec2bd1ba2096c7938311057a374401a830c857b3c8c11a828b049e3c947938487008e0cc426580711e5e02547878f310d5618dc0e686150b6a127c25b8edb22d60af48d84311a7f23b6a164d10505910c3e0998eb2861b04cc79284891d650c2e20390a11e490ba613c895a84570f541158fcf09523f6a115c4a30941068e0808bca803709ec1a7923d03fe030c736836b003608aa09ec36d05d20b8c0f4830680a3025c02881a2815b0be43868821015a185c2fe831f1b6a02ee36886cf05b618ca056c4cf0e1a0d2c410816902c60c7c17c887f015a196427380bb055e155c08084dd223a1d3c3a4813d010a09ba181c70d0ab613d437a86350bc20b6c49e42ed85da262a178c4db0702197429642dd8086121c084424da22209340e742db8c760cf2126c5c30051037602380dc80cb1474032415587f209c4126815485ab0d3c118408787b6021a165c3db0bad0b261ed8460858f0f6c23342c587b61192161c3db07450b061ed83a4857f0f6c27042bb87b60f1a156c3db07890aae1ed90ea85530f6c1e1403587f600d2152c3f700690a7622c8034852b137c01a429187ea00d2145c3f3006909a61ff803484bf135401a425b87de00d212bc3ed006909561f5803484a70fa401a424f87ce00d2126c3e50069092e1f1803484930f8401a424587ba00d2119c403006908b62008034844b0ff401a421f8ba200d20b9c70502e50876197832c803b0dac00e40bb85ee02ea10dc3f3085d08569c6835e84270c7415540cb8a76032a103c1cd083508168ce80968033006418741f989a6183426e411b858a14bc1328312814f082c15480a6815702ac27d86dd023620ba0f2c1ff06960d9c19941db8bd6146a0e8cd270601048e091827c838b173403e886083831cfc08441a5811a022401041a386561fd409a81371b81067e2e68108832f249c2404097812e105c01a417d877600d20b9c005091a1a944a4839c82db464402141619bca3bc40998ec282bf1884945415587be055471382131ca1055610882151ea501560578055262e15ca0a9c761021102160428034808710540214125817e04940104043808600d2090c4390e7d042620881210069040e1a8810881eb148c1a3874d205e06cc0aa8bbb0a220efa055c361054900d601a80ab143102ee0c493aa815705a4272403581ea05b40af8161067628bc05d815306f21e6c817874d0f32139429c851d0e0e0594264855512ca051c617911d177632840b98101006a192432389d5145602ac2f8810304ae28a20b0c16102bd054e1ad8152817705f405d815382a627a20b0c15309ca05840c98ae4817702ec1ad8160831f17f430d863082c313940b289650e0e1e2205dca2f02a603d42728af906b6098c132833b15962a2c0b289650176058458e417d81ea05b6518869f09c905860a581890fe2282a0afc0f51461054e07a8a3109a213920a5c2ed0a2d03d607a833b06ba0ddc3cd84e502ca09e44b240f589ca05944b2814b0e16220c51586510a6627ec07a8a0b05de13c4307414b945e28ac093c33b004503d61ae833b0c1a118c19182490be603d492640fd862e0c549e240fb8a024eca050c53703a101e62f488dc804714cc2fa401f8296008c20b8153003e0ebc05a401f859e052c011841502da459425d84bd082e01e40a987af03ca422407d9155210a049c00f816502d203f418080a101da093c125817d0891028621d80d1014232a207ec01f03ca03f4076843b01a202845cf815f0a3a2322050c0a108fe40c207ecf550ab503ee167814b004610540b69165097612f420b815301fa0eb421d8439059e05b426084bd00f21ebc8449087210a049c07d85271192058420e838306a20094180864311d61b047aa863081f703ec475416da2aa2bca0afc4210bce096a07ed1650296008c20a84bd082e054c1678079211203f4843812702be03b40ae88c9086a059e050862e82bf3d54127824b0666057c46484190bc618ba07ec14b004610540a982cf00f2422407e80ed099a03ee12580fa81fb052c011841502a60b3c03c90890b7e0b3c03c9087024e007c06881ff01f705ac1c193510665008e0a580fb004503769e783b6804745c406e82cf00f245940d2811901fa197c25f84e514160b0c3c3879d0a3a15541c4802314310376167807902a61ebc0f280dd22ca455409380fd003e12fc272896502ce14842aa86bb06024ba41604153829645941678079253e17342e5804301fb049c07e84c30a6e13920a5d165059e01e40f48225214a38a40a5885109fe143487a9155210a457c2ce815302da2f2c182416d86ce36841d5927682a70c0c24b86c10731052e236916481bb459416780790a76052c065857901b9052e29d80790a3203f409340fba2e2010a06ec0dd059e01e48b2836f01f61b4c8aa9085024e007c0a580fd02a6092c2248427053a40c40b541538da6)) (q (ReplayFast.packedGroup 6 0x155c09583011dcd033e3c680c919821b945f98605019e21ec04f820109ee097408581a50085032e1b9833b00260ddc3cd902f09620bc483184ab09a5016619d815b031a14ec0ed846d06ee1e6c8178113072e1494065805909b6434498a85ed0702031c1a9821d046101660ad818d0a760524369846d0a4a146c20f80c90f1a10741318587019e2124303805909120dfc46b40cb8a76032c158868f12fa04c4064845082630c2c1c0411382260dcc0ad818d02ba0cec0ed83770f3640bc3cc876f08da14ec369816b06da23fc429869902921494305861b0c3e18ac28d815719ba14b40ac83bd026210840518307002e3a14676871f038e1e2c11f8f7082b311cc322904482630ef401280d909b64344098411386e605ac1b9815b031a044c30f833b03b60ddc3cd902f08da14ec36981490a4a146c0ab8cdd06023e6471b901f04363e5426d83ab045a093c6ef915d1f2d055e06482228227056c0c6853b072e044c15881570192031c178415786e6056c0c681db072e044c29d814906760ddc3cd902f08da1b4c66e83011f323e8471b901f0c5e17b436d821b0d563e5421c852a82270dcc0ad818d02ba1bcc34a868f08da14ec36981490a4a059c089901702ae0564228806082cf0dcc0ad818d0a4a0574236816719ba0ba47cf8f99035e12d47cb844b0331059e0ad818d0a760524369846d0a4a059c28d415d88da14ec3698fa30f52344c174816b01d6055c0ae80c91bc63b0428d81392206088c7df91cb0cc5098e296826307010c2619d835d2519090682b815082b70dcc371833b0e220d7408183770f3640bc25880db0c1618c42f684630db61374325815b09a506fe132826e82070cec08181990a5a184c06d4103853205ac19d81030c16036a081c24107020dac19d854924f20964184826f037e099c18680c90a4e03b42c58103065f01d401742998082063414c833b033236c444942998bda136419d82990dbd0cb60e1934a83cf155c0f3432b849e3eca191c1ad053a117218cc26504c103d61bb80f50f350c562ae846f0b550ab68f38634819f181443980cf1031045e2a4835b06b214b492884d880931d7c08b804f0092166203cc0790461094e1278fce82eb18bc0ba86288467094c11282331745094e1568ba68363094c0d8431385fa1b42188cf03094a403a05dc84d01750c3e1c080b309b50c3613383750f3640bc185d0d109b50ba60b58cdd0601080e10180f107a506560ca83a6859f136440b84d2859b201c1d342b58e0210fc319884d261a0ad20f9cdd703ba07ca164c18f058b0ad431941db8026214c2a2406180c2076a161cc1703ae46e20d8c1b11fe50afe14a8e8081ab18cc06a8108857b1204125c56b0496005c84942b385660c1a156c22d1ae10aae81790d105d10aa67f980351c0d0a9e1278dc284c30cec3a941e38ad6078a129c261048a094c6fa42619bfe0a447f3425d9e8e41d437f406180c2146a125c56d07661082104cee9044a3baa103c00502d5046e08d81ab0686098412e41bb9f9209247e641818302098410340ab8cd2192c1a080aa8363381c1259002834313d4245413384c204ca0a2ceed09463ec2099c181005d04c619b844710b214ba072c58f0072051206dc18d11260662018c5b9089600c2041c55b0e161bd43678975109a0b6a03ec1c326e901ee03d822504aa3a5203dce9b049e3a5a031d0310262073a02ec1a10c36254202bcf47021100be0178f2b00ae374402e82690469017603180571ba200bc79581391d660174072841280c700bc79580571ba204dc76d81391d6603dc79180631e621304169918080c700bc79586af00bb015c6e8805d1db600bc09b8f2a806300c4156405d80ae37440178f2b00ba3c94031807b0362436a03dc0571ba200bc7958233039a375c1538f2280c7015c0178dd11e5608cc20985b1217e3cc202ec0571ba200bc795805d092204e4759405d9e5e1634791805d1e4e01ec02b8dd1005e3cac119801f1e1e375c02d85b5209a1fe43ff87a30faa460c09c82b71d6642a424f82be80bb015c01783b90085015e0178f2b00ae017403184071e4e16cc791808300fa036c76d407d8106015c03184071e4e16cc02e8235005e01f4795408381063c8c031802f1e561ac43578f2f1e6212441698eb3026a3b6a041c05700c6101c79385b300ba00bc79580830f721f5415f80571e461aa4799838901260c12072c6b101c901f603e8c3c81cb124479740db803e3c3c03482bb00fb01f43dc406380ae024c0178f2b00c6036c3588f2f1e661abc7988f230ace3b6c09a8eb30d52483a06dcf2701b616f42e08f311e1e48dc79140db9e4e03ac79282351c4210a401c805701061ed483982c28107017411a8057055611340748e6880c73c9402e823500ae00bc79580e901d639a4710842900c63c9c18587ad00fb1f5415f406380c6113416482a880bb127c2534057846a00bc1128f2a806703ec1f84031a20a0b12017d0c9006600bc792823500621fec83990a101ce3882018c03300620174793802f1e4a163c15e80571e6212d406a8f2d0b5e0b2a02bc02f1e4a163c0189207057900ce018802f1e4a0af402e8f2708123744019858f046a39a4041805680630af402e8f27081237440178031192207346eb819f16fa47647918e291db601f4076800502d6055c187407da3b2) (q (ReplayFast.packedGroup 6 0x13741a380270bda0162057c0130e1a00740ef887d014b001400e826f0702134c099852c809f13cc0d6832302fa3f32002c013009e0a5c00280a5030e0a64087816a814b02bc009804f052e0a64317860b014a033406280db0081029626e80a5032a041c9ca874d0f3601040098117272d02be02780278c2e004a002c013009e0a5c002861705310016009804f015e0a5c00280c705de09ec013807901be038410383510ab1031e00280410026001408b80c7019a07e2063c013009e0a5c062818d16d236c492640af809e18bc30e80c90025013e00985ed009e10fc14c818702c613741a384d3015e041c9ca8645220102be0278013087e0a64063812b0aae058c26e818709a602bc3a384cf0196041413482571e01032e0638013009e10fc14c870d0bda01fc3198399062a078c42686c7016a18240b7864103c9031e0278013087e0a6438680c70c662134064c6210571031e0278013087e0a6438686330026139c027843f05321c340b184dd0bda17843638857038617ec24c404f802617b40278027800a010200ec027002600742f6804f822e31fa013c01d0026009c02782fb018e0a6415a867d04fd031e009804f05f6009c00e81630b760d240c3870d104213749868633109a0c7c30580ab0d920abc42b8101223a1d3441f818d09b23c2428240ab8cb2004a027c027003a17b4009804105fa1c340b184dd068e013c36480598c8a1b8441b837d189a134a027c04f00261c344268633003a170c02c8f1d004a167c273831280b3004c33f863f0c760164009816309ba1c3417e87c3206e05fc167405980261c3417e908f099e155c36a804f02c61374319801d0bda01fc2c9857d1eaa148c29e88a7087247fc0768101010244ec88e404f80260bf400e92e7056a0c5c33e92d0804f00742f680ab09ba009c01e82cd00260bd400e800510fe1c342c98633109a06f40fe86c90d0e18a201ec5130025009e01383490081009e00983930081007600986350e1a010400986350e1a1c0414c8027003a18bc3058117031a066429a86eb107600f402781f8803b1a3417a801d036e4c84140884b139100f600986350e021c340c6862f03320a6417a852d22fa01643928380804f004c31a870d0e0218bc3058041022e06345b486eb1076009c14c803d009f13740a580d3070100f6009870d0e020a6413d82f51b11009e00986350e1a00f408c8041002618d4380862f0c16045c0c6833b16d21bac41f902f1b32004c08b86350e021c340c6862f0c162da437588450e560a6417a80270d7221ac8be804e804f004c08b86350e021c340c6862f0c162da437588450e560a6417a80270d9a023434080c7009f14b4027805903f1031e5f3880b25bd00f600986350e1a1c0414c82f50c5e00f40da80c706d6187431081b703b207bc0fa85a9260a49d4094919705024c1c35c8498818f00f400986350e1a1c04039c073008201e6081818c80b3031c1a980d9086e01e201ec0130c6a1c34380829905ea18bc305803d0d7221ac12382e50b8e18a42f48059014f050c1184059808205dc0c6852d16d21bac422872b009f1cd41c0403d802618d4386870105320bd43178027012600be77982251de9009e94c816c8027009c017804f00260da438480a709ba16ec01e80590c46186c30f920d019214ec236872d050e1bec2b78601076622bc60983bd01d606c2064c4d90aae04ac2968ee5034e09ba02cc7090c6500f601780130e1218cc05384dd009e136401e84db08d60e0201ec04f005e029c26e801300b2188c01e852c80b3187c30d87091b3e040408a8777004a155c09586531e1500f6009802f0b76188c027920d0c3600f438480a709ba136c02c81990ac209bc14381a70aea0a747c5405986d212c41378059034e197c33686ad1dca1bec28284b31f1d02ae0b18040805f0634027829909b20d840cc84b1201620fc81780ab09a6032426e8547005e2eec2f6891f071218d2017c74d185e0e04017830e8193013c0b18298805f0d1c1a4874d205e30bc5dd80a90bda110c44e8217041e00bc3bc880d04e60bdc5f4405985ee0e2413781a70a623e2c39c8784809f004c064816309ba0bac1a4805904f600145f4804e8193134c05384dd00b2004c00284b10482412a053c163002501660098163102a166a027c83f02a1009e00981630b35004e020815b031a004c1b78623004e0e5c027805909b60e0486888390e560dec133826f0c3204fc93c4059867615141bb879b205e04c2027c5252102294c2c3402786e605ac009805906e6056c0c680c90f1a0d5c01380cb08aa04ac180810b1a06386c8a18381014e084476e82d91812013c8ff40cb82b6063402c801306ae1e3406485230c460ac4285844121ae302427b8277020a06641c0804301d20e32013c78d0192188c08c855708aa04442c487630c3203f2009c05906760dcc0ad818d00260ddc3cd902f0196090c29184dd01921e3406782630216044c08c813d0a12142c71890d70bda13dc13b86db1f66191424b8101045a009a09ec45506da1bfc37d861f0c560ef46c6828309ee097409e804282270dcc0ad818d00b20cec1bb879b04861374064878d021611541b681490dfe1bec30f862b022636349bc84f704ee0cac7d641499c6217b42588c0f09a5044e06484550c3e18ac1de93c11b1a082424391ea8217) (ReplayFast.packedGroup 6 0xd1c0aa806281bb085404f8a1e817f05644c8409f867203d2014c00f01d601cc3158445083a15c405580e101d2013c010919d017e05d4172856b0052027c0f580f702aa074c4db40bf815618ac070860b001e03ac01d804f004246740098dd522fa07b4029807782aa256c1a3806313a6211c4f0406395a22af44498ad880530c1c45d83048043033c009800f00420374000807311ee11b4077851b08721074317843d027e0122010c021019e00ec009800f008e11b447b8095000200a43b081ef05ce04cc0078013008e033c23688f7000200a41db80ef057900a606788f7008e04f400488bf210900862368013001e011c037809500ee06dc01090850372457409940218026003c023806f012a01dc0db81b9019e037403980bf0042000423a88c9083a457402481330052018a03bc00f0026011c0378095019e11b428c81cb037a4572007c00f002601dc07691b700863d1c317415d8076013c51189f9258a258a07fc28502561a8407f849108ed056e0ad8b0300162bfa0adc9ef0016261c58086f715d9003e009807701da033c2368001008608cc21d800e80ef004c0738043095a01dc048800f0ad2033c000815a81ef0a5412f80f682b718bc236843881ef02ac5234013812e00fc03880f7087a1594009863281ef00fc04b807101d6035c1028f6b0a22142c20f84c700e641fc94280f70041056608e896a82af070c1db4151810208b497d414d81be425208bcfa7049e3e92081cfab04923e9a03cd00104923fc2028cf8304923dfa009c013022e00940a6805100ea01e401288cf22e245747b580ab0aee11b4081916f09060a8c0f793c2822f00948ce814c80a30094028856b0b42457404b4051804a029c055811700a206741e840519056467404b87611cbe1cfc0f881b500a218440e8414d801e025a009c025007e233c0094143849e393a032c025008600940758065007e1d84023873f04e208bc4eb824f1c9e10ac802406581d203ac0128e551d363fec7d9803f0ec2011c2d98235076e309c0ee85a50eae427480987a30ff6088460b83cf046e22cc7c38ee31fad002e12f800b00c9003e2ca800108da033c06282330a36092c1db83a1001a003a032c25f02fa3fea01fc143044a050c12a82a51fbd003e06280650466003c01f413d80e6053482740bb8b3e02ea081c46d0261002609e8009020505260a4901104aa3ff20a4c225049e401a0a1c1431fd2093c7f04143851609247fd40058556001209fc24d0009020e041800481bb0374002413da76a0012019c0330009017602e800482730684002413786060012099c3f100090196032800482634444002406380c6001208dc1c5000904660e7800481f703ec002411783220012050c0a1000904562c2800482270a34002411183260012087c7150009042e37a8004820f0e3c002410584f20012081c391000903f642f800481c7156c00240e1841a001206fc4c90009036e2a7800481b31cbc00240d58a0e0012069d031000903465e98004819f14dc00240cd89c60012065c4f1000903262778004818f13a400240c58a3a0012057c707000902b629c800481571c2c00240a78e1e0012052c555000901e62a8800480eb153400240738a3e0012035c54b000901660008292809f05a4002404988a60012020c24f04b6381201dc1650009009e19480271b8e373a013c139026e3aba012c5530009007677e82491e01005e78e862b211d004e00285530085001601380e7002e05ac0128005003a004c07180410e0200ec33e87310c9e012475d4041802e00140204027804e009400b845680930ab42cc4027800a005c0098025004e00ec020c01d0082063429681bf04c2066201ec06f1065009e01e8027004a005c00e801305321c040c78975030600ec32782ff0d9100ee38089750591009e01280170026009c14c8701031e25d40c1827f0589009e012834f002609ec1778db5004e00ec101804f0a260122027c013000a353c17780170d1601cc1724049804a005c0bc80a6807700ec0458013000a353c00e88330c5e17b40128731000a005c0bb84dd08c6010201dc027004a004c177890d1a9e09ec6da834f004a005c00e8013012a01bc0358071040642e403c804e804f009400982ef121a0074013809522be01bc24e402780261a34276848e804b00940098017004e13f414c4027804a007400b80050236004c380803b0316079a012c01d002e001408d8013004a1c0401d832f1812066c3a280d50a8500960138025002e001400e801303560d0c1d381330302302492a87452812025a013c005004a063429683190331009600e826e802f004c00b80270e1a0da441083d902c61b4c0c7887d069625d415c8183004a431c971846f064e012427f849b025e2412013c01d0026005c0b9816309ba0d1c38683691042151c00284d90a5a134c1c08075020e07ec147401780261c343198005003a182c013801704de14b40c6850509b2069c7b78f08802f004c3868005003a21fc179873d002e0074262826e802f0d941c982f300b21a2c0b1870d10fe20cc9d690e5002e0034076817b01a1016618b824712920b82013c0130e1a009c02c82a1015e0be405586c880b3009c2f080130e1a016405682f9104218240ce85a30cad0166013801d00b2495405240598026009c136870d00b2139c363405982c6)))) (q (q (ReplayFast.packedGroup 6 0x1cc055863500e2191402a82ef0bda019435183470dc220dc1be892c80e702ac31a80550bda00ec03289710612258a038c0550156213406580db0d1a03c40e1887880cb02ac17986350216167c09b40558156037c06580ab01f6019407986350076038c42685ed0256170c78e82db00fe02d4320917f00ea16ac038805500e6089c0ff80eb04520ccc12892a50612292408e81f3139501d606580ab009e038c305803b01f601cc03b8a2480cb036c322806500ea02ac0278635007617b4954896280eb036c055837301c6213406586cf0cb204bc17f85c51265019601d80a900ca0156055807500e6032c071860b0c6a17b402780fb00aa0c2403bc9630196287c784912b107e09d4062874d13f2068c88e4055809e28944b888d3015625d403a80730196020c07180fb1492047402a80c5140e2f2c17d834f01622b1c40e917e80e702ac31a85ed009e01cc50b40758156037a039c30914110196055806501be01c6055863501c606742be91310d4e167c06d4065815204e428590d680c710941eb405780ae096c1278e0280af37ec1168ffe80a32874520835d06760ddc3cd902f20c63d844ff864502290106801828b1fcd00be2d885d5221245aa00cc02f003100f61168df4806f3bcc77882451ddd006600c8dca805f096c1168f008053033c06380a48033093c6e640138032004c1168ed0803b009402880250516018a007c00f2006096c703400f849e003a006c00d006e0324065804f00ae00bc01480e9019a053c006804101ae10742888443004a007403791e9116a167c319803d05b607f41b587e905c6194c183406380b2043a00ec0cd005200340208025019203a402b887d0b16129c00e8063005500be182802f037500a602b80250051015e0208025019a03242b4805301d9010606680c9008200947a38632808303ac01280c9036200dc006401d80ae040a006c0410192009419680cd003a0034031c28b00b3093c7f3402f860a00ba02bc28b022d0106012804f00d6032c06480c500ae121c23c84890ec2010403e81c3060e0c1415980ed02e20c6c18e851b014618c42f1860880af032401280cd00ad00a606481b0803b01c4014400d804a013c06580c90c6a18cc03188cf001a0c1c7b381ba801b0094319863501920334031814f119e007402c80cb001a02540388051821e01161249002805739644908880801b0a243198635009e003401580450052129c08181850eae42740dd87a30ff60c1415b915b00a248dc03c827f000e07f480d4063804a18d406680c900ae122439f81b525f5015e02b863280b30334064808500b237840ee88ed046a20ac0a9405980b2032410f8063004a18d42f68633007601ac06580cd119e0074523896f12621a8c527926d02223d9c4dc8102803b03247b3801c80c7013c06580c9137a087c5114059819202140128635019a053c0da805911da055c0cf4059819a03240a7938f036a0702029c071029901060648489004a03340ab800d036a011c23e802909120334064802502ae06d4023824f02c100de064802500d618d42f6807f00b100be145824f1f8d00a689086328043009431a4019854e371200bc0411bfa08b4800401384b6093c6e2400f845a37fa005c013001e002c4678635001e002c010919d00ca0084007800b04be004c4678761233a03ac0aa822f13b5002e0078013008e008407580291c621684284800b03d604b403a919d0846005c12a82252005005e00780e90042000c8ce807b01d6074c0298591006e08442d3824f1f59002e00780eb005238c403a80ad0a12006400b800b037a01ca005c02900ea00bc36780170a1202b400780eb1c6200640e685ed00424674074804f03de0f4c0bf888d0016178431486050b5a01dc04f80630281027e5688afd04322d0a03bc00f0042467403d825f0642050472e83c91f1d002e0148075005e1b3c005402f802e00a428480ad00ea003c0758e310032004c2d0850f0a1a00ec0278021005e01dc04f91df0b86002a04fc077009e00ec014850d0a1e01d400780eb1c62004c2d08509015a006400b802f01d200848fe919725be002c8be867280ef00a403a800f01d638c428480ad0032005c2e58073836e23ba017c6d101e219642ff85e506aa0b5c2c94017805201d43198021001e00a428480ad00ea03ac71880190112004c2d080e9002e1b3c017812501fe05ba017c02900ea0084007812b233a00bc781824f1e0900be010800f005201d4074919d005e097c0a08014805f00a4056804f042a008401d8a1f013e02fa00cc013001e011c01d8021233a02540a7806f0c66006400b86cf005e08ac031c295148d005e00b86a080330b942f085c3027e18a43ad80188053003c075801300e6008406880010052038431780ab0bda10cc03f88b70a3611c423781290172003c010919d0292004c02380e900f600ec027800b00de172c04a815f03d2056c11e83948017003c074800b04b2003c010919d029201ec031844f047627ba031c25916d60afc57e400b801e03a412c8021233a002c12f8e8113d9014e0a18e54805300a4068800f01d618ac070860b0076013c010919d00a6463c117807680a7003c010919d01ee00be1298fd48053182c068800f01d600ec0278021233a004c044806d00de038431580ab00520c14350822b005e02fc06e81ed00a6) (q (ReplayFast.packedGroup 6 0x5606f9196800700240198015001a000c74c8e8b1d463a0c03385b303ae30f42cb87bd0f763aac91a88012662456c3fb8e8d069a0adc8a78ea8800700240198007002a006401b853f1f0a40242da81d7182e0b0c3d186b10ff240347e982cb219616440014019801200cc0038015007614fc7d88f850472075c60b8765012603ac3ba87cb12f2394c13580b3058d00560048007081a01bc0778033001a006c00c8e991d16005403385b300620aec75387b50126171c84e86bf184e129a00cc01b0012001c206806f01de237c01980930032008429f80231eb616a4013c9c30ff9008e0ee89c48043157c51e4019800e024c03780ef001200cc01b853f00321f7483584a7046e220200dc01b01d6384a00dc0090a7e00460758e528013001c20380eb01d200440048e591c9639047098485004238d2004c007080e03ac004800d002204d407480d5009e006a010d2370142485200dc09300aa18cc183801b043635547d48e931d9e471c14d8ff903921ac41618f808037361c7dc8ed3053e0a6c11a81c9005500467228fd904363f2a004d0151fea086c72e4007800e014c00840078012037c008801d000e006a00ec0df0ba5006e0008d6d002f002c023847900d6048431a40159d46128c74c40118022003c06f83d08023002c0068015006a08b40088ff2802b003c2e485cd1c0e3774707828b1bea121c706858d0d560174017401381be001a008c48902a100367828015019200340218f0301d214fc732400d802a004c77f84071b9e03247838027092200440068f0b1c3a1634358802d00a23b9408d80fc802b08b41278dcf00a63c0a009c01301d6086c70e40139b9e0a447768015018e373c1cf81090136004a00ac39f012d004600880971b9e3c1400680151dca16d47838dcf045a039c2488e651e161ac42c6904d0ff21e8c08f8eec802b046c06280a48023373c782822d018e0044009d2151dc90046782822d080a3bfc04d8eec801b07847764009803a00fa003c00b00120ee4084806b04b6001c0d4824f1746004411a4007849e0ee40048073001604242448013001a073416e80570eb242743fd817f03e207dc12d8007002e381c16880af0d410046005876105260082004c00b001a022400480ef08f20234035801100020482008c0210015002600583b9003900160278005002a286c01d8963001211ac4e94009800a013c00d8a1f00160194512800906c228241b189e703fe00441e0807301be0574061903b02460c9200dc04f000a005450d800b00ca2894004836114120d8c4f38063004627e401d896305da11ac4e9834f0aea006a011c64b20c63db42c04015809e0014005803b0a06258a004c00b009e001401d89630a06013c0028009143e005441b837d009e001450d80cf0076258c005806500e6031406f846d02ba4d3488e8c2f069e04040548119247a194c011862b02f20f2c94f81330092022c04980e91052471434d82590426421c1b88060804711b406780c500e1005602780051436002450f80cf0076258c0058063209632845dd90d113f219142f689d301a60364086801501d601341e68042802b1df491e819705a9002602780050016019451280630a6647bc41f874d205e00ec4b18147068e2eec61780c503661a0c23485ef1435001601d833b00960d74031800b018a01e401183770f36001428191290d46041451a8425002a0f5a002c06306ba0cec1bb879d0e921e6c81787991076008c005896b019e01d4004807b000a01dc46b407b88da04340918119109e2582002c0c1009a00144b3400988da03147b080ed0c8a020424b8493020204ec004407980c6012c01d80790c960cec1ae85d880f3257c4a986f70f360414500404b80160194025803b12e1012e005806500c601cc07c8a070a0628ec23589e1069e012c3cd873910824c0c4fa8189139604141328a4909ae3eca025c00b00ca01cc07c8a070a0628ec23589e10aea0d3c19d8fdd06ee285c3a1814b0037006c0ff80bd00220f04025406380e600ec4b7800b00ca013c51189bf149e140c51c8063002b14d400a4063818a0cec1bb890700c61a8a03bc65f05be005203ac05500760cec1ae807512de0ddc082879a80eb00ec19d80e7019e0d741bb879b205e031423681051ec2191432591d112be259c00293150bda01c610e82d480bb0734006405b826a3b4a028c5b500b641349028086806f05147df40198622402200ac04f00ea0144038807900a221f403a86a900a202b403c80770a82017400c830101be04ac03281070da6276400a803718d63b9c23c8c09087610e404e401980a2037c03c80ad00ee150402e812b03aa09f400c800d015a1b4c07581a508a211bc09e401980a202b403c854100ba019406f81070256006400ac015147901e603d806500ee014406f807880f701d4028807181be01c203cc6331e8e003c196801c80ef014406f804f001601940388075948201ce0658055001501460558a41015e029c0288071947a28740938a4280a301c40128051001501c60538a1c80a30194521835d06760ddc3cd80a700aa0414028896880cb02bc05680fc80ab02ac02a80ad0225015602a80ab0c6a032c05d810a80ab01c4322805505de02ac31a85ed00ca01cc03a8077162a0d1c408407780ea01cc038864500aa0bbc5038339015618d42f6881080eb) (ReplayFast.packedGroup 3 0x402400f8f8505861aa435791c5201d004600080e91d3e000c00080e91d163a7c075800b0026101c74c8e8d002204ac062802880233a8c00f82d31d063aac0eb80690b2d000607480110002102c047808b012603ac04880171fe63a7c72c8019085a406400d87b101c9006e7dc92350e46305c6138f8b046a168c0134019813200e42c78fb905821eac3d8873b0e464a7405b8c270416406492e8234802f14fc009ce1304363a4a008c0010812102c8018fe704360042000c007003200041cf8013048a0102000c013000e0064000805900da03bc00b40138036004c7f9401b800e011400cc06d0299004e00e80132005))) (q (ReplayFast.packedGroup 2 0x400c2bd85b305761ed484e8c27046a1f1c02d401380063ee400090150022002c00a8ed300263f6420388251fe63e2c3d29051182d004e00190030b6600040758e59002202647dc8fd9003e3e2c0eb88228007000400580e900060054008809301f6004c20381308027004c29f8fb08027002c027853f1fa6) (q (ReplayFast.packedGroup 1 0xa2c01e4001804a0002001c00300160094000800e8007002c9ff8025000d0006008800101d6002c0498003202a3ee472c8013001a00247ec805f081a) (ReplayFast.packedGroup 0 0x101920012000c00b0002002c01280030552)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36896 : (runProg 6 (evenMask 217) (s36896,get4 s36896 0) p36896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [14] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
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
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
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
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h28 h46 h52 h62 h64 h72 h76 h79 h80 h88 h103 h104 h106 h116 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s36896 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3799,(R Z7774 u104 104),(R u1 Z3 1)⟩,⟨(R u93 Z1076 93),(R (R Z5241 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u52 Z1837 52),Z6114,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u120 Z2772 120),(R Z6856 u104 104),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z141,(R (R Z4212 u15 15) u79 79),Z141,Z141⟩,⟨(R u93 Z1292 93),Z5373,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2171 106),Z6280,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3029,Z7100,Z3029,Z3029⟩⟩,⟨⟨Z459,Z4422,Z459,Z459⟩,⟨(R Z1462 u76 76),(R Z5565 u103 103),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2314 109),(R Z6468 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u120 Z3295 120),(R Z7362 u104 104),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z894,Z5096,Z894,Z894⟩,⟨(R u80 Z1642 80),Z5958,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2517 113),(R Z6622 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3566,(R Z7596 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,Z7846,(R u65 Z29 65)⟩,⟨Z1131,(R (R Z5263 u15 15) u79 79),Z1131,Z1131⟩,⟨(R Z1920 u103 103),Z6152,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2820 120),(R Z6947 u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4235 u15 15) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1348,Z5407,Z1348,Z1348⟩,⟨Z2197,(R Z6370 u104 104),Z2197,Z2197⟩,⟨Z3048,Z7154,Z3048,Z3048⟩⟩,⟨⟨(R Z538 u15 15),Z4530,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u93 Z1490 93),Z5624,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2359 109),(R Z6508 u28 28),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3327,(R Z7500 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z933,Z5159,Z933,Z933⟩,⟨(R Z1733 u42 42),Z5996,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2554 113),Z6684,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3618,(R (R Z7641 u28 28) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1161,(R (R (R Z5289 u15 15) u79 79) u103 103),Z1161,Z1161⟩,⟨(R Z1972 u104 104),(R Z6190 u28 28),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2934 113),(R (R Z6981 u64 64) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u72 Z284 72),Z4275,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R Z1383 u28 28),Z5463,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2235,(R Z6402 u88 88),Z2235,Z2235⟩,⟨Z3091,(R (R Z7237 u64 64) u88 88),Z3091,Z3091⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4611,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5720,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R Z2456 u46 46) u64 64),Z6544,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3385,(R Z7520 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z980,(R (R Z5199 u15 15) u79 79),Z980,Z980⟩,⟨Z1786,Z6032,Z1786,Z1786⟩,⟨(R u49 Z2591 49),(R Z6753 u28 28),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3672,(R Z7680 u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4170,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1202,Z5329,Z1202,Z1202⟩,⟨(R Z2052 u8 8),Z6242,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z3000,Z7039,Z3000,Z3000⟩⟩,⟨⟨(R u72 Z332 72),Z4330,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1408,Z5518,Z1408,Z1408⟩,⟨(R Z2263 u42 42),Z6438,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),Z7311,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z722,(R (R Z5061 u15 15) u79 79),Z722,Z722⟩,⟨(R u29 Z1566 29),Z5787,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2497 49),Z6584,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3498,(R Z7542 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u52 Z1008 52),(R (R Z5221 u15 15) u79 79),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u52 Z1821 52),Z6068,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u113 Z2708 113),(R (R Z6821 u88 88) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3758,Z7734,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3818,(R Z7781 u64 64),(R u1 Z11 1)⟩,⟨Z1091,(R (R Z5247 u15 15) u79 79),Z1091,Z1091⟩,⟨Z1853,(R Z6122 u88 88),Z1853,Z1853⟩,⟨(R Z2785 u126 126),(R Z6868 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u72 Z173 72),(R (R Z4216 u15 15) u79 79),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1307,Z5379,Z1307,Z1307⟩,⟨(R u106 Z2177 106),(R Z6290 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3033,(R Z7111 u88 88),Z3033,Z3033⟩⟩,⟨⟨Z491,(R Z4440 u103 103),Z491,Z491⟩,⟨(R u29 Z1468 29),Z5585,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),(R Z6482 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u120 Z3299 120),Z7390,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z920,Z5109,Z920,Z920⟩,⟨(R u80 Z1651 80),Z5968,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2522,Z6634,Z2522,Z2522⟩,⟨Z3578,(R Z7608 u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1141,(R (R (R Z5269 u15 15) u79 79) u103 103),Z1141,Z1141⟩,⟨Z1937,Z6160,Z1937,Z1937⟩,⟨(R Z2839 u103 103),(R Z6951 u104 104),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z247,(R (R Z4243 u15 15) u79 79),Z247,Z247⟩,⟨Z1353,(R Z5423 u103 103),Z1353,Z1353⟩,⟨Z2209,Z6382,Z2209,Z2209⟩,⟨Z3052,(R Z7171 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4550,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1494 93),Z5642,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2382,(R Z6520 u28 28),Z2382,Z2382⟩,⟨Z3337,(R (R Z7504 u88 88) u104 104),Z3337,Z3337⟩⟩,⟨⟨Z953,(R Z5166 u103 103),Z953,Z953⟩,⟨(R Z1737 u42 42),Z6004,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2558 113),Z6692,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3633,(R (R Z7651 u64 64) u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3938,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1172,(R (R Z5302 u15 15) u79 79),Z1172,Z1172⟩,⟨(R Z1976 u104 104),Z6198,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u62 Z2957 62),(R Z6993 u104 104),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨(R u72 Z288 72),(R Z4282 u103 103),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1388,Z5470,Z1388,Z1388⟩,⟨Z2239,Z6410,Z2239,Z2239⟩,⟨(R Z3100 u116 116),(R Z7243 u28 28),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4628 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1527 93),Z5738,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6556,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3434,Z7524,Z3434,Z3434⟩⟩,⟨⟨Z986,(R (R Z5205 u15 15) u79 79),Z986,Z986⟩,⟨Z1791,Z6040,Z1791,Z1791⟩,⟨(R u113 Z2615 113),(R Z6768 u28 28),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3690,(R (R Z7689 u28 28) u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4195 u15 15) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1223 u56 56),Z5334,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2083,(R Z6248 u88 88),Z2083,Z2083⟩,⟨Z3006,(R Z7083 u88 88),Z3006,Z3006⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4340 u103 103),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1412,Z5526,Z1412,Z1412⟩,⟨Z2273,(R Z6445 u64 64),Z2273,Z2273⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7335 u88 88) u104 104),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R (R Z5065 u15 15) u79 79) u103 103),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1583 93),(R Z5823 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2505 49),Z6594,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3506,Z7547,Z3506,Z3506⟩⟩,⟨⟨Z1023,(R (R Z5225 u15 15) u79 79),Z1023,Z1023⟩,⟨Z1825,Z6076,Z1825,Z1825⟩,⟨(R u113 Z2720 113),(R Z6832 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3763,(R Z7741 u104 104),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R Z7799 u104 104),(R u65 Z21 65)⟩,⟨Z1107,(R (R Z5252 u15 15) u79 79),Z1107,Z1107⟩,⟨(R (R Z1867 u104 104) u116 116),Z6132,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2804,Z6887,Z2804,Z2804⟩⟩,⟨⟨Z183,(R (R (R Z4222 u15 15) u79 79) u103 103),Z183,Z183⟩,⟨(R Z1330 u28 28),Z5387,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u106 Z2182 106),(R Z6354 u88 88),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3038,(R Z7129 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R u106 Z503 106),Z4458,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1477 29),Z5602,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),(R (R Z6489 u64 64) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3313 u126 126),(R Z7490 u28 28),(R Z3313 u126 126),(R Z3313 u126 126)⟩⟩,⟨⟨Z924,Z5132,Z924,Z924⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5980,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u52 (R u49 Z2526 49) 52),Z6644,(R u52 (R u49 Z2526 49) 52),(R u52 (R u49 Z2526 49) 52)⟩,⟨Z3594,Z7625,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1145 u88 88),(R (R Z5276 u15 15) u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1946 u46 46),(R Z6168 u64 64),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),Z6957,(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨Z265,(R (R Z4252 u15 15) u79 79),Z265,Z265⟩,⟨Z1357,Z5433,Z1357,Z1357⟩,⟨Z2219,Z6390,Z2219,Z2219⟩,⟨(R u52 Z3066 52),Z7202,(R u52 Z3066 52),(R u52 Z3066 52)⟩⟩,⟨⟨(R Z564 u79 79),(R Z4558 u103 103),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1498 93),Z5662,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2393 45),(R Z6528 u28 28),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3353,(R Z7510 u88 88),Z3353,Z3353⟩⟩,⟨⟨Z959,Z5180,Z959,Z959⟩,⟨(R u106 Z1753 106),Z6016,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u52 (R u49 Z2577 49) 52),Z6702,(R u52 (R u49 Z2577 49) 52),(R u52 (R u49 Z2577 49) 52)⟩,⟨Z3641,(R (R Z7659 u64 64) u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4124 u15 15) u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1192,Z5313,Z1192,Z1192⟩,⟨Z1995,Z6214,Z1995,Z1995⟩,⟨Z2976,Z7004,Z2976,Z2976⟩⟩,⟨⟨Z298,Z4304,Z298,Z298⟩,⟨Z1395,(R Z5482 u103 103),Z1395,Z1395⟩,⟨Z2248,(R Z6418 u104 104),Z2248,Z2248⟩,⟨(R Z3104 u116 116),(R Z7257 u104 104),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4648 u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1532 93),Z5751,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u80 Z2477 80),Z6564,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3455,Z7532,Z3455,Z3455⟩⟩,⟨⟨Z992,(R (R Z5210 u15 15) u79 79),Z992,Z992⟩,⟨(R Z1812 u103 103),Z6052,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u52 Z2648 52),(R Z6794 u88 88),(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3716,(R Z7703 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4202 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5342,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6256,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z3012,(R Z7087 u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u1 Z408 1),Z4360,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1444,Z5541,Z1444,Z1444⟩,⟨(R u106 Z2280 106),(R (R Z6452 u28 28) u88 88),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3243,(R Z7344 u28 28),Z3243,Z3243⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5072 u15 15) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1604 u79 79),Z5861,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2509 113),(R Z6602 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3540,(R (R Z7567 u28 28) u88 88),Z3540,Z3540⟩⟩,⟨⟨(R (R Z1038 u88 88) u116 116),(R (R Z5230 u15 15) u79 79),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z1829,Z6088,Z1829,Z1829⟩,⟨(R u62 Z2743 62),(R Z6840 u104 104),(R u62 Z2743 62),(R u62 Z2743 62)⟩,⟨Z3769,(R Z7746 u104 104),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3843,(R (R Z7811 u64 64) u104 104),(R u65 Z25 65)⟩,⟨Z1117,(R (R Z5258 u15 15) u79 79),Z1117,Z1117⟩,⟨Z1871,(R Z6140 u104 104),Z1871,Z1871⟩,⟨(R Z2810 u56 56),Z6918,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4230 u15 15) u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1344,(R Z5394 u103 103),Z1344,Z1344⟩,⟨(R u106 Z2186 106),Z6362,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3044,(R Z7144 u64 64),Z3044,Z3044⟩⟩,⟨⟨Z512,Z4518,Z512,Z512⟩,⟨(R u93 Z1486 93),Z5612,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),(R Z6496 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3320,Z7494,Z3320,Z3320⟩⟩,⟨⟨Z929,Z5147,Z929,Z929⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5988 u28 28),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),Z6674,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3614,(R (R (R Z7635 u28 28) u88 88) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1154,(R (R Z5282 u15 15) u79 79),Z1154,Z1154⟩,⟨Z1967,Z6182,Z1967,Z1967⟩,⟨(R u49 Z2901 49),(R Z6973 u88 88),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z272,Z4262,Z272,Z272⟩,⟨Z1375,Z5442,Z1375,Z1375⟩,⟨Z2225,(R Z6397 u64 64),Z2225,Z2225⟩,⟨Z3084,Z7206,Z3084,Z3084⟩⟩,⟨⟨(R u12 Z580 12),(R Z4592 u103 103),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1503 29),Z5695,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2411 109),Z6536,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3373,(R (R Z7514 u28 28) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z969,(R (R Z5194 u15 15) u79 79),Z969,Z969⟩,⟨Z1765,Z6024,Z1765,Z1765⟩,⟨(R u49 Z2587 49),(R Z6709 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3647,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4142,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1197 u88 88),Z5321,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2031,Z6228,Z2031,Z2031⟩,⟨(R u106 Z2988 106),(R (R Z7015 u64 64) u104 104),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R (R Z322 u8 8) u15 15),Z4318,(R (R Z322 u8 8) u15 15),(R (R Z322 u8 8) u15 15)⟩,⟨Z1402,Z5498,Z1402,Z1402⟩,⟨Z2259,Z6430,Z2259,Z2259⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),Z7307,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u80 Z709 80),Z4708,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1554 29),Z5774,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2491 49),(R Z6572 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3489,Z7537,Z3489,Z3489⟩⟩,⟨⟨(R u52 Z999 52),(R (R (R Z5214 u15 15) u79 79) u103 103),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R Z1817 u103 103),(R Z6060 u28 28),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u52 Z2652 52),(R Z6807 u28 28),(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3735,(R (R (R Z7711 u28 28) u64 64) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4206 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1278,Z5358,Z1278,Z1278⟩,⟨(R u106 Z2164 106),(R Z6264 u104 104),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3018,Z7092,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z440 65),Z4388,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1452,Z5550,Z1452,Z1452⟩,⟨(R u45 Z2303 45),(R Z6460 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3259,(R Z7351 u28 28),Z3259,Z3259⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5082,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5946,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),(R Z6614 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3559,(R (R Z7577 u64 64) u88 88),Z3559,Z3559⟩⟩,⟨⟨Z1042,(R (R Z5236 u15 15) u79 79),Z1042,Z1042⟩,⟨Z1833,Z6096,Z1833,Z1833⟩,⟨(R Z2757 u56 56),Z6849,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3793,(R Z7767 u64 64),Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3800,(R (R Z7775 u64 64) u104 104),(R u1 Z4 1)⟩,⟨(R u93 Z1077 93),(R (R Z5242 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u52 Z1838 52),Z6116,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u120 Z2773 120),(R Z6860 u104 104),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u12 Z149 12),(R (R Z4213 u15 15) u79 79),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u93 Z1293 93),(R Z5374 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2174 106),Z6286,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3030,(R Z7106 u64 64),Z3030,Z3030⟩⟩,⟨⟨(R u12 Z460 12),Z4426,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R Z1463 u76 76),Z5574,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u109 Z2315 109),(R Z6474 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3296,(R Z7369 u64 64),Z3296,Z3296⟩⟩,⟨⟨Z906,Z5101,Z906,Z906⟩,⟨(R u80 Z1644 80),Z5960,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2518 113),(R Z6624 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3572,(R Z7597 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3855,(R Z7848 u64 64),(R u65 Z30 65)⟩,⟨Z1138,(R (R Z5265 u15 15) u79 79),Z1138,Z1138⟩,⟨Z1924,Z6154,Z1924,Z1924⟩,⟨(R u120 Z2822 120),(R Z6948 u28 28),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4236 u15 15) u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1349,Z5409,Z1349,Z1349⟩,⟨Z2198,(R Z6372 u104 104),Z2198,Z2198⟩,⟨Z3049,(R Z7157 u64 64),Z3049,Z3049⟩⟩,⟨⟨Z554,Z4534,Z554,Z554⟩,⟨(R u93 Z1491 93),(R Z5626 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6514 u28 28),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3328,(R (R Z7501 u28 28) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z934,Z5160,Z934,Z934⟩,⟨(R Z1734 u42 42),(R Z5998 u104 104),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2555 113),(R Z6686 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3619,(R (R (R Z7642 u28 28) u64 64) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1165,(R (R (R Z5291 u15 15) u79 79) u103 103),Z1165,Z1165⟩,⟨(R Z1973 u104 104),(R Z6192 u28 28),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2942,(R Z6987 u28 28),Z2942,Z2942⟩⟩,⟨⟨(R u72 Z285 72),Z4276,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1384 u28 28),Z5464,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2236,(R Z6404 u88 88),Z2236,Z2236⟩,⟨Z3094,(R Z7239 u28 28),Z3094,Z3094⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4612,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 Z1508 29),(R Z5726 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6550,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3386,(R (R Z7521 u28 28) u64 64),Z3386,Z3386⟩⟩,⟨⟨Z983,(R (R (R Z5200 u15 15) u79 79) u103 103),Z983,Z983⟩,⟨Z1787,Z6034,Z1787,Z1787⟩,⟨(R u113 Z2612 113),Z6755,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3675,(R (R Z7684 u64 64) u88 88),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4186,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1203,Z5330,Z1203,Z1203⟩,⟨(R (R Z2053 u8 8) u56 56),Z6244,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z3003,Z7054,Z3003,Z3003⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4331,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1409,Z5521,Z1409,Z1409⟩,⟨(R u106 Z2269 106),Z6440,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3211,(R Z7312 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z5062 u15 15) u79 79),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u29 Z1568 29),Z5804,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2498 49),Z6586,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3500,(R Z7543 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R Z1010 u28 28),(R (R Z5222 u15 15) u79 79),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1822,(R Z6070 u104 104),Z1822,Z1822⟩,⟨(R u113 Z2713 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3759,Z7736,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3820,Z7789,(R u1 Z18 1)⟩,⟨Z1095,(R (R Z5248 u15 15) u79 79),Z1095,Z1095⟩,⟨Z1859,(R Z6124 u88 88),Z1859,Z1859⟩,⟨Z2787,Z6876,Z2787,Z2787⟩⟩,⟨⟨(R u72 Z174 72),(R (R Z4218 u15 15) u79 79),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1316,Z5381,Z1316,Z1316⟩,⟨(R u106 Z2178 106),(R Z6292 u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3034,(R (R Z7117 u64 64) u88 88),Z3034,Z3034⟩⟩,⟨⟨(R u106 Z492 106),Z4445,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1469 29),Z5592,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2319 109),(R Z6484 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u120 Z3307 120),(R Z7396 u64 64),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨Z921,Z5118,Z921,Z921⟩,⟨(R Z1654 u88 88),Z5974,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u52 (R u49 Z2523 49) 52),Z6636,(R u52 (R u49 Z2523 49) 52),(R u52 (R u49 Z2523 49) 52)⟩,⟨Z3589,(R (R Z7611 u64 64) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨(R Z1142 u88 88),(R (R Z5271 u15 15) u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1940,Z6162,Z1940,Z1940⟩,⟨(R u120 Z2868 120),Z6952,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z255,(R (R Z4244 u15 15) u79 79),Z255,Z255⟩,⟨Z1354,Z5425,Z1354,Z1354⟩,⟨Z2210,Z6384,Z2210,Z2210⟩,⟨(R u52 Z3054 52),(R Z7172 u64 64),(R u52 Z3054 52),(R u52 Z3054 52)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4553,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1495 93),Z5644,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2383 45),(R Z6522 u28 28),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3339,(R Z7505 u88 88),Z3339,Z3339⟩⟩,⟨⟨Z954,(R Z5167 u103 103),Z954,Z954⟩,⟨(R u106 Z1749 106),Z6010,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2574 u116 116),Z6694,(R Z2574 u116 116),(R Z2574 u116 116)⟩,⟨Z3635,(R (R Z7652 u88 88) u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3963,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1186,(R (R Z5304 u15 15) u79 79),Z1186,Z1186⟩,⟨Z1983,Z6200,Z1983,Z1983⟩,⟨(R u62 Z2959 62),(R Z7000 u64 64),(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4284 u103 103),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1389,Z5472,Z1389,Z1389⟩,⟨Z2240,Z6412,Z2240,Z2240⟩,⟨Z3101,(R (R Z7247 u28 28) u64 64),Z3101,Z3101⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4632 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1528 93),Z5740,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2468 80),Z6558,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3451,Z7527,Z3451,Z3451⟩⟩,⟨⟨Z988,(R (R Z5207 u15 15) u79 79),Z988,Z988⟩,⟨Z1799,Z6046,Z1799,Z1799⟩,⟨(R u113 Z2616 113),Z6770,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3691,(R (R Z7696 u28 28) u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4196 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5335,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2107 u42 42),(R Z6250 u28 28),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3007,(R Z7084 u28 28),Z3007,Z3007⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4350,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1440,Z5531,Z1440,Z1440⟩,⟨Z2274,(R Z6448 u64 64),Z2274,Z2274⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7336 u88 88),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R (R Z5067 u15 15) u79 79),(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u93 Z1590 93),(R Z5825 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),Z6596,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3512,Z7548,Z3512,Z3512⟩⟩,⟨⟨Z1029,(R (R Z5226 u15 15) u79 79),Z1029,Z1029⟩,⟨(R u52 Z1826 52),Z6082,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u113 Z2726 113),(R Z6834 u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3764,(R Z7743 u104 104),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,(R Z7800 u104 104),(R u65 Z22 65)⟩,⟨Z1108,(R (R Z5253 u15 15) u79 79),Z1108,Z1108⟩,⟨(R Z1868 u116 116),Z6134,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2807,(R Z6900 u64 64),Z2807,Z2807⟩⟩,⟨⟨(R u72 Z186 72),(R (R (R Z4223 u15 15) u79 79) u103 103),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1335,Z5389,Z1335,Z1335⟩,⟨(R u106 Z2183 106),(R Z6356 u88 88),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3041,(R Z7136 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u106 Z504 106),Z4479,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5603,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2323 109),(R (R Z6490 u64 64) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3317,Z7491,Z3317,Z3317⟩⟩,⟨⟨Z925,Z5137,Z925,Z925⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5982 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2527 49),Z6646,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3595,(R Z7629 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1146,(R (R (R Z5277 u15 15) u79 79) u103 103),Z1146,Z1146⟩,⟨Z1956,Z6170,Z1956,Z1956⟩,⟨(R u120 (R (R (R Z2891 u88 88) u104 104) u116 116) 120),(R Z6958 u64 64),(R u120 (R (R (R Z2891 u88 88) u104 104) u116 116) 120),(R u120 (R (R (R Z2891 u88 88) u104 104) u116 116) 120)⟩⟩,⟨⟨Z267,Z4254,Z267,Z267⟩,⟨Z1358,Z5434,Z1358,Z1358⟩,⟨Z2222,Z6392,Z2222,Z2222⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7203 u88 88),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4560 u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1499 93),Z5666,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2394 45),(R (R Z6530 u28 28) u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3357,(R (R Z7511 u64 64) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z960,Z5182,Z960,Z960⟩,⟨(R u106 Z1755 106),Z6018,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u52 (R u49 Z2578 49) 52),Z6704,(R u52 (R u49 Z2578 49) 52),(R u52 (R u49 Z2578 49) 52)⟩,⟨Z3642,(R (R Z7660 u88 88) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4126,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1193,Z5317,Z1193,Z1193⟩,⟨Z1996,Z6216,Z1996,Z1996⟩,⟨(R u106 Z2982 106),(R Z7008 u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z300,Z4310,Z300,Z300⟩,⟨Z1396,(R Z5485 u103 103),Z1396,Z1396⟩,⟨(R u12 Z2249 12),(R Z6420 u104 104),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7271 u64 64) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4676,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1534 93),Z5758,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u80 Z2480 80),(R Z6566 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3456,Z7534,Z3456,Z3456⟩⟩,⟨⟨(R u52 Z993 52),(R (R Z5211 u15 15) u79 79),(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R Z1813 u103 103),(R Z6054 u88 88),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R u52 Z2649 52) u56 56),(R Z6795 u28 28),(R (R u52 Z2649 52) u56 56),(R (R u52 Z2649 52) u56 56)⟩,⟨Z3722,(R (R Z7704 u28 28) u64 64),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4203 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1254,Z5353,Z1254,Z1254⟩,⟨(R u109 Z2121 109),Z6258,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3015,Z7088,Z3015,Z3015⟩⟩,⟨⟨(R u1 Z414 1),Z4366,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1446,(R Z5543 u103 103),Z1446,Z1446⟩,⟨(R u106 Z2282 106),(R Z6454 u88 88),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3244,(R (R Z7345 u28 28) u104 104),Z3244,Z3244⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5078,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1606,(R Z5906 u88 88),Z1606,Z1606⟩,⟨(R u113 Z2510 113),(R Z6604 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3545,(R (R Z7570 u88 88) u104 104),Z3545,Z3545⟩⟩,⟨⟨(R Z1039 u116 116),(R (R Z5232 u15 15) u79 79),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u52 Z1830 52),Z6090,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u62 Z2751 62),Z6841,(R u62 Z2751 62),(R u62 Z2751 62)⟩,⟨Z3771,(R (R Z7747 u64 64) u104 104),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3847,(R (R Z7816 u64 64) u104 104),(R u65 Z26 65)⟩,⟨Z1120,(R (R Z5259 u15 15) u79 79),Z1120,Z1120⟩,⟨(R u45 Z1873 45),Z6142,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2815 120),(R Z6921 u28 28),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4231 u15 15) u79 79),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1345,(R Z5396 u103 103),Z1345,Z1345⟩,⟨(R u106 Z2187 106),Z6364,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3045,(R Z7145 u104 104),Z3045,Z3045⟩⟩,⟨⟨(R u12 Z521 12),Z4520,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u93 Z1487 93),Z5614,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2328 109),(R Z6498 u28 28),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3321,Z7496,Z3321,Z3321⟩⟩,⟨⟨Z930,Z5148,Z930,Z930⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5990,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2531 49),Z6676,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3615,(R (R Z7636 u28 28) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1155,(R (R Z5284 u15 15) u79 79),Z1155,Z1155⟩,⟨Z1968,Z6184,Z1968,Z1968⟩,⟨(R u113 Z2921 113),(R (R Z6974 u88 88) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z275 72),Z4266,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1378,Z5448,Z1378,Z1378⟩,⟨Z2230,(R Z6398 u64 64),Z2230,Z2230⟩,⟨Z3085,(R Z7207 u104 104),Z3085,Z3085⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4600,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5697,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2420 109),(R Z6538 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3375,(R Z7515 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z970,(R (R Z5196 u15 15) u79 79),Z970,Z970⟩,⟨Z1770,(R Z6026 u64 64),Z1770,Z1770⟩,⟨(R u49 Z2588 49),(R Z6710 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3649,(R Z7668 u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4146,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1198 u88 88),Z5322,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2032,(R Z6232 u64 64),Z2032,Z2032⟩,⟨(R u106 Z2992 106),Z7017,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R Z323 u8 8),Z4320,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1404,Z5500,Z1404,Z1404⟩,⟨(R u12 Z2260 12),Z6432,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7308 u88 88),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z5058 u15 15) u79 79),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1555 29),Z5776,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2492 49),Z6574,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3491,(R Z7538 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z1001,(R (R Z5216 u15 15) u79 79),Z1001,Z1001⟩,⟨Z1818,Z6062,Z1818,Z1818⟩,⟨(R (R u52 Z2653 52) u56 56),(R Z6810 u104 104),(R (R u52 Z2653 52) u56 56),(R (R u52 Z2653 52) u56 56)⟩,⟨Z3739,(R Z7716 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4207 u15 15) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1281 93),Z5360,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2165 106),Z6268,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3023,Z7093,Z3023,Z3023⟩⟩,⟨⟨(R u65 Z446 65),(R Z4390 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1454,(R Z5551 u103 103),Z1454,Z1454⟩,⟨(R u45 Z2305 45),(R (R Z6462 u88 88) u104 104),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3260,(R (R Z7352 u28 28) u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5083,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5950 u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2514 113),(R Z6616 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3560,(R Z7586 u28 28),Z3560,Z3560⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5237 u15 15) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u52 Z1834 52),(R Z6100 u64 64),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u120 Z2763 120),Z6853,(R u120 Z2763 120),(R u120 Z2763 120)⟩,⟨Z3794,(R Z7769 u104 104),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3813,Z7777,(R u1 Z6 1)⟩,⟨(R u93 Z1082 93),(R (R Z5244 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1846,Z6118,Z1846,Z1846⟩,⟨(R u120 Z2776 120),(R Z6861 u104 104),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u12 Z161 12),(R (R Z4214 u15 15) u79 79),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u93 Z1299 93),Z5376,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2175 106),Z6288,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3031,(R (R Z7107 u28 28) u88 88),Z3031,Z3031⟩⟩,⟨⟨(R u12 Z470 12),Z4435,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R Z1464 u76 76),Z5576,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 Z2316 109),(R Z6476 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3297,(R (R Z7376 u64 64) u104 104),Z3297,Z3297⟩⟩,⟨⟨Z907,Z5103,Z907,Z907⟩,⟨Z1645,Z5962,Z1645,Z1645⟩,⟨(R u113 Z2519 113),(R (R Z6626 u64 64) u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3574,(R Z7604 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3857,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1139,(R (R Z5267 u15 15) u79 79),Z1139,Z1139⟩,⟨Z1934,Z6156,Z1934,Z1934⟩,⟨Z2828,Z6949,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4241 u15 15) u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1350,Z5416,Z1350,Z1350⟩,⟨Z2199,Z6374,Z2199,Z2199⟩,⟨Z3050,Z7165,Z3050,Z3050⟩⟩,⟨⟨Z558,Z4536,Z558,Z558⟩,⟨(R u93 Z1492 93),(R Z5627 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z6516 u28 28),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3331,(R Z7502 u88 88),Z3331,Z3331⟩⟩,⟨⟨Z936,Z5162,Z936,Z936⟩,⟨Z1735,(R Z6000 u104 104),Z1735,Z1735⟩,⟨(R u113 Z2556 113),(R Z6688 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3620,(R Z7643 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1167,(R (R Z5298 u15 15) u79 79),Z1167,Z1167⟩,⟨(R Z1974 u104 104),Z6194,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2946,(R (R Z6991 u28 28) u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u72 Z286 72),Z4280,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R Z1385 u28 28),(R Z5465 u103 103),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2237,(R Z6406 u28 28),Z2237,Z2237⟩,⟨Z3097,(R (R Z7240 u28 28) u104 104),Z3097,Z3097⟩⟩,⟨⟨Z618,Z4620,Z618,Z618⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5727 u103 103),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6552,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3427,Z7522,Z3427,Z3427⟩⟩,⟨⟨Z984,(R (R Z5202 u15 15) u79 79),Z984,Z984⟩,⟨Z1788,Z6036,Z1788,Z1788⟩,⟨(R u113 Z2613 113),(R Z6756 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3680,(R (R Z7687 u64 64) u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4190 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1206,Z5331,Z1206,Z1206⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z6245 u88 88),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z3004,(R Z7067 u64 64),Z3004,Z3004⟩⟩,⟨⟨(R u72 Z380 72),Z4334,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1410,Z5522,Z1410,Z1410⟩,⟨(R u106 Z2270 106),Z6442,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7331 u64 64),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z5063 u15 15) u79 79),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1580 93),Z5808,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2501 49),Z6588,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3501,(R Z7544 u104 104),Z3501,Z3501⟩⟩,⟨⟨Z1017,(R (R Z5223 u15 15) u79 79),Z1017,Z1017⟩,⟨Z1823,(R Z6072 u104 104),Z1823,Z1823⟩,⟨(R u113 Z2714 113),(R Z6830 u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3760,Z7737,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3821,(R Z7795 u64 64),(R u65 Z19 65)⟩,⟨Z1096,(R (R Z5249 u15 15) u79 79),Z1096,Z1096⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6128 u28 28),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2801,(R Z6882 u64 64),Z2801,Z2801⟩⟩,⟨⟨(R u72 Z179 72),(R (R Z4219 u15 15) u79 79),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1327,Z5384,Z1327,Z1327⟩,⟨(R u106 Z2179 106),Z6350,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3035,(R (R Z7127 u28 28) u64 64),Z3035,Z3035⟩⟩,⟨⟨(R u106 Z495 106),Z4446,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1473 29),Z5597,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2320 109),(R Z6486 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u120 Z3308 120),(R Z7397 u64 64),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨Z922,Z5122,Z922,Z922⟩,⟨Z1659,Z5976,Z1659,Z1659⟩,⟨(R u52 (R u49 Z2524 49) 52),Z6638,(R u52 (R u49 Z2524 49) 52),(R u52 (R u49 Z2524 49) 52)⟩,⟨Z3591,Z7614,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1143 u88 88),(R (R Z5272 u15 15) u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1943,Z6164,Z1943,Z1943⟩,⟨(R u120 (R (R Z2888 u88 88) u116 116) 120),Z6955,(R u120 (R (R Z2888 u88 88) u116 116) 120),(R u120 (R (R Z2888 u88 88) u116 116) 120)⟩⟩,⟨⟨Z256,(R (R Z4250 u15 15) u79 79),Z256,Z256⟩,⟨Z1355,Z5426,Z1355,Z1355⟩,⟨Z2212,Z6386,Z2212,Z2212⟩,⟨Z3055,(R Z7177 u28 28),Z3055,Z3055⟩⟩,⟨⟨(R Z562 u76 76),Z4554,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1496 93),Z5646,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2384 45),(R Z6524 u28 28),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3351,(R Z7508 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z957,(R Z5169 u103 103),Z957,Z957⟩,⟨Z1750,Z6012,Z1750,Z1750⟩,⟨Z2575,Z6696,Z2575,Z2575⟩,⟨Z3637,(R Z7653 u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4122 u15 15) u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1187,(R (R Z5306 u15 15) u79 79),Z1187,Z1187⟩,⟨Z1984,(R Z6202 u104 104),Z1984,Z1984⟩,⟨(R Z2970 u42 42),(R Z7001 u104 104),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨Z290,Z4296,Z290,Z290⟩,⟨Z1391,(R Z5473 u103 103),Z1391,Z1391⟩,⟨Z2241,Z6414,Z2241,Z2241⟩,⟨(R Z3102 u116 116),(R Z7249 u104 104),(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4639 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1529 93),Z5742,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u80 Z2471 80),Z6560,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3452,Z7528,Z3452,Z3452⟩⟩,⟨⟨Z989,(R (R Z5208 u15 15) u79 79),Z989,Z989⟩,⟨Z1800,Z6048,Z1800,Z1800⟩,⟨(R u113 Z2617 113),(R Z6771 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3697,(R (R Z7697 u28 28) u104 104),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4198 u15 15) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5337,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6252 u28 28),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z3009,Z7085,Z3009,Z3009⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4352,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1441,(R Z5534 u103 103),Z1441,Z1441⟩,⟨Z2276,(R (R Z6449 u28 28) u88 88),Z2276,Z2276⟩,⟨(R Z3237 u61 61),(R (R Z7342 u64 64) u88 88),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z830,(R (R Z5068 u15 15) u79 79),Z830,Z830⟩,⟨(R u93 Z1592 93),(R Z5827 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2507 113),(R Z6598 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3531,Z7559,Z3531,Z3531⟩⟩,⟨⟨(R Z1036 u88 88),(R (R (R Z5227 u15 15) u79 79) u103 103),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1827,Z6084,Z1827,Z1827⟩,⟨Z2734,(R Z6837 u28 28),Z2734,Z2734⟩,⟨Z3765,(R Z7744 u104 104),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R (R Z7802 u64 64) u104 104),(R u65 Z23 65)⟩,⟨Z1111,(R (R Z5255 u15 15) u79 79),Z1111,Z1111⟩,⟨(R (R Z1869 u104 104) u116 116),Z6136,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R Z2808 u56 56),(R Z6905 u88 88),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R Z191 u76 76),(R (R (R Z4224 u15 15) u79 79) u103 103),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1341,(R Z5391 u103 103),Z1341,Z1341⟩,⟨(R u106 Z2184 106),(R Z6358 u28 28),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3042,(R Z7137 u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u106 Z505 106),Z4490,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1484 93),Z5607,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),(R (R Z6492 u64 64) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3318,Z7492,Z3318,Z3318⟩⟩,⟨⟨Z926,Z5142,Z926,Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5984 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),Z6648,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3596,(R (R Z7633 u28 28) u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3876,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1147 u88 88),(R (R Z5279 u15 15) u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1957,Z6178,Z1957,Z1957⟩,⟨(R u120 (R (R (R Z2892 u88 88) u104 104) u116 116) 120),(R Z6970 u64 64),(R u120 (R (R (R Z2892 u88 88) u104 104) u116 116) 120),(R u120 (R (R (R Z2892 u88 88) u104 104) u116 116) 120)⟩⟩,⟨⟨(R Z268 u8 8),Z4256,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1359,(R Z5435 u103 103),Z1359,Z1359⟩,⟨Z2223,Z6394,Z2223,Z2223⟩,⟨Z3079,(R Z7204 u28 28),Z3079,Z3079⟩⟩,⟨⟨(R u12 Z569 12),Z4579,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1501 29),Z5669,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2396 45),(R (R Z6532 u28 28) u64 64),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3359,(R Z7512 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z962,Z5191,Z962,Z962⟩,⟨(R u106 Z1756 106),Z6020,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u52 (R u49 Z2579 49) 52),(R Z6706 u64 64),(R u52 (R u49 Z2579 49) 52),(R u52 (R u49 Z2579 49) 52)⟩,⟨Z3644,(R (R Z7662 u88 88) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z88,Z4130,Z88,Z88⟩,⟨(R Z1195 u88 88),Z5318,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1998,Z6218,Z1998,Z1998⟩,⟨(R u106 Z2986 106),(R Z7009 u104 104),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨Z316,Z4314,Z316,Z316⟩,⟨Z1400,Z5494,Z1400,Z1400⟩,⟨(R u12 Z2251 12),Z6422,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7277 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4682,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R Z1552 u126 126),(R Z5762 u103 103),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R Z2482 u104 104),(R Z6568 u64 64),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3458,Z7535,Z3458,Z3458⟩⟩,⟨⟨Z995,(R (R Z5212 u15 15) u79 79),Z995,Z995⟩,⟨(R Z1814 u103 103),(R Z6056 u88 88),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R u52 Z2650 52) u56 56),(R Z6798 u104 104),(R (R u52 Z2650 52) u56 56),(R (R u52 Z2650 52) u56 56)⟩,⟨Z3729,(R (R Z7705 u28 28) u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4204 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1255 29),(R Z5355 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),Z6260,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3016,Z7090,Z3016,Z3016⟩⟩,⟨⟨(R u1 Z415 1),Z4374,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1448,Z5545,Z1448,Z1448⟩,⟨Z2285,(R Z6456 u88 88),Z2285,Z2285⟩,⟨Z3254,(R Z7346 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5079,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5938,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2511 113),(R Z6610 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3547,(R Z7571 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R (R Z1040 u88 88) u116 116),(R (R Z5234 u15 15) u79 79),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨Z1831,Z6092,Z1831,Z1831⟩,⟨(R u62 Z2752 62),(R Z6847 u64 64),(R u62 Z2752 62),(R u62 Z2752 62)⟩,⟨Z3773,(R Z7753 u64 64),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3848,Z7825,(R u65 Z27 65)⟩,⟨Z1127,(R (R (R Z5260 u15 15) u79 79) u103 103),Z1127,Z1127⟩,⟨(R u109 Z1905 109),Z6144,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2817 120),(R Z6931 u64 64),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4232 u15 15) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1346,Z5403,Z1346,Z1346⟩,⟨(R u106 Z2188 106),Z6366,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3046,(R Z7148 u104 104),Z3046,Z3046⟩⟩,⟨⟨(R u12 Z522 12),(R Z4522 u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1488 93),Z5616,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6500 u28 28),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3325,Z7497,Z3325,Z3325⟩⟩,⟨⟨Z931,Z5152,Z931,Z931⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5992,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),Z6680,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3616,(R (R Z7638 u28 28) u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1158,(R (R (R Z5286 u15 15) u79 79) u103 103),Z1158,Z1158⟩,⟨Z1969,(R Z6186 u88 88),Z1969,Z1969⟩,⟨(R u113 Z2928 113),(R Z6975 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z276 72),Z4273,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1380,Z5458,Z1380,Z1380⟩,⟨Z2233,(R Z6400 u64 64),Z2233,Z2233⟩,⟨Z3088,(R (R Z7227 u28 28) u88 88),Z3088,Z3088⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4602,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1505 29),Z5714,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z6540 u104 104),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3382,(R Z7517 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z971,(R (R Z5197 u15 15) u79 79),Z971,Z971⟩,⟨Z1782,(R Z6028 u64 64),Z1782,Z1782⟩,⟨(R u49 Z2589 49),(R Z6712 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3651,(R Z7669 u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4159 u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1199 u88 88),Z5327,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2035,Z6238,Z2035,Z2035⟩,⟨(R Z2994 u126 126),(R Z7021 u64 64),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R (R Z325 u8 8) u15 15),Z4322,(R (R Z325 u8 8) u15 15),(R (R Z325 u8 8) u15 15)⟩,⟨Z1406,Z5502,Z1406,Z1406⟩,⟨(R u12 Z2261 12),Z6434,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R Z7309 u28 28),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z5059 u15 15) u79 79),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1557 29),Z5778,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2494 49),Z6576,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3495,(R Z7539 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u52 Z1002 52),(R (R Z5217 u15 15) u79 79),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1819,Z6064,Z1819,Z1819⟩,⟨(R (R u52 Z2654 52) u56 56),(R Z6817 u64 64),(R (R u52 Z2654 52) u56 56),(R (R u52 Z2654 52) u56 56)⟩,⟨Z3741,(R Z7725 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4210 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1286 93),Z5363,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2166 106),Z6274,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3026,(R Z7094 u64 64),Z3026,Z3026⟩⟩,⟨⟨(R u65 Z447 65),(R Z4392 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1457,(R Z5560 u103 103),Z1457,Z1457⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R Z6464 u88 88) u104 104),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3261,(R Z7354 u104 104),Z3261,Z3261⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5087,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5954,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2515 113),(R Z6618 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3563,Z7588,Z3563,Z3563⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z5238 u15 15) u79 79),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u52 Z1835 52),Z6106,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u120 Z2764 120),Z6854,(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3795,(R Z7772 u104 104),Z3795,Z3795⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3816,Z7778,(R u1 Z8 1)⟩,⟨(R u93 Z1083 93),(R (R Z5246 u15 15) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1848,Z6120,Z1848,Z1848⟩,⟨Z2779,(R (R Z6862 u64 64) u104 104),Z2779,Z2779⟩⟩,⟨⟨(R Z164 u8 8),(R (R Z4215 u15 15) u79 79),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1304,Z5377,Z1304,Z1304⟩,⟨(R u106 Z2176 106),(R Z6289 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3032,(R (R Z7110 u88 88) u104 104),Z3032,Z3032⟩⟩,⟨⟨(R u12 Z471 12),Z4436,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R Z1465 u76 76),Z5580,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 Z2317 109),(R Z6480 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u120 Z3298 120),(R Z7382 u64 64),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z908,(R Z5107 u103 103),Z908,Z908⟩,⟨(R u80 Z1648 80),Z5966,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2521 113),(R (R Z6628 u64 64) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3575,(R Z7605 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1140,(R (R Z5268 u15 15) u79 79),Z1140,Z1140⟩,⟨Z1936,Z6158,Z1936,Z1936⟩,⟨Z2831,Z6950,Z2831,Z2831⟩⟩,⟨⟨Z244,(R (R Z4242 u15 15) u79 79),Z244,Z244⟩,⟨Z1352,Z5421,Z1352,Z1352⟩,⟨Z2204,Z6376,Z2204,Z2204⟩,⟨Z3051,(R Z7169 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4542,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1493 93),Z5640,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2364 109),(R Z6518 u28 28),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3333,(R Z7503 u88 88),Z3333,Z3333⟩⟩,⟨⟨Z941,Z5164,Z941,Z941⟩,⟨(R Z1736 u42 42),Z6002,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2557 113),Z6690,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3632,(R (R Z7644 u88 88) u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3907 u15 15) u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1170,(R (R Z5300 u15 15) u79 79),Z1170,Z1170⟩,⟨Z1975,Z6196,Z1975,Z1975⟩,⟨(R u62 Z2947 62),Z6992,(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4281 u103 103),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1386,Z5467,Z1386,Z1386⟩,⟨Z2238,(R Z6408 u28 28),Z2238,Z2238⟩,⟨(R Z3099 u116 116),(R Z7241 u28 28),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4626 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5731 u103 103),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6554,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3433,(R Z7523 u104 104),Z3433,Z3433⟩⟩,⟨⟨Z985,(R (R Z5203 u15 15) u79 79),Z985,Z985⟩,⟨Z1789,Z6038,Z1789,Z1789⟩,⟨(R u113 Z2614 113),(R Z6763 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3689,(R Z7688 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4194 u15 15) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1212,(R Z5332 u103 103),Z1212,Z1212⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z6246 u88 88),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z3005,Z7082,Z3005,Z3005⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4336,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1411,(R Z5524 u103 103),Z1411,Z1411⟩,⟨(R u106 Z2271 106),Z6444,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7332 u28 28) u88 88),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z5064 u15 15) u79 79),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1581 93),Z5815,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2502 49),Z6592,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3505,(R (R Z7545 u64 64) u104 104),Z3505,Z3505⟩⟩,⟨⟨Z1018,(R (R Z5224 u15 15) u79 79),Z1018,Z1018⟩,⟨(R u52 Z1824 52),Z6074,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u113 Z2719 113),(R (R Z6831 u28 28) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3762,(R Z7740 u64 64),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R Z7796 u64 64),(R u65 Z20 65)⟩,⟨Z1105,(R (R (R Z5250 u15 15) u79 79) u103 103),Z1105,Z1105⟩,⟨(R Z1866 u104 104),Z6130,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2802,(R Z6883 u64 64),Z2802,Z2802⟩⟩,⟨⟨(R u72 Z180 72),(R (R Z4220 u15 15) u79 79),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1328 u28 28),Z5385,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u106 Z2180 106),Z6352,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3037,Z7128,Z3037,Z3037⟩⟩,⟨⟨Z502,Z4452,Z502,Z502⟩,⟨(R u29 Z1475 29),Z5598,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2321 109),(R Z6488 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u120 Z3310 120),(R Z7489 u88 88),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z923,Z5126,Z923,Z923⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5978,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u52 (R u49 Z2525 49) 52),Z6640,(R u52 (R u49 Z2525 49) 52),(R u52 (R u49 Z2525 49) 52)⟩,⟨Z3593,(R Z7617 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1144 u88 88),(R (R Z5274 u15 15) u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1945 u46 46),(R Z6166 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 (R (R (R Z2889 u88 88) u104 104) u116 116) 120),Z6956,(R u120 (R (R (R Z2889 u88 88) u104 104) u116 116) 120),(R u120 (R (R (R Z2889 u88 88) u104 104) u116 116) 120)⟩⟩,⟨⟨Z264,(R (R Z4251 u15 15) u79 79),Z264,Z264⟩,⟨Z1356,Z5431,Z1356,Z1356⟩,⟨Z2214,Z6388,Z2214,Z2214⟩,⟨(R u52 Z3060 52),(R Z7187 u64 64),(R u52 Z3060 52),(R u52 Z3060 52)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4556,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1497 93),Z5651,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2385 45),(R Z6526 u28 28),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3352,(R Z7509 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z958,(R Z5171 u103 103),Z958,Z958⟩,⟨(R u106 Z1752 106),Z6014,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u52 (R u49 Z2576 49) 52),(R Z6700 u64 64),(R u52 (R u49 Z2576 49) 52),(R u52 (R u49 Z2576 49) 52)⟩,⟨Z3639,(R Z7655 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4123 u15 15) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1191,(R (R Z5311 u15 15) u79 79),Z1191,Z1191⟩,⟨Z1987,(R Z6204 u104 104),Z1987,Z1987⟩,⟨(R u106 Z2975 106),Z7002,(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨Z293,Z4302,Z293,Z293⟩,⟨Z1394,Z5478,Z1394,Z1394⟩,⟨Z2242,Z6416,Z2242,Z2242⟩,⟨(R Z3103 u116 116),(R Z7256 u64 64),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z671,(R Z4640 u103 103),Z671,Z671⟩,⟨(R u93 Z1531 93),Z5746,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2474 80),Z6562,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3454,(R Z7531 u104 104),Z3454,Z3454⟩⟩,⟨⟨Z990,(R (R Z5209 u15 15) u79 79),Z990,Z990⟩,⟨Z1811,Z6050,Z1811,Z1811⟩,⟨(R Z2626 u116 116),(R Z6778 u64 64),(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3704,(R Z7698 u28 28),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4199 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5339,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6254,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z3011,Z7086,Z3011,Z3011⟩⟩,⟨⟨Z406,Z4358,Z406,Z406⟩,⟨Z1443,Z5537,Z1443,Z1443⟩,⟨(R u106 Z2279 106),(R (R Z6450 u28 28) u88 88),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3242,(R Z7343 u28 28),Z3242,Z3242⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5070 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1594 93),Z5854,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2508 113),(R Z6600 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3536,Z7562,Z3536,Z3536⟩⟩,⟨⟨(R (R Z1037 u88 88) u116 116),(R (R Z5229 u15 15) u79 79),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u52 Z1828 52),Z6086,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u62 Z2742 62),Z6839,(R u62 Z2742 62),(R u62 Z2742 62)⟩,⟨Z3767,(R Z7745 u104 104),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3842,(R Z7810 u104 104),(R u65 Z24 65)⟩,⟨Z1114,(R (R Z5257 u15 15) u79 79),Z1114,Z1114⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6138 u104 104),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z2809 u56 56),(R Z6906 u28 28),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z194,(R (R Z4229 u15 15) u79 79),Z194,Z194⟩,⟨Z1343,(R Z5392 u103 103),Z1343,Z1343⟩,⟨(R u106 Z2185 106),(R Z6360 u28 28),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3043,Z7138,Z3043,Z3043⟩⟩,⟨⟨(R Z506 u76 76),Z4502,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1485 93),Z5608,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),(R Z6494 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3319,(R Z7493 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z927,Z5143,Z927,Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5986 u28 28),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2529 49),(R Z6652 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3613,(R (R Z7634 u28 28) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1148,(R (R Z5280 u15 15) u79 79),Z1148,Z1148⟩,⟨Z1960,Z6180,Z1960,Z1960⟩,⟨(R u49 Z2895 49),(R (R Z6971 u28 28) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z270 u8 8),Z4258,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1360,Z5438,Z1360,Z1360⟩,⟨Z2224,Z6396,Z2224,Z2224⟩,⟨Z3082,Z7205,Z3082,Z3082⟩⟩,⟨⟨(R u12 Z574 12),(R Z4590 u103 103),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1502 29),(R Z5681 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2409 109),Z6534,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3372,(R Z7513 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z967,(R (R Z5193 u15 15) u79 79),Z967,Z967⟩,⟨Z1761,Z6022,Z1761,Z1761⟩,⟨(R u49 Z2586 49),(R Z6708 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3645,(R (R Z7663 u88 88) u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4134,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1196 u88 88),(R Z5319 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2001,Z6220,Z2001,Z2001⟩,⟨Z2987,(R Z7011 u104 104),Z2987,Z2987⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z4316,(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1401,Z5496,Z1401,Z1401⟩,⟨(R u12 Z2252 12),Z6424,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7285,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 Z708 80),Z4700,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1553,(R Z5765 u103 103),Z1553,Z1553⟩,⟨(R u49 Z2490 49),(R Z6570 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3488,Z7536,Z3488,Z3488⟩⟩,⟨⟨(R u52 Z996 52),(R (R Z5213 u15 15) u79 79),(R u52 Z996 52),(R u52 Z996 52)⟩,⟨Z1815,(R Z6058 u28 28),Z1815,Z1815⟩,⟨(R (R u52 Z2651 52) u56 56),(R Z6806 u88 88),(R (R u52 Z2651 52) u56 56),(R (R u52 Z2651 52) u56 56)⟩,⟨Z3733,(R (R Z7709 u28 28) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4205 u15 15) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1266 29),Z5357,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2128 109),(R Z6262 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3017,Z7091,Z3017,Z3017⟩⟩,⟨⟨(R u65 Z434 65),Z4386,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1450,Z5548,Z1450,Z1450⟩,⟨(R Z2293 u76 76),(R Z6458 u88 88),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3258,(R Z7348 u28 28),Z3258,Z3258⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5080 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5942,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2512 113),(R Z6612 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3550,(R Z7576 u88 88),Z3550,Z3550⟩⟩,⟨⟨(R (R Z1041 u88 88) u116 116),(R (R Z5235 u15 15) u79 79),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u52 Z1832 52),Z6094,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u62 Z2754 62),(R Z6848 u104 104),(R u62 Z2754 62),(R u62 Z2754 62)⟩,⟨Z3774,Z7761,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3850,Z7844,(R u65 Z28 65)⟩,⟨Z1128,(R (R Z5262 u15 15) u79 79),Z1128,Z1128⟩,⟨(R u109 Z1906 109),Z6150,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2818 120),Z6946,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4234 u15 15) u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1347,Z5405,Z1347,Z1347⟩,⟨Z2189,Z6368,Z2189,Z2189⟩,⟨Z3047,(R (R Z7151 u64 64) u104 104),Z3047,Z3047⟩⟩,⟨⟨Z528,(R Z4524 u103 103),Z528,Z528⟩,⟨(R u93 Z1489 93),Z5620,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),(R (R Z6504 u28 28) u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3326,Z7499,Z3326,Z3326⟩⟩,⟨⟨Z932,Z5156,Z932,Z932⟩,⟨Z1712,Z5994,Z1712,Z1712⟩,⟨(R u113 Z2553 113),Z6682,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3617,(R (R Z7639 u28 28) u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1160,(R (R (R Z5287 u15 15) u79 79) u103 103),Z1160,Z1160⟩,⟨(R Z1971 u104 104),(R Z6188 u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2933 113),(R Z6979 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z277 72),Z4274,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1382 u28 28),Z5459,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2234,(R Z6401 u88 88),Z2234,Z2234⟩,⟨Z3090,(R Z7233 u88 88),Z3090,Z3090⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4604,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1506 29),Z5716,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2435,Z6542,Z2435,Z2435⟩,⟨Z3384,(R Z7518 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z979,(R (R Z5198 u15 15) u79 79),Z979,Z979⟩,⟨Z1783,Z6030,Z1783,Z1783⟩,⟨(R u49 Z2590 49),Z6751,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3671,(R (R Z7672 u64 64) u88 88),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4166,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1200,Z5328,Z1200,Z1200⟩,⟨Z2041,Z6240,Z2041,Z2041⟩,⟨Z2999,Z7029,Z2999,Z2999⟩⟩,⟨⟨(R u72 Z329 72),Z4326,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1407,Z5507,Z1407,Z1407⟩,⟨(R u12 Z2262 12),Z6436,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z7310,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u80 Z713 80),(R (R Z5060 u15 15) u79 79),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u29 Z1564 29),Z5780,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2496 49),Z6582,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3496,(R Z7541 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u52 Z1005 52),(R (R Z5219 u15 15) u79 79),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1820,Z6066,Z1820,Z1820⟩,⟨(R u49 Z2682 49),(R (R Z6818 u28 28) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3756,(R Z7733 u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4211 u15 15) u79 79),Z139,Z139⟩,⟨(R u93 Z1287 93),Z5368,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2170 106),Z6278,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3028,(R Z7099 u104 104),Z3028,Z3028⟩⟩,⟨⟨Z455,Z4410,Z455,Z455⟩,⟨(R Z1460 u76 76),(R Z5563 u103 103),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2313 109),(R Z6466 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3263,(R Z7361 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z883,Z5093,Z883,Z883⟩,⟨Z1639,Z5956,Z1639,Z1639⟩,⟨(R u113 Z2516 113),(R Z6620 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3564,(R Z7589 u104 104),Z3564,Z3564⟩⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z5239 u15 15) u79 79) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1836,Z6108,Z1836,Z1836⟩,⟨Z2770,(R Z6855 u64 64),Z2770,Z2770⟩,⟨Z3797,(R Z7773 u104 104),Z3797,Z3797⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36896 ok36896)
