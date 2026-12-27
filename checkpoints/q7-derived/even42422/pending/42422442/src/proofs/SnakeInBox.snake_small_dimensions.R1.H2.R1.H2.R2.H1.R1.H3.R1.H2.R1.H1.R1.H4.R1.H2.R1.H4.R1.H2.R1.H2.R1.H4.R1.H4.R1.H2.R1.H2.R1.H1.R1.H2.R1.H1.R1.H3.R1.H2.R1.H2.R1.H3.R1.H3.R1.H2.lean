import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s33374 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244397) (lf 127557845188696) (lf 57349)) (node (lf 26940786663461) (lf 918839882200645648) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668906121) (lf 8265105225299742343240) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257833) (lf 1130537662458789992) (lf 15638257833) (lf 15638257833))) (node (node (lf 40134926016521) (lf 774708756306296856) (lf 1098987168514752560) (lf 40134926016521)) (node (lf 26941189349415) (lf 7527136356769936703512) (lf 26941189349415) (lf 26941189349415)) (node (lf 117112149942421) (lf 1044920335097200652) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461525) (lf 7969822176946659196936) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 26939175837705) (lf 963864889196724268) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362543145) (lf 1134993975838097438) (lf 4362543145) (lf 4362543145)) (node (lf 103971162662587912732344344) (lf 1098963531296833558) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3211529) (lf 9002902897670079692812) (lf 3211529) (lf 3211529))) (node (node (lf 119309428007063) (lf 138551552344142) (lf 119309428007063) (lf 119309428007063)) (node (lf 1663171) (lf 9298077842039919706156) (lf 1663171) (lf 1663171)) (node (lf 1153045214564942040) (lf 108862053597232) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375425) (lf 101165136543766) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597587) (lf 3219847) (lf 17181868148) (lf 1597587)) (node (lf 31339370061833) (lf 1135019264605519888) (lf 31339370061833) (lf 31339370061833)) (node (lf 1495254455082844172) (lf 9298167937122211463254) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 16980484331) (lf 7231754255613330292744) (lf 16980484331) (lf 16980484331))) (node (node (lf 900812293645844612) (lf 963853888912908312) (lf 1153056756886061112) (lf 900812293645844612)) (node (lf 8781505959233624260750) (lf 1134990677303214104) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 747682759824424974) (lf 1761367) (lf 1761367)) (node (lf 7986815033) (lf 78074720927756) (lf 7986815033) (lf 7986815033))) (node (node (lf 5704458261) (lf 963865983540813870) (lf 5704458261) (lf 5704458261)) (node (lf 2056381) (lf 783718699374067752) (lf 2056381) (lf 2056381)) (node (lf 680011) (lf 15570526312) (lf 680011) (lf 680011)) (node (lf 3375385) (lf 127552879132686) (lf 3375385) (lf 3375385))) (node (node (lf 2326548) (lf 774702701744422928) (lf 2326548) (lf 2326548)) (node (lf 8412670170696942895236) (lf 9298023799943902789678) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 1130512370469748792) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 9076897045045469675542) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221568645) (lf 107212584452112) (lf 7969876235535350530084) (lf 13221568645)) (node (lf 1044936279962468516) (lf 7526983234382605828120) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12322848423038629232654) (lf 1130504670667014152) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 13503516619794991923246) (lf 6789077433839769534472) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3020038157) (lf 918841536971112478) (lf 9002983994349209714758) (lf 3020038157)) (node (lf 1990835) (lf 6420241643651337650206) (lf 1990835) (lf 1990835)) (node (lf 135804653084887) (lf 747682760227078164) (lf 135804653084887) (lf 135804653084887)) (node (lf 25502392428) (lf 101164465455116) (lf 25502392428) (lf 25502392428))) (node (node (lf 10256777031044682629126) (lf 1008911876090232867) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362592303) (lf 918826688195428392) (lf 4362592303) (lf 4362592303)) (node (lf 9224371956932425629850) (lf 882795697320525860) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522847) (lf 8560262105793049591822) (lf 3522847) (lf 3522847))) (node (node (lf 1351843) (lf 86866653331472) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 8265105211006091182126) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 1071964473856475204) (lf 15906676933) (lf 15906676933)) (node (lf 3424597) (lf 135251071254566) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4764917767) (lf 112155286593552) (lf 8707836071577133973542) (lf 4764917767)) (node (lf 59926672416805) (lf 7379472332187444281368) (lf 59926672416805) (lf 59926672416805)) (node (lf 8929188018558074372242) (lf 1130484879725854732) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986913395) (lf 7305649318299359805448) (lf 7986913395) (lf 7986913395))) (node (node (lf 43432789811215) (lf 92369916117032) (lf 1153056760107286632) (lf 43432789811215)) (node (lf 16577405095) (lf 7379562407478526738462) (lf 16577405095) (lf 16577405095)) (node (lf 5973401685) (lf 1130537656821645332) (lf 5973401685) (lf 5973401685)) (node (lf 141304224555201) (lf 1153011673955860492) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 48929945346069) (lf 1135017068199903304) (lf 48929945346069) (lf 48929945346069)) (node (lf 175926223028272) (lf 9297942734051098345516) (lf 175926223028272) (lf 175926223028272)) (node (lf 6375989279) (lf 891803996086911014) (lf 6375989279) (lf 6375989279)) (node (lf 3359023) (lf 135249863294996) (lf 3359023) (lf 3359023))) (node (node (lf 1368103) (lf 900814488306286608) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 1008911876090347584) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 1107994370387132486) (lf 16040927463) (lf 16040927463)) (node (lf 3408225) (lf 129754720993336) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138821) (lf 3211631) (lf 17181638744) (lf 1138821)) (node (lf 31339370061863) (lf 1008911876090232848) (lf 31339370061863) (lf 31339370061863)) (node (lf 99740291179273090748661770) (lf 1135019264605536332) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449976939) (lf 1071986464089030764) (lf 7449976939) (lf 7449976939))) (node (node (lf 79791760605864921497911300) (lf 864780748853870616) (lf 1071975465952673840) (lf 79791760605864921497911300)) (node (lf 61026184060943) (lf 8265006119719660945432) (lf 61026184060943) (lf 61026184060943)) (node (lf 134704738771141) (lf 1071941932861472780) (lf 134704738771141) (lf 134704738771141)) (node (lf 134706416615636) (lf 7969876220142187741192) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1225005488064806920) (lf 1008913530458210348) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 12953526425) (lf 9298122870339612098590) (lf 12953526425) (lf 12953526425)) (node (lf 123709622509721) (lf 11141341222) (lf 123709622509721) (lf 123709622509721)) (node (lf 3358987) (lf 8781623033578455236620) (lf 3358987) (lf 3358987))) (node (node (lf 119309428007049) (lf 1135023665269669972) (lf 119309428007049) (lf 119309428007049)) (node (lf 42336097181701) (lf 1135001672419491884) (lf 42336097181701) (lf 42336097181701)) (node (lf 1925349) (lf 127553751547952) (lf 1925349) (lf 1925349)) (node (lf 3506497) (lf 127553416003606) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409359877) (lf 3441021) (lf 7305658340891777351716) (lf 1409359877)) (node (lf 89464347826477860678565896) (lf 138546787237904) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 15906480325) (lf 1130481580922486792) (lf 15906480325) (lf 15906480325)) (node (lf 15906676909) (lf 1152998479547695112) (lf 15906676909) (lf 15906676909))) (node (node (lf 1006739467) (lf 1134996726496591896) (lf 1153030369411907652) (lf 1006739467)) (node (lf 35737416622121) (lf 8265105198911463276568) (lf 35737416622121) (lf 35737416622121)) (node (lf 47834326425623) (lf 1130512367651176462) (lf 47834326425623) (lf 47834326425623)) (node (lf 7852466233) (lf 7969633027961332547596) (lf 7852466233) (lf 7852466233))) (node (node (lf 117108257235091) (lf 1135002774548742190) (lf 117108257235091) (lf 117108257235091)) (node (lf 2056383) (lf 7527136365566029725736) (lf 2056383) (lf 2056383)) (node (lf 1810635) (lf 15973179502) (lf 1810635) (lf 1810635)) (node (lf 3522841) (lf 17181032462) (lf 3522841) (lf 3522841))) (node (node (lf 1288081174635470870) (lf 918817891967762448) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 43435608825863) (lf 8265042160611307880494) (lf 43435608825863) (lf 43435608825863)) (node (lf 7047258149) (lf 1130534360702631992) (lf 7047258149) (lf 7047258149)) (node (lf 3375437) (lf 108862657576996) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11074183301) (lf 107213658325008) (lf 1153040262869221412) (lf 11074183301)) (node (lf 1044936279962452104) (lf 8264852997332330070040) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1843405) (lf 1130512367248523272) (lf 1843405) (lf 1843405)) (node (lf 16040960233) (lf 91268592222216) (lf 16040960233) (lf 16040960233))) (node (node (lf 81000834017446539126980612) (lf 963857187447791646) (lf 9076843028238220197958) (lf 81000834017446539126980612)) (node (lf 7852154901) (lf 774706002561171486) (lf 7852154901) (lf 7852154901)) (node (lf 135804250415255) (lf 828747553519894548) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445872513900345131228) (lf 127552744914956) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10268893319) (lf 1135012670153392192) (lf 10268893319) (lf 10268893319)) (node (lf 516143) (lf 8265096200508301541416) (lf 516143) (lf 516143)) (node (lf 16980353237) (lf 972867689868099620) (lf 16980353237) (lf 16980353237)) (node (lf 3309861) (lf 6789077440436839301140) (lf 3309861) (lf 3309861))) (node (node (lf 1351717) (lf 1134993975837704208) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 900825483825446976) (lf 57730333745223) (lf 57730333745223)) (node (lf 15369543845) (lf 140750642962500) (lf 15369543845) (lf 15369543845)) (node (lf 3408215) (lf 13288128560) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11208302727) (lf 116561319460880) (lf 1153055656166457382) (lf 11208302727)) (node (lf 11068532859376786292748) (lf 7895981166252251250712) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 64327403610181) (lf 738675560435449868) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880275) (lf 1153011673687425032) (lf 16577880275) (lf 16577880275))) (node (node (lf 81605370723237347941498886) (lf 1008913530189774888) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1107989974287270054) (lf 7896071241543333707806) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 53332287348761) (lf 738675561106538518) (lf 53332287348761) (lf 53332287348761)) (node (lf 3187075) (lf 1153012773467504652) (lf 3187075) (lf 3187075))) (node (node (lf 31337759285257) (lf 954875284275494988) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115624304824) (lf 7822284272944942678060) (lf 106115624304824) (lf 106115624304824)) (node (lf 14967038111) (lf 1044926383417786406) (lf 14967038111) (lf 14967038111)) (node (lf 3178801) (lf 9002758786880050085908) (lf 3178801) (lf 3178801))) (node (node (lf 10847144904496058220550) (lf 963864884028997648) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128107668906183) (lf 9298113881832055013440) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577847527) (lf 1130531064315183192) (lf 16577847527) (lf 16577847527)) (node (lf 3514795) (lf 17181376568) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3342703) (lf 135255500439656) (lf 1138823)) (node (lf 57728185999399) (lf 954873077803057168) (lf 57728185999399) (lf 57728185999399)) (node (lf 1053954476615417994) (lf 9298167931624653324364) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943819) (lf 1130537662861443182) (lf 16040943819) (lf 16040943819))) (node (node (lf 92919001325703) (lf 900827138058944536) (lf 140753058463792) (lf 92919001325703)) (node (lf 91277957943850287122137102) (lf 9298059816646293913624) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510330671253) (lf 1107970729880502284) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986798679) (lf 8560181037701221892104) (lf 7986798679) (lf 7986798679))) (node (node (lf 10134659219) (lf 864786796906020910) (lf 10134659219) (lf 10134659219)) (node (lf 516147) (lf 7379472340983537303592) (lf 516147) (lf 516147)) (node (lf 119311307448473) (lf 12349300792) (lf 119311307448473) (lf 119311307448473)) (node (lf 3244303) (lf 1153056753933271052) (lf 3244303) (lf 3244303))) (node (node (lf 7969822186296669536392) (lf 1135024764781297750) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 97926681115943859833552900) (lf 9298122878036193493036) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 130852286480432) (lf 1925351) (lf 1925351)) (node (lf 3195205) (lf 1098960780235505686) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483134469) (lf 3359103) (lf 9002758795676143108132) (lf 2483134469)) (node (lf 101716168335497) (lf 1008923970718318608) (lf 101716168335497) (lf 101716168335497)) (node (lf 8707854107422429315212) (lf 10402988040) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590605) (lf 8559928836122088685576) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13624254603) (lf 774708756708950046) (lf 9002983993249698086980) (lf 13624254603)) (node (lf 26941055115281) (lf 6420223629252828135454) (lf 26941055115281) (lf 26941055115281)) (node (lf 103367511432038939215151174) (lf 1062934733740933134) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1693418338057388088) (lf 6051198665889813790732) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 116558434312338) (lf 900827140743299136) (lf 116558434312338) (lf 116558434312338)) (node (lf 1400987) (lf 8265006128515753967656) (lf 1400987) (lf 1400987)) (node (lf 1827019) (lf 16510050422) (lf 1827019) (lf 1827019)) (node (lf 3473693) (lf 1062927584633159694) (lf 3473693) (lf 3473693))) (node (node (lf 999886538786652302) (lf 1008889885857349648) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 98531217821732469624815622) (lf 7896125293534955274286) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 891820488761327684) (lf 7852564549) (lf 7852564549)) (node (lf 3490125) (lf 134151425392676) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1006706695) (lf 95668450738192) (lf 972868784883105830) (lf 1006706695)) (node (lf 15772000427) (lf 7084306412609045069848) (lf 15772000427) (lf 15772000427)) (node (lf 5839167571) (lf 1062934733338279944) (lf 5839167571) (lf 5839167571)) (node (lf 1958121) (lf 108860778528776) (lf 1958121) (lf 1958121))) (node (node (lf 112159649513604) (lf 774711505823563816) (lf 8781695132953935151192) (lf 112159649513604)) (node (lf 7852040213) (lf 9297933719155262193694) (lf 7852040213) (lf 7852040213)) (node (lf 9076798002144061571270) (lf 891797948303196180) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9335178535360133824700) (lf 17181016076) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14429642899) (lf 109956397858883) (lf 14429642899) (lf 14429642899)) (node (lf 12953575583) (lf 9298167911833444024360) (lf 12953575583) (lf 12953575583)) (node (lf 6510338135) (lf 1130533259848810532) (lf 6510338135) (lf 6510338135)) (node (lf 3260711) (lf 9932505108) (lf 3260711) (lf 3260711))) (node (node (lf 125905692598437) (lf 900812289282998288) (lf 125905692598437) (lf 125905692598437)) (node (lf 48933166948361) (lf 9298059838636526469184) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986815079) (lf 1044943975603830854) (lf 7986815079) (lf 7986815079)) (node (lf 3359067) (lf 15972810800) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13355835527) (lf 123151745048592) (lf 1071957873766367280) (lf 13355835527)) (node (lf 130303739076749) (lf 7379481339386699038744) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308436063486623812) (lf 137998104920076) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007157) (lf 8560036922513145774088) (lf 2007157) (lf 2007157))) (node (node (lf 86871016292486) (lf 864785690750451747) (lf 86871016292486) (lf 86871016292486)) (node (lf 1107989973884518550) (lf 7822320294045380313118) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 6510288981) (lf 882790749182656534) (lf 6510288981) (lf 6510288981)) (node (lf 3293443) (lf 1153022669072302092) (lf 3293443) (lf 3293443))) (node (node (lf 10330428896601853558792) (lf 1008918479804039244) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 140750441922744) (lf 900814488709169196) (lf 140750441922744) (lf 140750441922744)) (node (lf 193520556818520) (lf 1071947981182058534) (lf 193520556818520) (lf 193520556818520)) (node (lf 3326257) (lf 7969822183543728963604) (lf 3326257) (lf 3326257))) (node (node (lf 127005338443943) (lf 900815587817930768) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638012101) (lf 7822338331533634011208) (lf 15638012101) (lf 15638012101)) (node (lf 16577781927) (lf 1130537661385048152) (lf 16577781927) (lf 16577781927)) (node (lf 3309923) (lf 134153572876356) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1204363) (lf 3408249) (lf 17181802604) (lf 1204363)) (node (lf 57727649128485) (lf 112155421147152) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928551661581) (lf 1135024762163740750) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 140754334679156) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 110511187370117) (lf 107212584894488) (lf 7969876246530466807864) (lf 110511187370117)) (node (lf 1071961176664260774) (lf 8265060162915189489688) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9003002018649834406036) (lf 698140415144149006) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986913385) (lf 9076770936559321677832) (lf 7986913385) (lf 7986913385))) (node (node (lf 1220629) (lf 918829992434565166) (lf 1220629) (lf 1220629)) (node (lf 1564861) (lf 7895981175048344272936) (lf 1564861) (lf 1564861)) (node (lf 977398781112287384) (lf 13288824902) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3162391) (lf 101164599672846) (lf 3162391) (lf 3162391))) (node (node (lf 1269907) (lf 1135030259721961539) (lf 1269907) (lf 1269907)) (node (lf 117111747289221) (lf 864786791201767470) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 17181925424) (lf 1925315) (lf 1925315)) (node (lf 3162439) (lf 9002902903167637831702) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630814725) (lf 3473791) (lf 1044925280483147812) (lf 4630814725)) (node (lf 128105521160357) (lf 6346391613663047041048) (lf 128105521160357) (lf 128105521160357)) (node (lf 61029271330887) (lf 747682759421771784) (lf 61029271330887) (lf 61029271330887)) (node (lf 1957999) (lf 6789068426640514777096) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 878307491057238046) (lf 1153049061109858372) (lf 7453250302387237781643)) (node (lf 11215841098488869093392) (lf 756691604051656734) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441748167) (lf 698140415546802196) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056427) (lf 1153003977374351372) (lf 2056427) (lf 2056427))) (node (node (lf 1237015) (lf 105558351306816) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 7822320299542938452008) (lf 12953559213) (lf 12953559213)) (node (lf 2056403) (lf 747687708499165220) (lf 2056403) (lf 2056403)) (node (lf 3408159) (lf 7969876223440722624526) (lf 3408159) (lf 3408159))) (node (node (lf 303139) (lf 783713199668314128) (lf 303139) (lf 303139)) (node (lf 963880284776317062) (lf 1008901980485697582) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443580645) (lf 1044942876092203076) (lf 16443580645) (lf 16443580645)) (node (lf 3457359) (lf 101166210285606) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1543626759) (lf 107215269134352) (lf 8560118003799113007142) (lf 1543626759)) (node (lf 1417261) (lf 8264898033328603856920) (lf 1417261) (lf 1417261)) (node (lf 16309199059) (lf 1130538755527983112) (lf 16309199059) (lf 16309199059)) (node (lf 2105581) (lf 135249057988616) (lf 2105581) (lf 2105581))) (node (node (lf 112161729912964) (lf 878307491728326696) (lf 1153051261475323992) (lf 112161729912964)) (node (lf 1387172460662915092) (lf 7822203200455068467230) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 9076798002144061472918) (lf 1130531059751780372) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 210014103650366) (lf 7969732107153134878732) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 7895918115861830975622) (lf 963880277192015939) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1581121) (lf 783720898397323308) (lf 1581121) (lf 1581121)) (node (lf 6376054863) (lf 137999849750566) (lf 6376054863) (lf 6376054863)) (node (lf 3375405) (lf 118757188632596) (lf 3375405) (lf 3375405))) (node (node (lf 1026915284316102818) (lf 1008898681950502928) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12101532535098123534344) (lf 8265060184905422045248) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7449927751) (lf 1071965573368102982) (lf 7449927751) (lf 7449927751)) (node (lf 3490139) (lf 107764488110136) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1122313) (lf 138549404860432) (lf 1044942872669356080) (lf 1122313)) (node (lf 1062952877763674252) (lf 7895990173451506008088) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119311307530437) (lf 891797947766325260) (lf 119311307530437) (lf 119311307530437)) (node (lf 958549) (lf 972852292208689160) (lf 958549) (lf 958549))) (node (node (lf 783713206178758790) (lf 918841537910636588) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 532537) (lf 8265060166213724373022) (lf 532537) (lf 532537)) (node (lf 5973385241) (lf 1044920335768289302) (lf 5973385241) (lf 5973385241)) (node (lf 3482023) (lf 8707745985290935238668) (lf 3482023) (lf 3482023))) (node (node (lf 84122774184073) (lf 117660831105102) (lf 84122774184073) (lf 84122774184073)) (node (lf 614467) (lf 918828887218683948) (lf 614467) (lf 614467)) (node (lf 17248821471) (lf 140754334040102) (lf 17248821471) (lf 17248821471)) (node (lf 3391803) (lf 8560181044298291658772) (lf 3391803) (lf 3391803))) (node (node (lf 11745419399) (lf 963865983540641808) (lf 11745419399) (lf 11745419399)) (node (lf 128106595131529) (lf 1135017065582280776) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047258185) (lf 1130533264412213352) (lf 7047258185) (lf 7047258185)) (node (lf 3228009) (lf 127556637229126) (lf 3228009) (lf 3228009)))))) (node (node (node (node (node (lf 90117) (lf 3309933) (lf 130856380121176) (lf 90117)) (node (lf 31338833174565) (lf 105558351282192) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262138234951729288) (lf 9298122893429356281928) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241449) (lf 1108013062084804712) (lf 15638241449) (lf 15638241449))) (node (node (lf 40134926082057) (lf 878296495538143256) (lf 140750776483888) (lf 40134926082057)) (node (lf 61026184060971) (lf 864774696573861912) (lf 61026184060971) (lf 61026184060971)) (node (lf 121510599237829) (lf 1130531059214909452) (lf 121510599237829) (lf 121510599237829)) (node (lf 1135041812513980628) (lf 8560117987306438590472) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10035244958226898321416) (lf 963864884029186092) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 4362543129) (lf 8265096195010743402526) (lf 4362543129) (lf 4362543129)) (node (lf 123709622509781) (lf 1130537656955863062) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227913) (lf 1153030365653811212) (lf 3227913) (lf 3227913))) (node (node (lf 101715094446217) (lf 963886874261880899) (lf 101715094446217) (lf 101715094446217)) (node (lf 1728707) (lf 954857684640317484) (lf 1728707) (lf 1728707)) (node (lf 876647) (lf 138001997414448) (lf 876647) (lf 876647)) (node (lf 3408193) (lf 107762206408726) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 17181884534) (lf 7158066364012550996100)) (node (lf 57728186064937) (lf 116553870327824) (lf 57728186064937) (lf 57728186064937)) (node (lf 13758980293) (lf 698134917183275016) (lf 13758980293) (lf 13758980293)) (node (lf 15906726061) (lf 7305541231908302716936) (lf 15906726061) (lf 15906726061))) (node (node (lf 7379454317793297612932) (lf 1008889885857439768) (lf 7969885260326791331908) (lf 7379454317793297612932)) (node (lf 26941189365801) (lf 7896161310237346398232) (lf 26941189365801) (lf 26941189365801)) (node (lf 65426915254343) (lf 85221681004558) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986683961) (lf 6051171644292049518604) (lf 7986683961) (lf 7986683961))) (node (node (lf 5704458261) (lf 1008901980485435427) (lf 5704458261) (lf 5704458261)) (node (lf 1564851) (lf 7822203205952626606120) (lf 1564851) (lf 1564851)) (node (lf 190221820510282) (lf 16846225512) (lf 190221820510282) (lf 190221820510282)) (node (lf 3408153) (lf 129751902421006) (lf 3408153) (lf 3408153))) (node (node (lf 2326540) (lf 783709901133381648) (lf 2326540) (lf 2326540)) (node (lf 8412670172895966150788) (lf 7527172397661583638574) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315726437) (lf 1130522266074546232) (lf 7315726437) (lf 7315726437)) (node (lf 3408201) (lf 91270471270436) (lf 3408201) (lf 3408201)))) (node (node (node (lf 10000375941) (lf 89620801110032) (lf 8560181053094384680996) (lf 10000375941)) (node (lf 1044928033423917192) (lf 711652309242986520) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12322920488879339945998) (lf 882790748243132424) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040943791) (lf 7969669054559328321544) (lf 16040943791) (lf 16040943791))) (node (node (lf 5167521805) (lf 86866653634590) (lf 9076770970644182138950) (lf 5167521805)) (node (lf 3825623077) (lf 7084324430306089467934) (lf 3825623077) (lf 3825623077)) (node (lf 122610110881943) (lf 1130494775867523092) (lf 122610110881943) (lf 122610110881943)) (node (lf 208915598835820) (lf 107761535320076) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 10268893331) (lf 1008911880586788928) (lf 10268893331) (lf 10268893331)) (node (lf 4362592287) (lf 8265060171711282511912) (lf 4362592287) (lf 4362592287)) (node (lf 15101305045) (lf 1130511269615927332) (lf 15101305045) (lf 15101305045)) (node (lf 3178789) (lf 8707836058382994440206) (lf 3178789) (lf 3178789))) (node (node (lf 1368227) (lf 954849988058529808) (lf 1368227) (lf 1368227)) (node (lf 48933166964805) (lf 9298122879135705120814) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676901) (lf 1130534361507938372) (lf 15906676901) (lf 15906676901)) (node (lf 3473749) (lf 17181229094) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4765048839) (lf 112163272884240) (lf 8781623047872106397734) (lf 4765048839)) (node (lf 59926672416781) (lf 7527046284777389129752) (lf 59926672416781) (lf 59926672416781)) (node (lf 1744981) (lf 698140415009931276) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 7969732104954111623176) (lf 16577896691) (lf 16577896691))) (node (node (lf 43433863553039) (lf 954870334661230632) (lf 1153056760912593012) (lf 43433863553039)) (node (lf 16577405079) (lf 7527136360068471586846) (lf 16577405079) (lf 16577405079)) (node (lf 48934106603545) (lf 140754333892628) (lf 48934106603545) (lf 48934106603545)) (node (lf 17248821441) (lf 7305658327697637818380) (lf 17248821441) (lf 17248821441))) (node (node (lf 31337759301641) (lf 1135017065582231619) (lf 31337759301641) (lf 31337759301641)) (node (lf 175926222979120) (lf 7379562415175108132908) (lf 175926222979120) (lf 175926222979120)) (node (lf 778271) (lf 1130512369261789222) (lf 778271) (lf 778271)) (node (lf 3408175) (lf 17181081620) (lf 3408175) (lf 3408175))) (node (node (lf 10846892702916925472774) (lf 918828887084204048) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14564270279) (lf 1135012667535769664) (lf 14564270279) (lf 14564270279)) (node (lf 16577798375) (lf 1130538759688732742) (lf 16577798375) (lf 16577798375)) (node (lf 3440993) (lf 130854232637496) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204357) (lf 3244399) (lf 129757942218856) (lf 1204357)) (node (lf 26940786663433) (lf 1135012667535654928) (lf 26940786663433) (lf 26940786663433)) (node (lf 15772262603) (lf 8265096220299510841420) (lf 15772262603) (lf 15772262603)) (node (lf 7449960523) (lf 1130534364192292972) (lf 7449960523) (lf 7449960523))) (node (node (lf 79791760605869319544422404) (lf 864774695835664408) (lf 1098997064119550000) (lf 79791760605869319544422404)) (node (lf 61026049777679) (lf 9298023787849274884120) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311307415701) (lf 1130534357749841932) (lf 119311307415701) (lf 119311307415701)) (node (lf 138554908639444) (lf 8560172030501967134728) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 1225005488064790536) (lf 1135001675037114412) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 12416524441) (lf 9298167906335885885470) (lf 12416524441) (lf 12416524441)) (node (lf 119311441666201) (lf 16845684774) (lf 119311441666201) (lf 119311441666201)) (node (lf 3178765) (lf 1153040261258608652) (lf 3178765) (lf 3178765))) (node (node (lf 828746454143238280) (lf 1135023662652096579) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 97926681115943860034904130) (lf 8265096202707324796972) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990885) (lf 138004279394352) (lf 1990885) (lf 1990885)) (node (lf 3522881) (lf 134150485868566) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483101701) (lf 3473789) (lf 7969741127546529169444) (lf 2483101701)) (node (lf 101716168335525) (lf 963886874261880848) (lf 101716168335525) (lf 101716168335525)) (node (lf 13758931085) (lf 698139315229851656) (lf 13758931085) (lf 13758931085)) (node (lf 16980484301) (lf 78074452492296) (lf 16980484301) (lf 16980484301))) (node (node (lf 5033287691) (lf 1134990677303123992) (lf 8560262135479863541828) (lf 5033287691)) (node (lf 26941189333009) (lf 9298122867041077215256) (lf 26941189333009) (lf 26941189333009)) (node (lf 65426781003799) (lf 972862741193359374) (lf 65426781003799) (lf 65426781003799)) (node (lf 7047159865) (lf 8707502790911056789516) (lf 7047159865) (lf 7047159865))) (node (node (lf 117108257235077) (lf 1135014320159031342) (lf 117108257235077) (lf 117108257235077)) (node (lf 1466539) (lf 864783492666884136) (lf 1466539) (lf 1466539)) (node (lf 2056413) (lf 16846274670) (lf 2056413) (lf 2056413)) (node (lf 3375389) (lf 7969741115451901263886) (lf 3375389) (lf 3375389))) (node (node (lf 1288081174635470862) (lf 83568118398992) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 56630687948871) (lf 9298059828740921819182) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852630117) (lf 1130537659237564472) (lf 7852630117) (lf 7852630117)) (node (lf 3391821) (lf 118758262374436) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221666949) (lf 94568939094032) (lf 1153049058962374692) (lf 13221666949)) (node (lf 3154485291) (lf 9297870665461944008728) (lf 3154485291) (lf 3154485291)) (node (lf 1843401) (lf 1130522262853320712) (lf 1843401) (lf 1843401)) (node (lf 17248936173) (lf 9127198728) (lf 17248936173) (lf 17248936173))) (node (node (lf 112711552835723) (lf 963877533244899358) (lf 1153051260267364422) (lf 112711552835723)) (node (lf 3825508373) (lf 7822194193255813709854) (lf 3825508373) (lf 3825508373)) (node (lf 135804116164807) (lf 1130504671472320532) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513900345131196) (lf 129751768203276) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14429659287) (lf 1135014321366990912) (lf 14429659287) (lf 14429659287)) (node (lf 516127) (lf 9298113868637915480104) (lf 516127) (lf 516127)) (node (lf 16980353229) (lf 1130522264732368932) (lf 16980353229) (lf 16980353229)) (node (lf 3162407) (lf 7969669061156398088212) (lf 3162407) (lf 3162407))) (node (node (lf 3020234789) (lf 774711497837576208) (lf 3020234789) (lf 3020234789)) (node (lf 48933166964745) (lf 7822320312737077985344) (lf 48933166964745) (lf 48933166964745)) (node (lf 9003074085041038983332) (lf 140754334285892) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424599) (lf 14496235568) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13355786375) (lf 117653515821072) (lf 882806686598234160) (lf 13355786375)) (node (lf 11068532857727317475340) (lf 8264916047727113371672) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48933972254741) (lf 1130493675819008012) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880243) (lf 6789149491433807593480) (lf 16577880243) (lf 16577880243))) (node (node (lf 96217938911371) (lf 1134999476013858856) (lf 96217938911371) (lf 96217938911371)) (node (lf 1107989974287270038) (lf 8265006123018195828766) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 5973401673) (lf 747682760361295894) (lf 5973401673) (lf 5973401673)) (node (lf 3195139) (lf 972854491231944716) (lf 3195139) (lf 3195139))) (node (node (lf 48929945329673) (lf 963882476215304259) (lf 48929945329673) (lf 48929945329673)) (node (lf 1153027620231151800) (lf 7896071249239915102252) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1843297) (lf 1130531060959739942) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 828743699055116308) (lf 3211569) (lf 3211569))) (node (node (lf 10847144907794593103878) (lf 1008900880973791248) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119310502125705) (lf 8265105220901695832128) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911047) (lf 1130533263338471512) (lf 16040911047) (lf 16040911047)) (node (lf 3539297) (lf 108864805060676) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 17181769832) (lf 1204359)) (node (lf 57727112241161) (lf 963880277192015888) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 963886874261880910) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 1130538762373087342) (lf 15772246187) (lf 15772246187))) (node (node (lf 110511187370119) (lf 918823944382414872) (lf 140753461166128) (lf 110511187370119)) (node (lf 91277957943849737030778894) (lf 918817892102406168) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134704470204565) (lf 140747891376140) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880279) (lf 9076689871766028861448) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161191059) (lf 864786790463569966) (lf 14161191059) (lf 14161191059)) (node (lf 516139) (lf 7527046293573482151976) (lf 516139) (lf 516139)) (node (lf 123709622395033) (lf 16845832248) (lf 123709622395033) (lf 123709622395033)) (node (lf 3408145) (lf 81373390077966) (lf 3408145) (lf 3408145))) (node (node (lf 972878684850667656) (lf 1135024762163740739) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 117111747322053) (lf 9298167914032467279916) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990887) (lf 138004682096688) (lf 1990887) (lf 1990887)) (node (lf 3227973) (lf 140747555078166) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630618117) (lf 3383707) (lf 1153012775078117412) (lf 4630618117)) (node (lf 128105521160359) (lf 1135024762163740688) (lf 128105521160359) (lf 128105521160359)) (node (lf 61028197556295) (lf 16845438984) (lf 61028197556295) (lf 61028197556295)) (node (lf 130307497500845) (lf 1152999579059339272) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11476787339) (lf 878296495940796446) (lf 9076770969544670511172) (lf 11476787339)) (node (lf 35737416605713) (lf 7084306415907579953182) (lf 35737416605713) (lf 35737416605713)) (node (lf 103366625961301253300994070) (lf 1071941932995690510) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1693417238545760312) (lf 666609713886167052) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 954846693886673028) (lf 918839888039215168) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 2056363) (lf 9298023796645367906344) (lf 2056363) (lf 2056363)) (node (lf 2056415) (lf 16846340214) (lf 2056415) (lf 2056415)) (node (lf 3490077) (lf 1098956382188994574) (lf 3490077) (lf 3490077))) (node (node (lf 999903581552459926) (lf 1134990677302771728) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 98531217821735768159698950) (lf 8265060175009817395246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564517) (lf 1130512371275055172) (lf 7852564517) (lf 7852564517)) (node (lf 3539277) (lf 135250937036836) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1543577607) (lf 105557411520528) (lf 1044926379994775590) (lf 1543577607)) (node (lf 11745452171) (lf 7379454317788934766616) (lf 11745452171) (lf 11745452171)) (node (lf 7718215763) (lf 1130533257969762312) (lf 7718215763) (lf 7718215763)) (node (lf 2105583) (lf 118756383326216) (lf 2105583) (lf 2105583))) (node (node (lf 918828891447050372) (lf 783718705078321192) (lf 9003056061838852423768) (lf 918828891447050372)) (node (lf 1387139474911428628) (lf 7084333437505344225310) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 8191327264458147414166) (lf 972862741596012564) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986864191) (lf 738667307924226060) (lf 7986864191) (lf 7986864191))) (node (node (lf 10671546503) (lf 109964249645128) (lf 10671546503) (lf 10671546503)) (node (lf 1564847) (lf 7084333445201925619756) (lf 1564847) (lf 1564847)) (node (lf 6510338127) (lf 1071946881670430756) (lf 6510338127) (lf 6510338127)) (node (lf 3309863) (lf 101165002326036) (lf 3309863) (lf 3309863))) (node (node (lf 125905424130181) (lf 918826688060915728) (lf 125905424130181) (lf 125905424130181)) (node (lf 57729259970569) (lf 918839882334961728) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274567) (lf 1130531063107223622) (lf 7047274567) (lf 7047274567)) (node (lf 3391835) (lf 16375513136) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11208417415) (lf 123151745310736) (lf 140749836845104) (lf 11208417415)) (node (lf 846771849111306380) (lf 7527055291976643887128) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12544182333624451366932) (lf 828747552983023628) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8389566579) (lf 9002758780282980319240) (lf 8389566579) (lf 8389566579))) (node (node (lf 95667109314694) (lf 864785697394393132) (lf 95667109314694) (lf 95667109314694)) (node (lf 1515577) (lf 8265042151815214858270) (lf 1515577) (lf 1515577)) (node (lf 53332287332377) (lf 1130511268676403222) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326211) (lf 7305793435686459179020) (lf 3326211) (lf 3326211))) (node (node (lf 10330573028832560988180) (lf 1135019264605519939) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 140750441906360) (lf 7896107278036934131756) (lf 140750441906360) (lf 140750441906360)) (node (lf 23623114846) (lf 1130534359494672422) (lf 23623114846) (lf 23623114846)) (node (lf 3391797) (lf 7305793440084505690132) (lf 3391797) (lf 3391797))) (node (node (lf 11342766215) (lf 918829986595848208) (lf 11342766215) (lf 11342766215)) (node (lf 13490495625) (lf 8265060189303468556360) (lf 13490495625) (lf 13490495625)) (node (lf 15503777959) (lf 1130538760896692312) (lf 15503777959) (lf 15503777959)) (node (lf 3342691) (lf 135253084520516) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1335435) (lf 3424633) (lf 135255903092846) (lf 1335435)) (node (lf 31338833158153) (lf 954875276826345488) (lf 31338833158153) (lf 31338833158153)) (node (lf 1495254455082893380) (lf 1135030259721961550) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 13429788191944845590604) (lf 140754334695542) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 110512261243017) (lf 954846689523949592) (lf 8560262128882793775160) (lf 110512261243017)) (node (lf 1071952929991475342) (lf 9298077831044803428376) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9002984002601856041108) (lf 10403037198) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986913369) (lf 1153040260990173192) (lf 7986913369) (lf 7986913369))) (node (node (lf 1677893651) (lf 918841538044854318) (lf 1677893651) (lf 1677893651)) (node (lf 1548467) (lf 8264916056523206393896) (lf 1548467) (lf 1548467)) (node (lf 1008925627905540248) (lf 16845946950) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3211543) (lf 107761669537806) (lf 3211543) (lf 3211543))) (node (node (lf 1269899) (lf 1135030264486920288) (lf 1269899) (lf 1269899)) (node (lf 8412670172896167502018) (lf 7822284274044454305838) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990851) (lf 882806692436803640) (lf 1990851) (lf 1990851)) (node (lf 3211591) (lf 8560262110191096102934) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9463472261) (lf 3506559) (lf 1098968476816900132) (lf 9463472261)) (node (lf 128104447385737) (lf 6420178589958019465240) (lf 128104447385737) (lf 128104447385737)) (node (lf 52232104501263) (lf 1130494775062216712) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449960527) (lf 7969660047360073564168) (lf 7449960527) (lf 7449960527))) (node (node (lf 1155085) (lf 900806791725080606) (lf 1153051260133146692) (lf 1155085)) (node (lf 1466419) (lf 7822176178857304195102) (lf 1466419) (lf 1466419)) (node (lf 135804250415315) (lf 10403086356) (lf 135804250415315) (lf 135804250415315)) (node (lf 2072701) (lf 90169349013516) (lf 2072701) (lf 2072701))) (node (node (lf 47830836387863) (lf 107215269249088) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980123837) (lf 7896107275837910876200) (lf 16980123837) (lf 16980123837)) (node (lf 1728667) (lf 90170355744804) (lf 1728667) (lf 1728667)) (node (lf 3440927) (lf 8560172033800502018062) (lf 3440927) (lf 3440927))) (node (node (lf 319523) (lf 864777994168942608) (lf 319523) (lf 319523)) (node (lf 1035937878814244998) (lf 1135002771931119662) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638241477) (lf 1130531062973005892) (lf 15638241477) (lf 15638241477)) (node (lf 3539279) (lf 118758396592166) (lf 3539279) (lf 3539279)))) (node (node (node (lf 2617368583) (lf 109962102112272) (lf 7969876236634862157862) (lf 2617368583)) (node (lf 26941055131685) (lf 9297915701458217795608) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 140754333794312) (lf 14295916691) (lf 14295916691)) (node (lf 2105577) (lf 17180983304) (lf 2105577) (lf 2105577))) (node (node (lf 1171471) (lf 900812289282998307) (lf 1153052360986968152) (lf 1171471)) (node (lf 12416606375) (lf 7895990176750040891422) (lf 12416606375) (lf 12416606375)) (node (lf 9076798001593970114710) (lf 1130533258775068692) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1720439936224313406) (lf 8707601870102859120652) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 1253401) (lf 963880284506996808) (lf 1253401) (lf 1253401)) (node (lf 1441187619047669808) (lf 7822203208151649861676) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 778327) (lf 1130504672680280102) (lf 778327) (lf 778327)) (node (lf 3391789) (lf 127553281785876) (lf 3391789) (lf 3391789))) (node (node (lf 8412490009117514285188) (lf 1134999473395925008) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512069) (lf 9298077853035035983936) (lf 13490512069) (lf 13490512069)) (node (lf 7449927719) (lf 1130534361642156102) (lf 7449927719) (lf 7449927719)) (node (lf 3539291) (lf 108863999754296) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13745036271623) (lf 138546787147792) (lf 140750642249776) (lf 13745036271623)) (node (lf 8707709974640019669132) (lf 8264925054926368129048) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134704738771155) (lf 1130512367516958732) (lf 134704738771155) (lf 134704738771155)) (node (lf 8389566565) (lf 1044909887320358920) (lf 8389566565) (lf 8389566565))) (node (node (lf 9346855575561) (lf 94568939372588) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825541145) (lf 954849988058923038) (lf 3825541145) (lf 3825541145)) (node (lf 6510288969) (lf 1130531059885998102) (lf 6510288969) (lf 6510288969)) (node (lf 3514795) (lf 1153029266142167052) (lf 3514795) (lf 3514795))) (node (node (lf 101715094462613) (lf 123151745400867) (lf 101715094462613) (lf 101715094462613)) (node (lf 680003) (lf 7822338316140471222316) (lf 680003) (lf 680003)) (node (lf 15101305049) (lf 138001057775664) (lf 15101305049) (lf 15101305049)) (node (lf 3473723) (lf 9002983966861419020308) (lf 3473723) (lf 3473723))) (node (node (lf 15503581351) (lf 1008901980485435408) (lf 15503581351) (lf 15503581351)) (node (lf 15638143177) (lf 7896161336625625464904) (lf 15638143177) (lf 15638143177)) (node (lf 7047028777) (lf 1071984265065775208) (lf 7047028777) (lf 7047028777)) (node (lf 3309929) (lf 134153707094086) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342701) (lf 134154915053656) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 954868679756480528) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 9298167929425630068808) (lf 1663051) (lf 1663051)) (node (lf 15638012073) (lf 1130538761970434152) (lf 15638012073) (lf 15638012073))) (node (node (lf 79790579942186610048679940) (lf 783709901133471768) (lf 1044953867785797680) (lf 79790579942186610048679940)) (node (lf 26941189316623) (lf 7822284261949826400280) (lf 26941189316623) (lf 26941189316623)) (node (lf 134705007239381) (lf 1062934733606715404) (lf 134705007239381) (lf 134705007239381)) (node (lf 138554908754148) (lf 1153022668803866632) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1224988445433233416) (lf 1008900880973791267) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 3825541145) (lf 9298113863140357341214) (lf 3825541145) (lf 3825541145)) (node (lf 119311441764553) (lf 11007123492) (lf 119311441764553) (lf 119311441764553)) (node (lf 3293449) (lf 8560262104693537964044) (lf 3293449) (lf 3293449))) (node (node (lf 119307280490633) (lf 963886881576763476) (lf 119307280490633) (lf 119307280490633)) (node (lf 1613893) (lf 963864884029276204) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 118757658394672) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440961) (lf 108861718052886) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1089541) (lf 3391869) (lf 747687701318516772) (lf 1089541)) (node (lf 57727649128457) (lf 117653516173328) (lf 57727649128457) (lf 57727649128457)) (node (lf 13758980237) (lf 1130480481410842632) (lf 13758980237) (lf 13758980237)) (node (lf 130307900154029) (lf 7969624018563054534664) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 900812294652502150) (lf 1008889885857701912) (lf 8560181070686570725444) (lf 900812294652502150)) (node (lf 35737416622125) (lf 8265096191712208519192) (lf 35737416622125) (lf 35737416622125)) (node (lf 48934106488855) (lf 882790748645785614) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852597337) (lf 639588116121894924) (lf 7852597337) (lf 7852597337))) (node (node (lf 172037) (lf 1008901980485607470) (lf 172037) (lf 172037)) (node (lf 1564843) (lf 8264925063722461151272) (lf 1564843) (lf 1564843)) (node (lf 1827037) (lf 15838961772) (lf 1827037) (lf 1827037)) (node (lf 3424537) (lf 134149948997646) (lf 3424537) (lf 3424537))) (node (node (lf 19059081228) (lf 864774695634010128) (lf 19059081228) (lf 19059081228)) (node (lf 1630279) (lf 900815588220796974) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 1130531062167699512) (lf 7852597349) (lf 7852597349)) (node (lf 3457353) (lf 11006246948) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11074117765) (lf 86865915133968) (lf 8560262117887677497380) (lf 11074117765)) (node (lf 8560118005452542083208) (lf 7822131139562495524888) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12322920488879339913230) (lf 1130511267736879112) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040911023) (lf 8559964864919107715080) (lf 16040911023) (lf 16040911023))) (node (node (lf 42334217707533) (lf 107212987547678) (lf 1153040265150922822) (lf 42334217707533)) (node (lf 3825623061) (lf 7379472335485979164702) (lf 3825623061) (lf 3825623061)) (node (lf 135804250415303) (lf 85222083657748) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304224719085) (lf 108861046964236) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10671562903) (lf 1008911876090257472) (lf 10671562903) (lf 10671562903)) (node (lf 532543) (lf 1008898681950814248) (lf 532543) (lf 532543)) (node (lf 16980386013) (lf 891802896575283236) (lf 16980386013) (lf 16980386013)) (node (lf 3195173) (lf 8781623034677966864398) (lf 3195173) (lf 3195173))) (node (node (lf 1400995) (lf 963857187447488528) (lf 1400995) (lf 1400995)) (node (lf 57729259987013) (lf 9298167915131978907694) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 1130537660042870852) (lf 16443547845) (lf 16443547845)) (node (lf 3539285) (lf 12348489776) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9597689991) (lf 13086867472) (lf 1153040263003439142) (lf 9597689991)) (node (lf 59926403915789) (lf 774702704026288152) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135158341) (lf 10403020812) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662547) (lf 8560027915313891016712) (lf 16443662547) (lf 16443662547))) (node (node (lf 43432789794827) (lf 1008898681950502947) (lf 43432789794827) (lf 43432789794827)) (node (lf 16577257623) (lf 864777995108745246) (lf 16577257623) (lf 16577257623)) (node (lf 53332287348809) (lf 10403102742) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304157438144) (lf 7969741114352389636108) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 48929945346057) (lf 1135017070347386952) (lf 48929945346057) (lf 48929945346057)) (node (lf 141300197744825) (lf 7527136367765052981292) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321431) (lf 972868789379727398) (lf 15101321431) (lf 15101321431)) (node (lf 3457327) (lf 738671705970737172) (lf 3457327) (lf 3457327))) (node (node (lf 10847144907794660253730) (lf 94563234840592) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 15638012103) (lf 7896161332227578953792) (lf 15638012103) (lf 15638012103)) (node (lf 15638257863) (lf 140754334302278) (lf 15638257863) (lf 15638257863)) (node (lf 3473761) (lf 134152767569976) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 130857453863016) (lf 1335429)) (node (lf 57727649128487) (lf 918844280247222288) (lf 57727649128487) (lf 57727649128487)) (node (lf 13758980235) (lf 8265105227498765598796) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 1130537662727225452) (lf 16040960235) (lf 16040960235))) (node (node (lf 79791760605869320014209030) (lf 878307490654584856) (lf 140751984590896) (lf 79791760605869320014209030)) (node (lf 91276186993368266130636814) (lf 7822320290746845429784) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 134704738771093) (lf 1098963530625744908) (lf 134704738771093) (lf 134704738771093)) (node (lf 2023543) (lf 1153029265873731592) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 1135014320024813612) (lf 1204243) (lf 1204243)) (node (lf 106115288604825) (lf 6420241649148895789096) (lf 106115288604825) (lf 106115288604825)) (node (lf 123709622493385) (lf 1269808) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195149) (lf 1153049057351761932) (lf 3195149) (lf 3195149))) (node (node (lf 972861642219094152) (lf 1135023667417153620) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 97926681079912863791333380) (lf 9298113870836938735660) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 129752774836272) (lf 1876163) (lf 1876163)) (node (lf 3547567) (lf 135249997512726) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3506557) (lf 8560036937906308562980) (lf 4630585349)) (node (lf 92919941079177) (lf 1008922871206674448) (lf 92919941079177) (lf 92919941079177)) (node (lf 15906480269) (lf 1130484879457419272) (lf 15906480269) (lf 15906480269)) (node (lf 16980484269) (lf 7231763262812585050120) (lf 16980484269) (lf 16980484269))) (node (node (lf 9814001136676590682123) (lf 1135014318682636312) (lf 8707836088069808390212) (lf 9814001136676590682123)) (node (lf 35737416622097) (lf 9298167903037351002136) (lf 35737416622097) (lf 35737416622097)) (node (lf 52232641372183) (lf 1044920335231418382) (lf 52232641372183) (lf 52232641372183)) (node (lf 1693418338862825560) (lf 1152999579327774732) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 83572884127876) (lf 900825489529700416) (lf 83572884127876) (lf 83572884127876)) (node (lf 1466523) (lf 7822284270745919422504) (lf 1466523) (lf 1466523)) (node (lf 1810587) (lf 16375832692) (lf 1810587) (lf 1810587)) (node (lf 3391773) (lf 882783596853985294) (lf 3391773) (lf 3391773))) (node (node (lf 10551960982613777367054) (lf 954846689523597328) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 47834057990151) (lf 918829986730311726) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315693637) (lf 1130538758749208632) (lf 7315693637) (lf 7315693637)) (node (lf 3440973) (lf 127554355527716) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13221798021) (lf 94562496643088) (lf 1153055656032239652) (lf 13221798021)) (node (lf 11745468587) (lf 6346436649659320827928) (lf 11745468587) (lf 11745468587)) (node (lf 15034056904) (lf 1044920334828765192) (lf 15034056904) (lf 15034056904)) (node (lf 1958125) (lf 101164197019656) (lf 1958125) (lf 1958125))) (node (node (lf 112711552835717) (lf 1008893184392585246) (lf 9076897071433748742214) (lf 112711552835717)) (node (lf 7852204069) (lf 7895981169550786134046) (lf 7852204069) (lf 7852204069)) (node (lf 135804653068487) (lf 882790749048438804) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445872513900345000124) (lf 134149814779916) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10671546515) (lf 918844280247222339) (lf 10671546515) (lf 10671546515)) (node (lf 1581247) (lf 8265105207707556298792) (lf 1581247) (lf 1581247)) (node (lf 1135030266232471756) (lf 1044925283906158628) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3211559) (lf 90169885884436) (lf 3211559) (lf 3211559))) (node (node (lf 88255274378863047984037892) (lf 783718697226534928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259986953) (lf 7896107289032050409536) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 972886381565771846) (lf 1892455) (lf 1892455)) (node (lf 3490135) (lf 15570108464) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10134610055) (lf 117653516083216) (lf 972878680487821360) (lf 10134610055)) (node (lf 11068532859376786243596) (lf 9297933715856727310360) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 64327403610133) (lf 747682759690207244) (lf 64327403610133) (lf 64327403610133)) (node (lf 16309182643) (lf 7305658325498614562824) (lf 16309182643) (lf 16309182643))) (node (node (lf 96217938911367) (lf 783720904101576748) (lf 96217938911367) (lf 96217938911367)) (node (lf 1107986675349635222) (lf 9298023791147809767454) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 48934106505241) (lf 85222217875478) (lf 48934106505241) (lf 48934106505241)) (node (lf 3219847) (lf 1098955282677366796) (lf 3219847) (lf 3219847))) (node (node (lf 48932092846101) (lf 963882483530252364) (lf 48932092846101) (lf 48932092846101)) (node (lf 1153027620231151800) (lf 8265006130714777223212) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 193520556818520) (lf 1062940781927301158) (lf 193520556818520) (lf 193520556818520)) (node (lf 3244337) (lf 1098959680723877908) (lf 3244337) (lf 3244337))) (node (node (lf 11745435815) (lf 1135001672419213328) (lf 11745435815) (lf 11745435815)) (node (lf 128106595147913) (lf 9298122889031309770816) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 1071975468972752984) (lf 16040911015) (lf 16040911015)) (node (lf 3162467) (lf 118760409858116) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 134156257230956) (lf 1335431)) (node (lf 31339370061861) (lf 1008916274136809488) (lf 31339370061861) (lf 31339370061861)) (node (lf 59928551710789) (lf 1008922871206674510) (lf 59928551710789) (lf 59928551710789)) (node (lf 9224444023324234301610) (lf 140754334629998) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110512261111943) (lf 918817891968114712) (lf 140753863868464) (lf 110512261111943)) (node (lf 131403384938639) (lf 7822338305145354944536) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002018649834406084) (lf 140754333827084) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577781975) (lf 1153030365385375752) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 900815587818102830) (lf 14161207443) (lf 14161207443)) (node (lf 417835) (lf 774711500119310376) (lf 417835) (lf 417835)) (node (lf 1008925627905638600) (lf 13154607172) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3457297) (lf 90169483231246) (lf 3457297) (lf 3457297))) (node (node (lf 972878684850651272) (lf 1135024766928781398) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 117111478853765) (lf 7379562416274619760686) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892547) (lf 138005084799024) (lf 1892547) (lf 1892547)) (node (lf 3293509) (lf 7969822184643240591382) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483200005) (lf 3408255) (lf 828752495148138532) (lf 2483200005)) (node (lf 128104447402121) (lf 1135030259721961488) (lf 128104447402121) (lf 128104447402121)) (node (lf 43435743043599) (lf 738675560167014408) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127393965) (lf 5534689829625983565832) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13624270987) (lf 864780749256523806) (lf 1153040265016705092) (lf 13624270987)) (node (lf 35737416572945) (lf 7379454321087469649950) (lf 35737416572945) (lf 35737416572945)) (node (lf 103367511432038939215052822) (lf 1130534357884059662) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2072827) (lf 7305577262904345001996) (lf 2072827) (lf 2072827))) (node (node (lf 116558232961156) (lf 918839882200670272) (lf 116558232961156) (lf 116558232961156)) (node (lf 2056347) (lf 7527172394363048755240) (lf 2056347) (lf 2056347)) (node (lf 1826971) (lf 2097307) (lf 1826971) (lf 1826971)) (node (lf 3522845) (lf 140747018207246) (lf 3522845) (lf 3522845))) (node (node (lf 999903581552459918) (lf 756691601501437968) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 127008023060679) (lf 954858784151945262) (lf 127008023060679) (lf 127008023060679)) (node (lf 6778560549) (lf 972885282054144068) (lf 6778560549) (lf 6778560549)) (node (lf 3359055) (lf 17181212708) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2617319431) (lf 105564055535632) (lf 1098969576328527910) (lf 2617319431)) (node (lf 15772016811) (lf 7822176175558769311768) (lf 15772016811) (lf 15772016811)) (node (lf 7718232147) (lf 1130534357481406472) (lf 7718232147) (lf 7718232147)) (node (lf 17248919785) (lf 127552476479496) (lf 17248919785) (lf 17248919785))) (node (node (lf 112161729912970) (lf 878297596123529256) (lf 9076843038133824847960) (lf 112161729912970)) (node (lf 1387172460663029796) (lf 7379481342685233922078) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 9076798002144061571222) (lf 1130522263658627092) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210014640652382) (lf 7231862344203410636812) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 118208171532423) (lf 954873077803057219) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564831) (lf 7379481350381815316524) (lf 1564831) (lf 1564831)) (node (lf 794719) (lf 1130537657895387172) (lf 794719) (lf 794719)) (node (lf 3326247) (lf 107762072190996) (lf 3326247) (lf 3326247))) (node (node (lf 125905692565637) (lf 92364211552272) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745161) (lf 7822338327135587500096) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274535) (lf 1062958374113345606) (lf 7047274535) (lf 7047274535)) (node (lf 3440987) (lf 16509747248) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13355901063) (lf 123158389325840) (lf 891820483057057840) (lf 13355901063)) (node (lf 1062952877763674276) (lf 783709903281045528) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12544308436063486623764) (lf 882790748511567884) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8389566549) (lf 882780298319101960) (lf 8389566549) (lf 8389566549))) (node (node (lf 95668115988618) (lf 900814488306475052) (lf 95668115988618) (lf 95668115988618)) (node (lf 4362543145) (lf 9298059819944828796958) (lf 4362543145) (lf 4362543145)) (node (lf 5973385289) (lf 891797948437413910) (lf 5973385289) (lf 5973385289)) (node (lf 3416479) (lf 7969876222341210996748) (lf 3416479) (lf 3416479))) (node (node (lf 10330573028832560988168) (lf 116553870327875) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 565315) (lf 8265042159511796252716) (lf 565315) (lf 565315)) (node (lf 23623114840) (lf 1130537658029604902) (lf 23623114840) (lf 23623114840)) (node (lf 3424565) (lf 8560172037099036901396) (lf 3424565) (lf 3424565))) (node (node (lf 15503532199) (lf 95662746484752) (lf 15503532199) (lf 15503532199)) (node (lf 128107668906181) (lf 9298077857433082495048) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266164902) (lf 140754334449752) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178857) (lf 17181474884) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1597579) (lf 3449251) (lf 17181818990) (lf 1597579)) (node (lf 57728185999397) (lf 963882476215304208) (lf 57728185999397) (lf 57728185999397)) (node (lf 1495237412451287052) (lf 8265105231896812109908) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 13429788191944845590572) (lf 5460866824533992112136) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 756688309476966532) (lf 954870333587488792) (lf 1153049060304551992) (lf 756688309476966532)) (node (lf 1071961176664260750) (lf 963853888912998424) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9003002017000365523092) (lf 16845488142) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986913337) (lf 9076842994153359736840) (lf 7986913337) (lf 7986913337))) (node (node (lf 172051) (lf 954858784151855150) (lf 172051) (lf 172051)) (node (lf 1548459) (lf 7084333443002902364200) (lf 1548459) (lf 1548459)) (node (lf 1008925627771322520) (lf 14496784472) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3277079) (lf 108861181181966) (lf 3277079) (lf 3277079))) (node (node (lf 19059081228) (lf 711652306021711888) (lf 19059081228) (lf 19059081228)) (node (lf 7822338331541218279556) (lf 7896071250339426730030) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990819) (lf 1130511270958104632) (lf 1990819) (lf 1990819)) (node (lf 3227975) (lf 9002983967960930648086) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000343173) (lf 3539327) (lf 140748494602276) (lf 10000343173)) (node (lf 128105521160329) (lf 7084261376612771282968) (lf 128105521160329) (lf 128105521160329)) (node (lf 61028197523471) (lf 85221278351368) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449927759) (lf 1153002877594271752) (lf 7449927759) (lf 7449927759))) (node (node (lf 1140957195) (lf 900827138461597726) (lf 8560262136579375169606) (lf 1140957195)) (node (lf 417811) (lf 8264898036627138740254) (lf 417811) (lf 417811)) (node (lf 119311441748119) (lf 738675560972320788) (lf 119311441748119) (lf 119311441748119)) (node (lf 208915598835820) (lf 91268860657676) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 10256524826167014998022) (lf 963875879145463872) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16980091053) (lf 8265042157312772997160) (lf 16980091053) (lf 16980091053)) (node (lf 2056395) (lf 137999715532836) (lf 2056395) (lf 2056395)) (node (lf 3473695) (lf 7969885230639977381902) (lf 3473695) (lf 3473695))) (node (node (lf 352291) (lf 900806791724777488) (lf 352291) (lf 352291)) (node (lf 8486466154191170060422) (lf 8265096203806836424750) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241445) (lf 1062957274601717828) (lf 15638241445) (lf 15638241445)) (node (lf 3375445) (lf 127554489745446) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4764852231) (lf 109955995164688) (lf 8560181054193896308774) (lf 4764852231)) (node (lf 26941055131661) (lf 6420241640352802766872) (lf 26941055131661) (lf 26941055131661)) (node (lf 16309215443) (lf 698136016963354636) (lf 16309215443) (lf 16309215443)) (node (lf 140753462198504) (lf 6125057697579801018376) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 43431850270727) (lf 900827139132686376) (lf 9076897081329353392216) (lf 43431850270727)) (node (lf 12819308711) (lf 8264925058224903012382) (lf 12819308711) (lf 12819308711)) (node (lf 1777753) (lf 1071941933398343700) (lf 1777753) (lf 1777753)) (node (lf 17249050849) (lf 9002749775282748817420) (lf 17249050849) (lf 17249050849))) (node (node (lf 13745439023113) (lf 1008916274136809507) (lf 13745439023113) (lf 13745439023113)) (node (lf 1441187619047669808) (lf 7895990184446622285868) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6376054815) (lf 882796796832153638) (lf 6376054815) (lf 6376054815)) (node (lf 3457325) (lf 129752305074196) (lf 3457325) (lf 3457325))) (node (node (lf 1026913085091496068) (lf 783720896249823248) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 119310502125765) (lf 954868679756595264) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986798663) (lf 1098987171132375110) (lf 7986798663) (lf 7986798663)) (node (lf 3318163) (lf 118759604551736) (lf 3318163) (lf 3318163)))) (node (node (node (lf 22541666230281) (lf 138551552344080) (lf 972886377069330480) (lf 22541666230281)) (node (lf 1062952877763625100) (lf 9297942723055982067736) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119311307530389) (lf 972862741059141644) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389566549) (lf 1098953083654111240) (lf 8389566549) (lf 8389566549))) (node (node (lf 26939175854093) (lf 107213927071788) (lf 26939175854093) (lf 26939175854093)) (node (lf 466985) (lf 963857187447881758) (lf 466985) (lf 466985)) (node (lf 6510288921) (lf 1071941933532561430) (lf 6510288921) (lf 6510288921)) (node (lf 3547567) (lf 7969885229540465754124) (lf 3547567) (lf 3547567))) (node (node (lf 101715094462601) (lf 123151745400899) (lf 101715094462601) (lf 101715094462601)) (node (lf 1614019) (lf 7896125292435443646508) (lf 1614019) (lf 1614019)) (node (lf 17248821469) (lf 107762541953072) (lf 17248821469) (lf 17248821469)) (node (lf 3506491) (lf 1153055654958497812) (lf 3506491) (lf 3506491))) (node (node (lf 8486285992611741450374) (lf 1135002771930857488) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270217) (lf 8265096218100487585864) (lf 14564270217) (lf 14564270217)) (node (lf 13282128667113555558440) (lf 1130534363923857512) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3342697) (lf 135253218738246) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 1106053) (lf 3162479) (lf 135254426697816) (lf 1106053)) (node (lf 57727112241189) (lf 963875879145439248) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302231115) (lf 1008918473160114252) (lf 5302231115) (lf 5302231115)) (node (lf 1049465172316979368) (lf 140754334580840) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 79791760533807327459983364) (lf 878297595049787416) (lf 1062968266563715120) (lf 79791760533807327459983364)) (node (lf 61026184060967) (lf 7896071238244798824472) (lf 61026184060967) (lf 61026184060967)) (node (lf 121510599237781) (lf 1130533258238197772) (lf 121510599237781) (lf 121510599237781)) (node (lf 138554908754132) (lf 7305793433487435923464) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 1225005488064806924) (lf 1008900885470511148) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 12953526441) (lf 8265105202209998159902) (lf 12953526441) (lf 12953526441)) (node (lf 119311441764505) (lf 16845668388) (lf 119311441764505) (lf 119311441764505)) (node (lf 3326217) (lf 8707836057283482812428) (lf 3326217) (lf 3326217))) (node (node (lf 119309428007061) (lf 1008922877850550356) (lf 119309428007061) (lf 119309428007061)) (node (lf 46734412161093) (lf 1008900880974069804) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 138003205521456) (lf 1892581) (lf 1892581)) (node (lf 3473729) (lf 118757322850326) (lf 3473729) (lf 3473729)))) (node (node (node (lf 872488965) (lf 3416479) (lf 6789149506826970382372) (lf 872488965)) (node (lf 57728185999369) (lf 123151745400848) (lf 57728185999369) (lf 57728185999369)) (node (lf 14832738501) (lf 698136016694919176) (lf 14832738501) (lf 14832738501)) (node (lf 16980484325) (lf 8559919828922833928200) (lf 16980484325) (lf 16980484325))) (node (node (lf 900812294652502148) (lf 1008913529116033048) (lf 8707755023276515573828) (lf 900812294652502148)) (node (lf 26941189365777) (lf 9298113859841822457880) (lf 26941189365777) (lf 26941189365777)) (node (lf 65426915254295) (lf 891797947900542990) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852597305) (lf 7305550241306580729868) (lf 7852597305) (lf 7852597305))) (node (node (lf 696341) (lf 1008913530592428078) (lf 696341) (lf 696341)) (node (lf 1564827) (lf 9297942731852075089960) (lf 1564827) (lf 1564827)) (node (lf 1810643) (lf 16846258284) (lf 1810643) (lf 1810643)) (node (lf 3490073) (lf 135249460641806) (lf 3490073) (lf 3490073))) (node (node (lf 1302559) (lf 900803493189845008) (lf 1302559) (lf 1302559)) (node (lf 47834058006599) (lf 7896107279136445759534) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258181) (lf 1130533261190987832) (lf 7047258181) (lf 7047258181)) (node (lf 3293515) (lf 101166076067876) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221601413) (lf 92369915805712) (lf 8707836070477622345764) (lf 13221601413)) (node (lf 1044936279962468488) (lf 7895918115857467949080) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1679561) (lf 891797947497889800) (lf 1679561) (lf 1679561)) (node (lf 131407344877742) (lf 90169080578056) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5167751181) (lf 954849988058832926) (lf 8707908146763358076998) (lf 5167751181)) (node (lf 7852154917) (lf 7527046288075924013086) (lf 7852154917) (lf 7852154917)) (node (lf 119311441649815) (lf 137998641790996) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664527037) (lf 118756651761676) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 118208171548823) (lf 1008913531800387648) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228243487) (lf 7896161319033439420456) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 1130512369127571492) (lf 14832804045) (lf 14832804045)) (node (lf 3227941) (lf 82473304375316) (lf 3227941) (lf 3227941))) (node (node (lf 1466531) (lf 1008893184392282128) (lf 1466531) (lf 1466531)) (node (lf 40136939708425) (lf 7527172407557188288576) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 1130538759554515012) (lf 16443547813) (lf 16443547813)) (node (lf 3359063) (lf 13153894448) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10134560903) (lf 116553870237712) (lf 1153049059096592422) (lf 10134560903)) (node (lf 11068262641749675245580) (lf 7822194189957278826520) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 64327135158293) (lf 16845471756) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662515) (lf 9002749773083725561864) (lf 16443662515) (lf 16443662515))) (node (node (lf 43433863667727) (lf 1008898681950724136) (lf 43433863667727) (lf 43433863667727)) (node (lf 855785096216887446) (lf 7822284265248361283614) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 6510288983) (lf 16845553686) (lf 6510288983) (lf 6510288983)) (node (lf 3162371) (lf 8707610877302113878028) (lf 3162371) (lf 3162371))) (node (node (lf 48932092846103) (lf 954875276826345539) (lf 48932092846103) (lf 48932092846103)) (node (lf 141300197728441) (lf 864785691690139692) (lf 141300197728441) (lf 141300197728441)) (node (lf 15101321375) (lf 1130522264866586662) (lf 15101321375) (lf 15101321375)) (node (lf 3522863) (lf 9002749779680795328532) (lf 3522863) (lf 3522863))) (node (node (lf 88859811084653856798556166) (lf 954857684640038928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512009) (lf 8265096213702441074752) (lf 13490512009) (lf 13490512009)) (node (lf 15638257831) (lf 1044953871208480856) (lf 15638257831) (lf 15638257831)) (node (lf 3490145) (lf 135252279214136) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597573) (lf 3309935) (lf 134155988795496) (lf 1597573)) (node (lf 31338833174537) (lf 109956397858832) (lf 31338833174537) (lf 31338833174537)) (node (lf 15772246155) (lf 9298122895628379537484) (lf 15772246155) (lf 15772246155)) (node (lf 15906726091) (lf 140754334613612) (lf 15906726091) (lf 15906726091))) (node (node (lf 79791760605869320014209028) (lf 900803493190197272) (lf 1099005860212703280) (lf 79791760605869320014209028)) (node (lf 91277957943850287122169870) (lf 8265042148516679974936) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134705007206597) (lf 1130537656284774412) (lf 134705007206597) (lf 134705007206597)) (node (lf 974935) (lf 7969885227341442498568) (lf 974935) (lf 974935))) (node (node (lf 1543675923) (lf 864786790262095907) (lf 1543675923) (lf 1543675923)) (node (lf 105565532782744) (lf 7084324435803647606824) (lf 105565532782744) (lf 105565532782744)) (node (lf 123709622493337) (lf 2056240) (lf 123709622493337) (lf 123709622493337)) (node (lf 3244301) (lf 1153051256375050252) (lf 3244301) (lf 3244301))) (node (node (lf 972878684850667668) (lf 1008923977362178134) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 97926681115941660810297348) (lf 8265105209906579554348) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 138004547862576) (lf 1876131) (lf 1876131)) (node (lf 3178821) (lf 17181098006) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409392645) (lf 3539325) (lf 8781397866791225835556) (lf 1409392645)) (node (lf 128104447402149) (lf 1135023662652096528) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886822541) (lf 1130485978969063432) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906480301) (lf 7969633025762309292040) (lf 15906480301) (lf 15906480301))) (node (node (lf 9597722763) (lf 756694358199435294) (lf 8781623064364780814404) (lf 9597722763)) (node (lf 35737416605737) (lf 6346436652957855711262) (lf 35737416605737) (lf 35737416605737)) (node (lf 65426780905495) (lf 1130531059349127182) (lf 65426780905495) (lf 65426780905495)) (node (lf 1693418338862694456) (lf 81373255860236) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 954846693886673028) (lf 900825483422752832) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 2056371) (lf 7896071247040891846696) (lf 2056371) (lf 2056371)) (node (lf 1827027) (lf 16846323828) (lf 1827027) (lf 1827027)) (node (lf 3440925) (lf 972855590743572494) (lf 3440925) (lf 3440925))) (node (node (lf 855771350710796430) (lf 963853888912556048) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 98531217785703672605851654) (lf 7822338317239982850094) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693605) (lf 140754334187576) (lf 7315693605) (lf 7315693605)) (node (lf 3457357) (lf 129753378816036) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1105927) (lf 107213926793232) (lf 828753594659766310) (lf 1105927)) (node (lf 11611234443) (lf 6420223625954293252120) (lf 11611234443) (lf 11611234443)) (node (lf 1728595) (lf 1130531058946473992) (lf 1728595) (lf 1728595)) (node (lf 17248936169) (lf 107761266884616) (lf 17248936169) (lf 17248936169))) (node (node (lf 94567463469188) (lf 1008913529518686238) (lf 8707908156658962727000) (lf 94567463469188)) (node (lf 7852204053) (lf 8264916051025648255006) (lf 7852204053) (lf 7852204053)) (node (lf 135804116066455) (lf 1130511268542185492) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513899808129212) (lf 135249326424076) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 118208171532435) (lf 918844288233209928) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953575599) (lf 9298122875837170237480) (lf 12953575599) (lf 12953575599)) (node (lf 1826911) (lf 1062939682415673380) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 91269397528596) (lf 3227943) (lf 3227943))) (node (node (lf 95119098552453) (lf 864783491727163408) (lf 95119098552453) (lf 95119098552453)) (node (lf 57730333745221) (lf 8265042170506912530496) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449944167) (lf 1130522267014070342) (lf 7449944167) (lf 7449944167)) (node (lf 3211609) (lf 15838576688) (lf 3211609) (lf 3211609)))) (node (node (node (lf 11208351879) (lf 117660831105040) (lf 1044936275599491120) (lf 11208351879)) (node (lf 103915460010125) (lf 7084333434206809341976) (lf 103915460010125) (lf 103915460010125)) (node (lf 64327135043605) (lf 85221546786828) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 7969741112153366380552) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 783713206178758790) (lf 878297596391964716) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1107989974287171734) (lf 900806792127774750) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 5973401625) (lf 1130504671606538262) (lf 5973401625) (lf 5973401625)) (node (lf 3260675) (lf 140746883989516) (lf 3260675) (lf 3260675))) (node (node (lf 48932092846089) (lf 1008918477656555596) (lf 48932092846089) (lf 48932092846089)) (node (lf 140750441922748) (lf 7527172396562072010796) (lf 140750441922748) (lf 140750441922748)) (node (lf 193520556818520) (lf 1130533259983028262) (lf 193520556818520) (lf 193520556818520)) (node (lf 3309873) (lf 140747420860436) (lf 3309873) (lf 3309873))) (node (node (lf 96218610196615) (lf 864786790262095888) (lf 96218610196615) (lf 96218610196615)) (node (lf 14564270277) (lf 9298167925027583557696) (lf 14564270277) (lf 14564270277)) (node (lf 16577781959) (lf 1130534362850115672) (lf 16577781959) (lf 16577781959)) (node (lf 3228003) (lf 127556503011396) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1597575) (lf 3375481) (lf 135255768875116) (lf 1597575)) (node (lf 26940786647049) (lf 1135017065582231568) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551710733) (lf 1008923970718318670) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941613) (lf 1130538762775740532) (lf 1941613) (lf 1941613))) (node (node (lf 92919001325701) (lf 918841536568459288) (lf 140753998102576) (lf 92919001325701)) (node (lf 855780147877691534) (lf 7896125281440327368728) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8117540287063797563540) (lf 698139315632504846) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 135805928259798) (lf 8560262102494514708488) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 7748434236364146507923) (lf 900827139535339566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 172627486720042) (lf 7822194198753371848744) (lf 172627486720042) (lf 172627486720042)) (node (lf 1008925627905638552) (lf 16845930564) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3490065) (lf 9529851918) (lf 3490065) (lf 3490065))) (node (node (lf 1302683) (lf 1135030262339436640) (lf 1302683) (lf 1302683)) (node (lf 125908377247941) (lf 7527136368864564609070) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892515) (lf 138005219033136) (lf 1892515) (lf 1892515)) (node (lf 3342661) (lf 8560181045397803286550) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630683653) (lf 3441023) (lf 972867685371478052) (lf 4630683653)) (node (lf 101716168319113) (lf 6198817661073102192664) (lf 101716168319113) (lf 101716168319113)) (node (lf 61028197556239) (lf 1130493675550572552) (lf 61028197556239) (lf 61028197556239)) (node (lf 9298226494919463764140) (lf 81372987424776) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13624500363) (lf 864777994370547742) (lf 8707908145663846449220) (lf 13624500363)) (node (lf 11215908654132681343016) (lf 7527028273677414498334) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 103367511432038389123694614) (lf 140747891392526) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056435) (lf 1153002877862707212) (lf 2056435) (lf 2056435))) (node (node (lf 116558434312324) (lf 918841539252813888) (lf 116558434312324) (lf 116558434312324)) (node (lf 9224227824150015983770) (lf 900812289685913640) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728715) (lf 2097403) (lf 1728715) (lf 1728715)) (node (lf 3359007) (lf 7305793436785970806798) (lf 3359007) (lf 3359007))) (node (node (lf 8191210140077751713934) (lf 774706000279355408) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1035945575462789314) (lf 963865983540903982) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906709733) (lf 1130522266879852612) (lf 15906709733) (lf 15906709733)) (node (lf 3408207) (lf 11140464678) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4764803079) (lf 105557613084688) (lf 140748628820006) (lf 4764803079)) (node (lf 15771984011) (lf 7895963151853741735960) (lf 15771984011) (lf 15771984011)) (node (lf 14430150867) (lf 1130537656016338952) (lf 14430150867) (lf 14430150867)) (node (lf 1941737) (lf 134149546344456) (lf 1941737) (lf 1941737))) (node (node (lf 918828891447050372) (lf 864783498371137576) (lf 1153049062452035672) (lf 918828891447050372)) (node (lf 1387172460663029780) (lf 783713201815928862) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 9076770979996205891734) (lf 1044920335634071572) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 210014640521278) (lf 7305649320498383061004) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 14429708439) (lf 954873085252239432) (lf 14429708439) (lf 14429708439)) (node (lf 12819226783) (lf 7527055302971760164908) (lf 12819226783) (lf 12819226783)) (node (lf 6510338079) (lf 91269867372582) (lf 6510338079) (lf 6510338079)) (node (lf 3457321) (lf 108861583835156) (lf 3457321) (lf 3457321))) (node (node (lf 774711505958748292) (lf 963862685005709328) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12101460469257547055112) (lf 7896125303430559924288) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7986864231) (lf 1130533262130511942) (lf 7986864231) (lf 7986864231)) (node (lf 3473755) (lf 2097200) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13356032135) (lf 138546786885648) (lf 972885277557686320) (lf 13356032135)) (node (lf 1062944631225090188) (lf 7822203197156533583896) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308436063486509076) (lf 1130511268005314572) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1024117) (lf 891787497708060680) (lf 1024117) (lf 1024117))) (node (node (lf 95668115988614) (lf 918828892922937388) (lf 95668115988614) (lf 95668115988614)) (node (lf 4362543129) (lf 7822338308443889827870) (lf 4362543129) (lf 4362543129)) (node (lf 48933972287513) (lf 972862741730230294) (lf 48933972287513) (lf 48933972287513)) (node (lf 3449251) (lf 8560172032700990390284) (lf 3449251) (lf 3449251))) (node (node (lf 10330573028832560971784) (lf 117653516173379) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 581699) (lf 9298059827641410191404) (lf 581699) (lf 581699)) (node (lf 15101321433) (lf 1130538757541249062) (lf 15101321433) (lf 15101321433)) (node (lf 3359035) (lf 9002893894868871446548) (lf 3359035) (lf 3359035))) (node (node (lf 127004935774343) (lf 954858784151683088) (lf 127004935774343) (lf 127004935774343)) (node (lf 119310502109321) (lf 1008916274136858696) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 1062977065811017832) (lf 1908841) (lf 1908841)) (node (lf 3211625) (lf 118760544075846) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 135256305746036) (lf 1335443)) (node (lf 57727112224777) (lf 1008918473160097808) (lf 57727112224777) (lf 57727112224777)) (node (lf 1495254455082893324) (lf 9298167936022699835476) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 13429720636300764741676) (lf 76974940848136) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 900803497552822404) (lf 963853888912646168) (lf 1153055657374416952) (lf 900803497552822404)) (node (lf 1071961176664227982) (lf 1008889885857792024) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9003002018649834291348) (lf 738675560569667598) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986815065) (lf 1153049057083326472) (lf 7986815065) (lf 7986815065))) (node (node (lf 204821) (lf 954870335063883822) (lf 204821) (lf 204821)) (node (lf 1548443) (lf 7379481348182792060968) (lf 1548443) (lf 1548443)) (node (lf 778323) (lf 16846094424) (lf 778323) (lf 778323)) (node (lf 3293463) (lf 118756785979406) (lf 3293463) (lf 3293463))) (node (node (lf 19059081228) (lf 756688302966505488) (lf 19059081228) (lf 19059081228)) (node (lf 8412634141899923931268) (lf 8265006131814288850990) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 891813891691561016) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293511) (lf 9076843001849941131286) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074084997) (lf 83567380201488) (lf 8560118002699601379364) (lf 11074084997)) (node (lf 828755251310133384) (lf 7379409281792660979736) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12322920488879339946054) (lf 137997836484616) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7449731119) (lf 82472499068936) (lf 7449731119) (lf 7449731119))) (node (node (lf 5167489035) (lf 918821190502998046) (lf 8707836089169320017990) (lf 5167489035)) (node (lf 1466515) (lf 9297915704756752678942) (lf 1466515) (lf 1466515)) (node (lf 122610110881991) (lf 1130493676355878932) (lf 122610110881991) (lf 122610110881991)) (node (lf 25502392436) (lf 9395634188) (lf 25502392436) (lf 25502392436))) (node (node (lf 10256777027746147745798) (lf 963877535526600768) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1564735) (lf 9298059825442386935848) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 1130504672546062372) (lf 1663131) (lf 1663131)) (node (lf 3490079) (lf 8560181040999756775438) (lf 3490079) (lf 3490079))) (node (node (lf 417827) (lf 918821190502694928) (lf 417827) (lf 417827)) (node (lf 1035945575395639430) (lf 9298113871936450363438) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443613413) (lf 1130533261996294212) (lf 16443613413) (lf 16443613413)) (node (lf 3391829) (lf 134151559610406) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2617434119) (lf 109964249595920) (lf 8560262118987189125158) (lf 2617434119)) (node (lf 26941055082509) (lf 7084324427007554584600) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 698139315498287116) (lf 14430134419) (lf 14430134419)) (node (lf 1990771) (lf 6789140484234552836104) (lf 1990771) (lf 1990771))) (node (node (lf 25840603766799) (lf 92364211552291) (lf 1153055660595642472) (lf 25840603766799)) (node (lf 12416508055) (lf 9297942726354516951070) (lf 12416508055) (lf 12416508055)) (node (lf 53332287348821) (lf 1130534358286712852) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249050817) (lf 9076536751577721241612) (lf 17249050817) (lf 17249050817))) (node (node (lf 31337759301653) (lf 1008916280780783688) (lf 31337759301653) (lf 31337759301653)) (node (lf 175926223028280) (lf 8264925065921484406828) (lf 175926223028280) (lf 175926223028280)) (node (lf 778319) (lf 1130511269750145062) (lf 778319) (lf 778319)) (node (lf 3506477) (lf 134150351650836) (lf 3506477) (lf 3506477))) (node (node (lf 1026915284114751620) (lf 864785690750451728) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595147973) (lf 963875879145553984) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 1130537660177088582) (lf 6912794663) (lf 6912794663)) (node (lf 3375457) (lf 127555697705016) (lf 3375457) (lf 3375457)))) (node (node (node (lf 40133852274697) (lf 774702701744513048) (lf 1044943972181000240) (lf 40133852274697)) (node (lf 1433647) (lf 7379562404179991855128) (lf 1433647) (lf 1433647)) (node (lf 134704470319301) (lf 1130522263121756172) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576213) (lf 140746615554056) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 26939175854089) (lf 954857684640038947) (lf 26939175854089) (lf 26939175854089)) (node (lf 466969) (lf 1008893184392675358) (lf 466969) (lf 466969)) (node (lf 5973286937) (lf 1130534358420930582) (lf 5973286937) (lf 5973286937)) (node (lf 3178761) (lf 8560181039900245147660) (lf 3178761) (lf 3178761))) (node (node (lf 119307280507017) (lf 123158389325902) (lf 119307280507017) (lf 119307280507017)) (node (lf 1630403) (lf 8265060173910305767468) (lf 1630403) (lf 1630403)) (node (lf 17248821465) (lf 138001863180336) (lf 17248821465) (lf 17248821465)) (node (lf 3350935) (lf 10066722838) (lf 3350935) (lf 3350935))) (node (node (lf 1384489) (lf 900825483422728208) (lf 1384489) (lf 1384489)) (node (lf 15638012041) (lf 9298113886230101524552) (lf 15638012041) (lf 15638012041)) (node (lf 15638257865) (lf 1099005862830047336) (lf 15638257865) (lf 15638257865)) (node (lf 3195245) (lf 17181491270) (lf 3195245) (lf 3195245)))))))
set_option maxRecDepth 524288 in
private def p33374 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x497e02191c0a4bb0ddc2ee84a307611e663cc8163103e1bfc045525ba2c61e6a92cc7dd0ea5130e26184bd0a81495e8e787f4a4ab0a1c0f351d186ea16c4234838e89b30dfc1f091d089af135c29784d8a2fb01dc8be52538a0e494622b84d4a49f198c2e2859ea49b11ac1c751d38b8a12248e9511586fa4452925c5dd095e0ec2924c7fb01161c163ee8704864705fc03380a285df17bc03583bc85db0bb419182eea48f00ec90d52458b72181a406c1bb10191c4640a8710a487001c0ac52418376083c0f391f7011520362ea805f03d10ede1bf83b68e3b203438e523f847a1004052523d80e20eea91dc1470ad2135291cc4c5076d3f7691c8f5302d63f7291cc16902de3d6291bd23724723eb410d8fdea473087c1138fa6a46f3954726821d1c8d48d68108fb505a23d8a919ce371cae0b447235231838201140eb468b822204b2343c68b0b161a1a917c0c5236a1864134882b0ebb204c3ae522d8cee19e45f4522b84960a3a914c5c903bd12062408540a44f02bc06752258cc61a12911c6630b8a1a12910c35305cd1ff63bf87fc839b06e401882650399487e05780f2a43b02bc077521b815e034a90cc6b50dc9485e1a79176a42b0c74192836ea42709d413e824f01a1484634b82e509a5483e17184d2a41b02bc068520b83360342904c4590cdd481e05780f0a40b07141278022a3cb015c8f25203861a04b2900c0150b3d47fe2ef83af86ee0eba8fec37700c60ec28fdc31f066209ca8fcc1c30bda167a8fbd1110dfd47d608a84bd08c147ce18f8540a3e308c42f6806903f947be33b8679145d47b604487458e8a47ae41087008edb20543b651e98bfa079c8f3d1110fe91da640f8768a3cb0ddc1d7808923c71e6440f86fea3c31a6469751df8026006407851dd849a0a5a8edcdab059633828ecc3392339475e23891d590521f0640e87c0a3a70df41fb91d180820e82412c59f0d6e19a42a0435d86820d7237ac8250dea1f842b8481b90521abc37bc6f710350e361ba838ca39f207c3cc51cda39a473c7de82011f59473e10c820d1f4547367d28fcd040e3eda8e5c1b903994726033809ea38b1adc8e251c79a62347434f8d208e1f1c3c3a351c58cca15028e1c24d016603ba8e0c111025d46fe203841c81b3051c2b481b681ab035400480d8a22f0d5488b51bd868e039c0d551bb86820d828dcc6810cfe167a8dbc68f0da946d630c86c0a36715cc1b0915d8fce1fa43c441b3832e06ca367d15d0e750dce2a586ce826f1ad436686cf0cc616fc2cf41318262002c09b4371838200fc2e3823703b9029e1b9831906e10296053800701491bb6025839c8dd7001437686eaa363184420843bf80ea0efa8d7c573235b1b648d5c8310fbd1c9640e8724877f0dfc26785ef077d46a62dd839aa347015c08091a31f91469e2d481cca34704040298f7f0202015402791a2a3230dfc8c851a386fe3edc2f991a2891f13141de447f88fe123c2a051a585820cda1dcc37f0771468e8ca9187077e3f341f184cf1f961a7c7ea51a186fa07040268022a33f0f7c8c9519d849a09ca403c81f100d32d665a8cb30a81466e8cb87f6a3331724026839e8f2b1f743ca519790421d121dcc4c707c60ee28cac3e5232717948c35191898e0f8c1de518f8222463602481328173066c05c518b816a03c28c4c37f0771461e1bf83baa30b17ac8c1c5f3053145f61bf917c8e83073c01146fd8e8215cc37e87eaa2f70c7414e4737a2f61cda8c0c639053945fe220910f8df21cf23dcd10f0f7145f62f983ba8f6b154c22085730f6a45ee41987dea2f304a40958022a2ef093414e51758a8e125a8b9c37f077d45c68af8572a2df0dfc2f983be8f271e4c387c8150e1d45b619d836ea2d720cc3da4801902a20028b4c6630d05459e315862f1725459635a86cea2c720843c847c790661f1a8b0c7170fc11be637c87b88eb7209c3ad515fa2021f823e6c7e90f99457637b87caa2b71e543ee8748a2b3152c2185157867244da3e7c79110421f3a8aac775103a1cba8a9c79110421fda8a8c197033603c28a7c24d053145368a686a50d4e3f728a6cfdf0d5240028a5cfe5200a1aac80751498e6620b28a3c1a30d8202ec30b9136a28b20c44115143906a45068809128a27f0ce41b4513d861a0da289dc2f106560a8289cc1c5038e0cda899d13306bd44de1268278a26b052c0c65133a1e61b62898c6b5067a18d4368512f8d361a64800512d80ca028400480f0a25701b407851298cee1afa893c69f1f95449688d835ea2471be438a81068e5b1e0c38bc8270e591bee37d8716836b03b40da4773904e1dca890c3810706150288fc4e108a211d288ec1a10d7e04643388498a23744043c151198616064a88bc197028a06ca88ac5c50741444e3a19111903e1d2a07bc0df1e2d03d607a801101ed1fb641e835d0f171bf43c547678dfa1d9a374c6e90fda1612887c8131071443618580910292064a885c6d9051e20e43b2c8130ec944262b186d88ec320cc3b051078222008a882c1970369440e22b8498a203209c41250ff835643f63c090fb90661cda87cc1ab21ef20ec39fc7e90e7d20c64198830a1eb0d84879c83110661e02878c361018243be3c481a30e671bec39950ed8346041c875c72d104e1c4a874c5530ae5439e2ab83430351439630a83310a81) (ReplayFast.packedGroup 6 0x77298fc5c903b94c7650989a7027626f298dc32504f14c6602083f301414c5e2e481daa56b043c054802f25694c56033817d01394ad61bb92b523894c4e01f81d6a62301ac1f680a08f3b01ac3ce530f80820fe4050530d85e60bb2985c039071e118c09953098baa084c0f3527da22249a28d3c5df00c6444493e81e6890f0a548d3447d890e11f28e2c06123894c1e1848368a60b198c36386848e131d7438453038ef21f82074c05d252a0a2407453018be207f297fc2c124114bf612a859ea5f7124c1d147938b5a02a4019826301921e4c1c652b380be4aca97cc77d0e554bde1a7836ca5eb150c24b52f388260e2a978c60d0fcd16c62d8838ea5df169c41052ed850a079a975c31905e14ba602092e78b760e7a972c5e30c0d4b8e1118fa4a5c302c406852df88d649ea946c5e325194b7611a806901414b6e2f1926aa5b30be450152d7857e045a812d025207e409c1069034a5ab496c1d852d18ace06c2964c0a90dd54afe2499114a55b01ac8c4514d80d6453205cc40d0171351e6a28d470a8144ee1a9913aa50f0cac178527ba4b2169c01b87f722c60e3a932c5d3075d498602d82850baa079a92cc5a70bf9493e8ff924ba4b249a2920c25d058a1bba908c5c1073d47a637180a6a36f0d5481cc567220940968129039041240b2812c211044640928d3c5ed03f945be2f983bca29b17941de514b82c24a1a872d12122dd20ce2f89210904f015492048218baa47a240fc5a3257d20762ec92608e23018c38848138d7243923f9d14d22951fc61be92d08fdf014495647e980aa49923f3c37d249d1f76031927a8fb70ddc92547d98372469a3ebc55b236d0e2e1ba838a87230dd41c841eb837607aa0f1c1bb03c50ec61bb83b083cf06ec0f341e5837607920dac35703690ece1bb83b28f1b0f3c96447358f1a1cd2394c78d0e511dee3f4877a8f631fa43f3477f8fd21ec2393c7e90e4d1bce3bf86f28ee31dfc3b847078efe1c1a204c7dd08111bc63ee86f08f3f1f743cf471f8fba1c7a3d7c8130f5d1e9640987a48eaf204c3ab471590261c523bac81d0ee91de641387788ddf209c37747ab904e1eaa3bec8330ef902b641980ac8e1b208438646e7903e1b9a2c2c7f30b091f4e3f885848fa31fbc2c245238fb6148a3d3c7d70a451df63e885228ef71f6429147798fa6148a204c7a708110c5e3be83168e131dec18b46ef8ef20c5a056c7090159001637780048dcf1b9c00246f18de20012379c6f300094a5602e9294a47f062491f526980c649a2177c37f05dd49de1e59276a47b0dfc91e5229838248a28f8c1c323e1482635b9208839b16bc0e651f5870647d28ffc06323fd03660cb80d8a3630e048d843738d6a0dca8dec56123791bb61be86eca5a70d3c89f43b980ea0ee28d4c37d2351464603a9190822f066408b466f8d6e19ba0fec1c303f910461c0841083bf07040ef41dd838207720ecc1c103b1076e0e081da873b0df41ce43a386fa0e8a30ac6b90c291b3635a86cc8d971ad436546c98d6a1b221dec37f077911861c1846083af07040eb41b1832e06c20dbc197036d06be0cb81ae8da31ad4368439f86fa0e7a1cdc37d0735133e2f784cea3330df48cc51318a9644c2968c42b073d4b3e195832505d109f622b84d084ef09dc18e827ca59b0f848c3524d879e4932965c5ef230d4b2601b924ca58f04b400c80cea3d308348f452c580d64b0e2f59186a5830fac1bf84c505dd49e62e092788eab1dfc3aa52bf844617f2959c21125654af629384d0a5770b6c19b52b98bd21a5a8f4c1bb050e47a28f3d1e70bf946be2aa91aea56f002407952b58dd61e6a91cc5ef24711efe41387bea49b0dd42d3924ca4ab1cb41ad51c586ee49528b7d1c50a820454230449180ee45ba089c1130a8112062488480871f0dd41c741e9837607a2959c1bb0baa07a2930c1bb252a0a2c93052b181f60222957c02902d6022a92ac4a507611f560dd92548f97148c3e5881d0fa94ab62ea9264a55701c48b952a98b4e173c2fe52a782020222047c6630b8a023a952c5f10d2d1ff638387fd0bf94a8e3fe8706a52f060c94b44cda3ee0212247c4cd091d11f623e8540899f0dfc03a84cf07794a862a38498a53f17941ddc37f00d60eea40ac6090c811ffe41087fe90172054405529d84c616b420c9282a5371d2c15c5299830a4a5e01e80a2902319043aa877f1021499e2dd848b24cd1dde4198777062d49960dd820b24c91c462528710a52b176421e83ae8e230ddc10785df0e2249a2949c185252300f404f479d86fe17941f683ba893f05e4051449b8936149c24f43a186fa0e82388d259076103a607487110f391da619582968e971da43a5528f863a0a5a946c6070b161a5a945c34d05ce0c6c1b452898bce08d4938c3f924e14a1e01b846b021e0e3c09f92858f1e1c6640f8718a4f30df40239278a507182430f5281821e04fa93fc5950b2e008a93ec27f01e549ee1bb924b24d2496692c879ea4f310bc1cf448f899615021f4c37f0bc60fa4247527780ae497293ac667066d49ce2f283df24e316ec303408f89261a22046c08d0002023a937c375005a0e3a933c37d24cd47ae38b87388f2347ac3c8526d805a4742935c6630d2d499e0259266a4d306ec2ef81e8a4cf0fd41d05265850a079a931c27f01f149863cf925903cd)) (q (ReplayFast.packedGroup 6 0xdfc2c684311b9232146de8dd5006652dc6a781db03fe08b41178c511bee04041e980570ba652e62d3936ea96f097ca5754b58ca237da6e4c52d0a7e0df4218837f295609842d788f91b9231d463c80390ca232042e983c529670864a58d3290fb1372620c837d0ca63722a55c58d06fe0df4a558263295f23e4a56c0c3109d52ae0cc8c7518f231a42d681db03fe08ac116822f18e6308c640802d07a6015c2e985fd0fee1fec8b18705071e022c231815b02d204bc62f54a3863e0cc413c8c8518de06640cd8c892952070ca51802303fe08642c681db18d152a66448c850b460c7c198827918de0664193819b18da0a6414388ef04c231a40e091a1004631d41bf8c7900c60f1441048ef8332066c47788ed0045528e2e785a30332066c0e1802306fa0dfc63a8c79078a17f43fa91cf2945529e1308c68a94b066c0cc91a118ea009401f80491846317c1e9927b0bfa11bc3fd8c8d0e0a171ca52816918e608ac0ec54a58336065c9d280f118b9528e1bf8c79078a4a548a88c5ca943031c0d1549f83da0c2c123549d87060dfc26953d3818e068c9e9841ea937449436045f583e217d2a4cc1c503860a5aa4bc14f02aa008aa4ac5550ef1524e22b8505092d189e31386210b3d52468d58570a217092c071910aa91f0d542b48157036552362c985870d11522e1aa8145035d52262b481470361521e2b481470365442e15383490c7e442aa42c35502a606baa41c62b08615206a38947fa2c215c2a3ec55328f751c4a3cd1610ae551de0709475835651ce39b8570a8e303040d1543983da0a6a0f9c1f305d9183e3078410a78b4f14a1c546f8b8e077a14fc30b03e608fa14dc29f064a0a6aa10c55d284151b60f682eca8d71a34174546986a6519e0f69465a59e0a62a31c78b0a450a3e31f828e97ff19dc33c8bfea8a31514a285461869e0a6208bc45f022d517e1a7913ca8bb00f4050476186761b849d947598ec21d62a2dc33b22c9516619d94578dc20dbaa1ad435105144261a59108a8ab072c17e82d8a8a7170c0ed4443851e1d9c22154518dc24592a27c66908c15136347881b90361afaa25c6af106e1b5a8c0c0db230151262e181d8a88f50e4a22d1490349510e33b82d88f77150c3dd5441862a0b52a1fc1ed05311af633b86bca87b1b7c053543b83b2171c2e186d0a8731864361425b862a096c16a543786220b5a20fc407083d50d63e08474a86707e491054318c52188c2cf542f868a50562ad9414a85b1a3ca15c3450dad50a617a835ca60f0d349835427905e4fb2a12c30706d1508e2ae883128430d2ca0a5417867a505aa0fc5c10741507688d86c0a82f1514a0b541b8b8a0e7aa0cc45b022d1f1639a87c4a82f1b74a0054158d1e1b5aa09c823225106b62b080e703595046139940f8b860772a06c2d70eea20a435f540b86724f9aa04c45709a5501e2b285090b0150162038442a80701bc01154018c5a45929e8c23727a1443e8878442a7ff159c88b53fd86764f9a9fdc4e70ae94fe61a590f90dad4fde2f783b6a7eb157c20387b8a7e718fc36c53f1823e06823dcc6d90f72110a9f7c0bb04ed4fb633a86bea7d71abc41bc6f7106d4fa63e08470a7cf0d3c1b753e5869e0a729f1c47b0a8112d61d384b4858f0b1c13547bb8aca1eea9f0d3d308394f7e06393dd824e06929edc5430b014f6618680a6a7af4f4c0d247bb8a0616023b3c7670f754f5620f93d38f5e1cc29e8c03f01451f363e6883aa79f17bc1dd53cd8efe20b29e5c5c703b14f26894811f105a1ccc0d053c7882215029e2c82b0f5e107a9e1c7170e454f0624c8495009648429dfc04903ad4ef609c868d05d54eee17f8ec0a77307b414b53b78b7a07629dac07523114ece1a6830906d94ec638a873ca75f16d499d53ad9356268c073899ca75716f49d4c03f03b54e9e10a933aa29b0fb48a653a580a203fc04253a3a4fa1bfa883c06d220d4e862ef81e6a3db4cec08091eca73f1c14046539d805604048f6937ca737022c8d1808ca73317549cbc5a90bf94e5603892c2a72700a49578791249916c623785b0a72317241f787f0890f01bc243538f8dfe4e3688881e8a71700a41e89326a7131e041b053718b924dc29c3c04926b54c2e2da930aa70b15a488253838b9201340ee538180924cd29bfc04707394df62d4933aa6f7172402683a2a6f3174c1e6802b26ef16a49b75375805a022a958c02700a24ac29b9c4c707ba45ba9b8c04d07414dbe3fe8088897312fc25c8540a6db05bc046536b87b61fc29b4c42b24194d9e2d39360a6cb16ec1f887f0a6c701349ae52bf80964afa3f8c0470fe14d861c7838d08a24d7e20f87af0f4d4d7611793208fab176c3ea535b84724c829acc077233d4d5e2ed87e8a6ab01d48c953538b6a0e321f2c5e507c94d2e2ed802701f64d2a9a8c40b0c294d3e2359322a69b16ec1fa8606a6970a2c0449349a3ee079a9a3c5bd0c0d0f961f2923ca68b179c30351e38be607f2043c051252a478c0435343a56e027a8e4c17f23914d0624284c2a67f454c2fe533d80ca02bc8d3533b8062097c8e5533980be07a299bc4c725594cd62e381dca667149426a53318b0e461a997c06702fa028a996c23b007e4c82995c5bd03b54ca68cb87f70bf94b362f992cca64f11ac1c7532584320f3c991c5b52396456c1c753218b7a) (ReplayFast.packedGroup 6 0x49849d28d6102ba05a467a82df1b3d23be29f852d086223bc6d84cb18b4614fc0cc85350a5a14ec0cd9163232e07346a391a11b6210641e9838c8edf040429f852d0bd6461c1e083db07c610c43b791511ad91dbe08082630f2632c46dc827f044a0ae495887050edd35b613188ef194932c608080510f2636e46588225050a4c248fb92b0996301446dc8d5d1b6a168c11281fd23da350411586ab1b3532163a48705273531ce0cd8197052a03e2628c65107d11e4e20c87929007200c3ca838c91f3465c3b548f791ee01340208c3491ef310c01f8d4091df10644f143e986620c9c1f491510539204e67882df1b350fa647783e91a09197e2ab947487d323dc47783e903fe52ec10b821903fa179c62643e987d223bc6948d4f039a1d1c3b6891b0336065c07c8c9a87d323dc45988ef1a52353c29685350a7e14ec409802518d2308c2d7821723961d0c88888f907d231b402a87d487d3182463485af004a085c8e591970fee1d2438287430e3206e4006800f18a232042f3823318e6321463a837507d21ba432f86030b3d0fa62eb85d9192231e41f483e518fa31740b793a4990b31cc634804b0596317a628c5cf0bfa0f041e983cd07aa31d463c8c7d00964dcc8b78c5f18c612840298c2b82ba4a0247cc31f066209e40cd8197294e2c3247bcc650a5a14fc459804108620c7c198827911de34a46a7819b032e23dc47c81cd0e8e20043b6929d123603bc652491b851203f415c48f98082066c0cb8d4108322d5c14480ef193d23de02088f71856350247bc1ff00820864100891b083236e447b8d5c91df23bc69448f78bce07f2477c52d0a7e066c0cc91a1086222cc024803f004a0c7c19882790c1223dc47c8c751846317c2d688ef18da07f42e685e719020894a5248ef841623ba47cc26311f230ae20c891b96ae18fc5bc48f984c6310c08088f91aba07f42f38db9044a272a47cc28704162c3247bc049007e066c0cc91a1004a07fc47b826311f2310c66681011236357414385db00aa0ae43a581e6923707fc0cd8199234208ac1178d9b1b7205a42e7891b103e4a8c9cd491b864e0cb41e083cd07aa36c46da916f0be6464447ec4c505d523e613184190b5a4a745ab8803050e1e541c68391024e3304615822f07a6335a47bc1ff0c12012401f819b033246840128c751846317c2d688ef18da08bc64085cf294923be0cd8197050e176c02a81e70e9a1d3c3a9916310161c149c5864118fa03e462e843d274a31e40ae83b918c522ce18f833104f214fc0cc83270a5a066c47e88ef038207248d0892b11f2008c218837f116623dc13194ab191231d463c8c6d29520a641438c810476181461183c7122d23de1bf852d0a7e10c41988327190a38246de8dd511ee0a646b68287018e246a47bc5d9006607fc116822f18a237dc08083c700ae52e2459cd25063e0cc413c852d0a7e066c0cc88ef234210c40e0802311f2072447e832729560a6445948ef91fa0c7c198827903320c9c0cd8d8d1b92353c47b88ef0532070c0118cb1295a528c640865b192552b61be84191a2932c66a794ad190923be6a7819b032e23bc4598e09051203bc65848b391de066c0cb80f90332066ca5e81c300460df445954a7851203e462e4d4f9a9e529c6424dc99b1a23f418f833104f214fc0cc83270a5a066c218837d0046070c14c9263297a23bc6a78dc91909353e12f82631a9d52f6a5e8289050a35c2a5ec53f0a6a14b429d8ca1296b0a1c65a52638336065c07c4d8d91fa0c7c19882790a7e0664193852d0336065c6c68c6f1b2234ec931826508620df401181c30532355c477828b01f2328a47ec31f066209e429f81990a5a066c0cb88fd1b1a31bc47c8d3b04ca498c218837d0046070c2cb88b11aae52d40ff94bd039a36043a185df00c644440f3827f01f223ec0738ca2a96b070c6ab88d1040e19446c452639a7609940cc819b11ee10646be837d0046070c2c78d57073e0fcc1f88c3d0486081446848f998de363418f833104f214fc0cc852d033607048d08023086235f420c88f90182218a6e4cc6d18ba31a4142826111dd24ae0cc819b296923f6931831f066209e46e48199033623f4130826318d207040118263033606641308c69234214b429f843118da0cc41939151052e317449582850c32246a495cc6d06620c7c193852d052e3174142865322ca24aaa5ac1db0382163401148fd863e0cc413c8dc924c652d4296853f0862454447e54c18ca2090aa5fc34306bd23de0cc819b11ee23e401148fd86620664193819b032e0a5c47788b3004623ec45894bf11ed22ce0cb88fd11f222cca5fc0e7194a106462e54bba976080410b8c38a97734e41058c34a96f52dc10c820d1a7152de6a682011ad152d618f833104f2066c0cc837d0046065c45888fb064e4544a4c88ef0ca6039c65b5263863e0cc413c8dc90332066c6428d6d296e008c0e085971a9e097c10088d1297636f4a5e8dd524c61d348cb937d296952f68c383e107be090aa5dc31f066209e40e08d4f190a097c29f852d070a10c447b80c31095498e0cd81970bbe018c93154b7863e0cc413c8dc91ada32140cd819706fa0dfc6de8dd50066177c03194bb1a9e097c2da8201239652dc3a154bb8b1a077aa5bd11124c74bb40f392631961372629f81990a5a066c0e1802306fa))) (q (q (ReplayFast.packedGroup 6 0x52943f78ccd0ea61c141f44cd7a6fa33e46b494ad1b720f4466b54b7995a0f4c6524cd7a9d6379c37f94a507d2335a9d5d2b118c94ad62d285fca38f471c6c48c6f023601c465180771aae013c1968d25256a4d2c6428d90a56b0f041e98d8d1af9471e08d832700e20cc403b829729a20cb464294bd139936362149198990b535c692432d9a4a32141964d498c9a37ea680c64d1b210cb61968c30990b195c0ff8c85044a085c6a685c31256046c00381dc990b195c0ff8d89043e34ec2e1892b0236001c642492b808a24aa674d4bb1aae34ec1028c3c986b33a461a8c4c99d333a46b482051a9933a6109821f1a7130d661c8207186932f60a5818e9257170c13881da865b32f46848069065a07fc686811b1256530a65ec32d1a220824686432d997a062419682e10cae471a660c42d24150cb66748cbd03fe536c19680990b6f066c6c6811a865b16dc0be8327065a3302674ccbd02fa07fc049806929b60c9c19685b719834b941784cbd83fe0cc4193852d0a7632f46a4806500d201ac033829719d633b464c8cf5041a08041428cf919d219249d5938706e233f46608cb91a02127421e8cf108de2ed26a4ccbd03fe06640cb811b0076028c4958d4919ca056417192b49a93352416f8ce919da086467c492b84e224aa95ac5350a760fb420084d0997b32f46cdc0070076046a6c6d20b0c5e033a6a4d4b71b12366c6ab4cc187f218bc9744cbd91ee04e40ff85350a5a14ec052809d07820ff41ff83e7009e019403484d31b1a125c6608cbd0b86076c1388d491b72335c6e894fb1bcd35260dd85d5041a328c6378d851b024ad46624cbd8a7614b424b85350272134c65e94fd29fe53ec6a482071bcd53fe6e882071a8953f66a082071b7132f666b82071979330629d852d092e14d409c84d31aca35846ae8cc129f712942358161154553e6105828502c64e948fb81e2a68b17149a254f7808e10ac90554f586620c7c0cd80d101aa011413a54f3878e0ebaa78c03b014153be0cc819b038601dc01154ed840a0222a75d11103c553a62898509076d22ce4599186a9cf158c0d54d4f9a9e099469d54e58b46084c2fe54e3a37a538687e835ea9bf36241e68d809b6b0f4c1ea8db4a3c701dc8f154dd8f060d6a67bc4ed027633daa6dcd0d1a42083468454d9a9b2355c1128d68a9b3082c1098d88a9af192c69a51f9a3f23202a6acdd511f323e415c52a3a546207aa69caaf01ce2c5294dc28725361f52388c3cb0e21534608d8d0d18ca03f40808c9b00ca30c2a66d4d1299a0f141e78dcca9a336c46dc83c91b695336a668dd08237046ca67c6591a6923de2e0804107e623da3b7c76f1a2953361e18de6a997174c92c54c99baa16a499454c7807a04d2495c03f12555316640825f1a99334e6698c74a987341410a8d10a97314fc29a852d0a7631e412f8d46a95b32b41428d68a957283406389e0a953031c4e54cd384be3502664ccd302de3322a53c08923ee1f52266c055099a1f52a52c1990092061c096534587de4d12a51cc6d1ae235846fb8ca0a6fb009c0168c748e1f1c3c064536fa2261f52634c02b004e31a26f0c217275d311e024946e98870f049618c4307aa0f4c1e6936e9887311c1e28c429bbb040401382250a7e14d4296853b1a8e36c46ec8dcd04be4df42e08c510852012c1cd87470e923344244876d0e0a377415c83e90d320a1c67a8de105ca35828c1c0c713b903e619883270336065c07c9183247951d69549295194930ae66e8c2b19f94e2e6f692a91b694de602880531956464464c536f9b6a1b9c6d8534589120e6a940ccb119e149fe16f8248a4c736c48d08d40a49b00b4a5c51f998d231e48d0c05726f1382603188209bef02a407e80e9887a03a26eac21926f9372602b83b09b7b18348fc4d9b840e34ea6c6c199025935b62e088f6996306640cb84c702b132160ff821f03ba34ea628c5c107de23de214839e91df083c0b7808a916706640cd927e8ffb16ec1fa93448f2732140e6411b823634323b5c9e101862dba08dc11b1a491b9e1f192c287d3014c0ae8084823722cc18f833104f214fc296853b07d2046c373876b0f26010401e8431092e23bc62888f71b6a0ffc1f38db90ffa36c2628c26308322dec4f18c5101fa308e8a88c9691df14ec2968041007a125c29f84310dce098c611841916f6314466988ef25863342628c46b1a39308e0208d148ffb16bc10c85d307921ff2477c53f0a5a0e141e1843116dd1ff699481cc8f27046c618476b863e0cc413c88b307d2046c61886e700823454296853f008210c401e826308321dac20c852d0a7e10c41fe92c316de33441e2865119ad1dae1fe92c316de1dac3b7cd19078a34823b5c041007a1dbc2f0876b24891dbe296853b093a049c5bd476b812e047c53146e7804a308c020803f007a31d46a78c6918be1b9c3288c808dcf16b410c87d90e92465c3ca87f7249a31f41fe92c318f20f142e985fc823731941f488b3004a0c7c1988279020231443b5811b0372454465641b980ae168c11283cd0ba64dba08dc05706ee040401280a90ede1e4c6dc804d0096353466b81b9042e07343a187490dce1c1408d80848f2704041e387928edf168c11283cd0ba61ff4958476b804a1dbc08082631ba2089465887010e9a1dac15c827f11de012c6689263194e) (ReplayFast.packedGroup 6 0x10c21d8d0d01fe308c37385f300ee0cb407f853f0e06173c3fd927b0e0a11ac091808b22a24de2373c37f29de0114021807718e61e541968d25085a1b9c06a82590fba014407f93931b091f7664f934f19551e5666280ff192d10ee047800306fe53bc02185a7065a349421d87952552193466e4795865a000c1bf94ef011e010c2d3843b0f2a1c0437f91630e321e34642807706fe53bc022804300f20cc419387dd053a478c12482df0be64de403b838525524e2c61583e3094245ba3eec0db0e051e561bf94ef0086169c21d85f300ee0224046805102d64de46398703a55214fe29f85350a5a14ec8a88cb48877001c3fb87fb22c61c141c78089011a014c0ad812319720b7c6588cc8886b350466685a91b82173c2fe87fb0e0a0b2c1f4881283ef169c2ea85fc83b735042e180e984e2077a001cc85011e349400180e91b02364402b8cc1004a174c05d832d1a4a011c0228d7d1a7610b406a82590fb21d0c3a491cf0f2a076a074cd250a7e14d4296853b01fe03a40fb8cb51982001c8a841f78ba60cb469281f7085a482c06a8025008e011412c8d410b5252c20fbc5d300ae02ec196802d25521fdc3fa9163239e076e1d783b1087210cc9b340e9865a34946ec842d198253dc06a8025008a36c412c8d452552466c3ec4003811e0cb40fb81c3086a000c0748dd90b9e076c95485a70fee1fec8b18705071e0224046846300a6056c67a82df1b3e05a492f8cd083b70cb46928199033636c41be804700461c0c027937681d302ec1968d250336015c2e991e501121c0437f870522c6465c8e787fb076203a421d81db1b821f7421787d904b2035a0edc5590b4e076c1c6443b8ab202ec02380451b82354c2d3935303b7101c9b040e9865a34949548cc1008e0114931400383860cb4692819903360094001802d00561f7438180e9087601bc011837d24c609c40ed47038a7e14d4296853b0336351c3818db08fbb066c6e087031aa510ee0cd8ca50e06327a21ac1f7011e0cb4692819b086a334c01287dc886b01bc8a841f7865a0cc4193829903ee015421a8d811b22207421d8ca28fbb00b40158d7d1a761c0e217827101ad10ee0cb80f4886b07dc0478d2900aa0cb4692819b0faa4a6c3a982590e0a022401281da83ef023c1968d25033635848d08d3904e201140edc42d01ad023e1968d2502365344003804f0fde076c037806d190a10d421d808f18da358467580270ba6022437f8705239e1fec8e294ad18a23592047c32d0236076c0378c851a4a1fbc21a843b00da1c0c9be8027005231bc63c81f71912317c70485a5011e3232381c11b009e0cb42ea94d1271e022221dc11b009e53446c48c811ad237ec01394a6886b046c0038ddd086a379c6e84435879a10ea0fbcc8118c631b464883cd0fb9076e3f781f7086a37446c0811b009e001ca688c8518f2329c1968d251bb210ec9a581db294510ee1e083d31b1a36c20edc2891a4a170c19692b10e061c143b687fb05724aa412c8db103b631441158dcd0d56367a21acd250fde046c027800729a20cb463483cd0ba632dc0398435004e02248f286ff0e0a473c3fd8c5d19324714655843b19663144a3a443b80e6326431c843a98bb046c0398d25087a10ec3268cfc8877174c69291c5087631743268dec98bb001c6928c510c9a370221dc5d3065a496221ac5d3079a0cb46928c5d18c64eac38086ff22c6473c1d783b1238a10d421d8c7d18a24df49b38c74996f0f3408d804f065a349465b802718ba31b440e864d191132de08d83cd009e53441968d250a7e14d4296853b01121bfc8888d01194632843ea8cb50c9632da680c3cd0236013ca68832d01121bfc8e791111a4a4a54680832d079a3494930864d294533e62098cad8b4e0e323f4c5df0fd131a66928d89195a320408d80071bce37dc6a441f78fde046c02794d1065a3494198832718d237740448701232e33e40fb81f9052d33e66e88d8129721f646a241f7823647e4a68804f065a31a469287ef1bba022437f91cf03ee32148d08d6c83ef046c03c824303ee01cca68804f065a31a469287ef1bba022437f91cf0e02465c00a8d891a9a32046568cf9275e47b46fb87db1b7216cc6fd8e0325e237fa6eec11b000e537c6f383c11ba231e41e983d50c9a37728fccc6923f61fbc08d800729a20cb46928197190a334c8fc8de72972329ca698b0c9bcf0f341e583c71bce31446dc51f9865a53443f78c69190a14fc29a811b009e14b429d80890dfe473c4e691f91ada351a8fcd4d118d2334c8fd811b009e53440cb91f9273a097ca698cac9adb327c94a8d5299a7537c6c08ca31b1236442e7843d23c91fbe03c811b00ee1fbc121832700e20cc414b804f000e0cb4692864d1ada334c6b48d391aae31b49ab8d5c9adb0f6c6b64cd38236013c6698d911bf6354c6448dc126af0f4c9ce4cd398d247ec08d804f29a2471c3a98705011252dc1458b0d25de334c1e994c4a5df36241e98d7ca38f176c3ea81e719af0a2c65147ef823601c403b8075009e534403c832d1a4a471c123864d294a1fbc6c88d7d1aae328c6c48c6f07a64d2a3f7c32d19ae1fbc6598cad19424bbc65247efa7561bfc38291110ff652b43f793571bf552b66b48d7125523572a52c3db1b19335e1968d25078236349be94b719ae0f4c6da8d5d19e2)) (q (ReplayFast.packedGroup 6 0x4c2603f84ff02ed0a460718290a5fb03842b08c72a5f71b947f44f359dde03ec79a52f1a4aa0672977c71703454bb61a9829c8db71a3431c86daa1e30acc87852e9a35627d28f5d1eb13e94b7e6c2836286e718ac1b952d58c5e09d2958c55f27e54a7e3728fd6a52b0d0c6e052819b3620f2931d17d09ad498665093bd0351497e293853708614606884918129cd48e6360922fa292068a6eec5631bb948a603280a0a417046403c818aa247448c39e5201874e11028fdc347035547e68f681a0a21703b488551f3a36a4f346cf4d8981be0d1c6c451eda2921afa8f3c75d0e6147961728244a38f44140578dd0a3770cac14c51ab8e5a0d8287ed0fd06c136c63028db09b3f18646cf51a186820d0c56e519b8176068a8b7c32b063a0cc46fb510b81d6008a701c9071212167a393c7270f1137fe39c871728e137ee15a82b3163537de89c92fd066d37b615682b316bd379e15994710e5a0d8a6bec2b31af9377606f81aa9bb320043a34dd18366441403680f28747011c1d14dcd856a0ab45924dc181c215840d54db98726144424d4db5855a46ea6d8c1ed0136091a6cfc0c5083d35a630c8d6884a309449a84d9b8f160d7a6c8c6bf023219c424d4d898aba06aa6c2c7831b031c5c4fa4d7da36a48bc41783130f160d826b8c55d035135b66b0865c9ad30314134477f8efe1d7a6b2c24d04e9358632186450b3d357610b91ec9973152c65c481d878a2072266c20b0999355e02a94f89aa71754a724d4d8aa651da477c05511dd1e4e01887929a9308649ce4d47879e4e4a6a2c0392649204e03b88129a83015ca79429f81220a7a69dc55f22150fa601483e89a73152ca414d298ac64fe2692c0272735347610f91a09a1300e49914d01806e4c9a67ec05b25d910261bc84089943158c65046e780d61b9a67bc03926a533d603193a099e301948a84ced87a249b22d8c0370b6133ae03a937299bb08349304cd786fe48e23edc0610fb5334e1a89038902b10f42ec8289102906d60cb81b481d3170c07444358b8a10d2668c04d262d333619d945099930fe49744cc580ee45ba660c04d245132e635a8429084647cc8b24cb5869643ec4188cb4996f0d44a434cb58ac632840d4868d02721352659d44104cd32c692a94a09957159c2878580994f0d7c39694a0994b13f4651c57122c24fc2650c34b0dad327e09081a0993307b491044cb8bde132c1de4c978aaa15c2648c1f10c8a453a646c5510ae1322663f8c7d0a8132161928c79863209d2639c1ab27620422636c55d027606a2634c6df22d9318e2b891ab0dad317e1a993b898bb101c2914c43828a0d541734c2b85320a740579402984718bc13c4ad781862f1a509c63506e527d606181a281d3011407448b38b7e36f240ec02d0b4e174c40e808b0e021bfc8b191cf071e13846e4481d8ba600b42d384f909de4b541c748138be645cc2b487ef86aa06ca3cac05526111b9e1f394f08b6f458c985443580964bea1d9c3f9253d076e27f84fd09de30020cdc1990336076a196cc6501f6326a193d1e703cd03e61e792de810b169c1e788208007000c0428c30812b0c3411f40939a2a34741e18d18810b34946cd85b7010a366c07c832d1a4a14d429d806b00d20254049806500ce134c21a832706620a5c0cb89cd133e26d44eb813b0fde33b2042c0f91a4a14d429d86e702365344035806709a602141d98d8119da36143ca84a514250ece19680f90dce046ca68832700d20cc403282970766021403585350a76019c2698d25032e1e543f789d101224c723f7cceb050a32623cac8f729990ece03585350a76019c269819713e227344fc89b9012233dc4d140858dce046c03585350a7603e403384d3064e01a41988065052e53441968d250c920214a5e879504762732042c32700d20cc4032829700d636046ab808507651e5608d806b00ca0c9c0348331052e5344a5e879513e227e44fa83a729711b9e6928d9b198103e637380f900d60fac6cd88b28fbb027c0508189048103e60018c311b361f7407c8d2506620c9c47b8cc1086a046c0348065052e204c3f78d0c9027019464d47ef80d21dbc684828513e11f761fe86e68f2b5344198831f13ba273411d82728dcf000c618453f807216d48e543b39b02018c6c8819700ca019c65191c719da10f4145875315ae2c843cf8091076604ec53a443b8c5e034221accc129a1000e00180f99a4a195469a408f802e4802042c5d90bbe35c2001c079065a34940478003078249e49778d21079a0f4c6da8db10f2a001c0128043188633346e080f9194a014407f8435010a133437f8d5d0e3217cc8b791910942047409f8cf0886b056c0ae928083b707040228022800734840478d25000610d4012802d00561f740ed44359a4a19340478003087614fc1bf832d0dce53bc0238043008a35f421a80ff22a23292373c08f000610ec29f832d1a4a1f746ae915100aa35f465280ff0dce02223eec5c126d51b9e6be94bd0dcd14fe29f8d248877023c692843b0a7f001c660443b9a4a193421d85a7070a000c0478079065a0cc419382990a7e355c6c880550f2a010c0228cc504864e4c6c283e301f2335c58f47959982349229fd151297a14fc02886e70e0703fc04446e78dfe1c1488887fb261252b229fcca10a7e0154410443b80060dfc047807729de) (q (ReplayFast.packedGroup 6 0x2d4a1ecc5fb07b1570e3d88572ab7713c427d8a1096a72d4cadd95c7161d2d4e5a98b1d056227ba831c289050a418aaded5c32b7942261459088abb3164c2c38682948b13f42788a44abaf13c458255d58bf61aca084c0810211449689293eca06f3bac1329036aba7155cae8c3432b9f15cc39b81aa95672acc56182b11375573627d8ae0ab970d1c32f55c989f613c45e555c785460a9c4e755c5855a0ad452755bdab7a277415789ccab870acc15682b516190f5e03f83d6ab830ab41598a5cab7f154425853c58c324f12adec2a50552272aaddc2ab0546277a8c0c83121f609341a99180ab73004c0038134ab6f46aca5047ed868a1fb4a0a55b58b36163434444db889e136aad9c54923721b32ac0c7172202068c36080bb2b0153be33c94eeab630cdc16d82969e6b3cd473f41f583ea091aad7c5c70d09560e33b95828e8b022c3a291ca81f73afc72580fb1e2d56b601d920ca8ef0024a3b55ab8012001c07854278abe038ca1355a98a924592ad3c1cb166151be96d946eaa43050ca90551d8612029a384d51d0e120692a88c339069e54426eec3491bb9569634a84d6ab4715a4928526186a64982ad0d3cb289248c466093bf2799567e0e58fb4ab3b4f2ca2486caab37004c099559983963e92a61d4c3269520962f78824ab2f0c34a1e559584961bbaa13c63f28094fe61a5942728290a3639c873d0dde1d9415d93f90519284e19e8a12a3d747ac6e0548380360054a415593867a0cdaac8c1ed0616310a9d0d0eb2741541ea8381a0ab1f45043c193f2ab1b074413b558b824e3d7aac4c1d104814876301921cab0f543c4fa54efa9de5412077c01b002a03baac2c019002603caac1c679183d560630b8276aaff047ca7d93f0aafb010c096472d8e5a5512abdc33d0c6a539c89855798c5a539c365557785820ba2abac1ed06a64c2aab9c64d04ed55c60f68353229d44ce1a29132aadf0f9c04f556d8202396aab5cf2901fe396aab4c01900160342ab3c01901a1559687d88312301558e2ad855f182d558631c86d4aabf0d34a12555d828a152c0cb856908ae494c34a8541081646e26c2cd852a89556ea879504aab30bdc9ce93f0aaaf45244fa5555906a20f4aa9d50d1b3555460e081c304811c663a18719028153be09394eeaa9f04c40908f52aa9b00ec068513d86a244f2aa5c2bf05d555261a8954786720dbaa8ad5150f0155161a29524a75713749d555438c561b22aa0c7812a7f20c4a0a54bd86fa0e04a5e8d38aa7b0c74a62546f848251bc123553b823e3d42a9cc04503bd54de1a6830706d554d62f2859eaa670c6c175553186aa4e12384c2cb058a1c24133552f86a231a2a32c35303da0c1ca97873f10763284884868d0c725192a97c3070696158ca5c81a901b604e4a95d52b18bd3c061d38f00aa5b0a64185952b865632624b8c9710e5d54a61a29527a2821e0ca92c2f906bd548e7a992c780864b1aa90c2bf1931547e18380a6aa3b1cac39887770eba0b0aa8dc299063a0da2a37c03f28dd0b0e18a82c304cd54660a2928a8de7047409286f2aa2f09d40229320aa2b43eca5c5513807e0772930d0fb106249841959180aa2309348a388350e7246028a2d129228a5052a87c735105e44a2a86c7172202542e0d09509859e1afaa83c2d10d7d541609381a0a28f1c5c8809146a3030d2c8c05503807a04b2a80c67720a553fe2c38684a9fb1c5c0d054fb8e5e1dd416954f98b721a12a79c0c30d8553be8aa82d6a9d7002c009809c8d871b0c0d154e784f209d4a72c0452669537e00d800d01a1536e1c1837d0929535e06a8ed0a807500c3c054d3869e31a2a62c29d053201bc90354c38022001c06954bd803a003c06754bb8ac60d2c0d454b98696539a9e6c547086214dc24e442188424f348da54b78c72036c14d54b18a0a115ca56c39322e9529e5f091f317b1528e1588b3080e701cc14d5499838a070c14c50f9a2120d2c2b190f8a90703c4a4c41f183e20a6a0a9c4570a0a151c1c98494829b054c0a68022a8ef001c0794c1d89f230723e6c7cd096151d622f8540a86704e40f082e692e31c940b9496f92de25c401152618ac60d2c87d883124c1110e1a480e30c7e157c20384429bdb37b4a198b9ea8a3037c694544186963702a19c2ad054e2db2a13c83b0e7e31b2a01c83119410db636f836ca7f3078417453f3868a0d82182c30500fa05da9e1c361277b446c35f428f8692038c14753b982424c9a0bac30502e947b699191e78e6620ea829d1ed28e139c68f382669cd7087482946c38e6a1b0a72ece6b1cba087473853b18a7214ac24b53ab827205ca9d0c0e3020d43be877835ea73b1cb41af539ba78605da9c9c05503d11ee62af87b8a71f0194034829682930524a194dcd9b9a2cc41558b9ea71739fc82b820520790db61a8836c82ab15a40aa81b6a6fb030c0cf53798d1e34a29bbc659014d4c2e1a5930aa6e73dbc0ae8f928d8720bc361443b887609ca9b3c1b300da44129b0d21f035d4d5e9a98c410446313a9a9cc3f1af6089c6c5521d8c02167a8e1d1c3243a09e29a7c32b04e54d2e01d809ea64f068439a9426a64b4c9410d820f1f454c9672482031c8d4c8e1a49414a63b00ec139530b849a0a5c8a780db0c724c2ca73530180d24c0298bceeb1cf203ec797530ba1ee4422148c63f0521) (ReplayFast.packedGroup 6 0x9fc3fb87f501e603d48b191cf0012159c04f8eb11e1615ec7554eb19a02471475b81791d713aae03285d300c617f419387f504fe473c8d380f523fa002400c80b50942027c3ee91c90a1e06cc194854103be162c2304ea780ca311c7534ea384c2472a623d19900820e7c1ce9319188e027c2e285430482060cb0b8498992b31d422592c50892035442d864d0ca632547514ea79e060f1477d4c95a58a3c0c1e283c91d8601041cf839d0b12150c64a8c931e1615dc62384790a8200442084ea3889203542258ea7043216a475a85d51d6217f475587f704c2465c7514eb58b5208647738ee304c2174c9948ea29d4f11242258ea71dce3aac76d8eb12332169c77c4ea78b463ad47718ea71d63016c7584eb59d5a168c02e8ee91d630834142832698eb112c962844901aa216c326865318fe31d47818ee10ba6035410c85a90bfa1fdc8cb8ea304c23c3a751cb6f16e2472c29f8407006a4f5c20e4c7598ea0f247814c759e060f1463a8f0a9903098476c4c7f80d200fc11680a098eb31d40208efa98eb01a404f850f073a3bea623c041013e143c1ce485b8ca63bba3d9c44901aa194c7778ea308920354328864d0ca6112c31c885b00ae311c63a82250ba61ecc07f8ecb18fe3af23d9c5d3044a015c03c80d5141e28344e8840704864664926841d1df21ecc0dc87350052069263fc5a31aa60c9c3fa82a7239e2dc476a91fc98eb1124329865101aa3c32623c3cd1e19216e22480d50ca2194c225885b1e0617ac96183b70022001c2b291b118ea320c6408c7d1e0a0f446238ef698fb15ec25c4c7587a60f5463e857b0a060e7463b8c75097131f62b28ef518fe31f4623c39d073e1204508c5c52205216e751807908920354328864d0ca6112c758885b10be27845068f0f0c32285c2a29165199a1b2418c831d13fe0abc15289d113e2090c3218645052e311c8dc93951d6a049c5084eb181fe3b149ca8ea09d47112406a8653089645f478184490ca60354777844b0892194c326865101aa590478683cd0ba6015c31c8eb101fe3a8c76585a30bfa1fd48e792651b923b5415982a71d42112c14a91e917293a8e76580ff079a174c02b86390b4617f43fa91cf24ca372476a8ea30456121c7504ed58ab22dbc20394050f6e1c5c3d5877926fa1074228927a9d470acc13082a71d460a54243830717293ac61e68d1d13a22784506964304563b6c0dc8619005a00a450b8ed51d62151495f86c8ac8701e412491991e1e06e40168efaac833c341128ebe864f1754193563f824225c464f563d89e2325ab1dc3430aae46cab1cc339228d58de07095d2ac6b159c1a881b2ac6700b42d6838e8e8b098410b8744a49300b411385d324924962979c515089a118c979449f80ce00f424f5631ac623a5485483d1218958c6b188e9b078e42d2b18c3c307963a323a5c063050e1f543a582b6ac5f080c82b562d80ca027a953c02704164a9aa76c02b29d958ae02a820b011147f62ef91fc900710640198803253958a67d38fb9040a3932b13d1ab0341589626f8c8cac4701a4173562186320c6c2678cc505cd587e2a18494ac3b046424d561ba812115c2928494ac331594a04545dab7251728add5ff29e10e468ad8390ac2f14bc2c0561589fa15d2b09c6e10d99440e2a18503220557b6af6856caa2b54541b1561186724c1ab07c33b0dbe0dcab06c5e5076d582e2ba9563a2ba5512318c6310d021b42a90c0e7221d50d6894867d286954661a48c62a9330c24a8c4db1861636c240ec05710394c361859520a5631554ab151ad86924ac2655c5431955452e19880030c2e0c7c13c4c2ba93230aa844c1392619418e1ba914aa0a315548d685709e5f41447958f45050e3cba828d06321124142b04c019025d581e18c82eaac0b0d1487755cb81be572ab01d149236958061a18c6ca3f7037c8fd55ff8022001c06755fd8be6167aafcc55728f143fe3f0857281f703ec87f8e2b02023a8298bc047073d3aa698b95f91c5e040475443a3885e0e8a12bc2570c2957ee5598e8f9d123a3c74b55f981fa03fc71255f78aaa50aaafac555068a46caaf1c1c12bc557ce1098d58a6a70d148d748d591aa4d4a9abc419129d269e27d84fd134d23667258fcd04263eda46ad357044208946d2484991b22354156884895672acc85583c72179578e0e282749d1f0f147474ab3879a0f4c8514aaf95662abc15a95e2955f2abc4da55f18b8618da5f2c2ad16ad13a6af88a8509d22f92af8c4f309be2a1aaf7c345278557b68af86beabd70abc65855e991a20acc46b4c638aaa318aaf3d5e7136d57860e095e0abcf52844df55e5abca2144152884aabcb0acc15688eca753170c9d455e3936e0abc55953e3890a4f8a3c8c79111dd57860e1823eabbf1c5ca5054738b820e6a1d1c5c1074543fe07f80fd1c3d40fea7a811a954713f4551502d80d600fc050502b8aae51cc0d44e6581823992813c34321fd2a8e27384f11545399606389be9cbf00fc9144e5d9cca39bc72f8207043e3972737ce65044e084472e4e5f9cbe084c8134e659cca39bc101821b1cb939be82c82051d05399681f902d041e3992731d5df1cc6081c10f8e6e9cc7398c109902aabbf411474b820520bd0ef61de95dd8b261182aedc1470a16134a557c2b3155d571e1018fa4ab7b0a9c5ce4b53ab7a))))) (q (q (q (ReplayFast.packedGroup 6 0x3b8a232c4a10d6e1f6c9528dc6875f245c11583af0d4e36721d7c1ff122e08ac9c983cd00ae00b440e8db3195a16c423294cb0fea1fec3828efb079a174c02b91cf075e37242ac84a127ae1a9c6d68c5d0fb61ca40b953d78d6e4a929c9c3cd0ba61adc3c791cf1b921a6435384a1254a36b263dcc7b1ace584c6ba92b50d3235da95ac6b71b0531ee1bf86b90a7a0cd4299852b03821a7c6bb88250b8e31ea644c6991ae931ee3528d74922f245c6854c2f878a16c248bcc890fea44440fb891718f64f5c0ff961318ae1a6462c82e3101a30ba644c1f718f64f5c6448c452c26315c3529617189532260fb8c7b27ae1754b098c570d4a312c35b869918b232241e28c491b0717bc2628696991307fc92c4c7bac264f5c9c991110fea31ec1e681ff1912175464a85fc99134f5c63d83cd272644443fa85d503fe584c64492b51b2932269eb93930ea61c1488887f518f60f34b098055254e354c64486a51b06323a644c53d0a6614ac29c96171bd603a46444d8381d2383263dd39322221fd49eb81ff18f6360cb0985d52c860f4c92c56439b8a1a946db4db38b4e0f4c9374d838d6e1ad4ad78d83294a377c3528dce9b07360c1e083db1aa6375a6c1c5c906660c843f88279198131eeb0b89172c264e4c88887f50ea61c143a6916300aa4f5c35c86b52c860f041f18d831b664a9c6a9802d195a31ec6eb84130b8609c431b5643992a07fcb2183d324de3bec231815b0a3a59162bf8d36ac871ad46e5857f060e1b92b20c6991c25585e660937d809a0ccc190937cac271adc35a95aeabb301c4079539383fe4f5c2ea9392aa6b1ae419983290bd64e5414b8646a7af245c11c8d22a6fb4e446288278a6d717249be936b19054df670a85eb1bfa096402a8d8b2653040494d51698d6e1a5c250924a922f245c0fb8246922f18040e085bd258245a448b8eb50d721adc70a859f26524dd632d8de4a6530ca4197932905d14cde347924aa6534ca41e381ff0d6e1a5c25084c90296492c6b3816f0c0a2242925d24b23f94ca632d8dcaa2d345a40fb8c4f2633196c62d52c18d721adc1bf9534a4fb1ae429e83350a6614ac6e38db306fe2092932c6ab0d4e37c2926c5c90d6e1ad478151a78bd231522f2c5e5048d365e35a86991b2e36ac24495d8922f245c6ce8e1522d218046d2491783ee091c0fb8c41234e36841e381c10b7a18046bd8d5b0d720ccc35b83290b3e493414c8da9050e181448b524d8c9e36ba8d3c6b90d6e07041bf91691b4a16f4a9a516983ee17dc1235113a4fa1fd21c6c41907193c3e34e86a31c0237a4781c4890d053bee1e993749df337a48b18cec9dd30f341e98db29dab372c1e38c5a83ef08b411b81f71d6b0cbc19482e6877f135495641f783ee0f0475a83bf1d63131c9da4ea79d623a9a1dfc23703ee0f0475a84cf077e3a9c75a81f7078208dc2678eb1077d3ad60fb83bf1d6a32be6578d1a9d6b0f0401f91c89d4f3a9c6d14d599ab20f141e48db69ab3373c1e78db2995f0f2468f45a18fe209e21dfc23b1a4507de11d83bf03ee16846e941f7877e08ec0ff81f7222208b49348d6a8b430efc11d81ff03ee44441168d6b1b161684657828500b6078a2d0c23b045a0efc6c581ff03ee44446b585a119f600fc19983291df20a6477445a18d72017c99c87d50b9a078c2d08dfc877f08dc1168329065e0b9c11683bf1ab23b521dfc1ff03ee44441df81e9045a342a6acc32f065208b411b82e907ce133a1dfcd59077e08b47814d59845a08dc6ac8efb1d6a018c3508de29e07346c0318d0a9df736840318d5a9df30f9c9ca4ee980ce0f9c07a809f290e4ed26acc22d03fe07dc8888d5903ca342a6acc1ff045a08dc0fb8d590d7209fc7748d77050e384c2f586469dd308dc7738d978d421a7c6d14d59a222365c6ac4ee787d64cda6cbcd7b0d42365c3558d87258249a46c141f7846e08ec35a878f03ee362c6bd86a71b2a171c3508d970d56361c8e98d7f22d2169c231838f091a00dc66341f7847608b40ff82370fea07dc6914edb8b0e1a5a75cc5e90c8d385635c86b703820df42e4859e8b4309fc32341f78d7214f419a85330a5607042d0837f03ee17244128e1483ef3ae46ad81f71b393ae61bf86b90a7a1adc19a85330a56070475c88250b3e17ac76d8ee38d42371a76dd2a91db31a847094ec59c164aa46df4eb98b86171c75c85d50d4e35d275cc81f0d4e38322d0c03f0b423ae476a8ec524b2367276ac5d30baa358a762c81f24b236fc3258dca9d731ae435b81c106fa17242cf85e91c293ad63508d769c2b3854758c6ab0d3e36b270ace151b4636b48e986991b5538563538e151d4f1a846f94e15a3a61a8470b45a18b4236846ed92a90d4e1aac6d98ddf23a6373a2d0c5d30b4236a440f8e0b0cb238522d0c5d3255217f42d085a30b4a3a9c755cdbf0cb2372a753c329065e3a9c03187d50ea61e7c8fe84a105ce3ac43558eab07ee05fc1cf84490a353ac647b8da69d5723dc6f54ea79ab635d435591d31acd33c66e98dbb078e313a64ac5a70b4a371263ac5df040233f4889853e988f0cecb0947b38892194c32880d50f663c3242dc069046202823d9c7b3089203543298e290892035442d86510c9a194c22592c518ea325478780d51d4e01946238cf10b463c0c7748efb0ba6018c10683270bfa) (ReplayFast.packedGroup 6 0x30b425083fd25e6143c6c145dd8eaa174c0f585a10bba17f4191c0e92702171c2e981eb123e168435b86b511c636b46ce8ccb006e1a0c231838f0f1e473c19182e527ae33bc250806107610c8e0748329065e356c1098c4106460b9a471c2231a1d17762d08dab0bfa088c6ca41eb923e0dac2d0961303d6380470b85d3192a0b846ba85dd0fea17f42f1c20d1b2917761708d7500c6174c35b91cf0762128434b85e91c2238246ca41eb923e34cc471836b0b4203a417085dd1ad607ac66c85bd030e161c6c191691b42313a0f5c1eb1b7517762ee82e11a151776b098c950b4203a42ee86530bc6308c1068e0922d2370c2c38c2f0b7a337a611c5a101d235fc6178cc70b7a061c2c38d83184630fa2f1c5d322c61fdc2fe820d1a1d17760f09613192a174c2d0852b0a72338c24e85dd23fa12846f99269041a331c6bf8c2f22c61fdc2f183fd031214622eec5dd0f3537ce3a685dda2c617720f5c5b10f1e44448e78df30b9a17c42f48d6b1bfa018c0f591fe9be71adc34b84a105c247f46b54ce386d6168407485bd030e161c1708d8319c6313c6b591691b43082c6c54d8387fa0292671cc5b1af2308e10991688bc7178c2fe48e3923e0dac1d28de91be6174c47141eb8c7e07aa471d6131be236dc6f485a119c6308c6c18cd511c6312a611c6b70a6614e461188331acd238e2d080e90a561ad429c9381092a37c44718d97967e19f459c4d839b6e1684074852b0a7200fc1b882e1092a37c46b38c2319aa4a5c0c1959a99c736dc6f485a101d214ac29c840306e20b8424a8df11ace04cc66a8c2388de49ec1068d86826700fc0c194eb0265247e1b58d232c264782471c2251b0d1d566f8869b8b8e1d522f3c80319050c8e01f83fd0645178e62d82131af1177670c8dcb185e338a2dec04903b90dae2f383fb184616f42d0836b0eaa178c6db8df10bba33549c3869d1b4517762ee80570b621e3c8e7868f0761178e1b5869b18460dac2f383fb0d1a16f43aa86a324ee1e6c8b185a11b8a36ac2f1938708d633822f1d6330cae360a1b5c5e707f6308c2d0836b0bc5212632b90168bc70e9435b85330a7235fc6e385e31066247c6af436b8bce0fec29c852b0b7a1d5424a8c23074a168407486b906661adc1908533065207046cb85e30d2e20cc2cf949d0ca2196c171829906d621244718d751b2a247e10591689093361c6b3820b1091238e234886911c6247c35482ab20e5365e32d8e1a9b0738346f5869b202d1d5607486b70d6a4e043aa4cf39c224e0466f4c779b9637d49368e188bcf308c63b80e90b7a19442d086b906661adc19481c10cb633cc46e859f1b32179c14c8c5d1af133ce32d8d830bce35e41058d9898ef19446954c5d850e2c7a611d3190b7a03a435c86b706520cbc01f83ff0142019c63f8c5d011d1d569d886828b430f043aa8c771846466467985a09b0703a49a345a18b424dd463b4c2398ee360c9b28c229b0731dc2d093750eaa31dc679c65b1da9308e074853d0a56308c66886570861308e1998321184531de63b8d2299e33ba462483c5188931de2d087551a360f3461947558b420f04074803f0eaa4c849c18cf11ba63564052806900ce0ca4197818918ee3682678c0e9270600fc990875500ce01a41e080a51a2e0f141e18de903123ad263bc2f305cd31762f182f08eab03a401f83c129e231722d0c7550b4203a401f86e718bb03a4199832103ae07742e182788eab1d543cf8c5d1b761e7c0e085c903ee35ac0748cd11b16082c9b54c5d8eaa0f540748c5d19a231dc34c961326fa37c263bc53306fe070429586b90a7a0cd42e4882501d233449be8df298bb1adc6db89171b06371a48bc6992c2637123d0c6991c2116863aa8c45078203a466885c906660c84a5285a08eab1e841e981c10eaa07dc1e083cf122e1ae41bf85330a5614f419a882518960ca419783b905e1245e074902c91fb016c94d47558f420f3c1e983c1009f171c2e185870b4e0dd491e9331009e01dc0358c3b1896314c62b8c290baa54d462a860905161d5495a8c588eab06ec33085850eaa07aa40fc0e906660c84373827903ad1e86691879f838216f4960479991fa3312394c6531bc903a60748917045608bc0e081f70b8e348c69786a71a250ebe9328dab0d4a368a074c0e91a3507de35c86b706fe57f2074c0e903ee245c1178c4f0456310435b86b50d4e56bc62b40e9874a245c11781f701d20ebc1e58cf12c2e37a2383c321065215fc1b4921888cb194c70343af922e08bc07486b9075e17342ec8dfd03da191a1d7c917045e08ac0748da500ae07fc1d785c70b9238046dd869d0d5200b47028de927ae12842648dc90f3233ea1d7c917045e08ac0748da500ae0e940ff86b70a6614e41d78dbb005a584c700869d1c0a4f5c2508dc90f421c1c04588330992058c67d43af922e08bc1158da50d6e1ad470a85f11e1e3812074c91701d238542f883af0d4e1aac3508df3249a385a1d7c91701d238542f8822b1b2e36b2074c91704560ebc07496131b5503a61d7891703fe03a440e96131be211940b18d030d42385c26493d688cb0f3402b924881d30ebc6e280e902b605bc0b481631b6e333c679848d231d03a66bf83cd0ba607fc07484651b9103a63d0879f0e0e1fec692881f18ee03a46df4465922e0f342328cf305ca)) (q (ReplayFast.packedGroup 6 0x179c19140778f3e31241ff86510516376a027c0010266013c6e9813326e9013e3cf800103aa37f46dd802d006616b41bf85a101d20ccc19481c11b16200c6418045009e0ae48f185f300ee07dc14e8c2b22e6461c2e39207021a12840a883e31c02069c67d8de900a605049428cec857336946c58dfd1ad6176c1438eb5104e0ee40b78de8809f000415c879f1b1607546fe8dbb0b4203a419983292c26013c7008d6b0532015414387d5163e1d341f18ef885731e7c6c5807911aa082c0278d6a83ab00043cf8464800300040ea8dc30ca6372a0eac001057207541918c550ca6316a191c3e7258a34aa15cc001057204cc3948dda8573000401985a30b4203a415c9613064e384435a838b1ae6084c6a986a50fee37bc8b183e3064658ca1c5c2e12c810c9e35c85eb0c8e09fc0278327044a57ca193c5a118f6015419342b980020ae41f185e307c60ca41978da9071646443cc82e6871717bc76c42b986fe000435c86b703820ae42e6859f0b8e23746d186a70ea90ae62fb807911aa00cc2d185a1267e17dc03c88d506fe00cc2d185a10d721adc0e085fd0ff61c1415c8def0bd6167c2e3865318ed0ae62d0802d19da1e3415c88ef071634ba000c0011a1d0e2e07481c10b8e4e0446f42b981d236746d18dab0f1a4e04665428b807e18e42d080e9066614cc1948c7f245202846b18ca90542019c1458ba513e206dc0708ad4800300cc30b81d5000200fc40f400183aa173c01985a30b4207040008c45044a17f43fa91110572357c2f9807703ee461c2e383e32c850ae61438794809f14cc29c85f300ee0b7c170918722e60f8c26a400183aa00cc2d185a101d2200c15c838b184a539462b800122c61fdc95485dd0d320b8462c40018b4203a42d88c2d0b7a013c8e886990002316441082e11875013e62583e3009d0e2e2d085a31006185c074822525521fdc8b1963308c60e2ca728d2f0d4a168407486b51b2e0f8c68f438b8b4203a4199832104f24f2c64785b1277e318215cc2b90b4217dc46a92a90ff21db43fa88070fee458c0ea85cf0066182431c85a301d20ccc194852b0d6a14e41c5963324f6105461686412702114c37483e30929114e30b8b4b1672186432e844b056e0d6437242b98b4217dc46a92a90fea201c3fb916303aa173c019860901d20ccc19482b9082a190437483e318961e342348c2d2702315a20ac27f050e478c61d42b98d6a03a42d0803325521fe43b687f722c600b465681d5057203fc20a87f506ea173c30485a30266114c41248df83ee330a412c33306522cdc374c6390c7e45f414c8b1e88a71ad422584530abe110441286f916a21f942b9445391be2d1437485550ae6114c98148258abe11048a087b68573276c30c89d50c7e0ae20eac1331a3500ce099803303aa375a3d0c6991bbd075632c8de48067168407486b90d6e07041bf879f03aa36ec6fc892b0b86320c0fb859f1b1600cc6b585cd0bd637f4143869b2a26313a34dc20b020201549a4962a83ab0dfc35c86b7038207542f5859f0b86194c70745e3a2fa54d20eac1c103aa1a6c0fb85c322fa0f9c2f1469b9a1e17761068d0a83ab1e840ea85dd1b1e1a6c8a988248bbb168407488e31c1624ac9d485dd19163154223810113a1238e2d080e925521fdc3fd91630e0a2094471802d0066314c3738c8691c720942d385a101d20e3c0eb85a1007e01240228c5319b6321c0908d24904b168407494530bba009467c47a1826607046df85c3122e49f20eac37f0b421ae429e83350a6614ac0e081d51d8a4aa42e188251c26584c3d0469b8b424aa46c941d583aa363c32c8d9883ab1fd488887f722c6168407481c103aa382c49585c3191607dc0198d73101a33fc1dc8def0f1a474467941d58fee458c2d3837f0b4203a435c83330a7a1adc19a83210a6614ac35a81c103aa17bc41294310b8e09e470686e718a61a949378deb08c60f8c6cb41d58fea444434d837f01d20ccc35b83210a660ca429c81c123c617cc03b81f7286207548be917304f230ac1f1815109a91a6e074833306420ca414c869b0cb209e46b786e7050e1e54629469b8b4203a46bc82870f2a2c7c1f38c5a8bbb1ae435a95f0871b192c69b436b8bda191a191c675167d07ae019838c826707ac26e869b0bba07ac26e964303d6137429c852b092a1774191836b074a1684074881d11c6247c59c840302661a942e9927b19c1247e234846b18ae04cc67048e3923e177246ec6a511b90c8e1b588e303d613741d283230806168429586b50a721a6c24a8bff1c01238e19181eb09ba0e9435b85330a721a9434f869b18ae385c10988331ae9178e62982251b1d0c8e0f584dd0d360dac69181eb09ba14e429584950b42174c64a83231b8a238c8e28d03123e0b7c2f18d74923f0c8c46e81ea91c716843cd91631a02338409988dd8d5636aa099c0e902650c8e35281eb83d60c8c2ee88dd0d4e368a46ec5dd064607ac46e81eb0e0d23763538dae8bbb0dac691432386d6348c19185a70b463aaa191c5dd0fee1fd43fd91630e0a1d5469791cf03d6247c2d080e90382171c9c0832311c6371c6ce8ccf11ba0ff46228c2380ae00a40b4808a91bb473c88886b90d6e23742cf85f10bd2357c6e191ff0c7e33d2471c0e92702171c2e985a10d6e1ad43418463071e36cc00080370762) (q (ReplayFast.packedGroup 6 0x421413f83570826003c1e08729113222440ff90d111820ea43fc8c7f20be453c0f3874d0ffe489c94e8f048ff3433c2d6904510ca1fe429f48c1a19e18240ff88110c82417c404822d0ffe21949414579878223041be837f299a233c2bc844c9023176440848dd91320f141be8fec91ab195c32c88cfa1ae22641e2837d216923061bf837d1ab237a244cc37f1fed22461bf8ff7078216542c6860706fa40041e28fec90cb411413090ce904b097c783472986fa0dfc394876f0cb658c23b7cab307960f541e890a48e531ca432d882506fe0df43b7882787860f24745482586fe0df47474799874e25fa3b7ce870e8b0f3c748472986fe0df4b1844c19fda3fdc1e38e5283ab04cc4c0409386fe0df4049413386fe0df40ea813301271e6439484c10bb6024a394c37f1a360f1440f8d22898313042bcc381070615e42be854089831e641bf8fff0786176c804413383aa0f041bf837d103e04cc7f58fef079a0f247278fed098215d43f091010d7e1ca40c486a71fb11ca600b800f013d1306099837d06fe3fac0ea881f1fde0f247f683cd1c9e1aec3948f55023e130445381891fb11ca6010800f030a04b2260c58d0b360df416786851fe104ce0ea881f0782005c09983c707860f148008e5509823f7c39480bb03464a4c39a8f5b105e5422394c1d502660f1440f83c1078640041e38e5509823f7c8098021002e003c00e8ec90e5254343f0857512de556c3a289868e53106432c900a8983005c00784c08267075440f83c106fe005c0078ff907a60f3c7288ff702663f6c260c189013d04ce0ea837f103e3fe41e78ff71a360df43b786bb0b1a0e042cd81330d064f8c3508ffd09821ca2099c1d506fe207c0998ff8903f0dfc40f865b1ffd207e40f83c1078e196c72d858d0b2a3f5c303865703fe08f411d82350ca240647f48fb51f8640742d6803900c64dbc03b481f86fa196c7fa481180c60a1c40887d48ff3376494147458d7616342cd868507020df41c18547093a10c408c86170dd31d140d04453ac0652820dfc81f13e906f60de81bf0ddd0ee641891ac83ab153c0ea83b92ab6261a0eac44b03a90ee60ea83b90a1a114a2ccc35703650ee62a78021002e003c00e86e90a4a151c4b783b90ff220d42a785990b2a16342cd879f124e4f2489488a7104620b488b8733119e52848c08e028f3f46b44bf46e98a9e075437485112792229a374c37d07061ba22a7c54f0f3e111c0ea454f8772153c3f087f98e2e44040d184190d81153e0ea85750ae6153c2ab85510aa60dfc1c188c512f213f43fc479f83aa119c3cf481f81864f82232c54729b50ee61dc879908ca07541bf838303461c5c3f085730a9e155c2a88553118a25e4b0a87f9abb622623cfc5730a9e1fe21dcc79908ca0ee4432854d8aa610562338572877302ec20a865901860754223879908ca1e7c29281d50d760df42a687f90fc20ee42888505112e25b4401c55119491fe61bf83830aea15cc9fd84fd0aae25b444b95db11811e7e1c0837d08621e7c08c9327034225a438b87350fc220bc2ba86bf09ba19c4a6d479f86fa0e0c3cf882d0f6215d426e84f1092e25a23cfc37d07061afc9f68671093a25a23ccc41506fa15e42be8d171a2a4482232c4650d7616342cd837d2ab644a43428987105a126c399875582320682232c1d50d7616342cd84650cee1a143aa955b0a22261a3aac021001e0df4453811f025a3dda394c5950b361a5a2f3c72f0f8211ca234c34506bd105e273898487731c5c8808d91034107560ea895f082e1ca44ab85e707721f8423485728dd31ba424a4745a2921b022f3c41706fa3fb43a287e10e2e44042f381a30d82151c9ab474583aa15d44af472983aa257c20b837d0e523fb43a287e10ae91d1638b9101034211bc35f472983aa13c44af41d5882e114c4ab8675082e114c4ab86bb0b1a166c1be86bf105a1ccc0d0868303aa4012229c37d0706150c22986e9892e1736338811923f1114e1be83832c3d105e007801d09ba114c4a7841710be034406189f50e2e1f84646895f0afe324c2e645e786fa0e0c38b910103421afc08c8671093916862b88467a2821f8220bc4dd08a6253c2d0895b0bce257c2b887e10e2e44040d081a30d7e1b0420b877908ce255c28393f111211686374895b0bce1682374c55912a5179e284850311224ee44ab45db8afe34d42e6445388a6176c45e81970b9a16822edc56112a516864af84698aa6254a229c4530b4217344af85712bda11a43f085470e2e255c23781a08b9b15fc2bb857b1a6e44822d0c52d08d2257c2bf8d3488d30df41c185712bda1f84338871703420464237849d12ad114e229895f08cb15fc20a445386fa15d4af687e10ce21c5c88081a103461b0408c80bb0c2e4f3433a8956882b0df47fa43b9a2021c5c1be86bf034219c408c846d0936255a1c5c5af0e890b7616e92ba864f01a494b43238b5e1ffc30e86bb0d090ae62df86c5244907ae2d681ea85170a2c7c284a71ff90a2e25284a31f1907de0ea8f5508d23d7a0eac46d08d63fc20a0c49728361262099c6a71ff504360868fcd043a3f12086c219042a3f7a074c039071d028e2a28c4680ef098410a91ca800303a49c18000809f37ac3558da68067062405140018266168407480330002013c03b8dd31b76313c2d68d0f0dce) (ReplayFast.packedGroup 6 0x68c1b082f305d60aec18d95b50eee1b4412e862b0c5a52ba0eac093002e523c01081d50b1a166c1a284170dca1a0c63190210d3a220a049c37d0266186c049896486fb0df400747ad8f821eb21bec513003900861be8021002d0df600781d5003a144c049893080430df40ea88590b2a166c2aa85730fc21c5c01088b9291e24fc34b868f126e0e0632c9022804307542aa85730fbe43ec010400f801e31ea1bec1d512950086a20893a801f07541be800f0aea1f8438b93f1111a21f4441400f89ba003c27e88ac801f0084007812d122d0df644e8c970fc21c5c46f837d1082327c434437d834602ec0d0838106fa27d469c889698db0d5c8bb48cfa1f620c487388cf2855221e27e83031107325c3f5878b08d121f617f81d505f22232427c34f229d07560ea9611109d1b2e2aa857283ab213c19c834d06d2551c2ed80170d9615540ea85730fbe1f844188717235a221c32c8c768d97213c36f86ca909f176c00b887d19be31b442788830ae61f8438b94711985220e2ed801710fa337c636884f0ade1f8438b9471110531b62aa801690fb176c43e80169107328c4414863869631b2427c84f297a30bc4314c8fa04a323c10a821904024162647cc8f040639aa48fc58d0b360df448f441789e2105a66fc5db002e25a443ec55510f9336e0608ed099b3139ca4046f5a252139c37a487d826651e443e4ccf8676517a663d533260d330e27e88828f730d2431f80e30f7132a637a86c0992b0c248f44c9381c24de23f7c5670fdd323e827820720dd322e061834519070c0c8774c7b802e176e2ed801c98ef1634007824d04ea0c1c0ee4887a7e2221a630c5551949316e81e904b041a40ca471c8e327e1313e1588eb2988f0ac40e58ed2987f036c87c46a18d4230fc870869d213930fe34c86a721411a8684f90e30d42437a4cdc99b0ad9153e2a78964926f0e041be89f5034624dc05d9158985f51e4a504b3784c6068a58fc00106660c8413a4ab382d23d2a46fc8df034122b609988ac93a3327c090939a921b45741af487d90fa51c4486499babbe1f824c7c0c71da11b2e19e86cb0c5a56a4ada489d89fa13c444e494b8266252a462c5530aae23124c6d04d212a08048344981a25213f437a495f8a8e12724a3c2e3014d05ce08f8172924f19e488f4909867a50023ccc1a10e2e1e0c2344017802e251c3cc88e98e5a068223ad5050f8a11d23cfc2f90cee44a4a06882f0622366a232c1f71eb1005e48483390f3e16341bf8021001e0df400b8135025a060c0c3830d00ee26340ee895f08ca100c32b9212802f24243cf89810f3216542c68017001e0c1c47481dd03fa249c4c68f6d1ed208047b3498d8b1a166c3428689130f1524495c6df0c5a516a484c79f13020c1c484492786fa0e0c33886770cf2266c49589869213163400781df1212249c3cc802111d2072c1518f65061204b23cfc79f287a266a3cfc981124e44a441188310f3d26064c087990b1a0084007859b131a266c342867722523df4414812d0eea502c484945527b223a24c6c98127f926163168d6493031634007898103ba23a43cc86df133619dc8948829105a1dd43999455034a242405d91d893030d3c2c6800f060e07b41b492d3063a077c14c864f048125fe88d94be914f0d144bf47998f32047c453492b8a92127243acfeb095e3fca402c3c71ca91e663cc830b1256201443a87990312251c2c6859b11d20ad44c08511130e1a2433c8fd2930323a42ca858d12be181c04085fb1ca91e66402894712560dfc17c8fdb024e261c288850712be1e644c7497faa825512402c969100925be3479143194125b681d90310416399a4b4c33b0dbe4eca4a9c4af1f39253e2b495da925704642c6859b06fa049c4c3891f89361a1448bc37d070623be2a4849691c745842ba46cb867a18b4365489792d2048444b48df8266263409088ac91bb0d2482848d5a80a45ac39548cf82721a3426b48c1a64a58a244cc34d2a8d14d629a85808c37151435a83810706186a196d151065a30c242fc68f12f1186e0cb861a803b007436e844b00ee226200ec0770892112c4a7885f003a030c768401d8892007244cc13312c922461458f8690cb1594269481f86a24e12404c34f23b90076007801d01a101de03b88650792207c404837d0cb63fba432c37d103e0dfc7f5481f80ee0f0c1e7837f103e3fe2404c07706fe3ffc1be83c31fe92016099899a8ff316bc751472984be1b0a03bc7f911221ca403b823b209222644048063100a1fe4448807711aa07fc1be90b521b21dc43a191110faa194486d48098ff21ca44488077046a4192402d08d0ff3196c03b477184c214fa1d4c26118e901de46a8899112207fc394837d075223748558f41219e16b4467865321a242142ec8609087a0a2440a88111182202482f8389232e08c4116909b00ee411230dc5670a8115e61ab94868753003c1e080170e52027c46a8899112207fc1be801d0af2104c22480f101e609fc1d483c520ee42b42d187f90cba42bc30d8231045a42648208261250620143b882f9056d186e85786090b46174c13f835703fe416c14c806303ce0c743a6913d0ffe186c35d86e48ff3194c85a43a9803a005c0798899075217642ef90d1052a417a1d4c8d5003a005c2bc80f301e20ea432990d687530df485590cf0b5a)))) (q (q (ReplayFast.packedGroup 6 0x7048e68c5518b20aac62b88ed06aa194414c4c5983863edc0e08fa5038647340ff800d002a08147259315247e028404e9311261e3dfc7e583c103063f247e3805f094a3d442da906298af0ad415588f311da0d3ca414c55838607047d38fb904023f12108c1ff001a00540e081c3264a028410881ff001a00540e081c3264a0284101821d07fe3ef2629c1c30382571c7db42119f4608441ff8fac9897025c0e7823e9893000c30b8d4e912f0a7444b8296988b58e43f04c41904e3a1a61dc241191e234261bc011000e0342619c35128b130b6a7081a89857030c8774b0d86860ab487e91fa91ab23544fa49958ab20e9c222491f923e1caa4bcc09f1c991cdea20873721d125961a2830312b75054879846892af50741b0494b8aaa1682393c1770e4e0d7a49fc0e12a2924ee1a29558926f18e490b49318e2e440488e491fa1f646f248bd521237923a6181939d193d237e1a28c6288eb049c23a45e984161f52064c2630191003e0578043001d089e11383d126d904de2f491650c1a04da446c24d18f2453a31bc88d0c1a19fc31b40e9a2c6048c07448d98b6a11ac074470380a21c0a1d7c15d075d233e0389188919733748fb93a484fb159413e400f801e441a462c00f2b650536007814c917b003caae48b9801e442a459c00f1bed22b6007916e913b003c6154897801e36f2446c00f116521f6007943090d3003c6b04859801e35b2419c00f292d1e8600791788c4f003c3134755801e48123a5c00f237104de00781368b3f003c2cf4023801e008a10dc5d500aa086c0f48055043600ac3a9870505fe022a383d1870b221042341c04926b9178e2f18e510786393a2f1c3d107963faa2dbc5552bd906062aa8ca8809f34dc0c08707009d0efe020839c875f00ac029808a810b0ee4411404f809e0efc0c080850d6e14cc29c88331d4d0ca60888179007a16da042d17d009f0efc0c080010bc6013c1948085075e30dc6258c57079e311495f82cb18590ebe00083d507a6352c6f88db7257e0b2c66a43299b460f546204085865e0ca40428c4b07921a0c62484cf05cd021600083d5059a352a027c3bf0302178c35a8d371d4e0ebc9118001010a1aac6c38d4b1ace36dc2ea87410cb2013a042c0011b4634fc6bd8c411ab636742ea8055010a1d046d4864b009d178e194818100020efc2fb8241065e178c24f82e68bc706042f186b70a561ad429c86850d0e171424b468386520cbc174461b801e578490e45e38002178c69f8d55059e32fa2f1d1db059a0b4466545dd80021a0c69e8c7104ca363a0c0c181077f186c69141818c3634dc0008d0f03020efc03c82430bc6194c2ee833306520a6443445e3879a0f4c2f186530cb2346c19983290532177495a874b0f4235da3a5c74b050e34aa3a5c00106660c8413a8b0d1a0e098469345e387aa347a2e8c05529d90efe2e88d370c36343c0c085e3077e0ccc19482990bba00041908c3b04863154143865904ea1d5458643bf8302343c2998539279e1d2c0be8189077d1d2e19983290bc60a643a5806b269600046858c671a0e327442c84e88e9701ac9a145d19a6e174468781810bba346c3298321195e15fc32c921906b24c1c18380a5187631543aa874a90df154c65247a19abe21bc64445d19a1e06042e88d1b1a16343c0c085dd266d17462ee80010ba230ec61b8c59189216a48b48e09234d17462ee80011a66342c2e885a90b4e168c6a188f71aa1174668d91691c1217a46954181911a30cc8be888d05c21e8469b82e10ba212846998d1b10fa12bc2bf8ce70302146a2e8cd0f111a225c17080011a0e34cc68d85d1272e495c6e447a187aa0f346788dcf1bc621bc3d04897800208641128c36911b0b8411880a5031221f6699869f1a3d21be35b86b50b8a3c0a434cd0b18ba34aa42fcb5913ba038456048598a7a14cc2958539050a52d2420c5d3272d1d560008c3704c2314a341c0010eaa1a0c6a8475584c2097c6434027804e1a6a3a0c5ad00720984a59468384c631aa30dc65b1a6d13a607e84e88bb757e40d1459b88ae140c24a419f8242067a2cac00f04f209d405787408b1b031ca23432384c20c8a274c21904be5352271c1cb04d9105e7c08e4d02ba3d4a1c1c2ff05f2294200ec4e90039066e007819b02350dfe005924280ef2f644538c0c8043198cabb401d97ce2fac2718a88802f236400b8e5504163ef200bc225041a3922007c5db002e0074010837f118a003c1c1841709ba01dc45e84f1119e255c3958755123d153e8d690f72379105e01085db2c16005a1c1c01d00420e0c45388ca870700842ed8017003a23141c1942b10761ec420b8c8d0bb6139c00b44178bb6005c010800f068a256c27d8c628707003c01083450bb6005c347895b09f621bc6a6885e86fb0c0415a8362801f176c00b8021003a2314007837f0ae61f7c41895f70d1a0df4285814b09ad0df601085db002e57dc1be838310de58dc4bc43838042176c00b801d118a50b21bec01d0d1e232a099c4af1fed024e1598360803b003c0498133002e143c00e4133804204ccb0541d5992e1f7c418942c8267137403b8093004204cc27381d5122e046447441d5801e0dfc1c18995129e153a049c093001e523c0ea8355222e0514292801700420d1420b8c970fd61e2c3f087170fbe16542cd86971106) (ReplayFast.packedGroup 6 0x26261a78c4292ff57a415a82b111e525b63478f1092b711e48fa48b38c9a0a6a458c00d0036033e06788b301a1078e06f81e28cf739b41038e908ce719ec33985848e53139464645dd8ce2177229ac95b068a14d439482f903820d7c449949b21de1e0c131958111611ca62c7859d0d0a0be41a2872906bd14d61a2858f0b3a1a1429a82f906b61ca63c187172a0a1ca44c44535868a163c2ce868506c24f0c3c18c590e2e1ca2296c52d0a692586228847492b70be41a2896112b626424b0c3450cee224a485c34512b5241e3c090fb10622202480c2f912fe44a247dd15f27f523b66388ecb01ef31ac07b8eba9183097c6a24893a77a0d7a440d4b9296e44223c8d5c30f111ca60d085dd8232440a246c4f92c7d0d9e9f88892842303040ce40d389e615c200ac34d002902560e181c1207a58bc8394015801a006c00a8095009e08442ee844701a5084600a83210cb20dba04ac1c10b1e167400a86b50d0a22c46aa8d95038635d410088d1009e18141839550802b00340e28015038e006c04a833b066e046cb0780d6812b163c2ce8729012a12341b382110d0a00340e0801b0f2223ec46088808423025424688fb06ce1ca42cb858f038616740e08189061a1a14476821118b2126c93891cc91db163c2ce8685001a070400d8791819e1e421b3c48d012a07140e3836718a60cda1b3c58f0b3a0d9c34288b111f623b4468830d120123ee006801f030604b2476c1c303822632246c48d121623b40e181c1187523b60e181c5038e029c8f4864f120e44a414c88230aaa23b4418834912c1123639481c3038a16740e0848d191e029ca7c864f053223ec49481cb05460bf481a48fb8382003400d80cf0cee1e42460c1c118b51236394858f0b3a0704460848d0d0a0844894896d0f2112362ce955129f200340e0801b019e1e4447d80c109192586a3586d6918323acaa8860523d225844cb84fb0aaa520443c47918f220994131903a8f233b741308eec812b1ca446080a7012a315c3c84c5b823e316a3c8c58f038616740e086850f22234484a82612099315e0e181c1116208449c582611cd2082c81940958b1e003400f859d03820254901868518ae22c47eb82611f69315e0e09095209a315c7be4c5b9ea209847a64c5784c20ba2460c729038a071c460833711820da40e081c319d2163c006801f0b3a3414686826111a2025490188b10d0a24061748f5e91830d9caf088c11202070c0e0865b191d23061b38c570382070c4604c598cee318a62bc3672bc2211a4b6c0bb245d1e464b6879120aa081473e472980061ca489c4c558386070462d47298e5207040e191cd0b1e07142ce868518aa19dc45881cb1f5e3e9432482a3053224a262ac1c303823efc7e982011f611ca62c7859d0382315447588d10d0a19dc3944c5598ae3154aa84c57801a007c1b3920318ad1ca67e987291f61315e2c7859d0d0a070491a40958386070404a4c55814e19542ce81c11fc23ebca7c82cd2029314e00680150036033c08d4c43838a071c19c95e3299e0cda47dc67710f122ce31a833d2bc51e4610b82011ce5178e19c800d038a070400d843b8876578a260c5e3098116ce38b91012a1a541c7d34203880e4d7a07bc2611d7d03be077820301ee00340e0801b019e123675d82cd1d8103be07b848d069a0d541a980ef0386003400d80cf1d7a3a842d98ebe891b22cc10180f70b1e00342ce81c10036033c75d8ec10d121e4424688fa8f2303dc006801b1166033c2ce858f0406071c0e182e70d123b0475e81c11d763b1c3c888fb85963aba3c8c46309261a2c7618179007216d470f83d10f2249ba459c0f7001a006c0678ecc8b67579414289108407003400d80f704060c1c18580cf0b6522c633b890a910319dc45445b3801a007c0968eaf05d2047c621888885d3047c440420381ee0ba4468820305e6315a101c8d11162080a174c0f7038a071c17488b118ce31942d988d7069a0cdc19d88fa8b6703dc4588c4285d30ba41588c5318a9080e0e181c11d763af41018ec085d316cc07b88b118ca319c17485970b1e16740e388d306a622cc480833b11ae310e1598ebe920303dc45888fb91d6163c2ce86850cee3b32458c00d0036033a2d9c2b118b10ba607b800d00360a9c0678ebe842319dc47540f7818203da0f1d02706c503de07b821111a2078c18388f305d216cc45894828b6703dc10888d103c60c1c47988ed2bca0d041ad878121f616cc458d48f114e24022d9c8f311da0d0447d88b085d30d541a988b111da579406f951483c703dc0f188ed05d20d5445880ef01be3c62174c1c301ee3ee40e08fa71a22344c10888d10b1e071c17482e7227216cc3a1919722221fdc9348fdb099e0f0430293991fbd16ce01881cd23963f842d993051fc9078e0e080f71f4e070c7dc821111a2071c13f835319320ba40f1874d232e07346218fe083c749a40f281e31fb617548d184cf1fbe0fb47264c4383860714aa88649053103de06082f30386071c63b8c43116231e4174834d06a623cc47680ef2bca03da63cc0c105e631dc2cb859d0d2e1a340e181c7188622c40a5922128a223b263bc0c105fe2202638cc6b1f5e097c7e74c6b84ca098c7d24c638cf2262262ec31905cd08461088c570562316462a48fb9b8223ea178c1450d2e0bc262bc1c3038a)) (q (ReplayFast.packedGroup 6 0x3d841048f271faa082c7fe83b31cb200a49ac8fc100623ecc026919f00ea3e346ab83e084173f541048f271ec24d941f88ecf005e0fd47e0820b1992466472c8fb3085a1364803420ba6ca3b3c05480fd082610a4105901687eb4d9476780a901fa0fc40188fb31b1a466480b84130417032438588070ca2205480d42099ec20824032806f1cb23f041918fb31faa001c10583e1a6b63f9a104cf610c3a3ecc9b18fc11faa082411d82391cb23f9c105c02907c24d947678101099a3382104c61d1f6601342f4900707ea3f549b18fc1233e3ff4031932b04b2178480d820926ca48a476793291cb10826104820b0c9117862f0934c8c933964019c0331fcd17a68cf8ffd1faa18747d986491cb24d8c7e0820b1ec205ac01480550796022c37f91110bd23382324c04d04760fe4914461d9ec20c8c7e08fd526ca0f941f88ecf1ffa10b480384d91cb208d4020922889b3085c0b583cb0f262122216c7fd04660b2c7f343e182de05a480392671ec10c8e0188fd4856f08047f34203a00e474c100c6a7203d079e0bc8f608063079c72c80311ffa080c7f983b3202216a41008c5b11ee406c80b828704c218241918f2719ba1d343a787ff232e1db430e87f9056e00d43cf432383ce39640188ffd18b6406c1018ff311ee405c30483b300820f84035820103920784914923d04821f7404f92ad0b26161c0c1817d09b20e7c7c68457101a4a84191874c8407080c793803903ce39640188ffd04020f9462d9011203610b43ec8743232e44443fb880d25523e341e78ee7200d10b612c826104be405c767842d248d080e01c81e71cb2080c767805b00623ff41008c5b20361f543a691970ff214fc80b8259085a0352101c05b03ce39640188ffd04024ebc3a191110faa07a662d901a83cf192480881e71fe600ac0188ffd03d2080a324c1e71fe616d402a85d507a61d0441085d1a02e16be326901a83cf01540188ffd0402079c80885d50b5e1f5466e901b1e4e0f6c9ca45af80561d34888919719be37543fc83c1050b3b3c93c901684070f9479341e9850a08040f487f9202e080c32b9010840708042ea83d30f2a444466f41e980aa1d0c88887d519ba406c328901083cf00c47fe83e51e4e08041d9936501f63b3c12f88fd19c100c61008063190e00c40f38e59078e3fcc9b28ecf04be0404328929b2035079e01883c1190e177c031820103d23fcc01c83c3200e079c3a691970ff221220f3c1e719fa4ce413f8f271f1a019495b91c883d3321c0318201040500c66438063040200c472c81e91fe6080e47b9365202e3b3c0e68ce30e8507a664380311cb20ffc1d28201040607a47f3823d02fa0292018cc8700c6339c7678031020216bc2e890170c92406a673c02b190e08049b28ff30b6a339c3a1878f239633dc12c841301a9339e0318ce3a2221f54670c6512035321e8088ce30bbe321c6704ce3a022177c10081c903c20f041e683c5079239647f9900719c201043ee8dd500ca1d0c793911119f9338680881c903c23b3c67083c1079a0f141e48e591fe6401c01d842b186e1f72670c5df00c608049c68cdf8b521fd42fe4cd5a2224cf466e8f2699971fe4324901683d307a4256c2cb1ec107a62ef806306521d340f442039ffa0804101823d247e401c254c4d705162cea101cf8d0b6a08047f39269249e1d349259163232e12a42568cf70ee24e9c10145d18ba247dc2f44cc38d4e3f9a65fc6ab200d32be3558fe6995305ac0b28f61001e3e32210c6190841328e33b881a992f0e7c1d08c8f884e108c23c85409913043c0af813e8fb71f6c92d85b0990f0864a644c7b8aae13f42b8902b0fc21c5c486815f034131e67b8815d1d0131de0938926904f0f2c4134c6b8b464a0a633c055254d17a602a85e8989302ec624427d8a0609f2632c33925ed166e2a1859a864f08c4193417b82f6463a318c54b0c61318e2dc9224915b0c9445642518c4a094262dc3e7258931661a995b0917b1ad445e4c5783c242222acc55924010a461a48290806300c46ae4c5585e639ba456c3331159310e1a68c68932f0b04337498989f6582a4c2d4230fbd2436486857092530afc0a192208bc71b8caa4443b867a2612042c08522510a064cb85e305010e3619c82730176578c30b923885030e344cb81c10502578c13b833d017610ec6218948887702ec21d834112330be4877443b988624a2140c38d132e10ec140833f0c2e18b44c4891912512626156887912331b0441788518f165492140c617038e071400189330c5e2144156828110f121460e381c5000624cc428891892671ad4ac942818682185c0e181c10d82526c411882d0e66068416282cb0eee0a0414190330c9640ba428c9291312214221dc933132d0e364cb843b071a070442a80cf129224cc13b8c538176310ea8781a29267215430b862f1266033c4a48989aaae1b021c6c9970386213c4c4838d163d10ee4cb82f9001a07140e0801b18860c6421d4c438386071414c8c43038218bc13b80bb2c09310e0e094df2ae5241e48394be987f070c0e28299052e18e461f4c3ba9720a24884499781de212a387c0310e1e472a406c05f0faa20348064991838631544c89057040e42424c8c2010432419a4c6cc430029261631695e284f70cf44c240cf801a006c06780ef038a070419e862d04f5) (q (ReplayFast.packedGroup 6 0x169c2fe87f70fea458c88881eb1d9e01447fe86e7046e3f547f38cdd25663c9c7c6800f23923d843c6900680a300a47f9802b202217542d385fd0fee458c0f58ecf0fea33547ea402b8cb6408a014c02b1cb20144808802925123f02014cfd500520144808802b1cb20fe4043849f1f1a00c47d9938718ae3f9a043c051202200ac72c823b041101460158e5907e60142015c17b2022021c7c6802b1ffa01d48cf402b805205ec808802b1f664e1c7f3804b010e3e349ae8fc1041e499c803816f03820f2c0458f27001e3b3c9d18d24811700ac7d9817b202200a4025935d1f82499c80383cb270e3f9c107816f1faa1fa407f939f0ea5021e014817b2022499c803802b1f664e1c7f3816f00f204e40c980871ffa135c14587111f8208bc52b82211fa9021e014817b2022499c0158fb3270e401c7f383df257e1aa480f402b82f640440158ffd26b2021a015c1b9005205ec8089267200e0f2c02b802b039a3e340b2808b0e021bfc8cb91cf238a176480d8ccb1fa907361918fc1005205ec80882df1fce0b3480f83f1257d06e610b8fd482f700a4028817b086a407c1f781fc82f701441e0802907de10ac21490071d9e405c0bd8fb3043e1e4c0ad816504023e320bdc17b04063f020bdc051078200a42ea821303ba06e438086ff232e473c10d839307de0f6c2158429200e3ff47679017238a07347c6817b1f65086e0148435203e1a94803848b26f608220dcc1b904130c8c7d9420180960e4c8e041b980a20f047ea8c671d9e10ac014843526f606e480f41dd9faa01441e08fe70bee01e401482091d9e080402883c103ba3ff402b8d4904063eca100cfc1048e086c7d99381040108261048fe6840700a42e4820704063f9a104c029085610d41004203840632fa103c22b0b79080e1f7805083bb0f6c028c029257e407c3538029257e407c0288fb326e206e624581fc80a33f9c0288029257e407c2d2804b037207741918fc104623f5472c802b0406122c376941f0826405c3fc82610e8e465c40087f70c3e160c2fe4203837208c472c802b1faa077480382df1f1a014c0b28d4907160a120eec1b9010e08c40ee8e58837306e472c83231f82080c0eec3cd03b9080e0288029257e407c101848b0cf22ce2101c029257e407c0fec6a5200d06e60148327010f0c8c7e04051805207fc0288fe7010e3ecc10f82071cb20c9c7e040878b9216f2028c1ff0052012c10e931f1f6500a60148fd4809b45f47e040298052021c7d9804d00a23c9c104901103720fdc8e9901f03fa48a2019c1ff044600ca0fec2371985032680380c9195d06e610490110052401c0438fb3037203261b880c883730ecc80840c98d4a407a014c0871f660144793820920223d846988d331cb200a406481b91ffa07f41e083d526e246648038483084612e446741fd9f82396480881fd040617ac80d41b99cb2082480883cd01923f0402a82251ec200a40438fb300a23c9c101901b0c9a405c6a983af0371080e2ea8055009a0a1c410869b0b463b3c80b842f04e2486a064c209202208947b08029010e3ecc06490170b46080c80d85cf07463ff41e681b900ae17f41d7c1010ff63b3c3829391255e401a1d1c0511e4e17cc0fe42038192405c1049011010e3ecc0288f271ec2121c1158fe704063ff49ca83dd197d080e11283cd0ba64a8c61141fd87b648f2064c2092022021c7d9804d18a2401c35286ab203e3f9c1159334810f0144793820920223d8401a8219010e0e8c80b80c90fee465c6ea87d91d9e0964023842f2435032672c9011043207f40648ffc83fb00c47e09011043217cc10181fd0be60a543068646874739640188fc12022086401a81c90ff21d248cb87050fee03247fe85f304064e5c1d785cf1f1a406c93f848684070f0491e40c9879a2102043c0311f82404410c8041010e465c3fb80c91ffa174c10193971fce0f041189228819301bc9664087843237543ec87f91d9e096480b842f248d0146064805107e63962028c0c90782021c7d980311f82082480882191ec200d402880ff0e0635241f087010e0a3b3c80b91970ff6170421783a30fb20b4412c901f0c6e07f680d85cf272d03260438fb300623f04104901104323d8401a80c904fe0a2480d81fd202e1fe48cb87f707d2396407f83e087d3082480891f11fce0774101c5d3272e0f2410143e1841240440438fb304323d8401a87f90e921c140188fc10e060fa468e83d51f1a3ff4675900683fb021c7d980311f8208248088f61006a0324144901b0bda09fc10c85a90b8249e476780fd0152375412f870f0e92104c382839f000e01040fe8e5904920fa415bc2df1f1903260648e5901fe0adc80b927909d23b3a15bc21904171fe413088f8819313a40648ece83bb45f47fe40c9808200c47e087f110b6171415b40879ec21724043802f00523b3c72c83f30fe1021e2e4804d010e3964064822d03b903260438e590b9208248088fc119ba1d3438683f311ee46643f8901708263b3c07e80a90191021e2e4804d041240447b08d311a6603fc043816902ba05ac7f38f8d200e0b7c7e08cdd0ea61c14b1583c1079a325c7fe84bf2769021e11288cb1f82082c0438ffd27060f7411583b3995e401a043c20b078203fc0dc80870ba1082e11288cb1f8203fc8cc917d1ffa06e421490168413) (ReplayFast.packedGroup 6 0x10ec00681c100363f5c7da828104be098476890190c56035a044c43b002a033c42a40878cb632aa01cc039002a03bc1a288548073017c0e3843b068a021c4a4834b069222d448895910cee00e2043c33f0672509202fc08711ae211c06788eb068a021c46b81c10112234402f83611f4a255c3c1826525dd021e00a808706a2263412c82811a1d021e043808d11ae10ec00a408d915e03240468280819322bc1a181c306c21e0487d88311102234c2a788e081170acc140408791d622bc0e281c10116021c46b408b86860224468808b011b0a944698353187d022e1a181c11f4a4f0c16896268113070412c828106c256043c14087871a005202fc97f108d01760e582d880af0ee43c040558b2e070c2ce81c706aa521c178405381020e9c73040518d2e0136347800e807322242c7800d003e1674342812d023e3d7a01bc4570a061352018c357126500b66688049093500ae2a586d08053091c01f8240801f3f54016802b202200a47f9800f07a639641e28ffd00d60f3c80383c1022d00b6015901100523fcc00783d31cb20f147fe8c5b20360f04026806b079e401c1ba802d1f6600fc7ea80310e9a1d3c3a887ff10161c748118659202e182494e8ecf29e24d2c11692932392056c7e08f611f1a06ec143805f006e043c320813d0dd603946944031805640440148ff3001e0f4c72c83c51ffa00b47d98fd518b60f3c80383c10062131c7c6880d18fe3f02018c02b202200a47f9800f07a639641e28ffd07824ab2016c0311fce003c0148ff3005640441e7900707a639640168185095900b600783c100523fcc0159011078a3ff41e98e5900d64d2c7678fd5005640440148ff3001e0f4c72c83c51ffa316c80d83c10b4e00b2018c02b202200a47f9800f07a639641e28ffd18b6406c03583cf200e0f042d3818926963f5476793d11f6600b699d803104be1d1c7e0876d0be6246c91e8f26801f3f5402e80391cb200a47f9802d00a61fec38287031e4e00ac80887f722c632b42099197001e07ac3b88ecf1f6600ce022920c801f01447e0805d007239640148ff3005a014c3fd87050e063c9c037802b20221fdc8b18cad1b661fd48e781c30066169c80b864d2036173c02a8ffd07c6401c6768d01203e3d842df805702023b3c903800f1025015e02987f722c600a47f9802b2022169c6808f6100ba00e472c802d0ff61c143818f27232e01447e081c3011a089c6548fe71d9e081c6f08fb280ab00b402b8d411b92022421c843308a204049af405380a6401c02e802b202200a47f980330b4e17f42e983e31ff9014e02e802b202200a47f992a9203601447e080391cb2193480b86ab1fce015402982b680ab00ac80886a5203e1aac7f380511f8200e472c805d00523fcc6a38f6100aa3ecc2e3820680ab00b4130838b09f23512028c0291fe6017401590110baa496401c8e5900523fcc0159011006601447fe83e3200e00c47d981c100aa01743fa87fb22221c1466e8efb18ce3c9c6548ece80a30174889802b202200e472c8d5302f500e6019802b20223f5401c8fc100623ecc1fe80c8807300cc01590110072174c1f38ffc807300e402e80291fe600ac80885a70bfa00a47f9802b2022169c3fb9163071e118c3fa91cf00660ff41f390071ffa34048e28f611f1a05e41948111231a3eca01cc02b202200a47f9803700723d847d9822d2702407c0288cc280bb00ac8088fd5044a08641118e591f663f9c028c371203e00ac808803307fa07f2019c05d1ffa01340148ff3005640442d380331cb2022c80f805122c60e0480b81eb1d9e03a42fe87fb0e0a36cc231802d291a021a074c02b202207fc10f94e51f65022e0159011006639640148ff300a2458c6d9846319da1a9c2d890071fce408c7b0857f030e1472043d23d1faa1c0c793404d805640442ea804c80bb3f5401590110ba600a47f980331cb201448b18db308c6089440e900724b2174c02b87f50ff6473c3828dc91df612840ad851880a33f543fb879b0e0200a47f980331cb200b40159011044a4aa4381901b1e4e4e547fe881d00ae174c80383b11df612840ad851b0afe408a019c0291fe600ac80885a706ea01447e08069010e3ff42e98033011606e446d92991ec200dc074879b0fee4aa480d94f1090e408c7678f270afe017405483b109421454231838f0de61e5a074c0291fe6022c0288fc100d206e494c8f61006600ac80885a722c616c480f81cd1fce06241b88a5301d23eca0e6c2cb1f6600fc99a41b980a23f040438ffd1faa00ac80885d300523fcc1168fb30e8205ee1c09016811700ac80880511f82401c0458231195d022e7ea9007011600cc0159011010e12a49978cae806700ac80880331f6608647ea403383fe021c0288fc100d200ac8088029007e3f5411180331fce401c1b8932f064e0a2c24d81f709ae2fea08bc219006600fc7d9408b805640440148ff3007600f401f8ecf1ec23ecc23588c0810f0144026405b857e045a028c02b202201441068fd480a300a47f9802b2022169c02890171faa016c7fe8e090b5d016e7ea805b010e3c9a02dc0291fe600ac80885a700b620840f4408780d60c8c7d98fd5007e00ac80880291fe6169c9ca901b10424aa402f87f71f1a458c77390071a02079c04f405186463ecc01f81c1005640442ea80291fe6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19c41d7432984620bc428484dd06ea0dec2398471024219c405188aa8463083c49c820f0462523c45b4231841e08c442b42f18652083c1b288b7089624bc1bc893910ae0bc43dc888b0af2244a1b2c329041e0d94224893486cb0ca42b1837b06f21df43d4820f06ea0de420e80c310ad0ca61ba844b0652104c1b286e320123fd43dd91a9073a404c02083d51cb50d962b282e90652112c1bc896308a623d419c86e310ba4f9c4a887b912290ca6371856508960dd48048ff50b021eec213839b0dda259c2e28f6308da4082118c34b04610bc61ba837702b613fc1d842e98a8a1b842c0422386f60ddc174420f88920f74111844b068a0ca44b5856506ca0e544b9821712ce0bc4107889507ea22fa1f8c67908ed085e27a821686cb137411185090a060d921eec44b044611244a643d7a2021c5c0d085dd0d7d0d961b28894806f159401b420f8446259c1078343065225ac2b28457196a0e8a107c4dd0446259c2878503041e22521b2c36512cd083e107896a8703013c2a04285876e46242c38007073d08be1cf859a80eb01d48c34223845e088c142856707290a161179417050a06fc426837b06f20892117c22f07010ca6275832887030fc41bd837907ae158c1ee877b0a4620b439a950a850b158c142422f844608bc1c081bf0ace112c42e84ff09d620fc43683f5a912051c929845707db134c1edc5ef24790e060df8381291e21b21cac54507b508be1ca83ed0dba0e5411743ed8446104c22583ec87e306fc43d43ed86ea0ddc85a90c5073a0e6c1f4c00726610ec603f8e531fda0ec47fb4395872a0fa422593ff07e10fa61ca8867089625541bc89750f72247427f84eb06ae226ca438982872b0e541f683e887e313d427c888e87db112c1eb837b06f2158c3be872b13ea13d442e4395872a0fa2118c0e104610fa60df886687c3158c11243df8cf240121edc6dd0b010e561ca83d7837e21121cac37506f60de42b1877d0ef21e043de883508e20f84650422f837e08ba1c6c37506ee0f5a117c867042e21ea111c4dd04460f7c1c6850307b60e541bd8379045e1e043be83e38abe25da1efc4dd0a124ffc1c088c887670e6ca3985c50d910e361c6837507661b747fa43b38a8a104c225839b28e6171436e86c8871b13741c6844b0a32088c26e8217291e231a111c3df0446158c1bd83790efa07a43c087bd106a328426e837506f60fa41f183b287d30dd41bd889b07c711c41f0c69d08d10f7e2b1837b06f21df43c0821c84471374287850304460f6a1eec37b06f2518ca5f43db870222821d9c4dd0a1e14241c0898287630104035809e875f106c3d68470841f157410786cf2c010e8e3c09544872b13bc1c0438d93160d94455438b872a524a1c0c34506510d9e33c847486cb0dd41bd835d8242179c64f432986f60ddc34794150ab61f32193c2ad06b90c8e34e942a85e30c0c1a287990bba224a174c1e90f9212ca10cc37506f6086215bc37506f619d423842198cea086464f428781861b8caa394d6850b157c46142818dc6551a130c0c3083906fe1ba8379037d08c61bb83790ac245fc0d5422f843a2282113c37b06ee1a3c25b4225a5f25282111c56306f60de43be82218e564fc210ec30308d1086e87d873f0f0220eca5f86a3285508669f4872e842f0dd41bd867523ae4fb20f3c77903cd083e1bd8377027612ca0f3c7c903cd08262b4940883a307443018248840f4dcc73f4203849a0c6c15f8275226e01140114201a1f620c461d41fd8d9607ae8b089f483d30de41bd877883cf1a3c25841dda73a0672069c4f3225250d4416851f0f62034a0e6c0432ace04ba0e3c56701d206ca0e2c42928e5070e1a9830728cd07061a68c9928da07b4195868d2ac20a620ddd1ab034506e61a4817b8c7e46ba0bcc62f22ad053612582a7088504de153824b1b3e1dfc6b44117823e049c54641118476397a006c00d026d03de006859481df003446240e9801a0532072c00d1179035e00688b8819f003443e40c9801a21a204ac00d10b102360068832811700343d04089801a189a031c00d0fcd017e006874a80ab00342cf4023801a008a01cd2750d9900562038558801b005432d81c1001a070c8e6401f8a96550a00ac01f002a09641408fd6803f007c0068281055e0ac442a401f801a07fc01c830f003e00340e181c103064e2a01cc0950019007e7b7800d038607049c580951322415c81e81ff0b2e163c3039271078210041f6907b211a420c46c80630bbe1e3c8e791c524ba3e4c1719096803713ec2a985a0801b017c0e181c1001a005419c82592bc60a046878fd7131a0d9432a8240801b022401c805500360be404683610f061c5c21d800d003e07040968f5105d256dc0458366811b0be414081c106be329c3c1871706ce18ac63881a2811743bc3158c708037022401c805500361b940e08fd71f6a0a0412f82612472320c454408980aa006c4a18c611111015602a801b811214d436e801a811302244a48c531292163c2ce81c10d0a19dc7e98fb11d9a097c140405580aa017c0458943116a155c18589430386070411f809b10aa24b406784fb129251ec2ba88f32b021f82045c05500be070c0e0830b04820234064808b253d032643c8901108502360e080cf087622c442580f70036023432a8eca811b070432c8c708037) (ReplayFast.packedGroup 6 0x12de25b84c689b315345ef44cd8ae6457c8da44a98aae51ea239c4a915b6038c57e44438d0e3f4a21cc0c301822df2200c5570dfa3772191cb09068a10e41b041378886112409b428781c2127a09bc137155602a41438bed1916303a143c137181e0c8c22180a908020d3c143440188022c22191c137181e110c0548351050d04de26c80a9026e11cc53c8345064643c45344323868a0c8c12c84cd056a295c54e855f0a47555436c86392ae113361a2889f27e6255c9e187810b5620c42668a9c88e736d4239878086470d144fa8c2b0e561cd4418882f0d7e2a742af8322899b157c36c942b0c7618f49418661099913ce2af913289d31adc8d244d9927604da266c801099906fe0df86f2800b06fc00244cd837e1f42263c1bf0fa512fe0df8584896f06fc378405786820ab402b8360826f110c224813727922a1c22180a9152e0d3c1408a9d23e629a209bd3c9150e110c22480a914f22a5c25b8a4706a20a045348137153912de1a391eb153912ce03e810484d3092c1538268895b10143dc44a981be03845db449fa24652e2236cff50afe3fb2221c46d088631842a68a9c890f0d14878444388862fb449d8aaa8887110c236c46d1841089e113942688db4f24554444388da110c0548487153a51f48748c4514d1121e9e4844289071a1c845446d98c211b453c4473906246b454e44718e2e4fc2236c1b91539110e6308aaa887f0934ab243b18aaa0ec221dc3532ac910e63c090fb1b82306221ac2b5271110ce2ed963b085f03f4ae9442d8a9e2f7a213c2b32b79108ea808b8e88430ac4acc44019786153c60c43f98c72213a146c34b1bba037c1258d290d1a0a321fac355038e02bc81c43f1819e080a1f1c63f27e90f8608f945486eb15541b2c407237a039c31f910e815302a42af8a24815302a44e2837514620f8c1f083751462505c4f480a9138a30cc50383450606329c1b243e187c2281c1ba8a31015227149ff893b135d0f8e9ff89ae87c30dd451883e10152178c4e243e1946627a41ba8a3108a60d921d7c63f22650e361a291ad054a43d21bac3af06ea1b7c1c643af856e28ca1bac3af14660dd4484854914560f762b987e10e2e54121d7c3af140e0ec62b987e10fd61c5c880878b03421afc1678468875f0dd4054954913890dd61ba838d940e0ddeab1857286eb0dd415b960f14650dd61bb89e885e30d0c15290fd237902a605489f90a9e2892016c1d7279600b2054c0a905e2281c1ba89e9055e275c1bdc35d07450dd61ba8a3305e2281c1a5833d0c5a44dc05d891886f349843954377943a03544c7437585e2281c2b1834b06ea27a412695550db218e41bb91472a1a0c6423495650f010dde39c94b901b64bb21bac2f1140e0abc17489d706bb43ec41881ed11010bc6178886b2a2227a41748225a1f652ec11294b885d31cac4118b370d8102a62b1834b10d60ba4518835d140e0d843c090fb106252eca5c86d70db201642eb80a914660d2ca0b89e92b6e0d962248a1c815306fc1b087830e2e4f0c4ab81a30342182405486f30ce50d76174830114610ca6ace959e86031b8c7eb42e985d20adc178d4d314650ba6b1d8a06856f44a48af86ca844b06fc33b8059279244a48fc882d021e0494399813f03464b2438d42238fbe15ca0dfc1bf06f60de42aa949521fd088626e818e81df0cec077421d8a92017c36441bf837e0dec1bc821d044a1e0210ec1bf04462294110821d1289088e0df8223037e08844a282b711ce0c04174878108d10ba61bd83790ef90ade0df82b7124a21cc0df8221128a0d141bd8379055a518c1b042b7837e08844a2835303da0adc17c88cd2266564431c91ba856f07b40df8221128a098617c8906844306fc11088a504c2208c8948969133108861108261837e0dec1bc82248463025c9868091004502362b4808d036d089e37c8839235908963be82238abe25f210cc5530881085e1ab80d7035d083e47d912883cf1a3c0f341e982460fc20dfc261037e083c10c837706f2085c0f487b712ee110421f80db0c7218fc490834f22f64f9a10bc21907c506fe10781bf0432112c370826112b2085c4c941e785fe1aba0dfc20f089606fc111855b06f60de40f3877909d620d41184223837e58d409c8226837f08640df844912d506fe1078223044a098415b8219041e09844c185430ace06fc3718580856f08641bd837706f223242b1877912ee1edc220843f01b6039c31c921712410986107844b06f60de42ad81e7044e1de42758139106a58d4118d4211175089610c844b1206089447a420f8432083c225892f127a089627581e68447031c10c8375044608942b3963505d204e411384211325089e1bd83790ab61f2c1134225818e0dec1bc82310ab60892118c21906ea0dec1bc88c90ac61e9c3d7841c844708641bd837909ba06fc0f383e11191079e1bd837706f2156c0f341bf89ba0864b1a8139044606fc43642238ab6088a10cc21905e2142428184dd06ea0dec433835d107d086617885090a06137422482190462259c44a838d0f461efc15b423184320bc4284850309ba08c444d838d0f461eac1ba837904c108c617884dd04621f0c15bc2b7065108c61ba83790f5e098210cc44905e2142428184dd089625344478955046208644b1423184620bc426e837506f60de466680a30c2e)) (q (ReplayFast.packedGroup 6 0x155465289ab24761a342ec43b1880a523c1d887e10fd61c5c3c595050d350ec620290e91446541438b878325b20ec4a924405859e1034217840508ea43a43f0871713ea068408c94b10e6e2b8a23acae50aae51e44fa81a117a60464a584405859e10bc22b840d032e15a423a90e90fc21c5c88089f503424fc408c94b11502253c1d2912917b61ad42a48541080a1ed406d953088eb103416781fd088e2f4a217c40d059e10bc87487e10e2e111c351442f97ba541438b87e10b8215c433c851f08e910362aa837682a7054c2e694b0859f15ac167842f1406154c2b987df0fc243ec38b91010346541405d8a052252282c19e840d137616f4323440d809e1032217c42f0877155c1a185c90ae510be167948f07bf26244de42cf87be0b3c2ab842f0ae61f7c3f090fb0e2e37740d180bb0e6e0cf42de8b98885f155c2b987e1220244a439b8be2859f0f7c167948f15ca57342a98ca50aea28f43f085070e2e440480481a30c1a196432980bb067a44dc801863f15a50f7e219948f2c1610ec1b8c4fb15dd0b3ea4782cf2b9215d43ef87e121f61c5c21794412a0a2f72167c433059e523c316833d0d961f8438b89f503460f7c05d9131226e03d413c827701f60c942e3837118fe0084344442faa0a2b9a1efd50515ed0b3e2b586870d5615aca4786e50d961f7c3f090fb22020b3c1a195d30c3a46bc06d824d0c724bb2167c6cb0fd61e2c3f087170d0e40842eb83df03460684217866f059e3fa21efc6870c3e575c1ef8b048c3f1a1c30f86772009187e2eb86bf105a1ec430f45d7abae19d427d8af0885f15d43f0871726a61a74afa86390bae10bc0d145d7855a15ac226862f0346068405d810104ee4dc4373824d226e0c6414e914f0bae31fc72d865b0ce51b9e08f8a3a8dc30f147ff46cf87da54c2206c4570ad2065c2a48541067a18b42b4844d084a10b420682790d5f0c946e846aba45a1b9481046a9aa0a2f2a1f6c1470ad20fb491d4031849a00c2352c4fb13fd1a8e4fa81a1024e2f5234ec69d08662bd234ed55b08662bc234dca050c6e270a339c6730d360f14402469b9ff20f4c72846739fd63fbc1e68e4e8cdf0bcc0c4956d06c5199e0cc94748cc30104025818c8cab064ca63818e817302e406580228c93049c08f89ac8c8f27bc8de8a028c6f0d0ca9246338aae573a313c6110c4b02d4208461fa1d215cc2ab84f115f518766ee963717764fb45da460da2522bb22f6c4fd133917a62aa87908bcf149c99945e18a3a40222eec4f109fa26b2091c6330c4a015205cc0b90045023e34a8693011d034e09180d28bb71ad42b484572b4608242a085ef00be54c420795d881731d5405c45d9abee20ec3d886ca8baf45f49ca914e8ba7117433745d18032117c9e345c990a21faa2e0c4f117b916f631691368b630afc49945af80d655ba2d5c1b91485169e19293670ea9053e2b48357220a06cc0a780d68b4b033c58f459f939226044ce45958a9a2264180454d826e1b7c18042dd85ba13a406482988a6b2d341588b8e8a472a8c60e8aa8887318e444e43018602112418080a9026e505c21c80d509b31b74768444f85ee047c978442785f251c4a778717062253721d8c31129dd0e8e227935e86030c045f5813701520ec460b842707462c1a213cc1700ae2f042168487171d0ec61808beb015236146064323a74227d2180c323060202a41a283b12bea0acc15a8b190d964d4c3ef87eb0c7220c43c595f706be1a3417994688763109cafa4323826e0c8c315830101520cf426c9137085a0ec226cd5f5055a2edc21dd56321d110b6898827b0b8e0cf43159137008a09340cb8357266a24cc64886670192094402a432381520c8c21c86cb08474bbc3f04323860204dc054833d0c5a1b2c3f08717064657d415689f517610ec612693530c720d4ca624323a33644da0f1c2ad03c50c0609b80a906022f5c1d8862b067a2f7c0dc90e9173a1f8489b871723350c060548bdf03d643a2002c71d000909862aa947a826f02a409b830104c20c8c2168b9105622d3c186859f084510b609b96110645108e8f48c2086470984054830117da0acc5c882ad1786093415a8b4f026e4c341858c5f03da55d462580d716110986180813701520c8c2118c9504c10de618691e884c3109c21d842d27fe0c2c0f6837905660984566437996d62ba41bc947088e70d4ca1f443b856a0ac45b5442d96320acc5974427884e1692211c1372c2254a4216824d08462ba421d9412885b02a41808423085a0ab456d84730b2a52e2216c42d1739108e2d3832381520c8c15b8422864714d418080a909b20c8c29182b3171e15345c2452397d60ec65b5947d17bd0c8e19182b507622d341a292b10a4516965ae82ad16d5136619182ad178215345db432389b22faa180c1370b4a325418080a917da16ac19143a3a88243ec1d145ab8b4a169e9ff81368b4b0c042d28b91015230842cfc59f28e1169609b85a50b4e0ce437193b28b4f1694180813701522fb49ff83228b4b04dcb088301184257d45f6459f8e2e1f848748c188b2f30dc90345838c2e497a180c5830602165a2cec4391da1165eac781370b0602a49ff8ae917be51042cad1410e7110761c3841c885b10b4574458f8256063a2c2c6030462527a2c1c0a9253e0adc2118535ac2204da263d44f0a81) (q (ReplayFast.packedGroup 6 0x452c28f800105b90dc6203867727890b1e2aa94910da90a2630c94a1018e1cac39886c30eee1d74163405980b20a24539886f17590a2602c948f06920a242a7863f0dc22902144c555194a2a4a02cc059002e0a241b885550ae61f84880947b22522d821b8c6eb13f90a26a47801700b20a2426e85750fbe1f84418871706e246b432f43718aae10042b987e106ea1412144c0f506e216ac8048fcb1e3e194c144900286e3155c20085dd0ae5080627d84fd147d067e2de841080b3067c28e80590b3e0d248d7863f0aaa15cc3ef86df2a5e08041b8451d833e01642f086df0ad654bc804851d130e15d43f087170fbe20c48d682010cbf5284564420184023f5a2f0c059033e15d43f087170dbe17844c388e30cbd17862b585e08b3f13f427d8a7082e70bfc0b945058e2e1c120cfc701002e01642aa85730fc21c5c3d585050cbe1bfc381841f0c2e516c2a4859f28e2067c5ad45058aaa15cc3f087170fbe20c400b80d5235a1c140618505054e3bba282ca6509fa067c785850517051c16a5089e48e07030c8c147018dbe016237fd4a116b116f63098336871715241c543e386920f8a0f4c4f903d1071e1aa81c68b2b0cf42de43ff802e1652088c3ff02211bf61268c5e8bb70d0c61640bf867a18b436840598942176c37e86ff068631ec1a1855714e622142b995d30fbe1f843f590fb0e2e1e2c0d481a1034611a40878059191200bc05f80048dff1bf42ed948f110e28ea37ec5db18c229ba2edcc610bb51bcea508b668bb7176c319c3410c651bae4ee86eb13e51bc606389de8dd7155426646d396b2114c5dd465fa9422972319c55526a657d42b982830fbe1f843f587770e2e1e2c0d082c506bd176e54181b914dd172e0a68a828b3f52844ee440f943218644f24257881e095a2a9c1011c990fc68938fcc83a7074c2e5804104850b3e11b85ca8483330420141798482091c069c03f013d005e16780d3002e502a0a7c24d07e1005e16780d3029e32dc36f834f049a005c2aa85530ae5053e16780d3069e09342cf814f02f1167e16786df01a6005c23a8633291e0d3c2aa95ab0b3e4c2ca3281f9240e176a319c2db25a517b61a5863288eb000c23a914a8aa71f7c3f0956522021bc2069c2cf2c22034a1eec09b0c0a154a069c2cf01a6261c00b948f0aaa0f742b885dd8fc2440437885dd0a9e44a451443dda91e005c2f6834b07ba18ca2eed12913f916de4e6863f13a9034e1678899059e584400b82cf0bba1b7c343855523de15c42db87df0fc220c4880948f0dd61b4c378865f01a60a247e940d3934627f406989f68de344a44e446eba0a244241a489b88b6f54642db89fc8dc313f482846a38672557a34ec6932aed19d68f78f5e802f0b3c00b88988c3f180c02a45c1846e4854139456f869a13a22a9c30d048d0fc60fc83f103360cda0a7d48f0aa5005e2b782cf002e18bc8ab80cd049a0d3c0a785528adf0b3c00b834f049a13c4969948f060e0b6cad585db0aa7194ca6242dba42e202416d85528067093419c80328aa70d3c1268339066e192c58f44f18006534423ac61729e90fc616081fb07e1106e0fc880887f719e45824017859e0ce4983801687df038c55c43698116065200bc017291e03d200bc41b088e196c16786df078219d419c881f0aa60d341b4801723c60b8416f800f09ae137428283fd07de15d434387df0fc21f8c87d91010e4a1a8c34e85c108ea01f41828e511c9e1f6c72b40178aa60fec00b91cd0c3e0fcc1f3803f266a4c54b0d84f08aa7154c2b744f189fa13c21fdc3fd07f6005a278c4f1148a100453b46cb88ae23ba2b7c56f0dc1154e27e855288370b3c19c856b0d9603d4ac294770ad20d44226862f238e106a373c0b50c1d1b2e33a82cf06721b2c98380a48d9719d4167856b103e03ec226842b0dbe196c32986cb002e478c33986e7055610047e88f171f9210f457746e7974a1cdc56a46cb903e1b2a370cb210e6e2ac2365c5550ae61f848809129164e100455f4675859e0ce433a834d06d11aae22b86cb0d56027a365c041007a125a355c06700d65022351cddd225206e458045ab89fa16aa34ed12915bd1a6e22e869a82a345f49e782ec80b7054402d469b8d26265a327c64f048d19d618382ce8cdf00042a04033a2ae00cc13a45c981be1722046c019001656140464647aa2e09e230fd0011f7608347e5461d82c638da306c06f00ca091a2edc24d067250448ab45d79fba38dc726816d1ca517362928531086111be126938f014200fc98e446588ca40142378fec8b9303845dd45c7986e4d2a2b7c5550ade1f7c8b595cb1572509c55b45c381be038c52145c1929629f22d3cf350b4e38cc0808eac8b4f3cd407f80fd1c51154e5278401146d147e13c85c304e5048e274812288eb155c2b987df21f652ea217c6032b11108e3709012817303d405c441b8b4e09e2202c4472b750f7627e93ac84a3015432982508763108c2b943858fc21b2a167c2cf080a0ec450183dd140a115c28290e90fbe1f8487d87170f5644040d093f1034604644d280bb29622804203912914160cf42a4849929260e1420d8617085e26ec89b8646885f152419e8505032e051c2de85da87bb154c1ee43b1aac643a41d8440d8aa6101c22043b1880a4b641d8855513821e44a5f43b1880a0b3c1d8850508ae) (ReplayFast.packedGroup 6 0x2f434788a711e2139c2a8815b088e2d9c5b184b5074e56fc290821901ba0012110c22102571544095813d2c1e27b4273868f2252328c41182fd028a20c44e593230382277209ec8a713bd0016002813c8b670d14afa924108d104ae0ea85b30aa21bd4b0783510a8e154425084e70ada1f7c0a2911710621ddc297932313fa085c3fe949902560e642f8926b093916ce2d986e18dc2083c50545b383aa151c31584e7191a1f8438b81a30176445c2988431198231c2202c1fd16c904a610b8129031d0f8e51489fd07c628820eac7d503aa32dc2d98405100e202a2d9c1d5028e32dc3ea8405101615541a284870bb246cc34682b510022c5a202c1d5196e1f544f38a050aaa0d1417c8ca7121a101450d41d58faa16cc0ea880528fa304c110c55519b107562d981d50faa27dc50281450612522c511958528ee18fc09a822111b916ce0ea87d51012202c2aa85b31826139c3dc45b386ae51f487487df0fc220c438b81a102320514184818b03824c4c2d98c691719202e5b4947d17b920260ea87d50152281410794d3145d07561ac81d4900f121c402cb5b03722e0a400c30b28d91ff61848cc68fab541438b87d48ff722b430a47e9a9022722146c2a705191f9e4ef89f516c91f6e3f087cda1d22b223d3c0c301822b1a039c6df25ed01b603680728dd71bac50d46c38d8628023b7c0590f4e1f3212fc25f1f551d16a7e87e08e1757ec385876f104e1d1230ec15f0c39027612a829c80d301a404e45c38b864eb23eccab31c851f563f0963c8fa70a9c91547d183722b223e6cc61152d1f2e07380df14511f266308a868f8b37fca5c47c389ce04da1ecc081074e0f623dfc3392a6d164e2c994fe8053091c01491c88f7b51dcb16406f80de52122c1c1a30d8202ec2c147b9a9022e0a3dac74b07fd1eb6a3d8b668e03139c38047a990620ba23d3d4a114d10756180855103aa0d6427383008e974feca9f87de86d3141c1b441ad868e06b218ac74b062a55fa3d1c50719791e861a1874c8f3f050caa5479b86364baa3cbcf591e8e059471b479580960e7a3a1c743159d1e4eac1909e8ea3056c3a8461b800e04b2173c32506560c2c17341f580aa186c0fa47918a9219fc05f47118a921c423c7c34511d11dfe2838457088e1b3a3bdc5eb230d1de618d8c5c8eef0afc09494188ee3500c23444f589ea2f3a396c72d2a091b6e1a590fb106252e4a5d80db027250e436d851c86cb158c1b2476d973e2bac2a78be0896b13ac25a47678cf2049ca82915528a91d4627785228e87072c55e451d86a6147238ec68f27d64c8a1c5c02301160e2a325d3dd0f8a31da2f0c45109c20d9a2e1c5c314ea038451d45a58a06502220ec40708390b6e1268339032e0b6c2b780330c9617840674291a84e1d9c14842878e860a1c3a7871c8b2f11d4126834f06720b742b78597298a316432285a48e9f1b8c44c471d850e1d0c06a86e30e3a298c66d89a88e3b0a1c38e87428e1f0354387471d8dc61c72387c6e31da11bfe18391e8850f1d0c14386ff15022694a0b958715151bfe37f8345282e549c54d47098a86126237fd529282e36144d9437b8bf602047134323a91e0c02143c74306460a1c540834514c643c44d443778c2e4f52143c28714be1bfc1bb42afab5658b2143c6ff050e54a453642878dfe0d14384941506020a1c15982af133e0deca47899c850f0d141b08783220246d44d980c5291e292c14389b28e1320d441e91010f1646d41b082b313651bfe36e871c8b971c3c1db434181124592191c7430e9e0c8c5378a5d134657046be875114f90c8e1918a5f0b962692191c3230dfe0a9412583410e1232c23a8c6dd1fad0c8e37f89a114ca0ab4191474f9502298c539838d15251d36a8282f524a91d261a295ea8e872a643a4874329a62ab4ac389b08e8729ec3a18aad010a2a7a3a1ca7b0e921d34a978a49130e2a94a8287430e551d3654c874d0e9e29aa3a6c74929a629ac54c874d0e9f114c556474d8e9a2924a9787488e9b29ec5358a990e9a2ab453583470513092c144474d8e922a6453d86df0676092ca9b8a590546072c3a5c0c71ce252823a4ca89153236144d84747a50250aa3a1d0fb237a2a7a3a0c72b13e91c7637f94d68d3f003c89790050d3e403a388c33d29ce1b42387c8cf0bd516c612683530b611c361a292e88e1757ec3b78c408e0b049c54245eb8bd645f414d46ff8186031c4d044b7827200da1d6c6ff27e10eae1d583ad096d1c0634782c68dff047c4b8417580fa05d2375d4a113cd08ae115940e8dc31a3c2ec42d3862a0b4a161c2c32b291b0ea5089de8cbf083c5d045e183f6213a026c2e300990ba63c082e906c113368748b78844b44a4112882280b3005c02c855518c2298ca3d89a886ef2a0c4d291f31515088e15d81c92afd017617f805c80b3523c02c41c1860e070202cc22318c201642aa83771479016602c94d300b231841118a4b0aaa15cc26687e12c7228e2143c2871541088e6308223002e155c2b987e10e2e52844d0843314bd17762ab8c2e8b7b0ac4271422380b23184a698557185e16f42508a6d10fe155c11282228b7b0d3c2ab824d2aca088a0f8c64503e116ae0988eae8a3f031c4db451d83da4a1c62f414f8002053a282c549017d10061878fe907070bec1c143758ca60a6a16ec24d233a)))) (q (q (ReplayFast.packedGroup 6 0x268a0dcc17b06ce27da0bdcc610b3a05ec0dc85ad03fa2a4cb078aa107be0ffc33b905314c916b62ce8583ac2200120bdc583069205ec4d545a1aa0a2a9a2cec6330692160c0bd8a828b070d243da80048ae707f45ea443183fa10c22b6c00514fe13ec266455798c207f453944518b9211421c9ca6f172a06840d185110726046405d802e89bf1f54533401780b2005c00244cd800a520452f44b5aa0a2812254c00514da51f45504123849a0ce48ab914b0245123e1ff800488ef1f54553446781862d920bcd52b0c1a05e2206c40d173511463e589fc888b1cbc3928304881f07249c1961d081d10ee4db81cb136910c62f08bae882b0bd415a835a881f53ec0d0440d89be2582204c31b2c0d0eb617f83ac8717178452a436788a2139c1b3401d894215ac00e855118c22a04a3f838a880b46249da8071035d0fb61a4914487bf083c55043dd94f2083c53e43b194f2229c537438b950a4f7c52f43858fc2554c3f543718c5a1c4219fc2a928510b1e02c87c8856f0caca73421b8ac2245a039c33b00e506660cc85b08063065c01841478ac6086a08ec33d2af102b60cc85d080731adc01c4005828e001419f811d015a0f7c4db89f50e2e1f6a056cad1015a27b208ec147067e04745c09129105a1ec4266426192de0892120c511072606840d1811901760adc6dc85bf005d04761c2811d04820ec40a3838b058e14441c985570ae6151c3ef87e121f61c5c880826106e10e2e1208147088e27821c2c241000a051c2238ac4858f1cdc5b842418762151c00281470482047409b84570a0e0b1c2aa84fb0ae21f7c3f090fb12620dc2120c005028e0474120820f15a10dc64f6944117110476b07811c8483261439441478482155ca3d8241028e0cfc1b885dd10c20894510437189ce083c1c28a20828f111c0a342b78a2236e4a5684590d0909862c18930828f0ec40a382410aae0474a3d8557056e105413042b78dbe583c2a4945b141a185c9e98a0e84c3285ca3e8bf8828f09041308557028d098612083b1023a098420784fb071604642ab85710fbe20c415b8ca084c309042ab947b0762047413089db09f617ec17e838b0ae204643f186f70d620ade34685570ae21f7c87d834b0e9652ec09b81390612141c26b815103210986120855728f604741d8833b0dbe583c2a486cd0ce213ec1c2857113a60fb43f14241856e0014120844708121554732947b13820dc44df424187620adc288811d06761b7c2a486cd28b619fc04485ff04c20c341ee809b0be6090412442b7800a101400284fb081a0adc207d5970239103627d800504c20ade2aa82b70fd1098608e800506761b7cb07959d01aa399477081cb04c226d2204c261139110164de947d15dd0fb637b83ec87630ec400287d5159604744b48b8d11fe083c11243ed85fa57521f1c2b11f490ec63ea8005076212a4002811d0faa0ec41f1960f145e0f7e1ef912887c7155ca3c86ea87630ec44e143df8aae45c21d8d47d15f50eae1d5903704c632021d5d047104a421a1c5c5570e8a15c21c2c55713350cfe4b4811c86272bd4aad8af0802b038400a42d385fa072c1588cb2858f2b4400d8ac884cf052c88c425f85a6099a110c60b0c821024407421988ce58920f5c8a70601075618c953c828719f489491d508ed04962839134823b0014092814303aa047406d85ec8287050c092811d01b6088439b87c516cd050e092800503d504d60c9818b0a2204d2092c12502860472092c005024a55143c487b10f9904962f481250709050e2ab80db2ba104ae0a18776815b155c056411d84320014095855503d615cc3f087170d861cdc08e412b800a086421d855502561e9c1d8412b8aaa04ac4db4219800a08642aa81eb04421cdc3d64221800a07ac2aa89df069651e4a8281a30342281408c85470e960c0428384572962125c3528cc104be3f2a10cc00504321554110834308660be4486844709f62782110c7d1068a2b048d795f50c7250e455742198432155c0954219890e001422383de83d72b0c572947d137507565618ae329421c5c3f090e915c9051e27d85a0825715cc3f087eb0f16049638b81a30b660682089c1350332044a08ec6f317a500be92f9174800b001408e802f196e0354054854d0b3900be0ea8005060215a40a39253023a00bc34685550ae617643f0871728f61f9a017c11d03aa0014180802f0ad2051c929868d0a0e115c26983a50aaa522406d94870af20cfc1f186d7106a20e488086f90d82103c222863f081a27ca017c1d5000a00bc180411d823a0d440028cb70a9a45b409b411d83aa00143bf8300805f15a40a392530a0e115c26981970d6a152424795310eee0fb403880b5071500160028551005e047409281fd2a3a1b7c37a8b80824b154437a896913d904760178005027a229c20240ad83d615ca017c0050aa251ec017835118d2047406384e70d1e1bd42b682c710ee1f7c3f0883122d61c5c3d5948b282a069451480db015904762a886f5144100be2a8947b000a30bc01740ad8626049408e84070c7610348df841f292a02b42d68455075500be4538a00800b08842a881d50ae61f7c3f088310e2e00140d180bb0dea583c2a39323028a445ca8e8b610eee085c29883990cb210c2002c551025615cc3f087170fbe1f1c8b58221034e06840d1811d005e) (ReplayFast.packedGroup 6 0x860618bda803355c4326800506a602bc8a5824d2ae209f406484e90672324420d86fd03da09dc0e78027002200640758021061608dc143812d038e0c4c22586e504dd0c4e00282870c4e0c4c17186530871071e37e802701d655c40578021003209dc11b80110ca2189c9ca91990ce6071a189c2c10f360c4c0ac86870ba5071eab88353192209f420d80c90582452c12684e9061609dc0e7812d03da071c21986870a321a4c2e9443388b20c4c3318693093a15ec28d431385821e6c904934102b1071e37e9571272a0c2c0f681c708b2126c24b86630a4a1e6c268815880431bf4ab880af04fa03241a982c1004e004400c80eb0ca207b4010869d2442091c0ac817f0fe5009e0578277039e55c413e80c905821bf40f68027086648820e3d5750625009e0578277039e0d4c8a5824d2ae209f406484e919221bf40f6830b046e09fc329844101d21e6c0e38693089a4aac7688fff1fae3f0c72d83c10bbe009a220c653000a0a1c21991df025a10e67b18f8f02ba396a219c0e9225509f6314958c84df396c7b1816b201102beab8827d04de1bf405781ed2a9a5302218c00527920a1a13ec6fd015e093406e8275008a034206ec6170c52000c06e401597c600142188bd104fa2fb45768bef002a10762248bda802b282c20e8014886300142258bee883b282c6c087b684fb00145f7827d08962f421d2cc3729e109f60028aed06962fbc5f18561141603842248bdb080e370439c873d0f561be422083a51a521a3413e8be901861072217c0c9115a0a7220dc6b70d720152206cfc50aa63b02145c31926350886002914517dd02ae2ad834505d2114c87d8831297652e465091090d2212ac3be80ab086e0882099c28b0266003a1fdc67707f50ffe0028b6d294e2fba1fcc00509ea2f9a1efc42b26fd03e62e780f887bb49cc97284d687b300146fd43b1800a19e45f343af800a1a1c3c94393800a569c5b642c385860e2e0028dec870b00143a14367800a2af449f8b44862f00145b694a314110b1e00282f905fa2cc2162c005179e2854579893f17ed0b0e0028a0913d60a944fd42bf800a0be45e7425d8cf219dc5a542199f9a1a9c7e9420f8abe0eba100c0050ed907f6002929523f62ee20a4c35303f21da40a441bf8cd6191434b41b98d1e0d2ca254199aae207b4185842f019106060f6952c82f70a9c5b24153800a038406f8bb880bf1d6c1614059800a2f8200ec1e7102e20644188773286e1b5a00bcb1f0199001602c8005003a005c27e87d509ce13ec1ff813700be05ec0a98677134e414c530417b895226ca02fc477135a54045334017802e1f0a02cc181003a001402f84e706020164a478447134e10cc100405f8aaa139c16383ff09fa111c2b689a4803b0014273848e8037017c97f400582f6001400e894b00360d4c2aa85710fbe1f84418871727e2068c4d980bb0182030c5368a9b07fe048c3eb81fb07f100762c18005803605ec2aa80050ae21f8438b93f1003a0d1444188df070a414417982f50d1a18e4a348a5a803b15542b887e10e2e4fc4880817b22522a2a002c48f114e123c107801d02f606640fe848f191a1f943d287e10e2e1f7c418800500362f6c3eb82410c722f44ab88be307b22cca0ccc6e1091d04a62c7812882f705ec0c0d4d3003505ee0cc855502f615c43f087eb0e2e1e2c9f881812a8a13320c0c5550ae21f8438b81a103464fc43f5878b0f6226844d2834511060d84162825d062d05ee2aa817b0035007600e801b0aaa15c43f087eb0e2e1e2c9f881a30342541405d81b90b4219240c0950d28e2185c2348a6722ae1c120dcc01d0aaa15c43f087172a0a006c002858303720d144419051070a0bd431c9571169506e600e85550ae21f8438b9505220244a45f440cd832e0d4c126833922ae0cdc06680cb057e035c20d8022803b155400e83ff091e15c43f0871727e20684a8286492902299a00ec8a70aaa00740cc880306ce26b4542948114ce0cec00d824d2abe55ea0ccc555003600140bdc5710fc21c5c0d180bb0b29007600d8017003a04dc2a885710fc21c5c0cc800502f60d14441905105ea18e4ab88367070a2d2a0bdc01d002e04dc2a885710fc21c5c0cc858302f5066600b813718c2168410c89ad03fa2a520bdc01702f604da00ec5550ae21f8438b81b9114e15542b887e10e2e06e43ef8831002e31842b58199000a007419d86df2a6e145c1c5959d2092072c26f419980360d4c12681990b2a09ec02284390fad06e6630848f07fe1dba0bdc4b506ce15ca06ec24d06a613a4064824d06a613a48a781fb029e033c13a40bd8c5a02fc126957129cd006e2aa8ca50035024e17f9308803705ec05e848f14ea29e402c80932c1e29f4aad8a7702a6006c538409382f602f42478a6f068a29e402c83df07fe297404987890f62111c2cf8574817b05ec25080bd0b06268c2ab960f07b902f6250817b0762229c00281b902f627bc5cc85b121d218bc3ef87e10fc645ac3e387170dee068c0d08393017a197c5cc83a709ca27bc2d8890f0aa244c4338868f0e021ab4258863d0c7617e42908455097e156406e81be837305ec2ce81b9000a10c420685ad06ce0d145da8bbf070a43a2206c17b226219c4453840c886305ec21845b183fa2e5a2d6cba104322e6a2cec17b06ce29da1efc17b091e)) (q (ReplayFast.packedGroup 6 0x1b847ff86db227624248be84470ce5079e23185008037079c02f81c10ba21a141a1801b0dc2538c25b401b86a6079c02f81c10ba21a141a1835f0f061c5ca82865f2a4e12c43c08563120e559493086db05c207ec18e824d04aa006c318867283cf07042e886eb0dbe098425841c1819a1a1402f87e10e8e1a3c19140cd86a203340e0913f0b0507060668271225219dc411882910621dd437b81c109d20bf4a2a81cb023e0b5425a8311196e451405441c18baa1b843f080e5038212d40ab81e7015109c606684b106760db2066c35118d212c48948677104620a4418877507c2160c19c95470baa1b8412682dd05b60804138800101990f86183830909d20f8425a45d5a35a12da0f2c27f078207fc30281ed1d923af42ea81e522221fd49cb92591d76330476146738b061a1427487490ce51fae1c280e10fd312fc0e5857088d7056c78c8f1f1e363c840c1846b1e250c56284818c85471a9c2ba869109fa0a8c0e583148fcf154494a84be888303d478b815382a61b0407184408fcb15cc15386c08bf312a415385f88fc703543ec8ec08fc3157c25b47df844e01621ecc05901c611da18bc3d9062d1f6e06a8ebf0fb3030c3d6856c8faf43ec3c086368fab030c1c842e79c960b9c7a847d1823e03047a892c71d7d1f160f6830706a6029caaf831d0f8917ae02c822708ed0eee2f583ba8f9f2aec5a3896f16951f368c2918682bb3e140ae8f568f9704c423e93da8f93162c76d45938b2649aa3e3c2ff05fa155a3e2c65305311f0e91786be8f73164c92247b788724f2438047b58f6204347d692e31f4d1ec627e855308a613d2209d1f909f904262d9805f06f6042415982b50aea55c427e41098b66017c1bd835306c61e0c3c387170e2a27d434884130aea55c412684fd053a036c22381090865104e2d9805f1bcd0dee31c84f309c9097e8d684e4834b017c6f3841304b2035402f80c50a420e4c18b81a5024e18cc12f802d26264edc288837b0b59097e062825907260c5c20980d51da5069612f81a48f5b030406386728f57096406094aa845f1e6c11747a5867a164a3cdc59b0096440a3cbcefd217e10648514793818e279a3c6c24305c2092230fc6010c3d1e2695e85808eef0d141a484768ee719dc219476f8b620ab4255428f854e0a3a280c6850cbe049c3b7446b88d614023b7c05f0f310ebe4fa81a1024e1902154c6e5075d087e38886850dc20aa427442138c66556c2d942058426417410290428427087c109902887d70fac956476d894612947cf47699f1205747ad476389720ef20b5c7970ec605740b58f868ec7394c0b08e3e8037006c02a4747868a1d1a3adc4ef28991a2617f868887cf0f9c1dd40e981d2552c01146f990c62dca222c11f088a0682344c68f09de328a2c2c4191e15097e398872f0eba1dd412f44e1821643ac0ce438b9ea63934173d4eb2a05079e27781e682d3105c71f81691e8d05be17387d902de05b471a42e79c823e540b58f48841b32ec618815d19c9066e674820d000e066a163c6e327cd0836674932129b2313461c820d18790a3e155855284a31ac422a8d3b0de5092e270863a84030ce496a41998dca1a1c3949020810b54042b5405f85f20b1c17f85c905e6017c04280e586a607b40a295912a560b9c16080eb287e161406440858d0a02142b580c10ba6158c36d872b034502160f6892906a6066437e8c4b2aee036c06b868d1a52174a02fc68508ee017c10082ff0b9205141aa834905e6092c02c80e30abe18fc46a85b1010a44c48d6883510721c5c37c80e52a0a1a0431940e5a262016412886890b2203940fa85e9013626542d6425184a2284a042c0850b65092e16082eb0d2617a411085e10f2218ca02fc47706921a142b5838b0182092c02f8763051e01623a5c31b269d17961db8cc50bc91d1623b8059123e0682280c3cf0f1a1f3c2804743a00212947fc473782b6553a002c00523410a1e00282868a6b001429a4077800a01da394c0052b051c460028dcc8e0b00148b34701800a292237ac00512091bce0028a6a8dd7001443846e1800a27ea361c00516bd1b060028adc8d63001453d46a7800a2f12352c00512451a460028c108d0b0014504467d800a301a339c005143d140600285008cd700145fe465f800a28b2320c005181518f60028b028c7700145524633800a2f9a305c005177917fe0028c1e8bf300145c745f3800a305a2f6c005180117a60028bea8bbf001461045dd800a2bca2ecc00515f1174e0028aea8ba300144e345c9800a2a222dfc005128116ce0028bee8b6300145ec45ad800a2f3a2d0c0051145167e0028aa88b3b0014556458f800a2a3a2c1c00513d515d60028b928ae700145674571800a2e1a2b6c00516fd15ae0028b6c8ac300145c54559800a23922abc00514b115560028b248aa7001458d4551800a2af2290c005166113f60028b5089f700145a444f5800a2d0a274c00513b1139e0028b3c89cb001460d44df800a25ea266c005182912fe0028b44896f001451344b5800a26c2258c005146912ae0028bb2895300145e0448f800a2ee223bc005173d11560028a9e8883001457f4439800a2c2a219c0051809106e0028bf6862700144ae426f800a2fca0e3c005142906a60028ba8815f00145ba40278696158c1eb88350e7232840d4868d096d) (q (ReplayFast.packedGroup 6 0x9be3178016844b154c22286f282ab0d5c8c287cd0b9648f40aa42098d1e02a20e1c6450c0217d20dad3c908a9034e36e83728107020c00e405386021a3c12c801b0c9618cc06980d52bfe01640da844701ca00748ad9189246214841c98052836b006c2e4811f04221cbc392844701260072069c2590602006c06981b501cb0c2c07241b580b209640d283930b62111cad0801d1dbe0e9c9fb8ed681a70d54a4783010372070c315844711da0074202851b1982173426081b501a5070e02f801b0fc61f6418781e5089906e6453856a8277065c2a080b5036d048e385801c822f0e1c00e40cd8aba06e205bc2fd015f1f1cb08855301824c1c19d81230596511489440ab839613f202bc4ff003b015c05785ad019a007426e850f0a0629fc5e683ad027204ec3f78ae0803b02bc02b80ab17a22f242af801d0ce2015c05785ad019a150c4ff86dd08921b245e38ad70c2e4f0420383a2815719dc00ec0cd0156007402b80af0b5a140c0ab953104120f6cad1401d815e015c5e680ab016e29fc277868f0ab6047c17f801c816f015c05793ff0b5902ae0578057019a16b457080ab0a1e140c05b8a7e8157015c057811717a216b436e8057015e033408b8bd115c2070c5e3834b13fe16b45098b631792030405587390e7e1c5c41d819d02320894a0a8bcc844b159422b8cb90d95045e08b8057015e11242d6411780ae02bc4ff8ad70f8503360578057179603342f08bcc819b02bc02b80cd291e2b82066c0af00ae27fc0d380cd0e7202ac5e440cd815e015c38b86a8816f4fe45e640af815e02dc9f840af819a02bc062c449050d02dea8780af016e045c0988c430d0e2ffc7af40b7869a0334371872f0eea1cac87d80af0a86089435a8ccd01460ceca0b960f0c2e18843389537050e0bfc08f82d705b20aec61980c50aca115c00183370a8202dc20840c5818a072c37c8ac4818b2c4459a80c51569089606685430dc61cbc392872b21f602bc548811f05fe08942b3963527561602112caf5015e2a4406686e310c61eec60141c78186107a066c0cd015e163c9e480af0b1e047c219833b2c1e54dc0e3826f09ce0294061807d1c5238f40d4d5692af90336057858f0dbe4f2421940afaa3a1b8c066826f2c2202bc4b48416819b1b8c066948f0bba06a41898260819b1b8c2f686e3019a06a6b078432819b25bc2ee86bb2c2202bc3b99053019902ae02b944115c1015e11282bf068a015c05589e1141e157c3d486d681570afc055848716e102ae02b83450352157c36b83e11069015e0558057057e0d140d490f116e22b148f5844916dd02ae02b868d044a0afc1a281a906b2278450789bd0abe0bc44f882e9015643ec4188301297252ec36c856501b610dc09c863922761df48be84da80af015c50782bf13c20e3420d89f080af0afc2438b7100ae2d5420dc3570352159c1ac81b30d1e055c1804225844a0afc1a28359142e2ddc15983610f0243ec418941506022fe494a948f15e90f8638b844907c10afe1a295270352106c11282bf27fe2bd215fc225057e0d142b18b0d175609341a995752aca10d459f441b844a54a449d8a90857f0894a948a16844b06a415f841b01aa089426c441ba82e06a2162c96506010afe22481a9838e06a415980c1068a113c2c78359057e229c2138c2b0bda19ac137877f058906a60e38359015e54a42198345057e5514615878104de43ec418841b1b8246b42ee842d0351108637187ba8387070c2008781084255144ff442183861d04200c563069643ec41894bb0dae508409c868d006e0c020e1c0c50ac602bc0e381c30b5a18dc5868781230206a20e1c1c70ac6261c2199129104643ec41894b923f6442406d8937035103162b195df106a1ce43c181c3038e55148fd85ad035203142a494650676071c12c84e728761082062c563038e47ec0d480c508021dcc414882b11021dd43ae81ed05a6139a20bc4530865070ea5087310eba031caef8739297604e441a85630696508436b91090d1a18e401b8137060202a466691fb0c2e2e9c2de81c3167510068da843287c327d40d1826f044a505c4fa83e10f061e2c41e8bf5220210049f68bf087c34fcc6da82b507c110065fa826f068a0d641eb941506010f8659a801917450db63d3851f137d0ca606180c116f505ae0b5828685bb105c30e816885b7258427d42d58a621602138c2fb05ee148212ac11f024e18ea112c7ab0ed5086e2528ffa8403101c10d409d8822184404e41fb873e28441ce4063a22a1714031847f08160e7a0f8c401050d06061a98180829f07c4217406f80de1b04352826080df1b8433b93c90d62053cb0886c3018232dc25496110d861aec370848f06aa05141849499260e522c0378491063647cc90f82eb0956111c2c98f010351053e23b87772a4d048e17e84fc819707ec126834d0672080409180cb029d079e35286df044907060f381c10d4a089613086a683cf10e4ac385d88383377439c8717220244a44fa86908037095425081e7003607042e886eb044a12c41388583067654dc19484e884e3079c00d889884ab079c00d81c10ba202a44b784b1067617449fc93b30969079e34281c10ba20d0c0f395270961079e0f3865f0382174402f868508d21e0487d94b901b6158c2ed8139226618e43b8868d0036152425b91bd087a) (ReplayFast.packedGroup 6 0x270c35d83fb20a50fbe4e183ef086a1c3457b4435889218f21f7c9c305660fbc56544178e9e18f20a6c9c32c1e534c57b8ad9029a2bea1f7c63d282e54a458241f78f0220c48d6867c830746b42b8417d851645da0a3c3ef12a64372099c309002b02640c18417002a04cc22484348267105c00a8041014201ac04c817d03120c0421b8132802b060c0c48099082e10fc0a38015087a07da21fc54325ea14bc22b8581255a196c031443d872a505c298915b155e34e41b68ebe83ef051c00a818903061a1c0fb8ae71576270c58283f1856a563a0a3c09902fa4b440a3844b24510f762f3940683ef07dc232421ba00a086c7c5406387e23fe480083b91fdd00561ee8417002a05f40c48063255a4a3409943dd882e0054956809902fa062403183dd02660fc4020843788921f241cf4063860200560318417034e02640be818903060bcc2508565085e11241ca83a5280e44b432d8015086a11ac21b8b2b17a6280c19b80c31d9110de070885304c110d602081fa884f0f34211c2bd1fed018e20b81a7225a018a1f8c3f1078e0f3c7f543f19fee0f0c7f64063882e0fc49568063082e05f40c482f308461a343e492e506020f7419b83f8884705f40c4813306010fc620b809902fa062422483a5085e501c32d86590846135c007806b205a1dec1f8827716a5108e179842280c7105c0d3809902fa06240c182f3084e44b40318433a80e10be29385e7279e2192031c565072a112425083430cb6013c2788063077e11ac0708c2b2a523022213c301082e0bcc0c4817d255a04cc211c68d0ee1107e06180e1083704146c08712882f112c04c43f98ee2273a0a0c041073a150c0a042d58a520b52031c56500c650221f7c4a509463e821f0d07920fe0ee48424229a0ee0f1c83a4227973628141558b2c828f05f404c856703660d5ca3b92d0813305f40c4818305e60c240a38099003608a4a479117060214bc96b82170bc2242c02c84770c66089ca5685b084530c240a3801b0452174c02c834b23d6111c2d843dd8e863e221e8c1090d4d08a60a382f3061208a40c183dd068a006c15a84150e9a1e0c31e871713ea0f442ec43dd80360ad4184818305e60d0c3d084150f021e0c87d8717252a27d4266867d07a352c41bec90b060108a600d852103fa15443eb87e683fb14840f5d48f03d5051e1f7948f03fa154418485210036062425f87e7225a03840a38f1e83fb0c2400d83ef291e05f40c4818305e601e419b844d225a0f4415a837d0f021e1c87d87150eae08a40e481fd070a563c21c810b0c6a4fba0fec1c906864a54a9381cb09ca15c42b1827b03f90f462e9805901c23c7c79083f907a20f842dc83dd0d950fbe184830103120f341f78521066e1a3c800928d001d0fbe179890a87c31ee41e8c49b08ae4a8466443c1878217f21c7c3c1071d00761e8801c87a70f4c00e43cf879e0072040c08100390e261c4801c87ab13b400e43cd89d600721e5c3cd00390f261e5801c878f0f2400e43c5878e00721e1c3c500390ee61e1801c876b0f5400e43378bf60072178c33705e103a61aa80e880430084505419b83fe066a1c1c15b07050ade18d82b6875b0d4c3fe43a78b761e521d1c0130c35018e2a18565006e115c88185ef092e461c0038062871b13dc00e43878a9a0c04a2d8136866f1db47cd84af21a904ce0998890862743348608f9909ae129c18080a3026d0c161268339069e0cda178cf97217a129c864419f833e1502174c2e907de2ac2174c0df01c22c8216bc5650f1101fe03f801c82df03040618b5682d70acc5f2416982d22c4c1598b2882d30ac415a8b6482b3019c8db815882c306542eb828682bf05840af816882cb06340b5416182de31e40b081651c71059e260801c82c74ab42f2415f82be059c0b18e3a857f00742118ff4857b0e9c00e41f586a6546a02ec1f5023e1f640ce8735105e1cbc3ba80d500ba44a4111c1730ae907d60fa8222849f1b7ca9b42238fb203549dd41f581aa1f6408f83070aa613d42c6817309f907a60b9867709f9070608f87d901aa056c2d541738dbe3b4206ec0d50fb21b7c75f87b101970ac42ba407b869a047c0ad807b00ca06843958c690f6e10fc0e0409380de1a9a03dd60f06720d3408f815b00f61edcaaf93c909fa01f417382ab0d4e032c985407b81ba583c9e486a709ca01ec223801c80f70bfc08f930907721c82032c1970672047c0d0872f0e4a01ec30b86230c5a18a40b980650ade033c17f8093003a088c0bb830500f207a418381f4844713742778137076a56920b9c07b0c5a047c0d0872f0e4a04e40ab813709de05ca032c07b0c5a185c19c806500fa557c0f4c4f5057e53cc27e4065849e01ec316811f03421cbc39280dd069a0bfc0bb84dd023e056c27784f900ca04da03dc11f03421cbc39280dd032e0ce41a6815b00f60bfc0f481390446093c0bb84dd09de13e40328751130e04da032c569011a54c4a3b80f301a204b403880651c3a5024061864083d3047c0b894fd0e4501ee351807f00fa01ec0d38259023e056c3e384f5018627d4398872f0f5e1dd43e082bf05ae0b6415e81e91a1246fc25f41e9823e249c0f4848d0e3214fa15fc6770cf213f44c384fa81bb065c19c834d02b609343e2856f0f8e0374111cb1f04ea088c19b40dd849a18a406e80eb112d))))) (q (q (q (ReplayFast.packedGroup 6 0x584409b8ccf0a69016e15880350a26144426e8db1188613f433b82da806b0224283805b006a5844075830918861ca40509053012102862ba82a705621a9c039843928ca13f2048d55b0ac1022601a83090112003c01a80a70d1e1532044c05b006a1454b0893070676588404487c90b264b940ec87b5012206140bf928b0be21a5c22c930103f2257c1cc80a08123076403092370fe210a44768552811300d4983831d0636029c04481ed193211cc0bf864e811300d402d80a70d1a584407587e528a2079a02dc03523d20c2401a4039846600e2022c0b1064d00e611c888c806b016c284850f007200d41858045048e0924662937100c30e84044404580b600d401c80eb008a15fc07a956a808b180c18581ed047e01140ef86512ae10116022806080b7016c01c803500be0c2c04840d3808e4da2068cf1d07963c82048c1d11c9a103407f8f190fe23f641e283d31fb60f947ef40899c9e39541e18e5080b700e401a82c300be0c2c0f6949f081a08fc30195388073016c284850f007200d426e80eb011202440408e5681230224180809101a2505c4b087ce8123258459640898122022406986791659034ea0b80d185661cb458b4089812219e415882b5282e2da202dc039006a0c5c02d85070602034404482b50cee14142d9408980be0222068c05f1cae0204044c90b0a41016e02f8039006a016c72b8fe50102061cac584fa80b70ec415a867909f500e601c821f062e0934044868700b60472044c039043e0c5c126867109ba141c24280890602017c10f831712121a3c40d810881131b9402dc33d0d8a539a01cc5090a1e00d402d8b5306a600e2030d5ab01f500e6180948d0d0e4f2c92286dd00721b1c224865d01aa1ecc47688a708cd00e636e85450d6a034c8b284f101aa022407d866500720b042bb80b3033d016e28794170d0d00d6030850f006a03ac02d8687012203448968f2481a303f476684490749024612e82b52459016e030803500b6505c5a9405b80c2151435a85090a1e00d40c4817f01d6016c8ad94d1225a05241a980a10aee1124004800b013a1504a2784610cda0baa030c035031203ac10f8317049a01841b88317043e024415a8551120213f2048c05f0a4216cc33b833706a63f947ef846f0f4a4912030c035062e087c02f818b00b70cf41a9846e806b034401a805f030100d6283805f0316017c25081ff031205fc0c2815b1f023d4c087805b01221a5426286931fb60184044813f1fc21c6c38f91970ea649a47dc822d1f4e00d43fc4091812e024440082ed058608b419e862d0eaa09d20c5c189055106060c481851ea605fc7c080d1060206041778fdb057a062c7ef823b1f4e0b4496d8fe483170f0c7ec91d31fca0b447d39199198244c433b84e48303003c25792ad01a2062402f8fda81a3025c048818902fe06142878509060206042bd857f0aee062c22484f1037e07f4068914d04763d5c7ed82cb1f51034676880d12ad202c47ff8cc5077a19bc3ee41bf89e20f0c0df80fd04063b247c48d2301a255a425780b1098e003a101d2dd0476195c1018fe11f720ea47d342039f6a0b2c7ae83a91e9d06fe1e18f131e323c8411d82cb1e29062e04881810aee15ec28483010a1e025c0bf818b0afe06fc0fec0fd1e5106fe2bf84dd08da10ac768418b89e20efc68b8f1b1f0603f476180d12ad202c42a08763289e21d20c0c0eb02fe062428480f5030220040df8c9881d74ffc0754129844e0ab415a8b2281db394c0808ec681d703ac0769611043e017c09482ad064658442f0863309421ddc110830b0d1e1e4400792b900b218fc7f1412983d611da076c0eb05860d4463480ed054e024a076c0eb058632dc2fc86c307da15d2075d3ff01d500be02f8109042644a433b9587105220b48fc85b10dee1ccc08c82410c5e068c19b80bb0d6609dc26e9383005d03ae072818b028a522c07680eb03fa080c094808b026606320fec145031615e4b0894d306120eb4a4c85350252164c24887290435062e2bc84dd028a0394a4580ed01d6062c28881fd04065844a6983ad0a6a1ca434387c905b63f940ec82151f61080e18b81990c5a080c01841fd8316144488b852f01ca05140c3830925ae0c5c0cc82170b2a011413d418b81ca522c07580ed222e149429781450af20d5c28a8405011604ac10b818b03120c2418081fd056a020402c82bd1ca1062e0c58e5f0076010424e83d7062e534c2c983ac87af1d2c13d859305d50e861d08fef078a3fe21d0c3cb07a63faa193c4250821058616f816083ef001c1d040bd817a0be400d835900be0f5c25581f7064d0f5e35d801907e213d205ec2f90d220d6400d833d00ee55143c0878321f620c438b83af0a92523c2ec8ddd221212ac31c80bc85f30be45bd95450f060f5c88093ed17010f5e2b683d7050e1e04418942f16fa1594284839487af1e3c5bd42f993c615b42a183d70dba0be421a828712ca2df42b285030896015c03f86ab1d3510d62b6835919562b1c234840188021e021ebc3452a4e2e02189c3d70f05051e0a3831282eb13bc0ba4417a37a15c21fdc13b01e50fbe040807f0aad0a8e27e82fb054505361f78ae7029a105c565414d829a270c21a82a707de2b9c31e86e30d0e0fec84a414d87de0534573443587de2b9c31e8ad9069e10d4a2c8b04886b) (ReplayFast.packedGroup 6 0x45e326865304ee08dc83940dd8fbe16c2034c44701360a1c01980210896006c06e8117040e194cab894772b0a01a208bc15700ee030c75f40dd81f6006a04dc0dd013600cc6d8830b028a5614a3b813481bb112c00d809b0066181401084471b6254c41858301048e1ddc0f080dd2a820d82019c44b004200cc7eb86532ae103762d88059052211da034c287025a54ea019c4410035008601984470896006c00f828701ba045c1a98121062e0084138824d229e45dca6295ab00d20c3c20641218896111c01980dd022e006cab880d50fb2079208bc01b003e0a1c3b780ef8eee55642f540dd8036007c14380dd020201ec00d801f050e03543ec811f033a1cac41880ef08621b7c12f809281df0a1c18382ff1de1037600d80dd1886007c143807b0f620ac403e85730ae2107c2b640dd8036007c1438065023e1f64015819d0e621c5406e831d06764f9407780db0965037600d828700ca10c406e93e682030c1c0f681f481df154c27e84f523e612fa067c4fd0aa215641304033819e194c328864d0c72111c22581010c8a190c00d801f09e200cc06a87d91e1a10c400d87d901aa007c143811f033a3adc39581311062017407784e50abe1a6436a4101819e194c223844b0036007c143807b01aa1f6417f8ef127920c1c0b982a280670ce458f8c65049a00cc62c40cf8ca61934223844b0c72006c00f8287022e1dbc3bb80cf055a040424741178c86191400d801f050e048402f8639022e0dec2d94121843a04c408f8f62822f1aec08b805907fe006401085d301c243e208bc2b3056a13cc25f80190ae1040617b84f281d709dc14581cf025a1a2cac281ae819f01641ec93f4818b0d4c126938e806300845578317018a0acc15a834300622c52062c021155e0c5c06282b1069600c459540c580422abc18b834b16ce00c68f5810080430314018807d00420bec0a44031822e008406780eb024200c4aad8b3280631514018833d2a0a1cc43d78129056e1b42094c24d2af604a2090c0eb018a045c0108b0f024251c4397872509f20e0c0bb844b00fd04a65948617038e2caa075c0c50f1e0082062c11701d6031208bc0eb022e155c15a85c8822f008423180eb04e20c3c39b402181d6045c15a80210b9209c403e81288043045c15a80eb004204ac9e48a84825703ac06280cf027209342b381170896055409581570b4904ae03e830101d6029409541398042045c15882b501d64f2452f4021822e0ac415a80eb0042297c03e838302530c3c0944021822e0ad40759417151601f417d802113ea1072010ca8b023e159c1aa87310e5e1c543928171027206dc06d844900420412094c11f0715045e0758117025205a45998a51282e2c3c1c1844b023e01fc02b939b042105a609480eb056605a452683450706112c08f807f00ae1c9a0b4c1170252505c0758a5b027f523c1624129822e033c18b84fb09fa09341b8411781d64f24a948a50820311240b440cf81d6045c08082c502020ad43888b53282e0ab459380eb022e033c9dc81288203040419140cf82ae54c42b383550a86140ca04803708ae01c42f78693019e2c7c1fd410182ea2c7409f810123da068a09fc7110ace0d54882817501b604fc59480c3083505d638880eb022e159c1aa82ab00fa04fc5cb80c313ea1cc439787150e4a0604180810501b606dc09c8174830354c406d8104829313e44e8413f88921c42095c3d5061e0e0c740857f1d09045eae28a51055629ba087c3e501ff194414d40b9871a02e207bce4f07723a5205cc1171d11025e1e78e4e8123024479c8f3d07863d02048c0911e6e0f3c79f409187720f1c79d40739d363a7c1e38e9480df01bc039801d07920ed479b91931e7501ce79c83d3078a3d048c98f3c80df4d943f88587230e01bc7a083cb1e7901be1e483b51e7d016e02d8f051dfe0ee477b405b80b63bd41e18efc80b70f1c1e78ef280570a3c2aa82b10d85007e00f802b000a310c0499465000a007c621802b2c22016c158950109f9016e37a82610ae900ae002961101d615cc36082b10aa20c3403995010871007e002961101d609fc3f282a7082e1ce415380052c221c5c88089f50ada583c8948574800b00d4075801f05861c440158119000a049c31984770ba64434185812b0f46065418080971b121ce438b89f5017216c2002c02b023203ac00f8711058600d415680050d82049c305910d061604ac3d1818f032a0c0409c80971ae21ce438b89f501721dba015c0eb003e00ac156805b00de0f4202dc01f0e220c2c0758035221a0b0c0158005067a18b402f91c31e3203f40ee402b8e8a174a00fc09100be00d409580f7221a0c2c0f692fb00b61f8c315801f01fe0c7412992cf005608c41b4946e81ff194c239401f86e6007c18e867f0d02032423940f7812209fc0758317049a0dc41e880f7056a24042a840f7862e02441268371005f00bc290409180be03ac04885d30c6653bca8283110e5643ec6e080588123024415a872d09f502461598035221a4c340cc805b0e5a158202dc24d0dfa0cf431680f6806b00d428985110a16016c180809101120ad42f08db109f5024604482ad0bc2182a044c5e10c65016e01a850b0a22144cb08805b0bf2022415380908113310c049405b811200d428996110a22016c048c5e10ac1022601a85130a16)) (q (ReplayFast.packedGroup 6 0xbc3e3801b023e014cb0780771f4a02149f8872f0eea510a029c02f003600b402e87d901aa07a462393c9044500b6017801b00ca48c49df802d2b421374143805d0fb2089408f8c4f03d100ce017801b00ca185c01980532892016404d833b0a92583c36f86cd050e19c402e409b80ee3e94042809b0242155a04dc11f0dd10216010859c80ef06dc9e480ab0ae90166017830926ed014e017801b04b2584403b4033805e006c019808500b201ec00d8033010a016402987d927921c12042c02f0cb24f62029c033005e0c1c0298059023e067439a882f010a44a42ba833b049d0216017801b00660c1c029807780f60166143862f0de5014e017801b06aa0514b08801f035e036c02c882d225225a42ba4033805e0c1c30b801b06aa03040198053028a007c0d780db00b21d7c13681c929323afc14f81ed26c1016639986fb033a482c0814053803600bc06084550f8a1ac431f80e280670bfc01786170036030401987310eba09a408f815b04b20c1ca91802f0f8a05cc0494033823e0842017c02f02b60d54a47830112ca13bc02c8019080a146c211402f80ee172400d801f0066014c2d99129010a208c41880bd235a11dc072802e8067006c019801b0b6227d439887150186007c072801902161482029c0650efe0c042a4805f0136014c2b580bf085a19c423b871d088e0f32029c01b018234ec029847680ef01dc09888a7291e167a03bc05f00360d14615948f00ed04c602f80650efe0df208bc83106924ac48d686d70d1e17ca074c1f301d1042e040810a80cb04c403286bb291e045a098c355290e01940a286bb0112526424886870e52006c09b801f21023e4425281bf00321452032c01b011204c403285752c2201ec2ce4065811225a4b07828700ca0702098c0c101120d54a478c690bbe192c2ff4089833204c40448322833307ac098c1990036017c098801f039618cc2e983b1038e049ca8285210e561cbc3b390fb0eea15ac6ee82d908ee072413d41cb868a0d6c3c0878321f61c5c0e592952a0a13320e5d505029904c612a81311ea60c3c3cc81c78c66174ca8285630e5643ec1ae91fb08ed06fe00f87290905067e07b90b5033e3a6a08bc7290a2e045c3a8824b0a4506ee00d80f5003e054c799411d8e521a1c08e801f1fa506de2ab81cb0de5060666893b703b2075c1f48180835b006c05283ef1c99060673a8e77078639ea0bdc3c9078e0ee47258fcd19923f1a0b5c16b02f504ae0d6812b03020f1c85341ada15a433c1e190be83531064132818e834b41ec84183b92119068e8569047217e3d0c63a90608343015c2e140f781ee0f2400e90a8833f0f1486241958afa0e020c7c2f916c901462c3858b00a1062e3ca84810b0e05c40089186830f1a3ca0a88370d59061672d8ff5078a3ffa0c0c12b216d05d6181820e82e316241cb841082db394c1e38e50812f395404b8e5282d33fd4804801d1cb505262928527241e134205ec0bd09c904e61e68135866e1aca073c34701ce18fc8d6883910761d9439f8293286606b2095c3cf0772431a094d55f0aad0476343825502621ca47af41178d0e09540988f7a82130a1c2248109022e04742ce41218de60a1c0ff81cb2b423e94158801a823b1bcc22a8677228646b4358801b01821afc414882b0eea1d7416987c50aad045eb07828682130a1c084859d0a9624aa084c59f08aa0424143826f07da1ac2084c01b19261c02083c34f049a0ce490b884f298a56ac89b822b04e503e61f0822907860f3c83e40eb86324a3a071c34901c61f4c3ac826881b3006422640d38616032e02f8fc4817b563c02c409b92160162010c4fd00f6032a00cc44b088e008400c809b050e006c03d87db0035026e00c844b2c22008400d84470fb501a63948442803300640108447089601a404d82f301a60d8c225844700420064034809b01f202f433e80d305e6006c3c087830f0e43ec38b8715252a0ebc2ec851106ae03ac08380db01b201da075c717075e02ec3ec85950d220684af795810ce20b2420740bd89ea034c07587ad017903e6225844700420064034809b01a6006c17992de81a7006c29085b100b203bc06180eb21da093406d80e10ba60d5c14b82df035d026e225801b088e026c06980c30b61034e225844701361eb405e844b0036030c04dc0690896006400d8447013603bc06984f5034a154a077c56b034a16c2069c44b088e006c04d82f50fc5026e22580190042111c04d80d301d7006c07583d921d903ae00d80eb0e2a041c3bb84150f061c5c4fa867d01c612aa075c7310f0e27d419f84aa81a7112c010801b21da112c223825901a6037605e85b081a7112c00d89f50e6a20bc12680db00320d4c8bb8653023a44a4084409b8a420d140dd4069889600640108447050e09c47e2830f00330084225801b088e1f6c35180188067037423b40198032111c04d82870066096430281ff0042112c00d81a91fae3f347a886530cb209547e88fcf08c6173c2d183c10fee1ffc8b18c6b01de111cab48021049a0d5c636889d01a600941c78fc68033111c04d8033004201a47eb865901d6165400c4069888e026c14386050042112c03483f307fa03e432981171ede05b484640f983fe03e432c8277046e017c09040f9a1223dbc846909301f241ea090cf6b20de41b483580f920e1) (q (ReplayFast.packedGroup 6 0x1dc8c386950d3d01de284818d0aca219409185370cc2044a01bc5090296064c18480a305e60634133856527fe005401b96190f36166c3468695230e1124008804f186e0214a68819b00ed02be29b811280cb01943dd801b003e3f5a032c14b00ca02bc284940707ba0c540c981490d2a56e48c3406582960194057d51d011102ae85890c10786434a051c2e124c5026e0f681ba811b0c2c09940858dda0e7c0b8848080ef0fe44da401580ee00543b080850d0d005603b85090aca0054027814b011a1a1c2a18457006e5024349869505720f6c9128c63279e45f48c386532b5e16242248267002230dc14d841104ee15045a98c3529a231bc62489ca811b01dc36e801480ef052c00d801f0136141c046805f1f8a01dc0c684930155023604d8309069a141c00a814b0dbe028c0a8917d03221a7408c808c8147141c0a580a309ad026e00a86870dbe022203bc30b013100560a5807701360c2418580150112141c0c6849302d102ae7e58e4b003a3f1a04dc09b00ee02244b48686813701dc0a58507013645f426b94090d261a54292801b003e028c1a0833b0195026e03b814b0ef20bb434986950a0e026ca0485250682028e28386930036007c91194f901f1026e0a5850702a2064a046c67129f256bc1228e5d082501de3dd809b0d0d016603b805700b101de00d86e300e6178ca478077004e0354063896d0151016600d8073225220a441587750eba02344dc86ff00b1023600d834d06920a24140802680b3006c3718073011a186402c8026811b006c4da82fd0cee0d34140802706da10ec271825b04d501ce0518a0100e61cb450d4073803601cc4df80a3011a2802051c073004626fa039d48f015201cc143801b0146280461986891441028e00d80a306b204fa051d3ff050d01de4a39634804f01dc4ef80270e5a279a039d3ff0035009e049801b0dba01cc05480a31342006c22b850913da009c4db844b0d9d028e049801b01461b744f640a380ee277c1a28303003601cc054912506be0c4c4f3409380e602a400d80930f76279a049c0932ab627b2049c07713be01cc054809313ce028c3c789a08147006c04dc545280d024e3dd801a811b1004aa24077811a27b403b833b28ae006a046c0730152023400d948f136e0d2c2b19129104620c436b868d00ee4f244d0850902960c243cf8654811b006c039842101510216281856502960c24b0c9251032617bc1f3407786a2015c4db4073827a006c03989a100ee27b44b793ff136d01de03989a10ec2006a039c2ff09de01cc00d807713da30cc06689b680ef01cc17f875a80e7006c3388677014627b2032c5090865017606180c116f1015e011805701c2037c00c80330892014c143807f0dc6069c02e8bad023e030c4fa84e10e6a20bc032941722521142032c85f05620ba4a9b833b0da5017601986e30046015c06d80190892014c0d3805928ca035405285a680b3165c6324057806611240298287297211c439c40238046015c01984490e1d015e01986e328160064019844900a60a1c03980650106015c02e805880e700cc0ff8339058e01ca02ec4490032171a02bc053003201dc02e80a503fe01ca011c0530066006405d8023014a07fc02b83390dc617048f440238176008c02ec07700ba01ca03bc33900661b8c0d392f7226e193408340738066112437187bf00cb274c4ea89cd0b6e080202ec019006611240298287010601663718e5a80470064019844900a60a1c01180578066112402b86ff13a5015e37f94a880a73254019c01b0066036402b84df2c1e098402940578696006c06c960f0066014ca208739037a0982029d611003e13942ba80e10182127a019c0d92c1e158c00d801900661ce440c91fb01265104272944128ca115425f87c700c900ce06c960f00360064019859d09ca01fca20805705fe1cec392811f02ed00ce880803306560d2c02940338696036438b803300ba44040d3960f0ac6006c00c805900e6547c329810102a6024c639828321f101ce37782bb2202006c02c8307069a519404980e7051a15c202ec01b00320fbc03f946504a1014e00d8019063a014c040807f0251014e18e80d92c1e158c00d81a70032014c02c95370ca604040a98093035631cc39f82a71076060a02cc563003602943e3805900ba03846e0873d0e761c5437b810500e6154c13186bc80e70ac4379806580ae19dc09a405d8ae20ac425f4059834e31cc0c087eb1f49014e18e833306620364b0785630036069c1828153012631cc155955f0a9e12fa019c62f0672466c13c402f877e0b3a00bd17d002d00b60398e9b235203da011c08305f6047c9f8872f0e4a015c0bb4017a332048a000c02f002e1f1406c802f005a005c183801b00ca583c04980010212006408f81db00fe008c17f81768047045c39040018a8e0d5422b81572a620234a3b812d29621ef4011832f0d6e1ae400082eb0c3e1e32011d53102ae15a41aa81970a8204ec20580e900461a4c30f860c805b00bc1aa81450036007c65b8017060e31a4aaf8fc5014e102432d87c9244a086200bc02f0036019400b9611003e0c2406c8fc5014e56847d2865b021a02ba00bc033005e006c0328197005a01ec4c38b1f02120a1c2ce84570ad2151c00b81b50a8212b4358402d803600b402986f30aae06dc1f14053805a) (ReplayFast.packedGroup 6 0x17c0a8803700563b447fa901908323f5c01a807282a3195c15f40c7806e0db406340b180d201ec01b8025011200ac0c4805f01aa55a4aa680b108ea0e04230944f0cca054432886a082a305440c48089004a017c01b8069074a035423a954d01620e04ab4807b289e05fc015865d046a0bb20a8c089004a017c01b806901aa11d4aa680b1070255a403d84610cca513c01581890cae1a82074c4590cc603a20a6c67b1cc1052e0ae83cb0ed105266908d1507860f4c68c83eb1861042611a82af0535033e7228e9d05c63a0a03bc07b00fa01dc08480cf001e082403f80810d1e295a067c0cf00f601dc052807d251a335c030410980f601dc052802b1cb5033e0158093806e05241a6807723320224245814900f601f408484790912029403280cf06de035418f8381024623b4049807f246505260a4801b011234d4647414980f607c2005c037004a0224034807b07360e742c585890012002c20884610701016602c89c8828f009404485410276256c2c5839a828b0094044839d073600242c5858912b6050e208838081bf0a14045814301c2002400391870e0e161c1cd847f01bd050e0c586ec828301a403d80b72312161c0fb413fa3120edc00995dc826f0fdc1df412382463142010c13700420e1a09ec13d1d260f1c74e413d87920ed48644121aa563ae4a95836b05d902160428120827701940448479070104e67e4817b1f9504d686590bb0772436208ac17f097a04540774133873a049a098cf1d07863c82042c13107920212098ce77078e39ea04bc08b00ca115c1c0401d812e00741e983b51fd904a629d85390251049e7ff812707860f2c746412988f64392093ce9f078a42e2092c45b0a31048e004860e8243421473c83cb20f9047e74c90d50796430a00ec01d012d04761bf8164803b400400e8fee823305b41da83cb1fed045e1d58277031d044e04580650d55032678d8f1f079e3c8202ac05501921fea086cf410f3a3cf2085c10b07720f3c7bc410b9eea0f1c7b9410791da009a000cc9500010416217800082070de40004101828e000207bc141000103be0ac800081d31c2400040e785aa0002072c52d0001038e16b800081c307ec00040df845e000206ec7cb0001036e37f800081b3178c00040d388da0002067c281000103361fa800081970e540004087810e0002063c7b300010306b1a8000817f31f400040bd99a6000205bd4e9000102be66680008143505c000409ba072000204cc7bb000102369ff80008117159400040898aee000203ec503000101ee287800080ef143400040698a120002032c5430001017e28980008087159c000403d8dc6000201bc449000100ce2c08000805715fc00040258af60002010c5450001007e0008533066a14f429c852b0036160400c81948037591400040058806048a000c01b000200140108025061a007cb0887db088e00540158cc11f8e058c7e483c50786392c11d8fcc805700140108025061a007c7e296110fb6583c7d2802b0ae610e41669052805700cc0024025800a008400f96110fb6583c03495a11f4a0c240324021800a01dc03d8037004a01dc002802b29a6008406782b10ae61bd4130403780ee001401b8c4300f60c1c9e480a0806f001403b807b00ee00143ed87d12c1e4f242ba402580ee047c3e882e700fa154a002c005000201dc08f805f061e009401e8043006e03ec96386fd003201fc0a98e2a806f001401280770002047c02f830f006e00f2021c00500ee047c02f830f004a00f41d18019252100f600c807f1c6e08f4b16809f1eb63d44789806b01fa3d5c75783c30b8e10ac7aa402580320224231800500ee017c187803d004a001c0ff811f00fe38dc11b823d269601047a68f5b1ea23abc7aa85a90faa4eba01ec02503fe010c01e804b0092006403f8e1f1c9e391c06180c10b6a0e4429f405f800a01dc08f805f1ea6022c01e8e4d003201fa045c00500be01dc08f8f530746006403f8978810b0ed483f4005810a00140694085800a017c045808500020d9a042c08b010a001402f8089068a4a7c1ad8549017e1e1433886f70032005409c83008117021429085bf011200042e982610b66152405f8671003200042e9834b002a0cdc2f483cd030d021604480850132022c290839301de568472384470101022e002805f068a0d6c3c1871713ea022c0dc80dd0602111c00a408b800a021402f834506b61e0c38b80990112084408c81250fda0c02042c005010a000402f80890fc656847d3838506860d6c3c090fb252a1fa2042c00501120e4c07795a11f4900a60f6802902f101de03b80010e0101de03b859d0b42098203bc563050e583c02f85c92a8a078c3c086b1088e0d7418781ac80cb02dc7e24037a3be04b200ac065006e01dc00a801b0cb6007c7258fcd076a3f2a00ac077006e019400a84dd0a0e0004044801b0cb61b7c02b801f0e52053421c8e7d211e049c1e9814280ef00dc03280770a0e022400d86df023901de0a5808d02a200dc03280150d36135c34a807708ae50242928499092a23dc046844d072e194c02a825726a2022c19583252c4501de0328037000202340448015029632f436f928b0e52026ca2e403780ca013c0a585650a1215f401b808d02a232f4a048865007a02ba01bc0650afa142402780150296063432d80372b72)))) (q (q (ReplayFast.packedGroup 6 0x1da007d5ab001200340058001006e0a1c00c800f0112009400a851906fe1f2403b820d06a6053c04e8669070100560128089000200dc14380190976132416e820d070210448d8861306a60b84150400fab56000c006800b000200dc1438019001e00540af82e5099e008607f8004802b56ac0038003001a002c171801900be132c002865101460a6a007c00d000200dc08e4003801a00dc00c800f0c2e48440e2800300120084307813a801f000400c8037001a0a1c007801500460e741cf806500ee1624013808b01c2013c056812c804f0c0414283d502324002011c00d0002003c00a8019006e0a1c003804b008e0084015802500ee4d141cd83b30b0e461c01181450296396a011c32d23de34b2010d5ab0096002c0008037050e00640b285d706fe0b7c17183750116039407180330a56037a00ac0370032000432d91a9074e4b9c04980990239003e00c803723320034007936525ce09dc47695ab01f6009a007c00b0032003401b919903da090a006c001006e0064006804100a60e7c0288300801b003c006802b0016000400c82af07760afa007c00100320294005865102110036005800100320abc1dd8037001a0104029839f013e0c042e287c900ce0404007869905e10036005800100320abc05283bb006e0a1c04880f9001a0c041ea8015013e07bc03388b3018a54aca61823700b603f401a40158032000401b8287001a0c041ea800b014a0abc1dd80f9012200ec01f805b01fa00d43269438801b002c0008019014a0abc1dd80f9012200349a5805b01fa07b437e80271166098c095400d8032000401880a5077600dc0f7806711660a6c075810509ae190c3298121001a023c343802e801700dc0058073002a008c01089ef06ca280a010c001006e24ec1434015801600544dd8001006e27044dc8175050d005601b800b00b200dc03989c1080e0284057836d06ee579a005c019000200dc143807f0016008400a80450056396c0058001006e00640108015008a00ac2e38ed1001600640108015008a00ac07e8fd6808b00640008037050e01fc72985c71d8e03f409c40158032000401b82870016008403f80151ca6171c76380fd1f95008600081a0802b000400c8037050e01fc0158e5b003600dc00c80010b8e16bc956806b29a20024010400b81ea000401b828700320054005807f193a326c71580df0b5e4ab4035879d00120324010c707017d002e00a80f5006e00640008c9d1936037c78d80211d4230dc2e3919500160f4c79040218032326c01b8c9d01be3c6c03984191e4619647944015808a0054010803700ae0db405080588043005401080f5000200dc00c8f1d00ba02a415e88a71405017678e80531c5603441e491a900fa3c7a029c3bf006301f40894015808a02ec0108001006e0a1c00c807f002a0294020839f04fa0db402e803106964bf2022c02101ea014c0008037050e006403d8ea1186e0f7ca7b93170b12011409d809700de02a41ea8e2e80f700dc00c80010b8e3a82029c0f5000200dc143801900fe3a842e38e2a8043008407a8037003200047508f1d1e36171c1e28e2a804303d401b805301ea006400a802102623c6a029c07300323c6c20c81310cae3c8a018c03700620db403980230de21c0c152836513c900860008019014a00dc2e380f50cae196c11d827700423ab4018c03706da030c0b7805702d5008613b80371d4a3cb47988fa506da015c0d440158032000401b828700fe03d4715400b984e30a401b801901be461c8c491951c5a16447188045079e02fc71740018032002c00a80530cae00840298657006e00048cc936500620f3401a403180a600dc00092e7001246a4043800701e24d9466483cd1d51000600a80532c1a00dc09c808d000202040298657006e00c403d83a5265a09da046c081079a0054029960d0cae196c01b8073033e42d409a83a50b0902061e6801500a6583432b865b006e07fc0408073011a09fc0cf90b5026a069411d838904164122046c081079a0054029960d0cb6067c01b810300a6194432b823b046a00d406a95ad0142321404d8f2f13fa26e448089ee806b09dc01a4081820607fc1e6801500a658343288657006e01ec11d8235011a035408b80c30f2e3bac7838f0901023b92046c05300f608d411d81ff079a0054b0686510cae196c2fb803704b209dcad681a50346023406990c5209231d4832408d9e8a043479580818c120af4408407b802a014cb06865b033d01a606a824d03aa191a029c069002a014c9fb8037050a4ab434783cd21aa42cc1e98e9880d30054034405380c600dc00a805300820e7c2e287c90d3d014e046801500a601a6000830080a70f3402982bd023242f2029c069079a02040298037000a0054058807a80a700dc55c8b4100a602dc595408181020cdc74b40b793ea479ca174069802a02a4034807b8d1e04f408f4069816e0054054803700f61a3400291990f921e541cd80e90d2e17c40348e6318aa0f1c25283c9019d02de00a8005006e02c68cc87c90f2a0c2c8f2819080f70054054842713a901a6102814c80bf022c26992cb09a9005600c8014806b0eac013400b80be01ec034800b016e05048c4960d027e164400881490112009401b8142801700ac01a805f1a6a002a01ac02b00be0614058806907d601ec01b81370056) (ReplayFast.packedGroup 5 0x47bc08580aa801b38ec70e838d0f25002e03982872c5a0e7470e80b90f25001e0018351007a0dbc190831d00864d9c01b80bd0182029c0008019000e19449aa82df28c203cc3de9477016a4b9c0b38009800603040cb801900020094261851901b601da003c00306a200f41b78321063a00dc06c80bd0182006400080071d62002403080db014900260018351007a0dbc19080bd0182065c01b8019028e048c313865c800f03540218197050e00cc073852700ca0374004800706520e340768e7880131ef407b815500c5001e7138e25184a0f1c1e78e2301be3882001c00b00060d3c02b803d000200dc14380192816534c9f380d506da031c02c831d00fe0a741578e288007001c001800d0012001432d801900060034003819f0013001c001800d0016006400e801922fa043a003c00f003602240038009002a11f48a88010802b002400080250112006c0078003001a002c01b80190a320734333812f2b56012400a80610ca2195c01740158002006428c802b003634d405f40098002001c0078003001a002c01b8019231600440e6801500c21c1c0049608802b194432b829b0d0600ba008c02b00060034005801900ee005403086512871001e015800f001600640008013000e004409780158132172a008c02b0006003400c8184801f000c006800b000200dc1438019002a00ac0448025004600c41068381001e00448d8818522fa01c414d400f802a02240118019004a00340008037050e00c410683810016462c007917d19ae4b0c89d400f802a02240118019004a00340008037050e00c4106838123160b74010800f0006002c03086510cae0a6c9ae802e8063008c00a80250112003c001800d001600dc00c8eb100c2194432b806d207e0e048c5829b26ba4b84017c0fb02fa041a011c001002a000c006800b0032008c28c845d23ea002c29b8015003614ec0008019001a000c0118519017e12ec22e80610cae00bc01b8287061e0b72017c1c3005d008e29b80250036006403b84590046018432b8601005f180c02a402788be0492011c53b0a6e12e42e54021801e000c006800b006e006490680d50ef601843288657007201a200ac00b001a000c00a8021006e01b401180f101660d4c0b0829880470054005800d0006008401b81610535008600c86510c8a01d40024015801a00dc0b2400f801a00dc00781650002003cad58007000600340058037050e175c16f80190ef60082007d5ab000e00240058037003202240128015001e12f41a9809d0702046c23a80d4801f003cad5800d0016000401b828705ba000428e830e802b003cad5800b0002006428c837f0a3a)) (q (ReplayFast.packedGroup 4 0x19432b800b005a56b40888117006a030c76340098006010c0cb80370032000400d802500120e04006801103620454758814723ea01dc01086510cae003a010c01900c1004601280030032065c004802b0036001c00080150022008401187bd28ee314401384b9024d009e01080070012005400c8011004651dc62880010f7a00ac46781268047000c0008019004a010c0cb801b0b32130c180804d005100860128003008600640cb80090702004400a8001001a009c015801b0cba00842cc809501ae0a54261812903a5008600c802b0012005432e9395000200940018043032e0e0401b87bd28ee04cc23c81268023000400c8011000500560008019004a000c02181970702006c3288657001e004603b948f0a31003e000800d00861804301800f0c3e185412b86ae801b1174006400f8086065c000859900aa130c006c4590a31002600c8037000600ac004800300170d5404d4009808602d431286270c1e16242c8865d0c0e00241aa8dd080131894309862708e5001e0018043006e006401e80a7017a0d441b7831d0642001c0058009016a18943138dd10c1e16242c894610cba08cc303400b80e60d4401e836f06420c7406c80d52a5e02f40538043032e0004143803301ce149c03280dd0c92002ca3b8155001a029407b823d0d0e) (q (ReplayFast.packedGroup 3 0x600180430196007c00c8001006e0a1c003807f032e001401980e701ba019434386490ce900160018019000200dc143800700fe020c03c803d0cb60014004893b139d0016187800900860d54a4781b3276a0b7c0029199048500261248017048d001e00480370032002c0068007255a0a1400e40078032000401b8287000e003418083d5001600240018043001e019401986590022004c02080628027010cb16809f0362004c0774011800600dc00c8005010a46640088047019900460768034801f0a1c1ea8e53077e018a006d48f0005002e001948f0032000401b8287000e0c041ea960d0012000c021865b0066) (ReplayFast.packedGroup 2 0x18355000600dc04d800b0dce0004001802b000a006402181b31d62007c01b800700f2065c004400b800a00640008003008606cc758809b0056007c01b800700f2065c32e86270013051c093400580320004001804326ce026c01b8651002a189405a85890b22184c07984730c0d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33374 : (runProg 6 (evenMask 217) (s33374,get4 s33374 0) p33374).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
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
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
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
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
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
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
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
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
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
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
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
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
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
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h26 h46 h60 h63 h64 h72 h78 h80 h88 h90 h91 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u29 (R u26 (R u14 Z1506 14) 26) 29)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s33374 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3813,(R (R Z7468 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z990,(R Z4850 u72 72),Z990,Z990⟩,⟨Z1864,Z5774,Z1864,Z1864⟩,⟨(R u120 Z2661 120),Z6664,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z160,Z4062,(R Z7657 u88 88),Z160⟩,⟨Z1149,Z5003,Z1149,Z1149⟩,⟨Z2171,Z6078,Z2171,Z2171⟩,⟨Z2989,Z6832,Z2989,Z2989⟩⟩,⟨⟨Z365,Z4346,Z365,Z365⟩,⟨(R u60 Z1431 60),(R Z5290 u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2264,Z6282,Z2264,Z2264⟩,⟨Z3352,Z7006,Z3352,Z3352⟩⟩,⟨⟨Z601,(R Z4644 u103 103),Z601,Z601⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5479,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2484 u80 80),(R Z6458 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3614,(R (R Z7296 u16 16) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z32 65)⟩,⟨Z1006,(R Z4874 u72 72),Z1006,Z1006⟩,⟨(R (R Z1950 u40 40) u46 46),Z5855,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u120 Z2762 120),Z6721,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z190 u72 72),Z4099,(R Z7732 u64 64),(R Z190 u72 72)⟩,⟨Z1200,(R Z5034 u103 103),Z1200,Z1200⟩,⟨Z2189,Z6118,Z2189,Z2189⟩,⟨(R u60 Z3061 60),(R (R Z6886 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u14 Z472 14),Z4399,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u93 Z1488 93),(R Z5332 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2306 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3432,(R (R Z7076 u16 16) u80 80),Z3432,Z3432⟩⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R Z4736 u72 72),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨Z1762,Z5540,Z1762,Z1762⟩,⟨Z2522,Z6500,Z2522,Z2522⟩,⟨Z3651,Z7395,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3976 u72 72),Z7524,(R u65 Z65 65)⟩,⟨(R Z1037 u88 88),Z4928,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1999 u40 40),Z5988,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2810 u56 56),Z6768,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u14 Z261 14),Z4220,Z7779,(R u14 Z261 14)⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5208,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2221,Z6182,Z2221,Z2221⟩,⟨(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64),(R (R Z6935 u16 16) u80 80),(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64),(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R Z538 u27 27),Z4533,(R Z538 u27 27),(R Z538 u27 27)⟩,⟨(R u29 Z1555 29),(R Z5382 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2328 109),Z6362,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3467,Z7152,Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4776 u72 72) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1818,Z5572,Z1818,Z1818⟩,⟨(R u113 Z2554 113),Z6554,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3710,(R (R Z7421 u16 16) u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4013 u72 72),Z7613,(R u1 Z103 1)⟩,⟨Z1108,Z4956,Z1108,Z1108⟩,⟨Z2133,Z6036,Z2133,Z2133⟩,⟨(R u49 Z2895 49),Z6797,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z309,(R Z4282 u103 103),(R Z7842 u64 64),Z309⟩,⟨(R u91 Z1395 91),Z5258,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u60 Z2245 60),Z6224,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3306,(R Z6958 u64 64),Z3306,Z3306⟩⟩,⟨⟨Z569,Z4582,Z569,Z569⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5429,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2397 45),Z6414,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3536,(R (R Z7200 u16 16) u80 80),Z3536,Z3536⟩⟩,⟨⟨Z936,(R Z4803 u72 72),Z936,Z936⟩,⟨Z1848,(R Z5727 u103 103),Z1848,Z1848⟩,⟨(R u113 Z2602 113),Z6594,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3759,(R (R Z7439 u16 16) u80 80),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3820,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z20 65)⟩,⟨Z994,(R Z4854 u72 72),Z994,Z994⟩,⟨Z1894,(R Z5794 u103 103),Z1894,Z1894⟩,⟨(R u49 Z2682 49),Z6674,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z164,Z4078,(R Z7669 u88 88),Z164⟩,⟨Z1158,Z5007,Z1158,Z1158⟩,⟨Z2176,Z6086,Z2176,Z2176⟩,⟨(R (R Z2996 u90 90) u124 124),Z6841,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4352,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R u91 Z1445 91),Z5301,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨Z2275,(R (R Z6298 u16 16) u80 80),Z2275,Z2275⟩,⟨Z3361,Z7018,Z3361,Z3361⟩⟩,⟨⟨Z611,Z4666,Z611,Z611⟩,⟨Z1725,(R Z5486 u103 103),Z1725,Z1725⟩,⟨(R u113 Z2507 113),(R Z6470 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3618,(R (R Z7301 u16 16) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3876,Z7492,(R u1 Z37 1)⟩,⟨Z1015,(R (R Z4881 u72 72) u103 103),Z1015,Z1015⟩,⟨(R u104 Z1962 104),Z5960,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u120 Z2773 120),(R Z6730 u64 64),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4114,(R Z7740 u64 64),(R u1 Z195 1)⟩,⟨Z1206,Z5042,Z1206,Z1206⟩,⟨Z2204,Z6136,Z2204,Z2204⟩,⟨(R u60 Z3068 60),Z6894,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z489,Z4414,Z489,Z489⟩,⟨(R u93 Z1492 93),Z5364,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2315 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3439,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3439,Z3439⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4742 u72 72),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1772,Z5546,Z1772,Z1772⟩,⟨(R u49 Z2526 49),Z6520,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3671,(R (R Z7402 u16 16) u80 80),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3988 u72 72),(R Z7551 u64 64),(R u65 Z69 65)⟩,⟨(R Z1041 u88 88),Z4932,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5996,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u120 Z2867 120),(R (R Z6780 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z270,Z4231,Z7785,Z270⟩,⟨(R u26 Z1317 26),(R Z5214 u103 103),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2225,Z6190,Z2225,Z2225⟩,⟨Z3205,(R (R Z6940 u16 16) u80 80),Z3205,Z3205⟩⟩,⟨⟨(R u91 Z546 91),Z4546,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5398,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2361 109),Z6374,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3495,Z7177,Z3495,Z3495⟩⟩,⟨⟨Z883,(R Z4782 u72 72),Z883,Z883⟩,⟨Z1826,(R Z5709 u103 103),Z1826,Z1826⟩,⟨(R u113 Z2558 113),(R Z6566 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3718,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4024 u72 72),(R Z7631 u64 64),(R u65 Z117 65)⟩,⟨(R Z1119 u30 30),Z4960,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2150,Z6046,Z2150,Z2150⟩,⟨(R u113 Z2933 113),(R Z6805 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z323,Z4296,Z323,Z323⟩,⟨(R u91 Z1408 91),Z5262,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2249,Z6238,Z2249,Z2249⟩,⟨Z3318,(R Z6970 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z579,Z4596,Z579,Z579⟩,⟨(R (R Z1653 u80 80) u88 88),Z5457,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u109 Z2421 109),Z6426,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3545,Z7224,Z3545,Z3545⟩⟩,⟨⟨(R Z960 u27 27),(R Z4807 u72 72),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1852,Z5736,Z1852,Z1852⟩,⟨(R u113 Z2612 113),Z6632,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3763,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3825,(R (R Z7477 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z998,(R Z4861 u72 72),Z998,Z998⟩,⟨(R Z1920 u103 103),Z5809,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2719 113),Z6692,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z175,Z4084,(R (R Z7677 u64 64) u88 88),Z175⟩,⟨Z1173,Z5019,Z1173,Z1173⟩,⟨Z2180,Z6094,Z2180,Z2180⟩,⟨(R u63 Z3016 63),Z6850,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4378,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1473 29),Z5317,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2283,(R (R Z6306 u16 16) u80 80),Z2283,Z2283⟩,⟨Z3385,(R Z7036 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z615,Z4686,Z615,Z615⟩,⟨Z1737,Z5497,Z1737,Z1737⟩,⟨(R u113 Z2511 113),(R Z6478 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3633,(R Z7340 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,Z7498,(R u1 Z41 1)⟩,⟨Z1023,(R Z4889 u72 72),Z1023,Z1023⟩,⟨Z1975,(R (R Z5970 u16 16) u80 80),Z1975,Z1975⟩,⟨Z2777,Z6742,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z227 65),Z4194,Z7751,(R u65 Z227 65)⟩,⟨Z1213,Z5194,Z1213,Z1213⟩,⟨Z2210,Z6150,Z2210,Z2210⟩,⟨(R (R u60 Z3077 60) u64 64),Z6903,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4516,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u93 Z1496 93),Z5368,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2319 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3455,(R Z7113 u88 88),Z3455,Z3455⟩⟩,⟨⟨(R Z772 u80 80),(R Z4746 u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1789,Z5553,Z1789,Z1789⟩,⟨(R u49 Z2530 49),Z6534,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3677,(R (R Z7408 u16 16) u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3994 u72 72),(R Z7571 u88 88),(R u1 Z89 1)⟩,⟨(R u93 Z1077 93),Z4941,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z2084 45),Z6010,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 (R u104 Z2872 104) 120),(R (R Z6784 u16 16) u80 80),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4254,Z7819,(R (R Z295 u72 72) u78 78)⟩,⟨(R u26 Z1327 26),Z5220,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2236,Z6198,Z2236,Z2236⟩,⟨Z3209,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3209,Z3209⟩⟩,⟨⟨(R u91 Z554 91),(R Z4559 u103 103),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u93 Z1582 93),Z5410,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2383 45),Z6384,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3503,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3503,Z3503⟩⟩,⟨⟨Z922,(R Z4789 u72 72),Z922,Z922⟩,⟨Z1833,Z5715,Z1833,Z1833⟩,⟨(R u49 Z2577 49),Z6578,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3733,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4029 u72 72),(R Z7639 u88 88),(R u65 Z127 65)⟩,⟨Z1140,Z4969,Z1140,Z1140⟩,⟨(R Z2157 u46 46),(R Z6056 u88 88),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2946,Z6812,Z2946,Z2946⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4325,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u91 Z1412 91),Z5270,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u60 Z2254 60),Z6254,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3325,(R Z6991 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R Z586 u16 16),Z4604,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5465 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6434,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3551,Z7241,Z3551,Z3551⟩⟩,⟨⟨Z969,(R Z4816 u72 72),Z969,Z969⟩,⟨(R u104 Z1856 104),Z5754,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2616 113),Z6644,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3773,(R (R Z7450 u16 16) u80 80),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3859,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z28 65)⟩,⟨Z1002,(R (R Z4868 u72 72) u103 103),Z1002,Z1002⟩,⟨Z1943,(R Z5826 u103 103),Z1943,Z1943⟩,⟨Z2754,(R Z6708 u64 64),Z2754,Z2754⟩⟩,⟨⟨Z182,(R Z4092 u103 103),Z7690,Z182⟩,⟨(R Z1196 u88 88),Z5024,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2185,Z6106,Z2185,Z2185⟩,⟨(R u60 Z3054 60),Z6867,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z459,Z4386,Z459,Z459⟩,⟨(R u93 Z1484 93),Z5321,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2292 u124 124),(R (R Z6314 u16 16) u80 80),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3422,(R (R Z7071 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4703,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1756,(R Z5534 u103 103),Z1756,Z1756⟩,⟨(R u113 Z2516 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3642,Z7367,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3884,(R Z7506 u88 88),(R u1 Z45 1)⟩,⟨Z1030,Z4922,Z1030,Z1030⟩,⟨Z1994,Z5978,Z1994,Z1994⟩,⟨Z2787,Z6753,Z2787,Z2787⟩⟩,⟨⟨Z244,Z4212,(R Z7758 u64 64),Z244⟩,⟨(R Z1224 u56 56),(R Z5200 u103 103),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2217,Z6170,Z2217,Z2217⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6931 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z512,(R Z4523 u103 103),Z512,Z512⟩,⟨(R u93 Z1528 93),Z5375,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2323 109),Z6350,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3462,Z7130,Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4770 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1813 u103 103),(R Z5561 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2550 113),Z6546,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3684,(R (R Z7412 u16 16) u80 80),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4008 u72 72),Z7582,(R u1 Z99 1)⟩,⟨Z1095,Z4947,Z1095,Z1095⟩,⟨(R u109 Z2115 109),Z6024,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 (R u104 Z2880 104) 120),(R (R Z6791 u16 16) u80 80),(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4272,(R Z7826 u64 64),(R (R Z299 u72 72) u78 78)⟩,⟨(R (R u26 Z1333 26) u30 30),Z5228,(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨Z2240,Z6212,Z2240,Z2240⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6952,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z560,Z4567,Z560,Z560⟩,⟨Z1606,(R Z5423 u103 103),Z1606,Z1606⟩,⟨(R u45 Z2393 45),(R Z6404 u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3527,(R (R Z7195 u16 16) u80 80),Z3527,Z3527⟩⟩,⟨⟨(R Z931 u90 90),(R Z4794 u72 72),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R Z1843 u40 40),Z5720,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2587 49),Z6586,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3739,(R (R Z7434 u16 16) u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z141,(R Z4042 u72 72),(R Z7646 u88 88),Z141⟩,⟨(R Z1145 u88 88),Z4973,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2164,Z6066,Z2164,Z2164⟩,⟨(R u60 (R u26 Z2962 26) 60),(R Z6822 u88 88),(R u60 (R u26 Z2962 26) 60),(R u60 (R u26 Z2962 26) 60)⟩⟩,⟨⟨(R Z352 u103 103),Z4336,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u60 (R u26 Z1426 26) 60),Z5280,(R u60 (R u26 Z1426 26) 60),(R u60 (R u26 Z1426 26) 60)⟩,⟨(R u60 Z2258 60),Z6270,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3335,Z6996,Z3335,Z3335⟩⟩,⟨⟨Z593,(R Z4628 u103 103),Z593,Z593⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5473 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u104 Z2469 104),(R Z6448 u64 64),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3591,Z7259,Z3591,Z3591⟩⟩,⟨⟨(R u91 Z979 91),(R Z4820 u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1860,(R Z5766 u103 103),Z1860,Z1860⟩,⟨(R u60 Z2642 60),Z6656,(R u60 Z2642 60),(R u60 Z2642 60)⟩,⟨Z3795,(R (R Z7455 u16 16) u80 80),Z3795,Z3795⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3816,(R (R Z7470 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z991,(R (R Z4851 u72 72) u103 103),Z991,Z991⟩,⟨Z1868,Z5777,Z1868,Z1868⟩,⟨(R u120 Z2667 120),Z6666,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z161,Z4064,(R (R Z7659 u64 64) u88 88),Z161⟩,⟨Z1152,(R Z5004 u103 103),Z1152,Z1152⟩,⟨Z2173,Z6080,Z2173,Z2173⟩,⟨(R Z2993 u124 124),Z6833,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z374 u16 16),Z4347,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u60 Z1432 60),Z5293,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2269,Z6284,Z2269,Z2269⟩,⟨Z3353,(R Z7008 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z605,Z4651,Z605,Z605⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5481 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2495 49),(R Z6460 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3615,(R (R Z7297 u16 16) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z34 65)⟩,⟨Z1007,(R (R Z4876 u72 72) u103 103),Z1007,Z1007⟩,⟨(R u104 Z1951 104),Z5954,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u120 Z2764 120),Z6722,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z191,Z4101,Z7734,Z191⟩,⟨Z1202,Z5036,Z1202,Z1202⟩,⟨Z2197,(R Z6122 u88 88),Z2197,Z2197⟩,⟨(R u60 Z3062 60),Z6887,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u26 Z475 26),Z4401,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u93 Z1489 93),Z5333,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R Z6328 u16 16) u80 80),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,⟨Z3433,(R (R Z7077 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R Z4737 u72 72),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨Z1763,Z5542,Z1763,Z1763⟩,⟨(R u49 Z2523 49),Z6508,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3653,(R (R Z7398 u16 16) u80 80),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3982 u72 72),Z7533,(R u65 Z66 65)⟩,⟨(R Z1038 u88 88),(R Z4929 u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z2001 u40 40),Z5990,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u120 Z2817 120),Z6772,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u14 Z262 14),(R Z4223 u103 103),Z7780,(R u14 Z262 14)⟩,⟨(R u26 Z1309 26),Z5211,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2222,Z6184,Z2222,Z2222⟩,⟨(R (R (R Z3183 u30 30) u46 46) u61 61),(R (R Z6936 u16 16) u80 80),(R (R (R Z3183 u30 30) u46 46) u61 61),(R (R (R Z3183 u30 30) u46 46) u61 61)⟩⟩,⟨⟨(R u91 Z541 91),Z4534,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u29 Z1556 29),Z5385,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2356 109),Z6364,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3488,Z7153,Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4777 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1820,Z5575,Z1820,Z1820⟩,⟨(R u113 Z2555 113),Z6556,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3712,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4016 u72 72),Z7614,(R u1 Z104 1)⟩,⟨Z1111,Z4957,Z1111,Z1111⟩,⟨Z2136,Z6038,Z2136,Z2136⟩,⟨(R u113 Z2921 113),Z6799,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z310,Z4288,(R Z7852 u64 64),Z310⟩,⟨(R u91 Z1396 91),Z5259,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2246,(R Z6232 u64 64),Z2246,Z2246⟩,⟨(R u120 Z3310 120),Z6962,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z573,Z4583,Z573,Z573⟩,⟨(R (R (R Z1632 u16 16) u30 30) u64 64),Z5454,(R (R (R Z1632 u16 16) u30 30) u64 64),(R (R (R Z1632 u16 16) u30 30) u64 64)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6416,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3538,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3538,Z3538⟩⟩,⟨⟨(R Z957 u27 27),(R Z4804 u72 72),(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R u104 Z1849 104),(R Z5730 u103 103),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2603 113),Z6596,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3760,(R (R Z7440 u16 16) u80 80),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3821,(R (R Z7474 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z995,(R Z4857 u72 72),Z995,Z995⟩,⟨(R u109 Z1905 109),Z5797,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2693 49),Z6676,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z165,Z4079,(R Z7670 u88 88),Z165⟩,⟨Z1167,Z5010,Z1167,Z1167⟩,⟨Z2177,Z6088,Z2177,Z2177⟩,⟨(R (R Z2998 u90 90) u124 124),Z6842,(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4362,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R u91 Z1447 91),Z5305,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨Z2277,(R (R Z6300 u16 16) u80 80),Z2277,Z2277⟩,⟨Z3372,(R Z7021 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R Z612 u80 80),Z4667,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1733,Z5489,Z1733,Z1733⟩,⟨(R u113 Z2508 113),(R Z6472 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3619,(R (R Z7304 u16 16) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3877,Z7494,(R u1 Z38 1)⟩,⟨Z1017,(R Z4883 u72 72),Z1017,Z1017⟩,⟨(R u104 Z1963 104),Z5962,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u120 Z2774 120),(R (R Z6733 u16 16) u80 80),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u1 Z207 1),Z4115,Z7748,(R u1 Z207 1)⟩,⟨Z1207,Z5045,Z1207,Z1207⟩,⟨Z2205,Z6142,Z2205,Z2205⟩,⟨(R u60 Z3072 60),Z6896,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z500,Z4416,Z500,Z500⟩,⟨(R u93 Z1493 93),(R Z5365 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2316 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3451,Z7100,Z3451,Z3451⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4743 u72 72) u103 103),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1782,Z5549,Z1782,Z1782⟩,⟨(R u49 Z2527 49),Z6524,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3672,(R (R Z7404 u16 16) u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3990 u72 72),(R Z7556 u64 64),(R u65 Z70 65)⟩,⟨(R u29 Z1044 29),Z4935,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6004,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u120 Z2868 120),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z283,Z4232,(R Z7790 u64 64),Z283⟩,⟨(R u26 Z1321 26),Z5215,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2229,Z6192,Z2229,Z2229⟩,⟨Z3206,(R (R Z6941 u16 16) u80 80),Z3206,Z3206⟩⟩,⟨⟨(R u91 Z548 91),Z4548,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5401,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2363 109),Z6376,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3498,Z7181,Z3498,Z3498⟩⟩,⟨⟨(R u26 Z894 26),(R Z4784 u72 72),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1827,Z5710,Z1827,Z1827⟩,⟨Z2574,(R Z6568 u64 64),Z2574,Z2574⟩,⟨Z3719,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4025 u72 72),(R Z7633 u88 88),(R u65 Z118 65)⟩,⟨(R Z1120 u30 30),Z4961,(R Z1120 u30 30),(R Z1120 u30 30)⟩,⟨Z2151,Z6048,Z2151,Z2151⟩,⟨(R u113 Z2934 113),Z6807,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z340,Z4306,Z340,Z340⟩,⟨(R u91 Z1409 91),Z5263,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u60 Z2250 60),Z6242,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3319,(R Z6975 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z580,Z4599,Z580,Z580⟩,⟨(R Z1654 u88 88),Z5458,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2435,Z6428,Z2435,Z2435⟩,⟨Z3546,(R Z7227 u88 88),Z3546,Z3546⟩⟩,⟨⟨(R Z962 u27 27),(R Z4808 u72 72),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1853,Z5738,Z1853,Z1853⟩,⟨(R u113 Z2613 113),Z6636,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3764,(R (R Z7444 u16 16) u80 80),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z25 65)⟩,⟨Z999,(R Z4862 u72 72),Z999,Z999⟩,⟨Z1924,(R Z5817 u103 103),Z1924,Z1924⟩,⟨(R u113 Z2726 113),Z6696,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z176,Z4086,(R (R Z7684 u64 64) u88 88),Z176⟩,⟨Z1174,(R Z5021 u103 103),Z1174,Z1174⟩,⟨Z2182,(R Z6098 u64 64),Z2182,Z2182⟩,⟨(R u91 Z3041 91),Z6854,(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨(R u65 Z441 65),Z4379,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1474 29),Z5318,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2286,(R (R Z6308 u16 16) u80 80),Z2286,Z2286⟩,⟨Z3393,(R (R Z7038 u16 16) u80 80),Z3393,Z3393⟩⟩,⟨⟨(R Z616 u80 80),Z4687,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1749,Z5501,Z1749,Z1749⟩,⟨(R u113 Z2512 113),(R Z6480 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3635,(R (R Z7342 u64 64) u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R Z7500 u64 64),(R u1 Z42 1)⟩,⟨Z1024,(R Z4892 u72 72),Z1024,Z1024⟩,⟨Z1989,(R (R Z5972 u16 16) u80 80),Z1989,Z1989⟩,⟨Z2779,(R Z6747 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z232 65),Z4196,Z7752,(R u65 Z232 65)⟩,⟨Z1215,Z5197,Z1215,Z1215⟩,⟨Z2211,Z6154,Z2211,Z2211⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6905 u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z509 u90 90),Z4518,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u93 Z1497 93),Z5371,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2320 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3456,(R Z7115 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R Z773 u80 80),(R Z4749 u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1791,Z5554,Z1791,Z1791⟩,⟨(R u49 Z2531 49),Z6536,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3679,(R (R Z7409 u16 16) u80 80),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4005 u72 72),(R Z7572 u88 88),(R u1 Z90 1)⟩,⟨(R u93 Z1082 93),Z4942,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z2089 45),Z6012,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u120 (R u104 Z2874 104) 120),(R (R Z6786 u16 16) u80 80),(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩⟩,⟨⟨(R Z296 u72 72),Z4258,Z7820,(R Z296 u72 72)⟩,⟨(R (R u26 Z1328 26) u30 30),Z5224,(R (R u26 Z1328 26) u30 30),(R (R u26 Z1328 26) u30 30)⟩,⟨Z2237,Z6206,Z2237,Z2237⟩,⟨(R u63 Z3229 63),(R Z6947 u88 88),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4560 u103 103),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5420,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u45 Z2384 45),Z6386,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3505,(R (R Z7191 u16 16) u80 80),Z3505,Z3505⟩⟩,⟨⟨Z925,(R Z4790 u72 72),Z925,Z925⟩,⟨Z1834,(R Z5717 u103 103),Z1834,Z1834⟩,⟨(R u49 Z2578 49),Z6580,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3735,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4031 u72 72),(R (R Z7642 u64 64) u88 88),(R u65 Z128 65)⟩,⟨(R Z1142 u88 88),Z4970,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2158 u46 46),Z6058,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u26 Z2953 26),Z6815,(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4326,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1413,Z5272,Z1413,Z1413⟩,⟨Z2255,Z6256,Z2255,Z2255⟩,⟨Z3327,Z6992,Z3327,Z3327⟩⟩,⟨⟨(R Z588 u16 16),Z4615,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5467,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),Z6436,(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64)⟩,⟨Z3564,Z7248,Z3564,Z3564⟩⟩,⟨⟨(R u91 Z970 91),(R Z4817 u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u104 Z1857 104),Z5756,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2617 113),Z6648,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3774,(R (R Z7451 u16 16) u80 80),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3860,(R (R Z7484 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z1003,(R Z4869 u72 72),Z1003,Z1003⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z5830 u103 103),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R Z2755 u56 56),(R Z6712 u64 64),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z187,Z4095,Z7712,Z187⟩,⟨(R Z1197 u88 88),Z5027,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2186,(R (R Z6110 u16 16) u80 80),Z2186,Z2186⟩,⟨(R u60 Z3055 60),(R Z6868 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u14 Z460 14),Z4388,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u93 Z1485 93),Z5322,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2293 u124 124),(R (R Z6316 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3424,(R (R Z7072 u16 16) u80 80),Z3424,Z3424⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4704,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1759,Z5535,Z1759,Z1759⟩,⟨(R u113 Z2518 113),Z6494,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3644,Z7377,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,(R Z7509 u88 88),(R u65 Z62 65)⟩,⟨Z1031,Z4923,Z1031,Z1031⟩,⟨Z1995,Z5980,Z1995,Z1995⟩,⟨(R u63 Z2801 63),Z6757,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z247,Z4215,(R Z7762 u64 64),Z247⟩,⟨Z1254,Z5201,Z1254,Z1254⟩,⟨Z2218,(R (R Z6174 u16 16) u80 80),Z2218,Z2218⟩,⟨Z3158,(R (R Z6932 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z519,(R Z4524 u103 103),Z519,Z519⟩,⟨(R u93 Z1530 93),Z5376,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2324 109),(R Z6354 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3463,Z7131,Z3463,Z3463⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4773 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1814 u103 103),(R Z5564 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2551 113),Z6548,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3688,(R (R Z7416 u16 16) u80 80),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4010 u72 72),Z7590,(R u1 Z100 1)⟩,⟨Z1096,Z4950,Z1096,Z1096⟩,⟨(R u109 Z2116 109),(R Z6028 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 (R u104 Z2883 104) 120),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩⟩,⟨⟨Z300,Z4273,(R Z7829 u64 64),Z300⟩,⟨(R u91 Z1388 91),Z5229,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2241,Z6216,Z2241,Z2241⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6954,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z565,Z4568,Z565,Z565⟩,⟨(R (R Z1627 u16 16) u30 30),Z5424,(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6408,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3528,(R (R Z7196 u16 16) u80 80),Z3528,Z3528⟩⟩,⟨⟨Z932,(R Z4797 u72 72),Z932,Z932⟩,⟨(R u104 Z1845 104),Z5723,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2588 49),Z6588,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3741,(R (R Z7435 u16 16) u80 80),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z146,(R Z4043 u72 72),(R (R Z7651 u64 64) u88 88),Z146⟩,⟨Z1146,Z4974,Z1146,Z1146⟩,⟨Z2165,Z6068,Z2165,Z2165⟩,⟨(R u26 Z2964 26),(R Z6823 u88 88),(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨Z354,(R Z4338 u103 103),Z354,Z354⟩,⟨(R u26 Z1427 26),(R Z5285 u103 103),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u60 Z2259 60),Z6272,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3337,(R Z7000 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z594,(R Z4629 u103 103),Z594,Z594⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5474,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u104 Z2472 104),(R Z6452 u88 88),(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3594,Z7275,Z3594,Z3594⟩⟩,⟨⟨(R u91 Z980 91),(R Z4821 u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u104 Z1861 104),Z5768,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u60 Z2648 60),Z6658,(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3799,(R (R Z7458 u16 16) u80 80),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3817,(R (R Z7471 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z992,(R Z4852 u72 72),Z992,Z992⟩,⟨Z1871,Z5781,Z1871,Z1871⟩,⟨(R u120 Z2673 120),Z6668,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z162,Z4065,(R Z7667 u88 88),Z162⟩,⟨Z1154,Z5005,Z1154,Z1154⟩,⟨Z2174,Z6082,Z2174,Z2174⟩,⟨(R (R Z2994 u90 90) u124 124),(R Z6838 u64 64),(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4349,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u60 Z1433 60),Z5296,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2270,(R (R Z6294 u16 16) u80 80),Z2270,Z2270⟩,⟨Z3357,Z7016,Z3357,Z3357⟩⟩,⟨⟨Z606,Z4652,Z606,Z606⟩,⟨Z1712,(R Z5482 u103 103),Z1712,Z1712⟩,⟨(R u49 Z2505 49),(R Z6466 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3616,(R (R Z7298 u16 16) u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z35,Z3874,(R Z7489 u88 88),Z35⟩,⟨Z1008,(R (R Z4877 u72 72) u103 103),Z1008,Z1008⟩,⟨(R u104 Z1954 104),Z5956,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2770,Z6724,Z2770,Z2770⟩⟩,⟨⟨(R Z192 u72 72),Z4103,Z7735,(R Z192 u72 72)⟩,⟨Z1203,Z5037,Z1203,Z1203⟩,⟨Z2198,Z6130,Z2198,Z2198⟩,⟨(R u60 Z3066 60),(R Z6889 u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u26 (R u14 Z476 14) 26),Z4403,(R u26 (R u14 Z476 14) 26),(R u26 (R u14 Z476 14) 26)⟩,⟨(R u93 Z1490 93),Z5335,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2313 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3434,(R (R Z7079 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R Z4740 u72 72),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46)⟩,⟨Z1765,(R Z5543 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2524 49),Z6512,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3656,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3983 u72 72),Z7546,(R u65 Z67 65)⟩,⟨Z1039,Z4930,Z1039,Z1039⟩,⟨(R Z2002 u40 40),Z5992,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u120 Z2820 120),Z6773,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z263,(R Z4224 u103 103),(R Z7781 u64 64),Z263⟩,⟨(R u26 Z1310 26),Z5212,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2223,(R Z6186 u88 88),Z2223,Z2223⟩,⟨Z3195,(R (R Z6937 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨(R u91 Z544 91),Z4535,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5392 u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2358 109),Z6366,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3489,Z7154,Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4778 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1821,Z5579,Z1821,Z1821⟩,⟨(R u113 Z2556 113),Z6560,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3715,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4020 u72 72) u103 103),(R Z7617 u64 64),(R u65 Z115 65)⟩,⟨Z1114,(R Z4958 u103 103),Z1114,Z1114⟩,⟨Z2144,(R (R Z6042 u16 16) u80 80),Z2144,Z2144⟩,⟨(R u113 Z2927 113),Z6800,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z315,Z4293,Z315,Z315⟩,⟨(R u91 Z1406 91),(R Z5260 u103 103),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2247,(R (R Z6234 u16 16) u80 80),Z2247,Z2247⟩,⟨(R (R Z3313 u124 124) u127 127),Z6964,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z574,Z4584,Z574,Z574⟩,⟨Z1639,Z5455,Z1639,Z1639⟩,⟨(R u109 Z2409 109),Z6422,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3540,(R Z7203 u88 88),Z3540,Z3540⟩⟩,⟨⟨(R Z958 u27 27),(R (R Z4805 u72 72) u103 103),(R Z958 u27 27),(R Z958 u27 27)⟩,⟨(R u104 Z1850 104),Z5732,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2604 113),(R Z6600 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3761,(R (R Z7441 u16 16) u80 80),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R (R Z7475 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z996,(R Z4859 u72 72),Z996,Z996⟩,⟨(R u109 Z1906 109),Z5802,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2708 113),Z6680,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z166,Z4080,(R (R Z7672 u64 64) u88 88),Z166⟩,⟨Z1169,Z5014,Z1169,Z1169⟩,⟨Z2178,Z6090,Z2178,Z2178⟩,⟨Z2999,(R Z6847 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z406,Z4364,Z406,Z406⟩,⟨Z1456,Z5313,Z1456,Z1456⟩,⟨Z2279,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2279,Z2279⟩,⟨Z3373,(R Z7026 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R Z613 u80 80),Z4668,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1735,Z5492,Z1735,Z1735⟩,⟨(R u113 Z2509 113),(R Z6474 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3620,(R (R Z7305 u16 16) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,Z7495,(R u1 Z39 1)⟩,⟨Z1018,(R Z4884 u72 72),Z1018,Z1018⟩,⟨(R u104 Z1966 104),Z5964,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u120 Z2775 120),Z6738,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z218 u13 13),Z4116,Z7749,(R Z218 u13 13)⟩,⟨Z1209,Z5049,Z1209,Z1209⟩,⟨Z2207,Z6146,Z2207,Z2207⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z6900 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4514,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u93 Z1494 93),Z5366,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2317 109),(R (R Z6338 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3452,(R Z7108 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R Z750 u13 13),(R Z4744 u72 72),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1783,(R Z5551 u103 103),Z1783,Z1783⟩,⟨(R u49 Z2528 49),Z6528,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3674,(R (R Z7405 u16 16) u80 80),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3991 u72 72),(R Z7565 u64 64),(R u65 Z71 65)⟩,⟨(R u93 Z1070 93),Z4937,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 (R (R Z2078 u72 72) u103 103) 104),Z6006,(R u104 (R (R Z2078 u72 72) u103 103) 104),(R u104 (R (R Z2078 u72 72) u103 103) 104)⟩,⟨(R u120 (R u104 Z2869 104) 120),(R (R Z6782 u16 16) u80 80),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨Z292,Z4235,Z7794,Z292⟩,⟨(R u26 Z1322 26),Z5216,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2232,Z6194,Z2232,Z2232⟩,⟨Z3207,(R (R Z6943 u16 16) u80 80),Z3207,Z3207⟩⟩,⟨⟨(R u91 Z550 91),Z4555,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5403,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R Z2381 u78 78),Z6378,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3500,(R (R Z7188 u16 16) u80 80),Z3500,Z3500⟩⟩,⟨⟨Z906,(R Z4785 u72 72),Z906,Z906⟩,⟨Z1828,Z5711,Z1828,Z1828⟩,⟨Z2575,Z6574,Z2575,Z2575⟩,⟨Z3722,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4027 u72 72),(R Z7636 u88 88),(R u65 Z125 65)⟩,⟨(R Z1121 u30 30),Z4964,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2152,Z6050,Z2152,Z2152⟩,⟨(R u113 Z2939 113),Z6809,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z343,Z4314,Z343,Z343⟩,⟨(R u91 Z1410 91),Z5266,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2251,(R Z6246 u88 88),Z2251,Z2251⟩,⟨Z3320,(R Z6979 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z581,Z4600,Z581,Z581⟩,⟨(R Z1655 u80 80),Z5459,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R (R Z2456 u40 40) u46 46) u64 64),Z6430,(R (R (R Z2456 u40 40) u46 46) u64 64),(R (R (R Z2456 u40 40) u46 46) u64 64)⟩,⟨Z3547,(R Z7235 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u91 Z967 91),(R Z4811 u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1854,Z5741,Z1854,Z1854⟩,⟨(R u113 Z2614 113),Z6638,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3765,(R (R Z7446 u16 16) u80 80),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R (R Z7480 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z1000,(R Z4863 u72 72),Z1000,Z1000⟩,⟨Z1930,(R Z5818 u103 103),Z1930,Z1930⟩,⟨Z2731,(R Z6700 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z177,Z4087,(R (R Z7686 u64 64) u88 88),Z177⟩,⟨Z1193,Z5022,Z1193,Z1193⟩,⟨Z2183,(R Z6100 u64 64),Z2183,Z2183⟩,⟨(R u91 Z3045 91),(R Z6855 u64 64),(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨(R u65 Z447 65),Z4383,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1477 29),(R Z5319 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2289 u124 124),(R (R Z6310 u16 16) u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3395,(R (R Z7068 u16 16) u80 80),Z3395,Z3395⟩⟩,⟨⟨(R Z617 u80 80),Z4688,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1753,Z5532,Z1753,Z1753⟩,⟨(R u113 Z2513 113),(R Z6484 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3639,Z7346,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3882,(R Z7501 u88 88),(R u1 Z43 1)⟩,⟨Z1025,(R Z4896 u72 72),Z1025,Z1025⟩,⟨Z1990,Z5974,Z1990,Z1990⟩,⟨Z2780,Z6748,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z233 65),Z4210,(R Z7753 u64 64),(R u65 Z233 65)⟩,⟨Z1218,Z5198,Z1218,Z1218⟩,⟨Z2214,Z6156,Z2214,Z2214⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6908,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4519,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u93 Z1498 93),Z5373,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2321 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3458,(R (R Z7117 u64 64) u88 88),Z3458,Z3458⟩⟩,⟨⟨(R Z774 u80 80),(R Z4768 u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1799,(R Z5559 u103 103),Z1799,Z1799⟩,⟨(R u49 Z2532 49),Z6542,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3680,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4006 u72 72),(R Z7575 u88 88),(R u1 Z91 1)⟩,⟨(R u93 Z1083 93),Z4945,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z2095 45),Z6016,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u120 Z2877 120),(R (R Z6787 u16 16) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4260,Z7821,(R (R Z297 u72 72) u78 78)⟩,⟨(R (R u26 Z1329 26) u30 30),Z5225,(R (R u26 Z1329 26) u30 30),(R (R u26 Z1329 26) u30 30)⟩,⟨Z2238,Z6208,Z2238,Z2238⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6949,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z556,Z4563,Z556,Z556⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5421,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6392,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3506,(R (R Z7192 u16 16) u80 80),Z3506,Z3506⟩⟩,⟨⟨Z928,(R (R Z4791 u72 72) u103 103),Z928,Z928⟩,⟨Z1838,Z5718,Z1838,Z1838⟩,⟨(R u49 Z2579 49),Z6582,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3737,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4032 u72 72),(R Z7643 u88 88),(R u65 Z129 65)⟩,⟨(R Z1143 u88 88),(R Z4971 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2159 u46 46),Z6062,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u60 Z2958 60),(R Z6819 u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4331,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u26 Z1424 26),Z5275,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u60 Z2256 60),Z6258,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3331,Z6994,Z3331,Z3331⟩⟩,⟨⟨(R Z590 u16 16),(R Z4623 u103 103),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5468,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),Z6440,(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64)⟩,⟨Z3566,Z7251,Z3566,Z3566⟩⟩,⟨⟨(R u91 Z971 91),(R (R Z4818 u72 72) u103 103),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1858,Z5759,Z1858,Z1858⟩,⟨Z2626,(R Z6652 u64 64),Z2626,Z2626⟩,⟨Z3793,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3861,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z30 65)⟩,⟨Z1004,(R Z4870 u72 72),Z1004,Z1004⟩,⟨(R (R Z1946 u40 40) u46 46),Z5838,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R Z2756 u56 56),Z6714,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z188 u72 72),Z4096,(R Z7722 u64 64),(R Z188 u72 72)⟩,⟨(R Z1198 u88 88),(R Z5030 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2187,(R (R Z6112 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u60 Z3056 60),Z6872,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u26 (R u14 Z465 14) 26),Z4395,(R u26 (R u14 Z465 14) 26),(R u26 (R u14 Z465 14) 26)⟩,⟨(R u93 Z1486 93),Z5329,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2294 u124 124),(R (R Z6322 u16 16) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3427,(R (R Z7073 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R Z4734 u72 72),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨Z1760,Z5536,Z1760,Z1760⟩,⟨(R u113 Z2519 113),Z6496,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3645,Z7380,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R (R Z7511 u64 64) u88 88),(R u65 Z63 65)⟩,⟨Z1035,Z4926,Z1035,Z1035⟩,⟨Z1996,(R Z5982 u88 88),Z1996,Z1996⟩,⟨(R u63 Z2804 63),(R Z6763 u64 64),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u14 Z249 14),Z4216,Z7776,(R u14 Z249 14)⟩,⟨(R u29 (R u26 Z1260 26) 29),Z5203,(R u29 (R u26 Z1260 26) 29),(R u29 (R u26 Z1260 26) 29)⟩,⟨Z2219,Z6178,Z2219,Z2219⟩,⟨(R (R (R Z3180 u30 30) u61 61) u64 64),(R (R Z6933 u16 16) u80 80),(R (R (R Z3180 u30 30) u61 61) u64 64),(R (R (R Z3180 u30 30) u61 61) u64 64)⟩⟩,⟨⟨(R Z533 u27 27),Z4531,(R Z533 u27 27),(R Z533 u27 27)⟩,⟨(R u93 Z1535 93),Z5377,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2325 109),(R Z6356 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3464,Z7138,Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4774 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1815,Z5567,Z1815,Z1815⟩,⟨(R u113 Z2552 113),Z6550,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3707,(R (R Z7417 u16 16) u80 80),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4011 u72 72),Z7599,(R u1 Z101 1)⟩,⟨Z1098,Z4952,Z1098,Z1098⟩,⟨(R u109 Z2121 109),Z6030,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6793,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z307,Z4276,Z7830,Z307⟩,⟨(R u91 Z1391 91),Z5230,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2242,Z6218,Z2242,Z2242⟩,⟨(R u120 Z3304 120),Z6956,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z567,Z4569,Z567,Z567⟩,⟨(R (R Z1628 u30 30) u64 64),Z5425,(R (R Z1628 u30 30) u64 64),(R (R Z1628 u30 30) u64 64)⟩,⟨(R u45 Z2395 45),Z6410,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3531,(R (R Z7197 u16 16) u80 80),Z3531,Z3531⟩⟩,⟨⟨(R Z933 u90 90),(R Z4799 u72 72),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1846,(R Z5725 u103 103),Z1846,Z1846⟩,⟨(R u49 Z2589 49),Z6590,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3756,(R (R Z7437 u16 16) u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z158,(R Z4044 u72 72),(R Z7653 u88 88),Z158⟩,⟨(R Z1147 u88 88),Z4977,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2166,Z6074,Z2166,Z2166⟩,⟨(R u26 Z2965 26),(R Z6826 u88 88),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z356,(R Z4340 u103 103),Z356,Z356⟩,⟨(R u60 (R u26 Z1428 26) 60),(R Z5286 u103 103),(R u60 (R u26 Z1428 26) 60),(R u60 (R u26 Z1428 26) 60)⟩,⟨(R u60 Z2261 60),Z6278,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3339,Z7002,Z3339,Z3339⟩⟩,⟨⟨Z599,(R Z4631 u103 103),Z599,Z599⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5475,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u104 Z2475 104),(R Z6454 u88 88),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3595,(R Z7291 u64 64),Z3595,Z3595⟩⟩,⟨⟨Z985,(R Z4824 u72 72),Z985,Z985⟩,⟨(R u104 Z1862 104),Z5769,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z2651 u56 56),Z6660,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3800,(R (R Z7459 u16 16) u80 80),Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3818,(R (R Z7472 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z993,(R Z4853 u72 72),Z993,Z993⟩,⟨(R u45 Z1873 45),(R Z5791 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2678 u124 124),(R Z6672 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z163,Z4068,(R Z7668 u88 88),Z163⟩,⟨Z1155,Z5006,Z1155,Z1155⟩,⟨Z2175,Z6084,Z2175,Z2175⟩,⟨(R (R Z2995 u90 90) u124 124),Z6839,(R (R Z2995 u90 90) u124 124),(R (R Z2995 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4350,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R u91 Z1444 91),Z5298,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨Z2272,(R (R Z6296 u16 16) u80 80),Z2272,Z2272⟩,⟨Z3359,Z7017,Z3359,Z3359⟩⟩,⟨⟨Z607,Z4656,Z607,Z607⟩,⟨Z1723,(R Z5483 u103 103),Z1723,Z1723⟩,⟨(R u113 Z2506 113),(R Z6468 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3617,(R (R Z7300 u16 16) u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,Z7490,(R u1 Z36 1)⟩,⟨Z1009,(R (R Z4878 u72 72) u103 103),Z1009,Z1009⟩,⟨(R u104 Z1961 104),Z5958,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u120 Z2771 120),Z6725,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z193 u72 72),Z4104,Z7736,(R Z193 u72 72)⟩,⟨Z1204,Z5040,Z1204,Z1204⟩,⟨Z2199,Z6134,Z2199,Z2199⟩,⟨(R u60 Z3067 60),Z6892,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u26 (R u14 Z478 14) 26),Z4404,(R u26 (R u14 Z478 14) 26),(R u26 (R u14 Z478 14) 26)⟩,⟨(R u93 Z1491 93),Z5338,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2314 109),(R (R Z6332 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3437,(R (R Z7080 u16 16) u80 80),Z3437,Z3437⟩⟩,⟨⟨Z724,(R Z4741 u72 72),Z724,Z724⟩,⟨Z1770,Z5545,Z1770,Z1770⟩,⟨(R u49 Z2525 49),Z6516,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3668,(R (R Z7400 u16 16) u80 80),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3986 u72 72),Z7547,(R u65 Z68 65)⟩,⟨(R Z1040 u88 88),Z4931,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5994,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6779 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u14 Z267 14),Z4227,Z7782,(R u14 Z267 14)⟩,⟨(R u26 Z1316 26),Z5213,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2224,(R Z6188 u88 88),Z2224,Z2224⟩,⟨Z3202,(R (R Z6939 u16 16) u80 80),Z3202,Z3202⟩⟩,⟨⟨Z545,Z4536,Z545,Z545⟩,⟨(R u29 Z1567 29),Z5397,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2360 109),Z6368,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3491,(R (R Z7173 u16 16) u80 80),Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4779 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1822,Z5708,Z1822,Z1822⟩,⟨(R u113 Z2557 113),Z6564,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3716,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4023 u72 72),(R Z7622 u64 64),(R u65 Z116 65)⟩,⟨(R Z1116 u30 30),Z4959,(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z2146,(R (R Z6044 u16 16) u80 80),Z2146,Z2146⟩,⟨(R u113 Z2928 113),Z6803,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z320,Z4295,Z320,Z320⟩,⟨(R u91 Z1407 91),Z5261,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u60 Z2248 60),(R (R Z6236 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3317,Z6966,Z3317,Z3317⟩⟩,⟨⟨Z575,Z4595,Z575,Z575⟩,⟨Z1645,(R Z5456 u103 103),Z1645,Z1645⟩,⟨(R u109 Z2412 109),Z6424,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3543,Z7212,Z3543,Z3543⟩⟩,⟨⟨Z959,(R Z4806 u72 72),Z959,Z959⟩,⟨(R u104 Z1851 104),Z5733,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2605 113),Z6630,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3762,(R (R Z7442 u16 16) u80 80),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3824,(R (R Z7476 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z997,(R (R Z4860 u72 72) u103 103),Z997,Z997⟩,⟨(R u109 Z1917 109),Z5805,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2713 113),(R Z6688 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z167,Z4083,(R Z7675 u88 88),Z167⟩,⟨Z1172,Z5016,Z1172,Z1172⟩,⟨Z2179,Z6092,Z2179,Z2179⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6849,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4377,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5316,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨Z2281,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2281,Z2281⟩,⟨Z3375,(R Z7030 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R Z614 u80 80),Z4676,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1736,Z5494,Z1736,Z1736⟩,⟨(R u113 Z2510 113),(R Z6476 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3632,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3879,Z7497,(R u1 Z40 1)⟩,⟨Z1019,(R Z4887 u72 72),Z1019,Z1019⟩,⟨Z1969,Z5968,Z1969,Z1969⟩,⟨(R u120 Z2776 120),Z6741,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4190,Z7750,(R u65 Z221 65)⟩,⟨Z1212,Z5193,Z1212,Z1212⟩,⟨Z2209,Z6148,Z2209,Z2209⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z6902 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z507 u78 78),Z4515,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1495 93),Z5367,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2318 109),(R (R Z6340 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3454,(R Z7111 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R Z771 u80 80),(R Z4745 u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1788,Z5552,Z1788,Z1788⟩,⟨(R u49 Z2529 49),(R Z6532 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3675,(R (R Z7406 u16 16) u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z88,(R Z3992 u72 72),(R Z7567 u88 88),Z88⟩,⟨(R u93 Z1076 93),Z4938,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2083,Z6008,Z2083,Z2083⟩,⟨(R u120 Z2871 120),(R (R Z6783 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4236,Z7818,(R (R Z294 u72 72) u78 78)⟩,⟨(R u26 Z1323 26),Z5217,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2235,Z6196,Z2235,Z2235⟩,⟨Z3208,(R (R Z6944 u16 16) u80 80),Z3208,Z3208⟩⟩,⟨⟨Z551,Z4556,Z551,Z551⟩,⟨(R u93 Z1581 93),Z5406,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2382,Z6382,Z2382,Z2382⟩,⟨Z3501,(R (R Z7189 u16 16) u80 80),Z3501,Z3501⟩⟩,⟨⟨Z921,(R Z4788 u72 72),Z921,Z921⟩,⟨Z1832,Z5712,Z1832,Z1832⟩,⟨(R u49 Z2576 49),Z6576,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3726,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4028 u72 72),(R Z7637 u88 88),(R u65 Z126 65)⟩,⟨Z1138,Z4968,Z1138,Z1138⟩,⟨Z2156,(R Z6054 u88 88),Z2156,Z2156⟩,⟨Z2942,Z6811,Z2942,Z2942⟩⟩,⟨⟨(R Z347 u72 72),Z4316,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u91 Z1411 91),(R Z5269 u103 103),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u60 Z2252 60),Z6252,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3323,(R (R Z6981 u64 64) u88 88),Z3323,Z3323⟩⟩,⟨⟨Z585,Z4602,Z585,Z585⟩,⟨(R (R Z1656 u80 80) u88 88),Z5464,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u46 46),Z6432,(R (R (R Z2457 u16 16) u40 40) u46 46),(R (R (R Z2457 u16 16) u40 40) u46 46)⟩,⟨Z3550,(R (R Z7237 u64 64) u88 88),Z3550,Z3550⟩⟩,⟨⟨Z968,(R Z4815 u72 72),Z968,Z968⟩,⟨(R u104 Z1855 104),Z5745,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2615 113),Z6640,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3769,(R (R Z7447 u16 16) u80 80),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3858,(R (R Z7481 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z1001,(R Z4866 u72 72),Z1001,Z1001⟩,⟨Z1934,(R Z5823 u103 103),Z1934,Z1934⟩,⟨Z2734,Z6704,Z2734,Z2734⟩⟩,⟨⟨Z181,Z4088,(R (R Z7687 u64 64) u88 88),Z181⟩,⟨(R Z1195 u88 88),Z5023,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2184,Z6102,Z2184,Z2184⟩,⟨(R (R Z3046 u124 124) u127 127),Z6863,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z455,Z4384,Z455,Z455⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),Z5320,(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61)⟩,⟨(R Z2291 u124 124),(R (R Z6312 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3397,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4702,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1755,Z5533,Z1755,Z1755⟩,⟨(R u113 Z2514 113),(R Z6488 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3641,Z7364,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,(R Z7505 u88 88),(R u1 Z44 1)⟩,⟨Z1029,Z4921,Z1029,Z1029⟩,⟨Z1993,Z5976,Z1993,Z1993⟩,⟨Z2785,(R (R Z6749 u16 16) u80 80),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z239 65),Z4211,Z7754,(R u65 Z239 65)⟩,⟨(R Z1223 u56 56),Z5199,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2215,(R Z6166 u64 64),Z2215,Z2215⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6916 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4520,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u93 Z1499 93),(R Z5374 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2322 109),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3460,Z7128,Z3460,Z3460⟩⟩,⟨⟨Z776,(R Z4769 u72 72),Z776,Z776⟩,⟨(R Z1812 u103 103),(R Z5560 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2549 113),Z6544,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3682,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4007 u72 72),(R (R Z7577 u64 64) u88 88),(R u1 Z92 1)⟩,⟨(R u93 Z1088 93),Z4946,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z2110 109),Z6020,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 (R u104 Z2878 104) 120),(R (R Z6790 u16 16) u80 80),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨(R Z298 u78 78),Z4270,(R Z7822 u64 64),(R Z298 u78 78)⟩,⟨(R (R u26 Z1330 26) u30 30),(R Z5227 u103 103),(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨Z2239,Z6210,Z2239,Z2239⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6950,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u91 Z557 91),Z4564,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u93 Z1593 93),Z5422,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2386 45),(R Z6402 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3512,(R (R Z7193 u16 16) u80 80),Z3512,Z3512⟩⟩,⟨⟨(R Z930 u90 90),(R Z4793 u72 72),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R Z1840 u40 40),Z5719,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2586 49),Z6584,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3738,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4041 u72 72),(R Z7645 u88 88),(R u65 Z130 65)⟩,⟨(R Z1144 u88 88),Z4972,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2162 u46 46),Z6064,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u60 (R u26 Z2959 26) 60),(R Z6820 u88 88),(R u60 (R u26 Z2959 26) 60),(R u60 (R u26 Z2959 26) 60)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4334,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u26 Z1425 26),Z5278,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨Z2257,Z6266,Z2257,Z2257⟩,⟨Z3333,Z6995,Z3333,Z3333⟩⟩,⟨⟨(R Z591 u16 16),(R Z4627 u103 103),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5471,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u104 Z2466 104),Z6444,(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨Z3589,Z7254,Z3589,Z3589⟩⟩,⟨⟨Z972,(R Z4819 u72 72),Z972,Z972⟩,⟨Z1859,(R Z5763 u103 103),Z1859,Z1859⟩,⟨Z2628,Z6654,Z2628,Z2628⟩,⟨Z3794,(R (R Z7454 u16 16) u80 80),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R (R Z7486 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z1005,(R Z4871 u72 72),Z1005,Z1005⟩,⟨(R (R Z1948 u40 40) u46 46),Z5845,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R Z2757 u56 56),(R (R Z6716 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z189 u72 72),Z4097,(R Z7731 u64 64),(R Z189 u72 72)⟩,⟨(R Z1199 u88 88),(R Z5031 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2188,Z6114,Z2188,Z2188⟩,⟨(R u60 Z3060 60),(R Z6873 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u26 (R u14 Z471 14) 26),Z4396,(R u26 (R u14 Z471 14) 26),(R u26 (R u14 Z471 14) 26)⟩,⟨(R u93 Z1487 93),Z5330,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2302 45),(R (R Z6324 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3428,(R (R Z7075 u16 16) u80 80),Z3428,Z3428⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R Z4735 u72 72),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨Z1761,Z5537,Z1761,Z1761⟩,⟨(R u113 Z2521 113),Z6498,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3649,Z7386,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3975 u72 72),Z7516,(R u65 Z64 65)⟩,⟨(R Z1036 u88 88),Z4927,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1998 u40 40),(R Z5984 u88 88),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z2807 63),(R (R Z6764 u16 16) u80 80),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u14 Z256 14),Z4219,Z7777,(R u14 Z256 14)⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5206,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2220,Z6180,Z2220,Z2220⟩,⟨(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64),(R (R (R Z6934 u16 16) u80 80) u88 88),(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64),(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R Z536 u27 27),Z4532,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨Z1553,Z5380,Z1553,Z1553⟩,⟨(R u109 Z2326 109),Z6360,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3465,Z7139,Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4775 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1817 u103 103),Z5570,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2553 113),Z6552,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3708,(R (R Z7420 u16 16) u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4012 u72 72),Z7612,(R u1 Z102 1)⟩,⟨Z1107,Z4955,Z1107,Z1107⟩,⟨(R u109 Z2122 109),Z6034,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2893,Z6795,Z2893,Z2893⟩⟩,⟨⟨Z308,(R Z4281 u103 103),(R Z7841 u64 64),Z308⟩,⟨(R u91 Z1394 91),Z5233,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2243,Z6220,Z2243,Z2243⟩,⟨(R u120 Z3305 120),Z6957,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z568,Z4572,Z568,Z568⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),Z5426,(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6412,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3533,(R (R Z7199 u16 16) u80 80),Z3533,Z3533⟩⟩,⟨⟨(R Z934 u90 90),(R Z4802 u72 72),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1847,(R Z5726 u103 103),Z1847,Z1847⟩,⟨(R u49 Z2591 49),Z6592,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3758,(R (R Z7438 u16 16) u80 80),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z159,Z4061,(R Z7654 u88 88),Z159⟩,⟨Z1148,Z5002,Z1148,Z1148⟩,⟨Z2170,Z6076,Z2170,Z2170⟩,⟨Z2978,(R (R Z6828 u64 64) u88 88),Z2978,Z2978⟩⟩,⟨⟨Z359,Z4341,Z359,Z359⟩,⟨(R u60 (R u26 Z1429 26) 60),(R Z5287 u103 103),(R u60 (R u26 Z1429 26) 60),(R u60 (R u26 Z1429 26) 60)⟩,⟨(R u60 Z2262 60),Z6280,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3351,Z7003,Z3351,Z3351⟩⟩,⟨⟨Z600,(R Z4632 u103 103),Z600,Z600⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5476,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u104 Z2478 104),(R Z6456 u88 88),(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3613,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3613,Z3613⟩⟩,⟨⟨Z989,(R Z4849 u72 72),Z989,Z989⟩,⟨(R u104 Z1863 104),Z5772,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u120 Z2660 120),Z6662,(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3811,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3811,Z3811⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33374 ok33374)
