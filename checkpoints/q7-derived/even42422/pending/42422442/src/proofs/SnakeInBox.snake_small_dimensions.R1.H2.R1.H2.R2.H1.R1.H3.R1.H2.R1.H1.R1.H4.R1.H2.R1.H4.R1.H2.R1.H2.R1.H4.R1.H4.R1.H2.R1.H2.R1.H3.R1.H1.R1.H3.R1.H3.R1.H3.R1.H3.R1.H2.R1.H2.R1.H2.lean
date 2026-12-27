import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s15403 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1107986675215024176) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 99517816152213) (lf 843877) (lf 107214061174830)) (node (lf 13624270987) (lf 1441187619047702576) (lf 15906726093) (lf 954875276826345512)) (node (lf 1237135) (lf 8560262142083443769480) (lf 7986913385) (lf 918834385984782390)) (node (lf 90671650296583557193433100) (lf 65426780905495) (lf 3342663) (lf 9076770936559321677832))) (node (node (node (lf 2483134469) (lf 1071975470918910040) (lf 2483134469) (lf 2483134469)) (lf 101717107957927) (lf 7047258149) (lf 100066497511478)) (node (lf 11745222791) (lf 117111478853765) (lf 7449731119) (lf 819749695416352812)) (node (lf 99517413499013) (lf 130305886871693) (lf 3219847) (lf 117654187327552)) (node (lf 26941189316623) (lf 9076798002144061571222) (lf 3318163) (lf 936845489046159374))) (node (node (lf 4764803079) (lf 12416630964) (lf 7047274535) (lf 963882476215304259)) (node (lf 14161207443) (lf 8486466154191170060422) (lf 1908945) (lf 819750793988456494)) (node (lf 127005875298439) (lf 5839167571) (lf 3227941) (lf 936826796945555464)) (node (lf 8781442908838841073806) (lf 794713) (lf 3309935) (lf 936839992964333604))) (node (node (lf 7305658333200028598407) (lf 4362575925) (lf 9076870068535266164902) (lf 819750793317302312)) (node (lf 10256777044238822162438) (lf 119311039013063) (lf 16443547829) (lf 918833285130879028)) (node (lf 10920688686960707141640) (lf 119311307530437) (lf 3350935) (lf 882806691161735176)) (node (lf 3691421747) (lf 14899888330) (lf 3473791) (lf 9076770951952484466724)))) (node (node (node (node (lf 1597573) (lf 1044949474571255856) (lf 1597573) (lf 1597573)) (lf 134702591025317) (lf 106994141370981130044981282) (lf 95668451147822)) (node (lf 3020005387) (lf 581699) (lf 1941733) (lf 117654187327528)) (node (lf 1826959) (lf 7181279307) (lf 206716105818200) (lf 963870382258569270)) (node (lf 97318390292645) (lf 119311441748119) (lf 3391821) (lf 828759097855049740))) (node (node (node (lf 9463472261) (lf 8560181070686570725444) (lf 9463472261) (lf 9463472261)) (lf 105015777091735) (lf 16443580645) (lf 112155286855744)) (node (lf 3288457225) (lf 8412670172895966150788) (lf 1958125) (lf 954857684640202796)) (node (lf 1026915284114751620) (lf 1062963875027697804) (lf 3449251) (lf 954875276826361932)) (node (lf 91276186993368266130636814) (lf 1777753) (lf 3473761) (lf 9076770939857856561166))) (node (node (lf 4764917767) (lf 1515700) (lf 7986798631) (lf 6443089987)) (node (lf 5704425491) (lf 57729259987013) (lf 7986913395) (lf 954858784151830574)) (node (lf 1035927981061849222) (lf 16309215443) (lf 3326247) (lf 6125057697579801018376)) (node (lf 1450033) (lf 14564376776) (lf 3408249) (lf 114361558663204))) (node (node (lf 335881) (lf 4362592311) (lf 15638257865) (lf 98960341893160)) (node (lf 12282159239) (lf 128106595147913) (lf 974951) (lf 98962489475124)) (node (lf 11745468587) (lf 134704738771141) (lf 3473729) (lf 1044936277747367944)) (node (lf 12282388627) (lf 6510338135) (lf 107213926793256) (lf 972878685722574886)))) (node (node (node (node (lf 1597575) (lf 114362364133444) (lf 1597575) (lf 1597575)) (lf 1098979476296319140) (lf 1925351) (lf 98961281540148)) (node (lf 11610988677) (lf 1630403) (lf 1941677) (lf 7527055302971760164908)) (node (lf 1351843) (lf 1053954476615417994) (lf 1999084) (lf 112155421147200)) (node (lf 97318390243469) (lf 135804250415303) (lf 3391829) (lf 972878683977744396))) (node (node (node (lf 11074117765) (lf 972891882009591878) (lf 11074117765) (lf 11074117765)) (lf 135802102669463) (lf 15906676901) (lf 116553870237760)) (node (lf 149536802717708) (lf 98531217821735768159698950) (lf 16040927409) (lf 954857684640317484)) (node (lf 30239724216359) (lf 61028197556239) (lf 3457297) (lf 117654187327566)) (node (lf 97318524510351) (lf 6510288983) (lf 3195235) (lf 7969786154746709934100))) (node (node (lf 11208302727) (lf 516123) (lf 15638257863) (lf 117654187327555)) (node (lf 12147925125) (lf 57729259986953) (lf 1108019665060905138) (lf 7822338317239982850094)) (node (lf 57727112241189) (lf 64327403610181) (lf 3359023) (lf 8560027915313891016712)) (node (lf 3288719401) (lf 761931) (lf 3506553) (lf 936856485638996004))) (node (node (lf 13422895238) (lf 516151) (lf 15906726091) (lf 100060793061416)) (node (lf 1543675913) (lf 128106595131529) (lf 7986667575) (lf 963869282746941492)) (node (lf 15772016811) (lf 1098997070630109380) (lf 3178821) (lf 7969876220142187741192)) (node (lf 1482805) (lf 778319) (lf 4496818216) (lf 882806693846089776)))) (node (node (node (node (lf 872488965) (lf 118761215950936) (lf 872488965) (lf 872488965)) (lf 1499191) (lf 8929278100447367282850) (lf 98962489499700)) (node (lf 918828891447050372) (lf 97926090784102505085681668) (lf 15906480301) (lf 810742496161595436)) (node (lf 1351717) (lf 12249052438445024641036) (lf 210014103650366) (lf 116553870327872)) (node (lf 1062946280693907596) (lf 135804653068487) (lf 3490135) (lf 6493929531958414721038))) (node (node (node (lf 13221798021) (lf 1044953874765250648) (lf 13221798021) (lf 13221798021)) (lf 9076653869361651925142) (lf 1892455) (lf 6442999872)) (node (lf 10134659219) (lf 127008023044231) (lf 15906709681) (lf 6715425586424339398702)) (node (lf 88859811120685952352403462) (lf 12322920488879339945998) (lf 3424537) (lf 114362363183131)) (node (lf 96218744414351) (lf 6510288981) (lf 3309929) (lf 114361558548502))) (node (node (lf 13355835527) (lf 1564851) (lf 16040911015) (lf 94562295316520)) (node (lf 1237015) (lf 57730333745161) (lf 7852433461) (lf 963865984212058158)) (node (lf 26940786647049) (lf 102762089264516544363790356) (lf 3359031) (lf 828759097586614280)) (node (lf 4362477609) (lf 12765570287955020955674) (lf 3416479) (lf 1062963872275464228))) (node (node (lf 9597722763) (lf 1564847) (lf 1941613) (lf 116553870213160)) (node (lf 153937533648916) (lf 8560262142083443769540) (lf 135805928259766) (lf 954863182198341686)) (node (lf 26941055082509) (lf 1761367) (lf 3162439) (lf 8560181037701221892104)) (node (lf 11363716796102272647188) (lf 1585320401457348696) (lf 954857684640227372) (lf 1044936280431722544))))) (node (node (node (node (node (lf 1106053) (lf 7969876242132420296752) (lf 1106053) (lf 1106053)) (lf 134702322573477) (lf 876645) (lf 95668451000366)) (node (lf 13624500363) (lf 175926223028272) (lf 15906726061) (lf 112156629106728)) (node (lf 1564823) (lf 8560262142083443753096) (lf 7986815065) (lf 954863182198456374)) (node (lf 90673421238059478307651620) (lf 103367511432038939215151174) (lf 3424585) (lf 936826797213990924))) (node (node (node (lf 4630618117) (lf 1108004267937939544) (lf 4630618117) (lf 4630618117)) (lf 101717107957911) (lf 7315693637) (lf 100062001127478)) (node (lf 95667109314694) (lf 8412670172896167502018) (lf 13503516619794991923246) (lf 819749696624312364)) (node (lf 125906229502117) (lf 114912724033677) (lf 3326211) (lf 109957605867592)) (node (lf 61026184060943) (lf 9076770979996205891734) (lf 3375457) (lf 114361558482958))) (node (node (lf 1543626759) (lf 12416630964) (lf 7449927751) (lf 112156629106755)) (node (lf 14161436819) (lf 1035945575395639430) (lf 1908913) (lf 819750796135940142)) (node (lf 819750800901554310) (lf 14430150867) (lf 3162407) (lf 6493920521460625080328)) (node (lf 8781505959783715651726) (lf 729161) (lf 3342703) (lf 828759099465662500))) (node (node (lf 1122313) (lf 4362575917) (lf 1908841) (lf 95661806960680)) (node (lf 12282159251) (lf 114912455614601) (lf 16443416757) (lf 98961281515572)) (node (lf 10920940892388331929608) (lf 134704738771155) (lf 3375425) (lf 891813890416492552)) (node (lf 12282405043) (lf 6510321749) (lf 3506559) (lf 828759099599880230)))) (node (node (node (node (lf 1138823) (lf 1098992670099800112) (lf 1138823) (lf 1138823)) (lf 134702591025301) (lf 1892581) (lf 98960543318068)) (node (lf 5167751181) (lf 614467) (lf 15906676941) (lf 6641611587432091074604)) (node (lf 122058542596238) (lf 15772262603) (lf 206716105719896) (lf 918844280247222336)) (node (lf 97318390292621) (lf 122610110881991) (lf 3457357) (lf 936845488911941644))) (node (node (node (lf 10000343173) (lf 972891881875374148) (lf 10000343173) (lf 10000343173)) (lf 135802505339063) (lf 15638241477) (lf 112163272884288)) (node (lf 3288440841) (lf 1630279) (lf 16040960209) (lf 963864884029161516)) (node (lf 1026919682161262724) (lf 1062962225558880396) (lf 3514795) (lf 954875277631717452)) (node (lf 91277957943850287122169870) (lf 53332287348821) (lf 3490145) (lf 6493929535256949604372))) (node (node (lf 4765048839) (lf 516157) (lf 6912794663) (lf 13087014990)) (node (lf 5704687637) (lf 40136939708425) (lf 16577896691) (lf 963865983540789294)) (node (lf 8486322024707295297670) (lf 14430134419) (lf 3457321) (lf 6493992579054663139336)) (node (lf 35737416622125) (lf 14564360392) (lf 3424633) (lf 972878685588357156))) (node (node (lf 598025) (lf 4362592303) (lf 128108541542600) (lf 98961281417256)) (node (lf 14429642887) (lf 119311039013061) (lf 974935) (lf 900818887963639860)) (node (lf 11611234443) (lf 119311307415701) (lf 3506497) (lf 1107986672530669576)) (node (lf 16308953267) (lf 6510338127) (lf 107214463729704) (lf 1044936279760633894)))) (node (node (node (node (lf 1204363) (lf 1044942878038360132) (lf 1204363) (lf 1204363)) (lf 1098979476296319124) (lf 1990887) (lf 954862082686738484)) (node (lf 13758472325) (lf 1663171) (lf 15906480301) (lf 783720899605282860)) (node (lf 1368227) (lf 1679437) (lf 210014640652382) (lf 954875276826345536)) (node (lf 130303739076749) (lf 119311441649815) (lf 3490133) (lf 1062950676525318156))) (node (node (node (lf 13221601413) (lf 1044949476047650886) (lf 13221601413) (lf 13221601413)) (lf 100617327796375) (lf 16443547845) (lf 117653516083264)) (node (lf 149536802717704) (lf 127008023060679) (lf 1958097) (lf 94564443078700)) (node (lf 88858040197222780681601030) (lf 61028197523471) (lf 3490065) (lf 101166881308699)) (node (lf 105015240155303) (lf 5973401673) (lf 3342691) (lf 114361558532116))) (node (node (lf 13355786375) (lf 417835) (lf 15638257831) (lf 117660831187030)) (node (lf 14295408773) (lf 57730333745221) (lf 2007157) (lf 918829987938271278)) (node (lf 26940786663433) (lf 48933972254741) (lf 3457327) (lf 6494001586253917896712)) (node (lf 4362477615) (lf 761883) (lf 3539321) (lf 936857585150640164))) (node (node (lf 13422895236) (lf 516143) (lf 15906726059) (lf 100062001020968)) (node (lf 5972877333) (lf 128107668971721) (lf 135805995245751) (lf 900819985864589366)) (node (lf 15771984011) (lf 972894631594852500) (lf 3195205) (lf 8560172030501967134728)) (node (lf 64324987297813) (lf 1827031) (lf 810742495423397932) (lf 891813893100847152)))) (node (node (node (node (lf 1409359877) (lf 127557308973160) (lf 1409359877) (lf 1409359877)) (lf 65424633159703) (lf 1876069) (lf 107214464090164)) (node (lf 1171471) (lf 97926681079912863791333380) (lf 1957999) (lf 810742497369554988)) (node (lf 29140078370853) (lf 12249124504285601153036) (lf 1720439936224313406) (lf 117653516173376)) (node (lf 1062944631225090188) (lf 135804116066455) (lf 3359067) (lf 828752500919402510))) (node (node (node (lf 1105927) (lf 1071975472529522776) (lf 1105927) (lf 1105927)) (lf 9076626847213796245654) (lf 7449944167) (lf 13087014976)) (node (lf 12013707411) (lf 1035945575462789314) (lf 1941713) (lf 810743594733699118)) (node (lf 100617059360903) (lf 14027432137) (lf 3522841) (lf 972885277557686299)) (node (lf 105015105872015) (lf 5973385289) (lf 3342697) (lf 1107986673470193686))) (node (node (lf 11208417415) (lf 1564843) (lf 16577781959) (lf 963864884028997672)) (node (lf 5838659603) (lf 12101460469257547055112) (lf 16443662549) (lf 819754092523339828)) (node (lf 57727649128485) (lf 102762974726248130400632852) (lf 3424567) (lf 936845488643506184)) (node (lf 11879702701) (lf 1827027) (lf 3359103) (lf 1071971071530221604))) (node (node (lf 11476770955) (lf 1441187619047702576) (lf 1639370194860736556) (lf 117653516058664)) (node (lf 153937533632520) (lf 7969930299079227113608) (lf 135805928128694) (lf 963870381587300406)) (node (lf 59926672416805) (lf 65426915254343) (lf 3211591) (lf 972891877848842248)) (node (lf 11363716799950764670996) (lf 193520556818524) (lf 963864884029186092) (lf 1062950678941237296))))) (node (node (node (node (node (lf 1138821) (lf 7969885249331675054128) (lf 1138821) (lf 1138821)) (lf 134702322573461) (lf 827459) (lf 954858784151855150)) (node (lf 909820592747806859) (lf 175926223011888) (lf 15906726093) (lf 6443089960)) (node (lf 1826967) (lf 1663051) (lf 7852597337) (lf 100062001217590)) (node (lf 90673421184014633310388236) (lf 103367511432038939215151126) (lf 3457353) (lf 828752500785184780))) (node (node (node (lf 4630683653) (lf 936857587298123844) (lf 4630683653) (lf 4630683653)) (lf 135802102669491) (lf 7852564549) (lf 107214598307894)) (node (lf 1006739465) (lf 8412634141899923931268) (lf 16040943791) (lf 918828887084367916)) (node (lf 810742502000967812) (lf 130305886822541) (lf 3350935) (lf 954873078608461896)) (node (lf 61026049810471) (lf 9076798002144061472918) (lf 3408225) (lf 972878684111962126))) (node (node (lf 4764852231) (lf 12416630964) (lf 7449927719) (lf 116553870327875)) (node (lf 945853788350218387) (lf 1646665) (lf 1712305) (lf 918829986595995694)) (node (lf 1035927981531652258) (lf 16309199059) (lf 3211559) (lf 6493929528659879837704)) (node (lf 8781505959783715618958) (lf 119311441764553) (lf 3482023) (lf 936845490522554404))) (node (node (lf 73735) (lf 4094074925) (lf 7047028777) (lf 963865983540641832)) (node (lf 14429642899) (lf 128107668906183) (lf 1103514964915290292) (lf 954862082686713908)) (node (lf 1400875) (lf 134704470319301) (lf 3408193) (lf 114361558433800)) (node (lf 12148170899) (lf 6510321741) (lf 3539327) (lf 8560081975002093977638)))) (node (node (node (node (lf 1204359) (lf 8560262124484747264048) (lf 1204359) (lf 1204359)) (lf 134702322458773) (lf 1925349) (lf 900818886352986164)) (node (lf 11610988683) (lf 680003) (lf 15906676909) (lf 6715398563727063498796)) (node (lf 303139) (lf 13758980235) (lf 206715971502168) (lf 109956397858880)) (node (lf 95119232770189) (lf 135804653084887) (lf 3359055) (lf 7969786150348663422988))) (node (node (node (lf 11074084997) (lf 1044949475913433156) (lf 11074084997) (lf 11074084997)) (lf 101717107859607) (lf 15638241445) (lf 10939383872)) (node (lf 1225005487863463944) (lf 98531217785703672605851654) (lf 16040960177) (lf 94564442964012)) (node (lf 8412526040113556504708) (lf 1062963875027648652) (lf 3547567) (lf 963882476886474828)) (node (lf 91277957943850287122137102) (lf 5973401685) (lf 3514795) (lf 936838892378947604))) (node (node (lf 9597689991) (lf 499755) (lf 16040927463) (lf 963886874261880899)) (node (lf 12147925139) (lf 57730333745223) (lf 16443662547) (lf 95663954591790)) (node (lf 26940786663461) (lf 8929188018558074372242) (lf 3391789) (lf 828752500516749320)) (node (lf 3288719405) (lf 778333) (lf 3449251) (lf 1044936279626416164))) (node (node (lf 9195012228) (lf 532543) (lf 7449976939) (lf 98962489376808)) (node (lf 14429905047) (lf 128107668906181) (lf 974903) (lf 918833286473154612)) (node (lf 15772000427) (lf 134704738771093) (lf 3522881) (lf 7305793433487435923464)) (node (lf 16308920467) (lf 794719) (lf 107214597963816) (lf 936857585284857894)))) (node (node (node (node (lf 7158066364012550996100) (lf 972886383511928902) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1098977826827436180) (lf 1892547) (lf 963869282075697204)) (node (lf 112711552835717) (lf 1728707) (lf 15906676941) (lf 810742495222071340)) (node (lf 1400995) (lf 59928551661581) (lf 210014640652350) (lf 963882476215304256)) (node (lf 792728653582860428) (lf 135804250415255) (lf 3359063) (lf 1107986672799105036))) (node (node (node (lf 11074183301) (lf 8560262136579375169606) (lf 11074183301) (lf 11074183301)) (lf 105015642742935) (lf 16443547813) (lf 117660831105088)) (node (lf 149536802701320) (lf 118210990497927) (lf 1958065) (lf 954857685445673004)) (node (lf 88859811084653856798556166) (lf 12322920488879339946054) (lf 3522833) (lf 135252279214107)) (node (lf 97318524477583) (lf 729175) (lf 3178857) (lf 936838892513165334))) (node (node (lf 10134610055) (lf 417819) (lf 16577847527) (lf 783720896249823272)) (node (lf 14295670933) (lf 48933166948361) (lf 7852679221) (lf 95663954706478)) (node (lf 57727649128487) (lf 64327135043605) (lf 3375413) (lf 828753600028393480)) (node (lf 3288703017) (lf 778267) (lf 3187075) (lf 972891879727890468))) (node (node (lf 1138699) (lf 12819292335) (lf 16040943819) (lf 112155286831144)) (node (lf 5972877321) (lf 119311039013001) (lf 135805189939383) (lf 918834384642506806)) (node (lf 8633859947400709554314) (lf 1098997070630109332) (lf 3293509) (lf 936857583271591944)) (node (lf 11363716799950764785700) (lf 1585320401457348696) (lf 94568939257900) (lf 114361558761520)))) (node (node (node (node (lf 2483101701) (lf 135253890367606) (lf 2483101701) (lf 2483101701)) (lf 11437512784544503578662) (lf 7852597349) (lf 107214598045750)) (node (lf 5301985295) (lf 97926681115941660810297348) (lf 7449927759) (lf 819749694476828716)) (node (lf 88253503491431971867082756) (lf 114912724082829) (lf 3162371) (lf 6443089984)) (node (lf 1062946280693858444) (lf 9076798002144061571270) (lf 3391835) (lf 936838891976294414))) (node (node (lf 1543577607) (lf 9076653869361651826838) (lf 7986815079) (lf 109957605818435)) (node (lf 14161191059) (lf 963880284776317062) (lf 1941681) (lf 7822230230848925761582)) (node (lf 127005875364007) (lf 14027423944) (lf 3178789) (lf 936825697433911304)) (node (lf 7010555477762724118670) (lf 729173) (lf 3244397) (lf 6494001601647080685604))) (node (node (lf 13355901063) (lf 1466539) (lf 16577781927) (lf 94564442800168)) (node (lf 5838921751) (lf 119310502125765) (lf 16443662517) (lf 7527091336166825705524)) (node (lf 57727112224777) (lf 102762974708232082422267924) (lf 3359035) (lf 7969786148149640167432)) (node (lf 11879694508) (lf 1827019) (lf 3383707) (lf 1098992669294493732))) (node (node (lf 13624254603) (lf 1441187619047702576) (lf 1639370194458083372) (lf 6442975272)) (node (lf 1220749) (lf 8560226109437932765320) (lf 1112522164304265398) (lf 100062001102902)) (node (lf 59926672416781) (lf 48934106488855) (lf 3260743) (lf 1044949471886901256)) (node (lf 101716973740197) (lf 193520556818520) (lf 819750800632234030) (lf 1071957878195994672))))) (node (node (node (node (node (lf 1204357) (lf 972891880533196848) (lf 1204357) (lf 1204357)) (lf 101716973625493) (lf 827427) (lf 963877534318641198)) (node (lf 1155085) (lf 565315) (lf 15906726061) (lf 116554675683368)) (node (lf 1564815) (lf 5302231115) (lf 206716105818216) (lf 954863183003811894)) (node (lf 90673421238059478307602444) (lf 119311441748167) (lf 3539273) (lf 936838891842076684))) (node (node (node (lf 4630814725) (lf 7969885260326791331908) (lf 4630814725) (lf 4630814725)) (lf 105015777091751) (lf 15906709733) (lf 109955995164736)) (node (lf 3288457229) (lf 8412670170696942895236) (lf 16040911023) (lf 94563235004460)) (node (lf 1026919682631049378) (lf 1062963875027697860) (lf 3416479) (lf 963880277863219272)) (node (lf 61026049777679) (lf 9076798001593970114710) (lf 3440993) (lf 972891878251495438))) (node (node (lf 2617434119) (lf 1515702) (lf 7986798663) (lf 10939531342)) (node (lf 1220629) (lf 48933166964805) (lf 1071986469257216176) (lf 95662746632238)) (node (lf 1035923583015338118) (lf 14295916691) (lf 3309863) (lf 7969669054559328321544)) (node (lf 8781505959233624260750) (lf 14564376788) (lf 3252619) (lf 8560081973902582349860))) (node (node (lf 73733) (lf 1564735) (lf 13282128667113555558440) (lf 95663954444328)) (node (lf 118209782145171) (lf 119310502125705) (lf 2023543) (lf 963869282075672628)) (node (lf 3154485291) (lf 117112149942421) (lf 3440961) (lf 972878683709308936)) (node (lf 16308936883) (lf 6241820749) (lf 94568939094056) (lf 114361558679590)))) (node (node (node (node (lf 1335431) (lf 891820490707484740) (lf 1335431) (lf 1335431)) (lf 828761849185206420) (lf 1990885) (lf 918833285130903604)) (node (lf 13758472331) (lf 1614019) (lf 1941709) (lf 783720897457799212)) (node (lf 319523) (lf 15772246155) (lf 2007277) (lf 109957605818432)) (node (lf 130303739125925) (lf 122610110881943) (lf 3457359) (lf 114361558466572))) (node (node (node (lf 13221568645) (lf 8560262135479863541828) (lf 13221568645) (lf 13221568645)) (lf 135802102669479) (lf 15906676933) (lf 13086867520)) (node (lf 149534520999944) (lf 98531217821732469624815622) (lf 1958121) (lf 7822338316140471222316)) (node (lf 1368103) (lf 61028197556295) (lf 3375377) (lf 116554675683406)) (node (lf 97318524510375) (lf 6510288983) (lf 3539297) (lf 828759098391920660))) (node (node (lf 10134560903) (lf 499739) (lf 16577798375) (lf 116554675683395)) (node (lf 14295408787) (lf 48933166964745) (lf 16443662515) (lf 900815589428756526)) (node (lf 22542605918217) (lf 1744981) (lf 3457325) (lf 936838891573641224)) (node (lf 35737416622121) (lf 761939) (lf 3473785) (lf 1062950678135930916))) (node (node (lf 109960357789828) (lf 4228309039) (lf 16040960235) (lf 100059853537320)) (node (lf 963870385950048390) (lf 119310502109321) (lf 7986667575) (lf 98962489589812)) (node (lf 11745452171) (lf 134704470204565) (lf 3547567) (lf 936856483759947784)) (node (lf 8929043885775664726162) (lf 778327) (lf 10939269160) (lf 972891879862108198)))) (node (node (node (node (lf 1089541) (lf 1044943977549987910) (lf 1089541) (lf 1089541)) (lf 1098979476296204436) (lf 1990891) (lf 98966986031156)) (node (lf 13758734477) (lf 1613893) (lf 15906676909) (lf 7527082324569524437036)) (node (lf 1466531) (lf 12249124504285601153092) (lf 210014640521278) (lf 112156629106752)) (node (lf 1062946280693907620) (lf 135804116164807) (lf 3424599) (lf 6493920524759159963662))) (node (node (node (lf 13221666949) (lf 8707908146763358076998) (lf 13221666949) (lf 13221666949)) (lf 7010591510958326464662) (lf 15369543845) (lf 10939531328)) (node (lf 1543675923) (lf 127007083520135) (lf 1941737) (lf 963864884700430380)) (node (lf 88859811120682653817520134) (lf 12322848423038629232654) (lf 3277079) (lf 891820483057057819)) (node (lf 131403519221927) (lf 6510288981) (lf 3211625) (lf 7969786155846221561878))) (node (node (lf 11208351879) (lf 11584834534455200006170) (lf 16040911047) (lf 810742494416699432)) (node (lf 954862087049461892) (lf 57729259970569) (lf 7852564533) (lf 954858784957300782)) (node (lf 57727112241161) (lf 102762974726248130400632900) (lf 3391797) (lf 8560036922513145774088)) (node (lf 4362477613) (lf 680011) (lf 3219847) (lf 1044949473765949476))) (node (node (lf 1006739467) (lf 1564855) (lf 1071986469458493610) (lf 5235015720)) (node (lf 5972860937) (lf 128107668906121) (lf 135805928259798) (lf 100060793143350)) (node (lf 1417261) (lf 1098995421161226388) (lf 3342661) (lf 7969885227341442498568)) (node (lf 11363716799950764785684) (lf 1585320401457348696) (lf 107213926957100) (lf 972878686393663536)))) (node (node (node (node (lf 4630585349) (lf 1044953873154637912) (lf 4630585349) (lf 4630585349)) (lf 11437512784544503578646) (lf 7047258181) (lf 900819985864613942)) (node (lf 11745222795) (lf 117111747322053) (lf 7449927727) (lf 7527091331768779194412)) (node (lf 88255274378863047984037892) (lf 112713566560397) (lf 3195139) (lf 116554675683392)) (node (lf 1433647) (lf 8191327264458147414166) (lf 3440987) (lf 828759097989267470))) (node (node (lf 2617319431) (lf 9076653868811560468630) (lf 7047274567) (lf 954875276826345539)) (node (lf 12013723795) (lf 1035937878814244998) (lf 15906513073) (lf 810743596881182766)) (node (lf 127005338427527) (lf 1728595) (lf 3195173) (lf 6493893499862860808200)) (node (lf 8781505959783715651750) (lf 6510288969) (lf 3285391) (lf 828753601907441700))) (node (node (lf 13356032135) (lf 12752142506) (lf 15503777959) (lf 810743593928343592)) (node (lf 47832446984211) (lf 128106595147973) (lf 16443547861) (lf 819754094670823476)) (node (lf 57727649128457) (lf 102762974726248130400518164) (lf 3391803) (lf 8560081958509419560968)) (node (lf 1466419) (lf 1728715) (lf 3441023) (lf 1107999868549251108))) (node (node (lf 11476787339) (lf 175926223028284) (lf 1941739) (lf 954873077803057192)) (node (lf 1212556) (lf 8560262138234951729288) (lf 135805122822326) (lf 900819987475267638)) (node (lf 59926403915789) (lf 65426781003847) (lf 3293511) (lf 8560262102494514708488)) (node (lf 134702591025331) (lf 193520556802136) (lf 95668450885678) (lf 1098979475960266800))))))
set_option maxRecDepth 524288 in
private def p15403 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x620afc1b702be12e443d415f80ce1f640af81b7836e1f022b8c1010f390d56144821b047a234c113c8c70afd06de1aa87df088e01042e0879d044e17542b888cd0faa06dc2bf87c90b42151c123821911a523363ef844700820a243e482470432234c2a485610b020abc1bc88cc91ab0104054879d0b8323842bf85a10a8e234c10d88ca82bf0d543ef8447008221ec43b815f033e235447887db0afe11b42d085c1094521ee3e280ab0f0e114c3e4887b118b23143da48e1851208f44654397864a0a921aac355072e1f4a43cc31f07c10e5e43c87d511d21f221b0c39707c10d5647087c106aa1f5401f87c906c2091a1aac8e10f820d54479c4c30f890d561aa87c8919704043da436188960a2410c823111a61ed42a4837d0ac21604157435581561e1c054879d00f2112c01f810f089e232c17687d106c20d5409a819f01450d560558787051215142a485d70ac215cc2c0829d055e0de407e84fd06a90d8611888bd0f690bb6147842b05da00cc15282a7063e0d841f0838d079121e6148844f05ca21e2470c113089e2382478c15f11aa1f6c22182ac88470b7c3e884b908461f62477c4250fb923b62eb85b1081123ae089814891d303d42bc87b485bf114416f88e7885611aa472c36f04161392471c0f50fa923863e488df845e052246ec287003e0a72464c28f1191236e1ca887091b305c412f48d785ca0afa466c3c707920d3c17688cc91ab057c0da87db06661e72464c0371191234e087844b026d2346229887a919f0f1c1a7836b119b0a743e848cb802e007c00d87ad0fa20dac147842b11930bb415348a58afe231c09a41b78512111c1bd82ae82bf06dc43b40df81be057c3a7804f114a1ed2450c277114122963e4807305de1f54124801d01e61eb2113c10f1149057e113815e871f03c43d6415f81be1f240af838f0f5a03c43da85790fbe14043ee836901d60f1a2bcc231048d0e3e453851082bf018c231800300221f5418085050fba10cc153836f0a85037e06f874f02be089e02e805911921ed20afc0df0f921d3c1c7815f02ae1f143e080570f3a029412387870276089c11081dd0317062c12f438f8fa610fc23180df05fa1f243e8874f05ae007c143803b071e016c3e085790faa22c43ef84ef0baa15c414e834f079522c61ca83c88af3140c3ef8231048600742a1c0f70f590e3e3e9843f01be1f443a782d7050e00ec3da88cb0f82043c1c785b50baa150c2bc88b101ba0aba465c7b500ae23263ce80a50f0e231607888bb81fa1eb21aac7dd06aa1eb206fc7d101be009401188ba914f000c00687ed86da082c06b40df8fa2014c3e982c9009a1e7402887c1009e1ed43f687d90076229c0aa87c90f8a037c4628786918f16842a3451d87ba0c9a06fc10f050e01dc18a829b0aea15c42d085d50a8e14742bc8001055a0abc06f809d02712316124824703c609dc026804f0006002c085825f07ba062c1938098914f043c16488a7071f0b242334389871e0e241f043a584621f7a1a8c287084a0d4414e43a387460f6c1d248c386860e82460c4cb0866106245fc43306d222622b6c28f0ad922f607880ab11771eb445cc0fd0f0d22de10d88b2803b14143e4820b0fb9006600e80190f0d08f62238381055d08ee11d8259047922d6214846a8087010c03b80009167043c45842c187260b02458c441008e04da457c2f700e522b602c82be90c7017c43148ab87220aea454c02900da002c04c454f8b8a153a453c5b50baa22962a18579026a027444e48a381c602fc450c21504852116115822504bd202e13a8236835721140d547ed887e11043f648098172035a403c0d5042513fe03c809889f713ec20984fe8ab7202c4048505100d087e10f85df09a317342ad4345868a134244fc11502d60052007c00f0831227622582ad85120ab244dc11308b2106244cc28f05de00bc15344ef8512043c2a18579026e13bc157489784ae158c2ee855c8a4f149c2d283f88b971424294c5290b952256143829a912717542bc45258a4a15da08fc10d023d2246027806e899b13341f0488991120fe2447c4df09b61062446c4eb0a25222e1fd88898502221e2d585ad0ad501ce039800300e1148600085210a3d221603e831d0131220e1fd88818a3221fe2ed85a290fb169c29cc5cd0a7121ee089822d029121e61c882c086cb0d941f048778226114c0a3487583d6097a439c03701ad21c605c80ee90df0d0c1f0453f8bae14fa27ec4cb09f921b6228884290d702ec12f4869806a083406b41af836606bc12f42bd85220af2421c291057d163e421858e90cf034c06780148b8f05a40e142c385220b0a0a5c11308be052a2c6c5dd0b1916f62e385bc90cb175c2b9486388be05222cac5dd0b2915362ec854c8b3316b42cc48618a52165a42fc5730bae16da42ec45509f1216e11f825d038d216608a811704bd215e0b4819890ab1264288484784d2211a299c56b016214ae295853290a707dc428c5650aaf17642ab484f85260a541f043ad875a0d041ad484d80ba0afa425c1e3109305a412f484783c2087a2b6c433054d14b6296856c908b154c28c48438b8a1782420c1ab0aa717842e285528aa317742a845db8bba176a41fc281050b176c2ee856285070fac1fd424b850a092c14143ff86160c9a1fec3ff079a0ff241ec2690505) (q (ReplayFast.packedGroup 6 0x1f7c3ee84cb007a1f04220803f01ea1ed411884fd10ba116c3ed87d306f61e7402a88710a8500f622e822f09f9006e26683e101820d3200cc0170e9e006c09983910fbe0e4c3da87c902a61f1428087dd02921f0445b85450bae15cc07887ad06da0f2c16e850f01fa1f443ec878700320a1c20f83150535006e099874f0f9200f409981af0f6a1f243a7801703661f7c21e85010fba101c3e0810f057e1eb4110801b08ae1f6c08083c9078e1e7416e834f034e1f4409a8287083e1524292829c844306bc3da813300ba0b0a0d9c133035e1ed402e87c908b608c427e8871114603ba0d7c1af0fbe1d3c00b85010fba03c415f87ac835f06bc3e0874f026603c43d6801707920b743e88287083e007c00b88cf0aea16842a388b3043213ea0d7c7c90266054c3e281498226017c22f8863028e04de11081ae82671d3c3e980410f92005c21f828902660de4157857f0b42151c0a987c5026e101c3e0810f026a04043ce81a7096a1f6a09bc74f0f92005c3da81370fbe14043ee824904160e3a09bc7b50e9e1f4c02087c9002e10fc144813306f20abc2bf85a10b72151c1c681490f82043c09b821901e21eb4121820b0fba1074233414982a61f14089822f08ba05240a280570366042a203c22d048d0e6611884fa86f7043c03a81a711490d4600b80f50f6a0e6c1a84361899613e21a8c5030fbd00f601f803d02261f02174c38307b2165c2e6859e85bf1f7c00b85010fba082c124403d807e00f43e087b5045a218a15fc36d078d0ac6293859082671f2400b846302661ed41e482fd0af21f7c28087dd06d20f1a14cc5010fbd089e265843311c9054e3a782e902a5086e22e88de82a723143da41338e9e005c23180f10f5a0f2417e836b078d00ee45887de802f1f5c01d84510522005c1628133057e1d3a099c2270fae04cc0a988f282671f5c01d84510522005c16284070266089c10d837b0fbd06861cc83608267089c01f87d70076114400b82c5116a0b7c23587dd0fa2106c213828705aa1f643ea81a102661f120d0c227021e1f5c01d84510522005c16284b10fb622ac222846d0fbe04dc2648549081215842d9413380760a6402c879d002e1f5c16f87d105aa1f54162845108d60a1c20d88b50fba089c01f810f06a206843ef8133089213242a285d70b620ac2203c84d0f690dee47183518fae00ec228829106a2005a113c7d7007611441488017058a089c3e042bf80a60afa1a8c2c511550a6601d8017058a21b43eb422780be0afa0afc3ed110500ee1a8803b0fa60a243eb82990e9e013c028804d0f6a1f043ce810f0896057c226844f0fb61f7c0d383330702086c113415f802e1f5c14c874f0fa6057c3e882c7115e1f52158c409095e12dc1bd42998fa6005c16587d1059e1f541a887d705321eb421287c501e2101c3da42278272089c15843518fa6005c16284230faa0b3c163874f06a21f42211c423084b130c3eb44238fae22bc3a787c5118a1f5c00b82cb0fa20a641bec7ad01e21ed214cc42b05310d46017806e85330dac46440238bba157412b40178fae005c01180590f3a014c3a780a911e5008e00b803b0fae1f4c14487c90532013c028804d0f6a1f043ce844b004622bc3ea837d055e15fc2d08547021e091c10c84230271008e02887c1009a1e743e281a10076013c3da844b021e0a2445787d506fa0abc2bd857f0bae16842b985470272086410d82450fbe113c0af87d101e61eb410587dd06a2008c45c42f1884a22643e842998fae1d3c00b87c905321f043e982f1080e1f1402a879d0076091c10c844b021e108c09c85490ac2160403a88ba8847069c45d440780aa02a43ce437b8fb611b43ec42f191e61ed4174c8bd0e9d08960878219044a04e40cf81dc855b132c27b42998e9e016c3da88e300b61ed43e480f10f5a229c25b851080eb110c19982ac802f1f5c03a874f05d2005a038c02b00dd005e03a874f0fae1f4c14487c9115e01c403687d505e2001c00b802b00521f443d6878706a6108c468837b0f82012c2258407055e1f142bd85d70ae60a6418a84b90fb1108e03a874f0fae01b401587ad115e1f5407987b4880f00a43c380a70ae10ba6148845105d20afa200c36d07950e96079840086f70de41bd83a501dd101614782a688031eb41cbc02b00d90bb612e81bc858300a4036415f85e2239a03ac7d700ea057c16087870156108c3e242c180ea0bb416087b485db21dc03a41b7851e00cc1cb40758fa61f2417687c500d2019c020815f080e10142008403048e092410c84a30f0e02940db879d0f82234c2a485610b020abc46582190082234c2a285d70a3e078c1aa80db0fbe0004115807504be06c405144a38492091c0f18219008203f43d680f10f6a15e411682290fbe1f040c585c111a607743ce8549033e12c42b087db0b860ccc251442586d60db447787d085db02ac3c3887b01561e1c054879d00d2057c3e482ed0fbe23543e0811308a6051c0a481bb837606e4110825e85db106c17687d1084a1f7426588c70f5a03c446548c784160db427248c5815215c245dc4b10fb50896112822b0315057e034815f0f0e02ac479415f82be1f4c46282c1858221ee3ea80f711750b06228829105ca0b020dbc0ab014a1f140db879c90ef114414880f511ae1f520dbc1b510ed057e0af801b1176) (ReplayFast.packedGroup 6 0xcb229dc46905660be2202c433053a1014126c09301fd061e1ef83dd074106160c3824d030914de416877d059620ca229c17b03f5071602c83a681bf10d406f41c1838a096c0e044378a2e10dc2294535850a145a298c4a11082146a092c45d0249149e1a580c48a4b077c12f45238ff6143c3ff451f84ca046c0fd424582760912281c509086e145a280c1e103e913f61f183b707e913be03b843508621442212c3ed0849132627585cb0b4d12e61db835a86370c1c18d4483891a120c20c446b87de11aa258c26d0a2d0e1620e8384895f0f7419444ad885e10121a3c1e9068e0312251c14f0fc911b629685d288d713ac28b445f8a1e065a22bc343073d114e26c8508889b0c1c19c4449875e0ff2222c3f1060e1102221c4a10a31110628c858f067110fe1f8842a887b142421bc5290bbd0d8e1b183e0885b13c428b442b84e2109627685168847114c092441d8b32178a20dc0e107c110262738238880f13940f1825e87b300c403a43a5899e01121cdc035086a083405b4399886e00e40234395882e10342724391841202da1c5c38b070e0f8214ec0370539005e0198016871f0c2c23b438d88be049a1bdc435016d0d56229842d11d6049c05b823d00e90d4621b8074807700b401d434f8026035a1a6c473057d0d161fc81350b490c8e07e8216862307ac1a242f182e2106216fc36f008d0afe03d8128855f08f41234223844603ba154c1e501890a9e22782ac854b07a406242a38f9a1efc0aa87c2853b0dbc2b6429b80a60af214ac3af0fc102161868084852309d442d4257883e119a110c4cb044108c621780248037213c00d422b88860dea00bc28f002d01b6026806c84530a3c460413987de223208ec10d0239043e0878138844b0a24157421b8ade14ea0f7c56f0a6906de2d685aa836716b42c941af8b8a162a0d3c5c50b0905d62e2854a8297171429841498b9a160a09ac5d9026904ce2ec8132828f17642c441438bba050a0a2c5dd0ab1050e2cd83d8826b16741ec41338abe095a096c291115904ae025889c825304540ba41278226051a092c11302890386149831081bf044409640b7822204aa03bc111024d01d608881288093044c0a14047851e0aa2022c11703dd010e14a834c807704440924025851e0a9200ec28f0545006602f814a802f0c8c1524001802e1f4c000801d008a15c200bc019003a005c3ea82e70269005e00e80170a0614143e487df0fba0e6c22d823109f9007600c801d00a200943ea804300760002021c019004a1f5400e80510f6a01243e9803b88be0b9c42140258032007402883a50f6900763da80190f82011c0008053003a0e943ea401d8032011c00082e700e60062000c019002e1f4c00e8001058a0b3416487d50fa222fc3ee85010075000600e80170f9200043ea85030af21f7a000c7c9003a00943e28019048e088c11480b70f82043c15f87ad03661f441a8804f0fa60a240368043005212d43ce87870fb601d403b857b0bae0002012c351002e1f4c21f80250fbe02dc3e0815509de17542da8466816f007420387c8804b1f2400e83950731007600b87d300321ed400e87ad01e61f243ea8025058a0b243e8802f117e1f7428087df07920e34037804d0216096445040258f92091c12481e301c2009413b823e804b1f2406f87c50492091c0f1822b004a1e74021c019009a097c0d88148804b1ed400e87ad0f92006406f87c50492091c0f1822b01c21f0408780f30faa01cc17787d1004a0d4405b80170fa610fc14481330ac2148c2a48043044a1e1a099c7d3051216042bb807505361f6c0d382a681c31ed400e87ad0f9200641238219016e1f4c0d781330afa1f7c2df83810a6e038206fc7b5003a1eb407987d506a21f2405b87d30032086c3e081af026615f43ef85bf070214dc123821901c1007600e80df0fa9007600b801d04921f2206fc1b70f8a00641a8802b002e01b425e80de8533014403641b78fa6005c0db82c5059a0b241a787d4836f1ed43e98017036e1f040aa83550fbe086c20d841d083e0a643ee87d10faa0dbc265801d09c9086e3e9801702aa10fc144821b0ac2152446980dd055e15fc2d085b905e106de3e4801902660b7a064c42f036d000601285730a3e0a74064800086fb013c036423d84ea212a116c02f00d906be00c81330fbe014400b87d3087e0a24157823d06f21ed411681ae86a3006400b841d083e1f7445f87d0869f1f441b583ca8267014409942f1802e10fc17843158ac21522178c15508cd0afe00c802b002e013c05c87ed0fba14043ef823111b50aee1868328854f12b43ec42998032005c20d841f05e108be03680050145069e00c8313062a069c3c3422188aa13da10dc017087e16ec23341b3805e0bbc44841af803203bc003806c834f062c4544153822608bc22e814480331d3c0348018829301fc05141338226086a00cc74f002e006416b87d1051e0b643ea82d10fa60b14099836b006e0a9c20584330fba0aec1c8829882671d3c00b801905b21f5416887d3058a04cc09ac393079104ce1be874e807f169401ec5d90b21006601f803d00321f541a8874e807f1f2401e837900321f543a780170fa60a2421f8041055e15ec2eb85730a0a1f7407b87ad002e140c3ef82270fa2107c00f83bd053900f63e480190faa1d3c00b85030a0a))) (q (ReplayFast.packedGroup 6 0x440d486930d9a09b4203857d0aca159c36c854d0a52061426984e30dae048c1de81e304ee03b42048508830b14440d28479097a1b4c0458789042206120c1c1e30305101e13182808733138c403435384260f64107432384021ab2109c20f086a084a157c26d0d66092c14284428037041400d418384ee060a108c1190645081e02e80ee8303021c07e8180840306ac38e41ff83c616420d4c5bb03521b320c1c21104be04640b28182806b08442188034838f0fc429841a983a6073435641a5891e14420ccc06901f5008e13785db028a0694011419387e6042a0c7c3f301da042a0c5c45d09f104be09781a882eb167412f4163829602d20a9c09d0161017e27683528023004415780110316124402f412587321f1c251875e80bf16ac0c780110a22081c0c984d309c6138410481ff0122091c0cb81c70496158c2ed805f0cce09ac092405f8496159c294856902ea052c13b8047010e058c23184650402017c0a98199080e0f1c1f9810b013602c2203c3a305fe15f4393420184020e661cc815702ba1ef2100c08700c602d20b1c50709ce08fc097806902c5071e08280e901c616c20ccc37d0582014411f418f80220abc008818f0317124412381e304ee062c3a58510831f124400882070e2e1b34139871d013a1284222418987e21102091c2010d85004609181db002105ae1f98652824f04fc0e34011831e216409184910a22138c26e84e10332078c203818904a61f740b580cd0282004420a884f024e041411b41418a9600540a080e9046d066609184910a22138c0e4847d0b6a092c2b185db0e5e092c2b3852909a6066412585670a52134c100813109da1f7c1a9447d8cfa1bf436681310fc9063e09181c904ce09dc13c818f0496158c2ed847d0e5d06660cc86868e5f1ed4361447d824609e424882770392099c0c7824b0ace14a42b185db0a22138c269820108f713b422183538a1208361de872e84031b5c0ccc3bd0ea5063e33e86fd0fc21b32091c18f04f2048c0c7c18f0a1e064c23e819584ba080c0cb4193833a083407f418f8a22063c12e81930f72085a0c9c2010325063e12f818f0421048e13b825b024505860528758824716ac248847b032e06642c985110232048c04380fd09a6138c12587af032a159c3f8852902c219cc34383530ea713b42844161849615a40ba8753025e01a40b04753849615a40a587e30fea02d426081570ff116ae2d5867d03a21b3223dc67d0dfa1b34098847a8327064c07f474b841603fa1ccc74b02a21d4a0cac047073200cc0ca412182421f4a0c4c25f0312083a3f0c1310fc1210627587088f7303f40ca47b38f721d9407887b28eeb0b243ba423783c608da0d6c273035920ce03487588fdb09740ca45158bb614523f2c26f0fc1154e139846a8a37080412f41ad89420fc40d685530a351f8638e87df835a154c22147dd82420344107422f809a08ba3edc04f02151f6602780ee8faf070c0de845900a223aa3eac0690d090eee1dd80fa897309e4424448d891a12e23e9c091032906b625081ac8fa301ac1e180fa8f9311941e1877f09861d72092c4430d09006609280190092016c1d141ad813a06b23c3c1e50172083a2c1c3d50a2d11f62c1825e88f71f8c27681251001100e23e840308f506960d2851483031e1c0c047c5892606723e0c50f03351ed6382844387e2110a2e6c3df065514ae08b85cc84a705b412f421d8a5602ca0d2c253034a08723d6c1e51091174e05085d28f3b034412647878232083a3a7c29f0ac1160e0c685828bbb033406880148bb30a7c19645d782621f8a2eac25d05e1174e04f8014806b0844109803500e90bae19582eb065117360f280148b8b0e4410a45c383b2075c32e452b8a5615aa2dcc1bf0b72070a2e0c16f038d16fe019830285e32164178825e8b77074c0eb86928b6b09ac2da45b980ae23aa2dac2690d85079e0f3825e8b67097c42c816d083116c6427889e8b5b00cc02345ab83b2074c33345a186060be402982c28b3f0a7c193459d80fe04a20fec1fd04bd166e06a80fe840f025c07f82070339166604580b08b2f14b413f4593812e06622c8c27704bd163e06a858b812e03fa2c4c1d904951616100819a8b0703f410744b983b6048c253c169032d12960458546885b1294253841884470f8c25c401d886600720d5c3f1035502fe05f822286a309c421640bb840a02ea16fc43305bd00e601c83508aff034c07f442d87de10b22bec3ef04da13ac29a824a880b098c0eb827a803b101400e457b87da0fe22bcc3f90aef21fc28b437f879e0f3413684eb070a145a09ac37f026915d6134827a817702ec1d242df806e0b7a2a7c3c307820ed4393422b809608aa007c011001d122e20f8894872300c4218819300e90e3621a839080bf017c1c642258a9e15a206fc03501bd0106020822488df11bc44d44818902122c20c44d189a2159a2b9c47507c115c607280eb002915be19d848f06860f1414f853b06e20ffc447456d87460e9c1a183ca8ac30d0c1e2837281bf083406f455f82de070a2aec3e506351566244847f0831152e26e84e1083115261f6842510fe0fe22a3c1d508a301a405a41ab82ce02740d544138826102c27242fb86060bec22882c28357073413984a10355109613884248a8b0ff405881ef83de16ba2a1c0ff053a) (q (ReplayFast.packedGroup 6 0x43a20fc41f05ae2372205c40b09ed15ee1db83e30af515de1f685bb09610fa608d87c2875b0fb42bb42b187c60fa415883ac835307840d445978b2e16ba3aac1b70e970f041fe473d84fe16c62d8856a8e5f0aac19b448587fa221c10f438f890a0e3a24ac4950e4b137c288471f84c209fa1d7c3e9075e0fe236bc273046d110e1398442886f09b421b467f87da22041fc43bf877e0ee433f46b38b46176c21246818866011a02dc05b08c10c9610080a9014e1cf20abc32502ad11de1f283e30d0105ce0b984768d0f1d8416487628597204c16588168b9717043b885cb0efd16ee2dd85e28aef15dc1fd465587da12c2325c3ed04da222a312c887049517be00980070131173e08885ce8bcf09b40af45d985ae20aa2e9c49108b117062e0882f059620d22e7c115032d172e16487768b830b4416b88268b730f941f187128917177407f425784ae217c24541b3836615aa2d6c5e703ae17ba2bcc54b0a2108de1f6857882bb20c441c82d10ef5055e21785ac829f053c0ab815102ba1d520abc74d02ae1efa0a7c7cd0fd6053c3b4405580aa015c11b45938b2616e22ddc1b707f516e62dc81d1039a19622dcc68f03aa198a2dac7b70eba03c43d845b1836e0ff22c9c1d703a6076432a450b8782142a2c8c7f70eb203dc3d74583877e0b6e03582da8aff0874125454d87d20e0a29ac7a50ece02943c8453384da20fc235447b83c211ea0b5c26902d507d600281f488a30fc404e84508a63046c33e4523812215fa268c3f311850e5e1cb802b001a035a265c26103ed128e13082630d35008e2ed8583004511f6273850888f7059c132813288e7124c2c9446585ea01c2228c4a108990d3e002834e887f024407f40c181820f82218c43309c90e6604080e08653004c00680a285f7098410f414183c205020d4c0dd0351087e136827e841b158c2ed846a841314cc125418589a606120fac0030145079604d818f84ee063a0d8c4cb082613e20d4c27109e2087c1a84185823207d20c0c33b0bb105ae42384d104f5058627384b0828309ec094c85103e9037e018837a80bf13b442040358f1e1d9405287a280231e240b0879e8013004421880df04f2216401a81e30012144425e84a90976017c07f80d1019a10740e0820102760e5a02fc0fd0b89002606f8279006a078c12f816f11b200442188859001203fc10580d1019a050420e847b0c75002626980df04f200d40f1825f010e00240d8818f002210c402f824b04da158c2b485db029611ac08bc4510d11017e0d48721030213ac28481630b9d00260048011006a078c1a9820909c2137421880df00be18ec427857d02d5017e0f1827910b20bc4216813d038204040508117047e0b0415381250cfa15f4344400989c2137427184d301be09e401a81e304be05bc46c80110862216404c80e11152118c004800700660bc4216813d00be063c0e083c70986131417d8455057a128c230824b09ce172c2b3405f821204041f0823f09ea010a01ac0110862037c13c824708fa017c2888035097a12a4232825d0b720e6407f405f802210c423e80df04f2216426e84e10a1e10b402f80ff040a034406682f103ca10741cc813f0986131409483290a860f7415b810b08c203ac27d4129802210c402f80ff018e134c271843f0496159c2948539030a08342158473025108363ea820d01f5017e00880870862134c271843f0496159c294812900be1c12094c24b0ad2052c21581290169061635184ed030910fe38f871d0dfa0ef421f850789da10f2251c1a90cfa1f24387447d8c9618ec215862488f7063c2be865288e7022c3804035806a144220ec1090839119607e8391042d0d4e07e835288c7002c001809888b3138c288445587860ef43924415882a11542e08014888b0acc180444182de023c042442b84d220f427683f10a690a1613683f104fe0a14215411784f20fcc08580a1013e1e7408b8015019a149a218c5c3080f101c35641e5802a05bc12f411783ca045c3ce841d909e174a203c1d50cf90e6608980d1019a174c2af81c1027e0052089c115022606fa0bfc7fb0f8605fc3c4437188660caa109c20f042601d21a6c1b910150c8e1a183c5053e0dc2112c0e901c60052108c21100b606f2108c1c3037a116447541a980d219f2094c0690ce5037e00881a90422078c13b81dd04be037c28884bb069a11cc07f8129001601fc1cb82018eb61e84052878a81bf037c1088011044a06a410580ff010e0c8c125856902960e64100824b02c615a21ccc2770cba15f403486b7015a026c0c7422580221a4c3668263035209b413d85690296084413b866700d215f436c818f013602ca108c24701bd080603481ab0d09060e1cb82c101fd06061da872082470d0c1bb8375078a032206fc0110352048c108818103c609dc1cc825f01be14440d28479097a11fc1a6812900fe063c1e3820104d6098c20382250305080638f8717077a022c3c640df824600440d4821102ce08041358263080e15940ee80de881310741c142af86960f820c0c0110352060428884bb097a1fd20c0c0110352048c10881ab0e0a00440d48123042209cc157840709c6134c2b385290ac6176c23d40df89a6153439985230266077c0c080ff0f12037c0bf87c2855f0804108c011055e1ab20c2c4d309c614241de86b48247) (ReplayFast.packedGroup 6 0x48e15981230ca103261a1858709c6116406a859b01920dda091c6390246031c143826d001218640b081b30c9d0586130826d07e60d0c1f08561085e09b438f85630ace176c29c80f90c9203641f88161030d0b6e28b83f10c91048e091863904da002430c864f01960a1c0d9415782ae1442091c63904da0fcc091800909a6186438f85690ace069c294850909ce13b431180ed11860f1416d863c8367098426c81b304fd048e07f81230a210a7e305828705120fe42d285a9007a069c20485830c62189c1a183c507c20a7c2d686288b0f0d0c27180d5078a0dd2217c3c50c790aa61a580e5019a0aa201fc3e5050e0a34145842f062e11e428884d306ae00fc1fe442f828e1d7a0a4c58307fa05242d343e787ca0a1c145858701fd0e0e174864f07ce190a174c3e307ca18fa159c2b305120ba421783828b9f0fe42d7852d051a0a2c1a28251049e09fa2d6c3e507f2169c29c81af0baa0f942e780870b360fe42d7852d0b461634308862f0b59175604380ff018e06642f845cf84c20a34145815304a20d120d7c28705160f940d745b389a613ac284442f90c2169c1fe42b3856618e2023c5b301fe00dc16f8047085e14422c3c087035f06bc18c44098196161a174c2e904a21022174c28d05120a2c1f784eb05d106ce0d9835c8b0f13641ae421b8436161a2e2c45b02590b6e143828905b5103620680e08ac301ac165432388f2134c288416b81ba05aa150c2a10ac10ace1368408853f0a1c144829f06460c2c41382b308311026146828907de13ac204846a8b5b0a24145833686bf0fcc22b435d86ba0f3c1af41fd831a07f22cbc41d021511f623e823e8a8f166c0f180d50b2d07be1fe81ef0a8d165e22c84e30b890f660f183d9042915e6136816704c617a21e8c16903d2065c3ae8031002906260af83d103110e0e1e783cd09d60e0a250c2dd074d057e13984a102bd056e1f2815a8257098c325410f80121baa025c04b021e04aa088c1110eb515c6088857889170444245456f82221772112c111044909a60888268883b044420e44838222120a216c1110859156608885708a9704442ac4527822215ba240c111090112fe088854a88e704443034229822208a220cc1110bed08d60888418802b044400a40f381e603dc3a24233846a08cc12f446f83d2149a167c27504ba07ac237414184c20502151c3ed05450b1e16782c688e30fcc31a441584b61752190c32108e109a622e8414828309a40a0416b84c205aa0e3c273038d06ae0b4847282a7165c1fc402389da008a08ac1e10995044642c827904ee099c25f81ab022a0444248819b0b9e072404381530bfe17f4215860282a716b42f085e5029614b40a9824b0c5916b622185ac897f002430b863704c218240e9827b0ac6176c31041ab897e17d40d5824b0ac615ac2ed81b70e96188632384430c1117d613c88588b5b109431041ab8bea18b40d5885904f217fa25fc5ad03b207542fa44ab895612fc0e0459f87821522253c3ed0a3111b6284846d04950eee19d859e82ab05543a841798f9e1fec0bc8792864b01ac1dd420183b6129a055c201064a1d04055878288df070c23781bc87870b1c3b6415d87860572089c1c3022610721c7c171071d1a1e09f81c903811896312874a8ca707bc0594635869603941d0424d81a60932317c0a7049518ae18680a28c3b0f8c1fc45b38066055c02384330a2111c6238807d01c104d609a85b28af304d42bc452b826a14aa245c1350915177609a85dc844b04d411242f1826a0bc22eac1350ba911be09a846e890704d4241442d826a10b22b8c1350ae1156609a85588adf04d42b74481826a12022a5c1350a95181e09a88668c0304d444f45f7826a223a20cc1350831005609a80148bdb210c20880e08bd7176c22145e9912e09f2116c0530459113607f837306ea00cc219831f004910c612e820e862b055c218851085af1c5c376820d0e590a8e27584b0851f0fbc1a083e307ea168c2ed85950a2e144c1c18251062904d616b83c107fa0a3c42785a30b4a169c2ed81470a520fcc21286350c3a13ac2a985090c0218bc2698135034a14442fb862b08f2022c2ae428f87fa213c2d185db04da11ac21285af0a5a092c147840503a6076415185ed047a17a2151c3f30c0d0a3e13685af0a5a092c13f81d904c217aa09ac277026a05a40ed81090385056e1f683fa829b0a8c147815b029a1faa149c307031309cc250809d031105660ac814d02b61d5a147c7e302a21fe209ac2d7051e04d41f286530c5504d6147849b07da179c0af83fb0c560a4c2d18135031e163404d844d0c5d194e24d83ed04da14642c0c7550bc5058e0b185a8852709b4138861c826b126c2d185a50bb6163428c851304a209b431586350c5e0c1c09a8334851f0a4c14784b309520c9a087c10f0b010b46168876e835f0fdc0d785a88c770db407f461b897a144216bc84f05ae186a165c0fb0a72159c13f421f843e0b2c3b444a78922129a16bc63b07e6194c106c26d0419087e34382d105ae203a106c261041a087a3b8c26d046d0b2616488028b8300fc1ac42cd8b820b3c16c82d510510b1e16382cd0ee51d8e16987788ec30b5c3ba475f8b4a0ff23aec1db10ad186e004861a8b7f00a42df44218842119a3adc45b045116ee170833c862b0cbc0a1410f862a)))) (q (q (ReplayFast.packedGroup 6 0xbf2178c27f008a0aa40f682eb020e011c19180d1040a1374270820b00b2013409a83a3089e0bfc1e0833d10310bae1f9827f0216096c02282a903da0c8c43487c084ff011415480eb020609fc06842d1884a1b02068c0d101fd0ae629b876105a22092068c0d106461804102825e84ff023417841ed819201120b1c2790b2d03960b183fc808b0394022408581d604042ac8601010903962c5809707e6126442a81ed03de03940d582b904fe0f2c175833b07be128419642b988260e540d88229031e18ac195427f87e611c41d088730b9903962c581ed10aa126404b80e510d221cc0ce84c5065907b642a858b07e60d0c291836d07c20c34185855908e6106415c835e808b09fc022416d8d8a0624388404587e60114085818f03da0d0c1f08323048605b41b0841108b603841af808d0c7505b612c852306860fcc26883a7078a0db419e80ff018a02340b6801484ff039407681ed0a4603ac300810304be0e94191416d80a61eca022c10703da148c1a183f307c2020407084170822121c0b682530ae6144413f83290146011402c804d06be0e9c1e2836d108a0c5e19e87b284ff0d0c1f980a1083a076c10081e9037e0d541b084c709a216ec1d341ed84fe0f8c1f28729031207b436842f181221562145c3a706b20e7a141c02b01fd09fe13f83c103da0c5c2d385390b4616340af828b053e0664065837684ff07b41f6828304da162413f826105e10d661d484e70ee10cd6009834b08350a0e2b581b705060cd20f6c16904f20fcc191835904be0e940f680130696139420683e08707109437b43778e32062436442df811a0b7a1acc16904ea21d424882010a2210d4272435789221d7219ac15b07f20edc394432389221442190c3c50679057e388815f0d890c5e1f6815b07f20ee438942f18cbe062433542db8a0e109214fc67708a2198a145c6e10d760a4c37142178862117c10b423d8f2e1e64078873e83df003400180d6835b21f40cc412989b2143208bc1ad0e4204a439881ef0db206ac35b81d7091e0024378824b0aca15a42ab814b022e1444269808701fe031c28f868883df00243788261053d04a60d687210e5a1cc414986d900121bc409486b705f615a40a584a50d1104a613c8261092208040b485110232097c26982fb03be04a20d9c3bd019606ca0d6c1ad03de1d2c2d7852d05b6092a0d6c1ef092214440d6812184021d7406fc12101bd06b60d6862483df08f4355828b034a0f04269871b03120ff436585a30b4a169c2ed85570a52109437d82e90dce0bc406380ff010e07bc33d42f18a3e19ea174c27909a61e7426e84e103c607fc178816f027a089423e428b847a1aac38a815b0b52052c252867a847b08f40d5828a847b0f0424885110e2a0f942a486fb051608043ae823d01bd0b7e048801484471364065822283a3136406584ca835b06b433d81d30cc906b60ec81d10d9504c609881ac85b7075c0ec865a83cf01ac059403f807e23b2089c03f0a41025613c849302d2076c246875d03ce025408942b38926025c257429f84d6074c13d85eb0ac506ae0ed81aa853b07a420e428d893a144c22383348243076c0b48279091a079c0908113885a1eb4089428b8e3606243654289812e1f12095c1d702550a1e0ea83e884ab120c1e8421b8262073c3f141af849208ea0a9c3c102a50526267842d038500fe0a4803f035e0ef432741af829200fc1da8651019218e430c826d05f6158c2ed82db029200fc1d484e709da13440768622834f0fcc2ac810a82af214408a401d84aa00740ab80fe830f023c049801482c310a4213851082930f0401f4123856a0d7a06ac4c5033900fe1598149024600fc32083ed051a0a2c06a864d02c20f8c06383450b16094412785fb0c66075c44440d5807e1904247863308b20b9430a403f87da0f9c01f80c70c9a03540d786148293048c0a4818704360a1c144829d01920ff42d485af034e14b417d85830a4e183214ec3fd018e169401e829f04da16bc296871f0c260fb42d185db0a32126c2c682890516191414e83370886026c302848f071e15c4343824a853f0a1c14683e306b10a762d7852d0b4616342ed826d07da0a2414586450e3e0cdc221861301361814220856e84ab00dc14e84ad0a21086e13680c707da0a1c14682890516086c1f283f50b4616940a18147062e11e428882df0e761cdc39c836d05c20f2a10dc16107fa18fc2d780c90a5a1c7c30741878292031c09183ed030e18a401f86310192182c0d7c3e5050e0a3414583f50b4616940a18557028e093c12a8317064607da0c3c14902460fb406382870512058431885270c4e160c10d87d08293048c0a48187035e032414f83e50c1e0b961308484853f048c1f685ce835f09b407f83ed050e0a34144828b05d2011c1a2867f0e761cdc127849b07960e2c44482e105ca0c840e484c6830f05241f681af0b9e0f8c0c341af87e603fc049808f0ab206942c581490686032426d84df0e9e0f841858235050e0a240d785630ad2176c0d38655084a139c1d382b9002a03140f485830c3d06be136827f0e3e098c2f9414981fe021c1f68287051206bc31481a509a60fcc14f83e30c621d3c0a48626853f0a1c14683f9053e1694064803d06ae18c20c3c3830b1617e4131826d03ae16c41404161850e0a341f185c10c39) (q (ReplayFast.packedGroup 6 0x22606380d3019e03e406c816280cb12440a140018002001c08b83e5007f0ec427587708003041c003811707ca056c2d185a50bb6051c1a88001007e13ac101808b03460f9418d80d508f2116437c403f82b616a40a58547007e1294275867901aa19da01fc6a909d603543534001800e045c0ad85a90296041c0008695094a19a2000c15b0b4e14a429c85a5028e168c2ed83b107ca13ac09c85090a16134c26b84d509b210ec2888489097601dc000810d03e606643e880fb01f2119c033806501b616dc432853f007e044c20f811f0612022418c414383b605a413b875d011a063412f81bd01420f42083c007022e056c2d38529076216cc19140e589a60c8a064c4f1070901060038116806313ac06a402783ae1a7a003c3c10082009c003800f0256098c083869f019203942a44007801e009c0208007025600c4083412b84da0152083c26304c21a5a072c3e30d5d02be03481d505d5009e00780410782001c013819b0de9009e35283c1031e1c4404d809f01420fb41fe85a30b4a16a42d385db0b1a155c01e814b0a7214a401886e104ca02bc2dc8713029e032c11184d903d60c940fd83d70a1a009c1468256815f11cc07f8087013202bc150806b0e15010607283e5008204ac0ad85a30aee139c2f3849b0c4a07240a9824f0b1a0fb400783f3000e09e41f281ff060e050c19f83e1020e04040e1855f02e20382083c3f302160e9c04d810681cb0f94020812b02b616bc29682fb0b46003c1f98007031e03b4018809b0b1a0fb41f28699060e03940a982ab049e0a2c19f814283ff167c350404187ca003c020820307ca0fb41fd85a9029612942cf866e80830fb4003800f00620f941fd85a9029616940a38557031e03b4020820481a303440ff80e08083001c050809f0136003c0c182490082022c25280b10cee19e4334855d019613641328452808311cc07f87b309fe0a8419e4031831e028404f80ed07e609e415481e303fa122c2b7804102c6236401884f5097e0852102c18f07ca001c050800f0d2a0f040c18659049201a40a787670eca0c84354415387da09b40a942038b3e1a720ffc171037d07f613a81e304be05bc46c813d027615c425f848b0ade12241ec41f584e611ea0f6c3df089907ae1de84088097112c02541ad801e045a011c26f004503561d5828e80ff0ec4158405587821cf200cc5930c49001e00783f300aa0d0c06483e101aa09dc076818f000e07d404084ff0146038407f805908fe006422b84010a21015600780d504ee063c0fa84ff01fe015400380d680ab09dc0ff807f0b3a028c23f8055041614420cdc6b307f9035600781ad03d603540cd85e3039a06dc0ad86c483d709b40eb81d30d221a3427683e5075906b6312858101a9068e2cf86f683371a9c0c4868e82e70c3c0b9419580520a0a0c6c1690319064640483a6831b04ec0c6825e805f04f4017418d83d604f412a417786860dca0acc49910aa0e6c0ce402f89ea08ea015c3430056013c037402b805e00ac1b9404f809e014c22b40e781fa004e073846e800f004c0038329034d0556000881b02a21f9a092c069024a05640aa874882bf03f43d9414f81960ee40d683f6823b0b64169876e820f0aac072405d86860e7402e88c281cb0fac183833681ab0e0c0c482d081a311d41cc4085860a1cba022c25d0b0901060f1823e8033035c1e2835e801f0fcc02282a90032025c2c5858f0f3a0214007810b04b6008624c885510d2066a007c04500320aa408380d5008a0aa400c8107012e034402282a90032041c04d80970b1e162c18981f102ee0de4026805709322154102886909ba138410582890986094c00781c9098a053c21c8543058a0c041d4800105d61514010811d0a7a150429f88930b7a16dc0208403084220da06ac79d0b16025c02c86010a36124c0cd401983da057c1f9827f008a0aa406a809102c60634191810b04ce063c046801501fa021c0c88195071a006415a8053062d006600c83a300c2139c03183c107fa03942d181a30a2906561f9810b04b2063c0ca419183da0fcc13f8045055203540488163031a063c04383c1042d06360af8045055203540468091002a0fcc13f816303da026c0838059009a015c1d1839f0692011c19184e1032213e422782ff067a03f40c681fd0f650636043818c8323078c27a8134831b13e410b8247089e053c17f83be82bf011415480d5011a024400a83f304fe058c07e808703da06340c7810b04b2099c023832309ba06540c8839107960ad41d483fd0b4616bc2ed858d0a5a080c17a806103160e9c19f821707da14640d180e502be0a04127806908ee083c1988344841f11dc2a486708347068c14f81d9041d0a7e2dc85490d81085e1fe85a90296168c2c68545015e057c0ec81d3041f11dc2a4866082bf16e40af8069053d080e1d483fd0b46176c10182f7098e126c253420380c2108c17e4195848e083a0c6c0d5008a041c1918195031a080c12f4195808a0c8c27084dd03da011c15480d5011a024400a8057009a041c04d83cb056a0ea407e808705e20bcc2a284910392065410b84b3026a091c27a846085e30bf427084dd0a8a07242878469032a04d2175c65307f9035607f81ed05e20f2c02282a905d6041c023832301a2081443484dd09c204d41aa849101a90d56026805908d2) (ReplayFast.packedGroup 6 0x436740af8b420ad417c4095903e05443f440278002009c3614089839205e40bd817d0f0902161b2807d013101fe00085c280ef0cec0704075823a03bc2ec80e480c7000435685310dd1017e00084a280b7000420340558b2607743ff404b800216ac36686fd0e3a04c433e40458ff214143fb403184c2016a004c0010011009e000870505261c0200fc00100bd003e1918065017612e2003c4190621000600f826d0002098c02a4001803e009c00380010356003c31281d90cad007e1e08031004e000400780070096045c1fe85a30bb60fcc00f824d0ab210940b186db019e004a018c00f000e011401380010356003c00386e50d2a1b8c1f1859f0db600c408b818f013602bc334404587721b9201ec279044a04f4148829d047d003e042800e803f027c220400f801e00040138007034a093426983c104f200f4121801f022e149c1f9886f07fa0c342d381a70ab214e4050808900de03fc18e87b2807b00040078027034a125426d842d04f20e3c20c824d027a012c08b84f5031e03b41f9809f01b608fa007c00f004e123c0d284d307821d2c2d285a7007a14e429480450ea61be2022c0070486009c1f180cb064a0d7407c80fb008a0a5c06c80630676057c196400f8002009c0d581a5000e13bc0078117031e026c1e080750d5202bc33c407580020fb401381ab091e069400384ef001e045c3a5818f01360fcc07685a90296169401e85a30b1a0f04269827507c6032c064835d06b60a5c1eb833f0cee0ce419b849b05560e9c1cf84f30796139419d8161065a131c0e48076801f001c20984d306f201fc15683c70d5201d408d86788003012c013800f034a06b408b8001010b0984095400187e6134c1f68001001e1b1c1e082db07fa1b042d185a50b4e09dc0c780ed0b1a155c294809b0a12139c04a834310de02141d340958d1e099426981f10d920e54065859d0a4a07da025c027034a134c00fc3b109920ff2000c3c10002009c00781a509a6007c08b81ad0a4e0b940c4870d0d4e0b6c03581cd0dee0794175401f804e0694269813880030f040c4802707da003c0f881a509a60e540898117035a000427e83f900961c641e9810d0e06025413b818f03be05d2000c00f0312044c0d6800104e60fb42d185a50b4e16bc2ed8557007a14e4294852d0a320bec24f87190d4e032c0f581290fa2147c00f80fa822701fc106871880ff032c03f401f803e095a03bc0870126023c03b80b081b707a406d411190ea152a07ac261022503be1d480f481ab0f0422a40cd801e1afa064c3e3029d02560e5857880eb13ac14a405b82ae15d2025c4fd0d6101162a486f2807312ec28840218b96032416682c70ec500663c0874707021dda003c027004207c400783c1000e0ff42d3852905d20692003c1f1001e001c050809f0f3a14ac2b780950031001e00383c103e2003c02284bd096a1314220879d06f20f1c04a8279033e016c08584af0a3a06941c7801d007212fc1628075048e04dc10c829102221e9c41d88310fde0ccc025407581fa0d4c21881270a55016e25a84c3012a089412384fb034a0e3c27084bf00ea1e1c077820700b501160f8800f08821e7404a8279034a138426e842d0386070412e841503fa04fc123856f042500fe19987f28033091c109400783e2003c08b800704f20aa43ce841d0882069a000c3130001003e02280190d76009c0078117007e1b0427585470d920354363400f8782003c34780210d920f8c2cf86c1031e026c0578662812313142618154808b011400c81890dc501de04d81a6808b006401380210782011408b827303121c6427583e3046d01160138021001e0f040c4827307da1a9c38c8167039a0f8c27e86d70b3e168c27386f70aa209dc0f1818f01da026c097823e8033063400c826d008a10143458077035901160c680190ac615ac2ed81b705461954212857b022e139c35c86bd01da13441d483fc8043138c0d240198032003c2e983c7004e0c8c27084dd0ba6124404880970b1603340ac80450042130c262825b0c020acc2a18135056e0c0411787da831b074c31241858aae140208ec77b01eb047407240f38b6a03cc3d580f50e8505c624b872482db10640d2415b8cda07843394129877a04a20a9c2fd0791051e1b2832a8287214c083413385da08fa069c55702660594069413989d610f42a9411f84c214ca089c26b039e09f2086c1cb03c215e2072c82d10720b543be40c98b960b341e140418a4611cc1a38014807f0ec41f6827109e201041e78236804f001c01f8117004e16e403bc2a3021a178a013c001000e00fc08b83b100ee032407285d30afa0dfc06e802681cb08341bf80dd0db903261e783cd00821bd203bc001000e045c1d8854700ee13ac151857d041a177c29481d70a12039434b40778762000427580c902261424269807682271744086c1b7089101de35285470dc2144430d8076819301940b6404186a20374064403f821a00fc020410d87da0004003810d022e0ec41d785a30bb616541a886f50a8e13ac23581390e2609441a083450a9a0cbc388410d8002001c08b83af0b46169c2ed852906a21bd40008007022e0ec437084eb0aa6142436284d300ca144430d86a500ef122403b8249050e19d2083c26104f5036e112816281a7065c0c285108123001400180910915))) (q (q (ReplayFast.packedGroup 6 0x12013c3df01fe0c7c18e815306e5007e084802f07be02040518473002a036c0624017834a136c00984f708b60a9c26f824d091e000413b810b07ba0eec002854f079201ac00f806f00421d9c0ae8227002e03fa00fc45b08ba01cc03040198026045c247800104ee002400f810b07ba0eec002854f079201ac00c829b04921d9a00cc0730031007e0d284df049a136c24780270212007c018808100f2051a018c0a3085a00f2017c3bb06c60d9400282bd00de008200fc4df09b6123c00382c306160eec00f836306ca001403784c10041009e02b81ae80270694000818f01da0fcc1a1886f0a4e009c185840102da03fc00984f5038a061a015c3ef09d60ed4281402781da063c1af85c509a100160a8826d021e098438f85630bb60834011815707e6033c002844307e203b40c780c90a2e00bc09684e70ad9008e0048248803f08d4240836507fd00160678151050a05e2000c001001e007c19184d30046092c2b48567029614a40158005018e03fc04380ad00d203dc3a9812680470c8c248812102ea13b4025401f803e032c0f884ef026a090c01180e500c604743cd80690142060c3a6402382ea13b40b381c70219007e015800904da041c2b285690aae052c121802303c2009c00f81d1006204c42cc815e80630fcc0838569029615942ab834307c200c42698115018e03fc04380b08063144430d847f07321e7a013c26d020e15a40a58563028a06942698031018e03fc04380ad01e213b4423402384da041c2b4814b0012017c09b8533032e044c1f881e702f216640bd80670a4e0562007c05b0646003c011820101be0d5a011c0090199003e0f88323001e10fc011837b0401008e007858b037a009c01181d304c20a14077402381ca0a4c086400f8646134c24881c9018e003c07e81cb033a04640c2817501ca07840fc85550bb6110c08640018136000424885110046002402781c90922144404d8035039601fc38f826103a6158c2b281890bb6078427684b107aa034a027c1c9019a00d6100816904f212e421a81488047008c015c009027205f421580d88047124428884d3013600ac063858b01fe10fc04680350046047c0cb81a704f2009a011c26d020e158c13081e1028204641008022803f045c00f816a804710ac01180ee806b03fc046843f013605d40d4811700fe09e40d3402b83e2090c248851109a6001403f81db001e1eba002c26d020e00c413085630286176c0ef84b903b2044a000c001098a00241218005003e13ec40e40058c36002412184d30986072404d83f3005603fc01a83a9000a0f2c1b1836900fa013c0018195012617b410f8151038611b2027c0ff00fa026c05281a6800b03fc1f984c50012186c26180050066013a002c009078a0e541d480ff00ba00140ca809305fa03841c5405d8392017404781a704f2025a02ec0090362090c26980990bde01ec1d2825f04f2009c276846d0a121cd409a813901ca07d42e4403581fe0fcc262861b098600d42df804f0a760c0c05782c0809f013c3408315069221e2027c527010900d601a801d03da0d9201ac177036606c406a81c3104500ae1f980090486131430d84c3013603f402783a900ba0354015803480bb02ec1f98071032a06dc03b853b06c2017440483a080ef06dc1b7822d10120e7a038c44506060d841b7847110e5013e30d80bb001203f41f9824309de130c04d804f09ce01741ca834f00e210040418095006e02940c98393071201dc17e40a584f2077204ac1b71012035c1d3833505ba0b84247832c8107065417381b7032101c629a8471032a035a02ec3f306860db402e83e1074211cc081808304bd013e04d80a509b60db441187cb0a6a21741b0818b08b6013c0388821012a1fa440a82c5045502960f781b110461e54052876b08ca207203fc10d013a0392000c001022e002403f80a9014e007c27d82430f2a20743b58195110a03ac06e87bb020a03043ec40eb82ea075c09b407f8012007c27d82431001000604d818d04f2064c07582110306059400484ef0002016e03f805a8003002412087330f861d64031806904da017c13d8001112d06362c981ab00d200242778241031a1d6404e81ad0bae044a024c19f039e01242eb41e584ba0d320f1c1db0b8d025e04b81dc83b3110c215818882ff103c2054089811205fa099c275026507561608832839b20341648804839709b413980e4830b074c130871f031206142b241c389da05e2066c0cd03a604e20dec15503a603e20d9c81110320b4c40d40cb801204e2003c0070469019e13683bd0196098417d84d9086e06cc2b082cb0ace13a403480670a52095c28641b786860d2c06b418d8256063414380cc835b065414c41ab8256027407d415b823603ec149812a800300040ad410f8002043a0d1c00105ad066e00085aa832f0004384418d80021a4a0c4c0010d8505f600086de82f70004380417980021bfa0bac0010df9057e000872a82b30004383415780021c9a0aac0010e2d0546000870e829f000434d413f80021bb209cc0010dd104de00086a2826b0004356413180021ad2097c0010cd904ae00086668253000432e4127800219ca08ec0010cf9046e000868282270004382410d80021c7207dc0010d0903e600086d281df000436a40e580021b3206cc0010ddd033e00087228193) (ReplayFast.packedGroup 5 0x45c0d1801501161e3a003c4bd0912000413b800900260044167800704be12ac0b780ab032a0892009c00104ee040400981b9027a044200bc0ff001213bc0008017031e03b4050809f002611cc0dd808900b60e5c4198128802f00242778117002e00560a7820d0269004e008809f0142000413b8009001a13bc07f80d1021211cc1f080bd002a065400984cd082613942a58161024a04a400bc2490111004e28884a9003a06fa008c00104ee00240c980070266070425482210a21001e09d818300b609240084003801a000402380030026005c003808d0081001e00680030026005c0198047000209dc00484ff013217bc085819300f603f41ed811704be001c288861b06ea122411882cf05de164c11e824903aa06aa003c00110ea011c21983690042007c00d813d085a152c0b9800680430004156884504d2164c1da857d00fe1e9200fc1af0001006e2c983b509d615f403f87a8802f00cc023800104ee002407180ed044a0b7c03c807d00f613bc12f8233017e005c0828364802f0004288861b091212dc167814d02b5004e001800d008e000413b80ff08e60dbc1b3836b006e144430d8039096e12a4009810106fa02aa009c323001604242af85930ab5002e1f080810215000e00680470012002c00180ff06de0d9c1b583230a22186c01c847f096e12a407083e1021202ac02881c1033609240228054800700040748003008e118c032832302e20da401281230646134c0e5802b022d00360008277001206940098413072a005c0f780e901fe162c006801b062a08a42678875047208fc12282be803700240f7848f064e131426084b3067600141e580d50036014c028804d039a07042c9401b80b603ca006c0e9000600341ca827707ba0c7c18e81630216167402c804d10ea13940b0801985fa0ae40024017801206940098413000209dc00b83df07ba0c3400f82ad003203fc00d886b017207a4085823f0372028a00cc093030e089400c401f8026005c186800104ee00240c780ed0146007c0738186803f000407f801b10d6007612481e4803703fc0d28413091e00544398195065a130419d80050796210c0104017891e0694004801707e60abc266818706e2139200bc009034a0e542098001055a069413b801b002e042c1f084cd008602f406180ff0b16097c11f81b9057d005e1ed8017030e006607e82a4802f123c257832b06760072009c48f034a00041268013002e03a40718225030e0aec18684c1020a00ba00bc013049a069426d848f0002006427b82a708b6005c00f804d004e0eec00283c9004204241b240278026123c0d2802701fa0dbc1b681810042)) (q (ReplayFast.packedGroup 4 0x3c3fa84c301da0fcc13b80030c3600640088387078a0e2c0058012802b01cc00a833d04921d92002c117002e01a4124801b00e600141e487668037005c124800700d2045c00784eb0eca1fd440e8195035a05fc05b8090802f045c08e800f0af9001e19d800f002e00742628007096612ec42b80870412026c00d400780120cec0078017049615a40a584b3098a007412487fd000e021c07e88a908c602c42c881d505c200fc07d401d898a002419d800f002e007406c80ef01f603d403485690ace052c29c80b3016a026c043801f031e045c07f80c7076a066200fc0fb0482044c024875900a2086a00ec33b0012003c00b801f023603e400e8069013a087200fc0090676003c00b802100d204bc095826104d609ec00f85628043003c01080230eb1008619d800f002e0b8c2bf80230fe60ccc25987fc802f04740aa810d00d2005c03f80e5016614bc00fc58d08a1005e00484c5049209e408e80690eb2007c03281690fae097c00b806c803f04e408e813500760a1a00ec13f01ea03e200dc27903c5003e0cd800f00ca016a00bc029005a1fb2002c3b300090056035800480270e54070401180ea0c0c002400780020024006800301fe001c2888017098613141248011031e03b4050809f036a060c239823b00320e5407081a08023) (ReplayFast.packedGroup 0 0xd00120004002818f0006065403640038002001400a80070492)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15403 : (runProg 6 (evenMask 217) (s15403,get4 s15403 0) p15403).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h8 h12 h28 h40 h60 h63 h64 h72 h76 h78 h79 h80 h84 h103 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u126 := (R u128 (R (R (R (R Z3313 u96 96) u112 112) u124 124) u127 127) 128)
  have u120 := (R u128 (R (R (R (R Z3315 u96 96) u112 112) u124 124) u127 127) 128)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u56 := (R u120 Z2840 120)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s15403 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z7641 u28 28),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1341,(R u49 Z2490 49),(R Z4380 u96 96)⟩,⟨(R u65 Z233 65),(R (R Z1630 u16 16) u64 64),(R u120 Z2763 120),(R Z5383 u84 84)⟩,⟨(R u80 (R u79 Z755 79) 80),Z1869,(R u60 Z3054 60),(R Z5675 u112 112)⟩,⟨Z1116,Z2209,Z3651,Z6867⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z7714 u28 28),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1388,(R u49 Z2526 49),(R Z4482 u103 103)⟩,⟨(R u79 Z343 79),Z1753,(R u63 Z2807 63),(R Z5446 u103 103)⟩,⟨Z926,Z1960,Z3320,(R (R Z5738 u96 96) u112 112)⟩,⟨Z1154,Z2238,Z3756,(R Z7110 u40 40)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1460 u76 76) u84 84) u96 96),(R u49 Z2579 49),Z4599⟩,⟨(R u65 Z447 65),Z1815,(R u128 (R u120 Z2883 120) 128),(R Z5521 u96 96)⟩,⟨Z982,(R u45 Z2084 45),Z3491,(R Z6740 u40 40)⟩,⟨Z1197,(R u60 (R u12 Z2261 12) 60),Z3824,(R Z7493 u40 40)⟩⟩,⟨⟨Z139,(R u29 Z1501 29),Z2626,(R Z5328 u84 84)⟩,⟨(R Z538 u15 15),Z1849,(R u126 Z2990 126),(R Z5599 u96 96)⟩,⟨(R Z1010 u28 28),Z2164,Z3613,(R Z6829 u28 28)⟩,⟨(R u29 Z1255 29),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z3884,Z7550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7661 u40 40),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1348,(R u49 Z2505 49),(R Z4402 u112 112)⟩,⟨(R u8 Z250 8),(R u49 (R u1 Z1675 1) 49),(R u126 (R u120 Z2771 120) 126),(R (R Z5403 u84 84) u112 112)⟩,⟨(R u80 (R u79 Z759 79) 80),(R u45 Z1879 45),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R Z5693 u112 112)⟩,⟨Z1122,Z2219,Z3672,(R Z6971 u28 28)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7735,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1392,(R u113 Z2550 113),(R Z4519 u96 96)⟩,⟨(R u8 Z359 8),Z1763,(R u128 (R u120 Z2868 120) 128),(R Z5457 u96 96)⟩,⟨(R Z932 u84 84),(R Z1974 u110 110),Z3333,(R Z5789 u103 103)⟩,⟨Z1169,Z2242,Z3761,Z7156⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R (R Z1465 u76 76) u84 84) u96 96) u124 124),(R u49 Z2590 49),(R (R Z4631 u103 103) u112 112)⟩,⟨(R u12 Z463 12),Z1821,(R u49 Z2895 49),(R Z5535 u96 96)⟩,⟨(R Z986 u84 84),(R u109 Z2121 109),Z3506,Z6793⟩,⟨Z1201,(R (R (R Z2293 u76 76) u112 112) u124 124),Z3859,(R (R Z7514 u28 28) u40 40)⟩⟩,⟨⟨(R u12 (R u8 Z158 8) 12),(R u29 Z1554 29),(R u120 Z2660 120),(R (R Z5341 u84 84) u96 96)⟩,⟨(R u79 Z555 79),Z1854,(R u63 (R u60 Z3004 60) 63),(R (R Z5603 u96 96) u112 112)⟩,⟨(R u93 Z1070 93),Z2176,Z3617,(R Z6833 u28 28)⟩,⟨(R u93 Z1292 93),(R u45 Z2383 45),(R Z4256 u84 84),(R Z7581 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7689 u28 28) u40 40),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1355 u94 94),(R u113 Z2511 113),(R Z4439 u103 103)⟩,⟨(R u78 Z290 78),(R u113 (R u65 Z1701 65) 113),(R u126 (R u120 Z2775 120) 126),Z5422⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z1920 u103 103),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R (R Z5717 u96 96) u103 103)⟩,⟨Z1133,Z2223,Z3708,(R Z6985 u28 28)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7769 u40 40),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1396,(R u113 Z2555 113),(R Z4527 u96 96)⟩,⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z1791,(R u120 Z2873 120),(R Z5481 u103 103)⟩,⟨Z941,Z1993,Z3395,(R (R Z5823 u103 103) u112 112)⟩,⟨Z1177,(R u12 Z2249 12),Z3767,Z7231⟩⟩,⟨⟨(R u65 Z117 65),(R u29 Z1475 29),(R u113 Z2604 113),(R Z4675 u112 112)⟩,⟨(R u78 Z502 78),Z1828,(R Z2942 u125 125),Z5552⟩,⟨Z993,Z2150,Z3536,Z6800⟩,⟨(R u8 Z1207 8),(R u45 Z2299 45),Z3863,(R Z7523 u40 40)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R u63 (R u29 Z1566 29) 63),(R u113 Z2713 113),(R (R Z5355 u84 84) u103 103)⟩,⟨(R u12 Z567 12),Z1860,(R u63 Z3018 63),(R Z5638 u112 112)⟩,⟨(R u93 Z1083 93),(R Z2183 u110 110),Z3632,Z6841⟩,⟨Z1307,(R u63 (R u45 Z2396 45) 63),(R (R Z4271 u84 84) u96 96),(R Z7633 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7705 u28 28) u40 40),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1360,(R u113 Z2521 113),(R Z4451 u112 112)⟩,⟨(R Z296 u72 72),Z1734,(R u126 Z2780 126),(R Z5435 u103 103)⟩,⟨Z883,(R Z1946 u40 40),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z5725 u96 96) u103 103)⟩,⟨(R Z1145 u94 94),Z2232,Z3722,Z7056⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7797 u40 40),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1409,Z2575,(R (R Z4535 u96 96) u112 112)⟩,⟨(R u65 Z434 65),Z1811,(R u120 Z2879 120),Z5509⟩,⟨Z962,(R Z2001 u40 40),Z3434,(R Z6537 u40 40)⟩,⟨Z1186,(R u12 Z2255 12),Z3799,(R (R Z7345 u28 28) u40 40)⟩⟩,⟨⟨(R u65 Z127 65),(R u93 Z1489 93),(R u113 Z2614 113),(R (R Z5316 u84 84) u96 96)⟩,⟨Z512,Z1838,(R u60 Z2962 60),(R Z5572 u112 112)⟩,⟨Z1001,Z2158,Z3572,(R Z6818 u28 28)⟩,⟨(R u8 Z1218 8),(R (R u45 Z2312 45) u61 61),Z3875,(R Z7541 u40 40)⟩⟩,⟨⟨(R u65 Z221 65),(R u93 (R u79 Z1593 79) 93),Z2734,(R (R Z5366 u84 84) u96 96)⟩,⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z1865,(R (R Z3047 u124 124) u127 127),(R Z5656 u96 96)⟩,⟨Z1107,Z2189,Z3642,Z6850⟩,⟨(R Z1331 u28 28),(R (R Z2458 u16 16) u64 64),Z4343,(R Z7637 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z7645,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1342,(R u49 Z2491 49),(R Z4390 u103 103)⟩,⟨(R u65 Z239 65),(R (R (R Z1631 u16 16) u28 28) u64 64),(R u120 Z2764 120),(R (R Z5385 u84 84) u112 112)⟩,⟨(R u80 (R u79 Z756 79) 80),Z1870,(R u60 Z3060 60),(R Z5680 u103 103)⟩,⟨Z1117,Z2210,Z3654,(R Z6893 u40 40)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z7716 u28 28),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1389,(R u49 Z2528 49),(R Z4495 u112 112)⟩,⟨(R (R Z349 u72 72) u103 103),Z1759,(R Z2810 u56 56),(R Z5449 u112 112)⟩,⟨Z927,Z1963,Z3327,(R (R Z5763 u103 103) u112 112)⟩,⟨Z1158,Z2239,Z3758,(R (R Z7120 u28 28) u40 40)⟩⟩,⟨⟨(R u1 Z99 1),(R (R (R Z1462 u76 76) u96 96) u124 124),(R u49 Z2587 49),(R Z4603 u112 112)⟩,⟨(R u65 Z452 65),(R Z1817 u103 103),(R u128 (R u120 Z2884 120) 128),(R Z5527 u112 112)⟩,⟨(R Z983 u84 84),(R u109 Z2110 109),Z3498,Z6752⟩,⟨Z1198,(R u60 (R u12 Z2262 12) 60),Z3825,(R Z7501 u28 28)⟩⟩,⟨⟨Z141,(R u29 Z1502 29),Z2628,(R (R Z5329 u84 84) u96 96)⟩,⟨(R u79 Z550 79),Z1851,(R u126 Z2991 126),(R (R Z5600 u96 96) u103 103)⟩,⟨(R Z1014 u28 28),Z2165,Z3614,(R Z6830 u28 28)⟩,⟨(R u93 Z1281 93),(R u45 Z2330 45),Z3885,(R Z7567 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7664 u40 40),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1349,(R u113 Z2506 113),(R Z4427 u96 96)⟩,⟨(R u8 Z263 8),(R u49 (R u1 Z1678 1) 49),(R u120 Z2772 120),Z5418⟩,⟨(R u79 (R Z776 u77 77) 79),(R u109 Z1905 109),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R Z5708 u96 96)⟩,⟨Z1124,Z2220,Z3675,(R Z6974 u40 40)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7741 u40 40),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1393,(R u113 Z2551 113),(R Z4520 u96 96)⟩,⟨(R u8 Z365 8),Z1765,(R u120 Z2869 120),(R Z5458 u96 96)⟩,⟨(R Z933 u84 84),(R Z1975 u110 110),Z3337,(R Z5797 u112 112)⟩,⟨Z1172,Z2243,Z3762,Z7176⟩⟩,⟨⟨(R u1 Z104 1),(R u29 Z1468 29),(R u49 Z2591 49),(R (R Z4632 u103 103) u112 112)⟩,⟨(R u12 Z475 12),Z1822,(R u113 Z2921 113),(R Z5536 u96 96)⟩,⟨Z988,(R u109 Z2122 109),Z3512,Z6794⟩,⟨Z1203,(R (R (R Z2294 u76 76) u112 112) u124 124),Z3860,(R Z7515 u28 28)⟩⟩,⟨⟨(R u12 (R u8 Z159 8) 12),(R u29 Z1555 29),(R (R Z2678 u84 84) u124 124),(R (R Z5344 u84 84) u103 103)⟩,⟨(R u79 Z556 79),Z1855,(R u63 (R u60 Z3005 60) 63),(R Z5612 u112 112)⟩,⟨(R u93 Z1076 93),Z2177,Z3618,(R Z6837 u28 28)⟩,⟨(R u93 Z1293 93),(R u45 Z2384 45),(R Z4264 u84 84),(R Z7582 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7691 u28 28),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1356 u94 94),(R u113 Z2512 113),Z4443⟩,⟨(R u78 Z291 78),(R u113 (R u65 Z1704 65) 113),(R u120 Z2776 120),(R Z5426 u112 112)⟩,⟨(R u113 (R u65 Z872 65) 113),Z1924,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z5718 u96 96)⟩,⟨Z1140,Z2224,Z3713,(R Z6987 u28 28)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7770 u40 40),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1400,(R u113 Z2556 113),(R Z4531 u96 96)⟩,⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z1799,(R u128 (R u120 Z2874 120) 128),(R (R Z5483 u103 103) u112 112)⟩,⟨Z957,Z1996,Z3397,(R Z6449 u28 28)⟩,⟨Z1179,(R u60 Z2250 60),Z3774,(R (R Z7240 u28 28) u40 40)⟩⟩,⟨⟨(R u65 Z118 65),(R u29 Z1477 29),(R u113 Z2605 113),(R Z4676 u112 112)⟩,⟨(R u78 Z503 78),Z1832,Z2946,(R Z5554 u112 112)⟩,⟨Z995,Z2151,Z3540,Z6806⟩,⟨(R u8 Z1209 8),(R u45 Z2301 45),Z3864,(R Z7531 u40 40)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R u63 (R u29 Z1568 29) 63),(R u113 Z2714 113),(R (R Z5358 u84 84) u112 112)⟩,⟨(R u12 Z569 12),Z1861,Z3041,(R Z5653 u96 96)⟩,⟨(R u93 Z1088 93),(R Z2184 u110 110),Z3633,Z6842⟩,⟨Z1327,(R u109 (R u79 Z2421 79) 109),Z4319,(R Z7634 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z7706 u28 28) u40 40),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1380,Z2522,(R Z4452 u112 112)⟩,⟨Z300,Z1735,Z2787,(R Z5438 u112 112)⟩,⟨Z894,(R Z1948 u40 40),(R u63 (R Z3237 u61 61) 63),(R (R Z5726 u96 96) u103 103)⟩,⟨(R Z1146 u94 94),Z2235,Z3733,(R Z7084 u28 28)⟩⟩,⟨⟨⟨Z88,(R Z7799 u40 40),Z88,Z88⟩,Z1410,(R u49 Z2576 49),(R (R Z4536 u96 96) u112 112)⟩,⟨(R u65 Z440 65),(R Z1812 u103 103),(R u128 (R u120 Z2880 120) 128),(R Z5510 u96 96)⟩,⟨Z979,(R u120 Z2068 120),Z3439,Z6541⟩,⟨Z1191,(R u12 Z2257 12),Z3800,(R Z7351 u28 28)⟩⟩,⟨⟨(R u65 Z128 65),(R u93 Z1490 93),(R u113 Z2615 113),(R Z5321 u84 84)⟩,⟨(R u12 Z516 12),(R Z1840 u40 40),(R u126 Z2978 126),(R Z5587 u96 96)⟩,⟨Z1002,Z2159,Z3575,(R Z6821 u40 40)⟩,⟨(R u120 Z1231 120),(R u109 Z2318 109),Z3880,(R Z7542 u40 40)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1627 u16 16) u28 28),(R (R Z2758 u56 56) u62 62),(R (R Z5367 u84 84) u96 96)⟩,⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z1866,(R (R Z3048 u124 124) u127 127),(R Z5657 u96 96)⟩,⟨Z1108,Z2197,Z3644,(R Z6856 u40 40)⟩,⟨(R Z1333 u28 28),(R (R (R Z2459 u16 16) u40 40) u64 64),Z4347,(R Z7638 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z7653,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1343,(R u49 Z2493 49),Z4395⟩,⟨(R Z244 u77 77),(R (R (R Z1632 u16 16) u28 28) u64 64),(R u126 Z2768 126),(R (R (R Z5392 u84 84) u103 103) u112 112)⟩,⟨(R u80 (R u79 Z757 79) 80),Z1871,(R u60 Z3066 60),(R (R Z5682 u103 103) u112 112)⟩,⟨Z1118,Z2212,Z3656,(R Z6948 u28 28)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7733 u40 40),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1390,(R u49 Z2530 49),(R Z4496 u112 112)⟩,⟨(R u8 Z354 8),Z1761,(R u120 Z2817 120),(R Z5455 u96 96)⟩,⟨(R Z930 u84 84),Z1969,Z3328,(R Z5769 u112 112)⟩,⟨Z1161,Z2240,Z3759,(R Z7121 u28 28)⟩⟩,⟨⟨(R u1 Z101 1),(R (R (R Z1463 u76 76) u84 84) u124 124),(R u49 Z2588 49),(R Z4623 u103 103)⟩,⟨(R Z455 u77 77),Z1818,(R u128 (R u120 Z2886 120) 128),(R Z5533 u96 96)⟩,⟨(R Z984 u84 84),(R u109 Z2115 109),Z3500,Z6767⟩,⟨Z1199,Z2270,Z3830,(R Z7504 u40 40)⟩⟩,⟨⟨(R u12 (R u8 Z146 8) 12),(R u29 Z1505 29),(R u60 Z2648 60),(R Z5334 u84 84)⟩,⟨(R u79 Z551 79),Z1852,(R Z2996 u124 124),(R Z5601 u96 96)⟩,⟨Z1042,Z2170,Z3615,(R (R Z6831 u28 28) u40 40)⟩,⟨(R u93 Z1286 93),(R u45 Z2331 45),Z3886,Z7572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7667,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1353,(R u113 Z2507 113),Z4431⟩,⟨(R u78 Z281 78),(R u49 (R u1 Z1679 1) 49),(R u120 Z2773 120),Z5419⟩,⟨(R u49 (R u1 Z840 1) 49),(R u109 Z1906 109),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R Z5709 u96 96) u103 103)⟩,⟨Z1127,Z2221,Z3680,Z6975⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7742 u40 40),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1394,(R u113 Z2552 113),(R (R Z4522 u96 96) u103 103)⟩,⟨(R (R u8 Z374 8) u16 16),Z1788,(R u120 Z2870 120),(R (R Z5459 u96 96) u112 112)⟩,⟨Z934,(R Z1976 u110 110),Z3339,(R Z5802 u112 112)⟩,⟨Z1173,(R u60 Z2245 60),Z3763,(R Z7207 u40 40)⟩⟩,⟨⟨(R u65 Z115 65),(R u29 Z1470 29),(R u113 Z2602 113),Z4651⟩,⟨(R u78 Z491 78),Z1826,(R u113 Z2927 113),(R (R Z5537 u96 96) u112 112)⟩,⟨Z990,Z2133,Z3528,(R Z6795 u28 28)⟩,⟨(R u8 Z1204 8),(R u45 Z2297 45),Z3861,(R Z7516 u28 28)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R u63 (R u29 Z1557 29) 63),(R u49 Z2682 49),(R (R Z5347 u84 84) u112 112)⟩,⟨(R u79 Z557 79),Z1858,(R u63 (R u60 Z3006 60) 63),(R Z5620 u112 112)⟩,⟨(R u93 Z1077 93),Z2178,Z3619,Z6839⟩,⟨(R u93 Z1299 93),(R u63 (R u45 Z2385 45) 63),(R Z4268 u84 84),(R Z7597 u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z7698 u28 28),(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1358 u94 94),(R u113 Z2513 113),Z4447⟩,⟨Z292,(R u113 (R u65 Z1705 65) 113),(R u126 Z2777 126),(R Z5432 u96 96)⟩,⟨(R u113 (R u65 Z875 65) 113),Z1943,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z5719 u96 96)⟩,⟨(R Z1142 u94 94),Z2225,Z3716,(R Z6990 u28 28)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7776,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1403,(R u113 Z2557 113),(R Z4532 u96 96)⟩,⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z1800,(R u128 (R u120 Z2875 120) 128),(R Z5489 u112 112)⟩,⟨Z959,(R Z1998 u40 40),Z3399,(R Z6525 u28 28)⟩,⟨Z1180,(R u60 (R u12 Z2252 12) 60),Z3793,(R Z7312 u40 40)⟩⟩,⟨⟨(R u65 Z125 65),(R u29 Z1478 29),(R u113 Z2612 113),(R Z5313 u84 84)⟩,⟨(R u78 Z504 78),Z1833,(R u60 Z2950 60),(R (R Z5561 u103 103) u112 112)⟩,⟨Z996,Z2156,Z3563,(R Z6807 u28 28)⟩,⟨(R u8 Z1213 8),(R u45 Z2305 45),Z3866,(R Z7539 u40 40)⟩⟩,⟨⟨Z194,(R u93 Z1590 93),(R u113 Z2719 113),(R (R Z5364 u84 84) u96 96)⟩,⟨(R u12 Z574 12),Z1862,Z3045,(R Z5654 u96 96)⟩,⟨Z1091,(R Z2185 u110 110),Z3639,(R Z6848 u40 40)⟩,⟨(R Z1329 u28 28),(R (R Z2456 u40 40) u64 64),(R Z4326 u96 96),(R (R Z7635 u28 28) u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z7710 u28 28) u40 40),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1382 u28 28),(R u49 Z2524 49),(R Z4472 u96 96)⟩,⟨(R u8 Z310 8),Z1736,(R u63 Z2804 63),(R Z5443 u96 96)⟩,⟨Z904,Z1954,Z3317,(R (R (R Z5727 u96 96) u103 103) u112 112)⟩,⟨(R Z1147 u94 94),Z2236,Z3735,(R Z7087 u40 40)⟩⟩,⟨⟨(R u1 Z90 1),Z1411,(R u49 Z2577 49),(R Z4571 u112 112)⟩,⟨(R u65 Z441 65),(R Z1813 u103 103),(R u128 (R u120 Z2881 120) 128),Z5514⟩,⟨Z980,(R (R (R Z2078 u72 72) u103 103) u112 112),Z3488,(R Z6723 u40 40)⟩,⟨Z1195,(R u60 (R u12 Z2258 12) 60),Z3813,Z7489⟩⟩,⟨⟨(R u65 Z129 65),(R u93 Z1493 93),(R u113 Z2616 113),(R (R Z5322 u84 84) u112 112)⟩,⟨(R u12 Z522 12),Z1846,(R u126 Z2979 126),Z5589⟩,⟨Z1005,Z2160,Z3589,Z6822⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),(R u109 Z2319 109),Z3881,(R Z7543 u40 40)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1628 u28 28) u64 64),(R (R Z2760 u56 56) u62 62),(R (R (R Z5368 u84 84) u96 96) u112 112)⟩,⟨(R u80 (R u78 Z708 78) 80),Z1867,(R Z3049 u124 124),(R (R Z5658 u96 96) u112 112)⟩,⟨Z1111,Z2198,Z3647,(R Z6857 u40 40)⟩,⟨Z1335,(R (R (R Z2460 u16 16) u40 40) u64 64),Z4374,(R Z7639 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z7660 u40 40),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1347,(R u49 Z2494 49),Z4400⟩,⟨Z247,(R u49 (R u1 Z1669 1) 49),(R u126 Z2769 126),(R (R Z5398 u84 84) u112 112)⟩,⟨(R u80 (R u79 Z758 79) 80),(R u45 Z1873 45),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R Z5688 u112 112)⟩,⟨Z1121,Z2217,Z3660,(R Z6951 u40 40)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7734,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1391,(R u113 Z2549 113),(R Z4515 u96 96)⟩,⟨(R u8 Z356 8),Z1762,(R u120 Z2820 120),(R (R Z5456 u96 96) u103 103)⟩,⟨(R Z931 u84 84),(R Z1971 u110 110),Z3331,(R Z5774 u112 112)⟩,⟨Z1167,Z2241,Z3760,(R Z7145 u40 40)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124),(R u49 Z2589 49),(R (R Z4630 u103 103) u112 112)⟩,⟨Z459,Z1820,(R u120 Z2889 120),(R (R Z5534 u96 96) u103 103)⟩,⟨(R Z985 u84 84),(R u109 Z2116 109),Z3505,Z6772⟩,⟨Z1200,(R (R (R Z2291 u76 76) u112 112) u124 124),Z3854,Z7506⟩⟩,⟨⟨(R u12 (R u8 Z152 8) 12),Z1553,(R Z2651 u56 56),(R (R Z5335 u84 84) u112 112)⟩,⟨Z554,Z1853,Z2999,(R Z5602 u96 96)⟩,⟨(R u29 Z1044 29),Z2171,Z3616,(R Z6832 u28 28)⟩,⟨(R u93 Z1287 93),(R u45 Z2334 45),(R Z4254 u84 84),(R (R Z7580 u28 28) u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z7688 u28 28),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1354 u94 94),(R u113 Z2508 113),Z4435⟩,⟨(R u78 Z282 78),(R u113 (R u65 Z1695 65) 113),(R u126 (R u120 Z2774 120) 126),(R Z5420 u96 96)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u109 Z1917 109),(R u128 (R u126 Z3195 126) 128),(R (R Z5712 u96 96) u112 112)⟩,⟨Z1128,Z2222,Z3684,(R (R Z6984 u28 28) u40 40)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7748,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1395,(R u113 Z2554 113),(R (R Z4524 u96 96) u103 103)⟩,⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z1789,(R u128 (R u120 Z2871 120) 128),Z5474⟩,⟨Z936,Z1989,Z3392,(R (R Z5818 u103 103) u112 112)⟩,⟨Z1175,(R u60 Z2248 60),Z3764,(R Z7227 u28 28)⟩⟩,⟨⟨(R u65 Z116 65),(R u29 Z1471 29),(R u113 Z2603 113),(R Z4655 u112 112)⟩,⟨(R u78 Z492 78),Z1827,(R u113 Z2928 113),(R Z5546 u112 112)⟩,⟨Z992,Z2136,Z3531,(R Z6798 u40 40)⟩,⟨Z1206,(R u45 Z2298 45),Z3862,(R Z7517 u28 28)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R u29 Z1564 29),(R u113 Z2708 113),(R (R Z5352 u84 84) u96 96)⟩,⟨(R Z562 u76 76),Z1859,(R u60 Z3009 60),(R (R Z5627 u103 103) u112 112)⟩,⟨(R u93 Z1082 93),Z2182,Z3620,(R Z6840 u40 40)⟩,⟨Z1304,(R u63 (R u45 Z2394 45) 63),(R (R Z4270 u84 84) u96 96),(R Z7605 u40 40)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z7699 u28 28),Z35,Z35⟩,(R Z1359 u94 94),(R u113 Z2515 113),(R Z4450 u112 112)⟩,⟨(R u78 Z293 78),Z1712,(R u126 Z2778 126),Z5434⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z1945 u40 40),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5720 u96 96) u112 112)⟩,⟨(R Z1143 u94 94),Z2229,Z3719,Z7041⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7782,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1407,(R u113 Z2558 113),(R (R Z4534 u96 96) u112 112)⟩,⟨(R u1 Z408 1),Z1801,(R u128 (R u120 Z2877 120) 128),(R Z5494 u112 112)⟩,⟨Z960,(R Z1999 u40 40),Z3427,Z6533⟩,⟨Z1181,(R u60 Z2254 60),Z3794,Z7336⟩⟩,⟨⟨(R u65 Z126 65),(R (R u29 Z1483 29) u61 61),(R u113 Z2613 113),(R Z5314 u84 84)⟩,⟨(R Z509 u76 76),Z1834,(R u60 Z2961 60),(R Z5567 u112 112)⟩,⟨Z999,Z2157,Z3564,Z6812⟩,⟨(R u8 Z1215 8),(R u45 Z2306 45),Z3868,(R Z7540 u40 40)⟩⟩,⟨⟨(R u1 Z195 1),(R u93 (R u79 Z1591 79) 93),(R Z2731 u125 125),(R (R (R Z5365 u84 84) u96 96) u103 103)⟩,⟨(R u12 Z580 12),Z1864,(R (R Z3046 u124 124) u127 127),(R (R Z5655 u96 96) u103 103)⟩,⟨Z1095,(R Z2187 u110 110),Z3641,Z6849⟩,⟨(R Z1330 u28 28),(R (R Z2457 u16 16) u40 40),(R Z4328 u96 96),(R Z7636 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z7712 u28 28),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1383 u28 28),(R u49 Z2525 49),Z4475⟩,⟨(R u79 Z340 79),Z1749,(R u63 Z2805 63),Z5445⟩,⟨Z906,Z1957,Z3319,(R (R Z5733 u96 96) u112 112)⟩,⟨Z1148,Z2237,Z3737,(R Z7107 u28 28)⟩⟩,⟨⟨(R u1 Z91 1),Z1412,(R u49 Z2578 49),Z4595⟩,⟨(R u65 Z446 65),(R Z1814 u103 103),(R u120 Z2882 120),(R Z5516 u112 112)⟩,⟨Z981,Z2083,Z3489,Z6736⟩,⟨Z1196,(R u12 Z2260 12),Z3823,(R Z7490 u28 28)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R u113 Z2617 113),(R Z5327 u84 84)⟩,⟨Z528,Z1847,(R u126 Z2989 126),(R Z5593 u112 112)⟩,⟨Z1008,Z2162,Z3591,Z6823⟩,⟨Z1254,(R u109 Z2322 109),Z3883,(R Z7544 u40 40)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1629 u16 16) u28 28) u64 64),(R u126 (R u120 Z2762 120) 126),(R Z5375 u84 84)⟩,⟨(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),Z1868,(R (R Z3050 u124 124) u127 127),(R Z5667 u112 112)⟩,⟨Z1114,Z2203,Z3649,Z6863⟩,⟨Z1337,(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z4378 u96 96),(R Z7640 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15403 ok15403)
