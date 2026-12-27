import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s36188 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473723) (lf 8781713111068560949270) (lf 57349)) (node (lf 15637733541) (lf 1135030259721961539) (lf 15637733541) (lf 15637733541)) (node (lf 1035937878814244998) (lf 9298059832039456702516) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257863) (lf 7969660047360073564168) (lf 15638257863) (lf 15638257863))) (node (node (lf 9740205138888510980100) (lf 3375485) (lf 1098969576328527910) (lf 9740205138888510980100)) (node (lf 1071961176664227982) (lf 7822338300747308433424) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7449731143) (lf 1080973869248528456) (lf 7449731143) (lf 7449731143)) (node (lf 7449731119) (lf 9003074032256896827400) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140957193) (lf 138546787147800) (lf 8560172056890246201400) (lf 1140957193)) (node (lf 93696104730989123407757334) (lf 1080969471201902616) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151174) (lf 1130534357749841932) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577872102) (lf 9002749776382260445198) (lf 16577872102) (lf 16577872102))) (node (node (lf 3825410057) (lf 107215269249088) (lf 9003074085033454960744) (lf 3825410057)) (node (lf 1564735) (lf 94563771990060) (lf 1564735) (lf 1564735)) (node (lf 794717) (lf 138001057775664) (lf 794717) (lf 794717)) (node (lf 3383707) (lf 1107966880112836628) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 3293511) (lf 828752495148138532) (lf 1335443)) (node (lf 11745468587) (lf 1080943082922508304) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745221) (lf 864791189785149494) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175145189) (lf 738665108900970504) (lf 16175145189) (lf 16175145189))) (node (node (lf 13624254603) (lf 774708755769425936) (lf 9076770953051996094502) (lf 13624254603)) (node (lf 3557187603) (lf 9298239956233342550032) (lf 3557187603) (lf 3557187603)) (node (lf 7583932489) (lf 1008918473160179788) (lf 7583932489) (lf 7583932489)) (node (lf 7584210993) (lf 7305649320498383061004) (lf 7584210993) (lf 7584210993))) (node (node (lf 1543675923) (lf 1135001675037114412) (lf 9076861034940148318264) (lf 1543675923)) (node (lf 31339772813337) (lf 5772001304) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288969) (lf 1130485979774369812) (lf 6510288969) (lf 6510288969)) (node (lf 1693418338862825560) (lf 9002839848374808018958) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 122058542596238) (lf 109962102161480) (lf 122058542596238) (lf 122058542596238)) (node (lf 4362575921) (lf 7379562416274619760686) (lf 4362575921) (lf 4362575921)) (node (lf 1925349) (lf 1130537659237564472) (lf 1925349) (lf 1925349)) (node (lf 3244303) (lf 9002902902068126203924) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074084997) (lf 3359067) (lf 7305793448880598712356) (lf 11074084997)) (node (lf 90673421238057828838834188) (lf 7084360451406527102992) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128107668906121) (lf 1080963973643943990) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792478797) (lf 1107960283043069960) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 774698310208405636) (lf 1080943082922860560) (lf 1044942872669356080) (lf 774698310208405636)) (node (lf 64325255864341) (lf 918829986595848216) (lf 64325255864341) (lf 64325255864341)) (node (lf 1744981) (lf 8855446078252865290324) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 8707691942095406694412) (lf 16443662547) (lf 16443662547))) (node (node (lf 117110136283283) (lf 819754099167117364) (lf 9003056050843736145988) (lf 117110136283283)) (node (lf 516147) (lf 7822203208151649861676) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 1130511268676403222) (lf 1810635) (lf 1810635)) (node (lf 141304224653501) (lf 8781695092272004923406) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1351717) (lf 1008918479804039244) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 918829987267182638) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 1130538759688732742) (lf 7852597349) (lf 7852597349)) (node (lf 3227941) (lf 9076897043945958047764) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617434119) (lf 3391851) (lf 8781623046772594769956) (lf 2617434119)) (node (lf 61026184060943) (lf 8855256889685120040976) (lf 61026184060943) (lf 61026184060943)) (node (lf 5167947789) (lf 105558888267840) (lf 5167947789) (lf 5167947789)) (node (lf 139104396091597) (lf 1153029265873731592) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11745239183) (lf 112163272884248) (lf 1062977062656868400) (lf 11745239183)) (node (lf 9002857885867424759972) (lf 1135006070465789976) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510599237781) (lf 1130522262853320712) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104664461493) (lf 1153051256375050252) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1677910037) (lf 900827140072210486) (lf 8781713137456840015942) (lf 1677910037)) (node (lf 4362575925) (lf 7379562415175108132908) (lf 4362575925) (lf 4362575925)) (node (lf 761933) (lf 1130533259848810532) (lf 761933) (lf 761933)) (node (lf 141304157569216) (lf 8707601874500905631764) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 1368103) (lf 138551552344142) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 9298167915131978907694) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 140754334613612) (lf 16443547845) (lf 16443547845)) (node (lf 3178801) (lf 1071939182068629526) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 1153052356557783062) (lf 1106053)) (node (lf 12416491657) (lf 1135039060579942512) (lf 12416491657) (lf 12416491657)) (node (lf 48933166964805) (lf 1008905279020580916) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911015) (lf 9002677715489687502856) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731907719) (lf 3473789) (lf 7305793449980110340134) (lf 9731907719)) (node (lf 35737416622097) (lf 79170609201168) (lf 35737416622097) (lf 35737416622097)) (node (lf 100949364644899552838074382) (lf 8855392028460266979400) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 131957436268774) (lf 1153055654153191432) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 3288473609) (lf 819749701120606252) (lf 9076680890955053170744) (lf 3288473609)) (node (lf 101717107859607) (lf 954873077803057176) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038389123694614) (lf 1130485979371716622) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577773750) (lf 7969741115451901263886) (lf 16577773750) (lf 16577773750))) (node (node (lf 84628054252196339615170568) (lf 105564055715904) (lf 1153052362060709992) (lf 84628054252196339615170568)) (node (lf 4228309039) (lf 1008900880974135340) (lf 4228309039) (lf 4228309039)) (node (lf 1153045214564942040) (lf 138004279394352) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260681) (lf 8707691946493453205524) (lf 3260681) (lf 3260681)))) (node (node (node (lf 872488965) (lf 3178833) (lf 1044925280483147812) (lf 872488965)) (node (lf 15772016811) (lf 6715389541134645952528) (lf 15772016811) (lf 15772016811)) (node (lf 5973286921) (lf 7527172402059630149686) (lf 5973286921) (lf 5973286921)) (node (lf 1925227) (lf 1153011673687425032) (lf 1925227) (lf 1925227))) (node (node (lf 1155085) (lf 864780748316999696) (lf 9076861025044543668262) (lf 1155085)) (node (lf 12148170899) (lf 900814488306286616) (lf 12148170899) (lf 12148170899)) (node (lf 7583932433) (lf 9298239989218691383372) (lf 7583932433) (lf 7583932433)) (node (lf 7584161841) (lf 882782497342357516) (lf 7584161841) (lf 7584161841))) (node (node (lf 12013723795) (lf 864786796906020910) (lf 8560181070686570725444) (lf 12013723795)) (node (lf 4362543157) (lf 116554004594712) (lf 4362543157) (lf 4362543157)) (node (lf 123159866671304) (lf 1130504671472320532) (lf 123159866671304) (lf 123159866671304)) (node (lf 1693417238545760312) (lf 8560172033800502018062) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 532497) (lf 109956934729795) (lf 532497) (lf 532497)) (node (lf 141300197728441) (lf 864786791738638382) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925351) (lf 1130522266879852612) (lf 1925351) (lf 1925351)) (node (lf 3424537) (lf 8781623037976501747732) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221601413) (lf 3539291) (lf 8781532974780047196196) (lf 13221601413)) (node (lf 130304812884133) (lf 7822230214356251344912) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044953874296258696) (lf 7527172407557188288576) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 68727060930605) (lf 7969822176946659196936) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 918828891447050372) (lf 1135014318145765392) (lf 140750642249776) (lf 918828891447050372)) (node (lf 93091568025198314593337364) (lf 1008901980485435416) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51132995510293) (lf 1135030259721961558) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852679253) (lf 8707745985290935238668) (lf 7852679253) (lf 7852679253))) (node (node (lf 116560313360530) (lf 98966985883700) (lf 1153051260133146692) (lf 116560313360530)) (node (lf 1564861) (lf 7379508371979579588652) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 1130533258909286422) (lf 2056415) (lf 2056415)) (node (lf 9445872513899808129212) (lf 675621311187435540) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10773348927599370608674) (lf 1135019267223158860) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 42336097181701) (lf 954858784151945262) (lf 42336097181701) (lf 42336097181701)) (node (lf 7315693637) (lf 1130534362850115672) (lf 7315693637) (lf 7315693637)) (node (lf 3162407) (lf 738672805482364950) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134560903) (lf 3244399) (lf 8781695104366632828964) (lf 10134560903)) (node (lf 61026049777679) (lf 864770298527350800) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871693) (lf 8265096213702441074752) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127393965) (lf 8781541966586139164680) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1187857) (lf 116559171977240) (lf 140753058463792) (lf 1187857)) (node (lf 9002857885867424645268) (lf 100060793061400) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510330671253) (lf 1130537656016338952) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135041812513849524) (lf 7231790287708884205582) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1677910025) (lf 1008906378532118582) (lf 9003083073541012045894) (lf 1677910025)) (node (lf 4094074925) (lf 8265006130714777223212) (lf 4094074925) (lf 4094074925)) (node (lf 16980386013) (lf 140754334023716) (lf 16980386013) (lf 16980386013)) (node (lf 1157563658807279808) (lf 6789149498030877360148) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 10847144912193109418018) (lf 1135023665269669972) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1630279) (lf 8264961099116549947444) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1130538762775740532) (lf 1892455) (lf 1892455)) (node (lf 3309873) (lf 1153022669743390742) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 6789149506826970382372) (lf 1597573)) (node (lf 101166211170440) (lf 819734300642705424) (lf 101166211170440) (lf 101166211170440)) (node (lf 7047028807) (lf 8855392017465150701620) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266164902) (lf 6789077433839769534472) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110510650499205) (lf 3383707) (lf 9002893904764476096550) (lf 110510650499205)) (node (lf 62125695672337) (lf 8265096187314162008080) (lf 62125695672337) (lf 62125695672337)) (node (lf 5302231057) (lf 9298167929425630068808) (lf 5302231057) (lf 5302231057)) (node (lf 131957436235950) (lf 8559955859918876213260) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 79724190736521) (lf 918828892922937388) (lf 8707755016679445807160) (lf 79724190736521)) (node (lf 7010591510958326464662) (lf 1135017065582231576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106603545) (lf 1130504671069667342) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986913337) (lf 1044913185855242254) (lf 7986913337) (lf 7986913337))) (node (node (lf 761869) (lf 1008913531800387648) (lf 9076870070726705397868) (lf 761869)) (node (lf 12953575599) (lf 810743595673223214) (lf 12953575599) (lf 12953575599)) (node (lf 140752589668568) (lf 138005219033136) (lf 140752589668568) (lf 140752589668568)) (node (lf 3391755) (lf 7305793440084505690132) (lf 3391755) (lf 3391755)))) (node (node (node (lf 1409392645) (lf 3375445) (lf 1107975676205858852) (lf 1409392645)) (node (lf 33538393350181) (lf 774698306516647952) (lf 33538393350181) (lf 33538393350181)) (node (lf 128106595147973) (lf 8855337975369133785142) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 828737101985349640) (lf 15906726091) (lf 15906726091))) (node (node (lf 81000834017446539126980612) (lf 918813493921603600) (lf 972878680487821360) (lf 81000834017446539126980612)) (node (lf 16308920467) (lf 94563771711512) (lf 16308920467) (lf 16308920467)) (node (lf 12396716463577138528272) (lf 123151745466446) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 141303419347177) (lf 1062926485121531916) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1220629) (lf 918841538044854318) (lf 9076689904751377694788) (lf 1220629)) (node (lf 106115288719541) (lf 123151745466392) (lf 106115288719541) (lf 106115288719541)) (node (lf 123159866671304) (lf 1130533258775068692) (lf 123159866671304) (lf 123159866671304)) (node (lf 2072701) (lf 7969885230639977381902) (lf 2072701) (lf 2072701))) (node (node (lf 6510092305) (lf 1080973874818842696) (lf 6510092305) (lf 6510092305)) (node (lf 140750441922748) (lf 7527172397661583638574) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990891) (lf 1130537660042870852) (lf 1990891) (lf 1990891)) (node (lf 3490077) (lf 9076843000750429503508) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3228003) (lf 7969885242734605287460) (lf 1105927)) (node (lf 1062952877763674276) (lf 9297969740255699828752) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7181279307) (lf 8265042170506912530496) (lf 7181279307) (lf 7181279307)) (node (lf 139104396091627) (lf 9076626821371245559816) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9961448974183116652550) (lf 107214061027352) (lf 1071965570347876400) (lf 9961448974183116652550)) (node (lf 134702322573477) (lf 864790088797028376) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400632852) (lf 1130484879457419272) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566549) (lf 8707754992490189996044) (lf 8389566549) (lf 8389566549))) (node (node (lf 1237015) (lf 1008905279020367907) (lf 8781623065464292442182) (lf 1237015)) (node (lf 1564851) (lf 8264952087519248678956) (lf 1564851) (lf 1564851)) (node (lf 1126021967398977738) (lf 140754333909014) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 210014640521278) (lf 9076473705580984451092) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 11611185285) (lf 10939449422) (lf 11611185285) (lf 11611185285)) (node (lf 97926681115941660810297348) (lf 1135002771931119662) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 1130533264412213352) (lf 6778560549) (lf 6778560549)) (node (lf 3309863) (lf 7969732112650693017622) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3424627) (lf 9003074047650059616292) (lf 11208351879)) (node (lf 91277957943850287122137102) (lf 8855301925681393827856) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306960629901) (lf 1080969471202082880) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298240007368015970476) (lf 8560262102494514708488) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1140973577) (lf 5771911192) (lf 140753326932016) (lf 1140973577)) (node (lf 65424767508519) (lf 1080963973643681816) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834406036) (lf 1130493675819008012) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023543) (lf 6125057700878335901710) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346057) (lf 900825489529700416) (lf 8707908156658962727000) (lf 48929945346057)) (node (lf 8389107757) (lf 900814489246040108) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 1130512369261789222) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 9002758786880050085908) (lf 3219847) (lf 3219847))) (node (node (lf 15503581351) (lf 123158389325910) (lf 15503581351) (lf 15503581351)) (node (lf 47834057990151) (lf 7822284277342989189172) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274535) (lf 8707493781512778776584) (lf 7047274535) (lf 7047274535)) (node (lf 3359031) (lf 7969885235038023893014) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 8560036937906308562980) (lf 1597575)) (node (lf 127555698196616) (lf 79170071887888) (lf 127555698196616) (lf 127555698196616)) (node (lf 57729259986953) (lf 9298167918430513791028) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789404873) (lf 8559964864919107715080) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1006739467) (lf 3506559) (lf 9076689888258703278118) (lf 1006739467)) (node (lf 11216124835161333678096) (lf 1080943082923016208) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7584096335) (lf 1008918473160114252) (lf 7584096335) (lf 7584096335)) (node (lf 7584211053) (lf 1153003977374351372) (lf 7584211053) (lf 7584211053))) (node (node (lf 9731948684) (lf 1008900885470511148) (lf 9076770962947600744504) (lf 9731948684)) (node (lf 9076653869361651826838) (lf 1008918473160097816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401625) (lf 1130533258372415502) (lf 5973401625) (lf 5973401625)) (node (lf 7852597337) (lf 7305739393590442262542) (lf 7852597337) (lf 7852597337))) (node (node (lf 12751913102) (lf 1135012667535679552) (lf 1153056760375722092) (lf 12751913102)) (node (lf 1564847) (lf 819750794927980590) (lf 1564847) (lf 1564847)) (node (lf 876647) (lf 1130522266074546232) (lf 876647) (lf 876647)) (node (lf 3522827) (lf 9002893894868871446548) (lf 3522827) (lf 3522827)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 7969822192339821985828) (lf 4630683653)) (node (lf 59926403915789) (lf 783705505234534416) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 1008906378532208694) (lf 128106595147913) (lf 128106595147913)) (node (lf 15772246187) (lf 1044909887320358920) (lf 15772246187) (lf 15772246187))) (node (node (lf 95117487743109) (lf 954842291477438480) (lf 1098979471933243440) (lf 95117487743109)) (node (lf 29140480991253) (lf 810743593928343576) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309199059) (lf 1135030259721961550) (lf 16309199059) (lf 16309199059)) (node (lf 140753663525096) (lf 140746883989516) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 5704458261) (lf 1008913530592428078) (lf 8781623064364780814404) (lf 5704458261)) (node (lf 105565532897460) (lf 1135030259721961496) (lf 105565532897460) (lf 105565532897460)) (node (lf 680011) (lf 140754333892628) (lf 680011) (lf 680011)) (node (lf 1711436585126035516) (lf 8560262105793049591822) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1351843) (lf 112163272900684) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 8855337970971087274030) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 1130531063107223622) (lf 1990819) (lf 1990819)) (node (lf 3244321) (lf 1153051256911921172) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4764803079) (lf 3211625) (lf 9002902910864219226148) (lf 4764803079)) (node (lf 1433647) (lf 819734302253563920) (lf 1433647) (lf 1433647)) (node (lf 1053954476615417994) (lf 8265060184905422045248) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639725) (lf 8707745983091911983112) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9731956875) (lf 107215269134360) (lf 1062968266563715120) (lf 9731956875)) (node (lf 134702591025317) (lf 954862082686615576) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307530389) (lf 137997836484616) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104664576213) (lf 8781695091172493295628) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 84023517546404981246148614) (lf 1080962877555081268) (lf 8707908146763358076998) (lf 84023517546404981246148614)) (node (lf 2056371) (lf 7379517379178834346028) (lf 2056371) (lf 2056371)) (node (lf 6241820749) (lf 1130511269615927332) (lf 6241820749) (lf 6241820749)) (node (lf 141304224686273) (lf 7231862348601457147924) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 15369281669) (lf 131952334995534) (lf 15369281669) (lf 15369281669)) (node (lf 112713432342661) (lf 1008901980485763118) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241445) (lf 140754334580840) (lf 15638241445) (lf 15638241445)) (node (lf 3457325) (lf 1153012774138593302) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13356032135) (lf 3424633) (lf 882796790993518630) (lf 13356032135)) (node (lf 855780147877691534) (lf 8265042144118633463824) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1062970472097464460) (lf 9298239982621621616704) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584211047) (lf 8781695088973470040072) (lf 7584211047) (lf 7584211047))) (node (node (lf 139279) (lf 123158389325848) (lf 1108019656671526960) (lf 139279)) (node (lf 65424633159703) (lf 105558351282200) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106488855) (lf 1130512367516958732) (lf 48934106488855) (lf 48934106488855)) (node (lf 974935) (lf 7305649321597894688782) (lf 974935) (lf 974935))) (node (node (lf 5972893717) (lf 918839882200670272) (lf 9076897081329353392216) (lf 5972893717)) (node (lf 16980123837) (lf 7822338316140471222316) (lf 16980123837) (lf 16980123837)) (node (lf 778327) (lf 1130534359494672422) (lf 778327) (lf 778327)) (node (lf 3449251) (lf 1044916484390125588) (lf 3449251) (lf 3449251))) (node (node (lf 100617059360903) (lf 1080987066810892384) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821735768159698950) (lf 900818886755680308) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986798631) (lf 666607514862911496) (lf 7986798631) (lf 7986798631)) (node (lf 3522871) (lf 1153040261929697302) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 90117) (lf 3506491) (lf 9076861016248450646038) (lf 90117)) (node (lf 12416508041) (lf 1135030264486920288) (lf 12416508041) (lf 12416508041)) (node (lf 126457193447558) (lf 8265060178308352278580) (lf 126457193447558) (lf 126457193447558)) (node (lf 15638257831) (lf 8559955857719852957704) (lf 15638257831) (lf 15638257831))) (node (node (lf 9740205143286557491204) (lf 3391869) (lf 7231952430489609371686) (lf 9740205143286557491204)) (node (lf 8781505959233624260750) (lf 918813494592765968) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5302181903) (lf 1135017065582280776) (lf 5302181903) (lf 5302181903)) (node (lf 110620845065368920025317422) (lf 9076861008551869251592) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3288473613) (lf 138551552344088) (lf 8707746009480191049784) (lf 3288473613)) (node (lf 101717107957927) (lf 1135012667535654936) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 1130537656284774412) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805928259766) (lf 9076536752677232869390) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 5972893705) (lf 954868685058244672) (lf 9076861061328427384936) (lf 5972893705)) (node (lf 4362592311) (lf 1008900880974069804) (lf 4362592311) (lf 4362592311)) (node (lf 794713) (lf 138001863180336) (lf 794713) (lf 794713)) (node (lf 3178761) (lf 140747420860436) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3342663) (lf 882795691481890852) (lf 1597587)) (node (lf 11611234443) (lf 1134986279256260624) (lf 11611234443) (lf 11611234443)) (node (lf 48933166948361) (lf 8265006136212335362102) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241481) (lf 7231862342004387381256) (lf 15638241481) (lf 15638241481))) (node (node (lf 11476787339) (lf 878296495001272336) (lf 8707908129171172032550) (lf 11476787339)) (node (lf 7717953587) (lf 783720896249823256) (lf 7717953587) (lf 7717953587)) (node (lf 5167980561) (lf 1080976068271849548) (lf 5167980561) (lf 5167980561)) (node (lf 7584194665) (lf 7969732107153134878732) (lf 7584194665) (lf 7584194665))) (node (node (lf 10134659219) (lf 1135014320024813612) (lf 9076870042139403075640) (lf 10134659219)) (node (lf 3825655861) (lf 123151745400856) (lf 3825655861) (lf 3825655861)) (node (lf 6510288921) (lf 1130493676355878932) (lf 6510288921) (lf 6510288921)) (node (lf 1693418338862694456) (lf 9076626824669780443150) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 204817) (lf 109964249645128) (lf 204817) (lf 204817)) (node (lf 4362543153) (lf 7527136368864564609070) (lf 4362543153) (lf 4362543153)) (node (lf 1990885) (lf 1130538758749208632) (lf 1990885) (lf 1990885)) (node (lf 3195157) (lf 9076689878363098628116) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 7969876235535350530084) (lf 13221568645)) (node (lf 95119232770189) (lf 7379508356586416799760) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044953874296258756) (lf 1135007169977696310) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 68726792478765) (lf 140746615554056) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 918813498284261508) (lf 1080971122617221136) (lf 1062957271447273520) (lf 918813498284261508)) (node (lf 64324987297813) (lf 95662746484760) (lf 64324987297813) (lf 64324987297813)) (node (lf 46734814781461) (lf 9298167936022699835476) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880275) (lf 7305793435686459179020) (lf 16577880275) (lf 16577880275))) (node (node (lf 117110136283269) (lf 864790095440904244) (lf 9076843027138708570180) (lf 117110136283269)) (node (lf 516139) (lf 8264925065921484406828) (lf 516139) (lf 516139)) (node (lf 2056413) (lf 1130512368188047382) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345131228) (lf 9003056021156922195982) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 29140078338053) (lf 1080976071694614604) (lf 29140078338053) (lf 29140078338053)) (node (lf 1663171) (lf 8265060175009817395246) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 140754334302278) (lf 7047258181) (lf 7047258181)) (node (lf 3260709) (lf 1153055654958497812) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764917767) (lf 3195245) (lf 9002983975657512042532) (lf 4764917767)) (node (lf 25841409253391) (lf 9297978747454954586128) (lf 25841409253391) (lf 25841409253391)) (node (lf 7315496973) (lf 1008911876090347584) (lf 7315496973) (lf 7315496973)) (node (lf 139104396091565) (lf 7969885227341442498568) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11745222795) (lf 10939383832) (lf 1071984262045827120) (lf 11745222795)) (node (lf 9002857885867424759956) (lf 864791188308672536) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704738771141) (lf 1130531058946473992) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664330421) (lf 1153055654421626892) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 13745439023113) (lf 100066497511478) (lf 9003074066341757288518) (lf 13745439023113)) (node (lf 4362575917) (lf 7527136367765052981292) (lf 4362575917) (lf 4362575917)) (node (lf 1024093) (lf 1130534359360454692) (lf 1024093) (lf 1024093)) (node (lf 141304157438144) (lf 9002749779680795328532) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 30239724199943) (lf 116554004594755) (lf 30239724199943) (lf 30239724199943)) (node (lf 8412634141899923931268) (lf 9298239972726016966702) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 1130537662861443182) (lf 16443547813) (lf 16443547813)) (node (lf 3211569) (lf 140747555078166) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 1153055655092715542) (lf 1138821)) (node (lf 15637880997) (lf 774698303697911824) (lf 15637880997) (lf 15637880997)) (node (lf 57729259987013) (lf 1080962874132250676) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 9076464691784659927048) (lf 16577781959) (lf 16577781959))) (node (node (lf 110510650499207) (lf 3506557) (lf 7969876236634862157862) (lf 110510650499207)) (node (lf 62126769446959) (lf 1008885487811280912) (lf 62126769446959) (lf 62126769446959)) (node (lf 5302231113) (lf 9298113886230101524552) (lf 5302231113) (lf 5302231113)) (node (lf 1080995317913796782) (lf 1153056753664835592) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 139273) (lf 864785697394393132) (lf 1153029269094957112) (lf 139273)) (node (lf 135802102669479) (lf 109956934729752) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 1130493675953225742) (lf 1777753) (lf 1777753)) (node (lf 135805928259766) (lf 882783596853985294) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 172045) (lf 105558888177728) (lf 9076897090125446414440) (lf 172045)) (node (lf 516151) (lf 1080958476085805100) (lf 516151) (lf 516151)) (node (lf 123709958095064) (lf 138004547862576) (lf 123709958095064) (lf 123709958095064)) (node (lf 3293449) (lf 8781478922788425629716) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409359877) (lf 3211601) (lf 1062939679261065252) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 7084324422609508073488) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7047028745) (lf 900819986267308086) (lf 7047028745) (lf 7047028745)) (node (lf 7449976939) (lf 747672308155727880) (lf 7449976939) (lf 7449976939))) (node (node (lf 3020038157) (lf 864770297789153296) (lf 1153055656166457382) (lf 3020038157)) (node (lf 16308936883) (lf 918828887084204056) (lf 16308936883) (lf 16308936883)) (node (lf 7583899665) (lf 116554004594766) (lf 7583899665) (lf 7583899665)) (node (lf 132507192107241) (lf 891789696731316236) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161207443) (lf 864786790463569966) (lf 8707755023276515573828) (lf 14161207443)) (node (lf 3825639449) (lf 1008922871206674456) (lf 3825639449) (lf 3825639449)) (node (lf 15034163412) (lf 1130511268542185492) (lf 15034163412) (lf 15034163412)) (node (lf 2072827) (lf 8707745986390446866446) (lf 2072827) (lf 2072827))) (node (node (lf 794641) (lf 109964249710664) (lf 794641) (lf 794641)) (node (lf 106115624304824) (lf 8265006131814288850990) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990887) (lf 1130531062973005892) (lf 1990887) (lf 1990887)) (node (lf 3375389) (lf 9002983966861419020308) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 9002893903664964468772) (lf 11074183301)) (node (lf 130303739076749) (lf 810727103535677456) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044953874296242312) (lf 900825483825446976) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 62129722466349) (lf 8560117987306438590472) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918828891648401540) (lf 94568939094040) (lf 972886377069330480) (lf 918828891648401540)) (node (lf 93091568025198314593222676) (lf 1080959575597105176) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135043605) (lf 9298240000213807661152) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329415221) (lf 9002893890470824935436) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 954862087049461892) (lf 954862087988478004) (lf 9003083072441500418116) (lf 954862087049461892)) (node (lf 1548467) (lf 7527082324569524437036) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 1130534358420930582) (lf 1728715) (lf 1728715)) (node (lf 9335178535360133824700) (lf 6789077440436839301140) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10773348923200854310916) (lf 1135019264605519939) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681115943860034904130) (lf 95663283617838) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315693605) (lf 1130537661385048152) (lf 7315693605) (lf 7315693605)) (node (lf 3211559) (lf 6789140491931134230550) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208302727) (lf 3285391) (lf 9003056033251550101540) (lf 11208302727)) (node (lf 91277957943850287122169894) (lf 7822284257551779889168) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306960629957) (lf 8855392024062220468288) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368016167116) (lf 9002902895471056437256) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9346855575561) (lf 116553870237720) (lf 1071986461069115440) (lf 9346855575561)) (node (lf 1499191) (lf 954863182198259736) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 1130538755527983112) (lf 134704470204565) (lf 134704470204565)) (node (lf 1103514964915290292) (lf 7305577264003856629774) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3825410071) (lf 1008913531129298998) (lf 9076897071433748742214) (lf 3825410071)) (node (lf 499765) (lf 8855301941074556616748) (lf 499765) (lf 499765)) (node (lf 14832804045) (lf 137999849750566) (lf 14832804045) (lf 14832804045)) (node (lf 3162371) (lf 7231871355800711905300) (lf 3162371) (lf 3162371))) (node (node (lf 10847144907794593103878) (lf 1135023662652096579) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 47834058006599) (lf 8855256909476329340980) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449944167) (lf 140754334679156) (lf 7449944167) (lf 7449944167)) (node (lf 3375413) (lf 7305793441184017317910) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 7231871364596804927524) (lf 1138823)) (node (lf 127555698213028) (lf 864770297587499024) (lf 127555698213028) (lf 127555698213028)) (node (lf 4899528713) (lf 1008905279020646452) (lf 4899528713) (lf 4899528713)) (node (lf 1908841) (lf 7231799291609604079624) (lf 1908841) (lf 1908841))) (node (node (lf 13490004101) (lf 3408255) (lf 7969885243834116915238) (lf 13490004101)) (node (lf 62126769446929) (lf 8855391997673941401616) (lf 62126769446929) (lf 62126769446929)) (node (lf 6510207049) (lf 9298239987019668127816) (lf 6510207049) (lf 6510207049)) (node (lf 131407344877742) (lf 8707529812508821061644) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 79724123619464) (lf 918841537910636588) (lf 8781541992974418231352) (lf 79724123619464)) (node (lf 9076653869361651925158) (lf 112155421147160) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288983) (lf 1130511268139532302) (lf 6510288983) (lf 6510288983)) (node (lf 7986815065) (lf 1098956382188994574) (lf 7986815065) (lf 7986815065))) (node (node (lf 1279072875734794252) (lf 1080969474624847936) (lf 1153052362329145452) (lf 1279072875734794252)) (node (lf 1581247) (lf 8264952088618760306734) (lf 1581247) (lf 1581247)) (node (lf 140752589652184) (lf 17181925424) (lf 140752589652184) (lf 140752589652184)) (node (lf 3440907) (lf 8560172037099036901396) (lf 3440907) (lf 3440907)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 140748494602276) (lf 2483134469)) (node (lf 26941055082509) (lf 8264916043329066860560) (lf 26941055082509) (lf 26941055082509)) (node (lf 110514274869385) (lf 9298059833138968330294) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726059) (lf 882780298319101960) (lf 15906726059) (lf 15906726059))) (node (node (lf 95117487743115) (lf 918841536031588368) (lf 1044936275599491120) (lf 95117487743115)) (node (lf 8929043885775664726162) (lf 1008900880973791256) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396716473472877395984) (lf 131948912230478) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 132507124990184) (lf 1071933684510490636) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1677893651) (lf 95662746656814) (lf 1153030369411907652) (lf 1677893651)) (node (lf 12416639157) (lf 131948912230424) (lf 12416639157) (lf 12416639157)) (node (lf 778333) (lf 1130534358286712852) (lf 778333) (lf 778333)) (node (lf 1711436585663037532) (lf 8560181040999756775438) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1297089473536000016) (lf 1135017065582231619) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 140750441922744) (lf 900815588220796974) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925315) (lf 1130538759554515012) (lf 1925315) (lf 1925315)) (node (lf 3522845) (lf 8781713109969049321492) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1006706695) (lf 3309923) (lf 8560181053094384680996) (lf 1006706695)) (node (lf 1062944631225090188) (lf 7084369458605781860368) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5302214667) (lf 8855337980866691924032) (lf 5302214667) (lf 5302214667)) (node (lf 132507057873101) (lf 7305793433487435923464) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9961593089371192508422) (lf 98966985670680) (lf 1098987168514752560) (lf 9961593089371192508422)) (node (lf 103916265447589) (lf 900818886352863256) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726248130400518164) (lf 1130485978969063432) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8389566517) (lf 9076689873965052117004) (lf 8389566517) (lf 8389566517))) (node (node (lf 47832447000599) (lf 1008905283517022260) (lf 9002983994349209714758) (lf 47832447000599)) (node (lf 1564843) (lf 8855247897879028072492) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 1130494776941264932) (lf 1810525) (lf 1810525)) (node (lf 210014103650366) (lf 1153003977911222292) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 15369347237) (lf 5772001347) (lf 15369347237) (lf 15369347237)) (node (lf 97926681115943859833552900) (lf 954858784286212142) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 1130534363923857512) (lf 15906709733) (lf 15906709733)) (node (lf 3326247) (lf 8560027923010472411158) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355835527) (lf 3252619) (lf 9076861023945032040484) (lf 13355835527)) (node (lf 91277957943849737030778894) (lf 9298023783451228373008) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1062970472097464516) (lf 1135012667535835200) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298226494919463764140) (lf 8707836055084459556872) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 26939175854089) (lf 123151745048600) (lf 1099009158747635760) (lf 26939175854089)) (node (lf 30239992635415) (lf 1135007169977434136) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002017000365523092) (lf 1130494775330652172) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974963) (lf 738668407435853838) (lf 974963) (lf 974963))) (node (node (lf 48932092846103) (lf 900825483422752832) (lf 9076843038133824847960) (lf 48932092846103)) (node (lf 1024061) (lf 8265042159511796252716) (lf 1024061) (lf 1024061)) (node (lf 6510338135) (lf 1130522264866586662) (lf 6510338135) (lf 6510338135)) (node (lf 3293443) (lf 828743699055116308) (lf 3293443) (lf 3293443))) (node (node (lf 12282290311) (lf 131948912230467) (lf 12282290311) (lf 12282290311)) (node (lf 98530627489893313900199942) (lf 8265006135112823734324) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449927751) (lf 639585917098639368) (lf 7449927751) (lf 7449927751)) (node (lf 3408183) (lf 8560181045397803286550) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204363) (lf 3162439) (lf 8781397866791225835556) (lf 1204363)) (node (lf 1400875) (lf 954842291477086224) (lf 1400875) (lf 1400875)) (node (lf 5973286981) (lf 9298239976024551850036) (lf 5973286981) (lf 5973286981)) (node (lf 16175145191) (lf 8707538817509052563464) (lf 16175145191) (lf 16175145191))) (node (node (lf 9814001136676590682123) (lf 3539327) (lf 8560262118987189125158) (lf 9814001136676590682123)) (node (lf 11216124835161333661712) (lf 1134986279256768528) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 6510206993) (lf 1080976068271784012) (lf 6510206993) (lf 6510206993)) (node (lf 62129856946225) (lf 738667307924226060) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9731948680) (lf 1008913530458210348) (lf 9076843020541638803512) (lf 9731948680)) (node (lf 9076653868811560468630) (lf 1080976068271767576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288981) (lf 1130534357884059662) (lf 6510288981) (lf 6510288981)) (node (lf 7852597305) (lf 7969822180245194080270) (lf 7852597305) (lf 7852597305))) (node (node (lf 14899396750) (lf 918844286085726280) (lf 1153055660998295662) (lf 14899396750)) (node (lf 1581121) (lf 7822239238048180518958) (lf 1581121) (lf 1581121)) (node (lf 843843) (lf 1130531062167699512) (lf 843843) (lf 843843)) (node (lf 3195149) (lf 1153029266679037972) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630814725) (lf 3408215) (lf 8560118002699601379364) (lf 4630814725)) (node (lf 90671650296583557193433100) (lf 8264925050528321617936) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107668906181) (lf 1080963973643878454) (lf 128107668906181) (lf 128107668906181)) (node (lf 9224444023324234301610) (lf 1062924286098276360) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112709673787525) (lf 954870333050617872) (lf 1107986671322202160) (lf 112709673787525)) (node (lf 64324987412517) (lf 819750793317302296) (lf 64324987412517) (lf 64324987412517)) (node (lf 14295916691) (lf 1135039055815114830) (lf 14295916691) (lf 14295916691)) (node (lf 7986913395) (lf 7231952416195958210572) (lf 7986913395) (lf 7986913395))) (node (node (lf 46732801155093) (lf 1080959579020197934) (lf 1153040265016705092) (lf 46732801155093)) (node (lf 516157) (lf 1135039055815114776) (lf 516157) (lf 516157)) (node (lf 1558297154291384394) (lf 1130493676490096662) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 14020088509751603462204) (lf 8781623034677966864398) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1368227) (lf 954875276826345539) (lf 1368227) (lf 1368227)) (node (lf 614467) (lf 9298059828740921819182) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 1130533262130511942) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277089) (lf 9003083046053221351444) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1543626759) (lf 3228009) (lf 9076689887159191650340) (lf 1543626759)) (node (lf 26941189349415) (lf 7822239221555506102288) (lf 26941189349415) (lf 26941189349415)) (node (lf 1679437) (lf 8855355995265201438784) (lf 1679437) (lf 1679437)) (node (lf 139104396091621) (lf 8781532959386884407304) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 96216999387275) (lf 109955995164696) (lf 1071975465952673840) (lf 96216999387275)) (node (lf 134702591025301) (lf 98961818288152) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470319301) (lf 1130504670667014152) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576181) (lf 9076842996352382992396) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12282159251) (lf 1135006073083625524) (lf 9003056051943247773766) (lf 12282159251)) (node (lf 2056363) (lf 7527091331768779194412) (lf 2056363) (lf 2056363)) (node (lf 8389369941) (lf 1130512369127571492) (lf 8389369941) (lf 8389369941)) (node (lf 141304224555201) (lf 7305649324896429572116) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 99517413499013) (lf 131948912164931) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377247941) (lf 1080959575597432878) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 1130534364192292972) (lf 16443613413) (lf 16443613413)) (node (lf 3359023) (lf 882787994900496406) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1122313) (lf 3449251) (lf 891803990382477350) (lf 1122313)) (node (lf 1071961176664260774) (lf 8855337954478412857360) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854107422429315212) (lf 8855355999663247949896) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211023) (lf 9003056017858387312648) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288473615) (lf 131952334995480) (lf 140753863868464) (lf 3288473615)) (node (lf 93696104730989123407855654) (lf 954868679756480536) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426915254295) (lf 1130522263121756172) (lf 65426915254295) (lf 65426915254295)) (node (lf 974903) (lf 7969732108252646506510) (lf 974903) (lf 974903))) (node (node (lf 31337759285257) (lf 918841539252813888) (lf 1153055659521900632) (lf 31337759285257)) (node (lf 12685058221) (lf 8855355984270085161004) (lf 12685058221) (lf 12685058221)) (node (lf 778319) (lf 1130537658029604902) (lf 778319) (lf 778319)) (node (lf 3482023) (lf 1062930883168043028) (lf 3482023) (lf 3482023))) (node (node (lf 8486322024707295297670) (lf 1080987063388209219) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 126457260597442) (lf 7822320306140008218676) (lf 126457260597442) (lf 126457260597442)) (node (lf 6912794663) (lf 6789068426640514777096) (lf 6912794663) (lf 6912794663)) (node (lf 3277113) (lf 8707908120375079010326) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 90119) (lf 3522875) (lf 1153051257046138902) (lf 90119)) (node (lf 15637880999) (lf 1135039058432458864) (lf 15637880999) (lf 15637880999)) (node (lf 1646665) (lf 8855355988668131672116) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 8707529810309797806088) (lf 16577847527) (lf 16577847527))) (node (node (lf 9740205143287027277830) (lf 3416479) (lf 7969822193439333613606) (lf 9740205143287027277830)) (node (lf 35737416622125) (lf 9298077826646756917264) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449731087) (lf 954873077937373256) (lf 7449731087) (lf 7449731087)) (node (lf 132507192090799) (lf 1153051256106614792) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 139277) (lf 783720904101576748) (lf 8781532985775163473976) (lf 139277)) (node (lf 101717107957911) (lf 918844280247222296) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511405016791359471638) (lf 1130538755796418572) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577872054) (lf 1153011674090078222) (lf 16577872054) (lf 16577872054))) (node (node (lf 5973155865) (lf 954868679756505152) (lf 1153051262549065832) (lf 5973155865)) (node (lf 4362592303) (lf 1080958476085739564) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490649) (lf 138001997414448) (lf 141302345490649) (lf 141302345490649)) (node (lf 3211529) (lf 7305739396888977145876) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 891802890870849572) (lf 7158066364012550996100)) (node (lf 15772000427) (lf 6420241635954756255760) (lf 15772000427) (lf 15772000427)) (node (lf 57729259970569) (lf 8855301946572114755638) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145161) (lf 7305649318299359805448) (lf 16175145161) (lf 16175145161))) (node (node (lf 13624270987) (lf 810737552788455440) (lf 9003056034351061729318) (lf 13624270987)) (node (lf 7717969971) (lf 810742494416699416) (lf 7717969971) (lf 7717969971)) (node (lf 7584096333) (lf 8855446073854818779212) (lf 7584096333) (lf 7584096333)) (node (lf 62129722695729) (lf 9002749775282748817420) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12013707411) (lf 810743601377476654) (lf 1153056756886061112) (lf 12013707411)) (node (lf 4362543159) (lf 131948912164888) (lf 4362543159) (lf 4362543159)) (node (lf 5973286937) (lf 1130494775867523092) (lf 5973286937) (lf 5973286937)) (node (lf 13872483031964266987576) (lf 7305793436785970806798) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 532505) (lf 954873077803057219) (lf 532505) (lf 532505)) (node (lf 11806208975238779568176) (lf 864786791201767470) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876163) (lf 140754334187576) (lf 1876163) (lf 1876163)) (node (lf 3277077) (lf 1153030366190682132) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3440987) (lf 8560172045895129923620) (lf 10000375941)) (node (lf 130303739125925) (lf 7527082309176361648144) (lf 130303739125925) (lf 130303739125925)) (node (lf 972888033719779464) (lf 8855446061760190873654) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129722662957) (lf 7231952413996934955016) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 7527046280383705464964) (lf 1134996725959720976) (lf 1071964470836232240) (lf 7527046280383705464964)) (node (lf 93089501971846011145191444) (lf 954858784151683096) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327403610181) (lf 9298239993616737894484) (lf 64327403610181) (lf 64327403610181)) (node (lf 9224480056519836713138) (lf 7969876222341210996748) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 98966046916740) (lf 900818892459933748) (lf 9003074065242245660740) (lf 98966046916740)) (node (lf 417835) (lf 8855220876281263800364) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 1130522263792844822) (lf 1827027) (lf 1827027)) (node (lf 9445872513900345131196) (lf 9076861011850404134926) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 55528894341157) (lf 1080976068271767619) (lf 55528894341157) (lf 55528894341157)) (node (lf 1728707) (lf 8855355985369596788782) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 1130531064315183192) (lf 7047258149) (lf 7047258149)) (node (lf 3309861) (lf 1153056754470141972) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3244397) (lf 9076770951952484466724) (lf 4765048839)) (node (lf 61026049810471) (lf 7379562399781945344016) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871749) (lf 1080969471202017344) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057627309) (lf 8560181037701221892104) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11745222791) (lf 5235040280) (lf 1099005860212703280) (lf 11745222791)) (node (lf 9002839869819446395028) (lf 900819985864507416) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311307415701) (lf 1130533257969762312) (lf 119311307415701) (lf 119311307415701)) (node (lf 1135041812513980628) (lf 1153056753933271052) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 31337759301653) (lf 100066497577014) (lf 9076861042636729712710) (lf 31337759301653)) (node (lf 532541) (lf 864785691690139692) (lf 532541) (lf 532541)) (node (lf 15101305045) (lf 1130537657895387172) (lf 15101305045) (lf 15101305045)) (node (lf 1157563658807279808) (lf 9076536755975767752724) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 56628540203047) (lf 1008922877850550356) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670170696942895236) (lf 7084369478396991160372) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 1130538762373087342) (lf 15369543845) (lf 15369543845)) (node (lf 3244337) (lf 7305739397988488773654) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 1153056754604359702) (lf 1204357)) (node (lf 15637717129) (lf 783705503086870544) (lf 15637717129) (lf 15637717129)) (node (lf 40136939708425) (lf 954862082821095476) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 1153002877594271752) (lf 16577781927) (lf 16577781927))) (node (node (lf 13490004103) (lf 3539325) (lf 8560172046994641551398) (lf 13490004103)) (node (lf 62125695688721) (lf 1080943082922950672) (lf 62125695688721) (lf 62125695688721)) (node (lf 6510207053) (lf 1008916274136924232) (lf 6510207053) (lf 6510207053)) (node (lf 1080995317913796782) (lf 6051171644292049518604) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3288473609) (lf 900814494413422636) (lf 7969885253729721565240) (lf 3288473609)) (node (lf 135802102669463) (lf 1008916274136809496) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348821) (lf 1130494775464869902) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986913385) (lf 891790796242944014) (lf 7986913385) (lf 7986913385))) (node (node (lf 761877) (lf 1008911880586788928) (lf 1153055660595642472) (lf 761877)) (node (lf 516143) (lf 9298167914032467279916) (lf 516143) (lf 516143)) (node (lf 1153045214564942040) (lf 138004682096688) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326217) (lf 9002839851673342902292) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483101701) (lf 3244369) (lf 1071946878650023972) (lf 2483101701)) (node (lf 1417261) (lf 7379472327789397770256) (lf 1417261) (lf 1417261)) (node (lf 57730333745161) (lf 900819986804178998) (lf 57730333745161) (lf 57730333745161)) (node (lf 13355938164705535279146) (lf 7231871349203642138632) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 3020005381) (lf 878307490117713936) (lf 882806686598234160) (lf 3020005381)) (node (lf 12282388627) (lf 94563234840600) (lf 12282388627) (lf 12282388627)) (node (lf 12396716473472877428808) (lf 1080980466318344270) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 141303419363565) (lf 972854491231944716) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14161436819) (lf 900815593925050414) (lf 8781541999571487998020) (lf 14161436819)) (node (lf 4362543129) (lf 1080980466318344216) (lf 4362543129) (lf 4362543129)) (node (lf 14564360392) (lf 1130512368053829652) (lf 14564360392) (lf 14564360392)) (node (lf 2056435) (lf 8781532962685419290638) (lf 2056435) (lf 2056435))) (node (node (lf 794689) (lf 1008916280780783688) (lf 794689) (lf 794689)) (node (lf 1153027620231151800) (lf 8855301942174068244526) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 1130533261996294212) (lf 1892547) (lf 1892547)) (node (lf 3391773) (lf 8707908119275567382548) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 9076680879959936892964) (lf 13221666949)) (node (lf 130304812884109) (lf 8264952072126085890064) (lf 130304812884109) (lf 130304812884109)) (node (lf 1663051) (lf 7822320312737077985344) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 8707691939896383438856) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1171471) (lf 107213926793240) (lf 1044943972181000240) (lf 1171471)) (node (lf 101716973740197) (lf 1135002771930857496) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632900) (lf 1130480481410842632) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 64329148440629) (lf 1153029266142167052) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 954862087049461892) (lf 954870335466537012) (lf 8560262136579375169606) (lf 954862087049461892)) (node (lf 1548459) (lf 810742496161595436) (lf 1548459) (lf 1548459)) (node (lf 2056403) (lf 1130537656955863062) (lf 2056403) (lf 2056403)) (node (lf 210014640652382) (lf 7969669061156398088212) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10773348927598900822020) (lf 1135019269370642508) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926090784102505085681668) (lf 1008901980485697582) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564549) (lf 1130538760896692312) (lf 7852564549) (lf 7852564549)) (node (lf 3227943) (lf 7231862349700968775702) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355786375) (lf 3342703) (lf 9076843009546522525732) (lf 13355786375)) (node (lf 91277957880799342247591950) (lf 864770299064221712) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 121509793800333) (lf 9298113881832055013440) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368016167084) (lf 9076689871766028861448) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 26939175854093) (lf 116561319460888) (lf 1099008059235991600) (lf 26939175854093)) (node (lf 31339772796967) (lf 100061329932312) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834406084) (lf 140754333794312) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298262528114529304756) (lf 6051207674188580175886) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 5972893719) (lf 1135007172595253302) (lf 1153055658313941062) (lf 5972893719)) (node (lf 8389107765) (lf 7527172396562072010796) (lf 8389107765) (lf 8389107765)) (node (lf 16980353237) (lf 1130504672680280102) (lf 16980353237) (lf 16980353237)) (node (lf 3187075) (lf 7305658332095684329492) (lf 3187075) (lf 3187075))) (node (node (lf 10847144912192639614982) (lf 1135023667417153620) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 56630687899719) (lf 7379562419573154644020) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986815079) (lf 140754334695542) (lf 7986815079) (lf 7986815079)) (node (lf 3391797) (lf 8560172038198548529174) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 7305658340891777351716) (lf 1204359)) (node (lf 127554490237064) (lf 900799095143333904) (lf 127554490237064) (lf 127554490237064)) (node (lf 57730333745223) (lf 1080962874132316212) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584161865) (lf 7305586267904576503816) (lf 7584161865) (lf 7584161865))) (node (node (lf 13490069641) (lf 3441023) (lf 8560181054193896308774) (lf 13490069641)) (node (lf 11216124835161333678124) (lf 9298113855443775946768) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 7583948873) (lf 954875276826361932) (lf 7583948873) (lf 7583948873)) (node (lf 1974385) (lf 9002677717688710758412) (lf 1974385) (lf 1974385))) (node (node (lf 79724123619464) (lf 107213927071788) (lf 9076689898154307928120) (lf 79724123619464)) (node (lf 9076653869361651925142) (lf 954875276826345496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401673) (lf 1130512367651176462) (lf 5973401673) (lf 5973401673)) (node (lf 7986815033) (lf 1107963581577953294) (lf 7986815033) (lf 7986815033))) (node (node (lf 12819030159) (lf 1080969471201927232) (lf 9076897092324469669996) (lf 12819030159)) (node (lf 12819292335) (lf 7084369475098456277038) (lf 12819292335) (lf 12819292335)) (node (lf 843877) (lf 1130511270958104632) (lf 843877) (lf 843877)) (node (lf 3457291) (lf 8707745989688981749780) (lf 3457291) (lf 3457291)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 7231952429390097743908) (lf 4630618117)) (node (lf 59926672416805) (lf 9297933711458680799248) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107668906183) (lf 8265060179407863906358) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943819) (lf 891787497708060680) (lf 16040943819) (lf 16040943819))) (node (node (lf 112709673787531) (lf 79170072240144) (lf 1062950674377408560) (lf 112709673787531)) (node (lf 1482805) (lf 1080958476085461016) (lf 1482805) (lf 1482805)) (node (lf 12396716473472743178256) (lf 138546787303502) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 140753663541484) (lf 1098955282677366796) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1677893637) (lf 954858784151855150) (lf 8560262135479863541828) (lf 1677893637)) (node (lf 12953526455) (lf 138546787303448) (lf 12953526455) (lf 12953526455)) (node (lf 761939) (lf 1130537656821645332) (lf 761939) (lf 761939)) (node (lf 1711436585663037500) (lf 8707754993589701623822) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 303139) (lf 1135017070347386952) (lf 303139) (lf 303139)) (node (lf 140750441906360) (lf 900815588757667886) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925283) (lf 140754334285892) (lf 1925283) (lf 1925283)) (node (lf 3178785) (lf 9003074038853966594068) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1543577607) (lf 3342691) (lf 8707755005684329529380) (lf 1543577607)) (node (lf 1062952877763674252) (lf 7379517363785671557136) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15772262603) (lf 9298059838636526469184) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873069) (lf 7969876220142187741192) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 81605370723237347941498886) (lf 100066497314840) (lf 1107994367903711280) (lf 81605370723237347941498886)) (node (lf 134702859493557) (lf 918833285130780696) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311307530437) (lf 1130493675550572552) (lf 119311307530437) (lf 119311307530437)) (node (lf 7852433461) (lf 8707836057283482812428) (lf 7852433461) (lf 7852433461))) (node (node (lf 47832446984211) (lf 1008905279020490804) (lf 9076770970644182138950) (lf 47832446984211)) (node (lf 2056383) (lf 9297969755648862617644) (lf 2056383) (lf 2056383)) (node (lf 8389402717) (lf 137999715532836) (lf 8389402717) (lf 8389402717)) (node (lf 1720439936224313406) (lf 6125057704176870785044) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 12148056197) (lf 123151745400899) (lf 12148056197) (lf 12148056197)) (node (lf 117111747322053) (lf 8855392014166615818286) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 1130537662458789992) (lf 16443580645) (lf 16443580645)) (node (lf 3375405) (lf 1153011674626949142) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208417415) (lf 3375481) (lf 1153052357497307172) (lf 11208417415)) (node (lf 96218744414351) (lf 900799095546380304) (lf 96218744414351) (lf 96218744414351)) (node (lf 990904631520952460) (lf 8855446067257749012544) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298240007367613317292) (lf 9076770936559321677832) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1140973577) (lf 123156241842200) (lf 1108016358136594480) (lf 1140973577)) (node (lf 65424633258023) (lf 900825483422728216) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106587207) (lf 1130504670935449612) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986896951) (lf 6789140487533087719438) (lf 7986896951) (lf 7986896951))) (node (node (lf 1677893641) (lf 900827140743299136) (lf 9076861052532334362712) (lf 1677893641)) (node (lf 12953559221) (lf 8855337969871575646252) (lf 12953559221) (lf 12953559221)) (node (lf 794719) (lf 1130531060959739942) (lf 794719) (lf 794719)) (node (lf 3318163) (lf 882786895388868628) (lf 3318163) (lf 3318163))) (node (node (lf 15503646887) (lf 138549404860502) (lf 15503646887) (lf 15503646887)) (node (lf 98531217785703672605851654) (lf 8855301945472603127860) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927719) (lf 5534689829625983565832) (lf 7449927719) (lf 7449927719)) (node (lf 3424567) (lf 9076689879462610255894) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335435) (lf 3211591) (lf 9002758795676143108132) (lf 1335435)) (node (lf 3154485291) (lf 79170608758800) (lf 3154485291) (lf 3154485291)) (node (lf 7047028805) (lf 7379562420672666271798) (lf 7047028805) (lf 7047028805)) (node (lf 15638257865) (lf 9076473698983914684424) (lf 15638257865) (lf 15638257865))) (node (node (lf 9597722763) (lf 89619861536784) (lf 8781623047872106397734) (lf 9597722763)) (node (lf 1466419) (lf 8855446040869469945872) (lf 1466419) (lf 1466419)) (node (lf 7583948817) (lf 1135019264605536332) (lf 7583948817) (lf 7583948817)) (node (lf 7584211049) (lf 6789140486433576091660) (lf 7584211049) (lf 7584211049))) (node (node (lf 9731932296) (lf 1080958479508570156) (lf 8781713129760258621496) (lf 9731932296)) (node (lf 1515577) (lf 1135019264605519896) (lf 1515577) (lf 1515577)) (node (lf 5973385289) (lf 1130538755930636302) (lf 5973385289) (lf 5973385289)) (node (lf 7852466233) (lf 8560117990604973473806) (lf 7852466233) (lf 7852466233))) (node (node (lf 14899724438) (lf 918844280247222339) (lf 1153056760509939822) (lf 14899724438)) (node (lf 4362592313) (lf 819750795464851502) (lf 4362592313) (lf 4362592313)) (node (lf 106994141370981130044981282) (lf 1130533261190987832) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244301) (lf 8560181044298291658772) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3424599) (lf 8707691955289546227748) (lf 9463472261)) (node (lf 90673421238059478307651620) (lf 8855220860888101011472) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119310502109321) (lf 1135007169977630774) (lf 119310502109321) (lf 119310502109321)) (node (lf 1941613) (lf 1071931485487235080) (lf 1941613) (lf 1941613))) (node (node (lf 112711552868493) (lf 79170609111056) (lf 891820483057057840) (lf 112711552868493)) (node (lf 31339638464533) (lf 864786790262095896) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309182611) (lf 1008922871206690900) (lf 16309182611) (lf 16309182611)) (node (lf 13651122103080490516530) (lf 7305739392490930634764) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 5704687637) (lf 1080971124630487086) (lf 8707908145663846449220) (lf 5704687637)) (node (lf 499763) (lf 7379481350381815316524) (lf 499763) (lf 499763)) (node (lf 1827037) (lf 1130494776001740822) (lf 1827037) (lf 1827037)) (node (lf 141304224719085) (lf 9002983963562884136974) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1400995) (lf 954875284275494988) (lf 1400995) (lf 1400995)) (node (lf 680003) (lf 918829986730311726) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 1130534361642156102) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 9076870022348193775636) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617368583) (lf 3309929) (lf 8560262117887677497380) (lf 2617368583)) (node (lf 26941189316623) (lf 819734302790434832) (lf 26941189316623) (lf 26941189316623)) (node (lf 5167996997) (lf 9298077853035035983936) (lf 5167996997) (lf 5167996997)) (node (lf 132507057823949) (lf 9002893888271801679880) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9731956871) (lf 109964249595928) (lf 1098997064119550000) (lf 9731956871)) (node (lf 134702322458773) (lf 1008905279020367896) (lf 134702322458773) (lf 134702322458773)) (node (lf 117112149942421) (lf 1130511267736879112) (lf 117112149942421) (lf 117112149942421)) (node (lf 134706483601589) (lf 9003074034455920082956) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12282159239) (lf 1135014320561684532) (lf 9076843028238220197958) (lf 12282159239)) (node (lf 1126004373065187498) (lf 819749695953223724) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 761941) (lf 1130522264732368932) (lf 761941) (lf 761941)) (node (lf 141303419248833) (lf 7969732111551181389844) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 125906229502117) (lf 131954482479182) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289221) (lf 1135002771931185198) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676933) (lf 1130537662727225452) (lf 15906676933) (lf 15906676933)) (node (lf 3408175) (lf 891795194289455126) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9739988966106397196292) (lf 3187075) (lf 972868784883105830) (lf 9739988966106397196292)) (node (lf 1071952929991475342) (lf 9298059812248247402512) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1062970472097415308) (lf 109956934778952) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584210991) (lf 9076842994153359736840) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140957193) (lf 131954482479128) (lf 7305793459875714990136) (lf 1140957193)) (node (lf 93696104730989123407855638) (lf 105558888153112) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 47834326425623) (lf 1130531059214909452) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 8560027918612425900046) (lf 7986667575) (lf 7986667575))) (node (node (lf 48929945329673) (lf 105564055650368) (lf 1153056759033544792) (lf 48929945329673)) (node (lf 16980091061) (lf 9298077842039919706156) (lf 16980091061) (lf 16980091061)) (node (lf 1843423) (lf 1130538757541249062) (lf 1843423) (lf 1843423)) (node (lf 3514795) (lf 1071938082557001748) (lf 3514795) (lf 3514795))) (node (node (lf 12416508069) (lf 1080987068958376032) (lf 12416508069) (lf 12416508069)) (node (lf 109964519030918) (lf 8265042163909842763828) (lf 109964519030918) (lf 109964519030918)) (node (lf 16040927463) (lf 7231790284410349322248) (lf 16040927463) (lf 16040927463)) (node (lf 3359035) (lf 9076843001849941131286) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 9076870023447705403414) (lf 77978150488493595035746308)) (node (lf 15637733513) (lf 1135039055815114819) (lf 15637733513) (lf 15637733513)) (node (lf 4899528773) (lf 9298077846437966217268) (lf 4899528773) (lf 4899528773)) (node (lf 16040911047) (lf 8781316786604770230280) (lf 16040911047) (lf 16040911047))) (node (node (lf 9740205143287027277828) (lf 3441021) (lf 9076626837863919976486) (lf 9740205143287027277828)) (node (lf 62125695688749) (lf 954842291477528592) (lf 62125695688749) (lf 62125695688749)) (node (lf 61028197523471) (lf 8265096218100487585864) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192058031) (lf 9076870015751124008968) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3288473613) (lf 810742501865848876) (lf 9002893914660080746552) (lf 3288473613)) (node (lf 105015777091751) (lf 109956397858840) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215052822) (lf 140754333827084) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 135805928259766) (lf 7231871352502177021966) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 48932092846089) (lf 954870336271843392) (lf 9076870068527682142312) (lf 48932092846089)) (node (lf 532543) (lf 1135001672419491884) (lf 532543) (lf 532543)) (node (lf 141302345474265) (lf 138003205521456) (lf 141302345474265) (lf 141302345474265)) (node (lf 3227913) (lf 7969822183543728963604) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1089541) (lf 3457359) (lf 972867685371478052) (lf 1089541)) (node (lf 11745452171) (lf 6641602564839673528336) (lf 11745452171) (lf 11745452171)) (node (lf 7047159881) (lf 9298023804341949300790) (lf 7047159881) (lf 7047159881)) (node (lf 1080992019110461640) (lf 8560027915313891016712) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 909820592747806859) (lf 878300893047848976) (lf 9076843010646034153510) (lf 909820592747806859)) (node (lf 12282405043) (lf 864785690750451736) (lf 12282405043) (lf 12282405043)) (node (lf 6510190609) (lf 9298167931624653324364) (lf 6510190609) (lf 6510190609)) (node (lf 7584194609) (lf 828739301008605196) (lf 7584194609) (lf 7584194609))) (node (node (lf 14161191059) (lf 878301994572759086) (lf 7969885260326791331908) (lf 14161191059)) (node (lf 3825655833) (lf 138546787237912) (lf 3825655833) (lf 3825655833)) (node (lf 123709622493385) (lf 137998641790996) (lf 123709622493385) (lf 123709622493385)) (node (lf 1693418338057388088) (lf 7969876223440722624526) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 794649) (lf 954873085252239432) (lf 794649) (lf 794649)) (node (lf 141300197744825) (lf 7822284274044454305838) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876131) (lf 1130512371275055172) (lf 1876131) (lf 1876131)) (node (lf 3162391) (lf 8707836061681529323540) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074117765) (lf 3490139) (lf 8707745998485074772004) (lf 11074117765)) (node (lf 130303739125901) (lf 810727102998806544) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044945627757707400) (lf 9298167919530025418806) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727060930637) (lf 7305739390291907379208) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918828891648401546) (lf 1134986279256612880) (lf 1098986069003108400) (lf 918828891648401546)) (node (lf 93091568025198314593337380) (lf 95663283355672) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972254741) (lf 1080987063388209238) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007157) (lf 8560172032700990390284) (lf 2007157) (lf 2007157))) (node (node (lf 116558232961156) (lf 918833290969448500) (lf 9076861041537218084932) (lf 116558232961156)) (node (lf 1414164371881738282) (lf 7084360466799689891884) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1827019) (lf 1130531059885998102) (lf 1827019) (lf 1827019)) (node (lf 9445872513900345000124) (lf 1153056754067488782) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10773132750418740527108) (lf 1080976073842098252) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1613893) (lf 9298077843139431333934) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 1130533263338471512) (lf 7852630117) (lf 7852630117)) (node (lf 3326245) (lf 6125057705276382412822) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9597689991) (lf 3162479) (lf 8707908128071660404772) (lf 9597689991)) (node (lf 34637770711055) (lf 7527136352371890192400) (lf 34637770711055) (lf 34637770711055)) (node (lf 112713566560397) (lf 1135012667535769664) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590573) (lf 8707754990291166740488) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 783705509597364358) (lf 13086867480) (lf 1108013059601662000) (lf 783705509597364358)) (node (lf 9002857884217955877012) (lf 918834384642424856) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771093) (lf 1130534357481406472) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135041812513980596) (lf 6051198666989325418510) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 48929945346069) (lf 1008906383028650038) (lf 1153051260267364422) (lf 48929945346069)) (node (lf 8389140541) (lf 864785692227010604) (lf 8389140541) (lf 8389140541)) (node (lf 15101305037) (lf 1130538757407031332) (lf 15101305037) (lf 15101305037)) (node (lf 141303352131776) (lf 1153011674492731412) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 10846928735012479320070) (lf 1080980466318344259) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412670172895966150788) (lf 7379517383576880857140) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074085041038983332) (lf 140754334629998) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3260721) (lf 9076626829067826954262) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 747687701318516772) (lf 1335429)) (node (lf 15637880969) (lf 810727101253746704) (lf 15637880969) (lf 15637880969)) (node (lf 5973286983) (lf 8265096207105371308084) (lf 5973286983) (lf 5973286983)) (node (lf 15503777959) (lf 675614714117668872) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731907717) (lf 3359103) (lf 8707745999584586399782) (lf 9731907717)) (node (lf 62126769446957) (lf 1134986279256702992) (lf 62126769446957) (lf 62126769446957)) (node (lf 7583948877) (lf 1080973869248593992) (lf 7583948877) (lf 7583948877)) (node (lf 131957436268718) (lf 639588116121894924) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 401425) (lf 900814488306475052) (lf 8560181064089500958776) (lf 401425)) (node (lf 135801968320663) (lf 1080973869248479256) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401685) (lf 137998239137806) (lf 5973401685) (lf 5973401685)) (node (lf 7986913369) (lf 972855590743572494) (lf 7986913369) (lf 7986913369))) (node (node (lf 499725) (lf 1008911876090257472) (lf 1153056760107286632) (lf 499725)) (node (lf 12953575607) (lf 7379508373079091216430) (lf 12953575607) (lf 12953575607)) (node (lf 140752589668572) (lf 138005084799024) (lf 140752589668572) (lf 140752589668572)) (node (lf 3358987) (lf 9076626827968315326484) (lf 3358987) (lf 3358987)))) (node (node (node (lf 4630585349) (lf 3293521) (lf 1098968476816900132) (lf 4630585349)) (node (lf 26941055131685) (lf 7527046280379342618640) (lf 26941055131685) (lf 26941055131685)) (node (lf 119310502125765) (lf 8265042165009354391606) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040960235) (lf 8560036922513145774088) (lf 16040960235) (lf 16040960235))) (node (node (lf 5167751181) (lf 900827137522073616) (lf 891813885987192880) (lf 5167751181)) (node (lf 16308953267) (lf 954857684640038936) (lf 16308953267) (lf 16308953267)) (node (lf 12396644405983100600336) (lf 1135023662652096590) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 141303419363561) (lf 1044912086343614476) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 945853788350218387) (lf 900827139535339566) (lf 9002902928456405270596) (lf 945853788350218387)) (node (lf 11511056563710617616408) (lf 1135023662652096536) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 15034163400) (lf 1130531059751780372) (lf 15034163400) (lf 15034163400)) (node (lf 2056427) (lf 9002893891570336563214) (lf 2056427) (lf 2056427))) (node (node (lf 6510092313) (lf 1080973869248479299) (lf 6510092313) (lf 6510092313)) (node (lf 1153027620231151800) (lf 9298023799943902789678) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892515) (lf 1130534361507938372) (lf 1892515) (lf 1892515)) (node (lf 3440925) (lf 8781695095570539806740) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221798021) (lf 3195235) (lf 1153029267752779812) (lf 13221798021)) (node (lf 846771849111306380) (lf 8855247882485865283600) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5302231115) (lf 900825484362317888) (lf 5302231115) (lf 5302231115)) (node (lf 110016382146554406048989228) (lf 9002839845076273135624) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 43433863536651) (lf 95668450738200) (lf 1062958370958917680) (lf 43433863536651)) (node (lf 134702591025331) (lf 819754091852234776) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762089264516544363790356) (lf 1130481580922486792) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8389566565) (lf 8560181039900245147660) (lf 8389566565) (lf 8389566565))) (node (node (lf 116560313360516) (lf 98966985949236) (lf 8707836089169320017990) (lf 116560313360516)) (node (lf 2056381) (lf 7822230229749414133804) (lf 2056381) (lf 2056381)) (node (lf 2056395) (lf 1130538756467507222) (lf 2056395) (lf 2056395)) (node (lf 210014640652350) (lf 8707538824106122330132) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 12148121765) (lf 116553870327875) (lf 12148121765) (lf 12148121765)) (node (lf 97926681079912863791333380) (lf 1080959575597367342) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 140754334449752) (lf 7852564517) (lf 7852564517)) (node (lf 3260711) (lf 7305649325995941199894) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10134610055) (lf 3482023) (lf 1153049058962374692) (lf 10134610055)) (node (lf 91277957943850287122169870) (lf 8265006115321614434320) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886822541) (lf 1008911876090413120) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855504637150434525356) (lf 1153030365385375752) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1140973581) (lf 10939449368) (lf 1108015258624950320) (lf 1140973581)) (node (lf 31339772698647) (lf 1008906378532012056) (lf 31339772698647) (lf 31339772698647)) (node (lf 8117540287063797563540) (lf 1130484879725854732) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1135041811574325428) (lf 1153003977508569102) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 31337759301641) (lf 900825483422728227) (lf 1153056757825585222) (lf 31337759301641)) (node (lf 499757) (lf 900814488709169196) (lf 499757) (lf 499757)) (node (lf 16980353229) (lf 1130511269750145062) (lf 16980353229) (lf 16980353229)) (node (lf 3195139) (lf 8707610881700160389140) (lf 3195139) (lf 3195139))) (node (node (lf 12282355879) (lf 123151745466435) (lf 12282355879) (lf 12282355879)) (node (lf 56630687948871) (lf 864790089736650804) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047274567) (lf 630578717843881992) (lf 7047274567) (lf 7047274567)) (node (lf 3424565) (lf 1153029266813255702) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 7969741127546529169444) (lf 1335431)) (node (lf 127555698213000) (lf 918813493921251344) (lf 127555698213000) (lf 127555698213000)) (node (lf 48933166964745) (lf 8855446060660679245876) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282160193960349040712) (lf 7969669054559328321544) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 900799099506311300) (lf 3473791) (lf 8707755006783841157158) (lf 900799099506311300)) (node (lf 11216124826914795126800) (lf 1008885487811346448) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5302198289) (lf 112155958034508) (lf 5302198289) (lf 5302198289)) (node (lf 62129856946281) (lf 1153002877862707212) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 79724123619464) (lf 954870334929666092) (lf 1153030368606601272) (lf 79724123619464)) (node (lf 9076626847213796245654) (lf 112155958018072) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106505241) (lf 1130531059349127182) (lf 48934106505241) (lf 48934106505241)) (node (lf 7986683961) (lf 7231952417295469838350) (lf 7986683961) (lf 7986683961))) (node (node (lf 14966513807) (lf 1135012670153392192) (lf 1153055660864077932) (lf 14966513807)) (node (lf 1564855) (lf 7379517380278345973806) (lf 1564855) (lf 1564855)) (node (lf 876645) (lf 1130512370469748792) (lf 876645) (lf 876645)) (node (lf 3490059) (lf 8781532965983954173972) (lf 3490059) (lf 3490059)))) (node (node (node (lf 2483200005) (lf 3539285) (lf 7305739405685070168100) (lf 2483200005)) (node (lf 59926672416781) (lf 7084333429808762830864) (lf 59926672416781) (lf 59926672416781)) (node (lf 119310502125705) (lf 100061330128950) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943787) (lf 972852292208689160) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552835723) (lf 107212048023568) (lf 1071957873766367280) (lf 112711552835723)) (node (lf 31339638579237) (lf 1135001672419213336) (lf 31339638579237) (lf 31339638579237)) (node (lf 5839167571) (lf 1080987063388209230) (lf 5839167571) (lf 5839167571)) (node (lf 140753663541480) (lf 1107962482066325516) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3556974613) (lf 95663283527726) (lf 8707836088069808390212) (lf 3556974613)) (node (lf 12953526453) (lf 1080987063388209176) (lf 12953526453) (lf 12953526453)) (node (lf 778323) (lf 1130538756333289492) (lf 778323) (lf 778323)) (node (lf 1711436585662906428) (lf 9076689875064563744782) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 319523) (lf 112155421147203) (lf 319523) (lf 319523)) (node (lf 565315) (lf 8265042160611307880494) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 1130522267014070342) (lf 1990851) (lf 1990851)) (node (lf 3211553) (lf 9076861015148939018260) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2617319431) (lf 3178857) (lf 8781541981979301953572) (lf 2617319431)) (node (lf 1062952877763625100) (lf 7527091316375616405520) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13758980235) (lf 918839882334961728) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 8560172030501967134728) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9961593105863934074886) (lf 105564055535640) (lf 1044953867785797680) (lf 9961593105863934074886)) (node (lf 101716973625493) (lf 98961281417240) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771155) (lf 1130494775062216712) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727329169461) (lf 9076770938758344933388) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10256632912558071889926) (lf 1008913530995081268) (lf 1153040265150922822) (lf 10256632912558071889926)) (node (lf 1466539) (lf 7084369473998944649260) (lf 1466539) (lf 1466539)) (node (lf 794717) (lf 1130504672546062372) (lf 794717) (lf 794717)) (node (lf 141304224686305) (lf 738671705970737172) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 15369412773) (lf 123158389325902) (lf 15369412773) (lf 15369412773)) (node (lf 125907840344261) (lf 9298113871936450363438) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241477) (lf 1130538761970434152) (lf 15638241477) (lf 15638241477)) (node (lf 3391789) (lf 8560036930209727168534) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355901063) (lf 3408249) (lf 1153055656032239652) (lf 13355901063)) (node (lf 131403384938639) (lf 900799096083251216) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062962225558880396) (lf 9298167925027583557696) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 8707908112678497615880) (lf 1957999) (lf 1957999))) (node (node (lf 3288473615) (lf 123151745310744) (lf 140753461166128) (lf 3288473615)) (node (lf 34638307581975) (lf 918839882200645656) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426915254343) (lf 1130511268005314572) (lf 65426915254343) (lf 65426915254343)) (node (lf 974951) (lf 7231862345302922264590) (lf 974951) (lf 974951))) (node (node (lf 3825410069) (lf 918839888039215168) (lf 1153052360986968152) (lf 3825410069)) (node (lf 12953559213) (lf 9298059827641410191404) (lf 12953559213) (lf 12953559213)) (node (lf 6376054863) (lf 1130533259983028262) (lf 6376054863) (lf 6376054863)) (node (lf 3350935) (lf 891794094777827348) (lf 3350935) (lf 3350935))) (node (node (lf 15503515783) (lf 138546787303491) (lf 15503515783) (lf 15503515783)) (node (lf 98531217821732469624815622) (lf 9298023803242437673012) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798663) (lf 6051198663690790535176) (lf 7986798663) (lf 7986798663)) (node (lf 3506487) (lf 1153030366324899862) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597579) (lf 3227975) (lf 9076545771971115532324) (lf 1597579)) (node (lf 3154468875) (lf 1008885487810838544) (lf 3154468875) (lf 3154468875)) (node (lf 4899512329) (lf 864791189248278582) (lf 4899512329) (lf 4899512329)) (node (lf 132506789388489) (lf 1153003977105915912) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476770955) (lf 107212047581200) (lf 9002983976757023670310) (lf 11476770955)) (node (lf 3691421747) (lf 9298167898639304491024) (lf 3691421747) (lf 3691421747)) (node (lf 6510190665) (lf 8855392030659290234956) (lf 6510190665) (lf 6510190665)) (node (lf 62129856913457) (lf 7231862344203410636812) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1204243) (lf 1080971124496269356) (lf 9003074058645175894072) (lf 1204243)) (node (lf 35737953558581) (lf 116553870327832) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973385241) (lf 140754333843470) (lf 5973385241) (lf 5973385241)) (node (lf 7047159865) (lf 8781478919489890746382) (lf 7047159865) (lf 7047159865))) (node (node (lf 14899724430) (lf 918844288233209928) (lf 14899724430) (lf 14899724430)) (node (lf 4362592305) (lf 8264961095818015064110) (lf 4362592305) (lf 4362592305)) (node (lf 1892581) (lf 1130534360702631992) (lf 1892581) (lf 1892581)) (node (lf 3211535) (lf 8707754996888236507156) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10000343173) (lf 3490135) (lf 8781478931584518651940) (lf 10000343173)) (node (lf 90673421238059478307651596) (lf 6715425569931664982032) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595131529) (lf 1008906378532274230) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722712109) (lf 1098953083654111240) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 112711552835717) (lf 107212048089104) (lf 972885277557686320) (lf 112711552835717)) (node (lf 64325255864357) (lf 900815587817930776) (lf 64325255864357) (lf 64325255864357)) (node (lf 1089987672217763986) (lf 1080980466318360660) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 16577896691) (lf 8560117989505461846028) (lf 16577896691) (lf 16577896691))) (node (node (lf 83418980840614172431630340) (lf 1135002771931029550) (lf 8781695121958818873412) (lf 83418980840614172431630340)) (node (lf 499755) (lf 783720898397323308) (lf 499755) (lf 499755)) (node (lf 1810643) (lf 1130504671606538262) (lf 1810643) (lf 1810643)) (node (lf 141304224653533) (lf 8707908115977032499214) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1466531) (lf 1008918473160097859) (lf 1466531) (lf 1466531)) (node (lf 1614019) (lf 7822338317239982850094) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 1130537660177088582) (lf 7315726437) (lf 7315726437)) (node (lf 3195173) (lf 1153052356423565332) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764852231) (lf 3342697) (lf 8707836070477622345764) (lf 4764852231)) (node (lf 61026184060967) (lf 8264961079325340647440) (lf 61026184060967) (lf 61026184060967)) (node (lf 7315497029) (lf 954868679756595264) (lf 7315497029) (lf 7315497029)) (node (lf 132507057823917) (lf 9076680864566774104072) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 96216999387271) (lf 112161125400600) (lf 1108004263508508720) (lf 96216999387271)) (node (lf 6936804533563976614036) (lf 1080962874132037656) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134705007239381) (lf 1130512367248523272) (lf 134705007239381) (lf 134705007239381)) (node (lf 139104664461525) (lf 9076861010750892507148) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 100065692762246) (lf 864791194952532022) (lf 1153049061244076102) (lf 100065692762246)) (node (lf 1548349) (lf 8264961094718503436332) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 1130531060825522212) (lf 8389369933) (lf 8389369933)) (node (lf 141304157569248) (lf 8560027921910960783380) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 8412526040113556504708) (lf 138546787237955) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172896167502018) (lf 8855446057362144362542) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676901) (lf 1130538762238869612) (lf 15906676901) (lf 15906676901)) (node (lf 3457327) (lf 1062931982679670806) (lf 3457327) (lf 3457327)))) (node (node (node (lf 79791760533807327459983364) (lf 3219847) (lf 1044926379994775590) (lf 79791760533807327459983364)) (node (lf 1071961176664260750) (lf 918813494055895056) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5302214727) (lf 1008916274136858696) (lf 5302214727) (lf 5302214727)) (node (lf 62129856700463) (lf 8781713103371979554824) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 26939175837705) (lf 138549404860440) (lf 7969876246530466807864) (lf 26939175837705)) (node (lf 93696104703966975552176150) (lf 1008911876090232856) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426780905495) (lf 1130533258238197772) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986667575) (lf 8781388847497343172622) (lf 7986667575) (lf 7986667575))) (node (node (lf 48932092846101) (lf 105558351306816) (lf 8781713156148537688168) (lf 48932092846101)) (node (lf 16980091053) (lf 954857684640317484) (lf 16980091053) (lf 16980091053)) (node (lf 1843297) (lf 140754334040102) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 1098959680723877908) (lf 3547567) (lf 3547567))) (node (node (lf 11208532105) (lf 1135030262339436640) (lf 11208532105) (lf 11208532105)) (node (lf 1035937878814244998) (lf 8855337974269622157364) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577798375) (lf 7305577260705321746440) (lf 16577798375) (lf 16577798375)) (node (lf 3391803) (lf 1153049058022850582) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p36188 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x429c8ae92710ec20ddc8d683ab24e74a8c104824ea4e301940db810f1db639f4014841301021e0c3b687c903d609643474a51a1f229443688a48a1f31b4c36a8a94a14313549484ed781021efe3df8d3590fe1e123f4c6ad23fe04b487387698bfa4a3a096c46b08ca11bc33485dd045a0b3c35691ff251e17a43048607025a34d43b48d9121f21c6495590de8ed334d43f485c10e32010c1df8769080a10441f28dc124e245523b4c6a90ed242843af858522a91da635492730b163b5c3b481070736185c14d885b0fcb21cc3f25273a522139426a85511a0a062c69b50a18ebe1614850868f036e019412c91538c2e07ac84fc69110ad1fa622d916b25521aa420887610ebe0e6c2bf829b096a1fa4417c84b105d34d6386871325524ab4389870d00860efc3b0875f073634d494883e522a6427c20286a900ca0a6c93992af90fa1f8269ac7130e1a0f5469a91530d52104437c8c8e9a6b161426a84e50aa2340c0c58d34a55b363c86e92aba52249c626a92710aa14aa608781051d692a4e9398a9301014a9e37d8217066a2982952d27f10514a861dc83f501024a6e40d8a9390fa1e0a447c88f112220c2096c46f023a19a4356929b07aa46b4096929f0d52043c54c86f915262a843688de8a35b46b4347412d8c26181c94d844907aa16ac23584650cd20efc35692a1025a4a8e110868ea5431ab41bb8760825b0d743af85850aa204b425f529b88de047430385af0cd20efc356929b0ec21d7c3478377235a0884127804f01ca038c2be819d004a04a41ae929d253e1aa40878a7aa53f363c3868d90a53b10ac2088cdea537182433486ad0d1e46b494cc22104f14a5e6d082bd1a6949163b0868b06ee491294ac4cd2527221c41ac87b10694a461df843d00860f92947c6ad0d111b0e2dd872d0d861542939c3b9036e1f2440d81ed0dfa0fda167c5db0d5a1cf433582cf08de49cc336528d8876189a945c327065a3072944c8910ff94a1e1c283a4a50b221c43cc7230ef31de443c5283876e0f3a940c7bd24ff21f440d41cb836a072a93ec1a903462c02538c1a514e149ee03480969e9705d40b481811e9549e613c868ca4ef17f431342cfa4ee1ab42ed873d0cda19ac39e86ad0ebe161c2c2876106ee176c93c84750a9e1a3c8fa91ad23ce088416752798bb611a436086e50dce135c2a8835523451b0639686c0a4ef1ab42ed873d0cda19ac3b0875f06ee159c939858b048e152434791f5235a479c167c6e7059e0d7293ac3b70b8610741e752738ec20ddc34791f5235a479c11086e705b2093a938c5850ebd1b063608550a4df0af42e28037039949b63718746a4d7048c0a35269833a0e6434740c7818e002c06546df8dbe1b642dd52678df21d32932c3710c9a1ce23a4c1a303522bfa1dac56f0e91053e39587470e921afc2ed85ba82930524006814e87670ed41a483b28ee301341f0476f800e1dc43b752638c6a1162914c077245149860af809d03311ea643d87a8a4bf435c859871721cd497692e90b10e2a437a92ec71f0e2642ea92dc5d707bd49662e281caa4af0c3c91e52558c16494e35f830d0e0d0abe157835ca4a315ac23c5085a10a1c4c843524f8e3e1c54850524d8246057a3fdc86b0ff5492e1df81b9009e0092924c4312475491e2ee846b07cd4916110824e8f4721fc3d1486790fa219a921cd1b0aa149062f2804f07c5205e4258816a47f21fc3df523d8d7e1c1a91dc601246948e6092835ca46f048c3e3c04b05ba052a3bbc7770f8d0ff61e083fca46b0f041ff5231878248c28dbc5630aae2e3213ac27506b9209e8db8826a46718bc34452318c1e0ffa917c1bb03f548b62d886e6a457088413f44ef8ad613ba914c60b08070f042015227878248963078402a44706ec30781fa8f3b21cc3ce522186f20ec2412c89110491e9643587a490cb21cc432521f8d7e1b9290ec56708e9486e2b4837d24331cac3a4521790fe204a41cc89110711dee3bd8826a42b22143eb521390722244440483f909a20fa908c7791079483e40b884b0f8948362b7847aa4170ddc8f147af8fde21ec3d75209902621fc42c5207870e0e345d052058da60db439b52038c5e19b2900c7ef10f6221a8ffc6050d1147f644788910fd547ee110827aa3f317fc31351f78b3e1c0a8fac5ab0b621a228f9c59f0b421a228d7c57b235d47c63be888aa3df181438151cb86de472a8f6d1a7110147ae44991a9238547a62bd867b0e99479e1bb83aaa3870dac8e151e5837a06fc1ae51e3844209528f0c4570aa1477e395837f0cd21d2a3c0c7810fe20bf28e1c5630da61cda1c1c38323851eb644287aca38f471c1d251dd839e0dec12751db81ca067a8ecc12b03391fb644287eca3af0f0c1e28550a3ab0a7c16451d38a1e12dc26851d1896e140a8e7c07707fd4736324823ea397158c3248738a39308841bd835ca38f46a440551c5834a06a450a51c3853e0bf28e0c5630e6d46fe2ea8626a37b17841f2469190fa1f22347c68f0b521a42406c89b074a1dfe3bf880ca37719f437d874ea37319ec2bd86fb0e9946de4378896a36b1d4c8d9c26f2363225c3efc86f0fbd46be33d8752a35b0e443b047db91221f6a8d5c123004946a64428882a34f224444751a587560d2c18951a3866e46861ba83aa8f630dec128477d8efa1ec28cfc45508e5) (ReplayFast.packedGroup 6 0x4ad295dc1b704ba07ac06892b98f9a1e8643987a0a56f06dc0f58e9101054ad62f8806103d94ab61e083faa55701cc1ff42e983aa050c172c2e906960b92954c12302891bbe2b286e98a4e162a33ac6ef0b461ba2338c6750b4219c2953c5690eae163a950c8890fb321bc3ec528f8da61b54636485f90be2c942488b1a90bf12a424e8b128d2f1d841eb412d843a09ba065c697025a10f421f8093012a032c42f8748a51317940ef50a5861e0c3410944dd89ba154242fc37906ea217c85290b1a512497a852c6b90d6e1774317867307aa11bc377928e90bf0dd41bc83a910bd220e1378883110a1f7279ec62f0d15217e8528f3d10be4a3c7a1c09d01813c6e35f86e681971a5c096843d087e024c04a83d701961d6c1d48375214a3c6c79ec6bf0bc21b9a78dc85f1e364a3a065c12d087a10fc049809501953ce61a48f138afa067a34bc12d087a10fc04980951e261a5a790c5690ec13c7617383389e37027492280c48197032c2b390b08197032c8584f138e82159c065cf130196178494741fb872e0e640fd4eb3872a0c4242fc0f910be3aca75bc59f0b421a2a759cf1b1e3a1c64790485f90be1c7c38d8f3c90bf3ce438e8f428faf201c42f4709a5421f5a34bc43d087e1c24082810f1d5e3ab43a483930762468c1d583350e321c4c75a8eb70bc21afc37391ef0e7a3acc75886971d5e1d2492f83930d660eac19a87190e263ad475b86bf23dd4a8e091814aa51f04140878eaf1d5a1c6475a47098e120e4c3a45261813a039a384c12d011a024c04a8708a3b3027406251ad8246027401247098e121d22853c72b0ec51c261d583350182006c93047058e0a16ac384412d887e02340498095025a47641bb91ad0726468c1d58209066a429c944c1a30356127459150a786ee0e4c1d8928f214e093c10d822124be1d640d181ab15922ce456e8aef071a0dcc8e1829f068e4a2444052a1910a224a947c6b324bf068c0d58b36a14f11bc06190a70036057c0cc525d8376491e30681faa35b476421e8093012a46b4922c5670e8146b61bb91ad0e8147fe1c8922aa35b0efc2b291aca3b310f41df8093012a1d248ec8349069a42c429e85650ace3c4c0cf92470bca429c12951d9887a1d24049809523b214f485851d9877e162c2b28567235b3c4c92385e51e2904b621e8093025a16848d6874921623c4e1df8f12a35b04b4317863706ee094410490d787260eaa789c5650ace0f9a096c12d087a0f5c3a4859386ee16461c983b087af164c29e8590825b10fc0468093012a04b4789837721ae0d4c8d183ab04120f5a87cc89b100b0d1c40788049e230bf444a87f590f61fd21ebc37704ae0efc83f835b06a63c541ea846707ae11b478890dda3b21542788c14904420d5c2a2812f032e1a3c34987590b5618143738f10a1af3c4c1bb812d087a10fc128820906ee0eac1c886930c0a4292789c43d1e2642c2859c59f0d153c4e096843d087e0efc0468093012a14f485990d707ce168c2cf85e10b4e179478a837b0e023c4a78ac25104ae088c0614f13a14a0ce41cb8f11033a056c012907f013a094a788c0f9021e3c4c788870d1e29435e2b38748a16715943a450b18e821d260d58748a14f027406143a789721b12096c6ad0bba10f421f8093012a04b4335873f214e080c10483a70e8315f42c543a78e821ab41d392a321613a3e07c8105021e3a3a858c24f0186027413c868ea14f47fc852c10f24ba497a83fc1bd044600927ebc059254139ee8d18144874f0e9c3b34e3f8bfa1a2271bc2f103d92a4e1c883aa8fd309643464775802e16ea3b6c5fb0e1d1da6304868c8e1f0ee41fa43f98c0e1a220e3c3b900ca0fda096c7e908de177416786ad0ed204b42fe8627251a10c421f81c71c7e3ad486990dd021600a42fb80590e2e2a4c85c82052101071e388870f2162432c7568e37040a17dc02c810500522a4c83e412d8ed21fa4096846b08ca19a42ee82cf0d5a43946c4870f21ae4aac2ee83bf0eda38bc0e382490429071e3b4812d1c720efc2ee82cf21ca36242378eaf020a1fa438890b30eda38bc83f80570bf21ab433483f908d6119411691e50b76181c0e391ac8ed31da43b6c5ab251d1da60968769214e17741df8e2f0eea4ab43b64775877e177471787750bd24a3a717c1bb0c1216ea3bac6ad059e1774334846f08ca11ac09687e9214e1da4922810f045a4ab40e3476d8eda39940328e2e8edb015c02c909487f30e9c3b041c7823a0efc0e38e651c5e39ec1dc81b70e1e39c426a92b31c3213fc17c81ed0fa21dd441083f707f212549538760838f1db40e34e918d221e0a3b6c3bf005600a4748812709ba12fa0e3c3bf038e425485283b908261c3c040909b0f0613543b6881b07ee13fc25f812b1fad071e1df81b715264aa48ad84d521f2071c3b687c903da0be47f992b3825612fa0e3c3bf0f061ef404081c7080a414c02783e4a48b0efc92285e90c12181c8d68cfd1aea36e46718029020e4ac60328a9388262a4a8d6c3bf0aa21d843af83770b0a11248d6868f07560884127835d009e0b341f284f1024a0512922c5bb03724912853c6690d5a46b433486ad214e1d82956c607251d4aa68ad870f229949ce304928ea4e3019c08c50a786ee0eac23786ad24e51fa6096846f0cd21ab43f491ff251e17a42fe86090c0e)) (q (ReplayFast.packedGroup 6 0x1c3c04c84071d464c2c8215259884e103c829524f81f2043c77951db80ca4b928e6d1d726ed42162fb92b09123017495d488580ae4ada261c5f1098521fe2df935289d31814274487d8be64b8243dc065264d0b3e31782ce90e7493c842487186e2473240dc075103521be029936890d7015c9734861877e4b1a42ac0652619214e1dc92be90a30194999484d836a4962425c72b24d921262bc9266908f175c94641c9836a07220e6c1b503990f2e1db83ca879b0edc1e643d3876e0f4a1c1c31f0705079e0db81e687ef0ee41fb41eb836e07aa0f4c1b703d1203e1cc91da87e70ee41f9480788424b123cbc80f0f2d1fe640787f88f67203c3d94801909a20023cac84d0f291e36403878c8ee7212c3b94821909620823b5c86f0ed51af643d86bc8fdf21ec3f7462d910a18b23ffc8850ffd1e4e44287928f2322143c848039122200a3c7c8910f1d1fc644887f08f7721ac3dd482d90e620b23dcc8730f711e6e43f879a800f21f400346bd90e21af2316c8610c59167642a859c908b214c2ce484390a2167229dc8490a752106422853a9007210429d4801908e14ea3ffc8430a750d1e40183468f3320041a347938ffe0d1a04dc79301351e3e3c7809a8f2f1e6404d47958f2e026a3b5c7950135001e3b580068ee71dcc00353a18bf601949cfc4830e1d4e7630392ac890f017c24352ed80ca4bb2983c417260d4aae1e092aa83f706ec0fd528983724a221d3c72d074d4ace1e292b28edb01943b652638786498a1dac72b07691dc61df8770a7370e448f3525b877e496a362c72d0d8908ae0de822a88b30f0c22c41df8372077a1f0c3bf07c10f9e1df83e68c771cbc31d47478e561d1a3a2c72b0e891d0e3958742856706fc15944bf878a12fa3a5c72b0e9547061b991c087c70efc1f143df877e0f7a9ccc60b239d488e03c9222a4830efc92051df8ade477a9cbc05f00ca3bc29cac35706a60c4a9c9c2770d1d095e34a868884a7094c1a68256a72310cc91a538f80da100a8a9c53b068e454c423538d886e4e2e03683fc849b09341ae52c580724b129c4c437270f01b49c2c6072469100621b83c108014e0e317866a9e3b0d441a48f1ca617177498553818afa14ba9bfc7e50531454e42688029037048c40d483d856a052a3e9c8070fa5206e187815e9027115c23c44c98c0a1c02261c1b704be1a7c8a943f5a13e185a1e7c03907721f2c3e9887f100e204c41183ce87a300e41dc885910ae21fc43e881310360f3e1e783d107ee0fd426484c30aee113c29d883d0a054b46968861690672214419537d8e7a1b9a962c3b70b864b129b7c3b926dd4dee306830b24794de603b9226a6ef1b049598550a5af049c2a844e9a5ae1c0226ec4e909b94dd61db83d083db06dc0f652e1836e121c13492e0a6e74cbc95a537181d60202923c07503760c3c923536f89f20fda967c1b7259d4db6272852ca6d714ec41ec83d10f621129b4c5f125cd4d9e0398402a6cb170c2f5869f0c2d4d8e18687048f9321f43e492b4a6c31afc981c5e126054d7e35f935d8c1a1c029adc04d24d54d661ea852aa6af04240405225878201e491247d78f1a1f5c30b53558fae1e329a9c6a50c2d4d4669a8082a69f139c58785310eae19d29a6ce9100f94bce03b92f2a69713642a851cf8782473a1fdc3c107f54d262b584f0a68f180418cc3c106310fee20283fa90c721fc431486990e621a29a2d2af052d4c860db9320a687138c296486d8d061f4c403886ca5d7175c975534181b20092992c06526494cfe1d18298a5d7139497547fd91221ff41a353018c024c0299ec1b701e609740428e9103cd4cde99b8abea6770dec17352e7836e4b9a99cc4c10a594cde1cc8198a64f13e499353358ba618bc355866e890f17cc243870ea64f0ee42fd932726670bbc9765331807e025a997c2eb0e094cb6175923c87ff0f04300843907fd4cae2738530a5bf019496f532986ee093a1f2c3bf07c94c9e96d83f6a64b4bb4991c2eb02bd4c66572931907462bd2990c1eb05324abe95787c8a63f17fc978531d869a09e298dc5a30e014c661c7831106960eaa3d3c87d0f4d4c2e1df804926154c5e16d84e70dd54b7e96f92db010f06dc04353158c56193a989c04523554c4625d8550a61f0964073530d87720be495f92ed25b74b6c410530b88de0f8a984c46d08ce1542980c5d726014c1e02c92dea60b060c042484f90fe213c2ce530389d60b6c3754e37836e015c043c5f91c6d02160428001010d4c062188626a5ff0edc01783d0a5fb1aac2fe868ca5f71aac91952eb877e4baa966d2cd0cd534d669a8812a5f300bc96552f78c02100a97ac1b70bf20be40f652f38c020f0421a83fea5e31afc38052ef87460cba975c04d25d54bb60db85fb03d91e463c8809aa5d710ec1f252e989ca49aa973c25d03d54b960db85fb03da4b8e1758706a5c3208496d81eaa5bf0ee42fb84f707ed3c761cb8f1ca5bb485c40e52db90961f4296cc54708e54b5e2d8868aa5ab181438592d38b621a4a968d27f10ad4b3e12f81eaa59b16c437252cb876e173426283d0a59301e491852c78d7e17842dd52c5898e0f42961c5e109c64a428dec3bf23794b0617c92b4a57f17dc27f83f68f17212c3c544018c160c660368400862f0c5c1a88318a57b00f408891d8a4df06d493752b5836e) (q (ReplayFast.packedGroup 6 0x2052970c3e307c2178427852bf8afa066a8dec71f206d3d562c190509d1b1214241905694eb13ac8de43eda06e103c81c40ef9fa2103c7e740d59ab61542068c461250500c603480d5001a057c17592bf07da48ec01f803d011e081c107803101a2120c7aa8e8d1dea3bcc08381771429034677c8ea1204a405407d80d080630fb410380d5011e01a4006815f05d64afc91d803f007a00c49a98a751de100c677c8ea101de00c295fc06907da48ec06a8043001a4b840af83972702067a068c09900ba097406843ed81aa00f4021802700d20fb495f93a31dfa3be47468ef70bde4a3490b885927761aa477953a3a57e01a406a8043007a00340af83ed011e00fc9d1848314eb29d407d80ef1d354e8e7508f5b01de285409b8a4306660a9c16f903706ea0cb453252bf80d20ff292cd20927753c1684f93ba87db0ff492c9053083a410206ac06907da0ff406a8207041e40848088ef5206e03ec2fd84832571035603483ed07fa4ec404b8119257e03541018ef5090640da06ac3fd2766120c9938ef31dfa1aa42f780d50a5e14b42608f0527463bdc9da8f549e0b14b42b28d0b09aa498c2a885851e09498e050846724c54ed69dd85c30072216490b937481ab084c77d8583276a05e47aa924d27460c3406a8c8ca76b3bec58584f7276a3c0a9d9d0531df2405481292bb0be24da434888570c2e4eec2df90412616415295fc06907fa025c07492bf04063bd481d90372042017c35485ef0e1e207c93f882d10ae12c430b93bb08b616f41f19034a57f0ff49d993b720ce4afc96293bea57f419c807935305d6493496292bea76f2c1c2c1817918fe4e8c7aa53b3a0a63be480a93b320494ec603483fd07da025c9dc820301d20ff49db930d2762120c829841d20824d0c82c870d20b64ed68528704a7630ff49d893b7276a10449de53c785d649329e2c5130a462c2a9dfd3bf1dfa3be477886a9275a1db29dfd3bf096620a4348927f278a414c3b69018a78b4da480a9397278717bc387536980ba4da29e0c5f103d54efe95d86a9277b40642fd92b8a57f403c812876d257e4eb2417c82f10b94eee2e18616a77340ec2089036a76f3bf42088ef8a76b414c80a93b38be24ae29d8d025082240a29d7c5ef0d521c3c9d6d2a509654eae77d84271df94ae602e825d03d64ae406b53a98d521a8483453538eda4b6e96d92eca5cb174c31340d181a24ade95c81e6a51b118493a52598822101c8225067a72e3bec81390171ebb17ec12e879fa5ca1db22cdc5dd07c514a635486a720cd035627b8f028063409477c90151eb63a840db825d00ba00c404c80d50f3e1e843e681e703d60bac2cd815f023e1dba236d3271df2121482b43ed80d20c741f6820708da3d7492c852f27464a342418ef31dfa3b9c1d186a90a514a3618e8b0702ee3d5c7af83a30d52312c9588c80a4b30ff418e902525760e8c29793a31eb614a60bb85289ebb0ff418e9259251a4e8c7ae8b0709063bcc77e83a30d5214a27aec18502ee3d72946d26709063bec2c181851619499e58381a718fd496618e9025257641441d18583030a2c34294caf525622c3a236c3ed040e01a41fe930d08da10442038efd208a120c96192e920d60c747af82e502ee499a236c06907fa4c3492c831d204a414c1d1841d20824b0c82c846d27463d6c172817705824adc9588ad088db416418e852909ca3d6c172817705822b5c2498adc87db0c74034821307da4a349a9852f27463d540bb8b07264e120c2fe8ef3074611b457a4f55a72e3d5c7738f55274f4e842fd825d25c94e965838c4b035e31fa9a9c31d04261f9c2c18185161a2c1c58583d7264e120c27b86af0bfa3c0c8fa8700a51b0ff418e90251df20e8c9a9852f27463d6c0bb928ca6a740941d1831d20a2160c0c28b0d251b2c1c57a84852562415c93bd1f324ed1eee8fa84c888db4ac49a943ed863a084c927806924f604643dd9397081e1f9c29793a308da1a5495883ed1de63b9c1d1817715f20fac57e43ed880e120c94683a315f231840bb83ed1eaa4ce612e9320a5631d741d9446d880e4e5c927831d08da4e947798ee71dee05dc961933905ca3c0424a92b0a74b101c18e8483251a4ce40bb8f551eb217ec12e930b26421a9c7b05339964a2be459084a10d420ecc3ad8b13164e02f44248aad112646a48e5528d863a3d5c811817725860b94817926785822b5a236c3a3251a355481190330b3e0f8c850846708da16142a847e7a49e0c7493347bb863a084c92783fd204a405477c83a304ba1f9c962852f27463d6c0bb93390d2a1eea9d1c12302be4dde1cb8f12a6730174812825d26721254242932120ae17a49a9d1f30c4d4ce68128b250d421a9c82b90550bfa48ca3f3c3a325c241449858583030a1f9a933d0271df60e8c24192668fcf415435387bb85321f9c3dd81b2a6672c1c0d28c4aa64f120c2408efea61b4964828841120b94b9641187d303d54b869709051080e410a970c41b081e4102963c4b3258b15fc29752bfa04e3d5c779902900be1a8c2f7870f2056207498592172046170c01c933926e94aee81286a920a54ade18e9051204a414c7ad86a9083a410496182e520b24ac61608adea51b0e8c4239022a4db06b45805267a04e084c80b923b04ba017482885fb264207ac35387cd0fa2417c3d0882101aa) (ReplayFast.packedGroup 6 0x1c3c40f927f10d2215c9dd8617206a165c2e087150d06412c82692b920913c068149023204217bc38a871b0e1e4e9493f8fcc90c3017c24183e903761014221903920ba409c38a871b0bde1aa483290630e1e183443092b9103e18a483088690d053bee018809501ae21f402f8483080a3f2c78093af1df51a0e13086829f8f120c83493a9275a121a3dac7b51fa5206e40d8f5f9ebe05dc50c4f01840e080c04a903b01f2061450c4eff8b5219aa43ec0d7006221f477f8f01040640dc38a871b20b64d7c82c409f813e08aa780c0d7006210dc3078f01040640e2780c7150e364194978906290fb035c43e8ef7040e414a43ec0d70c263bdc101887c9dff3bfc829844120a13bfe21b843920b93bee38f820320413bde06b806b244d3bc62c184b29dcf0e8c99c4e8d8e2a1c6c9638f0290fb46f4829474382e628720c8c4f91511063e0c7819122a50c162b4874282cf0c140af40ef8c0e100a06bc031080a025406b84410872189430e820f01de3bc4808900f202a405c38e871701f6120c80e901f2572406c3508a8c81df03bc77a8efb1df21c7438b8f011e061afc95c8707264e4eda077c05d01de41449d3902681df03bc3e490370e3a1c5c82c931f278d03be812902125be1c749e593c681af00c4046840502ce3bf480c902901f609743e4905301de21f42fc906d0e0a3bf402e82eb01ad21f680c87c920a603bc1f647c980ba4e9a0b3c2130062101443e87c91de23bcc03085f10d523a3477c88551e06059c77d843d1dee4eec42b869126e5059e77c850b0e3213e42218f0126c24ae4773932702ce2c82746c405086e10cc77d8ef70e261c642e18f031e02130c95c8efe8f9300c4109887d012a101402d87c91d1a403c80a80fb0d52120c2f7870f103e49fc416885709664eec809843d20ce13e42918a1c9d1b00c404a84050be23a347e393690d521f44348882110ae4e849dd9051087a41027e3c405204a120c42a9353265e4f1a746c4050a161c4c38c8443278e4f2c07d93690fa220849d0905926c24ae47ad8e8d02ce28623e4c405086e10cc3e490170e261c6480f901d0c164bc23e4c5f1208617c43898719274a1f249b4869110ae4eec30b904d2096413c2de85bf0c1648f435f904706664df23e4c5f1204640c481793bb0c1648f442b82eb0f9121f61098031011a10147e3887d1dda3bc47798ef90be21aa49cb92bb1df610f477b85c32776215c348927f25da0fdc17586fd249a0f4477352bb8e264d8c781487d8062084c7e38095080a4ef443e900f202a03ec354848300be17bc38793bf24fe215c9dd9013087a419c7e5c5230a26287243ec4050be23f2c43e8483257640948289369087a1a448208fcd90ae4eea43ec4051f9601742f8808d1f9a0bac92683ed204a409c7ab93a110fa10f440e927f205a408c90b88570b8600e49dd93750d46132c819902b059e40ba7e6c5f1080a07b49a986912576414442b843d277641027e5c5f10e261c647e693c727960fb42418fcaa7970174812902f10fa4ae481653c780ba416c9d390309f9b0bac852905b09064d4a7e3c08d080a10dc2198fc71f9a3bb477d87130e323c0c92a8f009f8f3f1c80b87130e32407c92a901c9f9b17c47e69043a04e410c782d3690d523c127e6c5f100ba1c4c38c8fcd0b864e9430b885910ae485c348880726d207b47ab93c71f914e9634e86a9205a40c495c902e9f9b3f34826925520954b1e95c8f009f971c1482d4f5d8ace11ca077c4850806181c8344031806203bc7ae8fcb1dda01ac9188ef9040e080c77e8ef30d524b1a98cc6172776170438f8ef71e024b0c77d52c79de63bd40b583a316162c3c57a84f9256214bc77d4fcb9eba081c7e54fcfa54a12c27e5c03101de3d747e5806b2462080c9d28fcea51b05040974fcfa04a3f3c81b4035806a4a3295cc6bf09913f3e0b583a327a62bd27e5cfd300d648c47e785ef00be120c387881f105a080c7e58fc901f61aa49634f5d81de00c495c8f5d041e3bc47768ef505de3bcc0b59318a74b120c9d28b06a66f17349ba4f5d806203bc95c820f266e120c9e78f5d041e40440b58b069ebb017c7ae93cb20414cde1079347202a409481b825d1f9e05ac99b53a598fa054c9e68c2aa5734e947788efd1de61aa42f880311dda0184077938b1df24ae40b0816d1dce3bec9b68ef72776215c348927f256a054c1fb52b99dda2c2c27c92b91df54ece27283e4a74b4e2c077803127493f46258861708b63f429d2c0f9274a120c8299015276640942f88ea1013222429d2c199257e0e4c9d253bd9f9e120c9e853b785d64d4a9d5d2bf16194c3681384fb206103be077803125734afc29752b780863d562eb83e281af4adc06b47e78a8e163a3dac16b01f228621f6c0fb257103be1f680ef27563bec9a3840f1df10fb60359231040e4c32077c0ef27164eda077c03127160fb407780f927aa4ef404487b5081e1f9a3dac3a301f205ac02d8f55202a06cc177825d0f6a1a440f353d581de05ac0cc93bd07260e8c50953d3872606629e7c05f279e3f1a7e8c5bd07c53f2e7e88fcb0e3e3f4a9e8cfc700ba3f3c9e7cf5d1f914f361cb8198a7970bbc9a953c98d5e189a9ded027081e40929dcc2ad025d4ede107930ca5bb00d42f7928d25ba0fda63fd2bf18fd4ec62b384752747151c2c55381905a)))) (q (q (ReplayFast.packedGroup 6 0x26438d91952586451c20e86a92776216491f9199203e49bc01d81cd1f6e0ad4195934ea0c3026483091830bd617bc8c8938922c9418604c8441040e42a42fd85f522ca4e1c8c8505d806608cc0e5504b8e864662821c039057a073281bc06105de07b280fc0990b8617048a392c323293f4687786a90bde120c7e7cf45202a07fc8394fcd906a2102414d2350c0e1aca403c37b23c51f4e05e847681330264403907283230e448d140ed9f9a45d204cc09922ea43bc0e0819101da044476f8253006608cc3e99165081e20a421f91830b8a1aa442685ef18ff48fc42c8616905345d404c80ed032204440e0825321de3b7c11987d322ca103c0338043077e3f4448690031f9e05e477b8fb68fa7019c2199385247643bc8c886a123061acc2138b7481db31fc8018f45032245d42c1806901da017402f90a922ca183c9c840ed80d20264074904301da120c242903722c903b604c80e9208601a48ba90ef0fa6460c91d9165081e1f2407647d3813203a48ba90ef084e1aa425988290d224da43e94c7f9e8a064404c80e922ea016c2c190432096460c82c8c7f081e407a63fc58302a231fa82cc483203d412e04c80e903223d1402d91750b06410c0a890ef084e40d48b2806d18fe121481b5043a1de1014219843f22ca460c81ac483275d3f468ba916509f2103c5b84fcfa06a2aa23dbc5450b1506460c8900322ea05b48a391750836064404c83ff0222160c04a93aa87ff451c0e090ef1dbe094c23b823308c22aaa0c8d147013203a48ba90ef03220ffc76f81111e8a106c2c18fcf22420e8c0c28fd10f6e06ca80bc8190eee07327e8c03b0ba2485c91f901b26ea07347db84c1056a4a8a7e7d14722ea106c7e7820321513f3e8778f050813083c8c143ffa1de064401d85d122ea08cc0e587c5102e0ffc80d93751f6e130493543ff883645d20c8c08f013345d4877819122ca201c8398099004e010c01f803d228e3edc76f8409098e08cc8244099a2ea06448b2840f22ea02640c89165100e0ffc8c190731f9e17447e891469f9f0ffc8c19073202e3f447e79147024600ec7db901b10321ddc0e682bd2085405e1ff918320e60ad480b501b898e4dd280bc06921de025c103843f2152451c3e4803b1e8a07347e387bc9f9f01a47e787cb040e4c948544fd3857a44827e7c069242e3f4c7e791469fa700ec9ba84c1098e052c7db4fd180d23f3e21f809687ff41cc7e785c5082a17bc03490ef040642a435487c907fe185a403d04b22e90ffe7a28fc710ad064604c806922ea43bc0c880270086010401f803d228e41cc7db8edf098e08cc1ff82331fa2108482443ff880a41220c8c09922ea06447a283c100d243bc1ff90a924f610142198439228e460c2e185f10d52185c77a88591dbe485c04e9015100e41cc7db81b923553f4691d918287ff01a430792350406448421c9016832302648ba80cd24f610e48c18fd10fa502660c8916500da02641ff91828fa71f4c85440998322459403680990f864e2c7e8c4051fa1064604c819122e91f4e1018fce8323400c0c88f448133026476f900322ea41643e990a90406081c80d47d3880a412c83987d322ca10cc21c914723063f4c2f890148fa7018404e806709f217ec1fb88230fa63c0282cc0991dbe019c826c03d012d1d0e2fe93c881db081c8544099a2ea02647a280ed0e86412e104820d20351d0e3a18067015243bc8398253046628b420d91470086025a824c5d10396483c9ba4743820643ba076d17521de040c202900321de03b485487432242082410790732306224601982330b8a17c4426923f10b21aa430b4743863a05cc1778317142103b6054904921dd0266054900322ea43bc04c80ed0e8622448549049840607fc890907304a605cc1198a0a912343bc44885fb0be2459421c918294ef062c7db4743a1de03b48ba874314ee146450a4743a0064e2c8b284150e86460c821c20f224140ee1bb83ab06a6095281cd0f90e9d3bc607c8ef09fa310cc7e85037a70a464281ac427081e460c80fd34722c940769759146a0373f3c8c1501980da0ffa3e1d2272151064607c848303211e963d287c2a02f1c7c8c150158076171430b8859242e48fc94181cb08b608b495e50118e3e45d27e9c6a921dd3f468a38f451e0a43ba7e7c71f224120f601d9375039a130441e4f058be23c127e6c719232911f6202842f228e1a749dd447788ee150423e4fc78d223c0c976801b26453d7e2fd806504be12043cf4f038bf601943488f01a61e07aa77ec6650d653bee2f784110e1e207c93f882d10ae3f4277cc2770c1248ba77bc12326813bd692c80349ddb0e5c18a44e189c24d2a746c12102ca055a018d24f006117de031936e81af183492b40318bee035c0188ef71df23bec7768063080a081c1018efd1dea3bcc2f786a92632215c93f870f1d1a4c9a77dc5f71dee3be406b8031080a081c1018efd1dea3bcc2f786a907464c6442d87e50532096492387151e05091e1238633013d21f61c783ac8e8713e43a148698d521a748164861845216ea2fbc0d7040617da40dcfcf0e1d1ed638a90308bef03e443e805f0906035c0188405040e025477d8861087a3c04434903b0f6a206c83685f70e221c3c835881f105a3d7c2598fc720de0b3c2944f5f8afe14ac2738f5e90d3017c24185ef0d52) (ReplayFast.packedGroup 6 0x39c20182590c1e4c8a987c047096243bc04c8e8300a6464420491830bd61a7c13080f301021e1c3c587e510ba0a5c9dd8617045a451c2e0928905ba4652258c4092306464434e84b1261e4c4c992c09902163a0a987c4b107a2459404c8e83005e451c016907300563edc8c884851e8a027403980e7249609640919003264a042c987532581323a0c0158fb7005e451c016907307a245942f29191090a3d1404e80732496049425880e7073210248c1869d004e17ac6ef86170b82465427582dd0cea077c1bf824306b94c3e04c8e83005e451c00084092306215c42e86910f164f0404290a902e2183c8ba9043885e48d2258d1910812460c1e8916501323a0c0179147005a41cc34e802b1f6e009c2f580e9098e46542e084b10c2e121442e8f450f1602740398085249605a498744b18812460c01380991d0600b4839802f228e00ac7db84c7232a170407483d122ca46442f5869d0c2e216c41684b10966116c920842f0b0645d2263c5e509d60b741f380bd03bd0f4604c8e8300b2464420491830bd6410c0138049008a451c7db85c3264a185c9da885d098e1e2c1e8816301054c962049183247a4642991d3c121514c4e3598a8ca5771c648ba477189ca1dc2924c617247b1a7c877506b8102042487740ed89d603b2821c0991d0601648c88409230617ac34e848116b6410c085870f0b7a170c2e0802b103e451c8ca8fb7105a13ac258845b07cd410e04c8e83232210248c185eb0902042c7eb4b5b8bd61a74240906a8813026474190ef021210248b283ff232210248b290ef16b63d7c8544b5ba32210248b285f301323a0c1009073005a48f2243c04d14e9102620480991d06121c000805500ae400c85492f316b645d421480850f0a492490b923f228e4aec04c8e8325e645d421481bb00e60f0406890431dbe3edc04e9312890f464487780991d06121c7db802b1e0a01f43c186911de242a43c2923f081249248a392bb208717448219319840a4482924c0732491121e204807301323a0c80e8487005e4b3e9249146a03b02647418429083e40748ba4487a1de464420480730782026474180810f0a1e0c3c392170d221f944168ef1215206ec9678edf013a01142438025261f048c80152cfa47610c48a380d125770804839448782a246448778ef1215206ec20480730c020f0404e8045090e48bc01282ad040a07ec18a4ef18bea4b3a243c04521de464420486a104b20a5c116809d00e6032422d84b52476160c21a9174881343bc8c880991d063d14243912108121a4477882052151102624391210cf2026474190ef01e6014c3c1808100fa026474183ff22ca3c147db8409228e4bac214917488130ffc8b280991d06108c8ba92f3081119e604c8e83005a082c839448781323a0c87780f3232219e4017802b228e3edc9759175030e121c3c184290109121e04c8e830d2249fc77884872152459403c92488cf3026474190ef01e6464402992f10f0649fc243867922c9121e1ff84869de317d44354a77857e4aea33cd0ef2322098404c8e8301e6014c97887830f0e1f9499f8ef10d2219e49738a7721513bc604c8e8300a643bc07992f123224c3c3c3882d080a10d48ba86a11de14c3e2429190a5e30264741808100fa061c0b7817b22ea400c7db92f325d645942069146a5a301dc91d52c78ba24a0a95dc5cf039949860c1808281a3174406852598be6493e0148101247b12047eb522788aa18ea830c60125551e963d2813ea0b3060c8ba501f8bea015c07a826901023a4674881ea9f9f108c8ba4f0581323a0c0b1817d20064bcc8ba4b5b81323a0c10292f32242061c8ba4a7780f248ea204c169200505962f980590052120408081650e1d0ffe04c84131d05059694d807e813302640b2938d22c905960b2912107fe17bc20443ff82ca448420490ef203e0ffc035806721523d149b4869110ae28b21ffc3ff007a059489090ef14ee025c101811121523d1420887c894ef407c1ff809921de101421e9147145a3f3c42b90a90d2201943e481eb1e8a09640889260945b1aa4208861687ff3b7c0b2912121de0824107820320e6460c85485c5046617c482e87c1247e1f9442c86a9020e185c14b84050822097c8b2939d2321059604c90ef1e0a11041ff81651dbe041c1068a7720e6094c801823325e649ec51691650086101c8a34a7782a243bc0b28edf020e0ffc782831d041a081c839825321520c5c11982ef145105961ff80991e0a110418e803d040e42a4106927b20060c5c1778a77228e4b0c97591951f6e0b941608165159d29de782820d20e600ec2e883ff040e42a4830831d21de05441779037062e1f2c91f81cd0656043c50843ff9e0a43bc106820720e642a482c8f4502223b7c1298233074629dc8a3847707fe11845b1832706562d2c5ad9209871e468a53bcf0501324bac53b505981323c14220906121de41641f651bd807a419a53bca771dbd41ae968870ea0c74a0c90486169e0b460c04c871b232a4b0c8a390ef20c21aa420e93bb1dea215c76f9063086e45947e790a91e0a3d147e8c067022202747814fcf883a43bc3548ef51dbe4eec42b927f1fa21c3c02f8fcea0c7418c839906b03fe42a2835d0ef01321c6c8ca92c3228e418420e86a91dea3b7c01e8f051e8a41a603390678222025a831d06121de)) (q (ReplayFast.packedGroup 6 0x3a0c7a2842d01e21f5e3eb8099260a3a0a3ebc81b215202647418f450f061a443eb918310de43ba3ebc78324fe3c1440d90a91e8a0f442eb901d27424c648b240eb9e0a013407591830fae29d48ca92bb01d6460c782804d0fae29d48ca85c1103642a42f880991d063d1427283e50bca41cc7e787cb10d53f3e04c8e83005248fc0e682b502911f5e40d90a901323a0c07591830be23d1420287d70f061a44435c86b21dd03ae7a280991d0603ac0148f05103642a497591751f9e45942fd841723213f3e1e885fd08624ab2782c81b215202647418f4500a63edc0158f05224205ec7e780e900fa1e149af921720064d2c2ca85fb0be245948c1807725e645d4967802b0846406a9a5cf4501323a0c029881b21523edc0158f05224205ec9a54fcf9f6e02647418f05224205ec40d90a900563d1402980f500fa1e0c34893231e8a02647418053103642a47db802b1e0a44840bd80f500fa4d7c8018785242e16542fd85f122ca460c979917508524d4c7e7535f8f061e9c1778e8ca6a74d4c8c180991d063edc015881b21523c148908f4500a605ec07a807d0f0649fc9d09165086228529a9c0991d063edc015881b21523c148908f4500a605ec07a807d0f0649fc3c2923f085649bc9d0907322ca1794027871b0e3e46548ba84e3085e0f929a5c0f500fa1e0c3489323a5ce43ba782cfb71e0a460c99190eea68f4c3c7a247c38bca1f0a991c81b21520264741802b1e8a014c07993690fa21e2c808c42b01013c1604c8e830056206c8548f4500a6404478291650bf643bc07992e70fa21e2c2098080a0230264741802b1e8a014c80880f100f9404640d90a901323a0c105907300563d1402987850f06485c34890ef01e64b9c80885950bf646548b285d5268e45d42149322a68f0f4421a904aa6470264741802b07a2406c8a393198862412a987c09901e23a0a978c7d1080a1e2c0404fcfa036451a40dc81b23063f3c98c50118b9e0b0c03e87bf03993f3e40d9183202202647418f4521de03cc1e8860900a64d2c839802d25e21e1490b923f14ee4654991900302de4d1c9879147056a0af42e88fb71f9e0522991c0991d06060440d918301323a0c877934b20e600b47a2805301e64bc43c2923f14ee46542ea921720220f44304930f056a0af47db81230c4e10149918edf04a608cc08b8a0aa6474c8c022934fa28e20f62e8883ca697206c1009182a68f026474185d701e6014c016930f057a4bc415f8fb70f06465497584eb009a49fc8ba83e5080a10c48b284f909060fca7e7c0991d0600bc26084e71f9e4dd2991c045262713ac0a6530f81323a0c01680f300a601f43c2923f14ee46542ea878324fe07342ca85d1228e189c04c8e8300a610c4202939f22c9493e592848d166d206e40d930ea47b01241f05231885e4eca40dc0991d0643bc7a280f3246245d491e91470d52206a91ec5ef01323a0c20c90ef1e8a03cc0179190a463026474184190bde3d1402990ef01e648c4991501181323a0c7a290ef01e6014c34a923d2626493c8b2868320e607f489090111037026474180530d0641cc2f78419268e116c241881aa68f0264741932509ca3edc241802b1fad4c8e04c8e83010202140168187264641ca9a0c5c520b94c962f2804f07cd4c4e34a80991d06451c212802f01021e2c42e93bb0bde4c3e927916480f301e4201524f87a201e4924c609080548f61e8918323331abc8cc52318f0649fc9cf46838bde106401685c50d0546462418fd6a0d708ac1ae5059805e020a263c68f07a111f63c5885d07a2026474184190bde185c38f869522ea1a3427384098b62168437543d1a32210248c183d11dbe131c23e907321de219e2e285eb0d3e31fc82e47d78052014c9b8447da32210248c1923d10ce45d43eb878b10ba131c1e88edf232210248c185eb01323a0c9dd8617228e16f42e0804f232a493c271916508fa0f92433c7d70f061a448c880991d06219c85480571de243ba433c409261e460a3ebc4c707a23b7c8c88409230617ac04c8e830fae014402b80fd00b242a404291650d3a3bd48a39059085e48c23ebc4c701323a0c1e88edf005203f404047c3809e0f923d2c16901051a0e3eb8080898f026474184090856460a1e8c40923060264741842b07a112c63d281cc87a310248c184c720e617148c885eb07a212c43c5885d24910f461e8916501323a0c02a805720064de485444b18962165e04c906b1d05131e25880991d06131c7a280530b2e03c40404597898e3d148c88409230617ac3c1878b10ce2174877869f0c2e165c2428682898f131c7db84b107a24594204918301323a0c04e8073264a4c9c3e180830f061a4498947c381323a0c02b87c2a64f02640ba8e82a64b0f448b28073098e3edc8c88409230617ac04c8e8301d243bc34e8175010a1e2c42e93bb228e4c9c02b9324a64f464420491830d3a17ac04c8e831f6e05d4042878b10ba4eec8a387830d223bc4992d0a90c1e48d42179175261f1c7c99144c7808e06e425883d122ca0f048c88409230617ac04c8e83261e3d1404e8073004a048c8018055264a02043c5885d264e1a749dd8617228e17042639194a64f0264741804707a245941e081b9261e3d14039809d004a048c801805509624c9404087830d2210249899182a64707f4890531380e6) (q (ReplayFast.packedGroup 6 0x26c3ea916501d61f5c10f80510bfa026474180830f061a44078868d0b42189a1d0c7d7065e087c1e8809b00a203ac2fe80991d0605ec0418785247e29dc8ca91bf068f03ac8cc83d0865f41cc1e8809b01d61764825421f87a2000c04d87d522ca03ac04c8e83004e00b4017802b005219e483991471f6e3b7c89081b904020efc975809d07fe42a48ba887b200606ce03791aa81a313741f2409b81d6026c21d9175080a0144068881f01d6026c21d9175080a026474186792242061c877810d01090346075809b086245943c1869101a203c6028800307a2096413b90a901db17ec0f540d181d61894263409ba1de02647419147005e0edc0758625080a01441e885fd00060334435916501da01c403790a9200606dc2fd81b30f0a1e0c90b923f0d2249fc42892ed03d61db41fb912102aa0bcc12c825b09fa082c3b7868d20e6114c31485d1109e03449ba81cd0d9a1af404d40eda28e21ac8b280991d0600bc0758625080a014400183d101da41cc2e880f1200606cc3c28783242e48fc348927f25064dd40e581cd0ab20da4117845d272642a42fd92ed0eda0fdc17b829f0aee12dc8a941b3880a055e028809926ae3a0a078c0991d0601442029147005e03b483985d1029a03c476f414da0ba03fc76b40f181da41cc8a3886b0132111405485d110d6459404c8e83005e101402880eb021a02043c28783247e1a440e581cd045e03c40af82eb029a4bb402290a91f6e08147e9414d81323a0c01785d1080a01440408785247e072c11692172506116c001813f813a0322078c0eb01323a0c01785d1080a485c941845d247e073428581b5076e01443098003019a047c091876f1f6e1e3c15e826710ea1c92076d14710d6459404c8e83005e03ac312840500a20f442fe80031bbe06e4100820b0b2e42a489087830f0e17ec348927f0f7240dc0f5870f2006096434685b30c6a06540cb818102120e8c0d9857f01da3b7c023809d004a4374222852b093212342b58b1a81db03ac10090a90416448434880510bf607b417590372006062c9268fb680a30f4407585fd01323a0c028805908064592075c3d101323a0c075805100ae0164854924922c903ae075886b22c903ae04c8e8301d600bc01591471f6e29d4839918301e21e8427280ec81e329d4839918322421c6c8ca82dd09d60522075c0991d06460c20c85ef14ea41cc00183d10b2e1e0c348927f0f4e0fdc07580f10bee45d409f93c1215207f40c7912105d61c6c8ca8e8d02ae3edc08f814c831f01c477c414d89ce1f1a09fca7520e6026474191830832165c3c1927f0bde03c42fb91750d220fdc07587890ff61e9c00183d1027e42a40388ef903fa0bac87791210e360e8c8ca832f056a3a340ab8fb7023e012c273814c827f460c2f780991d0610642cb878324fe0fdc07884fd0d2203ac38785770f0e1ee41dc8003019a06dc976838905e605540038453043e43bc084818f08a61e5c3ca853b068e16041d081b281e3000c8c185ef01323a0c20c85970f0649fc1fb90030d2203c485492ed05d601bc3c287a30f162174075847d249a3edc877818b02be026474186912782096c80185ef083249fc1fb92ed05d6000c037924d1f6e0e240db870f0772033408f800708a61e5c3ca88370fee0bf43548a2d053e4eec2e0813f031a143c25b84cc88fb026418e821681e3000c03780991d06460c20c85970f061a442f7927f07ee03ac1e88ef901e23edc0ad8a7520e6026474191830832000c03783e90372062c76f8047013a492c012844711b903c653a9073230607f4890871b232a0f4400182770c12012c16e812308fa170c989914681d729d483980991d063c147a2900301d607f407840eba1524bb4175924d01d53d1604c8e8302de054c89092ed03fa42a2782c00300e201bc854900302a64bb253ac0030132070453a8071042929d68c1886b22ca29d476f80991d06016420c90ef005a03fc76b934094eb0264741886b22ca01640e0918300060f4404e90ef042a09dc07380e90d521a0a437c60726cd21ae001807301de0f4240fc09924c23a0a07ec0fd0109206e1c4826f0fbe1e623ebc00307a210143ea83ff22c91f5603993848f430b5c0a4442da6a24b2a1fdc0470239099e265933681e3060489040eba64e3eda069c7fd0fd60b22001c0d301323a0c7a280530006451c017934701021e0c348881b21524c8c07580d301323a0c7a280530006451c017934701021e1491f92171e0a206c85485950be24a0c8c1845b041641cc0e5822d21de417476f8045107a006c08d80c481d7448406980991d063d14029881b21520604078900305de03aa078c0d301323a0c7a280530006451c017934701021e0c348881b215203c48b285fb264503c60788f05024601dc0af40f181323a0c890818101a63d14029881b21520bac075d33d21dd034e1e880991d06000c8a38425230617f420683fb22c9000e782881b215202647418f4500a603ac078917525d6460c0019073005a034c987901081a7171401685f100a61e143c1923f0d2221340e6886f278207b414f836904c6099c3fe87d5047d000e40d90a91e0a0134078917525d6460c2f884e501323a0c7a280530bca48c41f29165080a4e8424180f5103e3f5c3d0800301a503c67828f4501323a0c078918301ea40743eb40f18132) (ReplayFast.packedGroup 6 0x3ace0f78eb289bb15e426e54498ace1622a23d4470b761cb415591c8a88f07c434391fa99f733ec2a842f5a34e1d3c17a87fca88b0d4c1a48250a8870a2c94352218eb24882a20c57d0eba163a068c39501a114ee22785590a7550fe1ab834b039e0942a1ec3670edd50ee1a983490cca0952a1cc07124b950de33483b4a86b073c10c5433808e092c0ef446b88ca11ac2a843018bb64f7217fc30106820bfa0fdc1fb03394f0602b93c0907b485c91f883ca86301a4926542f8a4a148c28c8c8ca59b176c966542d85860732a15c2b50ce950a60328b5aa84f1bf49765425a42e5032a11c00924690fd61fa81eaa82f1744a0b5421817a19aa3cfc0650f3d505e01d94168fd317ec03286910fd1507e01d85d10395507633280c2a8370c4438254198c024ab23bac0190ee9505e941920f03953f5e2408fd68f3f17ec3cf5415827a04e450754138d521a0aa08c5ef0b8628b2a07c24b019150362e19282a81718bc356868aa813162c3af5407808a0452258c5cf058612c2a02c40d0e1d500e02280c0a803174401d8ed79dae072a9ffc16f01093bd620e8ef4a7fb4e0494153fb8b7e185a3ebc5630fad40d62089034a7f34d049fbd3d5052d49662099258a68b097c9a28ef0a7eb4cbc97653f380761744028920f25054bf631792fca7e3120c12e8b3e8f371e6c05852fb8bfa4bea9f7c02926ad4fb60c08084a7d7093c33853e984662cf29a6c057269a3bc2916d22d0cd93f5e2f98fd6a7cf02bc55a468380b21a0a9f2c06509854f8e356860524654f8630392328fd31fa40f553df80b20fda9eec62f1c5d4f6e1858702a7b301640c38082a7af16a4339459d8eee16720b1c7e5053501f602a816300f94f5691f87e2a7a3015c77853cf84be17d402b8297255e07aa921c25f24854f3604a8625088d31fe04a8214909731fc426465d8ada0df442546538ca619742dd53cb8bba176c27653c983e218429e3c72f0c6a15429dfc22704fd4ef61df83c308e5196e32d86510b754ede36d86e10b754ece2d5859f0dd54bde22592f708894ebe1c6868123694eae1cb815d03314e9e1c98766a74b06ac454539f8a421454598539d880e107c72353978c6211629cac08902354e4625b851109a10a061b18285272109f6140835304f94e4610e823ea713198423953878de20c4a5f3c329064a2f9a9bec1ef272a09ea9b9c5d903bd4dc637c9248a6df20ec8d4876ca6c71b4c36a8c8aa69715a49a553618d0246cc3aa535f8aaa48129a9c37924314d461bc875b07614d3e057823ea46348c44434eaf9d5e062c7bc534b8eb648629a3c55f0e714cf637d829f21f21d42162c22f05890ebe1ba83aea66f1b4c993c6f926474a148e053198e461b343a853138572064a8f8d26523e2064a987c1ef04f54c163be8192a59f1d641d952bb843a0a1c11f52658c9a157c39d5261a34e46ba925c55f24c9492625b850f0a0548c641a84d0a4030e1c77cc5791df1471e1c38750a37f176c33551ab866e0eca8cec2310a05466619a83aaa32b15d422951838df61c8a8bac4b70a1e1be4268888f0ea11ee61bf87b8a2cb159c2c550ef817243ba8a9cc49091e312a8a3c1cf05bd448633e8752a1df02cc01250a9839e0842400c0bd0cd22002839c54708f1412e2ee83e4a03b471c39b501b83e60c42179c55b0e460bcc39b43ff874a20248d383fea007152c23c4fd3817a04727e7c48f18913a361b68e8c8f7315a43dc4fb7897604ba7a2c7b3106d1ee63ab87b89e0b1d5c1eb4ef98df21d4276fc88124093a3616487ef1d07221c39b4ddf86e6158c53ac63d0e7122660e7884710d71cf41284847839e0b8241fc3770b2d207e37c86fb185920069d184788fef157c32387d786e61ce23e3c6d10da62fea3dcc66324311ebe33287a5817a09523d1c55b240917de37f829f0bed1e861bc8596868f0e641a347998c164ab23cbc6810ea51e5690082c88f1f224c8d492048f130b9c1ab82508f0f02a40c9476f8ab61b4439b476d8da247023b5c6fb23391ca611887548e4b1c8c366c77911291af625b87550cf3200444c4629906a13322fbd0f90ea9165e1c883b08b0314548aa44d789ae154227ec3eb0a0d137637f8750898f1bec0a982fc88fb469c229445d8af6114e1c583ff8df61d421e8c54509d90f3e1b48559015e0e8609e8192868f0384789432f8aca163217bc0e104fd0bce3bc8886846320fc44c421f910e1de4394417d88b215420abc24f044a19aa0aac4f109da0536026859a81e31ebc16540eb89ce19d2068c1ef04f1026e3268ee0813301dc1fe40518ba24172001c3d1000603ac04d87d522ca01442fd90a9040a03c2028c17d0fae0cbc10f83d10006026c3ea916500a203ac06680991d06034480190ef029a03c410290a90f4a06d41dc87850f0648fc348927f03964bb438783f7046208bc17b82f302aa1e643b784530ed503c60018099065e070407583d1042246649c940d1a1de0f44001809b02ae1e1491f921701e23edc091817d0fae0cbc10f805101d602647418ddf029a3b7c0228197269e01142eb926301a1055e3eb90ef043e055a0bec34701360f4407585fd0b7a189a078c3d101d646641e8800301361f548b280eb0742448410290a90bf61f5c02885fd01323a0c1ff817d02c645d431388470b7a16848a3868d079e03c21ffc3d10006))))) (q (q (q (ReplayFast.packedGroup 6 0x480e2e99202aa9f178c37346c5aa9e1b1460c554f8da6553a159c335066e0acaaacc5df03bd555e94481df0bbe11caa91d5232a8a2fcaaaac02102bd53fe0d4898ca9af002ca6b50f1835243c21d0c36b0aba0e82878d0f129fd554e8d38848a1e343c476fc3790b2109961328edea9d306a4a7f50f1a1e2554c0d494e8aaa743c40d48c74a1e3164c87846cd8d9a1c9a136d1b104d9545610e9514aaa352a48e550f1872643c4aa883af866e0ebaaa8c1a315b943c615a95512aa6555432482910da643c2aaac1a31565554e0d18b38aaa3068c59b453b8af212dc29d8c62a9b70e2ca6d554f8da2303a878d0fb245a43c239ac6490e6955161cd9544aa9b50cc10c554b86ce1ce23cac45f18f509961b682648e771e5439d46c38c161b0aaa4c13b272116862cf85a0aa8f08741b487928e6b1b4c39a473b86da1cea969c5ab25a542ce901862f216550de1bf9436aa8b548c1968adcaa870dfc1ae54a78c42529aaa0c01b002a039aa9fc32105f912e625c8706aa7b15ac2a8846709e51b1636a8cc2858f0a7c16344bd897a1b12a9dc38b29b61bfc0a98f10aa730e642d785b50d12538aa9bc72d05620d72a9ac5790af632c28ccc38f2331536e2bc94da84cb0a7c13246cb8d96213aa99c1b90376084a2d0c5a10d2554c634790f683a3074405f8252996f32dc5ef952f8cf62f3265bc67d196d54b601e80c2aa57054ca885529855a0c52a93c3770761099637d8264aa4b189435c552386520cac57f5521853e5444598551f8d8e0b2aa8ec6010b7509c63638270899f12dc267551b87264882a8cc2b904753ace06883571d65545e19a83b2aa2b0e2433e85790bed21e6443832b10f146960f783932349544e1a282b7047554461c586ff1e221372916c5db2459543e156835c84e30704163426d84e20d0c136550da386542e8f68ef8aa131764129447d88fa470aa83c5d50dcd3a362b18e8caa0b007400780c2aa071f6c3b35501808e011416f54af8df652baa7fd4e918e953f61c89220a9f70e1c8d7423d86c608f2a7cc625043108fe1b1823ea9ef00240a354f585c6012c17054f38e0a4492a78c01f00220302a76c37d0dc615b43a55497a92e53b2a77c405258d321ea7785250a3e321aa77cb2b0a3a2c32a4bd47b292d53b6a3d8c22a9d70dd454945038a6a140aa74c49d18c5539e2ec85d505c913be1ea84eea9cb183438354e3837a06ec13d54e1a16a408411c8ea684834a8412054df8bbe19b2a6ec1f104f9536e37f8754a9b316a4336415d82ba056c012447d910215ec23e54698e5a51a2a6bc00901cd32f628f8cbca9ab3be459851f78d7e47dc37254d384621402a68c5a10dc9533e2bc86ff09ba144425b8153233953368f69038a99722043b754c9872e0c4a80dc3972035515e1539456a6c315ec9b047db8ade19843a542f5871a1f6c17a47f1912646ea132c389234e1fc413287fca36719f41c691b32241134e2ae84d2a98f117c963426f871a19f413744d38272147c26954c58726067aa61c56b08e55286a50823aa3430e4c8d054c18ece1972a5fc6190d6552860e094a0a97b0d5c1688250a97719f487a54b9a34e46ee1c491baa96f04e49c854b58b5a16cc34454b38022008c0a354b186f61b843338744a95f1be461f526187164982a56c2a706212236446873aa83b507412754ab833a01bc0cf54a99102469c26e54a78c3616ea131c2ed04c552961ab824ea94714ac8be54a182620b7aa4fc5ff0e05527625f8550a0730e3477c4cb78d0232da131c38905e2098c81c549b897e4f1aa4cc06902bd525e1938afea92b1fd417f54938726468a92ec219042601ac92e501b82ba406a32fc5792241077632f81dca3a314448e8549182a20672a47c1530dfe0bfaa46c35705cd1d3e1b3873684cb09943a7548b839e094aa44c66504a522661be8898876b19841da47978af61e5aa43c1bf28e152168d48a74a0e714f4839548386a20b7aa40c72f044a0d7217ac2f504d551fe363884685f702a49284265868a099417d51c985524722a39c0e528e50bce368851f05e501c603880e6a8fb067c04e9460a8f70cb41928aeea8f315aca2d547787aa11da430c357069a2182a3ac357069a0b82a39c0e3004927f60ce90dd02bd27e64fc89fd0b7551c61548024a6b3111c9ac8448a8df01242254861a3ca21841ae546d808e3d0aa35c1cf042951a6155835ca8cf0efc1e08442a8cb168c8fb546386ba479411285baa8c306740cf806f01cd517e02483e6a8bb006c0af538f88964e3c221545b87aa11ca051c0a3045551660ed8252859b0b341ae5457872e0d72140c7d9050151560e7943f05bd0a0e1cc82828f130dec0e78788a8a7152c23953478c8e4d1aa28c1d704313bb61538eec83bb0dec0ee944f84420942a14c6850d0e16ea9fdc411285140d607d9034a7b317c49fd4417882e4f62400c56910012d6e2088b5a945b17bc51652dd88224b72890c38d224150b62e7942ca80b0164a02539f8a4a4e7a9cac0df272901f6015807c908f0dec423416588260592824c03b2091059e0948166a78b14849e252e780ba4b9a26ec38b09b94b1e01d92c6a8171814a0540ed80ca03b297cc42325f1099e01c8266a4cb0dc4932485380c6214aa26c3931e2550ce2ef9432a6970de49a552b7887e4ada944c04f2511512e920930b049d) (ReplayFast.packedGroup 6 0x177c2f18d6f1aee171c6bd429590e648a443981ff0412349c9fa86910e5e0a540328d0d25c6097caed8dbca5c70194af6834f06aa07a417583ab07462af40bb94311a5934361ad872d06aa096413d81e90c0a4b8a14ac1ff041257b443980011a4e4fd41fc885b0fca216490b80410e5e0d6c1aa81b91ae2017c686947d04b209ec30295cb1ade503422d83a304ae0a6414a8103045a4af4679547dabee35c402f8d0d2bda01a41a7835507560e8ca3e8975012e03640ae547d812a0e8c2a4835528fa33cc0818a6d07e229a2afbd5ed069e15241aa83ab074657ec57a80951426040ca3e8cf290e707fc10488732bda57dcae955fb82ee57e6a188d24abef0194af7c7151b8157b66cb80651ad921ce0ff820910e657b2399c6c70c7a1cca439d38d2bde21caafac35504124e341e0820d0e5e1cb41a785490a8606e430386890b76177c35c83ab2be7162c85355efa71a57bcaf58da2abdf4e34178871f1b9957b61ac835503fe08241898d270d2257bc0f495ed1ad957be0ff82091a4e4fd439782592bde35f412f8de52be3181c34955ef84124e34af555eda71a35cc2a485430b16160c0c28aeeabd71c543898d98a7eb1a449fa8d6aab93360438a8d90a7eb360438a8d910e3e361c20093f51b09349e104820d0e562044ae48d891b021c6c6c785e30e2a364438f8d872586360c90f85c309824dd427380391a4d57a634e8d8cabcb1a746c286071b19572642b8811041207fc106835506b20fe46cd8d752b9236e4af286f110aa0bc41898d47286234bc6cd834f06aa0eac1d1817715c5579610681ff0412215c1fc88112b9236e46eb95e52bcf1814af155e59aea3d7c6e955e38e5a1c02aefc59f0e01576e3028692ab971cbc39681b9077e17942dd45c78b8e572aae4c20d03fe0824397854f0a92150c0dc83c1086636acae48dd70d8610042de85df0bc637146e88dd52b97131422f83caab9308340ff82090782366c397872d06aa0d640dc86f1062605fc2dd85e30e2237525cbc2590d2505fe6ba82f106b60d54303827b1ba6097c5cb8437173a2aec6e284fb02fe351ca188d2e88670f046ba8d9b0e5e0d6c2a7872d0a920d542a183590372179421986c30b76375c189860705e209ec6e9825f172d0fe6397854f0a92150c0dc95c907820fe42f286c32b950fe639795db1ada36542f893652776367c34a83f8abb70f04397854f0e5a15242a181b92bb61b0c2dd86072bbe578638a8db2abbf4d9438a8de4abbb376c9b28dacabb7177c2f195d70be21c6c6bd55d790fe1c6c6ee55c9ab92575caec95db2bba369c35493baabbb1cb4a088715099236caaedcd9728223652aecc5ef0be235c2aebc72f0e5a06e41df85e50b761814ae555d59ada574e38a8d7cab97572cae8c71f0e26368aae5d5cb1b32368c96195cf8e1a3682ae5c71b2b96573638a8dccab974b0c38a8de8ab9357246cb8dbd26ca1c6c38f8da71b7e4b0c6db55c9ab92367c38d8de3282236bc961871f1b9157262f7869f26ca185c2e095c91ebe35baae4cf5f1ada35ec38f92c31ae51e7e12f879eab8f170c2e08db0a7fb117c2e493fd096956a61bc95a887eb01941fa55c5846a072aae1c05d04ba0fd2751c2351d454f569ea829a83f70c240fd55c18bfa182410a43f58be20fd2a03c03f280d56fe2be95bd87260672addc02f0b924dd2977c16b25dd56e63509344a27744ec899841b22ad4abe032825f1de24abc14a513b881e101c89d55b780ca4d12adac067012d56ce0168080ab63015c04041c78bf6071aad7c2bf046a0722907c03b241d56b61a3868ca7cf4f9c58d54f7802a53daad5c0bd04a5483e90783d28b13159c96c8588ab531d6c3a355a7853e54aaad2d2850e9d568e14783a4ab430de43ac83b4a44f0ca440646578cae489a918c767286d43e610e90f922411e8e3d186d7246154d637c8506a34b0cd48d2503580be40d220bc02d082d50b62ba95348f2f0e343cb44bd806e50b2158c2b109794cf603b80ee9f8f01bc7e351758af245d22fbc38b0bed436e1c5933c9def01bc77b507d87162e52787d5a101913c2672a841d1ce109861308f091e76097c787426184c2436c83e55a18036051aacfc3490629567600980090191566e00980090181566630785baab2f01241f1545f88de517aacac37d0e95564e1a8834905c156460938146ab1706e4ac5558fa446085a946c4bb2519137e15584deab1b198ca76558b837a0942ac4c7c308ed561e2ea85d905c156162eb83e4ab070cdc3b154bd86f652f2ac0c37d276e1d2a6f7c10b020a043c6f7557f8ade11caa4ec2a906b20aaca4e5577837255daa80d501019155f605d8024a51b0aa494653d78b4e16d433946dd8b3e4f5a26fc6dd074d135e26f84d6a8c70deca31557b81920462abcc095023555de0dd8210aaeb032408e55738bba0f7aa2fc5dd28bd55c61a8834905cd55be15482e685a7148c289851b16510b3616982ccaadb15fc0d68749034e284aab5c357069a0b9aa38d1e528e20d7284ec06d02350986130825d2139436e13490daaad316ac2cf86e49d5b3ab411c9026aacf148c28d8afaaacb0c945085563864e294aa2ec01328b920361c3880d1df11c2695d87092241140e2819204aac315b436f8746aabf44848f693469d1b1b4c746555d853e551aaadc4ff1f910c0e1ae830304f1)) (q (ReplayFast.packedGroup 6 0x36e2428d5cb0ff6082c6ba808719c6362442886072512374c16b81091a5e00ac0ba934c910b0424ad84851845a572c02b8d890c0e374c4288cfd0496374434dc69b021a4d12428d5cb0c0e374c11680571b1203fcadc47fb8ff6021c10b47fb8ff634fc1aa8359110a186c2ff861d0bfa0c4c42887cd172e30b45f3c6f91bd92e5e37d8dec92c32f9c60e832317d921461ac8355062606e42ec9059082621446e048858372176482c87fb1a7e1cbc39695cb0b7622146d3802f083e361439687011ae2015c6e08e370fa2249e3c59356910b0d541ac8927005e1034af18313110a0d641aa8313172e349c31286fb12c1349e3e68d7e972f0bc449ec6f9172d22161ad83551b2235f42fd88850c4a52d413d8de504be1e7c33d893c910b189c4b08327110a37b412f86af1bc92e5e96d81c6924f1cb449387011b65249e6b785fb1c6e1f4441080590df2104c1fb47fb9a4e34fc04381b919c617643fd95cb124e33723fdccd719b20d6c1aa83590bfe17f41898ceb04f61fec6734927a0b21cbc39685bb124e578c675492799b2335c397835506b21bc4178831325aa25844938625172d4b562038cdea0b31cbc39683c12a3940de2f2872d0e5634226ccc71b19d135b638a8cea9a9b1cac38695eb1b42138cab44d3f9a7e3654ae58d271b36186c6a2c7cd1b4934fe0438217010e336c69f8d97081a35b41ad8355037217646c08d450c3618742fe827b1b3e097c3cf8d4b8cf62ee26a2cd811ada1cbc1ad872d06aa16ec6a2827b1b3e097c3cf892f0cf6189449e4d45a96a1abc6d2492786b60d5433b825f04f61bec4934d3f8e5e1cb40dc83c11a4e366c2ec951c9a4f021c30982169a1b1c4438b8dd51b8a342627186e4972f1a246734873884a4162428c35b06aa09ec6c28d711b7a1fee178825f0df22e723e7cdb5081a33b23e6c34f06aa1cac14ac3ab0ec1079e396949e810f07fc10481e7052a021a2e3c7cf1b2d0a561ac8355283505fe27386e4810f05fc04382090f9a0a543fd88510b8e1c546cb45c78816171a428cdc1081636ca3fdd2c30ff6368c38d8de88ff71c54ae747cf8e3636fa3e6c087080a4e2a2e3cdb30e2a36521fccda50e2a37b20f3c087080a02640f341e9aba207a20f3c17f010e08240ff840500820d541ac81e7062650c414a927b07f210ce208841d1b4d0fe6202804106b60d3c1ac85e507c64b0c17181df0f5e10441a7835905c60d541898d971b0a35c46e08d2d1b7e0bc416086a917d50a5614a84271b6d0a5620a81e9ab9a36620f3d5d9080a010493d80e90822365c6c28d712bc618146de869f04be1c1417581e90f9a1f9499f417f810e08240ff820d1b3635d40bf829503ce0bac17887051bad079e6c48d9b0e5a0d3c1aa83f907560e8c0f391ef1bae1be461041e79b1235d41ad835504f6374c12f81e687f335d46dc85fb00ca01041aa83590626578c3028dd31b12366c202834f06aa0eac1d183f901d249ea1fcc72b04be4c8434a87611bb10a5610681ff1aea05fc6dc82091b360d541ac83111a8e214417787cf0ff636246cd872d069e0d5439583ab07464bbc61382b50da6553c6ea417f841a36240ff8d75010e1014104817f052a097c12e8dd30faa345a14acd751b36351c177835906aa0c44202835b052a1f5413d81e6852b35d46cd8d4705de0d641aa831106b609e40f3cd891b360d3c1aa81e682ff05fc10681ff1aea08246cd8087080a4e646eb82f106b20d541898d8906b60d3cafa827b03cf0eac1d18b9482ff08346c481ff1aea097cafa8dd2810f08240ff820d06aa0d646938691052a366c6ba8d8903ce351c0438db907f2100421b8dd7062605fc8e74087852a083469386910412366c0ff8d751b12079c6a380650bf603b49768ef125ce0964175808725aa374a1fcc20d03fe082414a8d8908660f0469386911b3635d4397835b0a9e15241aa8543037257d413d8dd30bea097c0f483f905e21b0c6eb43f99ba636ac6e28d890a8615342ef85e31ba2375427684c50d361acc5ea41e78e5e018481b82ef1de217a40f38b971ba50a566938691041207fc397835506b24fd41fc8859242e0a5418888730be24da49718d0d0e5a34fc6848d4500ce4b7c6a785c71a8601943858ef10c0a352a2e3c72f0a9e15242a181b90782182c36195cb0bbe178c6a08d490b8e353296fcd4505e24b7c0f48d4304be03bc6a552e3a6d217c49718d3f1a124cbc6a782f125da07a46a1825f086e1f546a5532f8802350c03280ed1de2096496a8d4aa5c717c43978d0d80c240dc96081eb1de2367c6d182592bb521ce0ff835906aa082414a83111a4e49fc3968d3d10e657646b8806310a61c3c6be870b0c0a51f214ac1ff0412349c9fa83f910b2485c14a85e90be23434aec429583fe082469393f50d220a54971936903da021c348932f03d9021e1758d270d223bc493f8209010e368c6cf95f51b2e3f1e37f81c6810f349c3488ef104120d3c1aa80871a3a3794afa83ab1b820e8ca188d3702ee3f1c04a8af4a5c70a540ff8d2724fe21cc6b8870f2ba6579c97155d39ae251f62408d78a5c707fc10495d490e707fc1048d6d1a4e4fd41fc8859242e21ccae94d0d86b20d540ff820910e60c4c1e0872f0e5a06e4ae585bb1ade178c6bd82672bf121ce1e0872f0a9e15242a181b90c16100436195cb1ae6) (q (ReplayFast.packedGroup 6 0x73c16e84c11a5e05ec0418785242e56ec1e68dd108b619ca07ec1b7040207f46cd872d0e56572c3068d0d1bad03ce0db80f32b96183407e871b0e3e1c546e690371bd103fe35495e881fb06dc07995cb0c1a07f46a68da281e710642f78059036e07f408480fd1b0236546d086c303aa073c0798425277503ce017885910ba485c3c5940d0102116c07480ff01e633d48ec8d1081fb04240db80fd0ff61c54428c6c91bd11fee02c81b70e5a1cac2f186c305ba1fec4398785242e1b9426084508ff705ec0b78d2101ae1c5469b46c38e5a1cacaa740fd821236c407e818702f605bc6d48d2b1a82139c91b40fd821236c46c184190bde0164361882310421e3442e808301fa21fc0158cf71b5a34ac16e94328d8706dc20c86c31a8257843e4c72d0c1a0c3c38546c38e5a214c9ae8db2821306dc0fe81090e363652084c1b703fa106402c802f0d8621743c580810e3604246c046c98e5a4d72361c5ef27761c6c212c6951a8906de3fd87c9036e35ac3618d6f0d9235c4a088859242e06dc3e4808719ae1b0c6b784250ff61b246b88d271af6099c692804b08a2130416b814b024634f402c885d0f1605a443946c99a4e35ec261870d1af9130e39684c28d8706dc3fd87c90d9235c42a483bf037217942a1872f0a9e1b0c6be8d270fe31c346bd46c9ab96013c04381b719ae1fec6b587c904160fa402c86c91ae61124354810d1df612046bc86050e2635f2364cd271af6170420c80592b96013c5ad8a2d021a35e442b885d0c0a49fc3c58d7d10a6020469e802b1a4a0b5c27292a285b350cc08e425b8e5e1a4a0dbc25b10ae1a4404387fb036e1f246938ce90e1a33ac38282eb061a4ad4669425b810e1fec0db8cd90f9217c4397854f0a92150c0dc825b19ba0efc2f286a91a4e33a42e0870d0c2e33ac361929c84b7021c3fd81b719b21f242f8825b19d21cb43868ceb19da0b642058cdf0987182c38042d98e5a1cac9dd93650d2a339c3b0833523dd096e69387fa836f1fec69387c9036e1a4442b825b08321fec16c86c910aa1f443c5805727de17c4397872b2b8e185c34a84c30e1a340c4288ddc89871f240db869110ae096c20c85f10c2e1a5402b87fb05b21b2426188550fa21e2c9f787f11a3a1c1430283332bba50cc6804d1d8e5e1cac0018d0510a3092ca6f47f18e5e1a24af18de48d93015c6938d8f0e1a3474af18d9085b31f2412d80570ff6572c69382d91a3a363a16cc7fb0f9206dc3e8878b0d22215c12d84191a4e015c9f788550f920b643e487fb25aa170451642d9945a170468194331bb9096e0db869110ae1f443c587cb242e1f242f887fb0e5a1cac12d86c91a7e572c2f283bf0e5e153c2a4854303720b642e08dbf1b961b0c3898de88d93349c3648d831b0e4be46c746c9ab8e015c2f886c9005e10949ba887327764d9442a851f0d2a37246db93e11b8d1b266d887191b5111462e1842525fd096e0db869110ae1f443c587c90be21fec693825b2b96114416c462d8e1a000a228c0570b7e17046c78dbf1bba10ac9f7842f2616340a16cc42b0c2e1aa4af2425b8ff6349c0db869110ae1f443c587cb242e1f24ae3842b0be2185c12d86a91b05096e2f8861700ae00bca0684a9010106de3e4842b0ff61cb43958d3f0ff61f2416c8d33036e21743c5885100ae1fec3e482d91a6621743c593ef10ae3bc49b485f103da0bac9e082591b5e344c67b809d04b64b046a0806f08a2369c78180e9249a02040158d2a88a31cbcaf8425b9b5e1cbcaed8db2836f571c02b8ef10be207b417593c104b2215430b86950c5a1c34364802f076e4f04146825b00ae3bc42f881ed036e56c43c2878b242e503422892fe8d931cb46d991ef1b5d18b63478de288a31b2442284510c5a1fc2699c5f100ae07b41758d271b1e1c343828d909a4f1cb43958d3e85b31f243fd872f0a9e1cb42a485430e5606e41df85e505b234cc3618d910e1a349a699d5cb00ae1cb43958d851a3a349e69f8d8e9a3b17043868d910c0a2d6c6c642d980ae1f242f887fb1de23474354810d1a4e0b6416b8de31a6617040158e378c2e4d54ad84d2780ae3bc42f881ed05d6349c3828de49a4f015c778872d0e561c346934d1d8f924da4ae593c104b217c402b81ed0ff61cb439586051c6e46b49f78d1d1f8e215438692d525b650ccaa78d02a5b71cb4395954f1bb94b562f2872f0e560b640e78ddd1a0611bc3394fc78f921fec2f8805703da4da4ae586051c6e4f0412c91ad1a3a215c93f8fc69a3b015c9f782eb1a3a3414354810d010202140158d3705ae50cc00193d910ae49fc0e381531a9e01bc92651ad8be21cb439587830f1649fc42e81c70d1e1a5430b86fd0b8234fc6f44e37ab961814303872d0e5637043868dbf1a7f0b64aa74d27aa9e378a42ac6a527b1214601788848f9321443fd820b010e338c6ba80571b1204343e48dd31de21a843e893450f1608b4040802f005636ac69782d725111f263fd820b10a235d43e4886f0416362404388552b96578c6938dd690ab082c6dc8d89010e338c08681b90b5a18146eb88551a8e349c027908500de00a40158cfd235a34ba693cdb919c604346d5802f21091f266ba8d890e5e0d6c1aa82791a2e1a4c3e48b978c0e36e2428c7fb0416021c6718851083e36aa428c7fb0416021c67188510826) (ReplayFast.packedGroup 6 0x26b646e81a7135926d601180110289052e03c8d690046004415a82c3029634e24d8c1ab113d269e8d391e8925f12344c048fd87860efc9c443cf879e23f4312913a91fb1d047e68565134e15a44da86d106e6154c1e783d70eba1cdc4e3888113460d1c8d38797125d230e2b4872b07860f1496d43cfa5c63f341e083bf079e26c447e88c3012a111247ec3cf034623f21e7d245079e278424789cc879f1d041e083bf202211141eb913b012a0f3a453c981034a239a1e7c5b30b4a159c33585650b6e007ca9687610dca083c10694b320760b948c087d711161df496a88b31176228c1e788a6a5ab068c473849111c14046808913ba5aa44ec34b92e38ad21d0296ad13b1f9a0f5c3ab946712ea26d44e38741068e15944d1892f134e4a663cb91ed2879271e7e688af035225d248fd181138e193448f51818c8e1924489513b9f9a16cc2d283c10b6e0efc22183d70eb61d744da89b10e8215942b389a70dca267c33586d10c8e43b43549180a0a31cac3b04eaba19e409411c8eaaa06f0e4494c4fcda06e3f3420d90509f9b40dc20d83c125aa0efc7e6820f21fa44ec81b84050b5a16942c1818511f223649588626a5ab103c81b513ba06e103c89d52b59d8e062c7c95237a46e42f289dc3bf22760f047e6903720a242f41079237874643f289dc41b206d41461e083bf081e109c89450379f9a0f041df9051256a081c96a92e3211640dc89d8695256a1abc3589237226e21b6240862b10d94bbe1bc83752a0d40de82883bf206e4ad2971c40720a14b7e11a941ea5b715f42a8486d8be621b28abc7c102c706940b150519f9a0f041df912720a2424c10392daa0a30f041df91271f9a4144886820f25b5414697183c125be432c18e83c120a20784109810f07820efc89385d10076455c34a86af0d6245448a7825f046a4fdcae252e387820efc89384050b5a169420e862722994b7e1e083bf224e3f3410692db883a453296ac407217d4b061198ed4a56b10442039134a46f101c89c4fcd9f9a48da4aec9ed0daa257291bc3c1077e48dc72a84071cc548de1e083bf0826107c89351d98732067a8d6c5672779451e37c800290db019412f886d1de140de20290118b5a16943134fcd88520f041df841b081e394a7e3c37b039e52348ee4ed7854e0dec8a34e37a34e1e5a6f1c3990339275e3cb89d69b9b0f041df93cc9b97161c2c291d69b6f126c4dc4da98da226f26d0c8e1091a239a4eecda1137212944ee4da1891a12644e34d9f8eea039a6cec03d28dd366634f93449b2b10ac2e1802f250634d46b6464f8b3e16a43374599a5ce16643274d6d80a603d48084d4d80b200b476b4d498b8a185a6a2c46127e535062e782bf07464f540e44d3f8b96571269ec5650b1534de1d983ab06f21d7a699c5c5145934c601d93749a5715a4ad44d279b4a1c7c6ec4d219bca1c546cf4d1b8906120468d4d1d8a92150caf94d1187f23762686c5f1021a1aa471b4d058d324c52675c4851a29336e3ea819e99a71cbc71f4cd18e5e1cac355866a999f1cbc1ad83550d121a3c304827890e7182434948559a061c34682485388c226e2428c9dd0d42362a02fc05f09064f0a40ac4b71f9a4e423fdc72d0c1a4f6a361c54906aa067234dcdd90bcb1c346f545c78d0219f464042678826101c66e41d999be107c6d341d799be36f46c28dbb036f015c34d417b8e9255b450f81a514dd03f6350825f09022f3a079cdb9080e36aa043cde50e1a378a02ec69f00ba4d1203cc1b700f21014964807901e606dc100808719be10ac6dc407981e606dc0fe8201037201e42f184251b2e36e407e8da72b961834af740fd837206dc03c85e3084a03cc0eb8dbb040236e46c286a901fa04340fe8d97010e1cbc39583c7088e05ec22d84610ce6092c67c417b8b8600bc9418815103220b43c684b5010a15fc0c3817b1b6e4cac69641d7836e080407981b900f2178c2128db91b0a1aa4043872f0a9e1cb42a1863d03ae11cc2238da708be267c63d8e2f0d65075e07e81b701e606e403c85e3084a361408682011b7207f46cb95cb0bd221fc42e878b27fe02146a1818702f636dc69684e3246d01e60db922500f104265888b050c9a2aa203cc1090c7a01e407e80f3036e07f41008d971b723614aeb810d03b1042607981b703fa06e408481d70bca171a0ecc85d0f164fb20ebc10900f203f40db81fd0d86177c0ec81d71b3a36b46c58ddd2bae043442c885d242e1e2c228826727fe130469892a31a911b0e08480f3036e07f40dc85c78b8e1096397872d07825662084c0f3036e0804397872d037236e46e883c10c1e177c2dd4079836e08040fe80f30bd201e42f6810910a101e603c8db882131bdc3648dd70e36368a07ec0f3036e07f410080870e5e1cb40dc8ce319b6337c1e0860f084a16ea079c0f3010e042466e80fd036e080467185ef03fa336c396872b0d861c6c6748ced2a9e1b9416e87cd0982334434a93b48d8706dc100808701e6338c0fe8cdb084b178c6cc41d58c121cbc241869304ee333a084c1b70402021c0798ce303fa336cae5860d1ad903f60db8201010e03cc67183e9253903ce20981b7040207f40798d9b01fa178c0ea40fd836e08040fe80f31b36016407e8dab021207566ea87110d92375a084c02f036e08040fe8d9b0e5e1cb4395954f0dca)))) (q (q (ReplayFast.packedGroup 6 0xf041ad834f06aa006406985ad0b6e007c33584930936099c42988af1b3e165c13d83ab0d62080c2234853877e0f0c2a1847510a611ca133c1af04cd214e1a7835500320ec43588852916717bc45f48538a920d541e083bf033e044422389ac8cd7006406981a711cd03160d783c10e56006406985b30b4a00441df801f0ce619ac06288b31b76376c6d68cff0902214a459c72b11922146246849b116519ae00c80d310a219aa1e2c0790a92150c0d783c107860f146b1848101a923264f089b90c9a2452428cdcd093d19ae2d9872b0b4a19cc2a1896a803306bc2d985a507820f3c464875d0eb6161c2c280190cda46b448f91d71b76376c2408850803319ac0d783cf119216142c3875d0046006400f91d706aa1f34adf946123f60c240af466b86ee0f3c46485850b0e1d6c3ae85b30b4a248c05e866b1b9623861ad89809193164c45185690aca16942db86e5035e0f042b385b300220efc00f867301921ad448f91671dc2464c8a49197090211846d489e0917710442158e5284cf346c0d783c119d636f20ecc26703b1228e2be858e913f47b4925483f872e06720d7c1af01a652d41e183bf107e159c8d684750cca255ca78483f913e2574a5a81af01a61d742d985ad0022007c45188bb107e032245dd4b5035e034c3ae85b30b4a26ac2c986729147228c45981a311c1228ea5a81af01a6227c3ae85b30b5a20fc0d780d3133e15944ae889f0b661694008801f019219cc4d594b5035e034c3ae85a50b6e0ecc35c820f0dca37bc46488a3117602bc32686d11db926aea5a81af01a61d7408e83b31347083c35c499fa96a06bc0699441113d20fe41f869292bb52d40d780d3113e1d742d985ad06f2257244fc89f12ae264244fc89f12af06bc06985b30b5a0d1c3494923a3ae0d3c1ad8079049d227e0d487eb834a227a164c011003e03220d7c2c91b4206bc3f589ab296a16b42d9869301c2006401182c90732127c0cc815f124614f42bf85a5078200442db83bf078a53f44ab92090d5e1b9c221852b255213ca24fc99f1372127c4d1499f891a124c4cf49ab859226ac459848d116d26ae16484a71b6d05fe0bf82de90fb0dd443e48d9834e06b446c495d8b2e1a4a47cc2351a8122fe2e1803b20c50b26a5a83c3077e0b2447c8473298622fc29e85b30b5a1a4c49cc0e123b1248e070819e917f24e433b81ab11761db444091a7109222fa47cc1ab034e227ca5a86ad035a16cc2d680230d2603841cc8199023623e41d9859729320d3418482789207069c481414b8296257248fc91f1412248c32589cc932322b40d188d8930301e4128497b80f20d6c1a7825092d70f0c1df847313b9255e008801f2a4e55ea49cc9e109362322497c3bf078a246e2b584f291fb0c341d948f99302124c24d89751b9a22b23f5c92f12f5034e4de80d313211e862ae86d523a51d161bf86630e890b262b788fc81a716dc2d285ad0b66034c4fc88f9063a1e8449c949312ae0dac4e089b513560cd44b5829f059252e43f540d391f2524c4ab833512d60a7c06948ed8eb2198c9a940d381a623b447c831d2926255c4e087591d1a280a069c8f9063a1e8449c949312ae0dac4e080230022246c10e8335028a25ac14f83891356034a4ebc233032526ae1df83c50d8e1b4c36a8a031356279247cc9d714064b3c2db85a50b5a16cc4fc87a11272524c4ab89c100460044345867d11f205141958f8a93af524c4ab85630f4224e49028881234e275a3d0c9ed2926255c4e085a5004600442db87a114061b9c36981451f851e864f687a093e3198ca2749eda92627b4a49895712d60a7c19188f92a5627c24f6c3910b4a004419a81ef07564e6c1a681df04f6084c3578d36938323e409b895711f20694a498990937b069447c487d866221f248bc375122d26ae2b684f2930f0f0c1df8669017a48324a6c3672039132ea1f884682971b444a6409b8296132c04d4917854e0cc417144cb8aca15b42b585430786138426548cd854e0cc41c78310899716cc2d28011003e132c48b818b11da03243398ee1130e069c466864d1205261e501864d1235245e2658011003e23b44c380c9034e3f3474b44cb9382069c470409b8296008c00881470136132c4768567122e23b41e08fa50b6616b42c98347114e12043498fbe922f0efc7cd8011003e030c74b8461020a22ca476c8ed11f206942c9899091db06b40d3859311b1132e04d80230022051c00f84cb11da26ac46686d1120615bc48b88e09357069c4c3856f0da2280a4c3c91b0022007c4e08917819202bc74b48ed877e3e6c2d985a50ad2159c3398fb908be1b444e644cb877e3e6c2d985a511da069c4f285690ace19cc4de845f1f71026e2d985a50022007c4c3818b1356132c4768917034e27942b485670ce627b44de80c9013526ae0c58011077e007c76680c90ace15bc4d581a7202223b24c3c9870272164c46c81ad11f215a4808c6d11205261e47681a50b26261a7e6c0af119926ae4f2813911f1052e0a591d6929b1b4c4a6414b829613040118011077e36d426581471a71052e03c834f06b2008c00889ab029625340a382e6938f1c045f349ab877e36d403c8d69007617341a78359078a13cc4da82b505c226ac20290171a6126ae2d685b7138e1c045f389aa938f0f046e183bf1b6a102c3e7820f1bb1) (ReplayFast.packedGroup 6 0x358c6738d791bca00b408590848817102c340867b17b5102e5e5867d19650c062e38d4b1765079e03c8d63046a376a0ebc6b12811071e6b8872f0e56083c66f8d8500ae042c0e385d30d621d0c3368dbd045a56e20e3cd8500f2356c3978dbb046a075c3578e3e81d7079c6e181c706023764075820f082633b218dc72d0bbd071e0e3831b1afe1b245f3431b860237640e3831b1bce17f439689c68637004433b81e1060237640f38dc30e5e0d6c39683551b2609ec12f879f125a19eca538bb8838f0c046ec81e71b8603ac03c8d69040a083c6bf8ced1b26071c01688230f1a2212180c3011b9e105c07587fb1afe079c6e1840b1bce0c046e7841500f235a42e2831a88170c046e795e7082d0c060f38dc308220c021fcc25f16890c0607583010ff635fc03c8d690b8a079c6e195e30c0a379c18dd3e51b250c060f38dc3063633b420c8ded060235fc1fc82eb12790fe60f38dc3083201e46b4802d0bde17141fc893d0dfa102c9ef92810395102e11686130d36106403c8d69005a17bc2e283b9036a1cac37e86f527be2074410923f109e21740e686431a920ad46f0869524590fe639586fb18650eb637d8b588603079c6e18d93002210642f780791ad2184c39683ad1a921a6c34f86a51bce0c046f043ad883201e46b48059005a249c42e431b9bda079c6e185ef1b260c6c1d684fb1b690eb630983f88637079c6e1861308160fe46da41e78e5e1cb41d6831b1bb218040f343f9a5861a6a18dc31b1b9e0eb42618ded268617921d6c3ad19da0fe403c8d691b6a174401d831b1b9e364c08685ad1bb24bcc6a88055010250043c28235242e3784941845b01d61804397872b0ba6189c1028cd10ce61a546bf8de7045a4d122d6c3ad19da364c1fc80791ad236d42e8803b1a1a4b246bf43ad87f236d42618ded075a37642f68d9309f701e46b4854906aa1aa46a28d07084340540cf43f99b6a0fe420e8dd88207097c08183c287f336d41d6841f19d90eb610780ea8637130c6f6835506b20eb46da83f91aa213ec9648d7f06360be461684210846376480c8cec87f3130c6f6871325a237621d6c4c3075a18041fc44178e2637b21fcc3f91bd90eb62618ded075a0fe63898dd8875b1cbc39681e78bae1dd491a40eb81d636941d681e71bda1c4438b8deb02fe373a1d6cda500f21cb41a7872b06b23764693871b07f2373c6f5870323ee167c2d940eb81d60eb49648dc2875b004407581bb075a369403c8d690e5e0d6c396834f06b2105c6ec86030b7617542eb85d32b0e37ac3e78de11b26094415f82351691105e075872d06aa0d6420b935d0629105e075830f07f103ae1758da500f235a41d68ced005a0d541ac8d7f06260c449cc8dc325da1f2c3e8923f0f1629dc20b8deb1b9e03ac0e6931f0b8a37621d6cda506b60d541ac8d93075a019c035806d00d2347c13c8d7f1b863544188825d05de16dc6f684ff17390eb62d683ad040e19ae396835506b20c4c2efc5ff0e0105fe03c872d069e1cac1ac817e875b16b41d68079069e1cb439583590bbe05fe2ea817f2a0d177e0f38ded1b4a1c446f545ad9b4a0eb407585ac8b673c6c27382de81d701e46b4872b056a0afc15e8deb01d634e22d6cdd9075a34442008dc30bde01e46b485c51b261cac2d692c31b6a00ec20581cd0f8a48fc40b88591a624a0c30b887f0982116c34a92cd1bc116b66ec8da50e3637aa1d6c3ad1afe373c3618da50f9216b21d6cdcf1b4a0eb46a885b31b86103c43d45b383c201e491d8212875b373c6d283ad273216b21d6cda51b26373c0f0834f06aa0eb41ad8dc30b66579c6f3827b04be103c1d18ba08b6f01e4396949f24b916ce6e78da50b5b1c5c6f645a5807e49ea253d3630f8e30021e7c373015e47c21e2c357069a0b7a1e1c23327f10f0600880b52af90efe7a58dfb02c2384217bce470822392a0ecd56703b10b2600885df27b90ace159846308be3b12159ced508c244da0eccc6918de144457f40198da2156c8ba401183b2006400881a91321076600c80110fd622b20d7c0e1073248aa00fc39905ed006600c801f079e0acc16481af03b2372a164c01112ea069446e41af879e161c0d783c3077e0d1c6e58355069e0d6c03c8f130222093c23a83c1078a122c16489131b1a08cc68043c18022229a164c48b0d0224c20ecc3c1077e0762159c3cf003e15f42c780d38aca14b200fcdcd0032007c00888c30ec1007e00f83ce8137150c2a4858e803f06bc00885a5078216dc293857d11861b94453809b233612048b6401981a62364008c011003e0b2400c85930ebe261c159449b86e6064a164c5ad003d0ace06981a71b41052e33d8848818b0cd469b4023871a43e2008c011003f006406989b10032069c069401189360044070957880230b2424d85ad018a16cc00f822b0032034c1e084a7112646a41c98023002216dc1df80952346111c0a28d3705660d741af837925de240c497855502961cda2d6cdcd0935129e0d388e70f2e234224fd217258d126e00c80d30936124c335449b803226b2164c01901a6127c00c80d30592214445b84a713710b2600c80d313ba126c2d68441059204722d6c1af0b66169435b86b30eb219ca24dc3bf0782110c00c80d30c4a2772133c54906aa067a062c72b0b6616942a183bf07860314239866d035e)) (q (ReplayFast.packedGroup 6 0x338c20f810d2802353402b8db9259235d216dc35b069e01e4127822d1abe174401d82031aea072c3de869106360b6c6dc431ba4fe101c9d08fd11a2d0b6e01e806d012e044468b92e70bf2130c6eb41d781fa01746d581d70a920d5416d8407083e36e4671806d04ce0c6c8e7819c8637153c2a1872b0dba46f423a42db81fa01746d580791abe174401d81d701d61cbc39685430e56153416d8dc5063619cc22d92c710321ddc0e682b50dce375427684c5056a1cb439586ed19161b4c6ea431b81fa371403c8d5f0ba200ec2a1872b0a9a176c9e58dd5259620643bb936303990b6e397872b05b61a54350866d23e6374a16dc3550a9206740cf810f00f2357c6a28cfd00761cac1e18dd305b60c6c22d849f10550f0e35690b3127229ea18dc2db08b64b1425a42db8e561b7495e91cf19c63f5c6dc405d83ae03ac03c835b0a9e0d3c2a1872b00ba0b6c18d86ad078611d49f543c3878646f466743c380ce333a18dc41d0636105c1e1431b863617ac35480791dea33c420bc03d0a920d54834819e863717ac20e86a90e5e15241aa872b1a8a22fc6a4845b10b248fca0f822d0ce6176c21085c3007648fc0e692171a621b5468142db81d6075c02e841d0b861aa403c835b0a9e0d3c2a1872b05b611d412786710d5a0c6c017810d1a1a0f0c2f58fd71dea33e49648cf2878701e46b18d451a010c6e18d8ce685b703ac07e81d700ba1074354872f038e0b6c18d927319cd0c6e03c8cd50076170c397872b0bd64d9445f885908b6485c91f8d31283e073411686730bb61b5467442db81d603f40eb805d038e107435480790a9e15242a1854d005e043416d831b0d5a358c9b28fd710ba03543c5860f010201548e78d3a8637107403c872f0a9229ec49c87690602358a16dc10d01d603f40e3841d0d521cbc34182db14f60c6c3b4827702350c6e9648c811b7a121418080e11a290b6e00886a9021a1a0c01781bb083a170c35682db26ca216442e9217247e1e2c69881cd1ada0214040813b00aa4b2468a8d431a5a027402281b285b74b246de41c780f2085202ec6a900f235642e2805d045a08cc67b81c71ade0b6c66e842b005a343216dcd6f00f235642e2803d05b6570c68981111e850b6e9c58432838f071c1018cdc838f01e46ac86a9021a1a0c0e3405d80f235642e286a900ba3374215810d005a343434181c71add01761ad834f00f20b6c1278d590b8a1aa401e831b1b5e080c6b793fb1b4e01b404b80e902220174689431b8d5a1a3c1018d6f00f235642e2835b06aa096413c87d51b4e10cc1fa42db8d521cbc1ad835505b6337418d8433021e0f0c30386ad0faa1a2c101827887874b246d780791ab20d6c1aa8d6f04f6097c02e8a250786344c0888cf686370d6c1aa8b750d5a080c6d78d6f04f6097c59e42db80f23564215802d16ea2134356923f1b5e21642f58d4883af03f4075807906b6153c1a785430e56094423981d71ab236ac6d686a9036a172c11a82db16ee2db4487864108c633dc18d821519ba1fec0168db3109a17b4379859c8637080c18d42db85b6167c6d5842b08660c6466e42db9b5601e46ac8dad046a172c354872d0e56105c215843305b633746d8806d0dce043c15a81c90f821f9414d839b10521d8220bc0111b5601e46ac8dad046a172c35485430a9e11cc1ad834f04a21cbc3968b6d16ea243423186b30b76570467b8e2f06374af46b795c31a250b6e21984c30e1a36ca0ebc5430a9e11cc07e807903ae0b6c2f384170022106435280790e5e1cb422f841d18f60c6c4cd86b31aca16ec302870d1acd1066008807906b60d3c128872f0e5a357c11a845f0d4e2db45bd8911080e1acc5cb85ba882f00442a1854f08e601e41ad834f04a21cbc39685e90b76105c6af823508be244220bc41d08be266a16dc0fd03ae150c2a7847300f20d6c1a78251082e0b6c2f685f1083a117c5b682351ace1fec6a9441780f20d6c1a7825101fa15241aa8d5f046a117c3538b6d16f6101c3598cdb1b710b6e20e86a50b920c6c22f80790e56185c83188590072485c69183cb05b6130433a431b8d4a172401d82351095075e03c872b1ac23744354803b0ba210740eb831b2776216490b923f1a620734260942a863717b42f880030ff635da0ebc0111ba201e4397872d0bce37740eb85e90be216ec0dd8d7683af01e46b085d100764eec42c9217247e34c436a81cc81fb081407e41c7a592369a0dbc23719e103f6075872f06b60d5407e81b70c021f543579278836f105c03c835b069e15241aa85430e56083c0eb827b04a210640db8ce71b92376c0f384290d4e243418d8b74836f01e40e38d5d1ae633840db8dc6838f01e435081c719ae3354672825f046a2d14482831a838f01e4214810d038e35dc6b0825f0bea015c74895b2838f1a842a7854309f641642eb862108e61e540e344fb80f22434496823504be354a20cc20f00f2361c6b58d551b1a3364214802d203e41846874417a5e61b0a18dc62120b1071e03c8d6f1b5a33746ac8daf036f08d40db40fd81d600440e380790e5e0d6c396834f06aa083c07e86950d5e1ac430d862104f609442dd831b08262684486892d0d02079c6c6431b99ae3364673886d19c903f610781c706360d6c1aa8cd304f6105c2098cd719b203f4673441786b60d5413d80790602) (q (ReplayFast.packedGroup 6 0x150c36190510d620b6c23982ce85b70044034872f0e5a175c103861b0cd655542dd42cfa94e251412dc947091625220f3c355069e0eac396872b056a541c8288011056a079c01f872f0e5a186c31085bb04af00840a241e780f2079c6ab8d650582348a0f3d297057e0b0c69441d78ba606de358866c81ff01740db80ff1a5e01e41ac834f05be36246cd835507560e8c0bb8ad081ff06dc0818079042600fc035809701fe36ac6c48d9b07460d541a783ab00f2357c1ad854f0a86099c0888cfd049e11d4119846116c503fe6c48d9b07460d541a783ab00f2357c1ac81d7090e0b845a381e7046a03fa0dbc0791abe366c08182b5057a06dc69741e79b120e8c03c8d5f06b60d3c67e824f04664aa4553816b1a8d06de01f854906aa4aa40ce410380f2086207fd30b1ba103f603c8d5480bb01e402e81e701fa17146aa40fd84ae03ac02e80ff01fa040c0db81e71ad6096c42e878b00ae01e46aa810b2b65096e2f895e90c2d095e12b805d19b1095e0f380eb01fa017407f810300f235ac6aa8d8d0b8a4fec9c58d8483cf03f402e8d88836f03f402e8d8900ba03f40db41c78e5a1cac2f08d088207362408181b7810e10ac213841d19b2361c6c184c325864a7a081cd8900f235546b585f10e5a040c6c281b725da1a4442b84c91a923644351870d1b160b3c6c741b78e5a0bac8f786fb1b21040e2a4835519b503fe07f854906aa067c2a48355031e0c240ce40ff80ba03f407f95e91b1103fe07e805d1b12363407f8d8500f235542e2820316b6016466c40ff80f235540da8d8d1b1217ac2e280ff03761cac21282031a92336442c923f020600b40e68d830bc217746c78d8b0d6618ac64989af0d95040e03c8d551a92216491f92170b8a1cac01d906308be362c22881cd0bb613049b18d8e81e710cc07940ffa592021e6c484111b09017607e80eb0e5e1cac02e81d7038e010c07f85dd2616412c2cd866d08b61a5435681b70406153c2a485430a9a021c67e81d5084e33ec26192c310a9021e03c854f0a92150c2a680870206357c21384111aba0c6c06a4103806608cc0818d75020e097c9a28297000a1e6c3f1410382060fe4272818b1a49021e6e98427082237246de84c32586021a0eaccfd082233e20dbc1c70a920d540ea80fd00ba03fc98580eb0e5e075c39585dd0cda1ab40e380430406079c1ad835504f61a542cd845b036d079e03c8dd31ac634044488d78836f152404b80e900f2153c2a1854d036e354c7af938b01a906de0db8d7519fa097c9f441b78b8a17ac433861719e6216c12f882d157e069c25a40ff80ba071c07f81e7008615241aa8097033e004402181d70e5e153c396854906aa150c070811101b211e40db819d07c6243459e8b6f02ba167c3408b590d262dc438586ff1bc9079e0e3854906aa075207fc1c70a920d5407f81d580d2019c0d041c983ce345a07fc0eb01fa01740e381d50086075c1ad83550786080c20b8097083203fc12b8dd11b7208d42e581c904f24fc468b425781d603f402e81d7038e07541e18203082e010c04b841901fe15241aa85c50392067a0f3c4111a29072607492c300861cbc2a78543022211e40db83e307c2167c27281c90f821f9412d825904ae0a5a0e4d05d0392340c1618cee81ff0d6c1aa872b0d6609ec3b0839b0842079c07f811105b510866e88db91ba608d435392ae883335d42088d70882f010c04b854f0a92150c68e83350d86493420b94c5022211e220bc5430a9a4b821fcc4271ae50f0e0ea81d706b60d5410183c31ba235d411a86a7082e1f543598dd304f60fe220bcdd10d4e08d46ba835b06aa345c13c825d10522d121e1c2030786109c6b984c325861fc46be43c383aa080c02181d706b60d541e18279270a079e35980ff082e2d145e781e7046a121468c44178a9e15242a1854d04ba490a1e1c35b06aa1f54359827b20ce03fc16dc54f0a8611e40db8b7b168a097c6ed84631a0107560eb80790a9e15242a1854d1abe0b6c06a81d5084e357418dc4c32586359c3868d6483ab15342a780790a92150c6af82db01aa35842df852906b60d541018d532b86342c3ea81d50d66079c13d825f17710b6e03c84111ac216fc516885724fe017c685806703aa06dc088809d04063c0c6a941d580ce01e46b0854f0a8646f423c8cf108c62db20e3c05d03ae03f40758079038e0b6c1e181d50a52357c6b08cd51ab610ac5ba85bf145a1acc42b821524fe017c18d8d0a83ab01e420b929d0b8a085420c885910ae48fc93f884d000200b466f8b5b2786075467344198d5234cc6a486f70ff6370220bcdd119c636e408685cb082635321e1c2db03ae1cbc39585dd261619b433986ad0786338c67e8db924b2374a1e1c01107861a5403c872d253a24345b78653042a17a40f88d49167a2164340923f268234021e1c079082d0b6e0eb80790e5e1cac16d85dd261619b434a86ad0786105e66a8d5b19e249646b143c3846633f46668cf9021a1a0a16dc07905b604341e18d611ba2504c6dd43c385b604340db804900f208d43538d5f1ab616fc02c8b5b1df6079c2418d0b042a0c6e397860904ee1a4a16dc07919aa08d467241c781fa4b240e341b780f20b6c0db8d6085b708d41198cfe83af01e41ad834f049e4c2c470405d81fa01e402e8d5f1b5617440eb822d05b6) (ReplayFast.packedGroup 6 0x96e12d8239046e40ba12dcea5046a3ad20dbc105036e0b041ba85a7001e00842dc81b91cf61b9c12d869f0d360e247b382351f050e261c4823502ea38a21c4c1751c85096e0dc90fb20ee096c7e142c1836e0ec212dc2350cd506de0de81bf04b60d720c6c6570da6194a082d1e5020a06340db825b875255da0dbc1b707660cd412d42b98ace510212dc021002e057cadf41b7837606e40db8214838b038413c41b787660c741ba835f0b4e16e43738335038a06dc0d385b50b4e06ec0dc8e8921f6465c83b90ab005a4d3433686ab233507164a988f50f2a27fc4b381370ac60a7c39d41b7834e1a6a0c6d1e5020a0dd41af81b7041e06320e1c1a711a506368f28375020a0d7c0db83a905820c740078021012a0cd473d818d11a625140d389530bca096a0c6c5a70b721b9c8f2835f0b6a06e40e2818d05721a6c0e181370ce63d8215cc1b920ed0716490866b1212158c14f86d30e7506362da85a7001e00740c6869b05863e0c11981c30ce6032474941c3834e17943ca418d838607142d385b90dce47941af85b5037606347bf90ed2102439433693d70be21a5422d822f218e4c2c0c58eb4845f1074831418d8b4e16e437381bb037a08bc1198ee3022209e47e182b9026e23fc46a88cf031a0e24402888c8583169c00780210b7206e400e80c1114a228473d889d0dce1dd409b8e951ec608cc7bf41b7801e00741d982c1018223143eb888b0efa158c45088a50b6a169c2dc81b92a6606dca8387cd0eea1f223e6d03d216a08cc76042c1876616d42d3800f004216e40dc82c12a6606dca838145223e40f485a8f890cd60b0c11988d31d82069c088944d12a50b0616095328f9343b483882bd13ad0b061d985b50b4e16e40db95070b5e169c00780210372051416087a30f92234c22081a70c4e4ac44a942c1837205dc46982bd058241c23e4c1b91f4e1e8c0c288d28f473e247da82bf1ec10416007801d01d2030408787a3020a3ac23d1c00f003a03a406085b50b4e19b408280e90b6a16bc2d381bb037a16e400e8e8f0f4609ec6cf47a38d5a3ae23cfc1bd037e0ddc1ae479b92b21b4c502479592a61b4c4ff4775918a1b4c45247698cd20dfcac5470b87261bde1bc91e48deb04f446946f3834e06944c641798de605e40c181851bf51bce3798e4902ee3802379c18102ea3e1a0b6c16d0de605a40ba8f4c8de705b470081611c2d05b60bc818302da37d2376c377001e06f40dc801d283a562a36fc1a511511b2e2be8017003a4afc0ce839901cd1b260d181a911ad190e37f86428d87256c32489588d3f241c36989208d37234c36988fe8cd7241c09b88ca8cb723ec32488fe8caf256c36a89e88ca71b444a54643853e54fa2fac60126cd12962bf84a5249e2c6a252c499094a2c4a2f6c27f29c60fe2009c0130012030a2f3c39326a116061f585808bcb15f424f45e187323c4a2efc2290cad17461cc80e10331171e1cc80108b8b0d8491345bb850a4a1a2dbc6d522e911fe23f84810ffe224c3a645b3a932003493d45adab7e13eca2642c9844248ac13c91e30592093a2cec57d101d00462be8f13002206722a6c37d0e8d092636983292b490916122824906b914a620884ad254a4f0a27dc09d008a0042262c06702224cc20a7c605243218bc0a744c380e60ff224fc5670b1d121e30288110d221fa42d891da88a30124a2f83e70bc21d2a0d9c63101421162008c011036510ce0089462884b0044ac044218022521a20cc01128e1105e008956082bb00440ae43f9802251ca1e1c01110c10eb6008944686b300449ee42db802250a214ac0110cb5099e008865283e300449db41e9802243ba0f3c0111ded0756008907e8393004436f414f8022053a081c0110b750096008802481ff107ca63405f88224eb402f40f381e63cec241915081e712042428f3081d71d7c878408781ea464202ec05d03cd01ae8e28af50346299202ec10300d6072402e80ff03d215241aa8087033903560318b5a810f0d6436492c92b92099c16d80790a9e15242a1854d1a421a7c043885901d603541a783550756120499940eba47e03ac4338cf524de33bc01f829525d233da075c03d20d1021e03c8d491aae1c546b3406b839203ac02e80ff03d207c430992c901e64b0c04387cd0d2a01e403583ad01d204440ea84111b2e356c6df82331a810eb6021854906aa49ec0ce406b808601ac1ac86b32616046404b43598e5e21ca0f8c0ff25924a720e4c1c9020703fc309805d02050726075805d03d203fc03c834f06aa0d6403581c90756429c1a3933105be01ac03c835b0e5a0d3c04b81f103de00f43818961049e355c6d18d8119ea08cc1d641c98022184c96480f30f9a06ec397872d039209dc35985dd03e216ea0e4d2c906aa184c07992c3010e1f3434a835b04fe072435680f7082201e46cb8d5b1b7e23e46dd431b8ab61e8a170c04307c10b6e2f685eb1bc90b3e71b888083d3079c07f805d0e5a4d740f44295824600fc41e41e780ba01e407f8613042505fe0bf81e71696191c5a941e78c9a1924602417f980e2d543258c1a81ff03fc0bf872b01d601741a7835503ce188414a41e7802201e4397872d2aee16ec301821082ff03fc02e80eb00f20d3c1aa83590756079c170817f1a39079e00880eb00ba03fc0f38355069e0eac397854f0e5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x235c0e28929132e16d42d785a70376003c01085b912861b9c0a286d3026e3dc47bf825f0d263eea32dc39b0cb61a6c32b468b8df243d232dc1b106ca1b2c0d2868b038a0e5c32d88cf050a1bd2345c6cb038a06941cd81b10b6a16bc2dc870310f621b412b868b0eea23ec36194ba90f70e6c32b46cb83520e6c36546c98d9222a2436c57d254d219e0de81b926520412141c797125206ec0de80e10505218610e826e8deb23bc2d781bb0b7206fc38086f510192156a1e88539102469c90046cd865225320e9c1d3289d18be35b862f0d71108637c8ef90a321b320edc1db0841214610b80410425213630080770805182630482771e79212e023940e907b1cf4966466f8b6219ba414c59f07c5203e69f823527ed021e2098086900b15543699285240910b6017842308590b26006800902bd0abe1ca822104f207e4395837f055e543c0f442af86fe1cac1ca8221055e0b223fdc5792a69091603c8244879f15841e747a1827a1e823f8c3212b4d1fae355920286b70d4c1ad41b388d206ca3f4c07919a9098e13482628fab52ac4fe43ad83ba0eb2181c39506051f3e1b495148bef15e42fb473586d21cd2263c327098d1f2619e951287870e349b042cd80f20b321adc35b07851e961c792208ed30dfc33487a4836306c43b4479f8eba164a0d8c37f03611dae05e94888ed306f40df801d0de51cee16791c28def044410a46f38e56550a36fc5b50b4e06f40dc824f2842562a00ec6f7003a264c37986df04ae1da44bb848f12f91b7e0e286de8de71bdc00e8397132616d42d785b90e061cec344897d0cf643d200ec79f0de60d2437b86df0e5616d40078021037e06e400e876b038a0e5c9d382570afa1da4ac584590e7a0ce4173814709c234f23cfc6df038a1dd41b2876b063a4a1c40491a70f2e27643cb83972376258a3bac1a5119d1dae3cf86de8de71bdc36f81c50cae16d42d785b90d1a1bcc4c9892912fa0e5c33f87030ed6257a379c1a50bca1dd232bc6570de6235a3cfc5af0b4e54ccabb80950c4d1e6e3cf81048dbf030c37b86cb8dbe22720d8c6632b15030e36580c329fe03a40d893a48f2b0dfc4f8477591f6238c24788de8e771be44c4470b8aba16de09e85b68d9715a436587571145030e06181bd03720de412781048d97030c074872b037a06fc365870b06ba0654747470b81d215f400e83492a72518237bc72b0e15030e074800f003a03043b480c28deb0c7418946e9843a19fc44191ca80bf120c02f469f8afa067234dc69f0b7216bc38081bb037e1a6c18e94c88d371a6c0d288fe8d371a6c0d288ee8d370e1c1b281bd037206944068ef9112646a43eb91c10c7a06a434d889d0f620d1c4658285119d1a7e34f81a5064a235234fc3870d3e3be44b2845d13a11b0e37d88d48d3f0d941c3889b0efe0e942be88932352069434f819d06920e6447f88cf0fae0a1431e958b11951a7e00b95548cd71c04189465b834a232a1e8cd3d0aca0f4232bc6f3035a23d2329c5190dfa1c8a2bad1a926bd07160dd81bd07320712239c21d0cfa0bd21c4c5af0b4e06ec00780170372025c313821485830b0437a88e8858304e409b894a84af095c4828929051e24ea12bc25712160a2c48e4257850a0a1c4c941c38d5640b2082c393020906de26a9308820b468c082872b036e256c1a783ab063a0cd447f89f52b4e25b20dbc1052346169c2dc872b0dce06dc1a783b103861d7c34a82c10da60eac12b855506e215d41c486d306e21cac0c6805d0a9e150c239864d28b6251a239c6d30e7222048d38453066a25021c4c1bb037a18f4356873904f6220449291a72072253a160c05d080a1cac2da81bb037235946bd8d8f046608d46818ddd27ae075c22d846f1baa36c42f888be84af169c2dc872b0dce16bc3ca83350e06259c37d8de8838704141a783b1036e468c2d385b9020a1cac373854f0a8616d43ae805d0cda095c1c481c3140a11cc1ea86a7031a363a12bc5a70b721cac37385490a863774374818c8387169c2dc872b0dce06e4324879b1aca08d46c741b7a346169c2dc81050e561b9c2da869f1b1e37ac0db875d0cda24743538ddc836f468c2d385b9020a1cac373869f124237ac02e890712321d7c2aa85750c4a4814a998881066a469c2298908820b1bdc2d385b9020a06dc0e182c123ca0dd41d486e704ae194c107863d0d72196c7e181370d85194e31e869b031a194c32489a30f35194e329856511450b060de81bf05820dd41ae42c1838606dc08281bd037e0d7431e83a913460b0212bc00f04ad0b061d4891d0b4e16e4373869f21f61a94107918c838706dc082863d0b5e169c007801d0756070c49095330cae247432382c11221195e1ba8907124254cc0dd81bd037e0ecc95886af1232470c13d88810aea24148d3838d232a1d449c389088387070c1d54653834e27fa1c4c389140a192c4e443898c9a19244e141c3836e04141af837507660e2432485b92a66541c0e185af0b4e003c0dc801d0f36189c12d80950181070e2dc95332a0e06ec0de92b10d5e09ec32981c312a5194e0078021028a194c3ca88f5065604dc7c64653834e15d40dd81bf0d36233c8e0821d071a220486d91a711aa4e1c3a84389aa660e2495889ff034e23fa1c4c63d0b5e169c007801d140a192c4e482c18c4e025421f80c108ed) (ReplayFast.packedGroup 6 0x2d723bac2390352187a3b9c1cf0f610ede4328772800f0edc0034773876e210a381c3b710891bde1db884e8deb0edc3b946ed8df630da34dc0cd02a24afa30fc69b15fa187c36fc6df057208e458b849116411b7e34d82391666127459046cd8c2a1c9a365c137027230322f6c44d08f107761cc866506f608840ee880728d225ec05f81c5239217b2364c37b0f12073c0a18f148d871d842c7469b834608e233cc4430c164e3a266c3c7099919ae33294768cab0dec0e481cf0caa513a30fc61f0472068c598465ba352377a314c52f2691187e0d582388a6b147c368821f0ed90d0636986cc847308e453681a514390b2e1cb8425013a3c4a11cc5350bce2a6c1b985630a6a28741a08a312926292c09b832b23861b4c746888711160f3c14f87ef0efa2a0c52e82cb03260ae40e080a9047208cc19a87cd245a42e21a0c535143a0e4c335837715320eac18e9493149604dc8e18e8d11020d048d391af151114d654b81a714390ede29a83b7034e23c229ac3b70aae144c29a43bb8c3e1ae21dcc22702b90ede1db83b9131e069447b43b9876e23dc1db89ef076e0ee44df85610a3214d21dcc3b713aa0ee44f783bb140256844fd86f90a3247a429a82310a650eee2b183bb11020edc31491c312a918a61db92090c5225a21ddc3b7077627ba2edc553033d171e06684888b6b04dc19591d48b5f0874010458d904e12222a9c0dd01b2009228ec0dd2755142633491df09d61f4a1dec6f90a110eee1de83bb0af2200a284c32b0e450ede28e83b7077a0ee42c685790df214244b985b50a2a158c280899924222254436899523d225fa284c58d0af20edcadf81510b5e14242a98563242222542f389b30b8e231c2559441140d171e1a39039127d163628e898b11e2179c4fb85630346163445e45b982a256fa2dac51d076e25cc4c585150a6916be1de83bb0af24dac2844535877a0ee41dd85790a6916361a389370b1a274a2aac4550205147628e83870aaa171a28ec3b70a3a26742be91650a16176c4d445a7a55a0ff42cf800907c5155628a85b88a3b15f428e85af1a7914762be85af0b4e14744f3855513d6157c0d488b9068e24d44e7858d877a0eec34d45558ad2163228ec5af25c614742aa85db13ed14762da83b70a3916d61db89a50a2a278a28ec51d0a3e236a2c6c7570b1916be28583b70bb626a424589d28b4f1a5422d85b5034a15841a385af070a169c4724629877a0eec2bc867909b9169e1de83bb0b4d16be1de83bb12660e1c2d3c57b0b4d0ede1db85c70afa1bbc1db85af0bb70e1c2dc45c7834a23c22dcc3bd07721be477c857929a516be28c85da8a931ffc31443b7876e179c2a485af118e15f437788b90d86143c45e45af8b5e15ec2bc89d28b5f0edc2f3857d0b5e142c8b283d70eba171c1b985b88b5f15f41db86ef127256fc0a885e70b5d171e4ef89cb091e281a2dcc6ef0cb60ef41dd88030b7222042e345af8cb60ef41dd85af0d8624d44e7869b8f2e15ec33c45af877a0ee41dd85ae8cb7158c2ae89ea876f1524455857d0dde26141a3892b077a0eec2ae83b7133221b44ca898b0af219e432f43b78afa1bbc4c2855d076e0ef4368876d110e20d4266850f131516be4fb857926d61fea2a4c65b0a9216bc0d189008b5f0dcc2be869b0d920f5c8b2875d0b5e15e42bd89f3095226da364c50b0d87158c1db83bd0eda1b4494a469b8afa1bbc0d188ea8cd71d74a9345498cb626644bf857b0a9212444bc45498ac615f42b3858b0dde142c2a489848cb7179c4bf85e710da12744ca4657907220c2284c3bd07721be4284462991263be22edc8f10a1e23aa2e3c5af268e279a2dcc9bb06e616ba2dac5b50b72271424e88b08b73124424788c08b6b26dc4ed84a9116916be1de83bb0ab6200ca6545ad819a046a2d3c679235d15561db83bd0da2156c94a943c8a6b1ffc29a4549876e0ef41dd86d10c52210229ac83b0a91090e12182cc8a6714d429985498df2140227dc325064e0c8c56844718ad21d2a212c57d082f05740ce407184ee027403843f986c6568a1e0c5550f1e46521d6c395066a4df21c4c5d106010b6e070827c85830b0409b813d16110b06569813917f50abe2ed86310205003e00782ae852b003c27d414f801e053a141c00f0b8d0046007801084cf003c2d64257801e0f020f8c00f084907a6007841682bb003c0ae41e7801e0fe20e4c00f0759071600782da837b003c14a41bb801e099a0dcc00f03e106c600781e8831b003c0f34105801e0722081c00f02050096007802480c3018497a40c383163a9a010c38d236900763128c7e802f1384296400f8cb6003c06181b1020a22a448585b50b5e195c1a3857d10da24a412b8993003a08740cf95ad12fa033414191b104dd003e32d85a7001e06f400b80210b7206e40dd86c9020a219c1bb86ed045a0944a82847108b611bc0e28335066e0e240a286e7080a0634279854502be56f20c6c5a70b721b9c0078021028a06e4160818d1ec6505c7cc41c58cb606ec3648105037f0ddc86b41bb837606e40df810510ce0e4c3cd83770b2615244bd86df298a1ac437b41bf8cb6265c1b98657038a06fc46b895f064e15f44cb85af002e00842dc87030df60bcc4c1898902be1bbc0a98971246a25f41f58ff4837f16bc0dd85b9037e0e5c199866a838b)) (q (ReplayFast.packedGroup 6 0xbd4404832507f107a61a38ac1072e2c5c789857911cd04b61c1812d0c9607a2096c347047e0d8c1478925070a19f42d6812d019a3c4c1cb80af09e916b610e87dd242a4d3a27ac363124a4aec90a880b07f210ce247828c873f15642a44383891e2be217fc2ff11ba2c0217fc28b050e2a9a11fcab503d3123c55641af9632253c0d7823f16720bfc49d855f0cb22c8c56481e90f2d0bfe58c893b035e2acc11f8b3916320bfc5648b31285a1be49258881234e1bd43a68677121d0bfe0d78b23156608fc59c8b1905fe2bbc44f845c85ff48245988add0da65334932423f835e546c4a7422986a61dca0f4c8932352481456e81c9839e0cdc8d194450e66564a0d7c17b163207a459c855f15fe253c114823f07460e7c17f8aef16722bfc3b186fb07062b241cc81af0e0a1a1489281c906710e0e1b3893d11261eb48d4954b0e9e481431e86c715ba1e24a45834182621e1a17fc55f16623be444991a92a961d3c902863d0d8e2b7419984ca847f07a411f8aff16720d9ca4b880d166108fe0f48b391632157c1148b3115fe0e1c1b3880d1df20d0418e889315ba46a4153947f0e9d08a657f81e916720d9c58c855f15661934114839f0e7222048d394d48453193457f83670abe08a456489390ae20e1c39c88811112469c3ec87530cee007c057823e8453193457f855f06ce1ce449f888083d3253c58c81e902f608a457f42db8e8a198c39594b1297a1b6c3b983530866186c35c422984522b24110839901c21e5413c81ff023508a61c38229074615845918b31285a113c34087970df215244498895112e2cac3ff87790ef615b447286c70e464e7c27a8b0d091202542d64229870e0d942b08b23166250b4227880d0a920ca4595958d15b907a60bd894f1632254c16d825915fe07a4577947b0ba20544598942d0dea1c1437d8895224a484419c9249126d07a657f838701c22c8c598942d089e15842a48b2b01a2241c1a6822903d10b6e4a7895315fe2c8c2bd895515de51ec37d91c7112a1fd490885d102a22cc41c182ff24922b740f08b2b29da1ab416d495592a6038448c80d092a72c645598ac916462bfc142821d06c61e5c449889b0f5a48543bf9287063a0ca4a4b8add06fa0a9c2b080af2942064a4a7cb371632123c591494b95761bfc5634949866a4ac24a3c6f9158d251637c8b3492871b6c0de46078c0e4ab24a0d57324b61ae22a4c4b70a9124ee49d8a1e927f469c49ec797164524ee2488b22926f1974595493586d6436a267c50f099d24ce1bf86670baa1d2a498d5910aa124be91a92ab2139181e2618606925b123c2548a1892572bec09e8ad090ff180c43f46078c0e4b2413e492988961804222428d95d20c9457c4289851a2af41448a0c851b0a2c1468a12919f19f44674927a3762ba2492c48f158524364868af68deb248c26e86f515dd248e5988347158d1bd61a38aba87e30fbc1f886f4922313740a9891092430114787491f82a61bfc8e8491d8d0254ea48cc2271205245619994ac84e30944138874a92271b54aa443b98772515a181c38f060634da488c6ff2339201637c880486b303841bb939b23fe40dc8fa91f306b207f4a27490f8ba2007c16d834d06122a4a32cc0e10b2619649cd490d95f21244509490b8c9631e2484c0950239241e34394dc8a431a1c290490581b6037c01249038232046c01e80c8843f087c9024901a386468c56a48ff9102469c3cb8b1291f71d7c2c948f98356283a47bc1ab144523d62a981b10c3122fe45f86b891e30e34aae48bf8dba22fa3a1d20917211866047811c8a473adc3a145218c321ada28dc5230a42146c5844885871622122dac36b0b6921861438860884b0e5c21246438716190a477c3370ce91ba614386e888ff15ec23f422f8b8608ba321c1530c85194e1938652896300dc25848eb88563432474c4131fad239e066802091cb0dfc331874a91c7069c57a48e195ee123457c48df8446089422c48dd850a2ad246dc13917e116ee1b185ba91b32a3433e8a3891af19f463248d58426085c020809691a70ddc8cc48d1a482512c128424f9e5a097c78341d583aa093a39fc62102051966110837723fe40dc35681fd04a105f639f865902f907e60fc9036919f19ec56148cb8ba65422464c53d25b1231e12a86b3044a576a31dc56d108a1d2c31d8104918b10d421b958e9187111422480490c460f9a460c59f1dfd055e0ab82528027004c82648bf8d6e18bc34948bd8a7e514a45cc37b28a922de2b781f0916b010c2cd48b1a82a286c09b8a48915f112422285d707cd22b6ab28a1291570cb4ab1429384aa094c02581d485130a241498aca915318d4453c0a508b113ee45384fa914b520422c44fb89f62292453c4fb065a0ca456748a595c60cac5f248a3a51e2fdc3688bf091431b44268489d870e0e3483e4311855a0c42448c35329560752446d1950df60c8c39248858df63c448ca426d8d0209b43cb46f18de24692435c3c510d60b92441c1cf23ba094c39e94748cdf168c337487f8bfa09f2092c01b024a41aa43dc2d3197a2cc2433c1c50d6908fe10d823e909f48541b08385043a5464aa348458cce196408148438df63082420c395261d209e37d8c40900f525444a47b1864a510a3cdc3d908ed0ede1db93148e07472c95088708deb1bd4381478f8df6) (q (ReplayFast.packedGroup 6 0x1c14a57942d21ea1d34143889517b22e7c3fa8642867b2b245778b230607087419e414f829e03842e8830309fb51744814303829e038408a83790e560c0a23dc2a102290c0e48c8302829f04544a783792332053c5a88b5f0fe22e220a7c11506f246640a78bcd091e2f0a0a7c14f2376224c4788c0308e7123c604414f97d230d461c8369015e192c0a742b78a2a13f208ac02115fe0454611838b056e2fcc23d89390ba215c4637815118c61bfc33d8755112a48448e894c118d10ade010811518462bfc190829f056d053e2bd8708822b008457f8c6f18c619ec08a837d0c7e24e429e876708e61be428c865d029e528a31fc1150042318c33d868f08e504560108c630cf631bc28e8aff17e609c462c813708f603842e8815102b6095c1958519109222543d4818900f6045223dc02118c61a3c5d58b69050e19ec3b390f683b331a457f8c6f03b212dc488447398de2bfc3b385190cba14ac8bb43f18af616ba19ec57b12690ade6318c6f0cf654ea151c5190cfd0a861bc9198847b19f4a9740cf867a1e02056c51910f5008601081a5166d00860108023834a2aca010c1a5051e00842e88151127215c41cd836516622c8c1c391af112a226c908877f074a08f434d402180420d941478ac915de11cc40487b080430e6c084856f051e0d9456483970a3a0e1410e942d0cfa1a3c5918b3100464484010829d1126225444b889b019a033c90887df0efe067c0cc826b074a151c0a8815b03c20c7412b8313245202b411ec7670cba4dc459540ada42a23cc1478add05460a843e4823d056e02b431e863f0c8a11ec1f8928920ad1b2628a86cc8d7b11dc23c83dd08ae009203fc40500fd1a6e1948adc8d170694084423b8fda1e4c10d823a8cff1be439290388cb7038408d45c7987230bc2c08c3e8b5b1a042fb455f8cfa0a2c87b43a187423d143d04271891e318a11ec361242a1e4c15b823c84770dfc13841af815e2da2084c1af02120a4c11d43678cb6224a132c32304c908ee11d83670aca51021b3c23b06ce2c5c58a95bf0f3e179c0a88aab163a0dc427a436787360d9c30f85591436124458f455986e656fc0a884f58af21be492492130edd0d9e2f38775165e56fc0a88559096e15e44a2924910761ffc2278b2684c7113c3408366847708ec42f8a16847708ec2f382630eea12a437c87f71102269c50c439f8af21be49b792488527042414981af0eba0f5c3cf834710da510445f85650c4a14b21c1cddf0d710d9e2ac86f90d790bd62b4875b0b1d0a4e08481af072615f41a385e705262c6c5998b3b164a2b2c2af838d09e90a4e16788cf05262c5c58e8849112646a4480429384c60dcc14942cf8af215ec5904293aabe249211fc6f9047d098e2478b2683d3542c0f4412d896e2282084c109121a04240d7812d15ee21b45818afd05260d1c55e856115fa0e341b98ef911261eb48d487d70ede470c8e0863d15f62b4436382630f110a4e1a38abd15ee0e345538281913e3be2131c37b026205040c980a9023a49c41494109825a06bc08482f504c60a043ba83870abe3be444991a9249648143a7954b0d8e18f416781a90d92283a167c1a914150a0613183f910aa1dd2131c86d06c507a62af924b240a2a92084c12d035e04241a38ac1070a15f40f48b150dde34f458b8b050a1615e437c8ef9112a225c908877b162609261f586810ff614040a885390b8e4afa0f4c86d163a0d1c56088ff2879050e10e8285275d04260d7812d02121ee40f482630afa1bbc0a18b0b09162c820a1c57d1a7a142c1c3855f06ce1be477c8249112646a439c87370c7a1b1c2be86ef0286122c569948b039e1e2405c80b3288a00420a1cad7039e1dcc3c494450446050c00842638afa1bbc588848b164d07a60d7812d021207a4131892316524a645904263870e157c1b38ef9112646a4a1e87390e6e481458f863d0d8e2b642458b09039e1dcc4848789288a088c05c801083d30d1c3dc8acd165e0e145938b35089e15dc1cf4109825a06bc436834702122a8c566864d0fae22048d383871df2248a084c86d0afa07a413182810f2e224c8d487d7287a2abc377848b02110a06167924a84c70e141b28ab70af61a043cb821d050a008444b889b019a1f7c3bf8f1304d616ec1cb826315e507a655681e9164d08fe37d8aec83d3193492580af05022222096c1af025a08fc57b82f516360d941a38ac1070a0a2c2be8b130cfe09bca7d8ae711360e5c28e81e90efe067410d944302b60ca40d891dd15a908fe11f838288670dcc2bc955e87070e0c580423f886624b411f426f864a46ec44d877f112e1f7c44a87f50df6510c19f833d04de1a6c17e4433835e15f42198561070e2c9459984f58af6113c2a4848b165a1bbc5874433825a06bc1a3868f099e13d449183650b5a226c3bf8433288516b6a7d892689eb1c14492828b0cfa1a2a267c3971e2614742be819d02b623d21fcc1a914350d8e0d48a2285bf3be444784ce847728842488b24825b06bc0968b01047608fe0d48a2084770d1c55a8acb043a2c041c282ff06c62c6c9f38561164a1e5c2bd86811126226c01087ad242a1e4c3bf80cd032608ec14e85bb1e7204c442781c1063a0b7c56f412d825a08fc57b82f58352285a11fc92d025b0d1c0968af715562b041b1828f070a087433e81e915ce) (ReplayFast.packedGroup 6 0x29a06fc0210236047406f82568e13467c34446f588264532370c53f20051b3613e82790bfa0d6a35ec139195914862bf852b05a645f21ddc52103760eec43341b981c206e43b1469b8c3a188c08143c5a8620f122efd2c911a906e61be86610fb61b8436d81c50bbe09f43598603037119ae05e866a8cc7069c58b462b8d2617f435c4561817a522a2aac28f15450ed61be83b483d307a40d68561292615522b0c1a7157115560d38abc85b72d4c602924b183507a616d81e90c56069c24c8ade83d315542b0839305b607a41bb83ab0682069c56a848d15ad0d063b582091fa507a62b0951b05b6198c2ab838d034e2b5c570879706e6224c3d691a909261ce439b876f15a618f43638ad9068207a456a4663834e2b6a328c2570c3118ae0d38ad68ac30b6c0d681a715a1155616d850c8a77535cada450d834e23e2284c68111ad140e37c88428a03095c08e44cd8aae12dc286847f88fe14021d3c32723050b6e2ab81ad099a14240d394930a76140c1c6837d0afe0b6c3ed866115f61b1c1d38afc8a7712645804509899a06b40d3855729262c0c1b9879711261eb48d4876d0e721cdc57d863d0d8e124c57a83410a07123457b43418ad651e41ea94770a960d0427944cd835a069ca498af888f702f433295890ed511ce0e7876a882f0e6c196828c87b71be441343b781ba154c12b879a8743056c94642fb807a3d0a16dc37d0dc6540c32e42ab8c560eda120d4072551088e2b18369015e088c925888111161ff43be9312844b1b4c391887510ee20e48d485028447193405782412495030e0618f7283eb18f417d4105872e105a051c47724a20f6c2aa408b80463c22027ce4d02ea3e22011c41b084e10a472b40218122022c012400f8042003c051800f004219a405e948b0042003c3b48223044a0d4c1ab80bd0cd2094c1bf91e30ade50dc8ef80230ece548c3e9907308f207442a5804f28ee041428484e30c3607dc463942f02ba0ce4366404fa7661f0c34986251df9003e0078021009e07d42c941d983b209c611894da83ef04bc2a981a0837b02e4a2c404f8042003c02782db04e1013e010800f0046013c3b381a50379013e027876683eb0dfc0e78337110621ac05c81f7055207d20fbc33711320d4c8d141f5828e53b43718883108e06c41558089108a07dc854404f8cc61dcc11283532b1a198ca4581cf066602e445c947524d606e40fa8914801f003ca8d804f180611cc60b404f8046013c1d08cc71942123c65843a18fe230d461c848f18890a4e16492a8809f0084007837f2331003e149804f00462fcc0078c230fe231ba007c02101c2003a1b0ce0703063ea2163c8df0aa10a4e01082710cc6008ca91804f17562fcc62c8c6306d604dc2b0838d0af61a0414981930152094c63781c10df2098c3aa8c69112615b43f6951f11c90a4e340857b071a1eac8d383a084e3013c63a827118b1013e0d280238042008c3318293017a522c011802105261dac33187d3009e02f4839837f0f5e088c1a991df03821b1cad08aff1646551456e857b058e105c57742c786c21bec16391fd238d008e01182930042028e33480bd04a640ec104811c8047008491881088043008405195a108f6008c0d28b68804711ec010802306fa028c3ed86c70cc253b42b795a1099a31a4637836f027215742bc9391102a20dc22687b30f0e11e2266c1a508f7008405195a115fe0e1c011837d014600843ed86c70cc253b4595855d16620e9e2bc850f096e3be42a48893089a20cc266957e81470084a8d80a30d362da20ecc579123d028e01080a300461d648d540a38d36316414980a300461974634836f027211ec3d9853b18dd028e34d802100460a4c05181bd98461bec1c594970e0a31bc2bc85192a56054c26e842103b20a7444a86130dc653b41d387f524221ab40de948f0a0e07841f4861081471a6c011872b06fa515c62c8c6f18c6028c5d580e11231028e2bc8023004209641c6826318d253b432882470146046234dc1a5052516b61b4821d0b59190e2b686f48bdb1c3481843a18eaa1be4637433da22a104c72842c5870e1c2a0a7c55d07421e8425b80a9106217b440140238042546c0a7802316d1053e0a786bd17e5053e19e8aff026e053c19c8c230df60e2c14f83210e0a31bc85d8643058a1fca19ec14f034a525c19e85d102a21a6a37ac6610b8d0b161b487ed058a1e4a366d4af2231053e01087a5029d1af60d28adc829f053c31fc0e10a3a1744068815b044e0094047811a829f548c010851d072e50b40a78b6917e62bfc5d58c6318de0da41c681370d021be428c8755112622543d6883324221e84634856d08f6316433085c702b606742a3907328f202a4628819307d614ca2e3c2570d7915c61cb851d0c7e066223dc1af05fb15840c9414f86ca06945598ac916620a144064115a51211da010c14f022a0084a498c74829f045460b8b37004231d41bc9199188a1fc46634115822a524c08a847b06f22a4c18e80e1127217442b88151029e1c14abc852f0c0e52bc2e3838b0ea2226c3fc82fd053e3024609858117f91a6ea908aee829f11ec2e880e1029e147431fc15b04ae046223dc11508f62acc5a8823d05422d7c14f83212a762e2223dc47b0d1e08f431f8b9317d20a1c37d870521e918fe31f833c8c8b02ec30c463f847a)))) (q (q (ReplayFast.packedGroup 6 0x155e08f8b228a93047c604453d823e3242289c11f14f1143608f8bfc8a13047c5db44fd823e2dca275c1a515bd136e08f8c17182a15f4adf86ef02a2302c15b8bfe80ef51948fc406980ee01a422340e381c60572266c44905be111a258ca5111623f0a16fc527264909be04e81112a59092608f868a83a731cc08f8c77068e2ebc137850b03a631542bc86f92072225444b8c6724221dec124426f823e319c6398c770afa459462e84b1023e09bc63b41d39606047c6338c770afa0d1c3778baf18da157409c8c730d0215e41c6854903a60b7c0ec844d18ba0f1c613921d01760b2a258c1d318d912962e9938283a7047c22d857918ee15f41a38baf02120e3434081d9184e0e5c0ce81510df21ca492441038e5a1cbc08141c5844254dca2781d3038a07f413d44998f9a08d411b8e9c892700bc2e188ea87830d1c5de43bb90a6470a1b6c11f001e477c40086c70a1619fa1abc1b1023909be2be8d3c8117047c436800e8047022c011842b083e44d2111c28b04dd07de2879293025907a6a54873683cf19bc25f41b9823e53a2041c405010506b608f94ae835719243238b62834f19f43408cba829f318c08fc1ad034e047c0d5822303ce06e40fb80e115b615c41e0814e83cf069c0f481e7023e0eec56341e7834e07dc0d5c61f034e06ac08f81e714220f040dc850c83cf079cab681ab0726047c904850d2386124c440831d234e2a4c3cd884883cf069c0d58a0d03d2047c3a9861e823f126411181e7023e069c25295a11669079e24c8223034e0db40dc85d102a2079c3c08357029d0db624c81a703ee12941b6919906f22cd21b6c36d034e07dc57681a703ee07a48ca8893158e23c4558436d8726088c2bf859306da1d7a252c1a7093207dc3ff4499834e23dcab683932442069c0d58a2109322862249c7751f9620120fcc5090925079e0fb8ada816f25ec05b414f829e2bb205fc0bd241502de1ca822106ee482c1ae80bf016e0ab40f381f90049124e5d6867b17490eee2ba879716410db61bc80bd0cd204741d582092b550b4e1a5959e856b24ac09b88da83330ff404c80730331090633487d283ef047c0a781b915be126456b414f829e1cc42bf811f0ebe07dc15a8223035a0b4c1b680e1127217442cb854504820d3400f91f323ea1b9cabc862886db053c08f836d03a2201a1b6c1d11595053e0a782d30a26047c1b68b3b09322c9a1b6c11f04460a841b6849915d21e0444681510d8e17448ef8ac30f9e2ab21b6cb2515e21e0444681510d8e17448ef8acb0b5a2ad21abc0e10ae10b4e08f8744829f047c111839b07760e6c936857f0ece1714a1b828f1005047e0d38223029e0b4cad085570ae612340f48659127203842e881b9154a14f42a3811b023215c4164815f15c22b5c1b8955701522b3c08f803109ba133444987ad2352064c25891c085a706e43fc414f829e0b4c1ab8223056a0d042ab893901c2174429e8547023604642b881510592555c05486f900620db42b9851326be089444582bd26090d5e169935f1102469c81c935f110e1de444091a70da6144c15a85731586251c993874d09261c8418e8677157e184c3598909012a55321a0c0bd0cca0d0481d42d3829e088cad082d3159a03842e8857102a21e0457942d38446568459386f90a26155c2b990390d02124c4498895112e2c4441992110ef61e8423f8b2f0a7219ac1ea8ab70b5a2bcc2b880cd09120fa49e641f7856a15fc33a82d30a561b4c8bd414f829e0eec15a82230afe1d8c0e887ed01c215c43fe41d1871a54320a7c2b5044619842b781d11006053c3f680e11272046c08c85470ae200f4aab87050df213ec19c8031000608d485d414f84460ad40e888030ade19842b9821d035a24d40a78ae315f60e5c28e864302b606742a38af9092651e447141d18cc20dfc05e876b03a20d048ef87d30f5e046408e90732876242496187c309d6136c1ab8553041a07dc9e287a502b61be427d9118877706b45814223834e12941dd8393244213f411183bb09fa069c0f483932442160c3f98662900f12645614803835a2a9a3ffc1ad15f91ff619c84fb0df253ca27ec6590ba2038427e47f9835a2b4227ec63f09f91fb60d68abc891b03749e980690235088e0f481a70fda198c0d3838d0446543458e4223891a2ab41118b268fe70ddc1c983ab063a1fca331c1a71642123433147f38fe6123499b8b268fe74cdc58e47ed9582123456143bb834e0eea3eed4851125037e37f80de8b8f15ac2e342b78aee0ada096c55b02591f6e2bc891085131a5414447c98aba52da3d9c57926e1129625281088a37146c64347b183d22e4a3d2d1e3118d05f6395817c8c770dfc31d479b8cee0d3498747958f2a3ab411b8ea28f2b417c96090d88c9b19344854789815e28a218fc29f063e54423c3c60b26cd088e10e82228f030c8c14f88848ea740e42bac57511251d3e46c86810cf628f2399d2611101148633d91cb2aa622020dcc7332ada06e40d38733077706b447041b9856a07a4399857f01c21d3c2b887050372148426f83bb0a5e4f143a9917c8e9f1ccc0d6874e8a431c142908753835a140a3a7c1a70e8b2c0424c8af881bf201c26e40a7814e037a399c2b5032207a2266c6fb09ba08c42664453913e114a392c3250e451c2e26a846a814f089c06d8457016a) (ReplayFast.packedGroup 6 0xeac149816729020d84088820f1db2062c7d74361863a0a4c02e83470d1e15f47e9810908b210843ea85650b0e1b2c1b041d782761c141a386950d1e062433e83932346513406c80dd019a179cadf87db012a04740a486750592057c158812903ae0ddc7e9948102121a6c73c81751f5d075e382867d0afa03242b3817f1bca461c3ea84550d3505fe1c686f90df61e3c1ec86e9188504ee1c991a3289a036406685e72b7e06241a3869502b6109419a9199011e0ddc34784890fb6075c08e8149021219c4023804f043205fc309867d071a0f04195813b084232aa244d19906ee0e4c8d1944d019a179c0c4848909a30e342688797112e1f7c4308b7116ee54345a444d1990631f4a868bf8891306242f38393234646641bb83350cfa0d1c34a868f289a0364212808f019a0e3424a847f050e38f485b85af03020b3a23fcb81170e54345a643d98df21bb209dc671009e05fc195813b1f15075ea2680d9004203742f385670bca0edc12b83d9111e11d49b3845503ae111a1e0c48f0f2e224c44b91a90fbe21845bc876d16f90d9e97b81c9809204720c4c47f03121f6c1a385e706ce491428583c10e5a1be424a91e91776224c2b191a92396470c59e81c9171d0f065e88bcb1766158c30a83c12396470c59f81c917210f0637c84d086cf11fc0c487db0bce0d1c084836709120f045e58bb30df21fdc28c861509a3220444391a70ef213743908b990da61d0a244c495091e2ec21b3cbd11776122c5e34189868e06242448367091e2f02244c34709a10626269818908fe23acadf8151068e04e424444d3868e0d9c5e94189868e0624268c3671795062623f88eb2b7e05441a3818909130e7c56341898cf623ac1b9855b248a142c23f944d019a56fc0a8876d0da22204443888b104a1ea441a877d0f92134426981930a7214dc054848911e60c9c29a818900b24b72479d245289a0364adf83470a5a2e740ad8021023923ae23f85e7068e2f741b3c36708fe179cadf8151068e0e9c1b3847f11d656fa1b3c47f2b7e0d1c5e4867b11e60e2c5cd815b06ce123c5df4367868e179c5eb944d248a14b41db8367109123ce1a3847f0bce2f5c5e491af091e224c5df91a9248a472c3eb852d168218f405e8477087a047223fc34708fe23cc56281a5174d23ce47987db068e06945618495157d23ce1a387db174212545d247db8afa1bba23fc7db08fe0d1c0d28ac688ff11fc3ed834711e30694561447f8fb615f423f88eb033911fe0d28397068e15dc25b8109248a53ec4a5850b112a1574908847e8fb71f6c2be8397033a0d1c5d48ba511d70544473c6f90f6608c48f440cf864e033a3edc347172a2af428f8ba9096e1f6a396c49517690e9e1cf8bd085e71b9c007872c844b15e437c85190449033e37d838b0da20e9c17980cf10e9238611887b2877b14641de488f8b3e5362384d2330e1120c67bd81751c7519ce287884e873b190c46a87f10fa50ca674381812245013e027818102ee38120d7c8dd035e201c19487cf02f6003c3a2839d0ac614743bd800f0e8a042477c88551126213c8d483a12a9618f42e341af865a06bc3a4888e835f23740078763063a0cb419587a1054e406c00781d302d605dc0c2814f285a20543398831110204b442283a123821f5c363863d108e06bc2e388028ce71be400791a7107247a433987fc835f19bc2b18373035e492c4458177260919ce92482b70a0e21143ff83e9012a1894317943528a21ae422383d50ce510662eb85dd0d71076e1bd835d0832076c05c88e091cb1a9c35086a922fd23861a594a48f3702f433284768c73107c47044f5961e1d5c39744eb8e560df4a2b83970afa15a415385b10b5218cc31c87012b2a53b48e683330629136e3cd84db183613ac2f38bf489b70dcc60a879b09d62fd4adf815105b613d460842db982a1be426d88e5182a1cc441d92112352225416d8377233213745f548e5982a1be4472921109b523963cd95bf11ca056ca26806f15be221c3eb863d0b8e068c52748e58f3615f43778bff2b7e054460a8beb0dfa302c15b88e3a422225426e411f823e32da11ec11f0479003e08f800e8213047c08441af823e06ba075c11f01d514a608f852880bf047c02f48e1823e4ff2362c11f0d89237608f949691b7047c81a48d7823e2aca46ac11f14bd231e08f8a3a917f047c5a148b9823e2b22458c11f17c112be08f84ae9143047c54e489f823e332a44cc11f194d223e08f8a6e911b047c64c44b5823e12d2259c11f0965221608f8b9e9107047c5f4486b823e30ba433c11f1845217e08f8c4690a7047c548484f823e2caa422c11f18d1210e08f8cc2906f047c6584827823e323240ac11f18dd202e08f8cc69013047c6644807823e2bfa402c11f18ed200e08f8c588fff047c62847fd823e31d23fcc11f12a11fce08f8b508fdb047c60147d3823e29323e7c11f15b91f3608f8c0e8f4b047c60947a1823e2fca3cdc11f182d1e0608f8c188ef7047c5984753823e2bba3a6c11f166d1d1608f8b388e5f047c586472d823e28ca394c11f16bd1b9e08f8b8c8d17047c5c1466f823e2da2256c11f095919ae08f8cb88cc7047c61c4647823e2a2a321c11f143d18a608f8a9e8c3f047c5ec45ad823e2f7a2cbc11f1799160e08f8baa8aff047c6524575823e33022b9c11f1889)) (q (ReplayFast.packedGroup 6 0xfea390c00303af1a640eb46f5811e0722376c2790406046a374c1691c090cbe0a484e1065d1b5e2d195de8d9b21a481446a58cde46941c8833507564ac435246cb8da61b5466246a5869a1eec987469b8fe6492c3f6466faa2e0cd40f7800f234a48241c883ab27360d3498786058c0a19bc10988512636077a337c6af0ebd197e870869921c5195e2b4800e89331264a7045b988c200d49c084b48b5f05d40b48f528b0738340b08e1e886704dc26d417f82fe1a6434e91848617085410c830b2871061e30d873e82e73e8c0ba8e6c82df05cc7f8910d02de398a0b9c1731fca05c4723417382e6061c70a435b870e0e342c1433f8a1a1b4c29e426d82721f3211ec1a30e89047e0d18752814f029c136823d001e1a543b2811f0d1e0cfa11ec26d06b6029c11e82490b06200c2198814847b02f413689090479162e1998ed686b7029c0078358814f003c053858b10be0e4c34a835b0f021d142cbc7f11011162e34a80c4814f1a5405380c587260312053c0a704db0384abc826c814f1a54398875f0b261a54347811f014e1a2c45f8797112646a43eb86a721ed029e05391cb1102469c3cb91b91109029e2c580a70cc5162eaa88836814f472c445877d0ac60dcc2c58597241217442a4826d02b6155c09b80a7032602bc446458b906e472c44091a70cbd15fe592867d158515d62af84111ce1157e2a68427081e39922a6c42b08521bd229fc53f0f6d15063b0849e8a7313949ad4535a586477a27ec4fd083a22ea290d10308c23b0216fc2df248114262cf840287870f0c65f44fd89fa107c2038e6489fb395c209912882ff464c0bf918889a7154c95f44d18a821f9a267c5412745033e28f80ce844b0894124949318b508961248c5b0afe16e426d824918b604242bf84cf0eb632a419582251945133e26d824918b604242bf857d026e179c65484a7078a0d1c2c78c9b0d1e2f142b28681193e052436b86751f75129e0d181088913195c8e8447f91c23be21e1c47f0786069459643c3834a15f41a3839b02122b2c92283850a5a1be477c8895242202543d98fd302a22ad417f819b043a2c9406683c288ff003c2ba8855113d08c611887fa88cb003c44f43c5914228841e28aa10bce29c21e2ca2114e20f1426d86d314420cac11c84158a324c9a1e2d20914c208e451088a1064e0bac1ba83730ac656fca26806f03d254ac0af86c7053a048c19b82e287730dcc2b186d303d10ec61958224874b15a42a6436d82ba54a4012426d86da0e4c0078695047a0384136875f1a6e0ec4101931c84db196c11ec695001e1d7c34a868f047a0db4136800f0b260ecc87b86a923120cd41d29193041641d411a87f3117e1b9c8db82650e510e9644792e486db050c24a836c84db1a54136823d074a19ec1b643a58732003c1ad426d801e1a54136838987260d6e3af83ae84db003c34a876504da1a3c1ad833e86b320140d28744867f43dc19f835886b71a54347800f0eca43dc0e7835a86db053c1b0c1a50aad0d6e34a800f0eca1a3c19f835906b620140a785830ac60dcc3cb857b2abe224c40191a914ea56aa1adc28b034a22e21acc8bf0abe19ba19fc287051e160a136c26d01c209f41cc827f0ba2046c0ff81ef04060f12136c6950286196c2e8933d23ea47cc0708399001e01743b2808f0a5e09b419f827901a2080ca7288dd035a449219fc34d06b60ee430281ad052745bc8be8415231d09b610386cc844712542508c5682870d640c4826d028606941c2822315c9050e136835902764ccc1ac83971e2603340c4857b02860d840d28aa884db09b41ac813b0526056c6258fcf06b20e5c78985530a3a1942149c359031204ec33e838d04da054434a8c1d15ea312c62794db0dfe22543fa9211067e1794922850b0ec21fec94584c706da0d14149848307850cfe1ac813b22a509b6232847f06b215f40cd80cd033a0e5c1c081890912123ca7d857b113646cc3bf833f074a09b41928c2884db0d640c4857d033a0e041cb8465091211fc0cd83530d2a0e24934813b0bca09b43b04489844630aa136c0cd29f615ec136889b028646cc3bf833f074a3f843b482ef16b1119623f83590afa066c066819d06a61a541c4813b0312312c2bd848f0b5e31242328b6088ff0d642be819d06a604ec0c4869505160a4c625848f189211962f287690ec10f661eb8f210b150d8626783598d2a0d8428483d909fa1cbc1ac81a50ffd0f66007853d104e148493343c18e66472a1b0c00f0a7a1a541b092670f2e224c8d491cb11f613f21b0c7ff0516003c34a87650cfa0964a984301870a088a149c28b050e2d820bfc6a521ed04ee1a386950d1e05fc30a813b0726468ca2680d9019a179cadf81890afa0d840888095011e50c418082930aa613042b2812900ba13443ea822d06ee52041d584590412094c23286a910d241248624361868e1a54347817f02760e4c8d185e703121c141b086750cfa0f0438686a921e90f0635490f2852719d43478301094e0a4a1b0d5bf289a037409d815f025205fc30a83932346036406685e7031215f42b287db00ba13443ea83771fa62292149c2c11f75075e35390f482ff0d1c34a868f03120e3433e813b0726468ca2680cd0bce1c140eb829302fe134487a8287092a11fa149c3470d1e0e4c8d1944d01b20374adf859306ee) (q (ReplayFast.packedGroup 6 0xcf43588244867b041c75f84111d790cc691d85de863f15f40de8405003e0e642d9819c862b42bc20390ac837b09d40de840501ca48ec00f87750e0a1be419e41bd880a0e640cc81bc85ef1cc418141bd837a0bda0a7c1ad0e0a1d8c8b783eb0352053a16dc6630772152213ac405003e0b6ca26804b0eea181c0d6870504ea0b8e202852f0b010b6e00f839905b63c4c02542db87323c4c3a442c1a73a391420990fc857722ac456429388921534035412588d6166a070c41907c9007e1a3800f052619bc0d68705003e038432d80950a56146c19b88ef0d8a45e2070c0e10236007c18e8347014e0a4c337830301c20a8c38281ad0cb20e640cf85450ba250c4a2e82bb120613bc1ea850b024a246a15dc06b013214bc10782ba803f0d1c149866f01c2029c1518705035a0e642e883ab07660d3400f933d0d5e046c04a806b0a5e0aee9cf855e85270a4c31f83470ba2054415d87cf100e1d4c18f877a8577069439687a08527038408d85d1068e003c04a863f00d6026415d9583041e14bc0d6870505250aee3b188dd035a53ca153c52108be3aea152c44709fa01aa136c731009609b41818695292606e213ac1a30aad09b6904817a84cb141c29b850483cb15e437c8519263106f62158413221d052e292806a8287500ca9e40d389aa22f2035c0d300d6034c1328c4f029609d41c580e912de1ffc0a1834704da2e844368c5506e6158c57a928b02a63be4a8881e90842037c44982a50d9e07948d486170fae216442d86f7105a190425a414b81d2099406987ff0afa0d1c13683970a3a067c0ce9207254e313c06c815102b61094069826518aa3be41cf950d112631345f691a90fae18f40de85c716c20a0462440d381a61cbc0d18513001e14f4413942f2926143419f832b264d034e1c995bf0bce05440a5814301a61d7415d8b0f19260e7c1d88c8923460b6a069c57d0b1e034c1eb414b8bce052c0d18a7d2b7e05443ba9493054d052e2f383931622052c44091c323462b4a0a5cb07234e042415c8b0f02961dd215dc7750286323a156c7350da621e2132c1a5055a15f41cd806b0212050c8b285e509ea2c442968b0b070e3be444991a90e6206943eb950d021218f456991c504ca09d41d0851d0b8d0a9e50a83b1148509968e28387055a0d1c15381a51622158ca86826517690ab60d2872e854f06945698365068e0c940848b11157e158c583845d1126226c8d4877f0e7216ec31e8561155109b6629814314c905b60b68108827b09b43e7813d109d09b609b826c853b0a747ce84071f250a76208841d1f2109d613a8c1d034a2b9213ac86b04ea179c619427590d609d43ae829d18520e4ca208593075e15945ac87c705820f3a13ac275028630c214ec27510d604ec15c8c3084eb29540d18ae483fb029c0bd4075a44a081418481e102a20c7414e820308920a9c0fe82050406112414e830900ea050c1eb87410a860ab4a2683930752057c0b382752a810ab62be869507b107f6102820308920a7418481e102a20c7440f8705054e0ab40fe42a7854e209a156c2050406112414e830903c2054418e82ad191e2c2c28f8c850aca0694a208c4e855b146406f8ae4854f037c43541fda2aa080c73a820522e6437c0fe810d0d06419214ec20504061532122d117080e442a10bc6d32386221c3bc88b9077a187a0f7c1ad028f042c0878e40828b220c39d8662809705eca4987d30096158c90286d3110e1de40f786428097051402592cf0c510516a4987d300960e4c91086290ac6481436988870fde0cd446a85b50c85049636393228097190c02588c7042e0c4c46a404b842e23540a3885324121f4c195813706d60d2c151839304b20e3433e9121112622548d48779238618a439583790ada0a7411c86f9077a1b2421086c70a26184c3a58335054e04940258093043104960a292a9055a48e418a821b0c66502c3c981250576091481f42a79f1613a47c7429d828e214c10b88d524121f4c151834b2242224c8d491c30c5215b41bc88950ef21d1c36381ef877a08e20a3c21711aa0d2c1518147112621dc89088c703de48243e941ef8a3e0cac36a86f10e45051e09c855d106646a43b68629028e1f4c4898238828f157426081470d8e474c11c414786620a9c1bc872b0726245ca7a926b028e2334776860d0e0216c40f788470249085e11c834b07161bec3a888950ef21fd4175870507161bec1758643073a0c9c263948f0ca6054c1ba8421053a07843638613066e085c7f3943105c50e2610e828710350c8636584da86070a8c181832107120424ad081a9100d0c86190838986061d12190c00f0c860c0e1818321001e05ea1a5c57b0c8d0c861ac830385460c0c3ac885f2926165c3c043039dbe217c8d58781072608f42c986290dce164433583b3069a0c0c45880e10dd90a8e151925f07890a8e15185730e9a0d2c190829f08ca04dc746434b8e9a0d2c26d925f078a003c1c442a385460e541c78d368b5b0cac26d431182ba0c4401242a385460e563a6834b834a1ff2151c74d0662136c18e81a3078a1a9423285ad0da60a8c405431386260d2c8cc431383de0cd41ca8313273648241d99199069a0de4302827a8e5b219c3f888148e530e5ca2b819d02b622422bacf790d463dea2afd173082245522a6c55f0a9a15d473143fb811e) (ReplayFast.packedGroup 6 0x9921c4c13903ed0da614f83690711110e0d28b6a87e31a041f8442b814e0c0a0fbc1f70edd10a6a1783af0ef5109e0078359034a14742b188b90aae04243cb87dd0b8d108e0598760883f15f4025441d891e0f1219dcef906761cda202c18b1db5020620280808837101430b4419880a12ba209c4050969104620284b2879710141e5440f880a4dd21e6c40507991036202928287ef10141fb4085880a0212204c4050e1d0fce20283f280d7108c0354407894601aa201c49500d50fd6245806a87d712ac03543d1883e01aa1e4c41d00d50f0e1e4806a877f10a403543bd8a2e01aa1d7c51500d50e96209806a87431044035439d881e01aa1cac40d00d50e46203806a871f10ac035437f884e01aa131c38d04c500662878018829f10440a74379a7521b32188c39706210db62d7858286bb13ac0dd434b872e0db219fc6af0a450cf620e85b8866300bc31c431f870e11fa18ac0b90c310bee08882fa83e31aac25241a1834207c217bcf05001d0b8e0e98a72827704ec05342dd874a06ea0c4c189014d0b1e0d0959484c715dc13142c1a716506401142b7aab2085214ec41b00d50a5e26d84cb16d509e685786a1222504561168115093109b63b387630d2a0bda110c2350b96097414b87e30fc2218c3488598825b08841bb839106b9006600c812d0da2156c19d88351d05092e24b806a848351ac19c422785fe1552111c11b0095085e472865f0d3a1a8c8754179852a05e20d8c08f011200920bed3772931044e0bc8108814b06cc22c80a5022502ce0be800f036202cc3dc83470eb634ac11393510d1e0f5c26886d9041e0d4c1c785270c761c149c582030c2106c6059800f02fa1d6c0d883d682fb02cc120817d0212025403581a50445075630a806a82fb085c0be80b303630254296417d848202cc007865706fe092c95b826d0e961d1c1e8817d041a06f4047808903620752136c0b30482092c80c86571266042400787b901d208b437182170a4e139c1078627040e17f421985ad1ed23e2c7b995b71f090906059800f100214d4120424b801e02cc3dc865706fe1cac084826d04f21d2c33382170a4e1614035938b02fa0a7485084bb049602cc7e3808903610a7616388d109e505f600785850e561364270817d03660a36052811884f3003c32b86e308661d0413ac5272586139c035938b053909b600780b30f72195c1bf874707ae197496184e70a4e01ac9c5824b88660a72097c6a70d424472059c2170166046a093c2c100d502ce0598241001e1ee432b872b024e149c26182a51266189c2d4812f00de15f406c8195023a116486e81b0825f195c05982a51266003c09385270f72189c2d482410e5603742be80d9033a047422c8351036213847db412781660904007865706fe1cac2f3857d01b2037408e858f036202e4212826d04ea0d440ca812f0e96092c0be812705ce0ce4128c10909f60efa097c65706fe1cf412885e3025e1b040e786ea825f152c22c812f05ba102213ac00f0de604a434f426d86a6237c86e4227801e1d6c1d940b3844e085c32b837f0e961d1c8ef800f0b0a0474059845109aa05f2113c65706fe085c2718fd308a2047210bc00f0cae1d02011c023089601aa0ffc4a100d507be1e18c6a83bb20c434c8e3d02ea3df20e2c6a708be08920dec4bb09e506ee007826c8343195c2b4826c830f0fac035414f895a14a441580012849051e10b88b0816f199405b411f826e04e45a740fb9f1a05d472740e581f60ff2065c6f904710236382808d003e1a54181804b01ca01ac0f7804b0eea047c26e88932352032c6ef8476811b007c04686610cca051c0a7857d00961d8c0d68705021603e474582fb1e8d053e0468665003e0e640c3819c828f023423786650cc2039422d82b9003e1a541cc81ad0e0a053c0a3803d05f6030411393bf04f21fac10181ff062a446c8848031116644520a3c705035a007c0a3804a829f1c140d6959b00964894077827d05f6051a046c0e500d6007c0469225029e03ec03990372b35053e146808d01ca01ac2ce80fb81de52fc201408d81ca023407d85e101ca01ac04680fb0ace51042be86950c4a1acc00f87750e0a096413b814f09f61be4001911b210e16fc1fa9114829f07740d040fb8d2a01ac31286b30e0a007c12c804b062a06b485d91152236000c07d85bf1e460fd413b9086811b0234072806b0c4a1acc34386850d72053c19c81dd116e560c2be81a1803e0e640c381a104ee0beca368214830f517416480c0829f1c1415c95a1066e23bc0d681490d8a04f47e0408d81ca01ac31286b90d2a007c1cc947907aa151c22b8443054a149c0468093060600943988763298a0ea40e282fa81cb007c1cc840504ea03940de814f0ace510419c8655056e0ff4382852d09be0b8c0dd80a3209a3d0c02482a5233e061a171c6870c364f2216dceab05b63a8411a8ed085b708cc11b9054856f49140a7c4050c0e1c140a7428d803e05ea0a7c69506061cc40de801f051a012c0a78774851b0cdc3ba81ad05c60b6a0dec1bd003e0e6418a857d0ace51040ce81510576068c15d828d056e06a457142b788ba1bec44a9211056e1dd218ac01f009606bca75811f06460c9c3e742458a3614c433a81490d8a04f47d541bd863e007c02581bd04ea03942028097209a010c23b8331062a))))) (q (q (q (ReplayFast.packedGroup 6 0x59c09640838902120c78f407b8bb2175c74f406b821a1a9c19840698b62027ca344063836e561202dce5f072239b202ac3911cd5014e4a182dc8057051c3d840298002409c0348e21077e009601480691c4200048138183004900a60348e210002409c02a805700b23f2480790250052408410290290e2601aa014c0691c42015c8078059204a183c02a8fc90002409c38e8717205e495c8184025805640a4012806900524094300877526ce046a014c001204e00a4818806900a63882014c0691c42018c8128109005640a4012807b0bae0f5402d8029109e40bc36886d50e8a06ec3e7407b80d201ec031c02b205201a47108001204e10c4031902280f70004222402b8002409c38c902f0e2640c438f902100f649547e4860b0d7e184c01280691c42008c9818f570056048404187830f4e4cb40ac407b8002184c034829280d748a4818406980d2009404a877480d300048138069073a4092034c3190002409c300860b20521c4c81840258002409c28c8025205201a438987190e3e40c4817902126f6403c95c810908b600c43c3902500ca07aa012c001204e14641d7850f010a01ac21c843f204a13dc27c90311f9217fc42781090ad601ec810871d205e4ae401240858002409c28c807fa48a0422035c0690002409c28c83af0a1e213c08483d50ad601ac2ff807f1f9201ec810871d263e40ba03fc001204e1464084845b075e143c42783d52046388401783cd10321e3402a808280f7494c18684b909d901ae000902720624c3427b8fc9109a4092034c001204e40a438987190e3e40c4817902126f60852012c001204e13e47e480252052000481387190e3e40bc9299020804b04248168001087e12042ab84cf1eba40b40009027004a388421c8031041e409481084f909023f240cb8185021245942ab4025a05a17fc000902700d2409427c8fc900d60424012902308de059474d406b8002060c8134025805e01640009027085a020c81787830d7e1a44012870680d340b42ff8001204e48949b39229201e3bcc13e8fc9090a09a40b88ac280c701ac017931f205e042c97c88190f1a01fa02dc05907d201ec000829307ae042c02d929b01090096175830f0049016e1fb83f30be617ec241902d201e3bcc357939280531afc014921e80a713dc98388230f1a1dd40748084805306ec3754025a5da403a000c0011c42070c031852700b640a401286a32056014c152945f1d3600a481990250bde042c1bc8695010e3bcc9f190310c12421480740538002388402d9029004a0de40e1842f10de408c7798d9508b604240b48fc900d203ba012c0011c42070c02d9029004a3bcc07a805300be409421790230b8600bc9128e210386016c814900f0be200d60409355083500960008e210386016c8148025201e00d4812842f26f2088c8118fc9005e0f2c22d822e806b024c74d8025201e000471080d50386018c293805b20520fa42f78059054a517c81585bf08362d6c42b80352059024e012900f0002388406a81c300b640a40808029067a408c21790250bde016492c8081205a1e0c01ac277031e49fc185830907ee556c81840258002016c0f08214800303540e1805b205210f421b80312046409403385c30bde009477a841b1d36216442b8111013a485c3488203201e000478040258386018c0188067086e409421e902301aa016c81480fd0d2a0de43519033205616142c380950126080c3ba900f006a3a6c04e802527c640c427f8fc90256154423488a8806b00d440884870d22509c81840d580b640a40e1840f087a408c2e18437204a408410987150e3640c481780d725723f2406a902c881f016c10c41eb90d240b4240852880c7104481181c300c6409421b8e21005e016c81485c303d6216490b840f098214aa1e5c1690211088e2f5886f205907ae0f58063204a016c81484112046170c0e1886f10d240b42f5841a83d7070c0319025086e388477980f50445018e208902300b60fa4152803100ce016c81485ef0b86070c04a809300960f2c20c885910ae485c34880351d360274012800116b640b4aa0807104b207ac8074001806a3a6c000806300ca49d47e4900f08b60a5410181091eae05dc810441980b640a42f785c30386106c1bc849d0812018c0328fc9201e080c13b9021248e1ed21e5c5ef0b862074410921710ba106c254852b09820f2a208c1c3087a3884217805b0a564d64272810902ea3d5a0e1c1c300b640a41c78e208387016c81483c90742408c81292c3080217b4817405b80b640940e18e2108820e4481192eb00863d5c01895b50222062c74d41c380b6409402c83a50876408c01781c30b2a17ec80782052042104420688190f1a0604041441188b6060408441c380b640941d2861d038610ec811802f00b201ec085808111d21e143c1902d242e49fca028411081a116c247810908ba0f12208c5c9246640aa17cd2a50831070e02d9025074a10ec811810b0d2a0cc417c902b0be6070a17cc695074a0cc481586ab205a120420892a5280907b600483e480b74bcc7e4843520321194102900f03da40c417c85f900b641847794465a59208420f6c4350f31016e9798fc900b610d40f687d10f16083c71080f507a201f481192eb1ead1176710811b023a05d40b48f57052a3f22228d38b0897130c08d4449830e) (ReplayFast.packedGroup 6 0xee8698e35041e081c01e927b215e41ec7ee82bf05de136c61d9593122900462eb862100ee0a8c2e98f5d08ae11dc22d85d90baa188c2cf80e92b5602ec060892f03720e4401d820f05f6035400884db0062091486982bf215d091611a915725bd00ee19885bd1c6a389411a803b25be203c3e0825910ca3adc6828e688373188c31085d70bb201dc22d85d308ee0a8c07495ab0182167c2ea892f01763d7422b85bd037209141d290bd208208d4016880f1a7e09643e08eb710ca341489642458546159c2cf8e331c46394c11a8b8509021c2472d41b9841e0bec06a801109b606e41228029215a0afc8634245846a00c20dccb85065643f42418f168183174c2eb862100ee17642ea86230b3e11dc05d95ab05463d7422b88bd125e0a7c10782fb0362035400884db0182052421987a281830a8c48d8123257d004615182e52b26004203bc62300ba17642eb85d30baa01dc39880c104fe232445e84772b5602a40dc8563054e1f5c445877d093604c4a9e824505ca0cdc0fe42a78806192434541b98c42174c2eb807704fe06e446487310a8109fe0dc8623080607fc1248c5684f709245b141b982760306311840303fe0fac53f862307d6012c03b87310bae174c31088c90ace1b0c31183eb0806174c2eb80770bb2175431091f3037250641f5847708060154060904d040e0e44033827d11b2452a0dcc6d3148e0cdc0a1d593234503068b1869922d101de311840307d6175403b80c1009634ac54740c1827601de311840307d601dc025800f0cd501de311840303fe0fac02e85d70ba617542cf807714d206e446488bd1eba11dc22b8a8f23be0b1c060959b0286291c01e9235150e1b5402a41b98ba61754542856912660b1c5178a45051e17143ba40778c46100c0ff85d70ba6175403b8305054d01de0dc86210ec2175c2e985d50c42188c2cf80b308e20d241a691f3125e100c03b81d3041e09ec147828b167d09ee20182dd0afe1a6419690b483a70a7c3538699218a0f4471e407784f62104103820500ee0a7c02a81d70d4e1a6438890b68373188c20181ff0bae174c2ea86210b3e074c62b80b3058e11c423b8b6517de0d241a691f3125e0ba413f827b10820bec1028c1f00ee0c8c37d81b885d3100c5d281f9050e0b76862839121a10a9e64e88c9093d0a8621983211f690a7e14f8391074a396214fd12b07a2399a148c6b7050b21bc152426b812a53e212ace91010108ee70183a11bfd088e1118e72844f3fc41d28e1684470e948a7421b8dae47e2109c21307220e9473042139cde0f4489941f787a239da0aac73d02a9015602a912f074a397202ac3d100a907ae15a814911463e320ecc33305c9074661281f918d6076463841c3864a0ffa0cbc1970afa45941cb851d033a14b40ad85c68377517416480c8837339441d291148357148423182a6833f325c64a81f71939065e2be83971e2606740ad83b6830b3a1c0b48175200e3ef4a7b924c82f339fc0c0816902ea44748008fb329ee0524199924c82cf074c0d5816716d505c60b8817502c2386a0b8c6e91e9d059e324864d04490596300892e82b348f4170811c828f04440bc413d801e012a096c807102a0e2442240fd830e0ef413240eb8372012a06bc675027a05247d540bf87d6286205bc84f0da204241cd8385035e253414288d7017a242423d40ab821202ac15c808c8157023404295be811b02fc3a980b70e8a02ac46b8557011a0f0406a408d817e1d4c05588d70ef6155c2bb808d117208741c991a3126a1f3a046c08d021102fe90487cf016e1d142ab91eb0f2e0c4c45c40b78aae042400795a10096127406a40ab8aae1dec08480ab0e8a06ec2b788ed0cd21f3c06a867b1092224c1b580b70ea60e2c14f8323047502de15087448157155c3bd80ab016e1d4c35288b9071a4824a8687ce816f04241b980bd06ee137444991a90fae18f405f82551172086c34085f729161f3a055c39323461dec02587310f9e03ac05583b90ea502ae08480b703a222e2042c08501fa155a042c0d5010a04ec36f408582b2035c0a880d514320e4c2be85e7295602ac55680851102469c0b2939b02ce04b402e86ef028d059681c8ac2810b179c59383770ac60e4c2be94ab289a48143b687d715ae2c7c31e86ef010a017409094d70e5102ae2f38b2701aa472c05580d50522179c59388811112469c3ec887106863be20acc13b01a9051e593839f163d0486a2e8393027615f4a3040d781aa03f406b8151027615f4377849d01c503f606a80a7093a012a071c8e71435035e20180d581ae0f1493e80d705462ccc2be85e71676035459686ef078a092c59240d7854615f406b82a30212459428580fd09b6482457886fb02422cb437780e31666225490882a32b7e05442248b248243035c151810901fa136c9048af10df60dd48b2850b05ea2cec3689323063a435a07ec2a301ae0bd459d91c31102469c071c2a3068e2ccc81c8aca81af04240718ab5017a035a071cb01003e2b2c151857d06ca038c1c3821d164a1e5c34083f11126225c44d80cd0f261f7c3bf819f04d64a1c1cb82ed15e1035e00f8acb054604242f280e30232033459283f101ad038e15181090bca007c565842305fd035e2118ab481ab1564151409f85fe089c55e409385d2038a043c21d050e1c0a042d39b12f6)) (q (ReplayFast.packedGroup 6 0x4cc72087f90a921e943f680d70536247406f844f11261f841a281e30f22001a072c00f0726468c04681ff0e0a06b42978199285e455488c83a5074239d41079172816f089c02580a705460e4c8d18341091a0874007801f0c4a02549ac9223056e0392056c2270096003c2158563014e0a8c00f813d016e524c05642c389020b72139c6f52b0908f61c88e14844f068c3a4839323461f3c2ab90b1001e1a54181847d0ea507fe1958327110507f617c840883eb07fc03d83c483d31e54159827a81970efc1ce829d1ca5031e0f481e5078a012c3ae81c901961c140fa879f018e1e2477241f5847215e402584530f3e02ba0f4c1e5078a25240254029865600a20f2c1c9091e0dcc9a38881234e012cadf81510472137452c9209148e0ec408441c98472072452281090096092453395bf02a2179c1d88a8483930924533804b2412295c1ba81090bce2a142b18373289a56fc0378151019e2a0411c856503d2057c36384bb028255bc27882df09e505ee47e95be82df1a742f58413105e106a0aec44107ad04167378213071e457c0e4958481d70cac369841f03ca0b141d840af847202bc515839301d6468c51340eb9416012c07585e7146903ae075832b082903ae02586c70da634ac51a40af834a282a007c00f009602bc0d180aa815f05ec007c01f015e0d6c007876301d6029c1518105034a2052082c1af001e069477c8421100a224c30991a9070503ae05780eb100d02be0558335015d03162b1849b03ea1eaa057c0a70546003c0629209003e00ac1cb91e7015e04b42b880d90ac60eac1af851d03fa1b5c10e810502ba0c440ef8547244a09aca17852f02de0444928863d0e7222040fad1a703e905be0b78227074a05ac724421d801a19420fec57101b21474169834b02b61942096c56303ea224c8d4812c83eb0e34a1687970ea21be441b412da40a1a6a057c39707560d7c8f3801f001e4824015851d01d22024179866b0f020cac81c838d043a1a0409b8893112e10843d687df0c2604b42b88899015e0bf2096c0cd01b209cc0f08851062103ae0fe82a302f6022c1ac856306e6007c06281a506c2109c08488b90f2e006c00684bb02b6224c08293b90f5a46a42a38131032607d43eb40c5818a04b415180a701d50316062812d825a08f439880ac825b08f42b1920902f6007c05bc17b06e604b40d280b7117108f6161823d01d205ecad084a68587012c045801f108622c41c6855d0586482440485b70f010b0e04583588533149c28580ab05320b0c174810905da2bec900889b0efe007c1538ac515d60c942dd8909017a2aba176c109003e0a9c44e8ef91126225444d91a924221dfc3b687b316062b345798151064a1a7c2dd834906a61ebc55b42e9821202ac5948afd166a1b443b68887054e1de4576823f0e490b0e0458298854f0e5c28e85710d3e03640ad80210a010a662938775054e04243ab83b505310a9e15380ab0eea1be42bc857d05862c0c3b68881234e20e43a887b3058b0e04a4842c38eea21541b142a781560fe457d42998212149c28582990eae19842688f5d08761ae214cc0ab05322bec59783bb15b10a6605584b705322b4458182b506350a6642a82c515c1035e3cb8548815b1b1429580d7015a19cc43d4297852e06040bb8df8852f38c40ba8f7284ff159c409425d822211dc454421f843e0a741ce912a843f44dc1c8914e83730044313414380ae4bc49e840f9805a0202060c0c107920e448ac40c1a27a0e84895407b87d6101c1124077a41e4b7a01dce0f02c237e2014c14b0da6087a008c5d90bae174c2ea86210c46167c03b8011044a101c1e2802908be0e4423083c3125e433c82a829f22c63b4410782070222444484b8f35074629dc12e937f0f8100a603b862101aa188c2ea85d30bae01dc3108011044a101c1e28029007601742ec807b041e081414f82130236047406083a502ea05a47c882951fd5030611284070546388c7298e331c5a08d41ce8065268a395472d85870b0a22a42a880c1097613846fe81610586384c26d806f0666057a060ce53073a14b472a407b8c4617542e985d700ee18840088225080e0f14014803b0bb201ec103829f01820e940c090fc8183388c71980f91c8901ee03b86210c4600441128407078a176410885d50ba6175c014803b07ea16f403d8111028603041d991492192413c19583a3046a0a5a03dc5d70ba601ec86184631d5101ee46585d90bae174c0dc846300f6093e11a8b848373411c7648233170903061e282110222050c060912b1e56430c84785fb00ca3b9a0a1d0fd215a420c78b85fb07d903060609079202603e61d18235057e0a5c0a184da81830f141088111054605dc0b580c11fb63dd4091817c81830e8c06082990fc61f8491f869101da56bc82040c184b2097419f824e8077101c8a290c700aa44bc231820f040e3b2c883909102220e8c2fd806526723cba014c6230b3e188403b8011044a101c49783c4802300ec2e985d70c4201dc3118011078a11dc2ec85d5018203e401481b9041e431c78590ad098a0afc17284da8373175c01d80c100ee188400883c5021638ca060c0770c42004408783c48077188403b8011078a043c311839107a2174c2eb862100ee00441e2824b08ee17642ea859f018200ec01440c187a20c6495580f91be5) (q (ReplayFast.packedGroup 6 0x2c00b80ad00f603bc1b091cf016d01ee005807a815b002c047807a80830694056400b868a1ac400b814d03fa04f402e800b054a01040478351868e04ac1468550868f154c0be42afa86200fc0adc39702b6176a020c0170d620d140a6800b054a14b408481d1035e07f402e87750b4a16cc93d804102ae42941578407068d0abe26f81d90b16135c36e82ae868f0694075400b829a14b40fe813d00ba002c2cd43458132005a075c2e301d62902149c29307920e448ad4293a25e0e848a04251a1820e8485e40178526094400b86b1068a1144152434580ba05340fe852d0526066c0ce80d9051a0d442708fb703610c4e7f583a11fd90b0687e9129225a42f41048203208242241198d988527005c3588251029a07f4120819d0732098c29d82a484a3005c0d7814d03fa1dc416f9573116a138c0ce8293072e55c412842939e3a067200bc01700f5002e26a800b0689005e0a6828d03fa017400b8292851b06cc146939685270d84149814d06ee0a9409e82c10ce21cf412080d90a5a06f40d842c181660b143b04293868e1e643ba85a72716506437c80c484c7130c120414d84c605340dc88c1026e089a0a6c14d058205ea131c14d0d620dd40bd4157834607220aac45102f5053692085dd261622d40a6829302aa06b41d481570ce1055645a82932ae6078c131831302a90a4e3588292829b053445a811285270dd414943778dea166a1b0c6b101de06e21a4d25b07be0b841f0859f28460a4a0bdc36102f50d0e1a483428197032c1b7c36f1caa0e4473143758b4e0b021b7c3a507a2449a1b1c363225217348ad43638b86170489741e984a607a21b0c37f073a0a74894435f88264e04a77435b8806092c1e24359826647821a5c34b0392089424e8c5686970d2c1a9c3c5091e29a21a5c4a9092231921a2d3970aa103f61a2839d01f90d261ce829d21790d1e077892e868b44341c890fe8687432c1c890be82f705ec89383a1226905ee1c883c92299001e0bd800682bb0574003427f84fe001a0cbc197000d0d0690d8006860b0c1400342a7854e001a14cc299000d0486090800682fb05f4003433f9eba001a13ac275000d0cbe19780068657179c00342df85be001a191c4d3000d0c6e9d880068633134400343138a7e001a188c4cf000d0c3e3ed800686170f6400343038d3e001a180c4cd000d0bfe922800685fb252400342f585ea001a17cc79f000d0ae615c800685970b2c00342f3884a001a177d165000d0a0e141800684cf099c00342ed8bca001a174c49f000d026e04d800685b334f400342d38b12001a162d5bf000d0adea268006854751240034287a882001a138d34b000d09b6789800684c71a5c0034241a57e001a116d2b1000d089e3a08006843b1bbc00341ffa43a001a0fec585000d07d6293800683c7159400341d18eae001a0e1c57d000d06be3ae8006835b1d6c003419987ae001a0a2c58f000d04f62c38006826f15a400341338ace001a07ec29d21f9008e01180d481df193c05988c0814b18c405240e5a71a21bc08d40d7a6ce489413e409fa9de34d407c4087890217cc0fe407f8e16412a011c0070212021c03f8023023a02ec06b82a508a2149c2be801f013d035e084808700fe047423782170d2a007c3474023823a046c149802300e611bc077821680ff025400380d70dea01fc02e80870d2a02ac2be801f0312039407e929120963adc10b40fd82121354272930903aa3aba06bc40301561a549c5801f03120394347857f05b9021e084808701fa100c03f811d041e02ac06b8133258608345908af905ca062456b80e50b8904ce0848087023a406405580fd0d2a007c0c4813501ca233c16e40d7800e0424043811d203202ac07e840300fe04642b38695007e063497584750a8e115c141818924d215fc07282dc810f001c0849245003e001c04380d70806149c0994135800e159c2fe92fd233e1a32099c007021202ec2be809f8596042434a868f047e1c1404f40d7800e042405d801f158604ec1658af906022ba2043c6950222035c043807f10fe11040dc40878222042405e80a9155a2b0c1b78287041e021c57c83850ae22ba416781c2810f001c1d9875b010e2c9a03fc07f000d04b600385670bfa1c2207ec007023a110421f93b081cb0a2c57c80d7812a100a04fc007023a02ec2b3811b0e4211a406f80d70156233c04f90f481bf3a1c3508e4081af05a40ba80d7052a56446a7855081af3e043508fbc813f1a5408480bd013d031606283d1079239f2062d143071e397a05bc6f5054902b600380b70fb631c406a86f90af2007c5d6838d18ca07e40568755184a22541cb92110d3e054407e40b781aa31c40038c65003e07e43478c6b175a14440e8851d072e1a7c789815b01b2154c05b818707fa14b48a840b798ca008408e80bb04c60892056c6ff02a631940fc827101f901ee03d81f50391029e16c8214811b046c08e804b813a5402015c62b0d69003e74283a522cd001e0078705035a001c136802b0a5e10a48be402b844e04f400381af001e1c140d6826d224a02b402580a70546007c31280950d6e1ae4317811b0522063c34983d504821b72003c00f0e0a06b4113804b014e10ac00f813d07360e4c8d1808d005607fc0a280e5012a242405b811b0152033409680c5045a05d409b8161026a) (ReplayFast.packedGroup 6 0x814437843b1c5638d4719845f29de204440c86910eee4bb407681cb06d20732039c02301d210cc6fc8df70b9608d407d8dfd085e10ec6ff8e03145a058c42d40638236008c074814900c601cc35384331c0616fc054822502de3f4c7039289050902a622d845f264a37f2039cdf91c721a8c219406387f6082c9b980b30cea018c19086a7052d01160bc8023004e07d405483fb029203e4022843b26e602cc35380fc808b07d405483fb029203e408d817900e6011415240738046009c0fa842f00e621bc10b80fd016614240ef40fd886619d4190806b1f3103e605481790046009c0748175052e082c2ba83311eea10bc02240a982f2008c01381f501fe02a401280fd01f210cc7bf81f70ce903e62e5802d023603a40ee886f03e601640408785242e48fc0e5864b081a05d47ba843b0ae903c60b481751e9102a607f80fd023a02a40bc8023004e07d40ba86a709b603e413880b303de16b42ae836b0886064c11a80f081f3008c0fa80e90cea050c19880f91f3201642178fa081ff05e401381f5029203fc353832104e2136c36a81ee81ff05e4011802703ea009407f832103ef09c402040ff805a046c07481dd10de07cc02c80810f0a485c91f84bd0aea03fc21d8f7483e705d47bb41798236047c217843b0d721acc0d7804504d60074ae0833903e609dc0fd40f9805a34fc3df80f8828705d47b1411f8c4a1acc07282a481f7117c1af406381f605dc704404586023f4c944402781fa003c04a811d00c6011401380950ec2040674281751f71018e02281f500c5011602280950236013c0b883390612189400e86b310de0a9418080bd251101160d79524804f02540fa80e904e202cc08e800f008a03f4027817106720c240808027008e007400f868f013205e470281431edd040604a800f01fa09c402783390596047207ec1f50291011671d8169106201147ef4099856a10cc147811e808b0114951406384e219d4133813b0541003e14c802280070264001829f001e496c0999585009241cc03180fd0289018e0318003077e088a07ec09900060a7c007925b0266561402484790a9e1f0c031807d074a3b4408081f6801f018c1d280fd00c60264001829f077e088c9758f9f0eea042c0ba80ab142628641ad85770df2471c0078893112a07448d49211144614ccaa541f784a60b6c05740fd80060a7c04c80fd061a36ec0fb430d874a018a0fbc07d06a1018e04c8003053e399c672839d0446018c03e81ed86a209ca069c0491eaa5614069930880fb07f4139811d0dea13549848f5480c7000c14f80991cce0e7411192eb19ca07b474281fd00fa012403141ed80060a7c04c8e67073a088c97581091eaa1dd40b8804f05920c348a340998006026473383a11ced02661c783a522b101f66f8818b1c09000ea0c81f706360cfc1a1941906921e6400192c9214602647fd80610fa21e2c0f684c309ca3cfc7d680f500f90d261df917086870c6ca0c913c867f0c6ca0c8e7686370e3c72c831b06fe39ca18dc1ed09c63a043cc862c83db0ff4956859f03d902b6036804301590c4618883a107923e42188cf9d07223e4a0b9cf7507223dda0a5c24f0296455489892eb1f4605cc0bb820f2229093e127831107920e848984311849e052c18883a122a90c46188852c81ef03dc1104311849e139418d83112586010c0b08177074245ac7fa911524f6080c104909920b6435425e87bd0d224da479b818b02223b4a18dc3a11f450c4612782b387420e3c736424f829645cc8ae824f1cfa0e548a1816902ea3ff429c8fb0849f45746eb814b22e6093c1c89143008622d4825807f04fb07f41a8424fa2ba0e448a1814b22e6093c9b68fb0849f093c0b08ffc849f052c8b9839122864b0c8c58043000649ec87386a725d23ec487380e9000605dc88d820920da08d48ab84bc80b7016c1e883a5226105fe0208022820b167c0dc8351049e47cc1a882a502b202f40bf8104849f1f0c2ec82a482ff05fc1d0827d230a43a4127906e84fb0e84240918881e703cc17f834903c6089a10fceb32bb6087a130c32d064e307a10fceb310e60c5a07ec0f301fa0bfc95b41e9835e06620f0c27125de0eaca41950682cb02cca76928882ab12ec98440fd81e6047411381e3026648f2079c0fd02aa07840cc833f01fa03cc088831b002e0acc112816506861a9c10f416582ca0552079c33f02aa03cc80c81e883c30dd406540f382aa03f40dc833f0622078406680fd0c0217f41a1827d04c203cc5e786a122a20e4489c433f81fa0de2188c0cd06220cfc1b7829d06fe0e74846901921110dbe14e83bf1c590cfe08d8207259205ea188c311067e0f241b792c921350dbe06683112032046a19fc3112592422a188c0fd02f60c441c1908a862305ec07e83910706424a0f4cf2707223cc207ec15506220664358833f0212052c07e816506dd03f6188833f033206bc357901901fa08340f440fd82220d0c103820f04fa098407e83a317460fd45d243838c0606e21bcc14b004507ee0e18215043207ec91743758c0206e21a8c19903ea0d421b0c3911fdd0d460e18199028a078c29641f7879207da0a6c11d0236027405980c92b3a0ff405b40ad9052410a03dc4bb0a59005e02e814d027a07f400b800b015a166c03d80ef06c2473c1a882a4868b15440958346815b)))) (q (q (ReplayFast.packedGroup 6 0xdc33f880e822f05ec29682a501e2044408a8117054a04440ff845703620d440d7808f0395070615281c102f614b402e80f1050a023c0e3811103fe115c0d88115035e062c18881cb8282068409241c7854a05ec0fe81e30212005c359825d09c20d1410241c1854a00fe01f803d0029063e79983c91e49049627d833900e500fe0788115002a00fc08bc18b0621045676783c91d8503c606881cb0ee9034606d80f3011a0fa406882a509aa09f41d2811507421fa40788e26822b0e941f480d1011a070410c82150742045418383090605045615280f3022a1adc35c818f038e045a08ac1af0e0a073c73e40f1a4824c2408e40d1874a045404680d101e2001a068c0d101b5045600881150dea0f8a08ac0db01e6004430d810304fa06dc08e808d81b603cc13e808f011a135427184e5050e004430d92b7041e0834081953d045a0b943b58125000e061c1408115034213ea12dc2e5022a0af415f825b0f4506ae0d58296850f0e8414d80db01e60234272808f03c6044414381a10e0a073c2028fb085370e8406d80f3011a13540f1827d000e12042418d171e82154414bd26302310236046800684d7023c0b5819f84d607ca046c297011a067a0e7c503034a08fa0cfc39109020e8489f408d839e044406d808f0342067c14b81a7035e1ac4107820d08ee0424046817709f605041c884811f2d073e0e78297830e0fa40d3828f81b603cc04781e304fa06bc35786ad00ba03f4060819f003612ec9e3855104ba1164120879b055e0c44140823500620824039817707462bf2140cb67034a2ac20e7c3910902120c79641cb830e001a0d5c00b256e22a435941a786a2036a0d0c1c302b503c624083911cb500ee078803a833f0d1c19141838586072a0bec43301a904e618082e68197111406540ff87a20e947c8408b8dea154a00cc0190cf61a045ea839f17c5006600c83a7179100660d3867d051d001e003801905720a5a00cc17d0352001e07f82ed0116060c07f81a1000e317c6578c95003e2f241c68cab0502164c5bf400782fa04e40d0808b0306001c1b986d10032067c63083cf05f22e02003c17d01fe319c65a86f9299e0c6404d8c3d0386001c43e832f1f8906860d2817c830703fc1a8417d81fe0bb408440ff81fe06bc0be8183034204e400c41a1835e03fc0be8183035206840d28c5e835306940d18a68834306bc07f817d0306070c10e86f9003e11440d0800b03520e1c19684210c261acc16e824e8353007c0e1821d00ba078c5d28c57071a0a04a868b6517de0c540e787732916511446f82cb0fa906860d780ff02fa060c0e1821d08a2007c37c81a5174a0e3481c889323521f5c31e819704c21c142108613049d060e0848af9070e06a4a868a1915ae0a6c2398aac82fb2c840d781a518c103fe0e881af164e0694633409783063eaa00ac1c32b6a025c0cd801502f9036e29680f281a31abc1a8408d84a603fa029c27b054e06aa025c04b0d5e0d44059933500961abc2fe8053008a0bda025c0b3266a04dc2fe81b90096083c04681f5004a0b1c0d083410db607f408e811b013a0324006949a811b02cc99a804b0bfa083c0dc86890d1e18dc046939525ed023637a801104e202cc1f394ed0672034406d9574809717f40dc80b3266a0c3416381a106821b8c31a8095011a08440258095023a4894461404b86fa02cc09b81fd023a046ca4e804a811b0df416380b305a20232186c5fd037202cc99a8137004a089a07fc49901fd044e04a811282cf06940b3430182d2058470542e79c3a05d47a841c7a8be07d498540798386065ca4e811b032a1f541a78079038e0b9a179d45f054907ae0d281ea85bb4b4c26442b582120a6417742b3890a3c62153c32d064e2d5a150c13703a2073214fd1310792457214dc29b034a2c8214dc24905da0a6c2b88197054e036426186b105e6023c05b429ba402226c3bf801f082e16ec47842978492129c534832b03dd014e029834083df031c54741e582120794195829a83cb04240d1829703de0f140f2829b834a0d2a14bc4a703910a3e1cf8cac83cb12a40f28a8e83df123c24883c4817f0d6c05f80d4820b04140b081ee850b457c1e49132840b07cc0b0831083df08140f7427f83522be213bcdff072237f2135c22302460d1a128d38d02d601ca11ec3c91ffd08ee0e1883e83e707cc189422382ee0c420f7c1ef1c2908161d2838f1fe507ee17982cb04fd056e1cb815b0339077e0ef83a507a23faa0fbc3611fed07ce1e483911fe507be1d08e18820b08ec08283a51f3904161c7823a81c30acc73e83a522b9012602483e50b464acc91e81ef00ba4c240fe930b0092038408241efa39e167c05441df847a384a0eec5790e4e21d48d388390ea2471c1c081c3033a2be40a88448839b070c0a241cb9e1a121416e41938596140a0bcc6f915f905be0fa80ad0895058e231823704f5050e823839120a903fe0d5827a81fb09441c883c9219901ce03983910792443a07dce2d074a422207ccec707423b0a054c6f507c901ce88083a121f900b6074802d046a34fc9e787c121121f9414d8205246d018e031839107a238d2031ce33074a42f2022c52d004b025401240278cea0c84704402583ea05240fa802702f20114031802300e6046c06686a70d321a8c0128df903ba38e414b85cb006e) (ReplayFast.packedGroup 6 0xf6c1274049807201741ac803f036205540998551089a11ac2288035003e0464066803905d2065c33b868f0e0a06bc0468007113a01240e7824e809308fc167858d0ea100fe01c805d023a4c2401a811d261600fc01186b302361bd407984d500f602a448285a0807f047401c805d08a200d437a80f3036e4c240249591020900e6079827d01b500d601a827300721ac41a84039806a175c01c803f023a02f4acb403fa56e08343b540398bae00d407982730c36040c26a827d0dea3d541ac8039023604640aa81b0807300d40f680f30dea3d5413985d70c36040c26a827d06b2138c01c81b105f6028c158803d83421c1201cc0f30bae00d430d810300f900d613980f303724c0497583c704fa1354271803900ba1bd401a8f552612086c011811d041e083409d8197234240ec26d83db029600f424c817704b63d9201ecb85030e2e2a01cc0390dea3d5201cc0f3037209f426a805d006a138c93b821b00464bac01c80b3060a0b1c0b280d300fa083c0cb84fb0932110c061872103120a2c28140398ec2069a01ac46b01dd00ce71283d1208100c604182b3222500be04a81a6802f005c7f7802f006200cc7fb839d074a3fe470f92c3201603c4107821b1fd21c448064033806200bca0c4031805e005c7f78fff071e0e841bf8e1f1fee3fe4961840120161c34806402f802e3fbc0188198802f0f1c01c801708b600d401980e902ba387c0178625033210d47fb8059007a027c04090091faa1e0c10086911fb203b412c8134806b00e41e383d103ee406470f40338066387c01c8035086a3fdc01e900900b200bc01f84831dde3f8c035810d200a08e435592fd0c120fbc12c82551fb100fe01e9009002e00e41e38007025900f602c801708b6042c04340358066387c00b8039078e032c1698929244a17d497d8fd91dde402413480f5090a035c51c4033802e00e422081c30545005e01a81e50072189401a8017053a00cc7fc4039807e00f401c403f9ffe3a6401f8fe2807b3ffc3548fe2807308f47ff804b009a00e413780568073012c0268fff0b8608f422d84131056485c20680391ea63ffc01e80579dde017c7fb8437033100f601e811100ce027414180e6809b08f47ff8e1f002e00bc22d92752702104a025cfff078e012c22d804d1c3e0a9401780f51dde21bc80485eb045d013611e8fff078e01347fc86790e264032026c04b08b603a47ff85c3047a10dc7fb814f0902120c8048eef00e2019c04e80e71fb23f8c12c8a2d213e03b2025c0e9047a005c0cc843703ca001c7fb848304de3bba01fc6a9020e0cf201ac199002e0f1c01a823d203207da01acfe301d210dc2208ff71ffe236c3548eef067a044474c40179c3e0f4401780351fc601ac8028199007e387c1e38fff054a124c00b403f81d210d47fb88e92012012c0f840359c3e042c70f802f07a20f1c0e4845f200a06640f280070d2a00fc7ff82a50b8648947ec85f100ae00d201fc4350d563fdc2409008806700cc0568fef047a3f8c200900d00da413410782071d323fa418b8fd9020e11841788a5680673fdc0fb83a1256e3ffa018c1f5087a387c0858031001e0a6450d8a190472239c1e2403188763ffc2178ff703ea387c085836d009a0bb416f83e71faa177434186a32009005e9128fd8802b04cc0638a62802712243e4400981fa00140098125054a0d6c0878a1900124cc41028223035216cc03983a92331002600282a500120052002c125054a023c0198347003600c40398209000a005c060801301fa1a9c0e2822508c603e408880c9288a09b2019c125000a005c060801301fa0a9435381c5044a118c120811101f100c6009802304d60a92002c005072200141d082a502f6045c10480050062080c009808901fa049402e81fd0a5a42340328033026200dc01f87cb01da3bc412c868f227d00fe07e923f1a7e030401f92b480670a940bd81170406423410480050062116c07e80e9024a01740fe852d062209d415784e1052607cc2e780330f9648fc82e8ec7022211a479480c100a31a9c1104033800a0a9408b8203211a004c01192ed00c20bac382824e80630e441d09044800b0a9408b8209000a41041e49052800b0a940bd852d024a07f402e8089006200fc08a8119022e0c7422d8013011e03f407484c1046600cc02887c10f8a1e7440b80b1031600141888275031a0d8c93483d3058100c615281170412080c22d80fd01d2030423b81110d4e063c018822102824252028c051268244a208bc01302f6008c152808f00e609440cf403f83c6095c234931080270a940098117007d004e09280f1054a042400b80c10366004c0ab8463022906ce0928017018205ec08480f10d2a14b426082a501d203f413581c100e6063c10182090062172c0a091290327117c03b4141879242242f8822107ea0fb2092c17b06a214b208bc0f1022e063c152808908b605ec296827d01fa03a40f184c10d2a0d4402e8119035e095c25d855108aa06cc06086b30326139c0a082af06c6049410f8203041200c411080772111064e0bd852d06a20a9408b811903c6022413e805d04ae12ec2a881b30d6606bc04780fd01e206f495c829f03260e8c0bd852d03c60a9404481170232095c0de86c706220d4413e805d097615440d986b3051e030407e80e90a161a5403982090062)) (q (ReplayFast.packedGroup 6 0xb14001813d0766164c19a81ba801b000c09b8001001a04f4017811b023a00440d086f50172003c33886250521003e001800d027a00bc08e80110342011c08d800f052a000401281d9001a000401280110006150c187801f026e04f4017811d023603640078195052a068402380b9002e515c37a81092ad20b549b3804f054a539c37285b10056059a00bc34d045655ac03494d08023000c006813d005e046c08e800f052a065406e80d90002150c084801f0376057c0948011004a076c00b868f0e0a04040e781d70081005e35a863700550046123824c801f000c006813d005e047408d8001061e0044a92800f0c4a0bca008c303072e00343828003027a00bc084801f0d1e005c0e7804102d2037a007c02f000210bc21a8290801b000418781c3004200341858005001e04740b692250292248400890a8801b0034010c0010a3a068404883668037046c0a3811c8023000419c80950c4a2424a35811b1b3a04fa006c1c30616000418782c924d60034a2e82c900020ce403a80950c4a2424a3580c8801b044c0004003844e0004001802500460004001830f039a042400681a1002206bc0e8833909f619d40f54011844e000400681a1000600941468705061e05240e68109107a006c05981ad00220ce427d8099039e3e3a00dc70500020c3c0a48761027605f419083db1f81000e0e681c30006006c00682a9000a047406480b306f6008401687610726468413390dd2902090c99d91bf12f500b60108003001a006c002811d01920734000830f005a517c42586b1054a489400e402d838625ec11490dc8043000c006801b000a047406480a511be1dca001c0030002008c113802104820c8c0458091023d008601082c92932154c08d40218006000401182270342024437a811e800700c40e68761000200c4011802d02120c3c059800301b2154c453802106ba0474164892102e200ec3538040805b000401881cd061e070c3b0872b058e154436d84be804700b40114031858a4824246815e805b000400180d901ba00841ab4023851a0734000830f0386008c0e886b10dba000c06c93670aa6008405b40238ce21cac0f385508023070c395855100020c3c0a4812b012a00ea007c0cb00020c3c17f86f5115d002e0078000800b02540004003aaf20006228800b0002001493b81b9000603bc01181d3002209c40bf4023802204dc39580f3000200140dc80030b5200e404780230232229c2a9807b0aa1008e0478003002202cc09b872b0222032401682408023000400281b9000603bc93b800b0022083c0e980230ec2086c107804900b5008e00580f30002001493b81b9000603bc008820f03a60d440bf8337008900460798001000a06e400185a90072017400883b3027a008c04780310232229c1a282c4806300440118111056d008e0008023001600f408e40118002002c3b08034800700e40008005002206e42d492770016000c23b811d041e00dc018808f0046100c0198279072242b43509104806f0bd40df866c806700e40ad8260806300140008003023a083c01c82e9001611dc0dc80230062223c0d68040806302cc0df8760800703cc01f8005000206e430180030422044401c80b5036201ec074800b08b600c401b805d026615442348033024600e40cd403380660e447ac8f6b1f2a014477440339eda3e7c7ad80511dd5000e01880050016083c00180ff04ed000e00580f3007e0004002820f006606d410d805b023649dc05a8031006e017422d81b90b5617a4008802301d20a5498b81df00aa05a435d85cf0086074c0018235048a0aac72d4043817604cc01c80f308d213844984037801600e40318111036205cc091819a806300140008023001600c40318177041e42bc1c890ac806303cc01f805d016a04cc0028001037216ac93b8023001600e401b820f022206c403d855108d204c40998177006204bc35e81a5037a0784632403781e600fc02e8133000a00040dc860324ee008c005803901d2046c019817502c200dc0ef806f04ae01ec2a8846903a6000c122880f01f6097c72d403f800a0004011800b041a082c01ec04b023500160058004805b023c01c834501b2028408c400180160014005803f0d6206bc0688001023a11dc047820f041a042412982db0342014a000c0db0982034401f86b10d5e1a540058001005a081c088800707ea060c02685cb00ee3c9407b9088805b002c03180030b96064c729802d2259000601f81af00160004031811b00660fec105812700860e8c0bc803d00b5013679a848522c10006106803f035e1ac400580f30002050c026811100ae11dc129827b02c6117c74f4057828608dc16d83911d3d0136357846d000d00ce01983a50722388a025c127008706040b5817703be0a5413b403f801600d601782128017002c02180f3007e042401a86f502b20f8c36b816f049d002e005803f006a1bd41bb83e323e6085a021c03f248200d40218219001605640a683510ec2012619a83da8087002c02181a107b5002e01f80f3006a00e4005802f05c222d409e84d50d6601740d58550801700fc01a803901e6012409e800b00ba056408d86b309aa22a42a84049807e0d444a0403f807e03cc024803900ba1bd403f86e100f602d40d8404981e614b401c805d08d6114401a80490d66085c01181970e0a) (q (ReplayFast.packedGroup 5 0x43ba8003038600041cd83c5034a28640718151000e378c144400980060004002839b03ea00241ad81a88013000c00081f5017d001e0008365073608ec15d880c800b000c00083c5000a001c11c800905fe07d4535823b02a2239c534400980020014005800783860bbc0e18001000e0bd40fa80ab0472234c00080af00124824528400980021be42bc8009152a08ec0a880128013000c00085190df20f141b882ad071248245244007800208e437c805d0476000c296800d000e4e341ba91cf0c160312003c00300020adc05580090436001c8d2853a801b070c1ee84d508d607ea003c00100060cd410d9277075a1d3c1944005800e000400182c502a20e4c19583c5000a298c5088a590ac600340ea8029234628fa006c003038600041e2821d0472239c52d40058386000c00082c5078a001410e8121047202143f894cf03222922002c00300020b141e28121047202143f880050322291a003c00114a6001c005c00514d1001e0e18001043a284c11c94cf14d50016000835b0007001c00080050006002c52981a51421002e0e18001000a000c15081af002a0512001c1c300020a8417e8397033a05443ba826d0016000c50980eb0a320ccc2b1839f14d6087407887fb107648448d48895067640e43638093146d000e0e1800105fa0e5c0ce81510eea003418f8002801b070c0008775072e06740a882d9043a142c07882312401002e00082a1000a298c17e82e3034a288a002c1c3000200140d7822d054205140f188ef01360cdc18c832f0962070c00281af028a04cc253400583860004002832505d6002c08482b505de142c37d877501e21c1490081dd112a184c908826502a2378c12082630a760382005c1a5000b00040038a130eea14640a986fd001600040e1800714260a8410e8004800f070c0d182b50496001a005c0f111c60992002c00114d6033c1714003800229ac0d28a1a8003000c00082ff034a002a000c00305fe000432281a10e0a0bb400f80050d1e1abc35680e5035e140c04a80030c8a0bfc00580010266070c08d811d088e154c233800d060604e41aa92d6801b0bfc000802502660c3c9358078800b000c1768001003e0c3c0068005035a0ae4162840b02a20062002c00d00060bfc000864503421c14005801f03f2140c002811b023a1894359846f048e111c91188c5003a029c16b82cd032a04e2006c00305fe000432281a10e0a002c187800f0a060032007c00305fe000432281a10e0a002c18782b902760f6c006c0950309000e0008095001a04ec1628003026e0424000830f023a099c00781e9003623bc19b817d0642025c013400f801a) (ReplayFast.packedGroup 2 0xa00040038002800b000400280010155000e00180d48003068c0004007893a0002002c27f0003070c00382f50002001c002800903dd001e0018001000e00141a981c88013000c0008005083a0722003c249000b070c17780050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36188 : (runProg 6 (evenMask 217) (s36188,get4 s36188 0) p36188).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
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
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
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
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h40 h60 h63 h64 h76 h78 h79 h80 h84 h88 h103 h104 h107 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s36188 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3594,Z7388,(R u1 Z3 1)⟩,⟨(R u84 Z1019 84),Z4703,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1815 u107 107),Z5615,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u113 Z2604 113),Z6757,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3873,(R Z7575 u88 88),(R Z164 u20 20)⟩,⟨(R Z1199 u88 88),Z4869,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u40 Z1983 40),(R Z5764 u103 103),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u63 Z2807 63),Z6875,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4115 u76 76),Z7691,(R u40 Z366 40)⟩,⟨Z1385,(R Z5008 u76 76),Z1385,Z1385⟩,⟨Z2210,Z6088,Z2210,Z2210⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),Z7092,(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4524 u103 103),Z7834,(R u16 Z582 16)⟩,⟨Z1553,(R (R Z5482 u103 103) u107 107),Z1553,Z1553⟩,⟨(R u40 (R u16 Z2450 16) 40),(R Z6452 u88 88),(R u40 (R u16 Z2450 16) 40),(R u40 (R u16 Z2450 16) 40)⟩,⟨Z3341,(R Z7236 u88 88),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,(R Z7501 u88 88),(R u65 Z31 65)⟩,⟨(R u93 Z1070 93),(R Z4747 u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1832,(R Z5657 u107 107),Z1832,Z1832⟩,⟨(R u84 Z2667 84),(R Z6794 u88 88),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u65 Z227 65),Z3990,Z7616,(R u65 Z227 65)⟩,⟨(R u29 Z1260 29),Z4899,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u40 Z2042 40),(R Z5802 u107 107),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u40 Z2850 40),Z6950,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u1 Z408 1),Z4362,Z7725,(R u1 Z408 1)⟩,⟨Z1416,(R (R (R Z5030 u76 76) u103 103) u107 107),Z1416,Z1416⟩,⟨(R u60 Z2259 60),Z6172,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7125,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R Z4558 u103 103),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u16 Z1620 16),Z5532,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2507 113),Z6524,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3385,Z7262,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,Z7522,(R u65 Z64 65)⟩,⟨Z1120,Z4827,Z1120,Z1120⟩,⟨Z1864,(R Z5694 u107 107),Z1864,Z1864⟩,⟨Z2742,(R Z6827 u88 88),Z2742,Z2742⟩⟩,⟨⟨(R Z294 u78 78),Z4035,(R Z7646 u88 88),(R Z294 u78 78)⟩,⟨Z1323,(R Z4970 u76 76),Z1323,Z1323⟩,⟨Z2136,Z5843,Z2136,Z2136⟩,⟨(R u113 Z2927 113),Z6987,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z495,Z4422,Z7756,Z495⟩,⟨(R u29 Z1473 29),Z5424,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),Z6256,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3199,Z7159,Z3199,Z3199⟩⟩,⟨⟨Z883,Z4604,Z883,Z883⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5553 u107 107),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),Z6596,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3491,Z7290,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3803,Z7548,(R u1 Z102 1)⟩,⟨Z1158,Z4845,Z1158,Z1158⟩,⟨(R u40 Z1937 40),(R (R Z5726 u103 103) u107 107),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2774,(R Z6847 u64 64),Z2774,Z2774⟩⟩,⟨⟨(R u79 Z334 79),(R Z4088 u76 76),(R Z7673 u88 88),(R u79 Z334 79)⟩,⟨Z1355,(R Z4989 u76 76),Z1355,Z1355⟩,⟨Z2175,Z6004,Z2175,Z2175⟩,⟨Z2990,(R Z7030 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u16 Z566 16),Z4476,Z7787,(R u16 Z566 16)⟩,⟨(R u29 Z1501 29),Z5454,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6384,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R (R Z3312 u124 124) u127 127),Z7210,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨Z936,(R Z4644 u103 103),Z936,Z936⟩,⟨Z1760,Z5579,Z1760,Z1760⟩,⟨(R u113 Z2556 113),(R Z6688 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3545,(R Z7339 u88 88),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R Z7394 u64 64),(R u65 Z19 65)⟩,⟨(R u84 Z1029 84),Z4716,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1820,(R Z5627 u103 103),Z1820,Z1820⟩,⟨(R u113 Z2614 113),Z6761,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3877,Z7588,(R u84 Z173 84)⟩,⟨Z1209,(R (R Z4877 u103 103) u107 107),Z1209,Z1209⟩,⟨Z2003,Z5770,Z2003,Z2003⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6882 u64 64),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u16 Z370 16),Z4322,Z7695,(R u16 Z370 16)⟩,⟨Z1394,(R Z5014 u76 76),Z1394,Z1394⟩,⟨Z2215,Z6108,Z2215,Z2215⟩,⟨(R (R (R Z3050 u107 107) u124 124) u127 127),Z7100,(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z589,(R Z4530 u107 107),(R Z7839 u64 64),Z589⟩,⟨(R u29 Z1564 29),(R Z5494 u107 107),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2482 u104 104),(R Z6472 u88 88),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3355,Z7243,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3689,(R Z7506 u88 88),(R u1 Z36 1)⟩,⟨(R u93 Z1083 93),Z4801,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 Z1836 40),Z5663,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2681,(R Z6805 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z247,Z4006,Z7625,Z247⟩,⟨(R u93 Z1286 93),(R Z4956 u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u40 Z2046 40),Z5812,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u40 Z2859 40),(R Z6972 u88 88),(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R u65 Z446 65),Z4378,Z7735,(R u65 Z446 65)⟩,⟨(R u60 Z1426 60),(R (R Z5036 u76 76) u107 107),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6192,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7131,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R Z4567 u107 107),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1645,(R Z5536 u107 107),Z1645,Z1645⟩,⟨(R u113 Z2511 113),Z6544,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3434,Z7274,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3741,Z7527,(R u65 Z68 65)⟩,⟨Z1139,Z4831,Z1139,Z1139⟩,⟨(R Z1869 u104 104),Z5708,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2749,Z6832,Z2749,Z2749⟩⟩,⟨⟨(R Z298 u78 78),Z4044,(R (R Z7651 u64 64) u88 88),(R Z298 u78 78)⟩,⟨Z1330,(R Z4974 u76 76),Z1330,Z1330⟩,⟨Z2154,(R Z5855 u107 107),Z2154,Z2154⟩,⟨(R u60 Z2949 60),Z6996,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4438 u103 103),(R Z7762 u64 64),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1484 93),Z5433,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),Z6276,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3208,(R Z7176 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R Z905 u20 20),Z4614,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1725,(R Z5559 u103 103),Z1725,Z1725⟩,⟨(R u49 Z2528 49),Z6640,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3498,(R Z7308 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3821,Z7553,(R u65 Z116 65)⟩,⟨Z1167,(R Z4851 u103 103),Z1167,Z1167⟩,⟨Z1960,Z5733,Z1960,Z1960⟩,⟨Z2780,Z6852,Z2780,Z2780⟩⟩,⟨⟨Z353,(R Z4094 u76 76),(R (R Z7677 u64 64) u88 88),Z353⟩,⟨Z1359,(R (R Z4994 u76 76) u103 103),Z1359,Z1359⟩,⟨Z2180,Z6020,Z2180,Z2180⟩,⟨(R Z2995 u124 124),Z7043,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u16 Z570 16),Z4495,Z7791,(R u16 Z570 16)⟩,⟨(R u29 Z1505 29),Z5459,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2358 109),(R Z6400 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3316 u124 124),Z7216,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R Z958 u20 20),Z4666,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1765,Z5593,Z1765,Z1765⟩,⟨Z2575,Z6704,Z2575,Z2575⟩,⟨Z3550,(R Z7352 u64 64),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,Z7490,(R u65 Z23 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z4739 u76 76),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u40 Z1824 40),Z5634,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2626,Z6768,Z2626,Z2626⟩⟩,⟨⟨Z180,Z3881,Z7594,Z180⟩,⟨Z1217,Z4884,Z1217,Z1217⟩,⟨(R u40 Z2034 40),Z5781,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R (R Z2838 u103 103) u127 127),Z6911,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z380,Z4334,Z7700,Z380⟩,⟨Z1407,(R Z5019 u76 76),Z1407,Z1407⟩,⟨Z2246,Z6128,Z2246,Z2246⟩,⟨(R u60 Z3056 60),(R Z7112 u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 (R u14 Z686 14) 16),Z4536,Z7844,(R u16 (R u14 Z686 14) 16)⟩,⟨(R u93 Z1581 93),(R Z5513 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6488 u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3363,Z7248,Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,(R Z7510 u88 88),(R u1 Z40 1)⟩,⟨Z1106,(R Z4807 u107 107),Z1106,Z1106⟩,⟨Z1847,Z5668,Z1847,Z1847⟩,⟨(R u113 Z2713 113),(R Z6818 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z270,Z4015,(R Z7636 u88 88),Z270⟩,⟨(R u93 Z1299 93),(R (R Z4960 u76 76) u107 107),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u40 Z2053 40),(R (R Z5823 u103 103) u107 107),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2877,(R Z6977 u88 88),Z2877,Z2877⟩⟩,⟨⟨Z459,Z4388,Z7739,Z459⟩,⟨Z1440,(R (R Z5042 u76 76) u107 107),Z1440,Z1440⟩,⟨(R (R Z2294 u76 76) u124 124),Z6216,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3158,Z7138,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z797 16),Z4576,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5542,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),Z6560,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3456,Z7281,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3769,Z7532,Z88⟩,⟨(R Z1143 u88 88),Z4836,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z1879 45),Z5712,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2762,Z6837,Z2762,Z2762⟩⟩,⟨⟨(R Z321 u15 15),(R Z4068 u76 76),(R Z7656 u88 88),(R Z321 u15 15)⟩,⟨Z1342,(R Z4980 u76 76),Z1342,Z1342⟩,⟨Z2159,Z5964,Z2159,Z2159⟩,⟨(R u60 Z2958 60),Z7004,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z512,Z4449,Z7778,Z512⟩,⟨(R u93 Z1489 93),Z5438,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6292 u64 64),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7186,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4626 u103 103) u107 107),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1736,(R Z5564 u103 103),Z1736,Z1736⟩,⟨(R u49 Z2532 49),Z6656,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3505,Z7313,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3837,Z7558,(R u65 Z126 65)⟩,⟨Z1173,Z4855,Z1173,Z1173⟩,⟨Z1970,(R Z5739 u107 107),Z1970,Z1970⟩,⟨Z2784,Z6863,Z2784,Z2784⟩⟩,⟨⟨(R u16 Z358 16),(R (R Z4099 u76 76) u107 107),(R (R Z7681 u64 64) u88 88),(R u16 Z358 16)⟩,⟨Z1369,(R Z4998 u76 76),Z1369,Z1369⟩,⟨Z2185,Z6048,Z2185,Z2185⟩,⟨Z2999,Z7082,Z2999,Z2999⟩⟩,⟨⟨Z574,Z4514,Z7818,Z574⟩,⟨(R u29 Z1509 29),(R Z5467 u107 107),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2382,Z6416,Z2382,Z2382⟩,⟨Z3320,Z7224,Z3320,Z3320⟩⟩,⟨⟨(R u84 Z969 84),(R Z4676 u107 107),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1783,Z5601,Z1783,Z1783⟩,⟨(R u49 Z2579 49),Z6726,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3572,Z7363,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,Z7495,(R u65 Z27 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z4743 u76 76) u103 103),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1828,Z5645,Z1828,Z1828⟩,⟨Z2660,Z6773,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z195 1),Z3885,Z7603,(R u1 Z195 1)⟩,⟨(R Z1226 u20 20),(R Z4890 u107 107),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u40 Z2038 40),(R Z5791 u103 103),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u40 Z2843 40),(R Z6931 u64 64),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4350,Z7716,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1411,(R Z5024 u76 76),Z1411,Z1411⟩,⟨(R u60 Z2252 60),Z6152,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3066 60),Z7119,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4547,(R Z7848 u64 64),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5524 u103 103),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2495 49),Z6508,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3370,Z7254,Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,Z7515,(R u1 Z44 1)⟩,⟨Z1114,(R Z4818 u103 103),Z1114,Z1114⟩,⟨Z1854,(R Z5682 u103 103),Z1854,Z1854⟩,⟨(R u113 Z2726 113),(R Z6823 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z285,Z4023,(R Z7640 u88 88),Z285⟩,⟨Z1315,(R Z4966 u76 76),Z1315,Z1315⟩,⟨(R u109 Z2115 109),(R Z5830 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z6981 u64 64) u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u14 Z472 14),Z4404,Z7750,(R u14 Z472 14)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5049 u76 76),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2306 45),(R Z6232 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7152,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4592 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5547,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),Z6580,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3471,(R Z7286 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3794,Z7536,(R u1 Z92 1)⟩,⟨Z1148,(R Z4841 u103 103),Z1148,Z1148⟩,⟨(R Z1920 u103 103),Z5720,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2769,Z6843,Z2769,Z2769⟩⟩,⟨⟨(R u79 Z328 79),(R Z4080 u76 76),(R Z7668 u88 88),(R u79 Z328 79)⟩,⟨Z1348,(R Z4984 u76 76),Z1348,Z1348⟩,⟨Z2166,(R Z5984 u88 88),Z2166,Z2166⟩,⟨Z2978,Z7023,Z2978,Z2978⟩⟩,⟨⟨Z536,Z4454,Z7782,Z536⟩,⟨(R u93 Z1495 93),Z5444,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2334 45),Z6364,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3305,Z7205,Z3305,Z3305⟩⟩,⟨⟨(R u84 Z925 84),(R Z4634 u103 103),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1751,(R Z5572 u107 107),Z1751,Z1751⟩,⟨(R u113 Z2552 113),(R Z6672 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3531,(R Z7331 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R Z7568 u88 88),(R u65 Z130 65)⟩,⟨(R Z1195 u88 88),Z4863,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1974 u104 104),Z5748,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 Z2792 63),Z6870,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u40 (R u16 Z362 16) 40),(R Z4104 u76 76),(R Z7685 u88 88),(R u40 (R u16 Z362 16) 40)⟩,⟨Z1380,(R (R Z5004 u76 76) u103 103),Z1380,Z1380⟩,⟨Z2198,Z6068,Z2198,Z2198⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7086,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u16 Z578 16),Z4519,Z7830,(R u16 Z578 16)⟩,⟨(R u93 Z1530 93),Z5474,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6436,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3333,(R Z7232 u88 88),Z3333,Z3333⟩⟩,⟨⟨Z979,Z4694,Z979,Z979⟩,⟨Z1791,(R Z5609 u103 103),Z1791,Z1791⟩,⟨(R u49 Z2590 49),(R Z6752 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3579,(R Z7382 u64 64),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,Z7390,(R u1 Z4 1)⟩,⟨(R u84 Z1023 84),Z4704,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R (R Z1817 u103 103) u107 107),Z5620,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u113 Z2605 113),Z6758,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3874,Z7578,(R Z165 u20 20)⟩,⟨Z1200,(R Z4870 u107 107),Z1200,Z1200⟩,⟨(R u40 Z1984 40),(R Z5766 u103 103),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2810,Z6876,Z2810,Z2810⟩⟩,⟨⟨(R u16 Z367 16),(R Z4116 u76 76),Z7692,(R u16 Z367 16)⟩,⟨Z1388,(R Z5010 u76 76),Z1388,Z1388⟩,⟨Z2212,Z6092,Z2212,Z2212⟩,⟨(R (R Z3047 u124 124) u127 127),Z7093,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z583 16),Z4526,Z7835,(R u16 Z583 16)⟩,⟨(R u29 Z1554 29),(R Z5483 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u40 (R u16 Z2453 16) 40),(R Z6456 u88 88),(R u40 (R u16 Z2453 16) 40),(R u40 (R u16 Z2453 16) 40)⟩,⟨Z3351,(R (R Z7237 u64 64) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,(R Z7502 u88 88),(R u65 Z32 65)⟩,⟨(R u93 Z1076 93),(R Z4749 u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1833,Z5658,Z1833,Z1833⟩,⟨(R u84 Z2670 84),Z6796,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u65 Z232 65),Z3992,Z7618,(R u65 Z232 65)⟩,⟨(R u29 Z1261 29),(R Z4952 u76 76),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u40 Z2043 40),(R Z5803 u107 107),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u40 Z2852 40),Z6952,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u65 Z434 65),Z4364,Z7728,(R u65 Z434 65)⟩,⟨(R u60 Z1417 60),(R (R Z5031 u76 76) u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2261 60),Z6180,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7126,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R Z4560 u103 103),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u16 Z1623 16),Z5533,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2508 113),Z6528,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3413,Z7263,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,Z7524,(R u65 Z65 65)⟩,⟨Z1127,Z4828,Z1127,Z1127⟩,⟨(R Z1865 u104 104),(R Z5696 u107 107),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2743,(R (R Z6828 u64 64) u88 88),Z2743,Z2743⟩⟩,⟨⟨(R Z295 u78 78),Z4036,(R Z7647 u88 88),(R Z295 u78 78)⟩,⟨Z1327,(R (R Z4971 u76 76) u103 103),Z1327,Z1327⟩,⟨Z2145,Z5845,Z2145,Z2145⟩,⟨(R u113 Z2933 113),Z6992,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z505,Z4426,Z7757,Z505⟩,⟨(R u29 Z1474 29),Z5426,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2316 109),Z6260,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3205,Z7160,Z3205,Z3205⟩⟩,⟨⟨Z900,Z4606,Z900,Z900⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5554,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2525 49),(R Z6600 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3493,(R Z7291 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3811,Z7549,(R u1 Z103 1)⟩,⟨Z1160,Z4847,Z1160,Z1160⟩,⟨(R u40 Z1940 40),(R Z5727 u103 103),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2775,Z6849,Z2775,Z2775⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4090 u76 76) u103 103),(R Z7674 u88 88),(R u79 Z340 79)⟩,⟨Z1356,(R Z4991 u76 76),Z1356,Z1356⟩,⟨Z2176,Z6008,Z2176,Z2176⟩,⟨Z2991,(R Z7035 u64 64),Z2991,Z2991⟩⟩,⟨⟨Z567,(R Z4482 u103 103),Z7788,Z567⟩,⟨(R u29 Z1502 29),Z5455,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6388,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7212,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z953,(R Z4651 u107 107),Z953,Z953⟩,⟨Z1761,Z5582,Z1761,Z1761⟩,⟨(R u113 Z2557 113),Z6692,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3546,(R (R Z7342 u64 64) u88 88),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R Z7396 u64 64),(R u65 Z20 65)⟩,⟨(R u84 Z1030 84),(R Z4736 u76 76),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1821,(R Z5628 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2615 113),Z6762,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z174,Z3878,Z7590,Z174⟩,⟨Z1210,(R Z4878 u103 103),Z1210,Z1210⟩,⟨(R u40 Z2031 40),Z5772,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R Z2835 u127 127),(R Z6883 u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u40 (R u16 Z371 16) 40),Z4326,(R Z7696 u64 64),(R u40 (R u16 Z371 16) 40)⟩,⟨Z1395,(R (R Z5015 u76 76) u107 107),Z1395,Z1395⟩,⟨Z2242,Z6116,Z2242,Z2242⟩,⟨(R (R Z3051 u107 107) u127 127),(R Z7108 u88 88),(R (R Z3051 u107 107) u127 127),(R (R Z3051 u107 107) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z4531 u107 107),Z7840,(R u16 (R u14 Z682 14) 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5495 u107 107),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6476 u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3357,Z7244,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3690,(R Z7507 u88 88),(R u1 Z37 1)⟩,⟨Z1091,Z4802,Z1091,Z1091⟩,⟨(R u40 Z1837 40),(R Z5664 u103 103),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 Z2682 49),(R Z6806 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u14 Z261 14),Z4007,(R Z7631 u64 64),(R u14 Z261 14)⟩,⟨(R u93 Z1287 93),(R Z4957 u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u40 Z2049 40),(R (R Z5817 u103 103) u107 107),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2867,(R Z6973 u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z447 65),Z4379,Z7736,(R u65 Z447 65)⟩,⟨(R u60 Z1429 60),(R Z5037 u76 76),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u124 124),Z6196,(R (R (R Z2291 u76 76) u107 107) u124 124),(R (R (R Z2291 u76 76) u107 107) u124 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7132,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R Z4568 u107 107),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5537,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2512 113),Z6548,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3451,Z7275,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,Z7528,(R u65 Z69 65)⟩,⟨Z1140,(R Z4832 u107 107),Z1140,Z1140⟩,⟨(R Z1870 u104 104),(R Z5709 u103 103),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2750,Z6833,Z2750,Z2750⟩⟩,⟨⟨(R Z299 u78 78),(R Z4062 u76 76),(R Z7653 u88 88),(R Z299 u78 78)⟩,⟨Z1333,(R Z4975 u76 76),Z1333,Z1333⟩,⟨Z2156,Z5864,Z2156,Z2156⟩,⟨Z2953,Z6998,Z2953,Z2953⟩⟩,⟨⟨(R Z509 u76 76),Z4442,Z7763,(R Z509 u76 76)⟩,⟨(R u93 Z1485 93),Z5434,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),Z6280,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3209,Z7177,Z3209,Z3209⟩⟩,⟨⟨(R Z906 u20 20),Z4615,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1733,(R (R Z5560 u103 103) u107 107),Z1733,Z1733⟩,⟨(R u49 Z2529 49),Z6644,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3500,Z7309,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,Z7554,(R u65 Z117 65)⟩,⟨Z1170,Z4852,Z1170,Z1170⟩,⟨Z1967,Z5734,Z1967,Z1967⟩,⟨Z2781,Z6853,Z2781,Z2781⟩⟩,⟨⟨Z354,(R Z4095 u76 76),(R Z7678 u88 88),Z354⟩,⟨Z1360,(R Z4995 u76 76),Z1360,Z1360⟩,⟨Z2182,Z6024,Z2182,Z2182⟩,⟨(R Z2996 u124 124),Z7044,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u16 Z571 16),Z4496,Z7794,(R u16 Z571 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5460,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2360 109),(R Z6404 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3317,Z7217,Z3317,Z3317⟩⟩,⟨⟨(R Z959 u20 20),Z4667,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1770,Z5594,Z1770,Z1770⟩,⟨(R u49 Z2576 49),(R Z6708 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3563,Z7353,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,Z7491,(R u65 Z24 65)⟩,⟨(R (R u84 Z1037 84) u88 88),(R Z4740 u76 76),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u40 Z1825 40),(R Z5638 u107 107),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2628,Z6769,Z2628,Z2628⟩⟩,⟨⟨(R u84 Z183 84),Z3882,Z7598,(R u84 Z183 84)⟩,⟨Z1221,Z4885,Z1221,Z1221⟩,⟨(R u40 Z2035 40),Z5784,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6912,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4336,Z7701,(R (R Z400 u80 80) u88 88)⟩,⟨Z1408,(R (R Z5021 u76 76) u103 103),Z1408,Z1408⟩,⟨(R u60 Z2248 60),Z6132,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3060 60),(R Z7115 u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4538,(R Z7845 u64 64),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5516,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z6492 u64 64) u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3365,Z7251,Z3365,Z3365⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R (R Z7511 u64 64) u88 88),(R u1 Z41 1)⟩,⟨Z1107,Z4808,Z1107,Z1107⟩,⟨Z1848,Z5670,Z1848,Z1848⟩,⟨(R u113 Z2714 113),(R Z6819 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z276,Z4016,(R Z7637 u88 88),Z276⟩,⟨Z1304,(R Z4961 u76 76),Z1304,Z1304⟩,⟨(R u40 Z2055 40),(R (R Z5824 u103 103) u107 107),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6978 u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u14 Z460 14),(R Z4391 u103 103),(R Z7740 u64 64),(R u14 Z460 14)⟩,⟨(R u84 Z1441 84),(R (R Z5043 u76 76) u107 107),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2297 45),Z6220,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7139,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u16 (R Z802 u15 15) 16),Z4583,(R u16 (R Z802 u15 15) 16),(R u16 (R Z802 u15 15) 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5543 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),Z6564,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3458,Z7283,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3773,Z7533,(R u1 Z89 1)⟩,⟨(R Z1144 u88 88),Z4838,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z1886 45),Z5713,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2763,Z6839,Z2763,Z2763⟩⟩,⟨⟨(R Z322 u15 15),(R Z4070 u76 76),(R Z7657 u88 88),(R Z322 u15 15)⟩,⟨Z1344,(R Z4981 u76 76),Z1344,Z1344⟩,⟨Z2162,Z5968,Z2162,Z2162⟩,⟨(R u60 Z2959 60),Z7007,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z522,Z4450,Z7779,Z522⟩,⟨(R u93 Z1490 93),Z5439,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,Z6352,Z2329,Z2329⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7187 u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4627 u103 103) u107 107),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1737,(R Z5566 u107 107),Z1737,Z1737⟩,⟨(R u113 Z2549 113),Z6660,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3506,Z7314,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,Z7559,(R u65 Z127 65)⟩,⟨Z1174,Z4857,Z1174,Z1174⟩,⟨(R Z1971 u104 104),(R Z5741 u107 107),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2785,Z6864,Z2785,Z2785⟩⟩,⟨⟨Z359,(R Z4101 u76 76),(R Z7682 u88 88),Z359⟩,⟨Z1374,(R Z5000 u76 76),Z1374,Z1374⟩,⟨Z2187,Z6052,Z2187,Z2187⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7083 u88 88),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z575,Z4515,Z7821,Z575⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5468,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2383 45),Z6424,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3325,(R Z7227 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u84 Z970 84),(R Z4679 u107 107),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1787,Z5603,Z1787,Z1787⟩,⟨(R u49 Z2587 49),(R Z6736 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3574,Z7364,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3642,Z7497,(R u65 Z28 65)⟩,⟨Z1042,(R Z4744 u76 76),Z1042,Z1042⟩,⟨(R u40 Z1829 40),Z5648,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u84 Z2661 84),Z6774,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R Z218 u13 13),Z3886,Z7612,(R Z218 u13 13)⟩,⟨(R Z1227 u20 20),(R Z4892 u107 107),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u40 Z2039 40),(R Z5792 u103 103),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2844,(R Z6947 u88 88),Z2844,Z2844⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4352,Z7721,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1412,(R Z5025 u76 76),Z1412,Z1412⟩,⟨(R u60 Z2254 60),Z6156,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3067 60),Z7121,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4554,(R Z7850 u64 64),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨Z1606,Z5525,Z1606,Z1606⟩,⟨(R u49 Z2497 49),Z6512,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3373,(R Z7256 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,Z7516,(R u1 Z45 1)⟩,⟨Z1116,Z4821,Z1116,Z1116⟩,⟨Z1858,(R Z5683 u103 103),Z1858,Z1858⟩,⟨Z2731,(R Z6824 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z286,Z4024,(R Z7641 u88 88),Z286⟩,⟨Z1316,(R Z4967 u76 76),Z1316,Z1316⟩,⟨(R u109 Z2116 109),(R Z5833 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2895 49),Z6982,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z475,Z4406,(R Z7753 u64 64),Z475⟩,⟨(R u29 Z1468 29),(R Z5052 u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6240,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨(R Z3183 u61 61),Z7154,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4595,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5549,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2521 113),Z6584,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3472,Z7287,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3795,Z7537,(R u1 Z99 1)⟩,⟨Z1149,Z4842,Z1149,Z1149⟩,⟨Z1924,Z5721,Z1924,Z1924⟩,⟨Z2771,Z6844,Z2771,Z2771⟩⟩,⟨⟨Z329,(R Z4083 u76 76),(R Z7669 u88 88),Z329⟩,⟨Z1349,(R (R Z4985 u76 76) u107 107),Z1349,Z1349⟩,⟨Z2170,Z5988,Z2170,Z2170⟩,⟨Z2979,Z7025,Z2979,Z2979⟩⟩,⟨⟨(R u79 Z550 79),Z4462,Z7784,(R u79 Z550 79)⟩,⟨(R u93 Z1497 93),Z5445,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2335 45),Z6368,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3306,Z7206,Z3306,Z3306⟩⟩,⟨⟨Z926,(R Z4635 u103 103),Z926,Z926⟩,⟨Z1755,(R Z5573 u107 107),Z1755,Z1755⟩,⟨(R u113 Z2553 113),Z6676,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3536,(R Z7333 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z141,Z3861,(R Z7569 u88 88),Z141⟩,⟨(R Z1196 u88 88),Z4864,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1975,Z5757,Z1975,Z1975⟩,⟨(R u63 Z2795 63),Z6871,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u40 Z363 40),(R Z4106 u76 76),(R (R Z7686 u64 64) u88 88),(R u40 Z363 40)⟩,⟨Z1382,(R Z5005 u76 76),Z1382,Z1382⟩,⟨Z2199,Z6076,Z2199,Z2199⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7088,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z579,Z4520,(R Z7831 u64 64),Z579⟩,⟨(R u93 Z1531 93),Z5477,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6440,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3335,(R Z7233 u88 88),Z3335,Z3335⟩⟩,⟨⟨Z988,Z4695,Z988,Z988⟩,⟨(R (R Z1812 u103 103) u107 107),Z5610,(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨(R u49 Z2591 49),Z6753,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3585,Z7383,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3596,(R Z7391 u64 64),(R u1 Z8 1)⟩,⟨(R u84 Z1024 84),Z4714,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1818,Z5621,Z1818,Z1818⟩,⟨(R u113 Z2612 113),Z6759,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3875,Z7581,(R Z166 u20 20)⟩,⟨Z1203,Z4874,Z1203,Z1203⟩,⟨(R u40 Z1987 40),(R Z5768 u107 107),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2817,(R Z6877 u64 64),Z2817,Z2817⟩⟩,⟨⟨(R u40 (R u16 Z368 16) 40),Z4314,Z7693,(R u40 (R u16 Z368 16) 40)⟩,⟨Z1389,(R Z5012 u76 76),Z1389,Z1389⟩,⟨Z2213,Z6096,Z2213,Z2213⟩,⟨(R (R (R Z3048 u107 107) u124 124) u127 127),(R Z7094 u64 64),(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z3048 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z584 16),Z4527,(R Z7836 u64 64),(R u16 Z584 16)⟩,⟨(R u29 Z1555 29),(R Z5484 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2467,(R Z6460 u88 88),Z2467,Z2467⟩,⟨Z3352,Z7239,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,(R Z7503 u88 88),(R u65 Z34 65)⟩,⟨(R u93 Z1077 93),Z4799,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1834,Z5659,Z1834,Z1834⟩,⟨(R u84 Z2673 84),Z6797,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u65 Z233 65),Z3998,Z7620,(R u65 Z233 65)⟩,⟨(R u29 Z1267 29),(R Z4953 u76 76),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u40 Z2044 40),Z5807,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2853,Z6956,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z440 65),Z4370,(R Z7732 u64 64),(R u65 Z440 65)⟩,⟨(R u60 Z1420 60),(R (R Z5032 u76 76) u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2262 60),Z6184,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u60 Z3076 60),Z7128,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4563,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R Z1628 u64 64),(R Z5534 u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2509 113),(R Z6532 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3417,(R Z7264 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3737,Z7525,(R u65 Z66 65)⟩,⟨Z1128,Z4829,Z1128,Z1128⟩,⟨(R Z1866 u104 104),Z5698,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2747,Z6829,Z2747,Z2747⟩⟩,⟨⟨Z296,Z4042,(R Z7648 u88 88),Z296⟩,⟨Z1328,(R Z4972 u76 76),Z1328,Z1328⟩,⟨Z2150,Z5848,Z2150,Z2150⟩,⟨Z2942,Z6994,Z2942,Z2942⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4430,Z7760,(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1477 29),Z5427,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),Z6268,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3206,Z7165,Z3206,Z3206⟩⟩,⟨⟨Z901,Z4607,Z901,Z901⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5555,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2526 49),Z6632,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3495,(R Z7292 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3813,Z7550,(R u1 Z104 1)⟩,⟨Z1161,Z4849,Z1161,Z1161⟩,⟨Z1956,(R Z5728 u103 103),Z1956,Z1956⟩,⟨Z2776,Z6850,Z2776,Z2776⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4091 u76 76) u103 103),(R Z7675 u88 88),(R u79 Z343 79)⟩,⟨Z1357,(R Z4992 u76 76),Z1357,Z1357⟩,⟨Z2177,Z6012,Z2177,Z2177⟩,⟨(R Z2993 u124 124),(R Z7036 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z568,(R Z4490 u107 107),Z7789,Z568⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5456 u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2356 109),Z6392,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3314 u127 127),Z7213,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨Z954,Z4656,Z954,Z954⟩,⟨Z1762,Z5587,Z1762,Z1762⟩,⟨(R u113 Z2558 113),Z6696,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3547,Z7344,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R Z7397 u64 64),(R u65 Z21 65)⟩,⟨(R u84 Z1031 84),(R Z4737 u76 76),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1822,(R Z5632 u107 107),Z1822,Z1822⟩,⟨(R u113 Z2616 113),(R Z6763 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3879,Z7591,(R u84 Z177 84)⟩,⟨Z1211,(R Z4879 u103 103),Z1211,Z1211⟩,⟨(R u40 Z2032 40),(R Z5774 u107 107),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R Z2836 u103 103),Z6887,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u40 Z372 40),Z4330,Z7698,(R u40 Z372 40)⟩,⟨Z1396,(R Z5016 u76 76),Z1396,Z1396⟩,⟨Z2243,Z6120,Z2243,Z2243⟩,⟨(R u60 Z3054 60),(R Z7109 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 (R u14 Z684 14) 16),Z4534,(R Z7841 u64 64),(R u16 (R u14 Z684 14) 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5501,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R Z2484 u80 80),(R Z6480 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3359,Z7245,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3691,(R Z7508 u88 88),(R u1 Z38 1)⟩,⟨Z1095,Z4803,Z1095,Z1095⟩,⟨Z1838,(R Z5666 u107 107),Z1838,Z1838⟩,⟨(R Z2705 u61 61),Z6808,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u14 Z264 14),Z4008,(R Z7633 u88 88),(R u14 Z264 14)⟩,⟨(R u93 Z1292 93),(R (R Z4958 u76 76) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u40 Z2051 40),(R Z5819 u103 103),(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2868,(R Z6975 u88 88),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z452 65),Z4382,Z7737,(R u65 Z452 65)⟩,⟨(R u60 Z1432 60),(R Z5038 u76 76),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R (R Z2292 u76 76) u107 107) u124 124),Z6200,(R (R (R Z2292 u76 76) u107 107) u124 124),(R (R (R Z2292 u76 76) u107 107) u124 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7133,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z4572,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R Z1654 u88 88),Z5538,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2513 113),Z6552,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3452,Z7278,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,Z7529,(R u65 Z70 65)⟩,⟨Z1141,Z4833,Z1141,Z1141⟩,⟨Z1871,Z5710,Z1871,Z1871⟩,⟨Z2754,Z6834,Z2754,Z2754⟩⟩,⟨⟨Z300,(R Z4064 u76 76),(R Z7654 u88 88),Z300⟩,⟨Z1335,(R Z4977 u76 76),Z1335,Z1335⟩,⟨Z2157,Z5956,Z2157,Z2157⟩,⟨Z2956,(R Z7000 u64 64),Z2956,Z2956⟩⟩,⟨⟨(R Z510 u78 78),Z4444,Z7776,(R Z510 u78 78)⟩,⟨(R u93 Z1486 93),(R Z5435 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2323 109),Z6284,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7181,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z907 u20 20),Z4616,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1734,(R Z5561 u103 103),Z1734,Z1734⟩,⟨(R u49 Z2530 49),Z6648,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3501,Z7310,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3825,Z7555,(R u65 Z118 65)⟩,⟨Z1171,(R Z4853 u107 107),Z1171,Z1171⟩,⟨Z1968,Z5736,Z1968,Z1968⟩,⟨Z2782,Z6854,Z2782,Z2782⟩⟩,⟨⟨Z356,(R Z4096 u76 76),(R Z7679 u88 88),Z356⟩,⟨Z1362,(R (R Z4996 u76 76) u107 107),Z1362,Z1362⟩,⟨Z2183,(R Z6028 u64 64),Z2183,Z2183⟩,⟨Z2997,Z7054,Z2997,Z2997⟩⟩,⟨⟨(R u16 Z572 16),Z4506,(R Z7795 u64 64),(R u16 Z572 16)⟩,⟨(R u29 Z1507 29),Z5464,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2361 109),Z6408,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3318,Z7218,Z3318,Z3318⟩⟩,⟨⟨(R Z960 u20 20),Z4668,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1773,Z5598,Z1773,Z1773⟩,⟨(R u49 Z2577 49),(R Z6712 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3564,Z7356,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,Z7492,(R u65 Z25 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z4741 u76 76),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1826,(R Z5639 u107 107),Z1826,Z1826⟩,⟨(R u60 Z2645 60),Z6770,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u84 Z186 84),Z3883,Z7599,(R u84 Z186 84)⟩,⟨(R Z1223 u20 20),Z4887,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u40 Z2036 40),(R Z5789 u103 103),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2840,Z6914,Z2840,Z2840⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4340 u103 103),Z7703,(R (R Z401 u80 80) u104 104)⟩,⟨Z1409,(R Z5022 u76 76),Z1409,Z1409⟩,⟨(R u60 Z2250 60),Z6136,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3061 60),(R Z7116 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u79 Z767 79),Z4539,Z7846,(R u79 Z767 79)⟩,⟨(R u93 Z1590 93),Z5521,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2490 49),Z6496,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3366,Z7252,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,Z7512,(R u1 Z42 1)⟩,⟨Z1108,Z4811,Z1108,Z1108⟩,⟨Z1852,Z5675,Z1852,Z1852⟩,⟨(R u113 Z2719 113),(R Z6820 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z277,(R Z4019 u103 103),(R Z7638 u88 88),Z277⟩,⟨Z1307,(R Z4962 u76 76),Z1307,Z1307⟩,⟨(R u40 Z2056 40),(R (R Z5826 u103 103) u107 107),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6979 u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u14 Z470 14),Z4395,Z7748,(R u14 Z470 14)⟩,⟨(R u84 Z1444 84),(R (R Z5045 u76 76) u107 107),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2298 45),Z6224,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7140,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4584,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5545 u107 107),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2517 113),(R Z6568 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3469,Z7284,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3774,Z7534,(R u1 Z90 1)⟩,⟨(R Z1145 u88 88),Z4839,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1905 109),Z5715,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2764,Z6841,Z2764,Z2764⟩⟩,⟨⟨Z323,(R Z4074 u76 76),(R Z7658 u88 88),Z323⟩,⟨Z1346,(R Z4982 u76 76),Z1346,Z1346⟩,⟨Z2164,Z5976,Z2164,Z2164⟩,⟨(R u60 Z2962 60),Z7017,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z528,Z4451,Z7780,Z528⟩,⟨(R u93 Z1492 93),Z5441,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2332 45),(R Z6356 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7202,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u84 Z923 84),(R Z4631 u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1749,Z5568,Z1749,Z1749⟩,⟨(R u113 Z2550 113),Z6664,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3527,(R Z7319 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3858,(R Z7563 u64 64),(R u65 Z128 65)⟩,⟨Z1186,(R Z4860 u103 103),Z1186,Z1186⟩,⟨(R Z1972 u104 104),Z5743,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2786,Z6867,Z2786,Z2786⟩⟩,⟨⟨(R u40 Z360 40),(R Z4102 u76 76),(R Z7683 u88 88),(R u40 Z360 40)⟩,⟨Z1375,(R Z5002 u76 76),Z1375,Z1375⟩,⟨Z2191,Z6060,Z2191,Z2191⟩,⟨(R u60 Z3003 60),Z7084,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u16 Z576 16),Z4516,Z7825,(R u16 Z576 16)⟩,⟨(R u93 Z1527 93),Z5469,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6428,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3326,(R Z7228 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u84 Z971 84),(R Z4686 u107 107),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1788,Z5604,Z1788,Z1788⟩,⟨(R u49 Z2588 49),Z6748,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3575,Z7368,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3644,Z7498,(R u65 Z29 65)⟩,⟨(R u29 Z1044 29),(R (R Z4745 u76 76) u107 107),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z1830 40),Z5653,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u84 Z2664 84),Z6777,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3974 u76 76),Z7614,(R u65 Z221 65)⟩,⟨Z1254,Z4894,Z1254,Z1254⟩,⟨(R u40 Z2040 40),(R Z5794 u103 103),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u40 Z2846 40),Z6948,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4354,Z7723,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1413,(R Z5027 u76 76),Z1413,Z1413⟩,⟨(R u60 Z2256 60),Z6164,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3068 60),Z7122,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4555,(R Z7851 u64 64),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u16 Z1612 16),(R Z5526 u107 107),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u49 Z2505 49),Z6516,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3375,Z7259,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,Z7517,(R u65 Z62 65)⟩,⟨Z1117,Z4822,Z1117,Z1117⟩,⟨Z1859,(R Z5685 u103 103),Z1859,Z1859⟩,⟨Z2734,(R Z6825 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z289,(R Z4027 u107 107),(R Z7643 u88 88),Z289⟩,⟨Z1321,(R Z4968 u76 76),Z1321,Z1321⟩,⟨(R u109 Z2128 109),(R Z5838 u107 107),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2916 u61 61),Z6983,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u14 Z478 14),Z4408,Z7754,(R u14 Z478 14)⟩,⟨(R u29 Z1469 29),Z5421,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2313 109),Z6244,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3195,Z7155,Z3195,Z3195⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4596,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5551 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,Z6588,Z2522,Z2522⟩,⟨Z3488,Z7288,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3799,Z7546,(R u1 Z100 1)⟩,⟨Z1154,(R Z4843 u107 107),Z1154,Z1154⟩,⟨(R u40 Z1925 40),Z5723,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2772,Z6845,Z2772,Z2772⟩⟩,⟨⟨(R u79 Z331 79),(R Z4084 u76 76),(R Z7670 u88 88),(R u79 Z331 79)⟩,⟨Z1353,(R Z4986 u76 76),Z1353,Z1353⟩,⟨Z2171,Z5992,Z2171,Z2171⟩,⟨Z2982,Z7028,Z2982,Z2982⟩⟩,⟨⟨(R u79 Z555 79),Z4464,Z7785,(R u79 Z555 79)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5448 u107 107),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6376,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3310,Z7208,Z3310,Z3310⟩⟩,⟨⟨Z927,(R Z4636 u103 103),Z927,Z927⟩,⟨Z1756,(R Z5575 u107 107),Z1756,Z1756⟩,⟨(R u113 Z2554 113),Z6680,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3538,(R Z7334 u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3866,(R Z7571 u88 88),(R Z162 u20 20)⟩,⟨(R Z1197 u88 88),Z4866,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1976 u104 104),(R (R Z5762 u103 103) u107 107),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 Z2796 63),Z6872,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4108 u76 76),Z7688,(R u16 Z364 16)⟩,⟨Z1383,(R (R Z5006 u76 76) u107 107),Z1383,Z1383⟩,⟨Z2204,Z6080,Z2204,Z2204⟩,⟨(R u60 Z3009 60),Z7089,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z580,(R Z4522 u103 103),(R Z7832 u64 64),Z580⟩,⟨(R u93 Z1533 93),Z5479,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6444,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3337,(R Z7234 u88 88),Z3337,Z3337⟩⟩,⟨⟨(R u84 Z1017 84),Z4696,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1813 u103 103) u107 107),Z5612,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u113 Z2602 113),Z6754,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3589,Z7386,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3613,Z7393,(R u1 Z18 1)⟩,⟨(R u84 Z1025 84),Z4715,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u40 Z1819 40),Z5623,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2613 113),Z6760,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3876,Z7586,(R Z167 u20 20)⟩,⟨Z1205,(R Z4876 u103 103),Z1205,Z1205⟩,⟨Z1996,Z5769,Z1996,Z1996⟩,⟨Z2820,Z6879,Z2820,Z2820⟩⟩,⟨⟨(R u40 Z369 40),Z4318,Z7694,(R u40 Z369 40)⟩,⟨Z1391,(R (R Z5013 u76 76) u103 103),Z1391,Z1391⟩,⟨Z2214,(R Z6100 u64 64),Z2214,Z2214⟩,⟨(R (R Z3049 u107 107) u124 124),Z7097,(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩,⟨⟨Z585,Z4528,Z7838,Z585⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5486 u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2473,(R Z6468 u88 88),Z2473,Z2473⟩,⟨Z3353,Z7241,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z35,Z3684,(R Z7505 u88 88),Z35⟩,⟨(R u93 Z1082 93),Z4800,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 Z1835 40),Z5661,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R Z2675 u124 124),Z6800,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z244 u77 77),Z4000,Z7621,(R Z244 u77 77)⟩,⟨(R u93 Z1281 93),(R Z4955 u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u40 Z2045 40),Z5809,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u40 Z2856 40),(R Z6971 u88 88),(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u65 Z441 65),Z4376,Z7734,(R u65 Z441 65)⟩,⟨(R u60 Z1423 60),(R (R Z5034 u76 76) u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2279,(R Z6188 u88 88),Z2279,Z2279⟩,⟨(R (R u60 Z3077 60) u64 64),Z7130,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z4564,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨Z1639,Z5535,Z1639,Z1639⟩,⟨(R u113 Z2510 113),Z6536,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3422,Z7273,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3739,Z7526,(R u65 Z67 65)⟩,⟨Z1131,(R Z4830 u103 103),Z1131,Z1131⟩,⟨(R Z1867 u104 104),Z5700,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2748,Z6830,Z2748,Z2748⟩⟩,⟨⟨(R Z297 u78 78),Z4043,(R Z7649 u88 88),(R Z297 u78 78)⟩,⟨Z1329,(R (R Z4973 u76 76) u107 107),Z1329,Z1329⟩,⟨Z2151,(R Z5853 u107 107),Z2151,Z2151⟩,⟨Z2946,Z6995,Z2946,Z2946⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4434,Z7761,(R (R Z507 u76 76) u78 78)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5432,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2319 109),Z6272,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3207,(R Z7172 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R Z904 u20 20),Z4608,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1712,Z5557,Z1712,Z1712⟩,⟨(R u49 Z2527 49),Z6636,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3496,Z7307,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3818,Z7552,(R u65 Z115 65)⟩,⟨Z1165,Z4850,Z1165,Z1165⟩,⟨Z1957,(R Z5730 u103 103),Z1957,Z1957⟩,⟨Z2778,Z6851,Z2778,Z2778⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4092 u76 76) u103 103),(R Z7676 u88 88),(R Z349 u103 103)⟩,⟨Z1358,(R Z4993 u76 76),Z1358,Z1358⟩,⟨Z2178,Z6016,Z2178,Z2178⟩,⟨(R Z2994 u124 124),Z7039,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z569,Z4494,(R Z7790 u64 64),Z569⟩,⟨(R u29 Z1504 29),(R Z5458 u107 107),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2357 109),Z6396,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7214 u64 64),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R Z957 u20 20),Z4659,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1763,Z5588,Z1763,Z1763⟩,⟨Z2574,(R Z6700 u64 64),Z2574,Z2574⟩,⟨Z3548,Z7351,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R Z7489 u88 88),(R u65 Z22 65)⟩,⟨(R u84 Z1035 84),(R Z4738 u76 76),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u40 Z1823 40),Z5633,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2617 113),(R Z6767 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3880,Z7592,(R u84 Z179 84)⟩,⟨Z1216,(R Z4881 u103 103),Z1216,Z1216⟩,⟨(R u40 Z2033 40),(R Z5775 u107 107),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z6889 u88 88),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u40 (R u16 Z373 16) 40),Z4331,Z7699,(R u40 (R u16 Z373 16) 40)⟩,⟨Z1406,(R Z5017 u76 76),Z1406,Z1406⟩,⟨(R u60 Z2245 60),(R Z6124 u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3055 60),(R Z7111 u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),Z4535,(R Z7842 u64 64),(R u16 (R u14 Z685 14) 16)⟩,⟨(R u93 Z1580 93),Z5511,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6484 u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3361,Z7246,Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3694,(R Z7509 u88 88),(R u1 Z39 1)⟩,⟨Z1096,Z4804,Z1096,Z1096⟩,⟨Z1846,Z5667,Z1846,Z1846⟩,⟨(R u113 Z2708 113),Z6812,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u14 Z267 14),Z4012,(R Z7634 u88 88),(R u14 Z267 14)⟩,⟨(R u93 Z1293 93),(R Z4959 u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u40 Z2052 40),(R Z5821 u103 103),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z2871,(R Z6976 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R Z455 u77 77),Z4384,Z7738,(R Z455 u77 77)⟩,⟨(R Z1434 u20 20),(R Z5040 u76 76),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u124 124),Z6212,(R (R (R Z2293 u76 76) u107 107) u124 124),(R (R (R Z2293 u76 76) u107 107) u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7134,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z796 16),Z4575,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1655 u80 80),Z5540,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2514 113),Z6556,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3454,Z7279,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3767,(R Z7530 u64 64),(R u65 Z71 65)⟩,⟨(R Z1142 u88 88),Z4834,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z1873 45),(R Z5711 u107 107),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2757,Z6836,Z2757,Z2757⟩⟩,⟨⟨Z316,(R Z4066 u76 76),(R Z7655 u88 88),Z316⟩,⟨Z1337,(R Z4979 u76 76),Z1337,Z1337⟩,⟨Z2158,Z5960,Z2158,Z2158⟩,⟨(R u60 Z2957 60),Z7003,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4446 u107 107),Z7777,(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1488 93),Z5436,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2325 109),Z6288,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7183,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u84 Z920 84),(R Z4623 u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1735,(R Z5562 u103 103),Z1735,Z1735⟩,⟨(R u49 Z2531 49),(R Z6652 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3503,Z7311,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3830,(R Z7556 u64 64),(R u65 Z125 65)⟩,⟨Z1172,Z4854,Z1172,Z1172⟩,⟨Z1969,(R Z5738 u107 107),Z1969,Z1969⟩,⟨Z2783,(R Z6855 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u40 Z357 40),(R (R Z4098 u76 76) u107 107),(R Z7680 u88 88),(R u40 Z357 40)⟩,⟨Z1368,(R Z4997 u76 76),Z1368,Z1368⟩,⟨Z2184,Z6036,Z2184,Z2184⟩,⟨(R Z2998 u124 124),(R Z7067 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z573,Z4513,(R Z7796 u64 64),Z573⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5465 u103 103),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2363 109),Z6412,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3319,Z7222,Z3319,Z3319⟩⟩,⟨⟨(R u84 Z967 84),(R Z4675 u107 107),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1782,(R Z5600 u103 103),Z1782,Z1782⟩,⟨(R u49 Z2578 49),(R Z6719 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3566,(R Z7361 u64 64),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,Z7494,(R u65 Z26 65)⟩,⟨(R (R u84 Z1040 84) u88 88),(R Z4742 u76 76),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1827,Z5643,Z1827,Z1827⟩,⟨(R Z2651 u20 20),Z6772,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z189 u76 76),Z3884,Z7600,(R Z189 u76 76)⟩,⟨(R Z1224 u20 20),(R Z4889 u107 107),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u40 Z2037 40),(R (R Z5790 u103 103) u107 107),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2841,(R Z6916 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4344,(R Z7704 u64 64),(R (R Z402 u88 88) u104 104)⟩,⟨Z1410,(R (R Z5023 u76 76) u107 107),Z1410,Z1410⟩,⟨Z2251,Z6148,Z2251,Z2251⟩,⟨(R u60 Z3062 60),Z7118,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u79 Z768 79),Z4546,(R Z7847 u64 64),(R u79 Z768 79)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5522,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2491 49),Z6500,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3368,Z7253,Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3715,Z7513,(R u1 Z43 1)⟩,⟨Z1111,Z4815,Z1111,Z1111⟩,⟨Z1853,(R (R Z5681 u103 103) u107 107),Z1853,Z1853⟩,⟨(R u113 Z2720 113),(R Z6822 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z283,(R Z4020 u103 103),(R Z7639 u88 88),Z283⟩,⟨Z1309,(R Z4964 u76 76),Z1309,Z1309⟩,⟨(R u45 Z2084 45),(R Z5828 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6980 u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u14 Z471 14),(R Z4399 u107 107),Z7749,(R u14 Z471 14)⟩,⟨(R u84 Z1450 84),(R Z5047 u76 76),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2302 45),Z6228,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7143,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4591 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5546,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2518 113),Z6576,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3470,Z7285,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3793,Z7535,(R u1 Z91 1)⟩,⟨(R Z1147 u88 88),Z4840,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1906 109),(R Z5717 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2768,Z6842,Z2768,Z2768⟩⟩,⟨⟨(R Z325 u15 15),(R Z4078 u76 76),(R Z7667 u88 88),(R Z325 u15 15)⟩,⟨Z1347,(R (R Z4983 u76 76) u103 103),Z1347,Z1347⟩,⟨Z2165,Z5980,Z2165,Z2165⟩,⟨Z2965,Z7020,Z2965,Z2965⟩⟩,⟨⟨(R Z533 u15 15),Z4452,(R Z7781 u64 64),(R Z533 u15 15)⟩,⟨(R u93 Z1493 93),Z5443,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6360,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3304,(R Z7203 u88 88),Z3304,Z3304⟩⟩,⟨⟨(R u84 Z924 84),(R Z4632 u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1750,Z5570,Z1750,Z1750⟩,⟨(R u113 Z2551 113),Z6668,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3528,Z7326,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3859,(R Z7565 u64 64),(R u65 Z129 65)⟩,⟨Z1193,(R Z4862 u107 107),Z1193,Z1193⟩,⟨(R Z1973 u104 104),Z5745,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2787,Z6869,Z2787,Z2787⟩⟩,⟨⟨(R u16 Z361 16),(R Z4103 u76 76),(R (R Z7684 u64 64) u88 88),(R u16 Z361 16)⟩,⟨Z1377,(R Z5003 u76 76),Z1377,Z1377⟩,⟨Z2197,Z6064,Z2197,Z2197⟩,⟨(R u63 (R u60 Z3004 60) 63),Z7085,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u16 Z577 16),Z4518,(R Z7829 u64 64),(R u16 Z577 16)⟩,⟨(R u93 Z1528 93),Z5471,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2393 45),Z6432,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3328,(R Z7229 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u84 Z972 84),(R Z4687 u107 107),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1789,Z5606,Z1789,Z1789⟩,⟨(R u49 Z2589 49),Z6750,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3578,(R Z7369 u64 64),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3645,Z7499,(R u65 Z30 65)⟩,⟨(R u29 Z1056 29),(R Z4746 u76 76),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u40 Z1831 40),(R Z5655 u103 103),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2666,(R Z6778 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z226 65),(R Z3976 u76 76),Z7615,(R u65 Z226 65)⟩,⟨(R u29 Z1255 29),Z4896,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u40 Z2041 40),Z5798,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2847,Z6949,Z2847,Z2847⟩⟩,⟨⟨Z406,Z4356,Z7724,Z406⟩,⟨Z1414,(R (R Z5029 u76 76) u103 103),Z1414,Z1414⟩,⟨(R u60 Z2258 60),(R Z6168 u64 64),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3072 60),Z7124,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4556,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u16 Z1614 16),Z5527,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u113 Z2506 113),Z6520,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3384,Z7260,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,Z7518,(R u65 Z63 65)⟩,⟨Z1119,Z4826,Z1119,Z1119⟩,⟨Z1860,(R Z5693 u107 107),Z1860,Z1860⟩,⟨Z2738,(R Z6826 u88 88),Z2738,Z2738⟩⟩,⟨⟨Z292,(R Z4028 u107 107),(R Z7645 u88 88),Z292⟩,⟨Z1322,(R Z4969 u76 76),Z1322,Z1322⟩,⟨(R Z2133 u107 107),(R Z5839 u107 107),(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨(R u113 Z2921 113),Z6986,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z483,Z4415,Z7755,Z483⟩,⟨(R u29 Z1470 29),(R Z5423 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2314 109),Z6252,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3198,Z7158,Z3198,Z3198⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4603,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5552,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2523 49),Z6592,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3489,(R Z7289 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3800,Z7547,(R u1 Z101 1)⟩,⟨Z1155,Z4844,Z1155,Z1155⟩,⟨(R u40 Z1936 40),(R Z5725 u103 103),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2773,Z6846,Z2773,Z2773⟩⟩,⟨⟨Z332,(R Z4086 u76 76),(R Z7671 u88 88),Z332⟩,⟨Z1354,(R Z4987 u76 76),Z1354,Z1354⟩,⟨Z2174,Z5996,Z2174,Z2174⟩,⟨Z2989,Z7029,Z2989,Z2989⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z4470,(R Z7786 u64 64),(R (R Z562 u76 76) u107 107)⟩,⟨Z1500,Z5449,Z1500,Z1500⟩,⟨(R u45 Z2337 45),Z6380,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3311 u124 124) u127 127),Z7209,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z934,(R Z4643 u103 103),Z934,Z934⟩,⟨Z1759,Z5577,Z1759,Z1759⟩,⟨(R u113 Z2555 113),Z6684,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3540,(R Z7338 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z163,Z3868,(R Z7572 u88 88),Z163⟩,⟨(R Z1198 u88 88),(R Z4868 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u40 Z1978 40),(R Z5763 u103 103),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2797,Z6874,Z2797,Z2797⟩⟩,⟨⟨Z365,(R Z4114 u76 76),Z7690,Z365⟩,⟨Z1384,(R Z5007 u76 76),Z1384,Z1384⟩,⟨Z2209,Z6084,Z2209,Z2209⟩,⟨(R u63 Z3018 63),Z7091,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z581,(R Z4523 u103 103),Z7833,Z581⟩,⟨(R u93 Z1535 93),(R Z5481 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2435,(R Z6448 u64 64),Z2435,Z2435⟩,⟨Z3339,(R Z7235 u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u84 Z1018 84),Z4702,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1814 u103 103),Z5613,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2603 113),Z6755,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3591,(R Z7387 u64 64),Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36188 ok36188)
