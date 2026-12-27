import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s21459 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117659287601196) (lf 57349) (lf 57349)) (node (lf 126455515504774) (lf 101164197019656) (lf 126455515504774) (lf 126455515504774)) (lf 123159329734800) (lf 9445872513900345000124)) (node (node (lf 756683911430455428) (lf 1130522262853320712) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131403384938639) (lf 91268994875406) (lf 131403384938639) (lf 131403384938639)) (lf 119311441764505) (lf 3408193)) (node (node (lf 114908697059465) (lf 16845668388) (lf 114908697059465) (lf 114908697059465)) (node (lf 864792845361676440) (lf 127554489745446) (lf 864792845361676440) (lf 864792845361676440)) (lf 1925351) (lf 92368640737296)) (node (node (lf 48932092846101) (lf 1130531062167699512) (lf 48932092846101) (lf 48932092846101)) (node (lf 1630279) (lf 1153049058962374692) (lf 1630279) (lf 1630279)) (lf 1135037413527748780) (lf 94568603549726))) (node (node (node (lf 2483200005) (lf 117659824472116) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999397) (lf 1153011673687425032) (lf 57728185999397) (lf 57728185999397)) (lf 16443416787) (lf 3416479)) (node (node (lf 5167751181) (lf 1130493675819008012) (lf 5167751181) (lf 5167751181)) (node (lf 35737416572945) (lf 7969885230639977381902) (lf 35737416572945) (lf 35737416572945)) (lf 1826971) (lf 3539291)) (node (node (lf 1677893651) (lf 15973179502) (lf 1677893651) (lf 1677893651)) (node (lf 1400987) (lf 127555697705016) (lf 1400987) (lf 1400987)) (lf 16443547813) (lf 98965710602256)) (node (node (lf 972878684850667668) (lf 1130537660177088582) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 7047094281) (lf 1044949469739221040) (lf 7047094281) (lf 7047094281)) (lf 16309182643) (lf 6641602578033813061672))) (node (node (node (lf 1543626759) (lf 138552156323916) (lf 1543626759) (lf 1543626759)) (node (lf 1044936279962468516) (lf 8560117987306438590472) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 119311441748167) (lf 3277079)) (node (node (lf 3154255887) (lf 16845488142) (lf 3154255887) (lf 3154255887)) (node (lf 93091568025198314593222676) (lf 9003056024455457079316) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 761933) (lf 3449251)) (node (node (lf 810731505810817156) (lf 1130531060825522212) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16980123837) (lf 130855843250256) (lf 16980123837) (lf 16980123837)) (lf 16577781927) (lf 7822131139562495524888)) (node (node (lf 855771350710796430) (lf 1130531064315183192) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15906480331) (lf 8560226107782356140102) (lf 15906480331) (lf 15906480331)) (lf 1135041812513849524) (lf 116559507521576))) (node (node (node (lf 7305658333200028598407) (lf 1130480481410842632) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739125925) (lf 9076842994153359736840) (lf 130303739125925) (lf 130303739125925)) (lf 1777753) (lf 3162407)) (node (node (lf 783713206178758790) (lf 828747553519894548) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737953542169) (lf 8560262110191096102934) (lf 35737953542169) (lf 35737953542169)) (lf 123710025179345) (lf 5829855753602429288464)) (node (node (lf 118208171532423) (lf 101165472088112) (lf 118208171532423) (lf 118208171532423)) (node (lf 1441187619047702576) (lf 17181818990) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1941613) (lf 1245208)) (node (node (lf 810742502202318980) (lf 8559919828922833928200) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1504262754050588686) (lf 8781695132953935151192) (lf 1504262754050588686) (lf 1504262754050588686)) (lf 7986683961) (lf 98967589650476)))) (node (node (node (node (lf 1138821) (lf 117659421818926) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 127552476479496) (lf 22542605918217) (lf 22542605918217)) (lf 14430150867) (lf 25636487230)) (node (node (lf 1006739467) (lf 1071941932593037320) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664260750) (lf 130851414065166) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 119311374647448) (lf 3547567)) (node (node (lf 114358941237388) (lf 2056240) (lf 114358941237388) (lf 114358941237388)) (node (lf 1564861) (lf 13288128560) (lf 1564861) (lf 1564861)) (lf 7047258149) (lf 92368640737296)) (node (node (lf 10330573028832560971784) (lf 1130538758749208632) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 14362927238) (lf 7674737338654227218470) (lf 14362927238) (lf 14362927238)) (lf 16040935654) (lf 7084360459103108497438))) (node (node (node (lf 1122437) (lf 105565196386356) (lf 1122437) (lf 1122437)) (node (lf 57728185999369) (lf 7674593206973476683784) (lf 57728185999369) (lf 57728185999369)) (lf 16443449557) (lf 3211529)) (node (node (lf 112711552835723) (lf 936833944040112140) (lf 112711552835723) (lf 112711552835723)) (node (lf 11215908654132547092496) (lf 8560262105793049591822) (lf 11215908654132547092496) (lf 11215908654132547092496)) (lf 2056395) (lf 3440993)) (node (node (lf 5704458261) (lf 16846340214) (lf 5704458261) (lf 5704458261)) (node (lf 4362575925) (lf 135252279214136) (lf 4362575925) (lf 4362575925)) (lf 7047274567) (lf 9297969740255699828752)) (node (node (lf 1302683) (lf 1130522267685158992) (lf 1302683) (lf 1302683)) (node (lf 15772262603) (lf 140753058463792) (lf 15772262603) (lf 15772262603)) (lf 8389566517) (lf 7895981175048344272936))) (node (node (node (lf 4764917767) (lf 1835104) (lf 4764917767) (lf 4764917767)) (node (lf 11745468587) (lf 8707754990291166740488) (lf 11745468587) (lf 11745468587)) (lf 135804250415303) (lf 3440925)) (node (node (lf 87420906365067) (lf 891797947900542990) (lf 87420906365067) (lf 87420906365067)) (node (lf 103916265447589) (lf 114359276273686) (lf 103916265447589) (lf 103916265447589)) (lf 16980386013) (lf 3391869)) (node (node (lf 954862087250813060) (lf 91269867372582) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1564735) (lf 129756868477016) (lf 1564735) (lf 1564735)) (lf 860201) (lf 7084306412609045069848)) (node (node (lf 8191210140077751713934) (lf 140754334449752) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15906513101) (lf 8707836089169320017990) (lf 15906513101) (lf 15906513101)) (lf 974963) (lf 7822284270745919422504))) (node (node (node (lf 2751602697) (lf 16845438984) (lf 2751602697) (lf 2751602697)) (node (lf 1062952877763674276) (lf 9395634188) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 6510288983) (lf 3309863)) (node (node (lf 44531361898509) (lf 1044920335634071572) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362543145) (lf 101166076067876) (lf 4362543145) (lf 4362543145)) (lf 141302345474257) (lf 83572547584016)) (node (node (lf 963853893275631750) (lf 114359611818032) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 141300197728441) (lf 6789149506826970382372) (lf 141300197728441) (lf 141300197728441)) (lf 139104127639757) (lf 116558433779736)) (node (node (lf 1026919682631049348) (lf 639585917098639368) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 794705) (lf 9076897081329353392216) (lf 794705) (lf 794705)) (lf 7047159865) (lf 7896017206044386557996)))) (node (node (node (node (lf 1204363) (lf 105564793733166) (lf 1204363) (lf 1204363)) (node (lf 57727649128487) (lf 17180983304) (lf 57727649128487) (lf 57727649128487)) (lf 14430134419) (lf 141304157438144)) (node (node (lf 11476787339) (lf 1130538755527983112) (lf 11476787339) (lf 11476787339)) (node (lf 35737416622125) (lf 6125057700878335901710) (lf 35737416622125) (lf 35737416622125)) (lf 1827037) (lf 3408207)) (node (node (lf 3422740499) (lf 16845946950) (lf 3422740499) (lf 3422740499)) (node (lf 2056381) (lf 15838576688) (lf 2056381) (lf 2056381)) (lf 15906709733) (lf 7084324422609508073488)) (node (node (lf 119307280507017) (lf 972886381565771846) (lf 119307280507017) (lf 119307280507017)) (node (lf 5973352519) (lf 8560262118987189125158) (lf 5973352519) (lf 5973352519)) (lf 16040902830) (lf 1294366))) (node (node (node (lf 11074183301) (lf 117659824472116) (lf 11074183301) (lf 11074183301)) (node (lf 101716168335497) (lf 891787497708060680) (lf 101716168335497) (lf 101716168335497)) (lf 16443416725) (lf 3293453)) (node (node (lf 112711552835717) (lf 1130531059214909452) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308920467) (lf 101165002326036) (lf 16308920467) (lf 16308920467)) (lf 6510321749) (lf 3162467)) (node (node (lf 83418980840614172431630340) (lf 1130494776941264932) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4094074925) (lf 127556637229126) (lf 4094074925) (lf 4094074925)) (lf 16040927463) (lf 7822284257551779889168)) (node (node (lf 156136825651220) (lf 1071971070926241872) (lf 156136825651220) (lf 156136825651220)) (node (lf 1679437) (lf 9076734934150581715000) (lf 1679437) (lf 1679437)) (lf 139104664576181) (lf 7084333443002902364200))) (node (node (node (lf 11208302727) (lf 116561118134336) (lf 11208302727) (lf 11208302727)) (node (lf 15772016811) (lf 8707800026287440527368) (lf 15772016811) (lf 15772016811)) (lf 135804116164759) (lf 3359007)) (node (node (lf 96217938927759) (lf 972862741193359374) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702591025301) (lf 135249997512726) (lf 134702591025301) (lf 134702591025301)) (lf 15101321431) (lf 3506557)) (node (node (lf 10256524826167014998022) (lf 936839992360697894) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4228243487) (lf 17181638744) (lf 4228243487) (lf 4228243487)) (lf 15638249640) (lf 7822194189957278826520)) (node (node (lf 10773348927599370633253) (lf 1130537662458789992) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 14832738445) (lf 8707908146763358076998) (lf 14832738445) (lf 14832738445)) (lf 16577872086) (lf 116559507521576))) (node (node (node (lf 92918464454791) (lf 1130494775062216712) (lf 92918464454791) (lf 92918464454791)) (node (lf 1433647) (lf 134149814779916) (lf 1433647) (lf 1433647)) (lf 6510288981) (lf 3309873)) (node (node (lf 26939175837705) (lf 891797948437413910) (lf 26939175837705) (lf 26939175837705)) (node (lf 106115288703145) (lf 127554355527716) (lf 106115288703145) (lf 106115288703145)) (lf 1153045214564942040) (lf 6346391609265000529936)) (node (node (lf 13745439023113) (lf 138004279394352) (lf 13745439023113) (lf 13745439023113)) (node (lf 140750441906360) (lf 891802890870849572) (lf 140750441906360) (lf 140750441906360)) (lf 139104127590573) (lf 6420223629252828135454)) (node (node (lf 1324114368224616454) (lf 6124994647185017716744) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 5436448785) (lf 1153055660595642472) (lf 5436448785) (lf 5436448785)) (lf 2056427) (lf 1409068)))) (node (node (node (node (lf 1409359877) (lf 138550143057966) (lf 1409359877) (lf 1409359877)) (node (lf 31339370061861) (lf 7305649318299359805448) (lf 31339370061861) (lf 31339370061861)) (lf 12544200349672429731860) (lf 3195139)) (node (node (lf 3020005387) (lf 698140415009931276) (lf 3020005387) (lf 3020005387)) (node (lf 35737416622097) (lf 8560036925811680657422) (lf 35737416622097) (lf 35737416622097)) (lf 1810587) (lf 3391829)) (node (node (lf 12013723795) (lf 16846094424) (lf 12013723795) (lf 12013723795)) (node (lf 2056383) (lf 2097200) (lf 2056383) (lf 2056383)) (lf 16443613413) (lf 95667175669776)) (node (node (lf 119309428007061) (lf 1130533262130511942) (lf 119309428007061) (lf 119309428007061)) (node (lf 5973270537) (lf 972886377069330480) (lf 5973270537) (lf 5973270537)) (lf 16577896691) (lf 112160789856286))) (node (node (node (lf 1006706695) (lf 1572928) (lf 1006706695) (lf 1006706695)) (node (lf 128105521160357) (lf 140746615554056) (lf 128105521160357) (lf 128105521160357)) (lf 48934106488855) (lf 3195157)) (node (node (lf 918828891447050372) (lf 1098963530625744908) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64325255864357) (lf 135249863294996) (lf 64325255864357) (lf 64325255864357)) (lf 6241820749) (lf 3285391)) (node (node (lf 99516071190661) (lf 891802896575283236) (lf 99516071190661) (lf 99516071190661)) (node (lf 8389107757) (lf 17181491270) (lf 8389107757) (lf 8389107757)) (lf 16577847527) (lf 116557896908816)) (node (node (lf 157234323775510) (lf 1107999867945271376) (lf 157234323775510) (lf 157234323775510)) (node (lf 100344827939109294114947084) (lf 9003056044246666379320) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104664330421) (lf 7822230227550390878248))) (node (node (node (lf 13355835527) (lf 138552156323916) (lf 13355835527) (lf 13355835527)) (node (lf 26941055082509) (lf 8781623031379431981064) (lf 26941055082509) (lf 26941055082509)) (lf 9076798002144061571222) (lf 3195173)) (node (node (lf 711647915559436422) (lf 1071941932995690510) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9002839869819446395028) (lf 7674674279463350894614) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1585320401323098192) (lf 3408255)) (node (node (lf 87421443301511) (lf 1130531060959739942) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953575583) (lf 135255500439656) (lf 12953575583) (lf 12953575583)) (lf 15906726091) (lf 7084360455804573614104)) (node (node (lf 95119098552453) (lf 1130538762373087342) (lf 95119098552453) (lf 95119098552453)) (node (lf 5436399631) (lf 8781623070961850581072) (lf 5436399631) (lf 5436399631)) (lf 7986913369) (lf 6641611587432091074604))) (node (node (node (lf 92919001325701) (lf 1130512367248523272) (lf 92919001325701) (lf 92919001325701)) (node (lf 61026049777679) (lf 8560036924712169029644) (lf 61026049777679) (lf 61026049777679)) (lf 6510288921) (lf 3277113)) (node (node (lf 10035389090457605750792) (lf 1044920335768289302) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 105565532881064) (lf 11140464678) (lf 105565532881064) (lf 105565532881064)) (lf 1594336947366314084) (lf 86871082516496)) (node (node (lf 48929945346057) (lf 1130512370469748792) (lf 48929945346057) (lf 48929945346057)) (node (lf 14228750468) (lf 8560118002699601379364) (lf 14228750468) (lf 14228750468)) (lf 1135037413930598572) (lf 92369580261406)) (node (node (lf 95668787273862) (lf 8559964864919107715080) (lf 95668787273862) (lf 95668787273862)) (lf 15034097868) (lf 14020088509751603462204) (lf 105564659515436))))) (node (node (node (node (node (lf 90119) (lf 138550008840236) (lf 90119) (lf 90119)) (node (lf 1384489) (lf 108860778528776) (lf 1384489) (lf 1384489)) (lf 1728595) (lf 9445872513899808129212)) (node (node (lf 756688309476966532) (lf 1044920334828765192) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 855780147877691534) (lf 9529851918) (lf 855780147877691534) (lf 855780147877691534)) (lf 123709622509721) (lf 3440961)) (node (node (lf 114908697043081) (lf 11141341222) (lf 114908697043081) (lf 114908697043081)) (node (lf 516157) (lf 130853024677926) (lf 516157) (lf 516157)) (lf 1990887) (lf 7084306408210998558736)) (node (node (lf 48932092846089) (lf 1130533261190987832) (lf 48932092846089) (lf 48932092846089)) (node (lf 712775) (lf 972868784883105830) (lf 712775) (lf 712775)) (lf 1957999) (lf 9297933719155262193694))) (node (node (node (lf 9463472261) (lf 1474612) (lf 9463472261) (lf 9463472261)) (node (lf 57727112224777) (lf 747672308155727880) (lf 57727112224777) (lf 57727112224777)) (lf 14295916693) (lf 3514795)) (node (node (lf 81000834017446539126980612) (lf 747682759690207244) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11215908654132681343016) (lf 8560181040999756775438) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 1728715) (lf 3318163)) (node (node (lf 3556941843) (lf 16846274670) (lf 3556941843) (lf 3556941843)) (node (lf 2056363) (lf 129754720993336) (lf 2056363) (lf 2056363)) (lf 1876133) (lf 7084360451406527102992)) (node (node (lf 7969822186296669536392) (lf 1107994370387132486) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 7047159817) (lf 1044953867785797680) (lf 7047159817) (lf 7047159817)) (lf 9224480056519836713138) (lf 94569274638376))) (node (node (node (lf 2617368583) (lf 1736788) (lf 2617368583) (lf 2617368583)) (node (lf 1044928033423917192) (lf 7674737322161552801800) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 119311441748119) (lf 3424537)) (node (node (lf 2080497675) (lf 738675560569667598) (lf 2080497675) (lf 2080497675)) (node (lf 101716973740197) (lf 10066722838) (lf 101716973740197) (lf 101716973740197)) (lf 1024093) (lf 3187075)) (node (node (lf 954846693886673028) (lf 1062939682415673380) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12685058221) (lf 135253889826896) (lf 12685058221) (lf 12685058221)) (lf 15503777959) (lf 86871619387416)) (node (node (lf 999886538786652302) (lf 1130533263338471512) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 13758980237) (lf 8707800060372300988486) (lf 13758980237) (lf 13758980237)) (lf 1103514964915290292) (lf 117659019165736))) (node (node (node (lf 1122313) (lf 698136016694919176) (lf 1122313) (lf 1122313)) (node (lf 130303739125901) (lf 1153049057083326472) (lf 130303739125901) (lf 130303739125901)) (lf 53332287348821) (lf 3211559)) (node (node (lf 1187857) (lf 891797948303196180) (lf 1187857) (lf 1187857)) (node (lf 4362543157) (lf 9076843001849941131286) (lf 4362543157) (lf 4362543157)) (lf 141302345490649) (lf 6198790635077291409424)) (node (node (lf 711652314142883974) (lf 138001057775664) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1441187619047669808) (lf 135256305746036) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 68726792233005) (lf 138548666662936)) (node (node (lf 1026919682631073957) (lf 78074452492296) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1712209) (lf 9003056061838852423768) (lf 1712209) (lf 1712209)) (lf 7852597337) (lf 7084360466799689891884)))) (node (node (node (node (lf 1204357) (lf 1425454) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 129751499767816) (lf 57727112241189) (lf 57727112241189)) (lf 16309199059) (lf 141304224555201)) (node (node (lf 9597722763) (lf 1130534357481406472) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664227982) (lf 134149948997646) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 123159866687640) (lf 3391821)) (node (node (lf 114358941237384) (lf 12349300792) (lf 114358941237384) (lf 114358941237384)) (node (lf 1548467) (lf 13959299120) (lf 1548467) (lf 1548467)) (lf 7852630117) (lf 9297915697060171284496)) (node (node (lf 84122774184073) (lf 140754334187576) (lf 84122774184073) (lf 84122774184073)) (node (lf 15436669062) (lf 7969885243834116915238) (lf 15436669062) (lf 15436669062)) (lf 131407344877742) (lf 7822230222052832739358))) (node (node (node (lf 10000375941) (lf 7822338320538517733428) (lf 10000375941) (lf 10000375941)) (node (lf 101716168335525) (lf 7969741112153366380552) (lf 101716168335525) (lf 101716168335525)) (lf 14564368533) (lf 3293449)) (node (node (lf 95117487743109) (lf 1130517865075179532) (lf 95117487743109) (lf 95117487743109)) (node (lf 1378164161628233746) (lf 8781623034677966864398) (lf 1378164161628233746) (lf 1378164161628233746)) (lf 1663131) (lf 3490145)) (node (node (lf 3556941829) (lf 2097307) (lf 3556941829) (lf 3556941829)) (node (lf 4362575917) (lf 17181376568) (lf 4362575917) (lf 4362575917)) (lf 7047274535) (lf 105562780467216)) (node (node (lf 1269907) (lf 1044949473161969744) (lf 1269907) (lf 1269907)) (node (lf 13758980235) (lf 7969885253729721565240) (lf 13758980235) (lf 13758980235)) (lf 7852433461) (lf 94569274638376))) (node (node (node (lf 4765048839) (lf 2064508) (lf 4765048839) (lf 4765048839)) (node (lf 11611234443) (lf 8781541966586139164680) (lf 11611234443) (lf 11611234443)) (lf 119311441649815) (lf 3473693)) (node (node (lf 96216999387275) (lf 1130512367651176462) (lf 96216999387275) (lf 96216999387275)) (node (lf 103916265447573) (lf 118757322850326) (lf 103916265447573) (lf 103916265447573)) (lf 14832804045) (lf 3416479)) (node (node (lf 1237015) (lf 137999849750566) (lf 1237015) (lf 1237015)) (node (lf 4362592303) (lf 130856380121176) (lf 4362592303) (lf 4362592303)) (lf 15638249700) (lf 92369177608216)) (node (node (lf 1351717) (lf 1130533264412213352) (lf 1351717) (lf 1351717)) (node (lf 14027432077) (lf 8781623065464292442182) (lf 14027432077) (lf 14027432077)) (lf 974935) (lf 105564391079976))) (node (node (node (lf 2751668233) (lf 738675560167014408) (lf 2751668233) (lf 2751668233)) (node (lf 1062944631225090188) (lf 114358605185036) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 53332287348761) (lf 3178801)) (node (node (lf 26939175854089) (lf 1130537656821645332) (lf 26939175854089) (lf 26939175854089)) (node (lf 4362543129) (lf 108862657576996) (lf 4362543129) (lf 4362543129)) (lf 141302345441489) (lf 7822104113566684741648)) (node (node (lf 963857191877664902) (lf 138002668585008) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 106115624304824) (lf 7969741127546529169444) (lf 106115624304824) (lf 106115624304824)) (lf 139104127639725) (lf 117657945423896)) (node (node (lf 1368103) (lf 8559928836122088685576) (lf 1368103) (lf 1368103)) (node (lf 663569) (lf 1153055659521900632) (lf 663569) (lf 663569)) (lf 1693418338862694456) (lf 98967589650476)))) (node (node (node (node (lf 80273610948740) (lf 112161863598126) (lf 80273610948740) (lf 80273610948740)) (node (lf 31338833174537) (lf 6125057697579801018376) (lf 31338833174537) (lf 31338833174537)) (lf 1089988771796639890) (lf 17248813248)) (node (node (lf 13624270987) (lf 140754333794312) (lf 13624270987) (lf 13624270987)) (node (lf 26941189365777) (lf 738668407435853838) (lf 26941189365777) (lf 26941189365777)) (lf 1810643) (lf 3457359)) (node (node (lf 10134659219) (lf 13959913552) (lf 10134659219) (lf 10134659219)) (node (lf 1564851) (lf 15972810800) (lf 1564851) (lf 1564851)) (lf 16443580645) (lf 7822194185559232315408)) (node (node (lf 119309428007063) (lf 1130522267014070342) (lf 119309428007063) (lf 119309428007063)) (node (lf 7047094343) (lf 8781623047872106397734) (lf 7047094343) (lf 7047094343)) (lf 131407344877742) (lf 138549069316126))) (node (node (node (lf 1220741) (lf 138550545711156) (lf 1220741) (lf 1220741)) (node (lf 128105521160359) (lf 936823494652854280) (lf 128105521160359) (lf 128105521160359)) (lf 9003002018649834406036) (lf 3457297)) (node (node (lf 774698310208405636) (lf 1062934733606715404) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 133052988022930) (lf 114359142055956) (lf 133052988022930) (lf 133052988022930)) (lf 6510321741) (lf 3178861)) (node (node (lf 99516071190675) (lf 90170355744804) (lf 99516071190675) (lf 99516071190675)) (node (lf 499765) (lf 129755660517446) (lf 499765) (lf 499765)) (lf 16577798375) (lf 105562780467216)) (node (node (lf 156136825651212) (lf 1130534362313244752) (lf 156136825651212) (lf 156136825651212)) (node (lf 59928820162573) (lf 8560262128882793775160) (lf 59928820162573) (lf 59928820162573)) (lf 134706483601589) (lf 7895990182247599030312))) (node (node (node (lf 13355786375) (lf 9298113881832055013440) (lf 13355786375) (lf 13355786375)) (node (lf 1053937981860438154) (lf 8781587002582412951560) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 135804116066455) (lf 3408159)) (node (node (lf 96217938911371) (lf 1044920335231418382) (lf 96217938911371) (lf 96217938911371)) (node (lf 6936804533563976614036) (lf 17181098006) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 15101321375) (lf 3539325)) (node (node (lf 10256777027746147745798) (lf 1130517866820010022) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 516143) (lf 129757942218856) (lf 516143) (lf 516143)) (lf 15638233256) (lf 94568200896536)) (node (node (lf 10773348923201055662084) (lf 1130538761970434152) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 15906480269) (lf 9076843028238220197958) (lf 15906480269) (lf 15906480269)) (lf 135805928259798) (lf 9298113868637915480104))) (node (node (node (lf 92919001325703) (lf 85221278351368) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941189316623) (lf 135249326424076) (lf 26941189316623) (lf 26941189316623)) (lf 6510288981) (lf 3195187)) (node (node (lf 44531361882121) (lf 936833944711200790) (lf 44531361882121) (lf 44531361882121)) (node (lf 106115288703129) (lf 129753378816036) (lf 106115288703129) (lf 106115288703129)) (lf 1153045214564942032) (lf 6420178585559972954128)) (node (node (lf 31337759301653) (lf 130852286480432) (lf 31337759301653) (lf 31337759301653)) (node (lf 15369674957) (lf 972867685371478052) (lf 15369674957) (lf 15369674957)) (lf 130307497500845) (lf 92369580261406)) (node (node (lf 96218610196615) (lf 7305586267904576503816) (lf 96218610196615) (lf 96218610196615)) (node (lf 53331750395921) (lf 1153056760107286632) (lf 53331750395921) (lf 53331750395921)) (lf 2072701) (lf 138550008840236)))) (node (node (node (node (lf 2483101701) (lf 105565196386356) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 7969732104954111623176) (lf 26940786647049) (lf 26940786647049)) (lf 102762974726248130400632852) (lf 3219847)) (node (node (lf 3020038157) (lf 10403020812) (lf 3020038157) (lf 3020038157)) (node (lf 35737416605737) (lf 972855590743572494) (lf 35737416605737) (lf 35737416605737)) (lf 1827027) (lf 3359067)) (node (node (lf 14161207443) (lf 15570526312) (lf 14161207443) (lf 14161207443)) (node (lf 1466539) (lf 108863999754296) (lf 1466539) (lf 1466539)) (lf 1941733) (lf 7084333429808762830864)) (node (node (lf 119309428007049) (lf 1071965573368102982) (lf 119309428007049) (lf 119309428007049)) (node (lf 7047012361) (lf 1044943972181000240) (lf 7047012361) (lf 7047012361)) (lf 16443662515) (lf 116558836432926))) (node (node (node (lf 1543577607) (lf 138551351017536) (lf 1543577607) (lf 1543577607)) (node (lf 128104447385737) (lf 7305739390291907379208) (lf 128104447385737) (lf 128104447385737)) (lf 65426915254295) (lf 3277077)) (node (node (lf 918828891648401540) (lf 698139315632504846) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 64325255864341) (lf 17181081620) (lf 64325255864341) (lf 64325255864341)) (lf 8389369941) (lf 3482023)) (node (node (lf 117108257235077) (lf 1130512369127571492) (lf 117108257235077) (lf 117108257235077)) (node (lf 1024061) (lf 118761215164496) (lf 1024061) (lf 1024061)) (lf 16040911047) (lf 9298113855443775946768)) (node (node (lf 157234323775502) (lf 1130538760359821392) (lf 157234323775502) (lf 157234323775502)) (node (lf 14027432139) (lf 9076843020541638803512) (lf 14027432139) (lf 14027432139)) (lf 134705544077493) (lf 98967321215016))) (node (node (node (lf 11208417415) (lf 117661971955796) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416805) (lf 9076770936559321677832) (lf 59926672416805) (lf 59926672416805)) (lf 9076770979996205891734) (lf 3227941)) (node (node (lf 783705509597364358) (lf 1130534357884059662) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857884217955877012) (lf 7969885235038023893014) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 193520556802136) (lf 3473791)) (node (node (lf 118208171548823) (lf 1071947981182058534) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226783) (lf 17181769832) (lf 12819226783) (lf 12819226783)) (lf 15906726059) (lf 105563317338136)) (node (node (lf 99517413499013) (lf 1130538762775740532) (lf 99517413499013) (lf 99517413499013)) (node (lf 7449747471) (lf 9076770976141740277840) (lf 7449747471) (lf 7449747471)) (lf 7986913337) (lf 7084333445201925619756))) (node (node (node (lf 92919001391241) (lf 936833943771676680) (lf 92919001391241) (lf 92919001391241)) (node (lf 96218744414351) (lf 891789696731316236) (lf 96218744414351) (lf 96218744414351)) (lf 6510288921) (lf 3359035)) (node (node (lf 10035389090457605734408) (lf 1071941933532561430) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 105565532881048) (lf 101166210285606) (lf 105565532881048) (lf 105565532881048)) (lf 1892581) (lf 9297870661063897497616)) (node (node (lf 48932092846103) (lf 936849887965347896) (lf 48932092846103) (lf 48932092846103)) (node (lf 15302492292) (lf 7969885242734605287460) (lf 15302492292) (lf 15302492292)) (lf 1067481769849749676) (lf 6420241643651337650206)) (node (node (lf 126455515512999) (lf 90169080578056) (lf 126455515512999) (lf 126455515512999)) (lf 14027423888) (lf 141304224719085) (lf 9298023798844391161900))))) (node (node (node (node (node (lf 1161938600137375748) (lf 7527082325669036064814) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 26940786663461) (lf 114358336749576) (lf 26940786663461) (lf 26940786663461)) (lf 5839167571) (lf 9335178535360133824700)) (node (node (lf 756688309946753158) (lf 1130531058946473992) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1071961176664260774) (lf 114358739402766) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 123709622493337) (lf 3506497)) (node (node (lf 79724123619464) (lf 16845684774) (lf 79724123619464) (lf 79724123619464)) (node (lf 516147) (lf 135251071254566) (lf 516147) (lf 516147)) (lf 1990891) (lf 7527028265980833103888)) (node (node (lf 10330428896601853558792) (lf 1098979474550980664) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 127008023044231) (lf 1044926379994775590) (lf 127008023044231) (lf 127008023044231)) (lf 7449927727) (lf 95668115193886))) (node (node (node (lf 10000343173) (lf 7527136372163099492404) (lf 10000343173) (lf 10000343173)) (node (lf 57728186064937) (lf 6789149491433807593480) (lf 57728186064937) (lf 57728186064937)) (lf 134704470319253) (lf 3547567)) (node (node (lf 95117487743115) (lf 828747552983023628) (lf 95117487743115) (lf 95117487743115)) (node (lf 11215841098488869093392) (lf 7969930266636251168782) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 2056403) (lf 3375457)) (node (node (lf 5704425491) (lf 16375832692) (lf 5704425491) (lf 5704425491)) (node (lf 2056347) (lf 130854232637496) (lf 2056347) (lf 2056347)) (lf 1892455) (lf 7822230214356251344912)) (node (node (lf 972878684850667656) (lf 1130538759688732742) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 630859) (lf 1071975465952673840) (lf 630859) (lf 630859)) (lf 2007157) (lf 7084324435803647606824))) (node (node (node (lf 4764852231) (lf 1753174) (lf 4764852231) (lf 4764852231)) (node (lf 1044936279962468488) (lf 7969885227341442498568) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 122610110881991) (lf 3375389)) (node (node (lf 2080497671) (lf 747682759824424974) (lf 2080497671) (lf 2080497671)) (node (lf 101716973740181) (lf 101165136543766) (lf 101716973740181) (lf 101716973740181)) (lf 15101305045) (lf 3219847)) (node (node (lf 954862087250813074) (lf 1130533259848810532) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16980091061) (lf 17181573200) (lf 16980091061) (lf 16980091061)) (lf 9076870068535266164902) (lf 6641584554839210524696)) (node (node (lf 999903581552459926) (lf 1130534362850115672) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 130305886871693) (lf 8781587036667273412678) (lf 130305886871693) (lf 130305886871693)) (lf 1135041811574325428) (lf 1376296))) (node (node (node (lf 22541666230281) (lf 698139315229851656) (lf 22541666230281) (lf 22541666230281)) (node (lf 130303739076749) (lf 78074720927756) (lf 130303739076749) (lf 130303739076749)) (lf 5973401685) (lf 3227943)) (node (node (lf 9346855575561) (lf 1130512368053829652) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825639465) (lf 91270471270436) (lf 3825639465) (lf 3825639465)) (lf 141302345490641) (lf 6420151563962208682000)) (node (node (lf 7895918115861830975622) (lf 108862053597232) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1441187618913452080) (lf 17181868148) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 13429788191944845590572) (lf 112160387203096)) (node (node (lf 1026915284316102788) (lf 6051171642093026263048) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 663629) (lf 9076843038133824847960) (lf 663629) (lf 663629)) (lf 7852597305) (lf 7527082324569524437036)))) (node (node (node (node (lf 1138823) (lf 7527136368864564609070) (lf 1138823) (lf 1138823)) (node (lf 31339370061863) (lf 134149546344456) (lf 31339370061863) (lf 31339370061863)) (lf 14295916691) (lf 17249042656)) (node (node (lf 11476770955) (lf 1098963530357309448) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 135249460641806) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 123159866671256) (lf 3457357)) (node (node (lf 114358941221000) (lf 16845832248) (lf 114358941221000) (lf 114358941221000)) (node (lf 1548459) (lf 14496235568) (lf 1548459) (lf 1548459)) (lf 7315693605) (lf 6420241635954756255760)) (node (node (lf 101715094462613) (lf 936857584546742342) (lf 101715094462613) (lf 101715094462613)) (node (lf 126458200121478) (lf 7969930279830390702118) (lf 126458200121478) (lf 126458200121478)) (lf 131407344877742) (lf 98966650126366))) (node (node (node (lf 11074117765) (lf 112162266251316) (lf 11074117765) (lf 11074117765)) (node (lf 92919941079177) (lf 8560036922513145774088) (lf 92919941079177) (lf 92919941079177)) (lf 16443482325) (lf 3195149)) (node (node (lf 112709673787525) (lf 972862741059141644) (lf 112709673787525) (lf 112709673787525)) (node (lf 12148170899) (lf 82473304375316) (lf 12148170899) (lf 12148170899)) (lf 9224371956932425629850) (lf 3514795)) (node (node (lf 5704425477) (lf 2097403) (lf 5704425477) (lf 5704425477)) (node (lf 532541) (lf 114362497499206) (lf 532541) (lf 532541)) (lf 7449927719) (lf 1179664)) (node (node (lf 1269899) (lf 1130531063778312272) (lf 1269899) (lf 1269899)) (node (lf 15772246155) (lf 7969930289725995352120) (lf 15772246155) (lf 15772246155)) (lf 68727329169461) (lf 9297933724652820332584))) (node (node (node (lf 9597689991) (lf 7822338327135587500096) (lf 9597689991) (lf 9597689991)) (node (lf 15772000427) (lf 7969930263337716285448) (lf 15772000427) (lf 15772000427)) (lf 135804250415255) (lf 3490077)) (node (node (lf 87420906365063) (lf 936833944174329870) (lf 87420906365063) (lf 87420906365063)) (node (lf 101716973625493) (lf 127553416003606) (lf 101716973625493) (lf 101716973625493)) (lf 16980353237) (lf 3441021)) (node (node (lf 17044108140563) (lf 891803996086911014) (lf 17044108140563) (lf 17044108140563)) (node (lf 4362592287) (lf 134154915053656) (lf 4362592287) (lf 4362592287)) (lf 128108541542568) (lf 6420241640352802766872)) (node (node (lf 29140078370853) (lf 1071984265065775208) (lf 29140078370853) (lf 29140078370853)) (node (lf 130306155323533) (lf 9002983994349209714758) (lf 130306155323533) (lf 130306155323533)) (lf 135805928259798) (lf 9298023796645367906344))) (node (node (node (lf 79790579942186610048679940) (lf 1130493675550572552) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1062952877763674252) (lf 118756651761676) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 729175) (lf 3211569)) (node (node (lf 44531361898505) (lf 10403102742) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825541145) (lf 114360215797796) (lf 3825541145) (lf 3825541145)) (lf 9445746397716005191888) (lf 83572547584016)) (node (node (lf 963857191810515078) (lf 138003205521456) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 140750441922748) (lf 8560036937906308562980) (lf 140750441922748) (lf 140750441922748)) (lf 130307900154029) (lf 123155503644696)) (node (node (lf 1324083581899038726) (lf 81372987424776) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 6510223377) (lf 1153056759033544792) (lf 6510223377) (lf 6510223377)) (lf 2072827) (lf 105564659515436)))) (node (node (node (node (lf 1089541) (lf 116559910174766) (lf 1089541) (lf 1089541)) (node (lf 57728185999399) (lf 738665108900970504) (lf 57728185999399) (lf 57728185999399)) (lf 1744981) (lf 3162371)) (node (node (lf 7453250302387237781643) (lf 698136016963354636) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737416622121) (lf 747675606690611214) (lf 35737416622121) (lf 35737416622121)) (lf 1810635) (lf 3277139)) (node (node (lf 12013707411) (lf 16846028880) (lf 12013707411) (lf 12013707411)) (node (lf 1564843) (lf 16375513136) (lf 1564843) (lf 1564843)) (lf 1908965) (lf 94567664025616)) (node (node (lf 101715094446217) (lf 1044943975603830854) (lf 101715094446217) (lf 101715094446217)) (node (lf 5436399625) (lf 9003056034351061729318) (lf 5436399625) (lf 5436399625)) (lf 1990771) (lf 7822284265248361283614))) (node (node (node (lf 1351813) (lf 112163071557696) (lf 1351813) (lf 1351813)) (node (lf 128104447402121) (lf 972852292208689160) (lf 128104447402121) (lf 128104447402121)) (lf 1761367) (lf 3522833)) (node (node (lf 918813498284261508) (lf 1130533258238197772) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1482805) (lf 118757188632596) (lf 1482805) (lf 1482805)) (lf 8389402717) (lf 3195245)) (node (node (lf 117108257235091) (lf 137999715532836) (lf 117108257235091) (lf 117108257235091)) (node (lf 8389107765) (lf 134153707094086) (lf 8389107765) (lf 8389107765)) (lf 15638257863) (lf 9298023783451228373008)) (node (node (lf 1279072875734794252) (lf 1098992668690514000) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 12249124504285802504266) (lf 9002983986652628320312) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 139104664461525) (lf 95668786282536))) (node (node (node (lf 10134610055) (lf 117660629778496) (lf 10134610055) (lf 10134610055)) (node (lf 1417261) (lf 8560262102494514708488) (lf 1417261) (lf 1417261)) (lf 9076798002144061571270) (lf 3490079)) (node (node (lf 96217938911367) (lf 1130531059349127182) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424759972) (lf 7305658333195195957270) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14967038111) (lf 3359103)) (node (node (lf 87421443301523) (lf 1130522264866586662) (lf 87421443301523) (lf 87421443301523)) (node (lf 516127) (lf 130857453863016) (lf 516127) (lf 516127)) (lf 7449976939) (lf 95667712540696)) (node (node (lf 10773348927599102173188) (lf 1130534364192292972) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 8707854109071898132620) (lf 8560262142076933308496) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16577773782) (lf 117659019165736))) (node (node (node (lf 84122371432581) (lf 137997836484616) (lf 84122371432581) (lf 84122371432581)) (node (lf 61026184060967) (lf 7305649320498383061004) (lf 61026184060967) (lf 61026184060967)) (lf 729173) (lf 3391797)) (node (node (lf 44533509398541) (lf 972862741730230294) (lf 44533509398541) (lf 44533509398541)) (node (lf 101716973658265) (lf 135250937036836) (lf 101716973658265) (lf 101716973658265)) (lf 1153045214564909264) (lf 7084261372214724771856)) (node (node (lf 48929945346069) (lf 138005084799024) (lf 48929945346069) (lf 48929945346069)) (node (lf 14295867525) (lf 1044925280483147812) (lf 14295867525) (lf 14295867525)) (lf 139104127393965) (lf 7084306415907579953182)) (node (node (lf 127005338443943) (lf 7674521149379438624776) (lf 127005338443943) (lf 127005338443943)) (node (lf 6510223377) (lf 1153052362329145452) (lf 6510223377) (lf 6510223377)) (lf 1711436585662906428) (lf 7822284272944942678060)))) (node (node (node (node (lf 1409392645) (lf 112162266251316) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128485) (lf 8560027915313891016712) (lf 57727649128485) (lf 57727649128485)) (lf 14564368595) (lf 3260675)) (node (node (lf 5167521805) (lf 16845471756) (lf 5167521805) (lf 5167521805)) (node (lf 26941055115281) (lf 1044913185855242254) (lf 26941055115281) (lf 26941055115281)) (lf 1827019) (lf 3391835)) (node (node (lf 7748434236364146507923) (lf 16846225512) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466523) (lf 114361557975096) (lf 1466523) (lf 1466523)) (lf 15906676901) (lf 7895990169053459496976)) (node (node (lf 828746454143238280) (lf 1130534361642156102) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7047159889) (lf 1062958370958917680) (lf 7047159889) (lf 7047159889)) (lf 16577880275) (lf 138549069316126))) (node (node (node (lf 2617319431) (lf 117661435084876) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160329) (lf 7674674271766769500168) (lf 128105521160329) (lf 128105521160329)) (lf 65426781003799) (lf 3162391)) (node (node (lf 1171471) (lf 698140415144149006) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 9002902902068126203924) (lf 64324987297813) (lf 64324987297813)) (lf 761941) (lf 3252619)) (node (node (lf 117110136316053) (lf 972867689868099620) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953559221) (lf 127557308317776) (lf 12953559221) (lf 12953559221)) (lf 16040911015) (lf 6420178589958019465240)) (node (node (lf 105014031999119) (lf 140754334384208) (lf 105014031999119) (lf 105014031999119)) (node (lf 130306155323595) (lf 9076897063737167347768) (lf 130306155323595) (lf 130306155323595)) (lf 1135041812513980628) (lf 9297969753449839362088))) (node (node (node (lf 13355901063) (lf 138552693194836) (lf 13355901063) (lf 13355901063)) (node (lf 59926672416781) (lf 8707908112678497615880) (lf 59926672416781) (lf 59926672416781)) (lf 9076798002144061472918) (lf 3260709)) (node (node (lf 783713206245908618) (lf 10403086356) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9002857885867424645268) (lf 8560181045397803286550) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 193520556802128) (lf 3506559)) (node (node (lf 118207768879239) (lf 1130537658029604902) (lf 118207768879239) (lf 118207768879239)) (node (lf 1581121) (lf 135255768875116) (lf 1581121) (lf 1581121)) (lf 16040943819) (lf 112160387203096)) (node (node (lf 125906229502117) (lf 76974940848136) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449698319) (lf 9076843033735778336848) (lf 7449698319) (lf 7449698319)) (lf 7986815065) (lf 95669054717996))) (node (node (node (lf 6198790635083801870468) (lf 1130517864806744072) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 131403384971431) (lf 8707754992490189996044) (lf 131403384971431) (lf 131403384971431)) (lf 729113) (lf 3350935)) (node (node (lf 79724190736521) (lf 1130537656955863062) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716906541208) (lf 114360350015526) (lf 101716906541208) (lf 101716906541208)) (lf 1925349) (lf 6346436645261274316816)) (node (node (lf 31337759285257) (lf 1130517868027969592) (lf 31337759285257) (lf 31337759285257)) (node (lf 15302557828) (lf 8707755005684329529380) (lf 15302557828) (lf 15302557828)) (lf 1135037413930401964) (lf 7084324430306089467934)) (node (node (lf 1035923583082487942) (lf 91268592222216) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 123159329734800) (lf 141304224653533) (lf 112161729380396))))) (node (node (node (node (node (lf 1106053) (lf 105564793733166) (lf 1106053) (lf 1106053)) (node (lf 31338833174565) (lf 118756383326216) (lf 31338833174565) (lf 31338833174565)) (lf 12470512451469814947858) (lf 25636552766)) (node (node (lf 756688309946753156) (lf 1130533257969762312) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1071952929991475342) (lf 118756785979406) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1008925627905638552) (lf 3522881)) (node (node (lf 936828446616682632) (lf 1269808) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1414164371881738282) (lf 17181229094) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 133056612319460) (lf 7822176171160722800656)) (node (node (lf 10330573028832560988180) (lf 1130537659237564472) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 15436792007) (lf 8560118003799113007142) (lf 15436792007) (lf 15436792007)) (lf 909359) (lf 7084333437505344225310))) (node (node (node (lf 11074084997) (lf 7896071253637961613364) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128457) (lf 7305658325498614562824) (lf 57727649128457) (lf 57727649128457)) (lf 14832836821) (lf 3178761)) (node (node (lf 112709673787531) (lf 891797947766325260) (lf 112709673787531) (lf 112709673787531)) (node (lf 11215908654132681310224) (lf 8560226076996030562318) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 1728667) (lf 3408225)) (node (node (lf 3556974613) (lf 16510050422) (lf 3556974613) (lf 3556974613)) (node (lf 9224227824150015983770) (lf 134152767569976) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7449944167) (lf 98965710602256)) (node (node (lf 972878684850651272) (lf 972891879123910736) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 876619) (lf 1099005860212703280) (lf 876619) (lf 876619)) (lf 8389566549) (lf 7527046293573482151976))) (node (node (node (lf 2617434119) (lf 138552827412566) (lf 2617434119) (lf 2617434119)) (node (lf 1044936279962452104) (lf 8560181037701221892104) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 122610110881943) (lf 3391773)) (node (node (lf 3154370575) (lf 85221681004558) (lf 3154370575) (lf 3154370575)) (node (lf 134702591025331) (lf 108861718052886) (lf 134702591025331) (lf 134702591025331)) (lf 15101305037) (lf 3375485)) (node (node (lf 954862087049461892) (lf 1130534359360454692) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16980091053) (lf 127557845188696) (lf 16980091053) (lf 16980091053)) (lf 1908841) (lf 92369177608216)) (node (node (lf 999903581552459918) (lf 1130538760896692312) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 14832771277) (lf 8560262136579375169606) (lf 14832771277) (lf 14832771277)) (lf 2023543) (lf 138549740404776))) (node (node (node (lf 1677860873) (lf 10402988040) (lf 1677860873) (lf 1677860873)) (node (lf 846771849111306380) (lf 90169349013516) (lf 846771849111306380) (lf 846771849111306380)) (lf 6510288983) (lf 3260711)) (node (node (lf 26939175854093) (lf 936833944576983060) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825639449) (lf 11006246948) (lf 3825639449) (lf 3825639449)) (lf 123709890961617) (lf 6641512492847125954576)) (node (node (lf 963857191877664914) (lf 138001997414448) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 141300197744825) (lf 747687701318516772) (lf 141300197744825) (lf 141300197744825)) (lf 13429720636300764741676) (lf 7896161310237346398232)) (node (node (lf 1026919682362613892) (lf 6124958618387998687240) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 6510223437) (lf 1153049062452035672) (lf 6510223437) (lf 6510223437)) (lf 7852466233) (lf 7822230229749414133804)))) (node (node (node (node (lf 1204359) (lf 7822284274044454305838) (lf 1204359) (lf 1204359)) (node (lf 26940786663433) (lf 135249057988616) (lf 26940786663433) (lf 26940786663433)) (lf 16309215443) (lf 17249042624)) (node (node (lf 13624254603) (lf 1130537656016338952) (lf 13624254603) (lf 13624254603)) (node (lf 26941189365801) (lf 17181032462) (lf 26941189365801) (lf 26941189365801)) (lf 190221686292554) (lf 3359055)) (node (node (lf 1543675923) (lf 13288824902) (lf 1543675923) (lf 1543675923)) (node (lf 1548443) (lf 15570108464) (lf 1548443) (lf 1548443)) (lf 7852564517) (lf 94567664025616)) (node (node (lf 101715094462601) (lf 1130517868967493702) (lf 101715094462601) (lf 101715094462601)) (node (lf 126458200121478) (lf 8560226090190170095654) (lf 126458200121478) (lf 126458200121478)) (lf 16040935598) (lf 117658348077086))) (node (node (node (lf 1155205) (lf 116560312827956) (lf 1155205) (lf 1155205)) (node (lf 128104447402149) (lf 9002758780282980319240) (lf 128104447402149) (lf 128104447402149)) (lf 14832803989) (lf 3244301)) (node (node (lf 112711552868493) (lf 1044920335097200652) (lf 112711552868493) (lf 112711552868493)) (node (lf 16308936883) (lf 9932505108) (lf 16308936883) (lf 16308936883)) (lf 1810525) (lf 3539297)) (node (node (lf 5704687637) (lf 747687708499165220) (lf 5704687637) (lf 5704687637)) (node (lf 8389140541) (lf 118760544075846) (lf 8389140541) (lf 8389140541)) (lf 6912794663) (lf 138548129792016)) (node (node (lf 156136825323532) (lf 1130533262801600592) (lf 156136825323532) (lf 156136825323532)) (node (lf 128656552321162) (lf 8560226100085774745656) (lf 128656552321162) (lf 128656552321162)) (lf 139104664576213) (lf 95668786282536))) (node (node (node (lf 10134560903) (lf 7896125303430559924288) (lf 10134560903) (lf 10134560903)) (node (lf 11745452171) (lf 8560226073697495678984) (lf 11745452171) (lf 11745452171)) (lf 118211661586583) (lf 3522845)) (node (node (lf 96216999387271) (lf 1130517865209397262) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702591025317) (lf 130851950936086) (lf 134702591025317) (lf 134702591025317)) (lf 16980353229) (lf 3473789)) (node (node (lf 47830836387863) (lf 1130512369261789222) (lf 47830836387863) (lf 47830836387863)) (node (lf 532543) (lf 135254426697816) (lf 532543) (lf 532543)) (lf 128108541542568) (lf 94568200896536)) (node (node (lf 10773132750418941878276) (lf 1130534363923857512) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 15906611405) (lf 9076770970644182138950) (lf 15906611405) (lf 15906611405)) (lf 16577872102) (lf 112161460944936))) (node (node (node (lf 84122371432583) (lf 747682759421771784) (lf 84122371432583) (lf 84122371432583)) (node (lf 1062952877763625100) (lf 129751768203276) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 5973401625) (lf 3244337)) (node (node (lf 44533509398543) (lf 738675561106538518) (lf 44533509398543) (lf 44533509398543)) (node (lf 11511056563710483300376) (lf 118758262374436) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 1013431976714764496) (lf 6198817656675055681552)) (node (node (lf 1253401) (lf 127553751547952) (lf 1253401) (lf 1253401)) (node (lf 140750441922744) (lf 9002758795676143108132) (lf 140750441922744) (lf 140750441922744)) (lf 139104127590605) (lf 6346436652957855711262)) (node (node (lf 10847144907794660253702) (lf 82472499068936) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 6510223437) (lf 9076897090125446414440) (lf 6510223437) (lf 6510223437)) (lf 2056435) (lf 117659287601196)))) (node (node (node (node (lf 872488965) (lf 117659421818926) (lf 872488965) (lf 872488965)) (node (lf 57727112241161) (lf 6789140484234552836104) (lf 57727112241161) (lf 57727112241161)) (lf 64327135158293) (lf 3187075)) (node (node (lf 1155085) (lf 698139315498287116) (lf 1155085) (lf 1155085)) (node (lf 26941189333009) (lf 7969741115451901263886) (lf 26941189333009) (lf 26941189333009)) (lf 2056413) (lf 3342675)) (node (node (lf 14161191059) (lf 14496784472) (lf 14161191059) (lf 14161191059)) (node (lf 1564827) (lf 16509747248) (lf 1564827) (lf 1564827)) (lf 15638241445) (lf 9297933711458680799248)) (node (node (lf 119307280490633) (lf 1130531063107223622) (lf 119307280490633) (lf 119307280490633)) (node (lf 7047159879) (lf 936857579513495600) (lf 7047159879) (lf 7047159879)) (lf 7986896979) (lf 105563719991326))) (node (node (node (lf 1105927) (lf 116561118134336) (lf 1105927) (lf 1105927)) (node (lf 101716168319113) (lf 1044909887320358920) (lf 101716168319113) (lf 101716168319113)) (lf 65426915254343) (lf 3178773)) (node (node (lf 918828891648401546) (lf 1130534357749841932) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 31339638464533) (lf 129752305074196) (lf 31339638464533) (lf 31339638464533)) (lf 794717) (lf 3244397)) (node (node (lf 117110136283283) (lf 828752501791981604) (lf 117110136283283) (lf 117110136283283)) (node (lf 499757) (lf 135253218738246) (lf 499757) (lf 499757)) (lf 15638257831) (lf 112159850332176)) (node (node (lf 1302559) (lf 1130537660848177232) (lf 1302559) (lf 1302559)) (node (lf 12249052440094493458444) (lf 9076770962947600744504) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 139104664461493) (lf 7084360464600666636328))) (node (node (node (lf 11208351879) (lf 138551351017536) (lf 11208351879) (lf 11208351879)) (node (lf 26941055131661) (lf 8707836055084459556872) (lf 26941055131661) (lf 26941055131661)) (lf 8191327264458147414166) (lf 3178789)) (node (node (lf 6420178585566483398790) (lf 1130533258372415502) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002857885867424759956) (lf 7305739397988488773654) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1843297) (lf 3383707)) (node (node (lf 118207768879251) (lf 1044926383417786406) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953575599) (lf 134155988795496) (lf 12953575599) (lf 12953575599)) (lf 16040960235) (lf 98966247473176)) (node (node (lf 99517413531813) (lf 1130537662861443182) (lf 99517413531813) (lf 99517413531813)) (node (lf 7449747527) (lf 8707836094666878156880) (lf 7449747527) (lf 7449747527)) (lf 7986913385) (lf 138549740404776))) (node (node (node (lf 92918464454789) (lf 891797947497889800) (lf 92918464454789) (lf 92918464454789)) (node (lf 61026184060943) (lf 7674584201973245181964) (lf 61026184060943) (lf 61026184060943)) (lf 794713) (lf 3424565)) (node (node (lf 44533509398537) (lf 1130522263792844822) (lf 44533509398537) (lf 44533509398537)) (node (lf 106115288604825) (lf 17181212708) (lf 106115288604825) (lf 106115288604825)) (lf 1153045214430691536) (lf 7822131135164449013776)) (node (node (lf 31337759301641) (lf 138005219033136) (lf 31337759301641) (lf 31337759301641)) (node (lf 15302557900) (lf 140748494602276) (lf 15302557900) (lf 15302557900)) (lf 1135037413930598604) (lf 7822176178857304195102)) (node (node (lf 127005338427527) (lf 7969669054559328321544) (lf 127005338427527) (lf 127005338427527)) (node (lf 123709085556881) (lf 1153056760912593012) (lf 123709085556881) (lf 123709085556881)) (lf 1711436585126035516) (lf 7896071249239915102252)))) (node (node (node (node (lf 2483134469) (lf 116560312827956) (lf 2483134469) (lf 2483134469)) (node (lf 31338833158153) (lf 9002749773083725561864) (lf 31338833158153) (lf 31338833158153)) (lf 134704738771155) (lf 3326211)) (node (node (lf 3020005381) (lf 738675560435449868) (lf 3020005381) (lf 3020005381)) (node (lf 35737416605713) (lf 7674737325460087685134) (lf 35737416605713) (lf 35737416605713)) (lf 2056415) (lf 3473755)) (node (node (lf 1220629) (lf 15838961772) (lf 1220629) (lf 1220629)) (node (lf 2056371) (lf 118759604551736) (lf 2056371) (lf 2056371)) (lf 2007269) (lf 95667175669776)) (node (node (lf 972861642219094152) (lf 1098987171132375110) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 5973352457) (lf 972891874627551280) (lf 5973352457) (lf 5973352457)) (lf 16577880243) (lf 6420241649148895789096))) (node (node (node (lf 4764803079) (lf 1671244) (lf 4764803079) (lf 4764803079)) (node (lf 828755251310133384) (lf 7969822176946659196936) (lf 828755251310133384) (lf 828755251310133384)) (lf 65426780905495) (lf 3211543)) (node (node (lf 2080514063) (lf 10403037198) (lf 2080514063) (lf 2080514063)) (node (lf 93091568025198314593337364) (lf 9002947938064399990804) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 8389369933) (lf 3408249)) (node (node (lf 117110136283269) (lf 1044925283906158628) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953559213) (lf 129756331606096) (lf 12953559213) (lf 12953559213)) (lf 16577781959) (lf 86871619387416)) (node (node (lf 122606218043535) (lf 1044953871208480856) (lf 122606218043535) (lf 122606218043535)) (node (lf 114912724082829) (lf 7969930297422576746566) (lf 114912724082829) (lf 114912724082829)) (lf 1135041812513980596) (lf 105564391079976))) (node (node (node (lf 13356032135) (lf 698134917183275016) (lf 13356032135) (lf 13356032135)) (node (lf 59926403915789) (lf 9003056017858387312648) (lf 59926403915789) (lf 59926403915789)) (lf 9076798001593970114710) (lf 3309861)) (node (node (lf 783713206245908614) (lf 738675560972320788) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1515577) (lf 7969930271034297679894) (lf 1515577) (lf 1515577)) (lf 193520556769360) (lf 3539327)) (node (node (lf 118208171532435) (lf 1130538757541249062) (lf 118208171532435) (lf 118208171532435)) (node (lf 1441187619047702584) (lf 135255903092846) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 9224444023324234301610) (lf 117657945423896)) (node (node (lf 125906229436549) (lf 6124949611188743929864) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449665551) (lf 8707908156658962727000) (lf 7449665551) (lf 7449665551)) (lf 7986815033) (lf 9297942734051098345516))) (node (node (node (lf 684626317392527492) (lf 972862740790706184) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 131403384971407) (lf 7674521152677973508110) (lf 131403384971407) (lf 131403384971407)) (lf 123709622509781) (lf 3375425)) (node (node (lf 114908697059469) (lf 11007123492) (lf 114908697059469) (lf 114908697059469)) (node (lf 105565532782744) (lf 118758396592166) (lf 105565532782744) (lf 105565532782744)) (lf 1990885) (lf 6420223621556246741008)) (node (node (lf 48929945329673) (lf 1130522266074546232) (lf 48929945329673) (lf 48929945329673)) (node (lf 125358554316932) (lf 9003056033251550101540) (lf 125358554316932) (lf 125358554316932)) (lf 9298226494919463764140) (lf 7822194193255813709854)) (node (node (lf 126455112851590) (lf 9127198728) (lf 126455112851590) (lf 126455112851590)) (lf 15034097808) (lf 9445872513900345131228) (lf 116559775957036))))))
set_option maxRecDepth 524288 in
private def p21459 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x350a6a5c00901b507ee2a081fa8d331b2c34c4d49856a04c26a3c05d18c5351602f8c6299cf045c256442f885e339a6a1c52b03e1350602d8cd09a7f00cc0094d3d80b20e3a69dc559095934ae0ca8d2a9a7333040364cf3808e33ca69bc4cb086534d629a8d3380a60e2a35ac6c50d6934c633082a49a5f00440704d2d832e34ae01280828cf714542158d0c860f1b5c33d83069a5314d45744d278a66153c27f85ce9a4b16642e74d238316020a335c5330a990a9e0f782a70cc319ac330463d8a6e08d468b42cb8d8618f2162c2cb058a0c9a690c5550acd347e01783d306f534761e88d1b878612b268cc5351a2f14542a74d158aae15ea647c18d191d344e32386529a2309441934d0f8b321732686c03306f9342e29781f0992314dc6484d0984e20382683c0070a3e10a41be4d058856050a221c447088612b222ec27503dd116e22d849b08b931d602f8c749a071204680c40908b133fe28f8429196929de00d801714ed18ae351862a99fb06440278082871b14fc029838c99f7144c2a74cf98016001c0b14cf7800e059267ac52b008e07c2679c10f02e607c40a986670c831ae43204cf1847a021216ec05907150b6616e830b05b133be26284d109dd316e02f8c5a99db056c26a845895d314542a5416b82d62ac40bf8b1e82d705f40c18ab482cf05ac007816695772aec5748af1043e2c82574c22304522ba255dca09140208844fd475996ca2bdc15e8aba8c070d3430145c585da0ba43ac45c18b822ad458f8173159517062e08ab102f62ab22e0c18102ea2b122c0c5c509fe17022bec58109fa15f2675c60f09e933a629181e899cf108c256458b8aae162a672c08b0165338e2cc85be99c3166466fc51f0b7d33761ad820099b7044c0b24cd989f613f42c54cd7803e097c0e94cd58116035a2eac5ed0c2117462e885030ba9334e2ba860c8ceb06a433a84ac99a3150410044f786ae319a27ac4f7092213d2667c4d309dd333604580b49997102c2d14cc981160362663c24b00252fa62988588977b0d5c1b54bb7977a17942f18bb6977b2ef42f48be8998b14ec2c44bb38bb617645d94cc3861e0c841334cc18b22189a65fc11b0886104a65ec2310a7a01440fe4cbb846e099a394ccbb0e52169c3924cbb8b5216ac39d46bd883a32d232cc6590d8a18a2337c6bd0cdd19ae361866a9973003c00880d892ef175c4bb487987420e4c43c4cb784920a0a65ac02906f9167628385ef0b3a12b2659c5310a991b2617588388c431b2431086a709b532c66588cb3160208145784cb3843a08445724cb195ce2c3c1058af8995f013c03f4cad85061632655c5310a9532a629e8506994f18bc32d4ca58492024406b4ca3994603d40738a84994729940778a6a994316e43004c9f8226050a05dc3a509660eda05bc0b7001202ea301c60309b532761a880c70375326e2da85af0a0d326619c85630bed1a1626e860386c20dc635586ad0d0907160d481c48293133c3014145828a002c0a4436f804e1484167823703cd021e1b8830906dd021604380070109186e01983788c33001430d861888a701742294c9789ba32563048c658daa1a92321c6c10c85114e2298c64992714541bb4c91846607fa5eec50903a510b6210842d09592f6e29b81fe9763024413d80d6975f2f6c5d68baf0bba2ec25edcbdb17aa17845ee4bdb8bd2177c5ed4c8f822605a233cc6b90cf1323601a8012991710242564c898492099a31cc6c50c71236646d88d90959321e291803506f5321636286589907112c1c44c818a6a0e2a63fc115064d02560d6809498fb14ec63dc543050931e60ec801298db00440b6465198da194236dc58305111a4e36d869298ef155c2c44c758a860e2a639c54103fd31c608c816298df044c0b14c6d8dae1a92635c1350276004a634c5050b7d319e124828898cb14fc1c74c638a860e3a630c543040118be35e862e8d1f1b5c347463b8d7218ea35bc6bd0d6d317e2cc85bc98bb17b43014c5b8a8607fa62cc6470d4d315e60686a698ab0cfc6164c53835206b406c4c518b520cd42fa4c4f85be0daa626c2490509312e299854a9893144c2df85030a95311e27d85ce8aa7154c2f185e5163d154e59085e7168d15462a884fb0aa531165938b4d0bd22d5a621c5030a0a1622620c4fb09fa162261fc3650da130f60d985f7012e15846164c3b8a72173a61cc5310aa130de3038c358daa1b1a619c33f06d530861998c2098630cfc617c2f706d52ff61798bfc985b09241364c2b8bb6176458f4c29875612b2613c5ed068e15d43024c258bb2175c5a34c23809a020400480d89843130c2d485f4983f1a04323c6cb0c8d30760eb834304cd19d608d81c488cb1b2c33a441b88ca101420d4c1b8586305a60cc1b10bea047c2d28432982f09241a18326982b130c0d84c13898617d2358c13d034d1a1e289854a8c4b147c1be45918d8619822c7c58f0a02164206fc5390b21037606e800d01bd185e312868689f3185c35884f88db71aec36d4c118226004a0e3c1a9038d303e2048432981b1b2c3644c0b8376302633f8c078dae1942602c1bb18071b7432ac6ad0ca91b5636b86d49803025c1364bff85e22ff619e836a8c9b0d0c13446238daa1b5c33f43658c4619321b1c36506060d8a5fdc4b7065a06c25fcc34d0371157e2af83210959) (ReplayFast.packedGroup 6 0x1e4432a82df067e20fc411884310160e9419a85ad025e161c06383e10d22191c23281b50582025c0e582668d1f025c2b0826c8cab107c2748087098a139c1798dd916a1107e1dc83f707c6107c32a84eb09ca1b3c261883f10461e441d28c5106b21b1c356868f017a034440c83e09be7161c30446cf89860d543678823108a314461bc5cb186d1b3e261883f10460e9462886c70daa1a5430486070806160c2c385c71016116422a835704920a1402e838b03ea316a32ac41f07720cfc1fb8bcf1aee021c32a858f0ec20bdc2a886ce8cab0cfc1b68349062a163c32a80869bdf049c0d8465582de17cc32a82fd047209a428885770a02152a32ac79116c22d6c58c8def0ca6195460686dd1826175c3034def837609dc405441f883e021c17883b9067e2f3c2a8858f0d9f2d845ad85490d2f161c3da441f883e0ee41fb83e309d6139434b8843074a169c36746938c121a4c1f046cf897e1b3a6e7c2db063609a234bc3a5097e37bc36c86531be637d421984030d2e373a6fac13f026e37d43c883550c1232740dd8583101602f427b4df586b20714356805504dd37ce25f85a50d9f304c367868d1b9f373c2b083b49bdf303434584bf067617dc2b08dcf990e0edc04b826a883f0fdc41f43b987ee0f8c20f860b10960ee441f4bf58976169c2fa43b9897e1fc464c86cf0d1a158c25f83a5077114162d38c12883f107c19e83f7179e141426286890b1e20fc42583f70a0a131420f833d0d122f3c2be87f10ac62fd2282c3f7083e141427384c9010e0bcc1788dd90aa2373a282c3f7083e0cf45e785051bde20fa6f8cc350be937be6f7884b0ac61fc26f7c57d0b1e2fd65fa88198b0e202a2fcc5871031141619e86010b6e0dda20fc3f70bf2132430583410c02317428c857b0a0a14042ac85c3099217b42e78de5070e21142e5841e979f0d5c1b6441f8706268c20f84e108da2f3a6e9c3570511107e278841f095917e61fb883f10961fc441183390ac612fc1d283e30b52374c2fc4de589a237926f6c331097202846f5c12f036937a606886ac9bcf121426284f09bcb11fc2784de3804e020a6e8c07b02091b4629f8d3286cb0cd462881270da20d940d84dcf8afa378c5a38dcf1ba2158c5a44de38fae15245a34de1875e12b26efc267049a15da6eec4331bb700cc35d4dd988fa11d43b44dc1806237026ebc5190b7e375628285769ba71b3c34683b981420ee26e8c5490f9d373e2a487aa9b9b031c40c4ad5818e1ed24f8c05d0711012656a8dcd009601244f84dcd95aa289c02389f295ab00ec01e803f15a9336e0c58cda8dc31b9406386e09b97145c6e4c02703c9371e01c80eb00d9304602a8c109b8b022c05c4dc3822a0aca697c0551a5e05b26e0c117028136fe02c8d549b7b148c6af426380ae098a6ddc2b7039d36b62918dac9b73086c28782bd00da19640ea4da38062368a6dbc4d5038d36d602d81fe9b670f9c3b64db1805e0de26cbc5091b2d36be291803506fd318e2258c629b5b00d41be4dab888a1104256465d8cba07526d4c3cb1999369e215861a9b4b14546af493b806624ea6afc02f1abd1a5e346869697b708bc5ed445d8a5a11726d1c2390a2e368616681e69b3f017c6404d9d8a6a0b7232ec65d026118ee31d86669b37080c2a8454f8a6e153a6ccc0510105352e0808d4b00fd32be0c88cae9b2f007c12c81d29b2b14840f34d93892211626c8c3431859363e09e8c0e9b1b055c08e4d8b809e063c0414d8986ae2ffa6c3c49b09dd361629181e6829b053430a4d83867e0dac6c0c31504d935fe29181e49afb014c040465d8c761972351c0290101156e29e820084c70a04351408d84c6156c0464d7b84a2141a6bcc43106fd094e2808576811b02341294d7786b20db23b5c47b08d21daa6bac5311ae714442a64d71899217fa6a1c0471a8535be09b811c9adb09cc0f74d6b846a020a6b4c0291acf14541bd4d6586b20702687c08f0169342e2998d0e994312742774c4589a6070a5d9c10f003a022430c493b8862189236bc05307111a7e029869e8d970eac04a46c5927224ec25646c3808609cc29581ee871f14ec1c746c18a22152a35dc51b06f51ae66208caa8d5b134c0e346ab8a6231da351c53d03f91a8631d80048d3f14d41c7455f8be2157a2a9c55318891a760258d0a8d37175c5d946898bda328205dc3e70175193e344864e8c6b1a2431a467d8d5a1aaa30fc67d0c3d18c635186308d1b1aec34646338d7618ca33bc6c10ced19ce36586728d171b2c34546958dae1a5230ec6b90c390aae36282aa8c5b1b1431646158d861852247c6a1091d1a5e34f848e8d2b1a6c24746738d3a123a203c697080d187634a8406855719cc15540058c3a001230ac6150009187e30f80049ac714ec1c34cef88fe33ba678c19b19e1332e2f78cca99af143466b41498bda0522619c3571865320e02e8c829763015c5d8411d835604722d1c5ef0b4518062f686008bff17b42ff41c38352070a0e4c1a9039107060d481c08c0b17b43024c138676304a6b0c05b18e5324602d8c9098c3017c6304c27899e309a6afc3cb06f53576140858e9ab7102422a426f8192004a135c26b061a09ba6acc11f0341355e0298d558a760e2a1c6c4490719347e28d8d1e9aa708c46a8c0511a9f14f40ff4d4d80a208c46394d43842a)) (q (ReplayFast.packedGroup 6 0x225442f888910d621ec12c821d1b2e03d432d866f1c8a0a944318271021a035a44ac1ab035a0e8c11383a10736393c4d388a914ee26c4576898d04b2365c32d865f0cde18ac152827512a2318c00988f30066219615b88e6900b241c0908321061e256c133886507460e6c40288ad113e229c00d851b0792376c1bb8c7b112e10a47248895117200e46dc816f02e22262402c88d124231ec1138805127a230c468480598f6089c187831d0a3619641e4803306ee10a416d880511be22ec461c2591b2e22cc722480586420c5c63d828901e2005c113899f04b2230c044803904ee02844028d41024e395a4cfc017044e267c6428d151186022401c82770fb235060918618933f03c400b86290cda0adc72282a5117a318c462488d81e2005c11384ab0942126425386c51336264412c8d970a3619641e4803306ee196c32f88e3085219bc315899f054a0adc2eb827104ea23c44d18d4112992196187832112b6099c4838121063a217c444886b04b208746cb865b0cde39144318c7b10ee0e5c43f851b0cb20f24019837710ca10a444682db057a1faa63dc321062e06b40d480e118f60b7272bc62900d932a628d8ca89cab0f24452c42906ed226645288989c9f03dc07888a89c9303ac07888949c8704346294d15843a365a654c3c91a29250e01881469273155c65448ef841624ca452c1ab0352112c0b248a383b6099a32cc51b0b2b0f241bd454f8a2a153a27cc65900d904864838121123d0ade01d817100d907be04480e70145048672681210052219a090c89b056e393427c8595007e04841cd88d31c9e09c41408957041e14bc0f78663190a335c01a893e824300fc078801501120e6c01a8033127e23a410d8cd70cae197c30a862b024201b22cacd5501e209744ca82270b2a198c33682a504e2393c46486c30ab625322cac4ab0356128424c84a7035a321466b8c8d0d89157e2af898d073e26422afc3950732269a27cc6b9056f12642558e4d0942129c2af8321062e0adc14284f90406228c10d8227063a129c01a8595127d228e27c820306420c5c15b82850932128425584a70abe393418e8e531146087444185958a6e1454639850719f6168a27cc321062e0adc14482711c9a06b40d484f90b2a2294014885e9167321433648a584ba0a943368c8519ae228e01a802910d513e61908317056e0a1414482711c9a00544ad88b309f214340e9865b0cde0a9419083171c860a222cac0e301b116162a182dc89f3005425584a10932129c459889f01e213e415286710c5600cc46f859500da00fc2c24595835606a40b7817102c623ba15bc95b056e23fa2c2c2dd0d8913e62a1853712720e6c49f42b79ca6256c15b82031c92086c10e81fd0a6e220a15bc2b712b624844598cd70cb619bc72281ad0352038445f42b79ca60c3c190826d1c9a256c49088b30932128425584a70abe005444f885f0a1a086c0e986570b22250c15b88a3007a117215bc555113e143400a821b03a6195c72a88af0a6e08cc452889f061e0c740198515112e0b4c28382b70b2a1f642c284f89cab0e6c63088a692870c3c190826d035a06a44a1879e9ca700a47264e4584ee039c152495b835a06ac646494384ee038444a48b392863914459494384b209744a148c5918a09dc139895a918b12ac2508499094e2314728c27511b1393e0d681a901c139360d581ad0025392e1a6835e9c933924102821b10dd3926497820f10d5391e723821d042224ba723c93f040a255a722c25b113d390e0718c528d1313341a286889c8302840d9455d8be215742564e3f896e37ba0b0c15f02c2004a71ec4b70ce538ee12782889c7316c42db85069c6f140c27d85c29c6b12dc7114e3389aa056c0e14e3189aa056c0e24e2f896e388c62c84da9c5b0fb425b8e231c57316426e4e29817e0fb40dd865109bd18d631a86ae9c4f06ec712c65109b5388e19b809b03653736038810a85170c3418481f31b990a1e1458315050d388620286949c3f134424184ee9c1f13247074e1d896a314270dc411023938661ab8c2e989f0d5c6274e178682182c1b64e1586aa1822709c51d03c91a4608f86909c230d5c5fe4e0f8c1631726e1c59f1b852f3e19e8bce8db702f436d4de5898a3792706c1e30a4214743024e0b85e6021a64cc4bf1931382626884f29c0f01d40864e058b96380e1a786068a0b1b4c2824e018daa37fe1aa8d769bfb0fdc26384ee9bf302ac6fc4dfb8a6e152a6fcc0a5002537de1fb80af0aea1a2a6fac51b06f937a625183d48d9b0fdc057810c866b0cd43664de38a3e0dea6ecc40d02392e161048b849b9b033c1414d778b96181a650c2670a3a079a366c2bf0cee1b342fa485985ee01cc0d248198676130c2b085f68d9f0cfc5e746938812115a348c5a505ad1a3e268848309e11a2e65083d48cab0cec2fb45f987f613d22d6c04d01c112be084810d04ce0134232c2371bc5107e057826c87c312ec62843b986822f3a1dac35b1bd10b0629f8386836b0fdc1f183b9067e06d4160883f10960e943058c5d09822f3c6bb856110161e44063858707c21a4434583b4876f0e9434942c1836a0ee419f83f707c612bc27484c91aee2f3c1b688590f3a17e418a83a51b9a0f84348868b076a1a3c1db41b587720cfc1fb83e3083e12bc27484c51aee2f3c043836d062a) (q (ReplayFast.packedGroup 6 0x8dc16b46c1809a22fc08385950cd601440278037039e247c1c9895111e6146c65a8d1f0d8610ac45486631766239a335c965072625a22cac4f9123d041e083891a8abf19ac4b44107923e14446fd891f0a2232ac00b81cf06420c5c14281070abe19a402688c50e0a165436088658b5e0c84187870d0dfe08ec13345958b5e0c3c18b82550aa201c411e85948d8301c42a84669802e219a2afc91f0957347c001410790e6394c02fc96512e601341ef88c6802f247c02f86c1123e017c355891f114e223400b86590abd005e48f88a7111a22bc1908317050a241c02f8063039e22ec68f867b000616bc01b84ab020e015444c86690c56219400b8019112d226622e88ad072a2532432c865072a238c15b88f090cb219447944ab8352037444c84ab07be263245dc91f114e1962457c99b072a19644d8488d923e223402f46c18a6e1b02453c007113700bc00146e7825e04a4373488d8a6a1b0243fc02d0025017e02f87059a3e247a313c02f0171162e0038c5280bf017c48f858b0c4e26541d088771319189e1cd8003000e189c48f458b80be247c6618003000e226c2c5839b0c4f19641ca89aa8b17265445383a107462634654888c80bf16bc0018063039e017c02c858b0486189c08387088c4f000c0038659123d162e48f887700c6000c02f858b048a016402e8037000e16bc382862711a60e844664627839e247c43f83a1074623cc45489511bea269c00b8273085622ec4738627056d21fe45788f912ae01b44d58017073e22ec4df862710fe0adc474470592de0e844b4458b800601642d78063039e22f4083858b0e0922f648f88778792321a2c5c31700060164190805f0506162c48f486b8a761632335c95104e623320e7c91f0406366c0e787a10cd60994001805f0406366c0e7866b04ca000c3d0805710ee089c469899507be21ac4e648779b36073c3d082030cd60994001805712ca231c1ef897310d714f463b466b8cd625bc11189328cd7089c10d893e839f073c4334265805a099215cc03310ed0a3615c828d11050ae615c8957041224fa15cc217044624ba146c86f041621aa132c51d04ca07920e7c66b1206014414689070572073a335c28d1216083448344af81fa000a146c28d095e080c33580751c9919ae46f8080851b12bc0c7819b04060134028805310f61284253845706420c5c2888d750cd60a3445e890311f623244d1899b132209e421d880891f724841ef88d1087223d62c38808917b22f447883df11f512be25788ef800e237e0118002895f12bc10188ef00a2154446f48ef8406020a46fce4712de23bc4a444af91be080c28e81e504ca080c190830f095e021246fc8df0206000c02882030aa221ea46fc2030109197628782bd0cb907b6107827302ee371c66081ec914b147c45248d986420c3c0d680b5016e00b413448c38206008c04042cd859a10ca45dc59103d922e600380e09167015c07048ad92d226c422e89508cab130c32a489f98120d7a44dc96f0736259244cc4ab07b60f644cd4889898617da255c4ab0942126425388cd11b20f5c464446f88de053c47a487b920e246c108890290ef06ac68247a18f42252411389568f43083c10b896e8e0b06a437784ab0642128418b8499094e0a2437f80c7118e233446c88c507ae017c46446c59a2a1a8645982a48ce309d4698845c8cdb1a84098458b8a76162a2d7c003120e226c07380f1117e0134433459586d61cca27cc51b0052165215cc0271c99073e47f82191215053625584a10932129c45382590d8904864818275124101b6469827312ad000e729800280731c1405086fc80070c8418b81ad035216bc44f8003131a01b44d88039050a03841ef88cc807316bc001887b113e263401f8121120e393c4548039115a0c840d5830f035a05340e7826715da096415c82331a7e25ec473889907cb13e46dd42b995da09644c6814d0a6e128425382b9192231cc22f88f3137210fc3d442b995da0964187831d12f633ec4da82d503fb0ae43d041cf8b5e00e444f88ad0a6e01b41908317045e07f47218288829b06ac0d6821b191a2bb2001c3e5000504860d581ad191a0532001c003113e21dc03683d7111101b609080390b5e227c35588ac8007048448380390b5e227c4568511095606ac2508499094e06b472783950abe229c33d8c8d11c61b1410d8259000601b4655899a80db06b40d48e45054a34244644003802e19b4338862d190a18ac05181cf0006049c03648ad910626ac1ca8994913f00e4640891a9133239c0be897a912b00f469c845c8b5f00e42d7891a90ff06ac01882cd033205022d7c321061e16bc1338e4d03b215422d7c5af0241218e187831706d51cce38f873310bf0a4438a480598d215e22d7c511079215ec2808ae88aff329c0514557846615420a6c01b002e227a01cc121064206ac18781ad100a00e46468267195100e609088050aae241c19081ab061e0c7425381ad0a363234133803910be21ac43d8259003e08746cb8393073a196c43b887f0c5e14ec6df838f10c611240f783b10a0e0ddc2bf85af0b4500e61878321035a06ac6468267100a241c0d483a3044e0e841cd8e4f134e22a453b8aed131a09646cb8dbf071e195c32f8107119a112c31586f1011200e4479814d1b8d20160d581ad191a201448381ad0352) (ReplayFast.packedGroup 6 0x39fe53489ff01ca2a0a67dc00919f539f60c781c481b3002400380d89cf7372c4f2407d804e01f273cc011001e035a73bc2b3064d167e08c859f056537ae19984bd1bd539d60ae804d0349252626a89489ce7082c5274e71865e17da734ca35146e0e5c518459d8a7e167252dc5cb14b505261a38148933f08ac13341d983b239a2473c99f11cd39be1a383269cdb004400780da9a37132c68d4e6b8ac209aa2cdc59b0b7d39a605882668b43168420882b29b770d1c2ba8dbb184d399e1ff8b449ccb2c6454780eb1421398e2f782b1064d3986008800b01691b6e60386d50db5397630686ce918b0ca472e42e185c22dd44624c2f86b230ba72fc359067e0db21b2c4c306c939761a78e549cb71b546bb4e5987fa29aa72bc5350a0d3956171835e9c9f00ac67248058a322012721c51d1c8539261248c2d04d2391e0168e458a2e079a721c02703cd30de61b8c209c830ccc25e812f036130f619d84c30c8e303461e46db86aa1b6a707c4fb0b7d37de66682669bdf191c0d84dcd806a3612289c5130b7d372e005800f00f936ee1368269005a36526dcc35b06d536be07689fe9b2f0a241428057199135fe1aa81b89af30d142dc84cd0c0935b61aa81ba9aa300a403e4ca99952009c169454d8a2616f4281854c977b0cf45de4d4f8b0602f41434c059c2a0d546024ca985a632a40f24d118be234426a0c5010af134fe51282869a73342402d82829a6310240b448fb8bde23ea684c2891a9e0a0a645c4cb1915341650489fd041627ea67dc00701b533a62cc8c470b79336e20884ac99870cac1b04ca985a6148416b4ca78482091c028820099470d544734c8d80aa058a634c04d00f9318e26a81c883e3195c2c881f098a70d640e345058252141257dc53f0b9d28962a085ce94270d645fe4221944a284c1108a2c93d727ac5008afb042e2c8260dc41108ad2e16309868896eb307c1af4b678c263172511c4bd1445285650a8b75170a28da50aca15042e088c5b34a23825206c246fc04d00a20a0a24cc5ed0686237c1348499059e181250aca150416288a60ac37f1b5e00bc1334a6386763052510ca63043a288260bc1c500aa071a5dbcaf9150609e45894bb5994a33541364bb38c222d4254ec02300fd2a4e0268a9300f92a6629985ce8a0b0cec60a864f0a092a5602680811527002406b4a7799f2013c03e49eb93d608541098a0893d72c0411489fc93d30d4c6bb49e5809e05a24e6c2891aa20a0a4dfc05103fd26e6123824100a233422adc0510ab526d61ad8c1683f307ec63081f900b6116a4d8c32f0be926ae2e38606934f056c0d049a3827a0b624cfcd130cd1266e3098b2a932b013402a819e93230d34473498d91a21b7a4bdcc5b08b525ce323829f12c91b6e70a86db037525be18982d292d3013404049658d020d824adc1a70342013c040495783560ab460b493f81aa24fa47cc1c7011623e24a8c34d05d6227c360494d915a0b624a4c161038924fe0698012927b04cc00945a3855e168a499c2ad0025099613282da925f0a14144805703fd248660f8362923f328c5348b0b01d22a0a485c0f314d123ee15783268ba713fc27d85d291bf0d0c46f48f9838a071c02a80da91e700bc1bf48f1802205a2477c05103f123a61248343002e306c13348e7817e06ea471c1db04d5237e13482c385860c9a469c1d71191234630b835e919b185c1b048c9849209a244ac20f112907b601e81ec8a1f13246fb414d8a1e053242fc29910bd231e0678dcc856f006415b48c5866637ba021c0431ad9223619b888c8cd70cec33548bf80a6230a45ec04f19b51b0e10886c291770d6435648af976e175c2ef85dd1769157e28f855e915b00d46bf48a98682383a453c23b1b95226601a8ce8912f0d64718488d89823902432c4c106be307c72047b3990e347c133460786aa181a348c33b0986191c60681b10d22304a38ec345027a16e416b4669898219a2382c6a509b51bce25b84da8dcb0c5418482688cdb022400e866c8d83053c0dc46ab89b6319430344b9874a12e4247466b898606ca0a4c575029119a604e81b2879f0f041e784ac8abf00cc6bc44af809e044c0c58168895712ac2578227042e2a52257ca9d041e2a62255c9e713d208444f5446f93ce08144f241d595262a5410489e8829b0af40ea406d8a36395202fc05501c1005e00b886700be01b4083c04d095d01b648f81070956014c036899111a213e41ec89a680db247c02f84ab00a201c4027805309f21284253810708ae0c5c1908283039e01b44c6855f11e610e43d9406d923e0e441ce88c9132a1aac1ed899a80bf041c0e7891f06420c5c38280030b5e014c028804d0506017c0a6806d08de25ba036c1cf020e1c1400185af062e0144190804d0506053402f8053123e01b4237c4f90abe0e4c1ce8990829b014c25084a7009e115c0d486ff0e3a1bcc039846f0dc9017e382800300a612842538107009e115c18b80510642013414185af039e247c355805f118a053411d86fe80bf014c02f414d8006014c026831700a20c8414185af118a219438e83830299041e334810700a6394a2cac07f0102066c1204107802e219c48f84ab0b2a23bc08381cf123e0c3c18e8051009a19ac360894d131a2324361827301de199433782a50a3633fc65a8d1f04aa053421581e503d2)))) (q (q (ReplayFast.packedGroup 6 0x151c11c891c8cb336f432c826c8a9709542958523007a25c429d89cf0a9622c46af89ad01ee19c22a5c52b0a76273c12a803d12e203c433845478a8e064412245478a8e260c2a585330a62145c4e8849f094a36b447e89a51012262c22a48fd87320e5447e803506460c4418f89c9137a19ec21486591b4a0b5c13688988a97145c2a545478a8e0644442852b10e221d419183190a620a144458a9984ea202a4e8c5f10bde395a4bec5230bde17b44be498b8852176c4d049878bda175c756898708523a324c1c8fd1315151e0c88547048925fe2ed85e113a227044bec4290b7925e64c989c50a7614aa404c32306320a144b3894f133a09d42e5880891fb0c4418c88e58bda0dac307438d8bde2a620c8c203045a08dc75a819111ca1b441c6849f094a23ae22b85d08a5325fc1cb8978871b009c188831f071a148c6d68cff08560b5c0f485291d5225e2294c38d085633fc294832306220e4c2e8843511d6260c4be85611d6d23ae2f2895d11d633cc47e4ea98bca2682486c4590dad239675a8237121a177c494444d89061b5a0c8c191190608dc0c884531d6a3aa40c8823708a63aac75a4191845a08dc75a820303220aee75c89108323009c0c88dad195e113421582ba8323009c0c884af1d6232bc15dc02706460c4418f852306f633fc16b81e9015e09b42b084f905760e4c4dd85df13050aee188831f05ae25e447289a10576208a758c911072e3aa6754897e832306447588eb9872e2462758c9790bd2264a0c8c9110bde0e4c2e68027195e038c0c88311063e13ec29c848b09123ae475d8eb112a626cc67f842b0ce20b5c12a81e89d77009c65783f7190d3ae64b583f706f53ade6af826c9d6b08ec48e4eb38a7e0b72758c9530096263a757c5f119893ab62ef85dd12fd14ae2f885ef0a46141a294c5290a56253a755c5e90bba2622754c5df138d260e4c184f912f926a64e184f913513a9e028823101013a9612d81d29d47147c6074ae59a0a088c10b8ae49cab0d3c25a8e549d4311cc74fc4b109b51a161a686849a47134c1ac81c48c5f013c0128d2283df010c0f7862f0cc9198633082a29d3b013403f476d88c61bca3b4c4d10d250fd61fa873787de1cda238c76908e21db274dc0af04d5398e3a580670e1125261ac8948981f131423f8c0e9a77146c2bb85f11a75344e68981b89cab0cbc26d86ab0d4e1abc60686171362176c1af4e3f89ae184a2dac56f0b6a18126f9c3291ca9052626b86130291325623484da98f70ccc0d84bbf9b7e31ea3fdc32d0ff52e4e1a98df2829b00840a64b83866638fa5b9c321002e1584187826c96d70cb45df4aab8356398a54dcb6b16e52a5e64a84da84f309e454b8aab04ea2a6a13ccb9304f22e0a74cc33703653a5e32386f08ff70cdc3fd4e95801a001c05c4e7f911a1fb25dfcb75036504ce0998bbe9933147c1bf4c01987e3262360c34d0d811a46348866b063630026b0c5430a0d29963228647180e1a9c0dd80ef09b903ce73f80f313c603c453248f387a623ca3e6cd6108a91d9e3b387cd13c603dc5424e93844608245c74b91967a2c2c1138a0494572e4452a821114553a46251849508653a3e1a286048f5b1eb414f870a85ab0c4c18482d49d0f045c0a1409181220c9a3fdc33b0ff50ab620682ac9c7310340b64e2593fe2c3c10b8af88b670abc2d94865866e2192296c2750a59173e2e7845e8e07025c378c32d03650a56381829505421bc214ac2950ddd11e623c84710dd52efe2088bbe84532c7459e82291409373e64383770c36147c16c4b91841e089c5c8452d8a5a0a9a6d7c51506f93636178861090a712d42588852974b0d1471c860492172e944854b7396e62e0c1048a3496d72dac515820514352dae10d820f16d535be21985bb06f5332e1968e4a97ab052c16440ad815a004a156c2ad1add2efe1568d8c970f059c08e47cd8ece03ac0778a048de31bc414d87028b6716cc66540d78012001c06b47c98f9a1f225bcc64711192db65df8bd5073629325b4c3431b9d29ae5a38529165d290628d837691e7146c47949dd86260c2416d493d804a24f404140f381d6039c4ee40ed800612b2072c0f301da0394535422188f60882072c0e5140903b607480ed13b9285e0298027010103ce5428a6501e6278a3b3ca831b5e2c2a164ce2503710b0e1a68c0a844311a42398766843f0b2416142138fda38bc3954207840e087c109820b0446088210fc207045208541104213942e085c5b4420784262904103821f044129065c382091481084e5bc8b6d04262872742c51f0b792e965d28a6b01e228125d2c0f501ee2772581c31b061a0b6a485cb0b121627fa499c50308251dbe156813302390a5614f876e851f0a5414747b192660c9a3d2c05302151c6e13b827316050a3e38d8e85051e1e9238dc7db0f620a7438d4b9384ee09cc5c942959d0e0a5213cc27917493a3628184fb0b791d0623d84730e813a2e1a6877589ba19440dd47038eea1df414e86f4851f0a3c14987029d130d347134295852a1c3414d86fe9d0f0a7c14c82a10f3d1c5e195832f0e2d23c600688f08f9b1f3419c87a4852b0a4414a86fc9d0b0a5c14787108f931f245fa87cc9cd7003c0038146983f223460f8cc291130cec3238c0d0cd6222404b8e6a9d0714842df4e8185e20aca73cce791919) (q (ReplayFast.packedGroup 6 0xbbc2a847af840a086c438459d8322252c49a820910e90bbe11e82cd1222167417787af10f90e362f88be9071a24442a8823d093e0c8c4e28319050a129422a838311e9271644583991389251e0c8894704b627523d4c3830f51361613a87dc9ac3040c54e4d5381ce1b12532c3ed09b925961a6832d096e06cc3238a6512c931e609481ae958b09b4134808b18f117ce12d85f295630c6c18682d28f6f00d44568d911b091b1610e82590d8902b605380ac8e932b14500817115611d163db874905c61d123dbc2e705d61eda6a1c51d127133de0058cf693fb38944fe8a09041e2c024fec227042227f264ec11f17f5300e5c98c03193930261718c089a5b0a841b14d2b887e2cba65bc29f198532b604e8e5899530d347144b9d96822e745964c6588f60bac604c4b7181130fe068835b18cd30be26a89769813136c357861712c70cb44b1471b817a1c6a5dbc35718991c6e38d8bb698030cdc5114baf8336063c22d4b9d87be2a125bcc47b09b525ae0c88aed04b625aa53dc32314f528b610d8205043a28b25b8c34f05d62daa59ac33f185d25de068897695f7025c0844a9986960d8253dc19104d1276e4c38d5318652766715888c93af0cdc12e81b293a70644191831104d11b063608c091c951a1625b832d0d0927461b8835e93932de435349c787ce137220dc4bd0b56106a468c1b10c8e1a044b1433585c616a41978c51066a1b4c18288d0937b0fcc26e49a998ca136225cc64f0971268645f8aca933b134422b499386b236da4c7cb9d16e2097c53d49898b120a1a4c3c357196d260e2868ea493030d0419e851292ff0d6c718497d841a2e324bcc60d168925de1ad81c6927b24f45314975980222324b8c6d5172525b61ad81c492cf0cf41b64963869e0d7a49ecc3f0ca915ee27d85010af5248e0288d2a8be7143435a8c850aca07442f982b50b7d23f65778b0d0436281a47bc4d309e1236e43c88cd968e2cec1c98b2e918715243bc48bf917e2b1c21d8b36917f10e421b8ad09127378c2194891968e2c341128b1e911f2c6c2f28b349103321c05788ac90f321e459e8397165921e61ce8391166121a626284ee8f8f021c1b583410c191ebe1eb888a8ee700f410786708dbf065c69b469d8336020a33cc88f0bae178c44884491101199e10889048b3b17c45f4454b859a24b2295c5ef144914a6005800702d1065e0188da08323065c0c8855085df0e5448a42cd89d60a3e2f6860c832f2474295819712220e6c43441e190f221f41cd898e832f06446e6852b03c2065c18c8323009a0144141858f051e263c46583db13390a3e18c83230506163c14788cf07ae236a147c58f07be0f644d9419783220c8c1888197010a040c44988ac832f0c640f0804d093e013c0e480510a560c8c03781971196253c141896704e61c6410ac0bf0f09077605f8772832f0784037816f056a0c64026849f009e07240288191064617b40ee8397051e0b7c2948215032e1a7416686670e0219e414182ef05321eba0cbc311063e065c47b452986220c7c0cb8954859b08546a187c70ee6199c2ef83550cf2181c17786df065e2332147c311063e0a3c0cd8197832e33fc16b428f8a56125c25285291b5a0dbc16641dd83c201340ee891d0a6223041ef892283bb0c6419181e1009a0144141806f032217c42f785070a2e07744b88bfd051d07860c880270102020c19184a906220c7c0f0859d0a96258c6e6459d9186040404a41e18322009c041832306220c7c25280130b3a152c46181e1127a04740c78ca9112713e4136454b8322009c040852b0952125c4568c87015e0f542a885610a9619644c78397135919661ce8391132d152e4c989c1072626a2295c54b12ee064401380530106285c19184a90a5622fc08080950026078409986d683c30644191831103c2079c28e826c8b3b33f4696811c8a57152c4bb88fd0322009c029808311260e042f884a9064a0c4424f8319092e0c7c25288ad0a4637342958cb50b9a167429d813d189a258c219836f175e0e744b6897912aa1964404496399fe25d232cc215042225ac4b1839d033625b22a5c6591126148c2e68959032222b44b8820f0a9519661d08191115a14ac4be85df0bae261c4c18659136d25f624f84970be212a419285230b3a06444568659137525de291849f092e17c425483250b3a2244449888512fa25dc43e497d9b5a0e7444084290bae223a4bbc1910cb222b24bacd2d03360b5a4aec2770fb923f648e88938a2e2742404c2750f5d17362f885ef1ac1064629185cd032208bc11589810bde17b4295854112fe274a2e6c1910a5615042e685e50bd2177c4e3897d13b517360c8852b0a8208ac4c38988889317bc22445478bae25720c8c191120914e62f78afa832306442a38539101217c42548325093e125c2f685231306223c2eb85e311222204449859d10f221f42758d8d1391112629f84490b9914e6404839b1012151c4c185230a5625d44bb88fd0a7226824bbc32306320a1454c8976934b25ac361845d137926864d085d7134925de2f884a9064a127c24b89d7133a16742eb89d892eb17c42548325093e125c4b389750b3a25da4e4c659113126f64d9898f1b7e233a32cc03506460c4432c49838bde17b44c1498b91f2242a4c1c2cf1d0523f62f88323063214ec6df8cac9013) (ReplayFast.packedGroup 6 0x32146b48bdd16b1254e6a3844b169d253e2f28b28929717a45a749478bd22ca2247c4bf074a123a1e3c37b06fa0f1c1dd841d095925161678d949283043c0b98152926b009c6cc46df86de08dc36f493193ae39c2490c4b7069a11ec26d82c90d4e191c4908923865a23aa490c17317f522162408884897b12f463c441b825e106a48ec1a9136913b626284ec8bdf11fc2f749118462248a2dac4cf0b69164e02c8bbe878b0f142c9490d832224c2436c19110d9087e0c8821e921338043524905869a32da475c9d109b5107e1a38575083d15fe2f68e6e83a7007c2bf81d28e371c6c475490181fa099a023c04708ba33d45aa40e9865a0d34342836101d2302a475ca81151209d454148e5866619a246bc41d197d235624189a691a3064c17f48cf831e066c22c446788ce1bca455c5a511551a2e1fb868a9197047c6f748c1840a08745ca488b98ae3252443c88714de097e12f888b14cd22de25a89b0916b35b46a78e1489db134423f84ec916312d426d48ab823e303a450c41d1a39227e5bf821116dd1a2e263868a913b2b946828b0104122bc2447c43716710b8619982e09117096c53445db8bb62caa1b8c37106c5221e12f8af304b22c4212fc25f04ba2b9a442c5b91b1d21f629a8d3c90e30fb4376476589ae36cc3b2486b851224e414148619a1220b60068007016920ae1ac8e169013227c0dc47fd845a26fa3f3c13d181d19ce260809d16d512ee25d86728fbf2ca458f85dd16410a461a58291183d19460a7846b059107061ad80d1038118d6651865114c903e631a80f886e30dc426d4623869e0bac6bb862312c51f66196809b12e63a623d4c249050630b46a182668ef70cb4468474d980e2fe2386c647181a306235bc07b034d1a761a286008cf30cb41758b751445028e12e80a28cdb022c0158c108cd7347c6bc4667853e2484711465980b20e22155c6c31982371a088c111055618fc0a945f194c619b433545ef89a2356a2eac4c707ee13ca2e6c51f0c09164e2ac8579811e0eba2abc38b0a020eba2a3c88f166114e608089688a57042403f451180520de2286c6d108ad112624f84a50a7223aa1d9c5ef0bda337a177c7e7014220aa166c8330fd6158c41641e1863224b40f0831111c90aee288857883c30784177891c83c3078449682bb059a0e8c48c42bb85760bbc48483b31d5e11241918319050a199c0c8887104862024445444983c20ecc484849f094a1b44224818f03362432224c32306323abc142844900a635840c88905113a240446085cd1aa511260298d4a857724b40f082cd05750ece49681e10a560b3449485dd12310d960c88934855308c434e41e1921217c42f689b713760bbc0f0894b136e0c8c24f831906ca0144029804f009a17540e4828305520ecc13984490a1a096c1ec899888931c3405f877a8767196446a42a99296014c02885d5040a0c8c18c804d0506127c02789b7094a01c4154844908ae1e7c3d4827311950aa6037807112960c8c0288319009a0a0c01489b7032217c4188831f1a0e0aa42c984fb06fa10ac1c7c2db05f90d9617781e1129600a44db8191071e0ecc11885470b2a17541548365135a265c2ab83d911a90d9617789b703c2252c1c783b30462151c01481910b2a17541548cff033617c41918311063217b418f85570506164c27d837d08560b6c32c827306ca143412d839313310d963ef87d906ca1d3232cc8cf0726232a2abc0290be212a424b80fd07aa0dec27d858885530c8c18c82850aae03f415445d592b2253c1c989528a8f0e3c46d44498a1a096c32c89c2876700a4041819b11b50e3e4a58029136e0c8c2f7849f063212942248d8b0106066c48e85470baa0ecc1418557071e30ec22c45d592a60e744aa4547893e12946a684591a8911264a589b706460c6411884491396256412d85471b7e273c1428d848a8f272c12d895906460c6446a828304e61f72224c2310baa254c1ce8955089233fc2a3895e8bab252c1188029136e0c8c18c83b3050635542abc5570b9a1f744a3825b07b6235a2e6c4a9093e125c25282731ca1155e28689b312ba233a1d9c323063236fc14282a9093e0c6407e8910855312a424b83d511421ff43ee827513aa26cc1d988b683c30bbc15481e1135a22141ca899685530bbc4968191138a0aa42e685571282096c4e545cd832221b412d88868aaf24b417789c505520e84286c96b135d0aa61c0819105521434576887d043a006c2ab8bdc8a1b0aa40c889b7074221b410e87ab18ea090a154c5cd138a06442f88941135a272c442850d01ee086c00d81d30cb61adc33782a9054a0d7413885d50762348443589ce8bab00bc4db83790baa371446a45d584e625641cf8d45138211fc2ea45cd938a26dc254849707aa22842e689ad139622c41d987fc8b9b2714450849709520f544db8191115622d410e83a1110e21841d986790f4e147c2e682428cf30e8433c48b583220e8443648a1832222d44508944916b096c12c88b491570e040c88aed10fa22ac10e8d150aaf195c2c889a512a6173428f8556934b00f44d249c5936e17c42f689bb8a3615e24dbc19106460c441338d1f14f5155e4db85d70aad252e0c88900922301fc73e8cd48aaf26ec295895285df155c17748a184ba2282177cd2905dd21d601e838d84b619c2177c92d071a))) (q (ReplayFast.packedGroup 6 0x30410a42659af216e4132422d845a3164472427589921812119c3c9148108be1a7832f1caa12d41af85e10bce37c4701422d896626f20f8c0d1050d07b6116893483d711bc107821b1521074e1a285c283a3172c00d41cb881211fc22c41bd82f605dc503419798b61f320a6c4cf0c09028e12280270481024608780410c29011e0168ccc807f08f42a8401f80aa024473c401b807e283c0238b59003618f4582401b962e053400f804716b219ec5a7803f141e028c31788bf08b6006c57a8da3165208343e140a3808e2d6401f8a0f0476028a0a6c03f141e34d40238b58807f007c0238b590cf600fc57a8da3169e2ca449d85e716c500fe0238b59029a2cdc6cf803e829b007c0238b590cf60e645a740a383a22bd2023c01f12762d8c2f2801f12762d8c0238af51b5a10ac05140479652011c50781d10299028e2f18b4e808f007c488803f83a22c12010c523032d007e58b801f166e028c0238af5006a0084546803f16b2072c67f8b63037a0e4c5a141bd8a7208dc4a7409181b606f404841cb807e2d640518b4f008e2bd40e9836f0395074e0f68b588397178c5b1401f8146011c57a852300422a3401f8b59157232d46998c870a862c14108801f0dae2d3c20486df128d007e2918d330a862c1465a8525009a00d400f8659010610d4225823715a233cc59440a3808e2bd40108a8d007e2d644938929141e028c59b83a1074636b46438b43169e109c1dd8dab0cb1028e507803f07362d62023c021151a00fc0238a0f00362c145ac839b0b0a2cda023c01b160a2d640148585166e0e4c0e58b43165208c429c402181462bd400d8b05007e2d6455c8021008e09c413b8b5f03a62d740f58a0f01d607c20f5c03f16b232f459481eb03970e5c0e541f1807e2d640518af5043a2ae401089830cbe18ac00d8b05056e0e6c1d18ad112a62cda0e9c0a315ea006c582803f16b22ae4010804704ee2d7c29e8271043a142428d8d1f14e6039c044825903a60ec41bd80070401011e0238a0f01d607c45ae8d1f1aa629ca0f8c21d03df260c12d86a0808f006c5828d5314e6011c0f5cc75166d011e014801b160a087468f8b5d1306096c32d866f07260a945a180e31abe3a9c28f8046814702f401f8b591572148c051801d003229cc50781f1160a09cc0f78b370726357c5a140a383d6283c05181f1845a014462d81ff166e14f40f840a383d6283c29180bd007e2d6458282730d86198c31681ef166e0e4c5a184f9190e357c5ae83b114e6039c04480a283df00fc5ac8b05042234cc29d828703de2ca41178c83129508be594803f16b22ae456881730bca1d545b18cff034107be11b87b483d7148c01a803f16b22ae4493892903d605c40bf8ad1169e0e845a1839b078e2cdc22289f083db251c5a741eb844e0aac0a6cb0518ea0e6c59b403f957205345468b17007e2cdc69a8a0f003203ac6cf8b050036083c57a8035190236b402e841515a205c408781ed056e2ca431482390c723524722403f962e05345468ab903d62d0c6d28a73003a07bc582822f190e00fc57a422f83de2c146d28a730112039c28a83b107922d7405186310cbe0f7c5af8cb3040608bc66b8af483df369453985150a5e006c57a8877190e2d741d8825d03de080c65981f187be2d7a0f5c14d07b22a320a6cab903d60154026805900ae2b445078b37160a074457a8b170032043c0b88037000e083c6d68415029a2ca411c8d171c8a14c415a8b5f026218ec22e414d80320e540a68b4283d7145455c81f115ea2f6c5828b170aa208ec11c8a0f165200640f5814d168603dc44a8958829b07ac6d28a7301e222540a641f1957207445828b1703e22d0c6d28d9d14e62cdc01fc259004218f4507821b01e200fc2a78233165207ac1f241f183a22c1431e8a0f1b3e0e5459b41eb830605f45a7867b1571074600d8b16808f011c59441cb969e33fc023c5e516c5007e24086588037007c59b801b141e34d45ac81d1151a36fc5af8275008e038c07e86c514e5011e00d8a0f003e2cdc0238b431a6a2d640148053039607ac2ca839d169d074600d8a0f003e2cdc69a8b59008e2d0c10282730d86354c077866514e619bc68f82a504b62d72023c01b141e007c59b8d3516b214241028d5709f22d7c5ae827504b615540238a8d0d86198c33286b5190a19bc69085651306074415184bf00420cd2023c01b141e007c59b8d5716be13e45ae85551a6a00a40298205039607ac29c810105ba09042ca807f0dae140c27d8195031e32d41bd8ad10812011c69b85f30cc5006e01e801f166e08140f88b59003611743618b5f1b7e2a3200dc01b0cc6321468a898314e6347c5ae41f1803e34a459b414d8d722d7a00fc2050096255400f8a0f072a2d0c6d28a7304b203c435c867116bd007e4aa852f009608142c8801f16860e445a78cff0cf62d8c55c81f1029916464aa851500520df420a82050b222d0c1c88b4f195e33c467f867b15a22ca45b18ab90042043c0b9865c8b23255428a804b040a13e46d28b5d14e6335c32b859108ba25666558b5e92ab2d642978205039607ac1cd8393072e283c5a18b4f003e255401485951a2a013432b8a8d0b22010a4aacb59039607ac539839b072e283c5a7801f00460f2c4168594803f14bc1028103020229cc5468259003e010c0f786630762) (q (ReplayFast.packedGroup 6 0x8c406bc04309ae0ff439b8a8516162bf413987188163007c06e80b112a60bdc00f804309ae11dc20083f50eae2a14502848d01ae2b24370817108562aca06bc44b165a0e6c6b38b3c8163254c17b801f01ae0bc402184d708ee10041fa84df150a1a9c32386e117061c9a00fc95306b20cfc1b5898312a60d6426a81a900860cfc26b82f1038a305c0af801f0b422b1410d816107fa1cdc47c8093122a147425683270bfa02c210dccfb130502c66ea8e80803f13544a98359038a225c4c1831b067e06a4191801e8087254c05886cf008503ae113821b1701010e02180b112a60cfc0758e5f04aa01345498205176a382c721425592a602c472f8215151d03ae07580dd01623992075c0b11331010e2c780b116c22c644a9833f06da0d64043835d04aa1594101827701d6284411e823116b62c1c293866100850a0628c82da840b329466a826683b3092461d82b303b2129c19340b189ae254c10280b10ad602a444b8281176e015c6648cd318a90a0626b8953040a02c42b580a91c22225c12482810c1a334c6dd8c5505ee3324039851683b31b7c22f40a989ee261c29e8e1104920cfc3068c4119a6310c6138dbb18aa09a42e181d905ee07cc05487fd090231ac34881a28ad7254c10285af0162384444b835704920cfc26b8e190ad6036465c81811b2e197c4e0456b867e386427b89870a7a26fc1fe8766816315ac4a9820509ae334c62a80b11866071c2bfccd318aa09241ab8d9701620cfc134860d1886310461384991876079c2e1822b0812261c65c8cc9133e016402a857f0942117a4c5c0d9199a06022b5c953040a135c2b58c330b5e0d5c124833f0c1a0ff42bf898b01b232e44cf821f1bed267e1ab8249067e0bf41598c43176e365c4cf456b840a16bc023c9531326034c26a8249067e135c30685ed008e15ac2b884091829011e124833f008d15ae2fe856b1bc127061ab82490afe18324d3c2490352071c0ec80b112fa0bf24c5c4f713b61d9a2d7c0170b5e158446c497d843e099a03ec07d196125960bb8ade8c6b2e7c4be8bac8923124c2488456840b135c1ff8953040a03741ac84d512ca269c4c5420589ae0ffc102420d89fe311a102c95312ca2704042889711de0fb448f8b0b150a2bf41398635041a08141088b1d15da2cf41798e468c6b12dc31a49c189ae0ffc3b346358c6a1dc22e7c4ff09f6173a4d3ca95112e02124b2c953067e25941b5835901ba135c1ff83ed134d26f60eb8ab1183926ee01489b100fd26d6125809493671aec49d86049363013c02986928aef09b428e85768a2f091411f85171955259626b83ff12ca0fb406e89a692cb25944a9836709aa264c0e288f919f632bc48549af89ae12324d6ca8b162a03ac50649ab99c210ca4b2c4d707fe25924d3c215150925964a9836705ee259467d80dd09aa305c47c807f121525964a982f712ca247c3b380b1047a01fc02988da934b135c1ff447188f611c2023cc55008e09a24cdcb4715fe084458649999cbe254a4cbc029193125261ac84d5035207144a4809308850606124833f194231520b5c16b13da28040c08a069307264c4a9425389f6094a4b9c4a70b4125c60d58c7e92d7377c135447189ae11c24b2c767123e20b454e495f80ca34124aec9e10422277a4acca3314520844527451d84da147413345a1894a1684193495592e21a92442c4cd11091e1e05f80c10f0d23ce479826692a738fc4a7c4d707d2399a4a5c40908aa0174680429985320a843da466f89ae19ba4a3c4cf174924a64948e40926b0b8c1a788ea9253191c3538ea0924f0a6454c40e7896e039a455cdad04d50aae0ad84d5055633b2373c4d7091a1b9a434c0290d751d5e26b88688e4b06ac66d46eb805200cc0cf42fb85f61d5c4cd46e7828a11e455a86e70dd6049c3924895869a37ca103cc870a2a081a445c2fb0eae2c7a434c40107ea2cea42cc093075d1d5e3ab8858901f11cc407475785d60b8c3ab48598eb60b9c40d48078926364a37bc48d16a115ce23986f68adb15cc2b685068e7712d4258873a81f303e426f47cd869e0d4c4034755998e025236fcc751b7e3132363c01108223782348c15d0d211b0e0ae845700a6067a0e3c4d506b6071c0e2815f127d1ad623987948d43057442c469182ae004a33dc059002519061108b3a8b2b16541414615844218520a9c1530c820012337c3fd0ccb184c5a246638ae215ac283465f98860aca32ece491ae635d429b8bb68cb70ccc0d94657898e139419a4655905a3322326cc431ced18f6242886887c330d41f0463b8c8e1a4219cc3390be518e608e80128c6305e4569462f92ae05a2074c48b1d21039e4b280e901ce03d4745462d8442121c586462b987a1a9a314c6d513550ede2c383e7076d18562438b508b2b04642ca45f397ea315c750459580b605a22c8cc070b0b19fc35286c706be22c42f388b68acb037454745558986191436389d70ca9153e05e8e328a87147c1bb45258f5213da284c2cf0c9912fe2ec85f488df022c0cf89950046004a22ec481176509be066826e888b12d44458c50884f0fdc66743db9c2a0f6c6b643e58992182c27843d9981a191c53188ab1825072e26881ca87630dd4009436f8b72309a19ac1e109590ade1c3838909f6001c1bd42ab9d66115a152c2eb12c50a8e1978e4a842b) (ReplayFast.packedGroup 6 0x11cc71747b38c8e298c08f894c8f4b01dc08647858ba21d5e00d87518b962112334cd7908120f3a31dc669027219a40ad8075033d0fce4eb83f2899f133c2ba863a8e8b325472d86a48e8710fc59c4741896a03e239ec4d70ed6122c5a841d98056076231cc95d041e089c53c421780ea065431c420b8416287c5bf821716dd088e005800702d9082e39e820b044628ba39ecb950412297a39bc91b10ce088c47f4733956a2ab40bc89ec8e4f293c5b6839714851c96019837a8e33002445c470d8156238a10fc21f09591c261a682e08dff13ec620892e8dcf08fc6fd82468cdf016c0d246699c6604cc1374661869e19e2259c4b30715197e39280ac8cab22644434629815a18a2328cc39192207c2326c57b1ae518ee1a28b668c530f5430ac3750756004a092c12502a517262b7894685c313041704307855638ca157c31b055e21aa088c6d5060e181c2e481108be309242f845fd814a37e4348806f034906be31481ae8be307041ad80d102aa05642008df91ba1171603780128b8712046ad45af818202fc39e44f38992182c27945a18d32106a25ccded080a12e22c1c4c5086515fe6fc826a8ad70cec386456581b23a7225fc4bf070d156e4c68e028773182c1dc4555803630945a685dd16ad14f622b845b081e30ec69f44f787160b743d244bf8cb212ce29d8c75050d0b963a282e50b8911ae4ed84f6850325ac18d828088bf043c2f843f3896a39c2115c22b107d0ede127801280ff01fc399435989ae185216bc31b061a0b5a115cc6504560d641f9872c86b314bc396846b0966136435286d50d4e191c33483031aed08ae29783b7107211ac25984db0d4e191c22f84bf101603441ac833f049230cc27b89870802310c6208939045623221dbc52f09660edc3c8452f8162211225fc4b307dd10060688d3903810fd62e881d0876f0d54328432f93d21e12117c67f0aaa330a07cc32f069e395411785850d021b5460684bf1c050196032829d01f102c6058883e83ab27240ea424588061a52058c0b107ea09140588400848b02c412284b313b1091600f8714816302c426a8977048902c61db80b10e85147626b8e5c876f02c42b2851d076e19ba28ec0b10eca1474058852f0d4e191c2ad451d816214bc3528565096609146038d6d017a1b5470a858318ce0c2414382490a7a14722b2c0b10a5e1a9412286a70c8e0d5c36d82490ab722343a9452f89661d9426e451d89ba1a9c74b875a85f71e042b1879c8163075417d83f30162100600f84d7016e32b217dc6a70c8e02c400f8400835f1b546038d7f116a052c4bd41738196033c00940b18a3a06bc28e824502e6135c30982fb0a3202c434487410ded146635381d48163135c17d80b10f3905ce12484d70966184c17d83430a3214bc344855b05fe05ca2adc34303ae23cc134452f8a5e05ce59586a50daa301c1248d6d02e622d405e853d812e099c0f681048a5f0bfc35286a7180e1b543238d7f116a08c4508817114c6212a293c47709b506be2598b790d4e191c23d8e7f05d6149a0b9c6a50d4e301c3238d7f02e606ba293c4b309b61a9c35786470c2e258c73f45259132090a28ec7910a3a091224cc957093215842b8801711d223ec6fc80cf10d514761ab85190d4a1a9c36d86470492117a28cc4b316f1145e084810b004602e21f7c3e7016909161f78813096e0d4c2c38c97048a1d92250c47b08e61d421f7c47707dd117e44687f087df0fbc405895509bd10064468714876f0fcc376437f806626ca132c353076d07ae1a2826483ab12cc4e340a983d6075203fc0a901c601fa154c05105510ace00f8844856330cc124835716e60cfc4be4277869a2022126c4b71245091623d8a96843f092c12683ae81630d0c44480b103ae0bfa0ecc025020902d61a9858713521822054c81105261fe203fc85f053e1f72021c241048a009c03f401f92a6007c02186ce808f14bc15340438086007c4a984d7008e384444b835704920cfc3068cd3015217b46dd8c5519722b146cb80b502ba310c25081d8816b0d5c124833f18aa274c3268d96808f254c00f80431c22225c19f8e1913160d5c19f84f7130e310462189390f52236413b404392a6007c1ab8043067e135c05a8bbd05e2011c2bf824909ae0ff439b8913043e099c32a8860816b254c00f84d7056602d42bf8c32816b0acc4a9801f06ae0924021833f09ae0ff439b860d0bda30cc4898327133e004400582b1197202d429242b392a6007c0238c3284ef0d5c124833f18aa274c7308e76808f06a44a9801f06ae0cfc4d380468163303405842738a6a115203ec07d13f9035e4578be2803f254c06b8897003e010c13984d70aa20fa41ff8549167909ce37f8c030ddd09561118b76843700a41bf40d7803e035c477801f00861c2426b855107d20ffc5c840d78086007c06b8708840b2c3457f820f140d035e2a8808513f902c640c863a803f253c0588953067e035c00f80b103c2254c02184d705ee0bc423b86e7099633ec1f480dd07fe252459d40d786d60d6406e40b18086135c1f483ff0b1e1c7c5a08a8504ee2c2a00fc01f01ba02c406b855b18c2135c20083f51739057e64387b304d102c6021873709ae0ff40588c61140a2cb41cd8b3d0a6e2ba2058c0b1190e08fa058c01f12a60cfc058823702be0134102415f8162))))) (q (q (q (ReplayFast.packedGroup 6 0x1cf40328143007a135c5a886f701aa05a45a281eb118e0ec4156813708962ce41c98b5b047a08ec21482d882d30354059873d09ae00f4032867d179e1bdc49684cb16a22c64495814303d601c40b441eb8aa22d6c0f58211043a2c1c0f68af683d71de43a589210f950356059873d09ae019433e86f708122d44495892d01aa033c0f5810d015a0ab42238d1c83d719f403280b30e7a2d4426b86f701aa033c49684cb1256050c0b4c3b1055a0eec22140d582160f2c08240b3816619f4032803d09ae05a43b580d482d311dc0b44143849e032c1d580a7012904fe085810d019e02b206ac167055a0a3c06a860d0ba20cf41ab8d89177a35e42da85b30ac215a4283801703d604fc162824f002609f40fb853102860a9e0c387c283d7059c15681eb09162c340c38a6d115a1fbc12c8aee83d735e40f580ad019e0aba0b4c67d09ae05a46c4861282d319f426b828f0166019401e80d50c1a0cf41ab8bbd1af216d42b08551002e0a9c15682cf027e0b141278013019e05a448881430de61a9460386d5116a1de2167c5b91af219ac1ba88ad07922c0c08682c791be020a153cd790ac2005c67c8d8b054e31bc0678168854f16e42048669088e34da13ec0cf054d02ce238878509ae184c306807d0cfa362401e84d7091a154458680b3168e050c113821d140e07b457741f1939a042a0a1ccb11b9227f2059c7c11d3e1a940d7877880fb13ec27e85c880cb253c03284d701aa19f46c483ff07d202142a88a0516162cf41138e6280cb135c0328613129d01963c2807d0cfa0d5c01e8d8902862ec423c80bd07da137c3538647111202cc26f86a50db61cb40328780828719f401e8d8900fa11e406c81f118d2050c3a541f187da036413e8c69028715444fe407d8cfa0d5c19e836d00fa11e4059c7530dd901f633e8d8909ae1834147867d06ae0cf40f8814d0ac215bc1578017064e19f412784d70c1a05342b7807d03ca02cc16d81431b960b1a03ec4d7007a19f40038cf900fa0a1c6398c5b091a116a163c0f30e5901f623c84d70c1a05342b7867d00fa0fb413ec4df18b20eda0f8c4d70c1a16c42db85fb051e19f41ab833d007a228c16882c7059e11e41b78e1b03e203a41538cb307da137c3538647076e32c413e81f7137e1cdc19341f188f2135c00389a51aa21d9c25b84db0d4e191c0f8848d11f901f6659827d00f90ede25b87a286df33e469c8a77049e02cc07988870e1d0a9e6e9828703ee35ea0efc13f03be2c0a0f9c07103e6018214fcdef0d4d095663e8d3c84430e545e34205892637a20f8c6fd0e0e300437141bf853e1eaa075c1bf01d628820dfcba904aa28e20c3c43507e903a61db8d0881ab2e1430840d3866e12dc0d840459a8a1ea4143403d807a14bc21a873c807b135c309803d1b1219f201ec4d70c1a135c309803d0cfa011406883fd04561d9429784350ba2061c00d8d7901a62b2421f84bf1659034e33e804501aa034c068803d0456135c147852f086a0d6c0d4862f01d239ec3a5864d04f627f20c3c4d7090e1902022c4d70c260cf4306803d051e14bc21a867d06b606a46b285951a2224740228d790af636d44c4404589ae14bc21a86131aca00f41158765090e088459d804507f900f626b86130cfa362433e803d030e06fc1568375127d06fe29784350442135c2438187007a1744565801b087e2cbc6a2887d13361f120c3cd65007b19f40c380d11b1200f20c3c33d0a5e10d433e835b09ae061c5ff86e10c1a14a42ca80450b7235e470982db095e05a608583cd0209011633e835b0a5e10d45ff8401177a19440f884d7090e08843168b2f14d62a1c022816904fa0f7c5a5416981c60d741388aff13360a9a074c33d0a521ec201ec67d030e03540df833d0a5e10d41ad84d706d6323c73d8169007a183426585ed0b7203a433a403d8a5e10d4294867d01aa034c19e835d06b606a426b8487044218b450389190f6218bc13f827b19ca2d2c57f820514da00f4078852c830f19f46c4833d0a5e10d433e835b09ae22e438a82df18a6359424d860d0ba2052c29488f11cf616e46bc836f0b6a02cc70985a30ed621ac079831b096e0b6c26d811f191e1aa402d8643050e061c61c89fd0dc522e6297843509ae121c11089a507d22cea451cbbd0cf91c5633e833d1b71165618d85948a5f19f42978c2f108914be297884509ae1c54438c9a507d225e238ac1a909aa0acc4d2871508f20fb44388b3a808731d40214871835213544d787158bda19a21f6c87107da12dc26d86a70c8e1c546008738911312dc3a587a38f4604a43e047a383620cdc3d141f181a20d6c6a281f10f530a0c6218c410a7635ea370c0d106b606a41248343187e02bc47d87a8894309241a188a288f311e471684a08b5f16bc370435989ae184c34483588f07042c084806f0159171603a85c48e6319b40d246fb8df638b43c147118676389c16484db18b2117a19cc71106721cc2389c4730e251e760868109009a020a3bfc4730efd16b608485ad02191d063a0879c8df30fb437c4125865a12dc1a684731d423a2416486a7018a030c3238125036521864848c94837706ec22fc04108be06c242fc3371d320264092c1b1003a049240cc3dd1c4119f633e880a8dbb140c707467d97261b7433e84b70a4d202614987ea8ea738bc3a947fd8fda) (q (ReplayFast.packedGroup 6 0x1a943538c070daa191c0b483db022105a636a8c0700320f6c3c4414d81d20f8c0a64159865224d20a6c461096e136c35386470299055600c878c829b2bec37841119c821e52074c0e909ae1992074c46109be1a9c32380e9003220a426b861308c2137c35786170796028400c8dd10aa22d6c4618685199608943dd40e99c82210a073c1470356339a06ac4cb0c2a12b2050c0a1030e039a05dc481081213540ad84571a0614fc0d485ed19160ea464d82ab079e318c184814c8143254c05080d1108a02ec06a84b7107e11a41f7880a81ab135c0e0815502b203a406a40d189020342073c897108902ee05080bb0cf903462048306817707040a1815902aa0ec205ac5870e3d028605a80a11c5a1ffa050c0b501421ce205ac0a1016a24a405d8019112e1c8c71687e28177006439080bb1c5a1fa205dc01908c638bc3f040b5814212c405a812f05c61dea05ac34f0962006405a87d90fc102d600c8720814319f4050801901d2034425b881f021604141f1809709ba316432d40a18cfa12c407480d10142044405a80bb021639041f18e2a814307040aa815912fe034407484b101ce02840d1816903aa3904323851883ab00640ea87e8834720f40b4c4b10eda1a9c3238703020902ee44b8019104102d623180b5017605a41f3812f080a118c40981a3172505a62318168817703a4068810b020a0f8c04b84d918b237aa05ac40508c6006433e80e901a2042c1f184d90d4e38f41d2881c814307b40508019042620d405d83e7016902ee00c8213106a02ec3fb81eb0fb502ee3e68ded0c8a1b543048587101d02d626c80b50d4e20340fb87da81430064109897f109e1fdc0508ded0c961a3405d42138cfa25fc41341f78c8e37b20f6c019103620d425c87ec83d7153c13241bb825e068e36c8699083105a626c85a10d4d044607481c101a205640aa80e7815a0412059c2231d2a31b405c409182861e0c06780ad1c0e004a00cc67d02d2024400c80b30e81024600c803d016638443cb401983460d3400c82b5007a044420a816f02d20cb404881ed0d02191c0dd884a8123068c15a803d022205a4196834d003210540b784b7100607ac5fc80e7069a02442c24169807a0444708816883db330c14d87c4837712d41a6822f01221d32073c03d027a191c32786810da6332c45b82df01cd068e01e8e111071024660381ba80330ad401e81110032384409e84d705ea01ec0f68839069a0cb404881f7109622c423081a3029616445fc41f7869a1a9c3578647181a185c661884b096a24c2048c34d02de12dc0f58bf90296068c23080910fe507b67088b8483d7301c19685850fe5006600c84d710e106762b08017079d05a671f86888033044400c803d110a119c4224019807a0444352801905ea16e409e82d70e3a0c4c36d40f981f21e4a0a8c1a7033a11845ea41118fe202cc088879082630d3425b84db1d122a5c16486a50d4e0104323881910bd0446421813108e612dc088413182a204c401e415188e612dc01e816f06aa1d1425b812d89b61a9c3238e270592010442f4091869a0cec26d8e8905921a9c3238c0d036206cc22f85f50bee04b4044850b082e024425d86b3074e0e942b3411189b61a9c3238e99066e1a9460382b5007a05bc1a686031d122fe412b80410daa35dc08841319c22214201dc33b0be61c4200cc03d0076006407dc8850f0900663968151003203ec23981310ffd03ee234847310b500660a8801900c602cc3bf81ed053a026c71a864b0c661be407d41519c5e1fc201dc477007504c62308e35035e191201dc03b0426384401e403b88ee00ea073c5a5129900ee196803b096e039c301813109b61a9c3238c0d05d21c2c1f986fc81cf0d7405982950dde0ba41b8403b81ce0d740598295096e136c35386af181a185c1b182df0df622dc2d287b2803300f40f582f3003200ec442815103ee00f40f582f3042605460a8803d003200ec44281eb05be0d3413e846104521c4c195816906bd08a60738151807a006401d888503d60bcc16f80b3096e0544115416984ee1a040a58647193a067a01dc4770075054635a877f0cce15ca098c4db0d5e185c114836305461eb201dc019007a07ac17984d708ba00ec01e81eb05e60b7c25b84db0d4e1abc6068617199605a43e4403b807a07ac17980b305be08aa00cc1eb01662114234803d05e60b7c147801904fa084a00cc13d082a0bcc0b782b5052a2c3455789ff11a20064561810f007604c431b82cb02a10abe20e83ce851f08ac13e88370ffa1caa13ec34d049908ae14a84b709b61abc30b83630efa38bc37a41f788e620da0b4c1f709b61a9c606822902d238a4181883717ea20ea114c4db0d5e185c1a688eb1a5a1c5a0fbc85319521cea0f6c4730eed07ae3e284d70aa20ffc1f4822882d30ce439a40e9838205640aa80d106b601d403d80e881ab03440858105015a0fe2059c35b007a02c67188784807b00f40b480b3096e1d6c07c8762807b05a401e867d01aa092420f80b106b105a601e80d50cfa14745de8357068609242f6849881ab035401e40b3807a02cc06ac187056502ce26b867d007a08ac059860d0d9e0d0c12480af183a0bfc59582eb08f612dc26d862b107502ce12484cf184e15d42848bbc807b00f411580b100cb061c3af403d88ee19f40598bcf1632) (ReplayFast.packedGroup 6 0x2b3c5a5817b164908be2498d86845b0bac3df422b99de0df2114ccff184d087e21b843915c505fe282885682eb1ccc0ba817102fe2b2a0baca0702ea27ba10bc51f04e9084e1378c44842310c404b41ff8642087a0fbc8071c3d025612580a5012a0eb42bb416380de01d408181010eaa1712020c16319f2010427e837a83e703443c241b9865a0d3413b81b905be194c46581a683db0d3c2ad41eb89a2120c1f241df89921a720eace6903aa2e641d18b9a83ab0e641cd8ba28263259c09841d1805e04320e6ca4111550706241863a8377055c09a8e1a836703f409641af937e19bc0ff405789f63502026c2fb0f3100de0d681ab035e068c2c5801300ae013401b835706420a146c48b730d721492023c14f0f2100de0d781a30b1606ac0d68013105a015c0268059006e080c138835d0796241c43389131206243c07b80468347068c0d581a902e6033c0838003005632340d8c76111ba219c0b888ec8347068c17b81af8aa206bc6ae887b0f8906be1908357050a06ac0d680571136004a0d1c357061e0daa0c3c7a1110621bc108887282fb2c8c505817d156d05a60c7821682cb36b474d40d387ee034a0acc20d18950556746868682a3321c1214149942218c45a8412f813602743d3412b86123602091c9f107121b5c735819e8223131c21340e982e6041206bc8bf1a56006a00cc0191209030e5068b5707462d3204bc09701ae22bc5dc85e117dd025e2d2869b115e2f942f38bba807b0f2c6d8401f803e1f4c2d487b8803f169c2d587bc803b0f843034005800a212200cc67f180e2642002c005003200f400e801e800b208c23b84b709b61a9c3238b83012e001400e867d0e7e30bc0324097896e0ccc09780e909b604ac09186a50daa301c6b68d7f1c2a030c30340058292001425b84db0d4e191c6068b8318a21d8a002c67d09ae001425b86f30d4e191c32d80970222056462a872f02ca0542088c155088a1bcc35786170221059666986ce82b319f419f862b0de505260a48159096e136c35386471706196c04b86e91c5e08b43a7867d18aa15d43ae4159800a007e00f85d103a205520a4c159096e136c353864717061ba4717822d0e9e05243ae4159800a05641168149107d05660aa84b709b61a9436a8e050e550556002801d05650546472884082630bf40434125809e059207cc6d70712033602c8104818b0d4c61b4099819a3594027810a8077056c0cf401d8cfa0074002824906ae17c423b8791096e026200ec67d08ee00142f884b702de136c35386af181a185c00e8131018a0d5401d884a818b03e43cb401d896e00142f884db0d4e191c35286d5180e05bc3c88d7f1bfe35b441c801d108a049441188851085007636a86071c2a12dc494865b18f6007409180c387ba031406186950c3e10f42cb840682633084088c8c51075035606a83b081a7132c31440c7819e07ca050c5bb03bd027e05584a0811325244c9404183561b1a002c0d3000a200c04480a0800b027c0508005096e010406983411002031c29384810fba1a9470c81ae813f02844848466811312dc0b78089096e11dc04f40d381a638b439640d3822201ec00282f70142135c3e38349096e0cdc069815108c2047c0744111814201040988155096e1f5c4ba87cf10c2132c3ea848107d204420aac13109ae1544306854916b5054e08089cc82630014050804100320d0426685511c1a04c43e281cd0a922bc2098c5510f7611dc2a48b47090204c2050c0a10f21010602087ff008224a400c87ea825f0ccc097414d9692096c586412f896204bc074412d8e62069a069c4b702a2069408f814b1a26034a020c477008103a614f84da813f0d5401d40998db61c12020c0e9029a10d40b7812d066212dc26d86a50d4e301c3238d7f1ada06cc0d880410132027c0918152825b03a40a6843502de006425b882f06aa04b20a6c019029a12dc0aa84db12521a9c6068c2110b9055625b833709b61a9c606883317ea20ba0a6c14d02aa12dc26d89290d4a1b546ff885a82ab053425b80a10f360014050878f0b560d04202841b0d32172c0dd86bf0bd6313c197414d814200643c68019026312dc26d86a50daa37fc418410f8ac6215a002c131096e001405e8355021d04461aa84b7192e13743ba86a50d4e0f74122856a800b00144a940899c3a11dc310400588ee022420a8111026212dc26d86a70c8e1a94603801910521fe432d8c7b0256048c1aa8a970d5635fc6b68099008200141ee8e3d087a165c30e4131814204443cb40d5835a0352088c477022212dc1a684db0d5e185c6f9801910450446050801918121e32063c351018e043e1f487748113022442884730112214404484b70032136c35386471c8220a2044c089021e044449488428223044400c8473105d044619684b7069a093416484db05be052c35386471ab206c2087c0e90142043c494879a821f0064239878a81d302840aa80a1096e044426d40898032118407484b70112136c3538647021e1fd472087e2821f2234069884d025e2092044c0e9096e11840a6834d09b61abc30b8df308c212dc26d86a70c8e3a241a682c900821a940b78019065a09340d881b3021e0074177808902621f9430c83a50c7e38844a0414d8142055425b846102b1044635386471c821e6a074c461014203a40a684b709b6))) (q (ReplayFast.packedGroup 6 0x5160a282ed05d21d6a0a2c22d0e8d050e049867a82833794002413f8c16001208fc13f17e2047c5fb413f827e175c2f18bec827f2fcc2ec8be6823f17745f5411d82ea1d8208cc49d09e104562e582eb03d903a61bd8ea306f1033e1178004818f0ed400240b9867e1972050c2ab104501961738822808b289c32c89e6804b00441bc80290589004608e83570022092461981e1004a1214275804505fa255c04f817303e10116012811d09d612140088249067e231c05040258022092419f802509a237f40af40258022092419f8357076a0094022816700ca031c050c0a11866092419f846b08ca2402050c6cd02bd019602280111866092419f82fd056202bc0af40458022092419f8045008f0fdc0af404586ae004461885511c220104235807501fa0602012c255008900460128cef008e1b5c08e835700220c341b580cf008e138c01280b9049e0c8c19080650212145c01182a9050e310435e8d1c80cb00fc13f827b19de1744128831b076a1514032817300ee0bf42d980a10a0d0196677816708563762023c025076a02e467784bf02ce019402389ef15920e5456340cf81720094677835700220c341b582511c2e033c25f80410aa233bc25f804104720aec03282c70ba2006c23e814d0281033e0128cef076a02e41ab8011061a0dac067823d097e236a067c02902ce0bf41568173008a154446d40b9804a33bc1ab8011061a0dac127831b090a386411780b900de05a205cc4bf01231544020c24b049a08841328a44804b0044127825106460c84262811d076a0fdc27584e5075e12b42068409004a171402082230276067a020c0b901d10096262801106420474272832304a2093c1fb83af095a10242e8835709d60c341b5802505fa321c0208421160501062a884250aa90096262801106420474272832304a2093c1fb83af095a10241da81670ec212fc2e8840d06ae385c2be84eb1b12031c0098077003605d46e0802b03310046262811d06ae385c1da802500220fdc27584e503c202443b080cf1b1201040ba8101050608c42e04041898a059c60780410dba34944a540cf8ec2054c0ba81671a72033c0204091823a078427284eb076a0d5c708809102a6067c0d38d3906d2068c067832705920464140816c81230bdc35b4011804a131408e83571c2e024414f80111c22121431e822f0866127c36e851f0b3616fc1938c4306d21adc4974011812233bc0128357076a059c08a801100160ab46ec80b9061604341b582fd04620524142411599de024401283571c2e04546c4811f051605cc03b81d0823f0ed40b387610afa047c0be874905ce0b3208fc07702e605241444047808e211208ac115021a04240148172822b02441ab8e951a1200bc0b9409199de0d5c1da80911c2236240b382ad027d024608f8025098a04741ab8e17090a024411784330356078408a83730b7e1a2c5558c4306d206cc144411f86ae047c0a1813f856a04fa0a1c143118e02b43d28012823f33bc1da8167023a00941ab8e1703563764206830b063e0dac17e828b022a33bc0b385d100ca006c0a0865501fa346c2718174822b201469b84e3079d00961ab8e17023e04541fb8cef0ba205140128561003624f42e58846804b050c1ab88df004a004c09b8c6b07ee33bc08e85d11c2e0784041897106d2064c07e8283051208d46208c430b7e10ac04b419388561a2a0a2c42b022a0fdc08580cf021a02b409b8357023a37f424f889912e20da467785d108620dcc3738551012d04561ab8145022a033c46f8104822b0d5c08a86ff0e4904560a2835703260ed46378e17023a15f408a80770062043427584e505921a4c2e8801b0333221c0a0c5cb0fdd0456262814506ae064c0a080cb000604740b98117022a043427281e1095a0ebc27e8724822b13140a28357032605040b981151b12000c08e810103c233bc19385d106d206641428235085608420cccd5d188232ac0f482408283000c08e835705060a246848109020a07d46c484e500ee16240a081170ab9064e09a813b02e63744684414586ae385c1da802b1d2a02e400880cb1c7634246c4814105ee121403d81a51882310c05985bf052904760da808706ae0db41858145023a13d4242819b1b62043208ec3f70baa024427a849b0326066408e42c998fa0e2a163caed13f60e54575428b850608c4085414586ae0db4098828b028a0c2c1da82c70592050c26383f70baa004c704849b170d0b261638357028a0db4186830b076a0dec1bc8de502ce37640b98c4105110b1e1ab813100ee00bc162c1b502190ad601482c6828b0d5c098836d061a021c0a28283051208c4085810507ee00ac0a4cc4106f505161ab8967028a37941da8167056a13d408081490ec10ad61ab89670856051200ec7790fa200743eb42ab8b520aaa159c90d06ca083c43642ab8b562172151c4c900090a7e0d681a30a2d0a6e41f87ab0ac61f5a14ac37b0066303a093c12710450a3e1bb8a410b9905e617882d282ef05e456d8bab02ee29120bcc28f15ae05e451d428f82f6060c4f9428188fe17bc2cf869284fb0d0c13e826a83b70d0c38681db04fb0a04133427795b228f40bc8bac84eb2b543bc4265849a0e4c52a425795da3a4c7398a28849b092c110839d0722291a110c3a1073e0882125c72716da0e8c1cc8bc0848b) (q (ReplayFast.packedGroup 6 0x8c400284c5067e037c071878509a2072c204815701e60dac18a8317063212b406a818481e7007c071800501be1e14677807f01ba072c00e818d01e6084428f8d5e81bf007c0fd8005018a038c11885d1041a037c69381eb0242030c62f81bb0aa60bcc1b380a116c906ee118833f00fe038c5fe836b014200740bec0dd1359030e2e881eb09a213146f28cef0812030c25489d30cae34ea090c12110f61ed2061c5d1081233bc6f284c503d6134425680c306260c541b381bb030a05f41de812a830b0cfc69d8d8304d2023c416887e8187174420484d1098a12b467781eb041a2ff467183bb0529007e00f80c50186154c078813582b2006a078cc2b164e17845a640c3800a007c1ab8e1717fa031436e8d25189202e600d87df0bc2177c5a34037981e38e42c1401f800a0d5c70b8bfd018a0bdc00e80f1067e092405c878509a225cc09a8581006e067c0cb89fd003e030a01bc33f04920d5c4b982f7031a39ac22c8d091b86112401b8184826b03c419f800506ae2ff417b8785003a03140718cef045e06341148134845f09240cf8d391b9a039c13340f1800a0d5c70b8bfd01c608bc078821107661b746928785046f134467780d507f50846607878481e308bc17b801d000a0d5c70b8bfd0b020844062807f01c628344d680f1132a3324538422f85ee007400283571c2e2ff4071818d045204d42c08a0d135a03c47278a70826b063417b801d000a0d5c70b8bfd018a04d409d878509a2072c106844919c6249406d89ac84530bdc00e800506ae0314108878509a233bc0e58693041a14fc6af82dd01e508460028e1717fa02820a1c08f0421039e0178da8818b031400240d187d60e0c59640c589061e12058c2f5003901fe00280b101c6031403f82170f0a134c0d484831c62056c7198cfb1cda0c2418a831901a20bd406d8147033e11bc65d40db898a10243498143095903467188319062a38cc0ad848309a639d446a81a50026036c0498c1d04520344073421781c60a6410b40c5800a02c444b8a1310562114117880b052620240628802846308c43ee829d0f6908c614982970f5508be0588b3510160a5c3e241bf837e0a8414e87f8837f06fc3e540b186b602c2108c3bf075d071e0e38a3307322e5a0e3c391073e28c20c9c4d11361036e0458cc9038e036a0c1c4d1191502b636b8659021500763e2819b031e001405682f30306007426881930a9202b40cd818f000a0bcc0c1801d18b607ac2a8822f081206d42c080a1142e08445d3401d904607ac26885511a461a4c22d85810142171c00e854916ad060e2e882310aa2063c0cd8183108908c62a487c4815b066c056818f045b1b5c0cac8450ba2035a056c551000a13440c7819b032a07dc114868f005208b427c80ad07961a8c75389b10d860df46d6840f09f608dc118860e846f221c65887aa846b32c43cf42318cc609aa116c02901d108ae2368383165d08a624988070da22672110c6d7165d087e262889283071b5c0c141f789a208bc28681f68233125408c40ad800a066c0378075031e06546fe849b07ee33ac10d80ad0ede0be210dc3f709ea37f424d84c70d1617ec2198df4842f1f2c038c0710e590846460889e83271b4446740d5890203520c1c193030507fe19181fe83ef120c0fb4179867a05e20e6cdb1039907c61518ba483db145465a41df83be00120e9c3b9000906ce1518e8e815702ac2fe41a3992607520b3c16704ed066662e81d30bfd0356204894b1a02055c06a4193843e2b8421f8be481af035c4d041918ec21214649418584920cfc1ab832683072b745e3843b17a5030605f80c10ee105f61df8c8a82e7321c6e789a30b760dec0b5c0290d610256667800480ef19b40b5407185420a5c408406380ee01c40094047800a018c023834707ee00a404a414f82e60a1a08dc1a702d61d82023c00500c60fdc1518347008e0a3a046c11702360472023c2a3068e011c302800500c60fdc2b882950f09011e002806307ee0a8c1a3814f09a6139462e804704920234130810502fa02520a7c183000a018c1fb82a3068e17b40a74183800a018c1fb85ed0936128c253842d0a8504760cf811c82f7205c311881080cb0f141d780930209018e032817b00c6265c031806502f60a8c1a386050ae2086a031c06500c601940bd8005068e01d404a406582f60014114850e80c700140bd82a3068e17b43b0883f0306182c03186050ae2019427186bd029f07fc0af406585460d1c002817b0ec220fc0c1860b00c618141178ddc80c7001467784c100c60a8c2d285b91046049c032833319fe333c63d86490c8619dc0c282bf029e0c141704183800a05ec15183470c0233fc27a41819c6e0e2a0b3c167030625920bec0ab02f904b6096810c82f705ec086417d99121c620bdc17b068e02ac15180050c0a15c4115878482f7147c08680af01560dea0a7c797029e21520b4cb2116360e4c58e4167949a05ec4fa40958d76085c1bd4043804e014c36886d71a6a13440b380430686075c0408083021237f4099801302c6331c04a84a304da233c2fd809682cf13ac241852a808734cc27d802703ce08dc36b84d100a61b445b9804302a613ba021c49509d2201c4da81090d22010a0a9c191190e36b41dd8c8a829b263c0a68a7504b629f20a6c25904ba2df2021cc810085) (ReplayFast.packedGroup 6 0x5401b81a303de2bac577839913f500de01b8d250531018616285610d76094c1198ddb00ca005c00580070dd60804063803702da09fc216404d858a013402380610566074c14581eb0166376c12e4061809a0b14643804100c2055408786eb0066094c11981a705f236d444280f680c30b1402680410ac201840d382f91af2150c0d94061854617b430d893b06fe00cc21182c3061e01d410e84ad0126023c082404d858a321c026811b0e4a376c27d810f00c20a6c0d7820680c30b140d2811b022609ac0558784809b0b14020804d039a098403080750192029400b810f1a7610243c240a5839a09844db8c870ac209ac6af80a50a3e03c4073825d084610bc0ff830f02bd039e2b0818d16d20be2064c2c5036a0102030c04d00c20b140e682a1093609840aa810f027600bc6ee81db1bad0186162804d039a0a8424d8c870082158413586e501fe357c01780a50a3e310410f82c718ce063403081fb023d0136162804105be1e140da82c50afa043c064804d0536321c3fd80e7107e32c4725834d0242185c4328403091e200a064ce330192056c37540b39a5e02cc08242c98c4a025a163cc6b043d086e10d8282858b009c0e5c27f0f0900160e580048243048400242c39ae2001215fc44d00090aee3b4800483830704002421f843e00120c1c1830009036e06d8004806f00dc0024191832200120fbc1f70009086e10d8004856b160c00240e981d20012012c025000900460088004856720ac00241eb83d60012109c2130009034e069800485631a3c00242af8c7a0012156cdfd000904460888004855713cc00242a98cae0012153c3d900090a866f38004853f13b4002429d91ee001214cc5ef00090a5e6078004852b348c002429391760012147ce1f00090a2e454800485131ab400242858bf20012141cceb000906d60da8004850333bc002427f89a2001213dc4e3000909de270800484db11fc0024265890a0012130c4c5000908d62698004844b0fdc002421989ea00120fec4f1000905ce2778004823313a4002407b89ce001203ac4e5000901be2638004804f00146fe807b003a01d4013806f1636098458f406f800a37f403d801d00de08d408184f91ad2321c443889104d61eaa037c005004e37f403d806f0206046458484f91ad2321c598814d04d608943d54119820601d403d801d02320e5c27c8d69190e0dec578888704d6147c0b9821903fa2d5a037c2350009009e69a80051bfa01d403d806f004e08d631e80c2804f001429c81031aae31d469984b304a6009c38d888704d608d2130c3971ace2c8212ec1a1033e01ec00e4125800a05bc2e0811b024a33dc206821e82eb00141fb81551bb6347c0058175191a0412129c57b008e094a032c55900c909661578df484ab13ec1be4251800a127c19284a9094a125c2a581cb09e1093e00284d108fe036a126c53b019b0e2c02980cc8497013c0824249838e28d41ca8b9881931354064826f02c2306a120cdaf03a300a40e8422984521cb211ec3a3073a28ca11bca3717420e7c5d141bf837e1cb2117c4830009087630d837b01e210ba0dec06b13f6282410e89fe8327092436f828282c705dc0c98167072a06f451f4133818e1ed208cc399072e27fc6b48b0e80870f4432f40279a6613ec36b810300a6009c6e481e70106010c09984830232058a114c3f1107d085e23e85ae8423096c3b941e989d600120eec4fb09ed072e2748334837700142758d70832f29645ec83a1072a2f846948bca830b061452b419395b62b7c1ca89f6830b0e545e4417d93e2067a0aac6bb021d054e11981458bf63772087c10f028a0e5c1cd8a56828b29241d18bc88243134462d81971339043e52e8bdf07322f4207bc89d054d03ce1cd8a0481e313f41b983ae81cf1fe4087883e81bf281c1cb8a02818736c4288810c80ef03f403b40c18586258a048c2b30f5e1672011c02305fe024406080230ec2019c50040c180460512048c0e3010a008e0608091004601fc0718c23123d0306011890b0123007c011809101c606fc1fd83c904d502464568dcd10ee364410b40238182038c07380c100fe038c0628023199201640484023804625a2060c005003e031403f80e3018600740118081105a0144029804f0796037c07780c101e203cc236884481e7134429e40f18c6a077206fc0df07d62a9206fc05301be013c1f58a7f153e10e4422819303d9037e06f80f1154e0e4455140f1873a0e5c54f40df954a2a841c98aa88187030c00f807f01be02fc3cb40df85420772060c0c105421e1a061c01f018a278c07b80e3037e085c0618aa507320e8c54f8d19154d030e12483cb02be20b41848d0881730074011895a81472ff419e831305aa0b4c09e8154803f001400f80b9018a037c17b80a301e2006a051c15905ee17443508cd1041a218c07189b901460df406187e703d1037e00280b905ee218c043860b01be006c2e88ce90b3234942688cef144a14cc0a9824081bf001405c82f7010e182c00f80c501c6171c3a880df01e60c4419e82370b0103ce17b86a109a2021c305836b063208dc7468ca70a4216f4207838b08a9037e17b80870c161a840aa8c810bdd02e600f8005018a037c00d812103d603cc0be80b90a9a03c20bec00503d601fc07182f3003a1604050817c8243037c3ab40f3803e)))) (q (q (ReplayFast.packedGroup 6 0x36c200ac0511ad50036001817304fe02b2005c409005500261308277083a0012001c003044a0024014814880130894001802f001201ec13b81e901be002c66c858d06ee1074495855c801700bc0828003044a321c06580090016098c00688a5037609ac071827100c22c445378af30d8a2d4a004c02f020a032c1128c8700060024005cd5d048500260018225001231041bb4009805e041400182630196002c006810f002a0894643826b036a002408d889d060235e414d400980060894004400d800608941298c76801700bc126400998821c92001c0cb004a026c00a8761044a321c0178003005200cc01b80090016208c3f8888704be023c2be817500da077a005c02f002a1d841128c87036a20fc00588870ff21c243c0400b802a1d841128c87008d00260178029020a002400680e10066002c00a8761044a321c04f857f1046011e2b0808f02ea01b43ac4037805e000c01980cb004a026c00a8761044a321c01481bd001a06d441f80c7107200dc099834b05220b843d58823008e09f201bc2010485000e01780cb004a026c0068003044a321c1bd83790d7613f4130826b110e00dc3c08235018e1f7404b885904de10340024097812e1c6a01bc225190e00bc35d826b110e0dec27e83790196009404d80150ec206d43fc834d044a20fc19682e1104607c417589511006258c01b8800801b00543b08225190e06d4017800706f21aec13580c3001a102421180e7024a221c16f87f910021e0419686c081cf001c007821304de092a006c0c3044a001c1bc8261001a0dec28f843303c2033403a821d1236245c1cb890e819b2d4459c839716b5030e112800706f20984006837b01e209dc0f4841d1256001200ac02f044a0054061822f06ee0de427f84fd0016104c073409b805e0332012c225005e03b4012854118ea089427d80cb002a03dc1bb872506f60a64014809a81ef009406582250a8213ec1bb8c75044a005414c80f70e4a04641bd40f7846a089408081c313ca002c1bd4025819603fc13880250ec203e408080f681f303fc138822509f600bc08280f90352040a07cc2250a0200bc0828859019603fc138802509f60ddc392837b01f20466294811c81f309fc13084090009009611284fb005e005416280f9070a041401281c102071c641bd40ff844a094c065802f01fe0404643824304d6227444387aa81ff0a1c40540f788fa09e2076c07b04ee037a073c27700f6002400383af0006001206fc50109f60ddc1bd841d0012001c0f083af01d9032e57482250a6614d427d837705321e1204bccdd0511001600284ad0a9607f2017c2251abe36c4643802f1a3e13f41308143012e09dc20e80c90a9612b2064c30f064203247264097844a032c0818097020608946d280cb1abe03fc50480df15522f1c1ef8c4117c1037e1cc8b308197357c27e814309f6347c6438db107160adc13f8141081200141878321019309a474a40c3844a099400a40b3853e02b410c8b45167210a41ca839316ca28445ad8159007e176c00d40ab96a62cfc1c98b3281271034244408f8d76023c04980ab148209b429440ab84ca2902049c093045202ac04781e9159221a45968a050736369c59e8ab302e20642049c08f03d2024a055c2b7011e09b452040a58142049c55f408f8ac2321c5208ddb0d76146c68f8869015604740058007019202cc061808f04a6005c1c580a5002a34c2064c13f06d225ac2be40c387f602ce52082610506033c0a240ab9bb621a408d40a5823207a403a81531a75026e67b811c812f037c1d1839b165d024e0e886ba811f094c574407984fe26ea02dc01d070208bc01e802905760a640f08072804f09fc117802700b60862039c27f0d221144016403d845e00a41be862503da00741c0820d175e025a00ec01d00e6394c03c827f045e009c04785111bea01bc147803d115609fc1178027003a01e40398e53011e14446fa837d09f634cc037828f007a36b40a687ff08ea2cba047c281028210241fd808d87760aa2032c2150e59016e158806f07f5007613f822f004e00744d886a2803b016c13f822f004e016400e8b1a80b707b413f822f004e016459885e903da09fc117802700b200a45e386250bca2f3202cc0291af9013604d87f8806f0a9c340403187d61cb2016c06f035a30a2015c27f15d205641394025806e00b4117801504fe009c1c5850104a600940ab815b089e00ac2bf8141006201340828627028606b4002404d8b26017c0498004806312cc06585930aae0012016c22f002a09fc0138c75071613ec129805b03ce078c0168031020a04ac01d804c8057056c00a845300ba0b14061802b18ea0e2c27d825300b6079c0f1802d020a04ac026c1930e3100ae0c08c75048606d417c8096804b019400a805b058a09740d28059071614fc026802b03b20be414a80250e3101960ae825d00b239aa030ccb105350166162805b04ba069402c813d036a0be202cc015058a042c0868059011631ac061405b858a005463a8150809b048c0a3827f011a116201bc281018500561628c87009a091c00a861b031a0aec3c24015858a0104643804d04860784030825d00b60054063820109f607cc1bb4015990e090c02d8203006e03a4004802f020a22cc13881f5002900de111816d06f2023410f401580b6043c64380e301d2) (q (ReplayFast.packedGroup 6 0x13ec291838b05ba0a3450a80a900ba0a1c007800900e22a6c0058295042d003e50a825701de1cb2003c00709fa3312003cd55000e003c6b1827f18ea080c029809106fa011c0c38c8a811b080c0298011091236b41468daa81172e3c10789588107012c02b839d044e2562025c04b046d015e515804b1745014e02980568103020c019808080eb1cb44af804480b3183c075405780b200a40198082809708f451a83a1173d00f60c7801c8073062c00e4033818a0002015c8450b9604d2013c0b7007229a200ec0270702007436b4027805600cc01383fb00b60652013c02b03ee00f40ac8026807b00ac0fb80d7108900ae11786d7005607a40cd826503da32d467f804b0dae07b4422803d0037174c00d403d887e151a019c0c5058900ae015822f003a0ac41c08490805708b415f826500ae174c65a400b80161e12013c6d711b5007e0378172801708bc00f8551004e007c2a882f7045e00ac57485370822002c01e823f1286069a013cd89004d007e0f5801f007a00741c0822f04fe098400984090b860aec0c589aa803f007c03a801f00660bcc17b8dcd03d608bc13f82af019e1604090808d0e52022a046c22f0001007e117801f13fe2c341d18b0e8117082c380407580061cb2039c45b041a3432019c033002601ca019c08b045e06940d3811300ea09fc019813b011d00ce019814680e708bc0d381a5027201d404580730591022e11781a70abe154a03ac49704a20a3a013c0011426037401380b5003e019454140278b1e009c00f8b12804f0004396401381f602340f0808b06ea0994000813d04c2024c05881a100be013c729802700ea0eec1e584ad085a103416b80130d96183c6c48a1301b9009e13280fb0126022c02d86d7004e236a049c13d04ca069c179860f0119023e03980d4811b009c132813d04c20ac404680b102fa0332046c26104ca0ac401386b10dae0332013c265027a023c358805f011a009c36b823b05b22114685801b111e2d42047c2f50aa10236045813d04ca1ac40d0805f0476013c16c8e530b721084051808d0505022e132800107f609841328001050a023c6bc813d0506033c179816b1add01ee207840b091101de208809280db09b403c406189120002006c39f001a0e7421d89f880bf00040d3802912b500ee117803a807304bc01c4025804a017a02bc84500ae006a012c025072a0e84598405f965a03cc59e40058572001202bc74315a501560e181c506b633ea025cac7159a0e4c564404787520eac2838385002500de4ee82fc802f1224008c01703d209940088085008e1d8411480371409011e0088265008e1cb40338760808f00442a88265010a282400b827b002207840f48265010a1cb41ba826d10ce2814023839301ca19645014047883a098425688a11a1d005e0088265002d009650483931405005e3b080850e5a019c50840118006005c0128015021207844508003002e04241328025015e0c7418788ad085610a41c78010802f009413280470356005c08385610856034c02a81b0808f009400181e104ca012c0e8804680970054450404984da02b2012c0030166023c13281d1008e321c0f08261002a10741bd84fd019215e42564011802a00441ba842b083a10a413281e1008e220468e80af05b2005c17288e112c2261449b8025057a096c3f1404780061e72008c375002a000c20e826510c600440f08d1d005a16b40868099010500560018014804b0d7413283010aa209b4001802502d100fe00181d106f900162a5807b04ee369c019842b07760f1c00284ff007e045c1178412808b03143b0403f80663a1a01bc0670e5900be12a82dc801301ec13b83bb001200142208389070e003c4994025800602b200ac27b016500361ce839f14c10006000800d0dae005400188790002003436b80150006233200ac6b9000235a4088800d004a22f41628029002a07b43b0803f048a00bc47a8011029e04dc23e888a805f00040ac8d690222003401288bd0002003434f80d6804b00bc0008d69004a127403782c500520054001804507aa03f438d800103da35a4012849b1a6e00fc0228003093a01bc1ea80af114e1a1c2818049005e00dc0234049851626041b5896f0a25011e00082c50ec200340bd4045800207b46b48025093634dc01f800307a6086434385fb0aa2015c4de86dc806f00046b482c5005200540f6800300220a1c07e821a805f14c400081ed1ad2009424d86871a6d009600082ad1ad10036000827f001a0ab4288400d80060a02000c0030216000c086802502e609fc0068041012a347c04580bd01c61ae457485510a6e080c0178239008e017c1388049038e00dc0008045073e0e4450c81ef1491011600181c715da01141cc804b14510126001810d004a0034020855104062ba429b86b91a3e038c0cb8049173e29345eb8b8d10ea2bb2024c003021a00940068d1f01c609240c2806d04b607bc0008060808f000c0868025001a01042a8820315d214dc35c817304fe347c0718049006e065c0238249030a018412d806d94360e545bd40618ce20f5c5c5404780062cea01bc00301c6071c01b8aed008a0e645298a29071a2942022c00301c62f0c5218bc504222e2201bc39f072201145258a19071a2922017c003021a0094006812d0ec201dc0bb81670722058a012c26100de) (ReplayFast.packedGroup 5 0x72c00340018002009a005c0010015011e000806c800701340014031800200c2021c0d10005008e0118002808301fc001403f80023a7201ec0670005006600c8002807300042b24037800201e201ac927000500ce4c88002805f0004736402d91ce000a015c673000500960008ccc804302fc001401f813a000a00dc1cb0cb227c40e1401782b6003a00ac01d033d0046062829c801f031400e81a4800f000467d8e6d01b600ba001c72d0003003c00080071b4e000c0e880e900360dea007c0070002369c00181d101d21d42003c017000200cc003841d0912005425181e1000607442538259040a010c0288077014e018c03d88d704260014007814f0ef209d434b8c04801f001c000801718821af2003c01503c2004400181d1005a0004019801f091200fc003801502c2173a003c00f03c20054008800303a2005c0008cff033a007c6d6803f004200cc3b08165000e02ac68e825f0ffe1fe43c0834d0cf10086000803309120054037800301120aac2e780330ec20004001804f19fa327c6388179001a02840528ac107262af200fc00104da1e1200bc0030022003c0124015800200cc13f801500c1004600080030092000c0ee803e801f000c120800104da00aa005c23500a900260058760800f243c48d8393122500166cd800f0ec20024002806b0a9211f452a40059b36080c0088009001e01bc00383c903d236b40028abb00b20c0403e8198800b080c00880071b5a07a4007800507920a2c7428087006e04c2003cd9b0012001c01240098406003c00b80090041005e1018551002e080c0088dad003e00a4040401f80a232c200bc27f0406003c00b801e80430004042401780060212007c00f04063734009c0131b59003e1018551018a001c00780170796010200bc00f0066031410180390171003e003800f007200f4062820300bd003e0628041079200cc005820303aa09ac0df400d824e1d82004c0c5002d001e1018d190406014c63a806f000e000c0198001012202341e1810c800f080c0298c750122001c2b083c90782347c28d81cf001200d40f28dad0ada00440c1853f00ae012c04189f1108a0034045400998ea080c0298a1504ae18e407a872c800f080c0298c75000e0024396806912b2003c50a8075145a020c50e400f98ea080c02989eb006a36b44a2802100220a5c02b82c113e2003442240098012080c0298c7513d6357c0078dad006a07944a280210f6e004409582b5052e126c32c89f109560724032400f8012357c1dd820300a631d4048806f051a09ac00784bf050e09fc64584ad06fa113c4b680d8801f285410182310e59002663a820300a6))) (q (ReplayFast.packedGroup 4 0x4200cc1a90019003e0018760801b003c3c8400980060112002c009000700f423e800300620012001c00f0f2205bc0018293005200fa002c0491421000e0028003003205fc428400580320082001c839000605bc00682eb054a1a0c321801e8007000c00c866105d60d1c152834f0cfe00ac36a883f184e15d42d880050fa2075c4648b931029000e00c8003004319844214003803221440018129097a192432186c9003f11f401340198032008441f84c1003e2dc2010c03d0042078400c816f0776008c02388670305008e1968115108900860188281140a211436b80428033003c0b7847d007a00dc422879700320e0c01081e900362ce2010c845070600c401086d716590086018803d140900660b7847d007a00dc422803d08fa0e0c1108845070629141608a5a801f00640078021006211f401e804880430064007816f004206dc018847d0072012a00cc00f007a05bc01081b7142200e4547400f809a00cc603867f069a0cb40168009107e00d41b088951046003c1a280190aea202c4698022803300643f8400f809a008406082df0ec20314007804f108a27c4115404f8042030416f800f02960cb4062834d005a20fc02d884b098606e2026c0091071012e54381e91509012650281e9140d00de1368037140d009e01e8188800f) (q (ReplayFast.packedGroup 3 0x36002800d15cd001e003801500360034133400980161e14004801f03f1002e005800f05ea005a006c00b0026003a005c00d0042002c0088146800f002c003800300490046010800703c200443c280190016093a00dc31500350056184801a801b004400780090029002e008800b00190076008801d001d0086003802f003f1e14007897f0019005e3c2800d002e003a00dc785001e38c400640118f0a003c0ad800c800f1e140078e330019001600780410019000e004800d003200140f08003001e0044719815b017625fc01d800700e500460068845003608aa001c0030ec2016c3c24005801a0014037800f0c1e) (ReplayFast.packedGroup 1 0x78009001a002c0018005000e0002004c00500122be2006c2090019003e002801d13fd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21459 : (runProg 6 (evenMask 217) (s21459,get4 s21459 0) p21459).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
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
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h27 h56 h60 h63 h64 h78 h80 h88 h91 h98 h100 h103 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u17 := (R (R (R (R Z4497 u27 27) u56 56) u91 91) u120 120)
  have u81 := (R (R (R (R Z4498 u27 27) u56 56) u91 91) u120 120)
  have u33 := (R (R (R (R Z4499 u27 27) u56 56) u91 91) u120 120)
  have u97 := (R (R (R (R Z4500 u27 27) u56 56) u91 91) u120 120)
  have u36 := (R (R (R (R (R Z5668 u27 27) u56 56) u91 91) u100 100) u120 120)
  have u39 := (R (R (R (R (R Z5683 u27 27) u56 56) u91 91) u103 103) u120 120)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have good : Claims4 f s21459 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5495 u56 56) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z988 u81 81) u91 91),(R (R Z6782 u16 16) u80 80),(R (R Z988 u81 81) u91 91),(R (R Z988 u81 81) u91 91)⟩,(R (R Z2082 u100 100) u120 120),Z3207⟩,⟨⟨(R Z190 u100 100),Z6004,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1193,(R (R Z7069 u16 16) u80 80),Z1193,Z1193⟩,Z2272,Z3615⟩,⟨⟨Z386,(R (R Z6296 u16 16) u80 80),Z386,Z386⟩,⟨(R Z1465 u124 124),(R (R Z7417 u16 16) u80 80),(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u113 Z2511 113),(R (R Z4787 u27 27) u91 91)⟩,⟨⟨Z581,Z6512,Z581,Z581⟩,⟨Z1765,(R Z7556 u64 64),Z1765,Z1765⟩,(R Z2786 u120 120),(R (R Z5218 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5592 u27 27) u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1004,(R Z6805 u64 64),Z1004,Z1004⟩,(R u98 Z2170 98),Z3331⟩,⟨⟨(R u14 Z267 14),Z6048,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1218,Z7138,Z1218,Z1218⟩,(R u109 Z2321 109),Z3741⟩,⟨⟨(R u14 Z460 14),(R (R Z6334 u16 16) u80 80),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u93 Z1496 93),(R (R Z7438 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2557 113),(R (R Z4826 u27 27) u91 91)⟩,⟨⟨(R Z614 u80 80),Z6592,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u36 Z1837 36),(R Z7661 u88 88),(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u113 Z2939 113),Z5314⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5678 u27 27) u91 91),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1037 u88 88),Z6833,(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z2217,Z3427⟩,⟨⟨(R u39 Z310 39),(R (R Z6112 u16 16) u80 80),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1333,Z7280,Z1333,Z1333⟩,(R u45 (R u14 Z2338 14) 45),Z3861⟩,⟨⟨(R Z506 u78 78),Z6380,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1530 93),(R (R Z7464 u16 16) u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2616 113),Z4930⟩,⟨⟨(R Z771 u80 80),Z6632,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u98 Z1956 98),Z7770,(R u98 Z1956 98),(R u98 Z1956 98)⟩,(R Z2995 u124 124),(R (R Z5356 u27 27) u91 91)⟩⟩,⟨⟨⟨Z139,Z5956,Z139,Z139⟩,⟨Z1128,Z6872,Z1128,Z1128⟩,Z2242,Z3498⟩,⟨⟨(R Z352 u103 103),Z6190,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1425,Z7377,Z1425,Z1425⟩,Z2466,Z4734⟩,⟨⟨Z556,(R Z6450 u88 88),Z556,Z556⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,Z2734,(R (R (R (R Z4998 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R Z930 u81 81),Z6725,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R u39 Z2001 39) u47 47),Z7819,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,(R u60 Z3062 60),(R (R Z5431 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5526 u27 27) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z992,(R (R Z6787 u16 16) u80 80),Z992,Z992⟩,(R u109 Z2110 109),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z195 1),Z6014,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1198 u88 88),(R (R Z7078 u16 16) u80 80),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R (R Z2292 u100 100) u124 124),Z3620⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R (R Z6304 u16 16) u80 80) u88 88),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u93 Z1484 93),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2526 49),(R (R Z4795 u56 56) u120 120)⟩,⟨⟨(R Z591 u16 16),Z6528,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),Z7597,(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,(R (R (R Z2834 u103 103) u120 120) u127 127),Z5236⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z5604 u56 56) u120 120),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1009,Z6810,Z1009,Z1009⟩,(R u98 Z2176 98),Z3352⟩,⟨⟨Z283,Z6070,Z283,Z283⟩,⟨(R Z1227 u56 56),Z7152,(R Z1227 u56 56),(R Z1227 u56 56)⟩,(R u109 Z2325 109),Z3760⟩,⟨⟨(R u14 Z472 14),(R (R Z6344 u16 16) u80 80),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u29 Z1501 29),(R (R Z7442 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2578 49),Z4836⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6604,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u109 Z1905 109),(R (R Z7677 u64 64) u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u60 Z2959 60),Z5321⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R (R Z5698 u27 27) u56 56) u91 91) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1070 93),Z6851,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2223,Z3454⟩,⟨⟨Z328,Z6134,Z328,Z328⟩,⟨Z1344,(R (R Z7299 u16 16) u80 80),Z1344,Z1344⟩,(R u109 Z2358 109),Z3874⟩,⟨⟨(R Z511 u78 78),(R Z6402 u88 88),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1553,(R (R Z7469 u16 16) u80 80),Z1553,Z1553⟩,(R u60 (R u36 Z2648 36) 60),Z4941⟩,⟨⟨Z776,(R Z6652 u64 64),Z776,Z776⟩,⟨(R u98 Z1962 98),Z7777,(R u98 Z1962 98),(R u98 Z1962 98)⟩,(R u63 (R u60 Z3000 60) 63),Z5366⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z5972 u16 16) u80 80),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1143 u88 88),(R (R (R Z6934 u16 16) u80 80) u88 88),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u60 Z2248 60),Z3505⟩,⟨⟨Z357,Z6210,Z357,Z357⟩,⟨(R u60 Z1431 60),(R (R Z7400 u16 16) u80 80),(R u60 Z1431 60),(R u60 Z1431 60)⟩,Z2475,(R (R Z4739 u27 27) u91 91)⟩,⟨⟨(R Z562 u91 91),(R Z6462 u88 88),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨Z1645,Z7490,Z1645,Z1645⟩,Z2768,(R (R Z5038 u56 56) u120 120)⟩,⟨⟨(R Z934 u81 81),(R Z6736 u88 88),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u39 (R u36 Z2035 36) 39),Z7830,(R u39 (R u36 Z2035 36) 39),(R u39 (R u36 Z2035 36) 39)⟩,(R u60 Z3072 60),Z5437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5538 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z996,(R (R (R Z6792 u16 16) u64 64) u80 80),Z996,Z996⟩,(R u109 Z2122 109),(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R u65 Z232 65),Z6024,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1203,Z7082,Z1203,Z1203⟩,(R u109 Z2313 109),Z3682⟩,⟨⟨(R u1 Z420 1),(R (R Z6316 u16 16) u80 80),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1488 93),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2549 113),Z4802⟩,⟨⟨Z600,Z6574,Z600,Z600⟩,⟨(R u36 Z1823 36),Z7612,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R (R Z5254 u27 27) u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5639 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,(R Z6820 u88 88),Z1023,Z1023⟩,(R u98 Z2182 98),Z3378⟩,⟨⟨Z292,Z6080,Z292,Z292⟩,⟨(R u93 Z1299 93),(R (R Z7191 u16 16) u80 80),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u45 Z2330 45),Z3765⟩,⟨⟨Z483,Z6352,Z483,Z483⟩,⟨(R u29 Z1505 29),(R (R Z7455 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2602 113),Z4852⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z6614,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1924,Z7710,Z1924,Z1924⟩,Z2979,Z5329⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5734 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1083 93),Z6858,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2231,Z3460⟩,⟨⟨Z334,Z6142,Z334,Z334⟩,⟨Z1349,(R (R Z7305 u16 16) u80 80),Z1349,Z1349⟩,(R u109 Z2409 109),Z3878⟩,⟨⟨(R Z533 u27 27),Z6418,(R Z533 u27 27),(R Z533 u27 27)⟩,⟨(R u29 Z1567 29),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R (R (R Z2679 u100 100) u120 120) u124 124),Z4959⟩,⟨⟨(R Z905 u17 17),Z6664,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u98 Z1968 98),Z7782,(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R Z5399 u56 56) u120 120)⟩⟩,⟨⟨⟨Z173,Z5980,Z173,Z173⟩,⟨Z1148,(R (R Z6943 u16 16) u80 80),Z1148,Z1148⟩,(R u36 Z2253 36),Z3550⟩,⟨⟨Z365,Z6258,Z365,Z365⟩,⟨Z1450,(R (R Z7405 u16 16) u80 80),Z1450,Z1450⟩,(R Z2484 u80 80),Z4769⟩,⟨⟨Z567,(R Z6472 u88 88),Z567,Z567⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z7503 u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,Z2778,Z5194⟩,⟨⟨(R (R Z960 u17 17) u27 27),Z6766,(R (R Z960 u17 17) u27 27),(R (R Z960 u17 17) u27 27)⟩,⟨(R u36 Z2043 36),(R Z7841 u64 64),(R u36 Z2043 36),(R u36 Z2043 36)⟩,(R u109 (R u93 Z3151 93) 109),(R (R (R (R Z5450 u27 27) u56 56) u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5582 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1000,Z6797,Z1000,Z1000⟩,(R Z2158 u34 34),Z3319⟩,⟨⟨(R u14 Z255 14),Z6038,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1209,Z7101,Z1209,Z1209⟩,(R u109 Z2317 109),Z3708⟩,⟨⟨(R u65 Z446 65),(R (R Z6324 u16 16) u80 80),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1492 93),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2553 113),(R (R Z4814 u27 27) u91 91)⟩,⟨⟨Z607,Z6584,Z607,Z607⟩,⟨(R u36 Z1827 36),(R Z7653 u88 88),(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u113 Z2921 113),(R (R Z5281 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R (R Z5659 u27 27) u56 56) u91 91) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1030,(R (R Z6828 u64 64) u88 88),Z1030,Z1030⟩,Z2198,Z3413⟩,⟨⟨(R Z298 u78 78),Z6090,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1322,(R (R Z7200 u16 16) u80 80),Z1322,Z1322⟩,(R u45 Z2334 45),Z3823⟩,⟨⟨Z499,Z6366,Z499,Z499⟩,⟨(R u29 Z1509 29),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2612 113),(R (R Z4885 u56 56) u120 120)⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z6622,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨Z1948,Z7720,Z1948,Z1948⟩,Z2991,Z5345⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5812 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1107,Z6865,Z1107,Z1107⟩,Z2238,Z3489⟩,⟨⟨(R Z348 u103 103),Z6154,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1357,Z7345,Z1357,Z1357⟩,(R (R Z2456 u47 47) u64 64),Z3882⟩,⟨⟨Z543,Z6428,Z543,Z543⟩,⟨(R u93 Z1582 93),(R (R Z7477 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2713 113),Z4980⟩,⟨⟨Z921,Z6696,Z921,Z921⟩,⟨(R u39 Z1984 39),Z7799,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u60 Z3055 60),Z5418⟩⟩,⟨⟨⟨Z181,Z5996,Z181,Z181⟩,⟨Z1167,Z6965,Z1167,Z1167⟩,(R u36 Z2260 36),Z3585⟩,⟨⟨(R Z378 u16 16),Z6270,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1461 u91 91) u124 124),(R (R (R Z7411 u16 16) u80 80) u88 88),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z4780 u56 56) u120 120)⟩,⟨⟨Z574,Z6500,Z574,Z574⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u100 100),Z7516,(R (R u98 (R Z1760 u97 97) 98) u100 100),(R (R u98 (R Z1760 u97 97) 98) u100 100)⟩,(R Z2782 u120 120),(R (R Z5204 u56 56) u120 120)⟩,⟨⟨(R (R Z983 u81 81) u91 91),Z6773,(R (R Z983 u81 81) u91 91),(R (R Z983 u81 81) u91 91)⟩,(R (R (R Z2077 u100 100) u103 103) u120 120),(R Z3183 u61 61),(R (R Z5460 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5504 u56 56) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z989,(R (R Z6784 u16 16) u80 80),Z989,Z989⟩,Z2083,Z3208⟩,⟨⟨(R Z191 u100 100),Z6006,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R Z1195 u88 88),(R (R (R Z7070 u16 16) u80 80) u88 88),(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2275,Z3616⟩,⟨⟨Z392,(R (R Z6298 u16 16) u80 80),Z392,Z392⟩,⟨(R u29 Z1468 29),(R (R Z7419 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2512 113),Z4788⟩,⟨⟨Z585,Z6516,Z585,Z585⟩,⟨(R u39 (R u36 Z1770 36) 39),(R Z7571 u88 88),(R u39 (R u36 Z1770 36) 39),(R u39 (R u36 Z1770 36) 39)⟩,Z2787,Z5220⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z5594 u27 27) u56 56) u91 91) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1005,(R Z6806 u88 88),Z1005,Z1005⟩,(R u98 Z2171 98),Z3337⟩,⟨⟨Z270,Z6050,Z270,Z270⟩,⟨(R Z1223 u56 56),Z7139,(R Z1223 u56 56),(R Z1223 u56 56)⟩,(R u109 Z2322 109),Z3756⟩,⟨⟨(R u14 Z465 14),(R (R Z6336 u16 16) u80 80),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1497 93),(R (R Z7439 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 (R u98 Z2558 98) 113),Z4827⟩,⟨⟨Z615,Z6594,Z615,Z615⟩,⟨(R u36 Z1838 36),(R Z7667 u88 88),(R u36 Z1838 36),(R u36 Z1838 36)⟩,Z2942,(R (R Z5315 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R (R Z5689 u27 27) u56 56) u91 91) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1038 u88 88),Z6848,(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2219,Z3434⟩,⟨⟨(R u39 Z315 39),Z6114,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1335,(R (R (R Z7295 u16 16) u80 80) u88 88),Z1335,Z1335⟩,(R u45 (R u14 Z2339 14) 45),Z3866⟩,⟨⟨(R Z507 u78 78),Z6382,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1531 93),(R (R Z7466 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2617 113),(R (R Z4933 u56 56) u120 120)⟩,⟨⟨(R Z772 u80 80),Z6636,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u98 Z1957 98),Z7771,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R Z2996 u124 124),(R (R Z5357 u27 27) u91 91)⟩⟩,⟨⟨⟨Z141,Z5958,Z141,Z141⟩,⟨Z1131,(R Z6873 u64 64),Z1131,Z1131⟩,Z2243,Z3500⟩,⟨⟨Z353,Z6198,Z353,Z353⟩,⟨(R u60 Z1426 60),Z7386,(R u60 Z1426 60),(R u60 Z1426 60)⟩,Z2467,Z4735⟩,⟨⟨(R Z559 u91 91),(R Z6452 u88 88),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z7486 u16 16) u80 80),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,Z2754,(R (R Z5000 u27 27) u91 91)⟩,⟨⟨(R Z931 u81 81),(R (R Z6733 u16 16) u80 80),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z2030,Z7820,Z2030,Z2030⟩,(R u60 Z3066 60),Z5432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z5528 u27 27) u56 56) u91 91) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z993,(R (R Z6788 u16 16) u80 80),Z993,Z993⟩,(R u109 Z2115 109),Z3306⟩,⟨⟨(R u65 Z221 65),Z6016,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1199 u88 88),(R (R Z7079 u16 16) u80 80),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R (R Z2293 u100 100) u124 124),Z3672⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z6306 u16 16) u80 80),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u93 Z1485 93),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2527 49),Z4797⟩,⟨⟨Z593,(R Z6532 u64 64),Z593,Z593⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),Z7598,(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,(R (R Z2835 u120 120) u127 127),Z5240⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5618,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1017,Z6811,Z1017,Z1017⟩,(R u98 Z2177 98),Z3357⟩,⟨⟨Z285,Z6072,Z285,Z285⟩,⟨(R (R Z1278 u17 17) u27 27),Z7154,(R (R Z1278 u17 17) u27 27),(R (R Z1278 u17 17) u27 27)⟩,(R u109 Z2326 109),Z3762⟩,⟨⟨(R u14 Z476 14),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1502 29),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2579 49),(R (R Z4838 u27 27) u91 91)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6606,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u109 Z1906 109),Z7698,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u60 Z2962 60),(R (R Z5323 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R (R Z5703 u27 27) u56 56) u91 91) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1076 93),Z6852,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2224,Z3455⟩,⟨⟨Z329,Z6136,Z329,Z329⟩,⟨Z1345,(R (R Z7300 u16 16) u80 80),Z1345,Z1345⟩,(R u109 Z2360 109),Z3875⟩,⟨⟨Z512,(R Z6404 u88 88),Z512,Z512⟩,⟨(R u29 Z1555 29),(R (R Z7470 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R Z4948 u56 56) u120 120)⟩,⟨⟨Z883,Z6656,Z883,Z883⟩,⟨(R u98 Z1963 98),Z7778,(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u63 (R u60 Z3005 60) 63),(R (R Z5369 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z5974,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z1144 u88 88),(R (R Z6938 u16 16) u80 80),(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2249,Z3545⟩,⟨⟨Z359,Z6224,Z359,Z359⟩,⟨(R u60 Z1432 60),(R (R Z7402 u16 16) u80 80),(R u60 Z1432 60),(R u60 Z1432 60)⟩,Z2478,Z4744⟩,⟨⟨(R Z563 u91 91),(R Z6464 u88 88),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R (R Z1653 u80 80) u88 88),Z7494,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2769,(R (R Z5043 u56 56) u120 120)⟩,⟨⟨Z936,Z6742,Z936,Z936⟩,⟨(R u39 (R u36 Z2037 36) 39),(R Z7831 u64 64),(R u39 (R u36 Z2037 36) 39),(R u39 (R u36 Z2037 36) 39)⟩,(R (R u60 Z3075 60) u64 64),(R (R Z5439 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5555 u56 56) u120 120),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z997,Z6793,Z997,Z997⟩,(R Z2133 u97 97),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨(R u65 Z233 65),(R Z6028 u64 64),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1204,(R Z7083 u88 88),Z1204,Z1204⟩,(R u109 Z2314 109),Z3684⟩,⟨⟨(R u65 Z434 65),(R (R Z6318 u16 16) u80 80),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1489 93),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2550 113),Z4806⟩,⟨⟨Z601,Z6576,Z601,Z601⟩,⟨(R u36 Z1824 36),Z7614,(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R (R Z2839 u103 103) u127 127),(R (R Z5256 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z5648 u56 56) u120 120),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1024,(R Z6821 u88 88),Z1024,Z1024⟩,Z2185,Z3395⟩,⟨⟨(R Z294 u78 78),Z6082,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1304 u81 81) u91 91),(R (R Z7194 u16 16) u80 80),(R (R Z1304 u81 81) u91 91),(R (R Z1304 u81 81) u91 91)⟩,(R u45 Z2331 45),Z3810⟩,⟨⟨Z488,(R Z6354 u88 88),Z488,Z488⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z7456 u16 16) u80 80),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R u113 Z2603 113),(R (R Z4855 u56 56) u120 120)⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z6616,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1940,Z7712,Z1940,Z1940⟩,Z2982,Z5334⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5736,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1091 u81 81),Z6859,(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z2235,Z3462⟩,⟨⟨Z340,Z6146,Z340,Z340⟩,⟨Z1354,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1354,Z1354⟩,(R u109 Z2412 109),Z3879⟩,⟨⟨(R Z536 u27 27),Z6420,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z7474 u16 16) u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R Z4962 u56 56) u120 120)⟩,⟨⟨(R Z906 u17 17),Z6668,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u98 Z1969 98),Z7785,(R u98 Z1969 98),(R u98 Z1969 98)⟩,(R (R Z3049 u91 91) u124 124),Z5401⟩⟩,⟨⟨⟨Z175,(R Z5982 u88 88),Z175,Z175⟩,⟨Z1154,(R (R Z6944 u16 16) u80 80),Z1154,Z1154⟩,(R u60 Z2254 60),Z3555⟩,⟨⟨Z366,Z6262,Z366,Z366⟩,⟨Z1451,(R (R Z7406 u16 16) u80 80),Z1451,Z1451⟩,(R Z2485 u80 80),Z4770⟩,⟨⟨Z568,(R Z6478 u88 88),Z568,Z568⟩,⟨(R u98 Z1755 98),(R Z7505 u88 88),(R u98 Z1755 98),(R u98 Z1755 98)⟩,Z2779,(R (R Z5196 u27 27) u91 91)⟩,⟨⟨Z968,Z6770,Z968,Z968⟩,⟨Z2045,(R Z7842 u64 64),Z2045,Z2045⟩,Z3158,(R (R Z5452 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5587 u27 27) u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1001,Z6799,Z1001,Z1001⟩,Z2159,Z3320⟩,⟨⟨(R u14 Z261 14),(R (R Z6042 u16 16) u80 80),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1212,(R Z7111 u88 88),Z1212,Z1212⟩,(R u109 Z2318 109),Z3733⟩,⟨⟨(R u65 Z447 65),(R (R Z6326 u16 16) u80 80),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1493 93),(R (R Z7435 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 (R u98 Z2554 98) 113),Z4815⟩,⟨⟨Z611,Z6586,Z611,Z611⟩,⟨(R u36 Z1828 36),(R Z7654 u88 88),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u113 Z2928 113),(R (R Z5294 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5661 u27 27) u91 91),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1031,Z6830,Z1031,Z1031⟩,Z2199,Z3417⟩,⟨⟨(R Z299 u78 78),Z6102,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1323,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1323,Z1323⟩,(R u45 Z2335 45),Z3830⟩,⟨⟨Z500,Z6368,Z500,Z500⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z7461 u16 16) u80 80),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,(R u113 Z2613 113),Z4887⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z6624,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u98 Z1951 98),Z7721,(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z2992,(R (R Z5348 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5839 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1108,Z6867,Z1108,Z1108⟩,Z2239,Z3491⟩,⟨⟨(R Z349 u103 103),Z6156,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1358,Z7363,Z1358,Z1358⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3884⟩,⟨⟨Z545,Z6434,Z545,Z545⟩,⟨(R u93 Z1593 93),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2714 113),(R (R Z4991 u27 27) u91 91)⟩,⟨⟨Z926,Z6704,Z926,Z926⟩,⟨(R u39 Z1987 39),Z7801,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u60 Z3056 60),Z5420⟩⟩,⟨⟨⟨Z184,Z5998,Z184,Z184⟩,⟨Z1186,(R Z6973 u88 88),Z1186,Z1186⟩,(R u60 Z2261 60),Z3589⟩,⟨⟨(R Z379 u16 16),Z6278,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R Z7412 u16 16) u80 80),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,(R u113 Z2506 113),Z4782⟩,⟨⟨Z575,Z6502,Z575,Z575⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u100 100),Z7532,(R (R u98 (R Z1761 u97 97) 98) u100 100),(R (R u98 (R Z1761 u97 97) 98) u100 100)⟩,(R Z2783 u120 120),Z5208⟩,⟨⟨(R (R Z984 u81 81) u91 91),(R (R Z6779 u16 16) u80 80),(R (R Z984 u81 81) u91 91),(R (R Z984 u81 81) u91 91)⟩,(R (R (R Z2079 u100 100) u103 103) u120 120),Z3195,Z5462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5512,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z990,(R (R Z6785 u16 16) u80 80),Z990,Z990⟩,(R u45 Z2084 45),Z3209⟩,⟨⟨(R Z192 u100 100),Z6008,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R Z1196 u88 88),(R (R Z7074 u16 16) u80 80),(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2281,Z3618⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z6300 u16 16) u80 80),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 Z1473 29),(R (R Z7421 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2515 113),Z4790⟩,⟨⟨(R Z586 u16 16),Z6522,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1811,(R Z7572 u88 88),Z1811,Z1811⟩,(R u63 Z2805 63),(R (R Z5223 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5599,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1007,Z6807,Z1007,Z1007⟩,Z2172,Z3339⟩,⟨⟨Z276,Z6058,Z276,Z276⟩,⟨(R Z1224 u56 56),Z7145,(R Z1224 u56 56),(R Z1224 u56 56)⟩,(R u109 Z2323 109),Z3758⟩,⟨⟨(R u14 Z466 14),(R (R Z6338 u16 16) u80 80),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1498 93),(R (R Z7440 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,Z2575,Z4831⟩,⟨⟨(R Z616 u80 80),Z6596,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z7669 u88 88),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2946,Z5316⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R (R Z5694 u27 27) u56 56) u91 91) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1040 u88 88),Z6849,(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2220,Z3451⟩,⟨⟨(R u39 Z318 39),Z6118,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1336,(R (R Z7296 u16 16) u80 80),Z1336,Z1336⟩,(R u109 Z2356 109),Z3868⟩,⟨⟨(R Z508 u78 78),Z6384,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1533 93),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2626,Z4939⟩,⟨⟨(R Z773 u80 80),Z6640,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1960,Z7772,Z1960,Z1960⟩,(R Z2998 u124 124),(R (R (R (R Z5359 u27 27) u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨Z158,Z5962,Z158,Z158⟩,⟨Z1140,(R (R Z6886 u16 16) u80 80),Z1140,Z1140⟩,(R u60 Z2245 60),Z3501⟩,⟨⟨Z354,Z6200,Z354,Z354⟩,⟨(R u60 Z1428 60),(R (R Z7398 u16 16) u80 80),(R u60 Z1428 60),(R u60 Z1428 60)⟩,Z2469,Z4737⟩,⟨⟨Z560,(R Z6458 u88 88),Z560,Z560⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R (R Z7487 u16 16) u64 64) u80 80),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,(R Z2756 u56 56),(R (R Z5025 u56 56) u120 120)⟩,⟨⟨(R Z932 u81 81),Z6734,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u39 (R u36 Z2031 36) 39),Z7821,(R u39 (R u36 Z2031 36) 39),(R u39 (R u36 Z2031 36) 39)⟩,(R u60 Z3067 60),Z5434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5533,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z994,(R (R Z6790 u16 16) u80 80),Z994,Z994⟩,(R u109 Z2116 109),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨(R u65 Z226 65),Z6018,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1200,(R (R Z7080 u16 16) u80 80),Z1200,Z1200⟩,(R (R Z2294 u100 100) u124 124),Z3675⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z6308 u16 16) u80 80),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u93 Z1486 93),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2529 49),Z4799⟩,⟨⟨Z594,Z6570,Z594,Z594⟩,⟨(R (R Z1815 u97 97) u100 100),Z7605,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,(R (R Z2836 u103 103) u120 120),(R (R Z5243 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5621 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1018,Z6812,Z1018,Z1018⟩,(R u98 Z2179 98),Z3373⟩,⟨⟨Z286,Z6074,Z286,Z286⟩,⟨(R u93 Z1286 93),(R (R Z7173 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2328 109),Z3763⟩,⟨⟨(R u14 Z477 14),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z7453 u16 16) u80 80),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R u49 Z2588 49),(R (R (R (R Z4845 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6608,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u109 Z1917 109),Z7705,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2965,Z5325⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5718,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1077 93),Z6856,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2225,Z3456⟩,⟨⟨Z331,Z6138,Z331,Z331⟩,⟨Z1347,(R (R Z7301 u16 16) u80 80),Z1347,Z1347⟩,(R u109 Z2361 109),Z3876⟩,⟨⟨Z513,Z6414,Z513,Z513⟩,⟨(R u29 Z1556 29),(R (R Z7471 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R (R Z2676 u120 120) u124 124),Z4952⟩,⟨⟨Z894,Z6658,Z894,Z894⟩,⟨Z1966,Z7779,Z1966,Z1966⟩,(R (R Z3046 u124 124) u127 127),Z5371⟩⟩,⟨⟨⟨Z162,Z5976,Z162,Z162⟩,⟨(R Z1145 u88 88),(R (R Z6939 u16 16) u80 80),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u60 (R u36 Z2250 36) 60),Z3546⟩,⟨⟨Z360,(R (R Z6234 u16 16) u80 80),Z360,Z360⟩,⟨(R u60 Z1433 60),(R (R Z7403 u16 16) u80 80),(R u60 Z1433 60),(R u60 Z1433 60)⟩,Z2482,(R (R Z4747 u56 56) u120 120)⟩,⟨⟨(R Z564 u91 91),(R Z6468 u88 88),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R (R Z1656 u80 80) u88 88),Z7495,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z2770,(R (R Z5047 u56 56) u120 120)⟩,⟨⟨(R (R Z957 u17 17) u27 27),(R (R Z6749 u16 16) u80 80),(R (R Z957 u17 17) u27 27),(R (R Z957 u17 17) u27 27)⟩,⟨(R u39 Z2039 39),(R Z7832 u64 64),(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R u109 (R u93 Z3141 93) 109),(R (R Z5443 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5568 u56 56) u120 120),Z35,Z35⟩,⟨Z998,(R Z6794 u88 88),Z998,Z998⟩,Z2136,Z3317⟩,⟨⟨Z244,Z6030,Z244,Z244⟩,⟨Z1206,(R Z7095 u88 88),Z1206,Z1206⟩,(R u109 Z2315 109),Z3703⟩,⟨⟨(R u65 Z440 65),(R (R Z6320 u16 16) u80 80),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1490 93),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 (R u98 Z2551 98) 113),(R (R Z4809 u56 56) u120 120)⟩,⟨⟨Z605,Z6578,Z605,Z605⟩,⟨(R u36 Z1825 36),Z7620,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2893,Z5261⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z5654 u27 27) u91 91),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1025,(R Z6822 u88 88),Z1025,Z1025⟩,Z2189,Z3399⟩,⟨⟨(R Z295 u78 78),Z6084,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1307,(R (R Z7195 u16 16) u80 80),Z1307,Z1307⟩,(R u45 Z2332 45),Z3811⟩,⟨⟨Z489,(R Z6356 u88 88),Z489,Z489⟩,⟨(R u29 Z1507 29),(R (R Z7458 u16 16) u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2604 113),Z4857⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z6618,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R Z1945 u34 34),Z7715,(R Z1945 u34 34),(R Z1945 u34 34)⟩,Z2989,(R (R Z5336 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5739 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1095,Z6863,Z1095,Z1095⟩,Z2236,Z3465⟩,⟨⟨Z343,Z6148,Z343,Z343⟩,⟨Z1355,Z7323,Z1355,Z1355⟩,(R u109 Z2421 109),Z3880⟩,⟨⟨Z539,Z6424,Z539,Z539⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z7475 u16 16) u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u49 Z2682 49),(R (R Z4967 u27 27) u91 91)⟩,⟨⟨(R Z907 u17 17),Z6676,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1974,Z7797,Z1974,Z1974⟩,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R Z5404 u56 56) u120 120)⟩⟩,⟨⟨⟨Z178,(R Z5984 u88 88),Z178,Z178⟩,⟨Z1155,Z6950,Z1155,Z1155⟩,(R u60 (R u36 Z2256 36) 60),Z3564⟩,⟨⟨Z369,Z6266,Z369,Z369⟩,⟨Z1453,(R (R Z7409 u16 16) u80 80),Z1453,Z1453⟩,(R Z2486 u80 80),Z4773⟩,⟨⟨Z569,(R Z6484 u88 88),Z569,Z569⟩,⟨(R u98 Z1756 98),(R Z7506 u88 88),(R u98 Z1756 98),(R u98 Z1756 98)⟩,Z2780,Z5197⟩,⟨⟨Z969,Z6771,Z969,Z969⟩,⟨(R u36 Z2048 36),(R Z7845 u64 64),(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R (R Z3181 u61 61) u64 64),Z5457⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5589 u27 27) u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1002,Z6800,Z1002,Z1002⟩,(R u98 Z2164 98),Z3323⟩,⟨⟨(R u14 Z262 14),(R (R Z6044 u16 16) u80 80),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1213,(R Z7112 u88 88),Z1213,Z1213⟩,(R u109 Z2319 109),Z3735⟩,⟨⟨Z455,(R (R Z6328 u16 16) u80 80),Z455,Z455⟩,⟨(R u93 Z1494 93),(R (R Z7436 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2555 113),Z4820⟩,⟨⟨(R Z612 u80 80),Z6588,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u36 Z1835 36),(R Z7655 u88 88),(R u36 Z1835 36),(R u36 Z1835 36)⟩,(R u113 Z2933 113),(R (R Z5308 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5674 u27 27) u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1035,Z6831,Z1035,Z1035⟩,Z2205,Z3422⟩,⟨⟨Z300,Z6106,Z300,Z300⟩,⟨Z1327,Z7262,Z1327,Z1327⟩,(R u45 (R u14 Z2336 14) 45),Z3854⟩,⟨⟨Z501,Z6374,Z501,Z501⟩,⟨(R u93 Z1527 93),(R (R Z7462 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2614 113),Z4923⟩,⟨⟨Z767,(R Z6628 u64 64),Z767,Z767⟩,⟨Z1953,Z7730,Z1953,Z1953⟩,(R Z2993 u124 124),Z5350⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5848 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1111,Z6869,Z1111,Z1111⟩,Z2240,Z3493⟩,⟨⟨(R Z350 u103 103),(R (R Z6174 u16 16) u80 80),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1359,Z7364,Z1359,Z1359⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3885⟩,⟨⟨Z547,Z6440,Z547,Z547⟩,⟨Z1606,(R (R Z7481 u16 16) u80 80),Z1606,Z1606⟩,(R u113 Z2719 113),(R (R Z4993 u27 27) u91 91)⟩,⟨⟨Z927,(R (R Z6716 u16 16) u80 80),Z927,Z927⟩,⟨(R u39 Z1993 39),Z7806,(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R u60 Z3060 60),(R (R Z5427 u56 56) u120 120)⟩⟩,⟨⟨⟨Z188,Z6000,Z188,Z188⟩,⟨Z1187,Z7004,Z1187,Z1187⟩,(R u60 (R u36 Z2262 36) 60),Z3613⟩,⟨⟨Z380,Z6284,Z380,Z380⟩,⟨(R (R Z1463 u91 91) u124 124),(R (R Z7415 u16 16) u80 80),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,(R u113 Z2507 113),Z4784⟩,⟨⟨Z579,Z6504,Z579,Z579⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),Z7534,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,(R Z2784 u120 120),Z5211⟩,⟨⟨(R Z985 u81 81),(R (R Z6780 u16 16) u80 80),(R Z985 u81 81),(R Z985 u81 81)⟩,(R (R Z2080 u103 103) u120 120),Z3198,(R (R Z5477 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5521 u27 27) u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z991,(R (R Z6786 u16 16) u80 80),Z991,Z991⟩,(R Z2107 u33 33),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R Z193 u100 100),Z6012,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R Z1197 u88 88),(R (R Z7075 u16 16) u80 80),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R Z2291 u124 124),Z3619⟩,⟨⟨(R Z402 u88 88),(R (R (R Z6302 u16 16) u80 80) u88 88),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z4792⟩,⟨⟨(R Z588 u16 16),Z6524,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),Z7582,(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,(R u63 (R u39 Z2807 39) 63),Z5224⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5602,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1008,Z6809,Z1008,Z1008⟩,(R u98 Z2173 98),Z3351⟩,⟨⟨Z277,Z6066,Z277,Z277⟩,⟨(R Z1226 u56 56),Z7146,(R Z1226 u56 56),(R Z1226 u56 56)⟩,(R u109 Z2324 109),Z3759⟩,⟨⟨(R u14 Z471 14),(R (R Z6342 u16 16) u80 80),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u93 Z1499 93),(R (R Z7441 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2576 49),(R (R Z4834 u56 56) u120 120)⟩,⟨⟨(R Z617 u80 80),Z6602,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z7675 u88 88),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,(R u60 Z2958 60),Z5318⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5696 u27 27) u91 91),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1041 u88 88),Z6850,(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z2222,Z3452⟩,⟨⟨(R u39 Z320 39),(R Z6122 u88 88),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1337,(R (R Z7298 u16 16) u80 80),Z1337,Z1337⟩,(R u109 Z2357 109),Z3873⟩,⟨⟨(R Z510 u78 78),Z6388,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1535 93),(R (R Z7468 u16 16) u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2628,(R (R Z4940 u27 27) u91 91)⟩,⟨⟨(R Z774 u80 80),Z6648,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u98 Z1961 98),Z7776,(R u98 Z1961 98),(R u98 Z1961 98)⟩,Z2999,(R (R Z5361 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z5970 u16 16) u80 80),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R Z1142 u88 88),(R (R Z6932 u16 16) u80 80),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u36 Z2247 36),Z3503⟩,⟨⟨Z356,Z6202,Z356,Z356⟩,⟨(R u60 Z1429 60),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u60 Z1429 60),(R u60 Z1429 60)⟩,Z2472,Z4738⟩,⟨⟨(R Z561 u91 91),(R Z6460 u88 88),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨Z1639,(R Z7489 u88 88),Z1639,Z1639⟩,(R Z2757 u56 56),Z5036⟩,⟨⟨(R Z933 u81 81),Z6735,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u39 Z2032 39),(R Z7822 u64 64),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u60 Z3068 60),Z5436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5535,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z995,(R (R Z6791 u16 16) u80 80),Z995,Z995⟩,(R u109 Z2121 109),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨(R u65 Z227 65),Z6020,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1202,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1202,Z1202⟩,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z3680⟩,⟨⟨(R u1 Z408 1),(R (R Z6314 u16 16) u80 80),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1487 93),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2531 49),(R (R Z4801 u27 27) u91 91)⟩,⟨⟨Z599,Z6572,Z599,Z599⟩,⟨(R (R Z1817 u97 97) u103 103),Z7606,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z5252 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z5634 u56 56) u120 120),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1019,Z6815,Z1019,Z1019⟩,(R u98 Z2180 98),Z3375⟩,⟨⟨Z289,Z6078,Z289,Z289⟩,⟨(R u93 Z1287 93),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2329,Z3764⟩,⟨⟨(R u14 Z478 14),Z6350,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1504 29),(R (R Z7454 u16 16) u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2591 49),(R (R Z4847 u27 27) u91 91)⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z6612,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R (R Z1920 u97 97) u103 103),Z7706,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2978,(R (R Z5328 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5719,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1082 93),Z6857,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2230,Z3458⟩,⟨⟨Z332,Z6140,Z332,Z332⟩,⟨Z1348,(R (R Z7303 u16 16) u80 80),Z1348,Z1348⟩,(R u109 Z2363 109),Z3877⟩,⟨⟨Z519,Z6416,Z519,Z519⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z7472 u16 16) u80 80),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R (R Z2678 u100 100) u124 124),(R (R Z4954 u27 27) u91 91)⟩,⟨⟨(R Z904 u17 17),Z6660,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u98 Z1967 98),Z7780,(R u98 Z1967 98),(R u98 Z1967 98)⟩,(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R Z5386 u56 56) u120 120)⟩⟩,⟨⟨⟨Z172,Z5978,Z172,Z172⟩,⟨(R Z1147 u88 88),(R (R Z6941 u16 16) u80 80),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u36 Z2251 36),Z3547⟩,⟨⟨Z363,Z6238,Z363,Z363⟩,⟨(R Z1434 u27 27),(R (R Z7404 u16 16) u80 80),(R Z1434 u27 27),(R Z1434 u27 27)⟩,(R Z2483 u80 80),Z4768⟩,⟨⟨Z565,(R Z6470 u88 88),Z565,Z565⟩,⟨(R (R Z1657 u80 80) u88 88),Z7498,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z2777,Z5193⟩,⟨⟨(R Z959 u17 17),(R (R Z6764 u16 16) u80 80),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u36 Z2041 36),Z7840,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u109 (R u93 Z3150 93) 109),(R (R Z5448 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5573 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z999,Z6795,Z999,Z999⟩,Z2146,Z3318⟩,⟨⟨Z247,Z6034,Z247,Z247⟩,⟨Z1207,Z7100,Z1207,Z1207⟩,(R u109 Z2316 109),Z3706⟩,⟨⟨(R u65 Z441 65),(R (R Z6322 u16 16) u80 80),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1491 93),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2552 113),Z4811⟩,⟨⟨Z606,Z6580,Z606,Z606⟩,⟨(R u36 Z1826 36),(R Z7652 u88 88),(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R u49 Z2907 49),(R (R Z5264 u56 56) u120 120)⟩⟩,⟨⟨⟨Z88,(R (R Z5656 u27 27) u91 91),Z88,Z88⟩,⟨Z1029,(R Z6823 u88 88),Z1029,Z1029⟩,Z2197,Z3412⟩,⟨⟨(R Z297 u78 78),Z6088,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1321,(R (R Z7197 u16 16) u80 80),Z1321,Z1321⟩,(R u45 (R u14 Z2333 14) 45),Z3813⟩,⟨⟨Z495,Z6358,Z495,Z495⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z7459 u16 16) u80 80),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u113 Z2605 113),(R (R Z4872 u56 56) u120 120)⟩,⟨⟨Z724,Z6620,Z724,Z724⟩,⟨(R Z1946 u34 34),Z7716,(R Z1946 u34 34),(R Z1946 u34 34)⟩,Z2990,Z5341⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5748 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1098,Z6864,Z1098,Z1098⟩,Z2237,Z3488⟩,⟨⟨Z347,Z6152,Z347,Z347⟩,⟨Z1356,Z7344,Z1356,Z1356⟩,Z2435,Z3881⟩,⟨⟨Z542,Z6426,Z542,Z542⟩,⟨(R u93 Z1581 93),(R (R Z7476 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2708 113),(R (R Z4979 u27 27) u91 91)⟩,⟨⟨Z920,Z6692,Z920,Z920⟩,⟨(R u39 Z1983 39),Z7798,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u60 Z3054 60),(R (R Z5413 u56 56) u120 120)⟩⟩,⟨⟨⟨Z179,Z5994,Z179,Z179⟩,⟨Z1158,Z6951,Z1158,Z1158⟩,(R u60 (R u36 Z2259 36) 60),Z3566⟩,⟨⟨Z372,Z6268,Z372,Z372⟩,⟨Z1456,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1456,Z1456⟩,(R Z2487 u80 80),Z4777⟩,⟨⟨Z573,(R Z6488 u88 88),Z573,Z573⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u100 100),(R (R Z7511 u64 64) u88 88),(R (R u98 (R Z1759 u97 97) 98) u100 100),(R (R u98 (R Z1759 u97 97) 98) u100 100)⟩,(R Z2781 u120 120),Z5201⟩,⟨⟨Z981,Z6772,Z981,Z981⟩,⟨Z2071,(R Z7852 u64 64),Z2071,Z2071⟩,(R (R Z3182 u61 61) u64 64),Z5458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5591 u27 27) u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1003,Z6803,Z1003,Z1003⟩,Z2165,Z3327⟩,⟨⟨(R u14 Z264 14),Z6046,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1215,Z7137,Z1215,Z1215⟩,(R u109 Z2320 109),Z3738⟩,⟨⟨Z459,(R (R Z6330 u16 16) u80 80),Z459,Z459⟩,⟨(R u93 Z1495 93),(R (R Z7437 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 (R u98 Z2556 98) 113),(R (R Z4822 u56 56) u120 120)⟩,⟨⟨(R Z613 u80 80),Z6590,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u36 Z1836 36),(R Z7660 u88 88),(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u113 Z2934 113),Z5313⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R (R Z5676 u27 27) u56 56) u91 91) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1036 u88 88),Z6832,(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z2209,Z3424⟩,⟨⟨(R u39 Z309 39),(R (R Z6110 u16 16) u80 80),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1330,Z7269,Z1330,Z1330⟩,(R u45 Z2337 45),Z3859⟩,⟨⟨Z505,Z6378,Z505,Z505⟩,⟨(R u93 Z1528 93),(R (R Z7463 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2615 113),(R (R Z4925 u27 27) u91 91)⟩,⟨⟨Z768,Z6630,Z768,Z768⟩,⟨Z1954,Z7769,Z1954,Z1954⟩,(R Z2994 u124 124),(R (R Z5352 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5954,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1114,Z6871,Z1114,Z1114⟩,Z2241,Z3495⟩,⟨⟨(R Z351 u103 103),Z6178,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1413,Z7370,Z1413,Z1413⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3886⟩,⟨⟨Z551,Z6444,Z551,Z551⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7484 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2731,(R (R Z4996 u27 27) u91 91)⟩,⟨⟨Z929,Z6718,Z929,Z929⟩,⟨(R u39 Z1996 39),Z7818,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u60 Z3061 60),Z5429⟩⟩,⟨⟨⟨(R Z189 u100 100),Z6002,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1190,Z7060,Z1190,Z1190⟩,Z2269,Z3614⟩,⟨⟨Z383,(R (R Z6294 u16 16) u80 80),Z383,Z383⟩,⟨(R (R Z1464 u91 91) u124 124),(R (R Z7416 u16 16) u80 80),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,(R u113 Z2508 113),Z4785⟩,⟨⟨Z580,Z6508,Z580,Z580⟩,⟨(R u98 (R Z1763 u97 97) 98),Z7554,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,Z2785,Z5215⟩,⟨⟨(R (R Z986 u81 81) u91 91),(R (R (R Z6781 u16 16) u80 80) u88 88),(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,(R (R (R Z2081 u100 100) u103 103) u120 120),Z3205,(R (R Z5490 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21459 ok21459)
