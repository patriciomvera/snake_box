import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s36234 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490139) (lf 9076734934150581715000) (lf 57349)) (node (lf 128104447402149) (lf 11543167020) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535388921925) (lf 105561438289974) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792478765) (lf 738667307924226060) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9740205143286557491204) (lf 1376419) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 35737416622125) (lf 16107044942) (lf 35737416622125) (lf 35737416622125)) (node (lf 131955422757064) (lf 1130511268139532302) (lf 131955422757064) (lf 131955422757064)) (node (lf 1153054011731837136) (lf 8560027921910960783380) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 83418980840614172431630340) (lf 112163273637964) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362543129) (lf 963853891463200792) (lf 4362543129) (lf 4362543129)) (node (lf 8389369941) (lf 1130537658029604902) (lf 8389369941) (lf 8389369941)) (node (lf 1720439936224313406) (lf 101158828245024) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 14765490316) (lf 1080973872671359048) (lf 14765490316) (lf 14765490316)) (node (lf 11806208975238779568160) (lf 112161461338188) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852564517) (lf 9002677715489687502856) (lf 7852564517) (lf 7852564517)) (node (lf 3457327) (lf 8707908128071660404772) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335435) (lf 3211625) (lf 1153035866970128452) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 11677630510) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871749) (lf 918844280784126024) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080994218401956012) (lf 9076473702282449567758) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1006739467) (lf 688163) (lf 1006739467) (lf 1006739467)) (node (lf 1482805) (lf 711652309242986520) (lf 1482805) (lf 1482805)) (node (lf 64327672045589) (lf 1130537656821645332) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389566565) (lf 1107967979624333334) (lf 8389566565) (lf 8389566565))) (node (node (lf 47830836371463) (lf 1008900885470511148) (lf 47830836371463) (lf 47830836371463)) (node (lf 516147) (lf 918821190502891550) (lf 516147) (lf 516147)) (node (lf 15101321431) (lf 1130534360702631992) (lf 15101321431) (lf 15101321431)) (node (lf 3178761) (lf 140750642249760) (lf 3178761) (lf 3178761))) (node (node (lf 53330676293663) (lf 1080981571400237142) (lf 53330676293663) (lf 53330676293663)) (node (lf 55531042021381) (lf 7527172396562072010796) (lf 55531042021381) (lf 55531042021381)) (node (lf 7986815079) (lf 738665108900970504) (lf 7986815079) (lf 7986815079)) (node (lf 3506487) (lf 1153022670817132582) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9463472261) (lf 3408241) (lf 8781713142954398154832) (lf 9463472261)) (node (lf 95119232770189) (lf 13422362678) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898083468) (lf 1130494775062216712) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131957436268774) (lf 8781388847497343172622) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 11610988677) (lf 878307490654584856) (lf 11610988677) (lf 11610988677)) (node (lf 134702591025317) (lf 774702704428941336) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101255881) (lf 137999715434528) (lf 15101255881) (lf 15101255881)) (node (lf 974935) (lf 9002839852772854530070) (lf 974935) (lf 974935))) (node (node (lf 963857191877664902) (lf 95668451377198) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4362575925) (lf 783720904437121068) (lf 4362575925) (lf 4362575925)) (node (lf 141302345474257) (lf 140754334384208) (lf 141302345474257) (lf 141302345474257)) (node (lf 3260687) (lf 140753863868448) (lf 3260687) (lf 3260687))) (node (node (lf 10773348927599370608674) (lf 117657945423896) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1468229558850879494) (lf 7527172397661583638574) (lf 1468229558850879494) (lf 1468229558850879494)) (node (lf 1908841) (lf 8560117987306438590472) (lf 1908841) (lf 1908841)) (node (lf 3178821) (lf 1153055656166457382) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617368583) (lf 3441021) (lf 1153056760375722092) (lf 2617368583)) (node (lf 61026049810471) (lf 112163608428616) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843434569) (lf 1130504670935449612) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129454063665) (lf 1153049057485979662) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 95667109314694) (lf 107212987547678) (lf 95667109314694) (lf 95667109314694)) (node (lf 34638307581975) (lf 900803493190090776) (lf 34638307581975) (lf 34638307581975)) (node (lf 1827037) (lf 1130511269615927332) (lf 1827037) (lf 1827037)) (node (lf 206716105818216) (lf 1153056754604359702) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 101715094462613) (lf 112163272884278) (lf 101715094462613) (lf 101715094462613)) (node (lf 532543) (lf 112161460944950) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 1130538762775740532) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 7674674287159932289060) (lf 3178789) (lf 3178789))) (node (node (lf 1368103) (lf 131951999451166) (lf 1368103) (lf 1368103)) (node (lf 114912455598217) (lf 7379562419573154644020) (lf 114912455598217) (lf 114912455598217)) (node (lf 1049465172316979368) (lf 8707908112678497615880) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3178833) (lf 140753058463792) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 155659) (lf 3408225) (lf 9003074058645175894072) (lf 155659)) (node (lf 101716168319113) (lf 11543363628) (lf 101716168319113) (lf 101716168319113)) (node (lf 51132727140421) (lf 1080973869248479286) (lf 51132727140421) (lf 51132727140421)) (node (lf 68726792429613) (lf 9002749775282748817420) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 110511187370119) (lf 11678277678) (lf 110511187370119) (lf 110511187370119)) (node (lf 1369129474381430828) (lf 16107044948) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 7718215763) (lf 1130534357884059662) (lf 7718215763) (lf 7718215763)) (node (lf 7986913395) (lf 9002839851673342902292) (lf 7986913395) (lf 7986913395))) (node (node (lf 10268876933) (lf 13087604820) (lf 10268876933) (lf 10268876933)) (node (lf 101716973658265) (lf 783718704742776862) (lf 101716973658265) (lf 101716973658265)) (node (lf 1810637) (lf 138001863180336) (lf 1810637) (lf 1810637)) (node (lf 17248813248) (lf 135247849455648) (lf 17248813248) (lf 17248813248))) (node (node (lf 52229017165839) (lf 1080976071694614604) (lf 52229017165839) (lf 52229017165839)) (node (lf 141300197744825) (lf 7379481350381815316524) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443580645) (lf 6789077433839769534472) (lf 16443580645) (lf 16443580645)) (node (lf 3244337) (lf 1153049058962374692) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7158066364012550996100) (lf 3391851) (lf 9076861041537218084932) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 11677958190) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323589) (lf 109959484964936) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584211051) (lf 78068547059726) (lf 7584211051) (lf 7584211051))) (node (node (lf 11476770955) (lf 14362894422) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864341) (lf 711652312329994264) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544308434414017740820) (lf 1130493676490096662) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7852433461) (lf 6789140491931134230550) (lf 7852433461) (lf 7852433461))) (node (node (lf 84023517546404981246148614) (lf 107213927448620) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564861) (lf 86869740535838) (lf 1564861) (lf 1564861)) (node (lf 1843297) (lf 1130517868833275972) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 1107999865461932064) (lf 3326217) (lf 3326217))) (node (node (lf 10625756967207516225560) (lf 131954482577520) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 11953940565911115702276) (lf 94566322176044) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 909415) (lf 9002749773083725561864) (lf 909415) (lf 909415)) (node (lf 3309881) (lf 8560226090190170095654) (lf 3309881) (lf 3309881)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 9076870055333542608976) (lf 10000375941)) (node (lf 846771849111306380) (lf 14362001462) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436465167) (lf 1130517864806744072) (lf 5436465167) (lf 5436465167)) (node (lf 131957436235950) (lf 9076545759876487626766) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 918828891447050372) (lf 878296495940796446) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322458773) (lf 783709901670432792) (lf 134702322458773) (lf 134702322458773)) (node (lf 15034138824) (lf 138001863180320) (lf 15034138824) (lf 15034138824)) (node (lf 65428660084791) (lf 1153029266813255702) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 13745439023113) (lf 900818892459933748) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107765) (lf 918828893258481708) (lf 8389107765) (lf 8389107765)) (node (lf 876645) (lf 1130538761970434152) (lf 876645) (lf 876645)) (node (lf 3162391) (lf 7674593222366639472676) (lf 3162391) (lf 3162391))) (node (node (lf 99517413531813) (lf 11275583518) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436416069) (lf 8855337970971087274030) (lf 5436416069) (lf 5436416069)) (node (lf 7584161865) (lf 8560172030501967134728) (lf 7584161865) (lf 7584161865)) (node (lf 3342661) (lf 140749836845104) (lf 3342661) (lf 3342661)))) (node (node (node (lf 319495) (lf 3359103) (lf 319495) (lf 319495)) (node (lf 91277957943849737030778894) (lf 123158724870216) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192781) (lf 1130533258238197772) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107241) (lf 1153055654555844622) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1204243) (lf 89620801880094) (lf 1204243) (lf 1204243)) (node (lf 93696104703966975552176150) (lf 83571205652504) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827027) (lf 1130533259848810532) (lf 1827027) (lf 1827027)) (node (lf 206715971502136) (lf 882795691481792544) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 12416393367) (lf 10939760694) (lf 12416393367) (lf 12416393367)) (node (lf 4228243487) (lf 900825489865244736) (lf 4228243487) (lf 4228243487)) (node (lf 1925283) (lf 1152998479547695112) (lf 1925283) (lf 1925283)) (node (lf 3326245) (lf 7674728330355460833316) (lf 3326245) (lf 3326245))) (node (node (lf 88859811120685952352403462) (lf 1376310) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15638077641) (lf 900818886755680308) (lf 15638077641) (lf 15638077641)) (node (lf 7449976939) (lf 9003074032256896827400) (lf 7449976939) (lf 7449976939)) (node (lf 3375445) (lf 1108016358136594480) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 9076897063737167347768) (lf 1204357)) (node (lf 828755251310133384) (lf 131952938975276) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 51132458639373) (lf 117653516173366) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507057873101) (lf 8707800028486463782924) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 110512261243017) (lf 1597494) (lf 110512261243017) (lf 110512261243017)) (node (lf 1369155863667154988) (lf 14362312790) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 14430134419) (lf 1130494775867523092) (lf 14430134419) (lf 14430134419)) (node (lf 16443662515) (lf 9002947938064399990804) (lf 16443662515) (lf 16443662515))) (node (node (lf 810731505810817156) (lf 783720904101576748) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105565532881048) (lf 7379472335485979164702) (lf 105565532881048) (lf 105565532881048)) (node (lf 794719) (lf 138004682096688) (lf 794719) (lf 794719)) (node (lf 3195139) (lf 1098979471933243424) (lf 3195139) (lf 3195139))) (node (node (lf 105014031999119) (lf 13086916686) (lf 105014031999119) (lf 105014031999119)) (node (lf 140750441922748) (lf 810742496564248620) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906676933) (lf 1153003977105915912) (lf 15906676933) (lf 15906676933)) (node (lf 3277107) (lf 1153052357497307172) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2483101701) (lf 3309933) (lf 9076897070334237114436) (lf 2483101701)) (node (lf 59926672416811) (lf 112162266251316) (lf 59926672416811) (lf 59926672416811)) (node (lf 121509793800333) (lf 123153624596564) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960527) (lf 1107963581577822222) (lf 7449960527) (lf 7449960527))) (node (node (lf 909820592747806859) (lf 16107724912) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 101716973740197) (lf 900812294651969560) (lf 101716973740197) (lf 101716973740197)) (node (lf 6376054807) (lf 1130511268676403222) (lf 6376054807) (lf 6376054807)) (node (lf 16443654324) (lf 8781388851895389683734) (lf 16443654324) (lf 16443654324))) (node (node (lf 118208171548823) (lf 864786796906020910) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564851) (lf 7527172388865490616350) (lf 1564851) (lf 1564851)) (node (lf 12986944728738600452128) (lf 1130537660042870852) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522827) (lf 1108013059601661984) (lf 3522827) (lf 3522827))) (node (node (lf 417827) (lf 95667712540696) (lf 417827) (lf 417827)) (node (lf 918844288368394372) (lf 918829986595913774) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 843815) (lf 1153012773199069192) (lf 843815) (lf 843815)) (node (lf 3506491) (lf 1153035864956862502) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 9076861061328427384936) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 109964048269376) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449862223) (lf 1130537656016338952) (lf 7449862223) (lf 7449862223)) (node (lf 62129856946257) (lf 140747018207246) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 43433863667727) (lf 89620801306654) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002839869819446395028) (lf 8855220865286147522584) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15034024088) (lf 138004682096672) (lf 15034024088) (lf 15034024088)) (node (lf 16577872086) (lf 9076843001849941131286) (lf 16577872086) (lf 16577872086))) (node (node (lf 31337759301641) (lf 107214463942708) (lf 31337759301641) (lf 31337759301641)) (node (lf 1581245) (lf 95668786921518) (lf 1581245) (lf 1581245)) (node (lf 13060808272824844976162) (lf 1130537662727225452) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3359007) (lf 936838887815643172) (lf 3359007) (lf 3359007))) (node (node (lf 125906229469349) (lf 10603642910) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436416009) (lf 1080959575597367342) (lf 5436416009) (lf 5436416009)) (node (lf 128108608430249) (lf 9076680864566774104072) (lf 128108608430249) (lf 128108608430249)) (node (lf 3260743) (lf 1044949469739221040) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10134610055) (lf 3473791) (lf 10134610055) (lf 10134610055)) (node (lf 105015105872015) (lf 13690896460) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396716473473078771784) (lf 140754333827084) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 132507192074449) (lf 1153003977911222292) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013707411) (lf 95668787241006) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813337) (lf 900803496679899160) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056403) (lf 140754334023716) (lf 2056403) (lf 2056403)) (node (lf 1711436585663037500) (lf 1107975676205760544) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 12416393353) (lf 105564055699520) (lf 12416393353) (lf 12416393353)) (node (lf 12953575583) (lf 109962437705800) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 5534689829625983565832) (lf 1876069) (lf 1876069)) (node (lf 3260711) (lf 9076680879959936892964) (lf 3260711) (lf 3260711))) (node (node (lf 127005338427527) (lf 1376334) (lf 127005338427527) (lf 127005338427527)) (node (lf 1044949476249731208) (lf 900818889842688052) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040943819) (lf 1153052355618258952) (lf 16040943819) (lf 16040943819)) (node (lf 3539285) (lf 7674728341350577111096) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204359) (lf 3309923) (lf 8707800059272789360708) (lf 1204359)) (node (lf 1044936279962452104) (lf 105564793733166) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100344827939107644646129676) (lf 105558754050112) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057627309) (lf 6051198666989325418510) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7379454317793297612932) (lf 13691543628) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12148170899) (lf 756691609017630744) (lf 12148170899) (lf 12148170899)) (node (lf 46734814781461) (lf 1130517865612050452) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852679253) (lf 1153049057888632852) (lf 7852679253) (lf 7852679253))) (node (node (lf 47830836387863) (lf 878307491996762156) (lf 47830836387863) (lf 47830836387863)) (node (lf 516157) (lf 783713201815928862) (lf 516157) (lf 516157)) (node (lf 6376054815) (lf 1130511270958104632) (lf 6376054815) (lf 6376054815)) (node (lf 3449251) (lf 1044942872669356064) (lf 3449251) (lf 3449251))) (node (node (lf 122058542669966) (lf 13087244366) (lf 122058542669966) (lf 122058542669966)) (node (lf 1663171) (lf 94563637575724) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 1044909887320227848) (lf 15369543845) (lf 15369543845)) (node (lf 3522869) (lf 1098969576328527910) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 8781695128555888640080) (lf 4630618117)) (node (lf 59926672416781) (lf 123157382692916) (lf 59926672416781) (lf 59926672416781)) (node (lf 8117504253868195217548) (lf 1130481580922486792) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449731119) (lf 6789140487533087719438) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887797121270128132100) (lf 92369916723224) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 103916265447589) (lf 6641602569237720039448) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134423) (lf 1130537656955863062) (lf 14430134423) (lf 14430134423)) (node (lf 974963) (lf 1153012774138593302) (lf 974963) (lf 974963))) (node (node (lf 711652314142883974) (lf 107214061289518) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 2056371) (lf 963857187447881758) (lf 2056371) (lf 2056371)) (node (lf 17248821471) (lf 1130533262801600592) (lf 17248821471) (lf 17248821471)) (node (lf 3293453) (lf 140753326932000) (lf 3293453) (lf 3293453))) (node (node (lf 1466531) (lf 109961363914776) (lf 1466531) (lf 1466531)) (node (lf 5839118409) (lf 1008901980485500974) (lf 5839118409) (lf 5839118409)) (node (lf 16577847527) (lf 1098953083654111240) (lf 16577847527) (lf 16577847527)) (node (lf 3408193) (lf 1153051258119880742) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1543577607) (lf 3219847) (lf 9076870070726705397868) (lf 1543577607)) (node (lf 26941189316623) (lf 117660629778496) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523156041) (lf 137998104789004) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856716849) (lf 8781587005880947834894) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 96217938911371) (lf 900827138461597726) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339772698647) (lf 810731501045317656) (lf 31339772698647) (lf 31339772698647)) (node (lf 778315) (lf 17181925408) (lf 778315) (lf 778315)) (node (lf 7986913385) (lf 9076870023447705403414) (lf 7986913385) (lf 7986913385))) (node (node (lf 31338296188937) (lf 98966986260532) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564735) (lf 98967321477172) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 1130537662861443182) (lf 1876163) (lf 1876163)) (node (lf 3178785) (lf 1098968476816900132) (lf 3178785) (lf 3178785))) (node (node (lf 8412526040113757855906) (lf 10603839518) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729259970569) (lf 1080959576402952238) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789159081) (lf 8781587002582412951560) (lf 132506789159081) (lf 132506789159081)) (node (lf 3457357) (lf 1107999865461932080) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122313) (lf 10939990040) (lf 1122313) (lf 1122313)) (node (lf 1071961176664260774) (lf 13691224140) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 132506252353741) (lf 1130493675953225742) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419347153) (lf 6125057704176870785044) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1220629) (lf 109962437656611) (lf 1220629) (lf 1220629)) (node (lf 3825655833) (lf 83571205849112) (lf 3825655833) (lf 3825655833)) (node (lf 6510321749) (lf 1130517866820010022) (lf 6510321749) (lf 6510321749)) (node (lf 210014640652382) (lf 936839987327189024) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14832279693) (lf 109962102161480) (lf 14832279693) (lf 14832279693)) (node (lf 35738356162593) (lf 109962438082632) (lf 35738356162593) (lf 35738356162593)) (node (lf 7047258149) (lf 666607514862911496) (lf 7047258149) (lf 7047258149)) (node (lf 3375405) (lf 8781587017975575740452) (lf 3375405) (lf 3375405))) (node (node (lf 1035920284480454790) (lf 16107503728) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15772262603) (lf 918839882200645686) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930667) (lf 1153003977374351372) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359067) (lf 8560226100085774745656) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 90117) (lf 3539291) (lf 1153035866164822072) (lf 90117)) (node (lf 101716168335497) (lf 105564659515436) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928820162635) (lf 109956397858870) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727060930637) (lf 6789140486433576091660) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1188989885655097350) (lf 1597608) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 62125695688749) (lf 1015886) (lf 62125695688749) (lf 62125695688749)) (node (lf 131956429430988) (lf 1130517865209397262) (lf 131956429430988) (lf 131956429430988)) (node (lf 1153054011731804368) (lf 828743699055116308) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10268876947) (lf 11275624526) (lf 10268876947) (lf 10268876947)) (node (lf 11511056563710617616408) (lf 8855446045267516456984) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 8389369933) (lf 1130538757541249062) (lf 8389369933) (lf 8389369933)) (node (lf 141303419248833) (lf 114354578391072) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 120958896734348) (lf 1080973874818842696) (lf 120958896734348) (lf 120958896734348)) (node (lf 11806208975238779502624) (lf 131952670539854) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 6778560549) (lf 1153002877594271752) (lf 6778560549) (lf 6778560549)) (node (lf 3522863) (lf 8781695104366632828964) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1597579) (lf 3228009) (lf 8707908145663846449220) (lf 1597579)) (node (lf 11745468587) (lf 117659421818926) (lf 11745468587) (lf 11745468587)) (node (lf 112713566560397) (lf 1080973869248528456) (lf 112713566560397) (lf 112713566560397)) (node (lf 1067481769849749676) (lf 1153003977508569102) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 2885804043) (lf 1335380) (lf 2885804043) (lf 2885804043)) (node (lf 31339638579237) (lf 711652309645639704) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 1130538756333289492) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566549) (lf 140747554947094) (lf 8389566549) (lf 8389566549))) (node (node (lf 47832447049751) (lf 1080958479508570156) (lf 47832447049751) (lf 47832447049751)) (node (lf 516123) (lf 86866653528094) (lf 516123) (lf 516123)) (node (lf 15101321375) (lf 1130537659237564472) (lf 15101321375) (lf 15101321375)) (node (lf 3211529) (lf 1044949469739221024) (lf 3211529) (lf 3211529))) (node (node (lf 53330676293657) (lf 117658683932758) (lf 53330676293657) (lf 53330676293657)) (node (lf 11953940565911115726917) (lf 900814488709169196) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 860263) (lf 7674584199774221926408) (lf 860263) (lf 860263)) (node (lf 3522871) (lf 7674728331454972461094) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000343173) (lf 3457393) (lf 9003074071839315427408) (lf 10000343173)) (node (lf 130303739125925) (lf 13690830902) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465227) (lf 137997836484616) (lf 5436465227) (lf 5436465227)) (node (lf 1080995317913796782) (lf 9002749776382260445198) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 13758472325) (lf 963877532842246168) (lf 13758472325) (lf 13758472325)) (node (lf 134702591025301) (lf 7895981166252251250712) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101255833) (lf 137999849668640) (lf 15101255833) (lf 15101255833)) (node (lf 974903) (lf 9076626829067826954262) (lf 974903) (lf 974903))) (node (node (lf 963857191810515078) (lf 98966985687092) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362575917) (lf 810742502201393196) (lf 4362575917) (lf 4362575917)) (node (lf 17248821457) (lf 1130533264412213352) (lf 17248821457) (lf 17248821457)) (node (lf 3293455) (lf 140753998102560) (lf 3293455) (lf 3293455))) (node (node (lf 10773348923200854310916) (lf 123155503644696) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1468229559387750406) (lf 900815588220796974) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 7584161895) (lf 9002839845076273135624) (lf 7584161895) (lf 7584161895)) (node (lf 3195205) (lf 882806686598234160) (lf 3195205) (lf 3195205)))) (node (node (node (lf 122887) (lf 3473789) (lf 9076897093423981297774) (lf 122887)) (node (lf 34637770711055) (lf 13422411848) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192783) (lf 1130511268005314572) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510992464) (lf 9076861011850404134926) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 95668115988618) (lf 89620801552414) (lf 95668115988618) (lf 95668115988618)) (node (lf 65424633159703) (lf 83568118644760) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810643) (lf 936838887815544859) (lf 1810643) (lf 1810643)) (node (lf 1693418338862825528) (lf 747687700647411744) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10268893333) (lf 10939433014) (lf 10268893333) (lf 10268893333)) (node (lf 4228309039) (lf 11274928182) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 140754334679156) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 8560118002699601379364) (lf 3195173) (lf 3195173))) (node (node (lf 10846928735012479320070) (lf 10604216350) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15638012101) (lf 864790090139303988) (lf 15638012101) (lf 15638012101)) (node (lf 1080992019110232232) (lf 9003056017858387312648) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3211601) (lf 1099008059235991600) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 9518673074317735018500) (lf 3440993) (lf 9076861034940148318264) (lf 9518673074317735018500)) (node (lf 128105521160357) (lf 11543412780) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928820162629) (lf 109959484866614) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792233005) (lf 828739301008605196) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 110512261111943) (lf 13087653934) (lf 110512261111943) (lf 110512261111943)) (node (lf 11216124835161333678124) (lf 1015892) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 5704933395) (lf 1130538755930636302) (lf 5704933395) (lf 5704933395)) (node (lf 13651122103080490516530) (lf 1153022669609173012) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 12147957909) (lf 131954482937968) (lf 12147957909) (lf 12147957909)) (node (lf 106115288604825) (lf 92369580621854) (lf 106115288604825) (lf 106115288604825)) (node (lf 1826911) (lf 138002668585008) (lf 1826911) (lf 1826911)) (node (lf 141303352131776) (lf 17180262432) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 86441664369572614550798358) (lf 1080976073842098252) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115624304824) (lf 783720898397323308) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638241477) (lf 7231799291609604079624) (lf 15638241477) (lf 15638241477)) (node (lf 3309873) (lf 9076861023945032040484) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1089541) (lf 3457387) (lf 1153051260133146692) (lf 1089541)) (node (lf 15772016811) (lf 12080037940) (lf 15772016811) (lf 15772016811)) (node (lf 114912724033677) (lf 1008918473160163404) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584211023) (lf 828740400520101902) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624254603) (lf 15033720928) (lf 13624254603) (lf 13624254603)) (node (lf 64324987297813) (lf 783718704340123672) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308438262509764628) (lf 1130494776001740822) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 68727329169461) (lf 7231862349700968775702) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 87421443301523) (lf 810743601377476654) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548467) (lf 864777995108745246) (lf 1548467) (lf 1548467)) (node (lf 53332555735073) (lf 1130531062973005892) (lf 53332555735073) (lf 53332555735073)) (node (lf 3440907) (lf 140751447654432) (lf 3440907) (lf 3440907))) (node (node (lf 303139) (lf 86871619387416) (lf 303139) (lf 303139)) (node (lf 125907840344261) (lf 7379508373079091216430) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927719) (lf 1153011673687425032) (lf 7449927719) (lf 7449927719)) (node (lf 3359035) (lf 8707800042780114944038) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074117765) (lf 3375481) (lf 1153052360450097232) (lf 11074117765)) (node (lf 1062952877763674276) (lf 15033172022) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 61028331806735) (lf 1130531058946473992) (lf 61028331806735) (lf 61028331806735)) (node (lf 131407344877742) (lf 1153012773601722382) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1171471) (lf 783715955963707422) (lf 1171471) (lf 1171471)) (node (lf 6936804533563976614036) (lf 783709903281045528) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15034138776) (lf 138002668584992) (lf 15034138776) (lf 15034138776)) (node (lf 7986667575) (lf 8781587010278994346006) (lf 7986667575) (lf 7986667575))) (node (node (lf 31337759301653) (lf 900827139937992756) (lf 31337759301653) (lf 31337759301653)) (node (lf 8389107757) (lf 95668786348078) (lf 8389107757) (lf 8389107757)) (node (lf 827427) (lf 140754334580840) (lf 827427) (lf 827427)) (node (lf 3211543) (lf 8560036937906308562980) (lf 3211543) (lf 3211543))) (node (node (lf 95119098552453) (lf 94568603549726) (lf 95119098552453) (lf 95119098552453)) (node (lf 7047028805) (lf 900815591307804718) (lf 7047028805) (lf 7047028805)) (node (lf 13282160193960349040712) (lf 8707745983091911983112) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3162439) (lf 936856480001851440) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (node (lf 96218744414351) (lf 131954818023496) (lf 96218744414351) (lf 96218744414351)) (node (lf 101553901350691461298487368) (lf 1130534357749841932) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 141303419363565) (lf 675621310113693716) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1543675923) (lf 107212987924510) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407757334) (lf 7379562404179991855128) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827019) (lf 1130534359360454692) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 936838887815544864) (lf 2056435) (lf 2056435))) (node (node (lf 101715094446217) (lf 13087244342) (lf 101715094446217) (lf 101715094446217)) (node (lf 516143) (lf 918839888374759488) (lf 516143) (lf 516143)) (node (lf 1990851) (lf 9002650693891923230728) (lf 1990851) (lf 1990851)) (node (lf 3162407) (lf 8560172045895129923620) (lf 3162407) (lf 3162407))) (node (node (lf 96218610196615) (lf 12886278208) (lf 96218610196615) (lf 96218610196615)) (node (lf 14027399305) (lf 900818887158333492) (lf 14027399305) (lf 14027399305)) (node (lf 13355938164705535279146) (lf 9076861008551869251592) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3391829) (lf 140753461166128) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335429) (lf 3162467) (lf 1153055657374416952) (lf 1335429)) (node (lf 1044936279962468516) (lf 11543740460) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 59928551661581) (lf 1008923970718318646) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873069) (lf 1153035863212032012) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 756688309476966532) (lf 12886237248) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 3691421747) (lf 131956428636256) (lf 3691421747) (lf 3691421747)) (node (lf 16309182611) (lf 137998641790996) (lf 16309182611) (lf 16309182611)) (node (lf 9224480056519836713138) (lf 1153035863748902932) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237015) (lf 810742501865848876) (lf 1237015) (lf 1237015)) (node (lf 101716906541208) (lf 774706002561171486) (lf 101716906541208) (lf 101716906541208)) (node (lf 6510338079) (lf 138005084799024) (lf 6510338079) (lf 6510338079)) (node (lf 3219847) (lf 1107986671322202144) (lf 3219847) (lf 3219847))) (node (node (lf 104464276177038) (lf 117660831105102) (lf 104464276177038) (lf 104464276177038)) (node (lf 140750441922744) (lf 864785690750533676) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906676901) (lf 828737101985218568) (lf 15906676901) (lf 15906676901)) (node (lf 3375413) (lf 1153055656032239652) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630585349) (lf 3162479) (lf 1153055658179723332) (lf 4630585349)) (node (lf 33538393350181) (lf 12080234548) (lf 33538393350181) (lf 33538393350181)) (node (lf 130305886822541) (lf 131949717749844) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960495) (lf 140747018076174) (lf 7449960495) (lf 7449960495))) (node (node (lf 1155085) (lf 1335420) (lf 1155085) (lf 1155085)) (node (lf 101716973740181) (lf 92369177919512) (lf 101716973740181) (lf 101716973740181)) (node (lf 7986667543) (lf 1130531059885998102) (lf 7986667543) (lf 7986667543)) (node (lf 134706416615604) (lf 9076536757075279380502) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 118207768879239) (lf 900815593925050414) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564843) (lf 900806792127774750) (lf 1564843) (lf 1564843)) (node (lf 1585320401457250336) (lf 1130538759554515012) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178765) (lf 140753058463776) (lf 3178765) (lf 3178765))) (node (node (lf 1351843) (lf 98966247473176) (lf 1351843) (lf 1351843)) (node (lf 8412634141899923931268) (lf 95662746550318) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040927463) (lf 828737101985349640) (lf 16040927463) (lf 16040927463)) (node (lf 3522875) (lf 9076843010646034153510) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221798021) (lf 3506553) (lf 1153051262549065832) (lf 13221798021)) (node (lf 1062952877763625100) (lf 112163071557696) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7449731087) (lf 1130538755527983112) (lf 7449731087) (lf 7449731087)) (node (lf 62129856946225) (lf 1153022669206519822) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9961593097067773902854) (lf 107212987351070) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 9002857884217955877012) (lf 783709906368053272) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778333) (lf 138005084799008) (lf 778333) (lf 778333)) (node (lf 135805928259798) (lf 1153049058022850582) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 18143619751945) (lf 107214463991860) (lf 18143619751945) (lf 18143619751945)) (node (lf 12685058221) (lf 864790095776448564) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 1108015258624950299) (lf 1892581) (lf 1892581)) (node (lf 3440927) (lf 1044925280483147812) (lf 3440927) (lf 3440927))) (node (node (lf 99517413499013) (lf 105563719991326) (lf 99517413499013) (lf 99517413499013)) (node (lf 7047028745) (lf 95665833754670) (lf 7047028745) (lf 7047028745)) (node (lf 132506789388489) (lf 1153029265873731592) (lf 132506789388489) (lf 132506789388489)) (node (lf 3293511) (lf 1062963868517138480) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208351879) (lf 3506559) (lf 11208351879) (lf 11208351879)) (node (lf 131404458746023) (lf 117661435084876) (lf 131404458746023) (lf 131404458746023)) (node (lf 12396716473473078755400) (lf 1130485979371716622) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 141303419363537) (lf 828743699054985236) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14161191059) (lf 98967322124340) (lf 14161191059) (lf 14161191059)) (node (lf 3825655861) (lf 8265060162915189489688) (lf 3825655861) (lf 3825655861)) (node (lf 2056395) (lf 137999849750566) (lf 2056395) (lf 2056395)) (node (lf 1711436585662906428) (lf 140748494503968) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 828746454143238280) (lf 963877535526600768) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819226783) (lf 109962437754952) (lf 12819226783) (lf 12819226783)) (node (lf 7315726437) (lf 666607513789169672) (lf 7315726437) (lf 7315726437)) (node (lf 3309863) (lf 1153029267752779812) (lf 3309863) (lf 3309863))) (node (node (lf 783718705347707014) (lf 1376340) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5302231115) (lf 1008905279020630068) (lf 5302231115) (lf 5302231115)) (node (lf 15772246187) (lf 1153055654153191432) (lf 15772246187) (lf 15772246187)) (node (lf 3359063) (lf 8560172056890246201400) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335431) (lf 3342691) (lf 8781587035567761784900) (lf 1335431)) (node (lf 1400875) (lf 109962840309806) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 1080969471202017344) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080994218402152652) (lf 6051207674188580175886) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 900812294652502150) (lf 13691805772) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 16308936883) (lf 6346391613663047041048) (lf 16308936883) (lf 16308936883)) (node (lf 64327135158293) (lf 1130531059751780372) (lf 64327135158293) (lf 64327135158293)) (node (lf 7852679221) (lf 9076861015148939018260) (lf 7852679221) (lf 7852679221))) (node (node (lf 47832447000599) (lf 900814494413422636) (lf 47832447000599) (lf 47832447000599)) (node (lf 499763) (lf 8264925058224903012382) (lf 499763) (lf 499763)) (node (lf 778319) (lf 1130517868027969592) (lf 778319) (lf 778319)) (node (lf 3482023) (lf 1071964470836232224) (lf 3482023) (lf 3482023))) (node (node (lf 999903581552427150) (lf 117660831105108) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1728707) (lf 963864884029079596) (lf 1728707) (lf 1728707)) (node (lf 9003074085041038983332) (lf 1107960283042938888) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359031) (lf 1107976775717486630) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483200005) (lf 3309935) (lf 9003056057440805912656) (lf 2483200005)) (node (lf 59926403915789) (lf 131953475846196) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707800064226900869260) (lf 1130484879457419272) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110620845065368920025317422) (lf 7231862345302922264590) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1207006484530044932) (lf 107213659242520) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 103916265447573) (lf 774702702415675416) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967038103) (lf 1130538756467507222) (lf 14967038103) (lf 14967038103)) (node (lf 7986896983) (lf 936831191234248726) (lf 7986896983) (lf 7986896983))) (node (node (lf 7895918115861830975622) (lf 1008901984982138926) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2056363) (lf 86869740732446) (lf 2056363) (lf 2056363)) (node (lf 141302345490641) (lf 1130534362313244752) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162383) (lf 1108016358136594464) (lf 3162383) (lf 3162383))) (node (node (lf 1351717) (lf 112160387203096) (lf 1351717) (lf 1351717)) (node (lf 5302198279) (lf 1080959575597170734) (lf 5302198279) (lf 5302198279)) (node (lf 16040911015) (lf 140746615554056) (lf 16040911015) (lf 16040911015)) (node (lf 3506497) (lf 9076870032243798425638) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617319431) (lf 3375485) (lf 1153052362329145452) (lf 2617319431)) (node (lf 61026184060967) (lf 123158187999296) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750412365) (lf 1130493675819008012) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722695761) (lf 9076734911060837531662) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 96217938911367) (lf 918823944785068062) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424767508519) (lf 810731501447970840) (lf 65424767508519) (lf 65424767508519)) (node (lf 778267) (lf 1130494776941264932) (lf 778267) (lf 778267)) (node (lf 7986913337) (lf 1153052356557783062) (lf 7986913337) (lf 7986913337))) (node (node (lf 10330428900450345598996) (lf 107214464319540) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4362592311) (lf 98967321804852) (lf 4362592311) (lf 4362592311)) (node (lf 1876131) (lf 1130538762373087342) (lf 1876131) (lf 1876131)) (node (lf 3211553) (lf 1107975676205858852) (lf 3211553) (lf 3211553))) (node (node (lf 8412490009117514285188) (lf 10603888670) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874249) (lf 864790088797044788) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080992019110461640) (lf 9002947931467330224136) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3408207) (lf 140751447654448) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1188963496369373188) (lf 13087473688) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1071952929991475342) (lf 688206) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 132506252353737) (lf 1130494775464869902) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419314385) (lf 738671705970737172) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 46732801155093) (lf 109962438402120) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953542169) (lf 1080947480969510936) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510321741) (lf 1130531060959739942) (lf 6510321741) (lf 6510321741)) (node (lf 210014640652350) (lf 1071947978161569824) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 12617678988) (lf 109964249645128) (lf 12617678988) (lf 12617678988)) (node (lf 35738221944865) (lf 112161460961356) (lf 35738221944865) (lf 35738221944865)) (node (lf 7315693637) (lf 6789068426640514777096) (lf 7315693637) (lf 7315693637)) (node (lf 3391789) (lf 9002947946860493013028) (lf 3391789) (lf 3391789))) (node (node (lf 1035923583015338118) (lf 1376380) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980235) (lf 105558351282230) (lf 13758980235) (lf 13758980235)) (node (lf 62129722712141) (lf 738667307118886924) (lf 62129722712141) (lf 62129722712141)) (node (lf 3391835) (lf 8707800052675719594040) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 9076843020541638803512) (lf 286725)) (node (lf 128105521160359) (lf 109962706092076) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928551710789) (lf 963880277192015926) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930605) (lf 7231862344203410636812) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1188989885655097348) (lf 11544059948) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 62126769446959) (lf 14362001492) (lf 62126769446959) (lf 62126769446959)) (node (lf 131956429430984) (lf 1130531059349127182) (lf 131956429430984) (lf 131956429430984)) (node (lf 1153054011597586640) (lf 1098959680723877908) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 99516071190675) (lf 13087604814) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115288703145) (lf 1008889887736987672) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101305037) (lf 140754334040102) (lf 15101305037) (lf 15101305037)) (node (lf 17248944352) (lf 130849266073632) (lf 17248944352) (lf 17248944352))) (node (node (lf 1302559) (lf 112163272900684) (lf 1302559) (lf 1302559)) (node (lf 11806208975238511067168) (lf 131952670539860) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 107598678076773038304034852) (lf 675614713043927048) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3178801) (lf 9003056033251550101540) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335443) (lf 3309929) (lf 9076843027138708570180) (lf 1335443)) (node (lf 11611234443) (lf 123156980039726) (lf 11611234443) (lf 11611234443)) (node (lf 130305886871693) (lf 109959484915784) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080994217999302828) (lf 738668406630514702) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 80396297311661228071944203) (lf 1597524) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 31339638464533) (lf 7895918115857467949080) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308438262509879364) (lf 140754333892628) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8389566517) (lf 6125057705276382412822) (lf 8389566517) (lf 8389566517))) (node (node (lf 84022336846697872777953286) (lf 1080971124496269356) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 417835) (lf 86867056181278) (lf 417835) (lf 417835)) (node (lf 14967038111) (lf 1130538758749208632) (lf 14967038111) (lf 14967038111)) (node (lf 3227913) (lf 1062963868517138464) (lf 3227913) (lf 3227913))) (node (node (lf 1297071879269629976) (lf 117660831416406) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 11953940561512800755716) (lf 8855337969871575646252) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7047274535) (lf 8707601867903835865096) (lf 7047274535) (lf 7047274535)) (node (lf 3178809) (lf 8707745999584586399782) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 9076861048134287851600) (lf 11074084997)) (node (lf 130304812884133) (lf 639030) (lf 130304812884133) (lf 130304812884133)) (node (lf 6376005711) (lf 1130504670667014152) (lf 6376005711) (lf 6376005711)) (node (lf 1080995317913796782) (lf 9076536752677232869390) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 112711552835717) (lf 89620399226904) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915996881045) (lf 8855211858086892765208) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430052505) (lf 16844718112) (lf 14430052505) (lf 14430052505)) (node (lf 7986667575) (lf 1153022669743390742) (lf 7986667575) (lf 7986667575))) (node (node (lf 1253401) (lf 107214463746100) (lf 1253401) (lf 1253401)) (node (lf 8389140541) (lf 94569274720300) (lf 8389140541) (lf 8389140541)) (node (lf 1153045214564942032) (lf 1130534363923857512) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326223) (lf 747687701318516772) (lf 3326223) (lf 3326223))) (node (node (lf 10773348927598900822020) (lf 131951596797976) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1468229559387799558) (lf 900815588623450158) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 7584161893) (lf 1153022668803866632) (lf 7584161893) (lf 7584161893)) (node (lf 3227973) (lf 936849882931986480) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617434119) (lf 3506557) (lf 1153056760509939822) (lf 2617434119)) (node (lf 61026049777679) (lf 13422461000) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750395977) (lf 1130517865075179532) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488510795824) (lf 9076870019049658892302) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 95668115988614) (lf 107212987596830) (lf 95668115988614) (lf 95668115988614)) (node (lf 93696104730989123407855654) (lf 83568521297944) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810635) (lf 1130517866685792292) (lf 1810635) (lf 1810635)) (node (lf 206716105818168) (lf 90163174998048) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 101715094462601) (lf 13086916662) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228309023) (lf 117659019165750) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 140754334695542) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 8707691955289546227748) (lf 3227941) (lf 3227941))) (node (node (lf 10847144907794593103878) (lf 11544100908) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490495625) (lf 8265006135112823734324) (lf 13490495625) (lf 13490495625)) (node (lf 1080992018976014504) (lf 9076842994153359736840) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3244369) (lf 1108015258624950320) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 1153051259327840312) (lf 1106053)) (node (lf 128104447385737) (lf 117659287601196) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388872717) (lf 112158508154934) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016824881924623630630988) (lf 1098955282677366796) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 92919001325701) (lf 12080930868) (lf 92919001325701) (lf 92919001325701)) (node (lf 1369155862660497452) (lf 123159664394326) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 7718232147) (lf 137998641659924) (lf 7718232147) (lf 7718232147)) (node (lf 16577896691) (lf 9002893894868871446548) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516071190661) (lf 11275624572) (lf 99516071190661) (lf 99516071190661)) (node (lf 864792845361676440) (lf 92369580949534) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6510338135) (lf 138004279394352) (lf 6510338135) (lf 6510338135)) (node (lf 3162371) (lf 936849882931986464) (lf 3162371) (lf 3162371))) (node (node (lf 86441664369572614550798350) (lf 112161125793868) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1153027620231151800) (lf 8855220876281263800364) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241445) (lf 7674521149379438624776) (lf 15638241445) (lf 15638241445)) (node (lf 3326257) (lf 1153051257985663012) (lf 3326257) (lf 3326257)))) (node (node (node (lf 872488965) (lf 3195245) (lf 9003083072441500418116) (lf 872488965)) (node (lf 1417261) (lf 105565196386356) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 112158508220492) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584210991) (lf 936826793187606542) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476787339) (lf 15033983072) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593337380) (lf 810740302104395800) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 137998776008726) (lf 1761367) (lf 1761367)) (node (lf 16443654372) (lf 7674584207470803320854) (lf 16443654372) (lf 16443654372))) (node (node (lf 118207768879251) (lf 95668450803758) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548459) (lf 864777995511398430) (lf 1548459) (lf 1548459)) (node (lf 1585320401457348688) (lf 1130533261996294212) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3457291) (lf 1062977062656868384) (lf 3457291) (lf 3457291))) (node (node (lf 319523) (lf 11275534360) (lf 319523) (lf 319523)) (node (lf 112713432342661) (lf 864786790262161454) (lf 112713432342661) (lf 112713432342661)) (node (lf 974951) (lf 7674593206973476683784) (lf 974951) (lf 974951)) (node (lf 3391803) (lf 8781587019075087368230) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221601413) (lf 3408249) (lf 1153055658985029712) (lf 13221601413)) (node (lf 1062944631225090188) (lf 16107044918) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449731147) (lf 1130533257969762312) (lf 7449731147) (lf 7449731147)) (node (lf 1974385) (lf 936826793187737614) (lf 1974385) (lf 1974385))) (node (node (lf 43432789794827) (lf 810737553727979550) (lf 43432789794827) (lf 43432789794827)) (node (lf 9002857885867424759972) (lf 783709903683698712) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14362935448) (lf 138004279394336) (lf 14362935448) (lf 14362935448)) (node (lf 135805928259798) (lf 9076734915458884042774) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 18143619768329) (lf 918833290969448500) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953559221) (lf 900815594260594734) (lf 12953559221) (lf 12953559221)) (node (lf 876647) (lf 1071986461069115419) (lf 876647) (lf 876647)) (node (lf 3277079) (lf 828752495148138532) (lf 3277079) (lf 3277079))) (node (node (lf 125905692598437) (lf 95668115193886) (lf 125905692598437) (lf 125905692598437)) (node (lf 4899512329) (lf 918829989817319470) (lf 4899512329) (lf 4899512329)) (node (lf 132506789404873) (lf 8781532959386884407304) (lf 132506789404873) (lf 132506789404873)) (node (lf 3211591) (lf 1098986069003108400) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10134560903) (lf 3408255) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971431) (lf 13422788680) (lf 131403384971431) (lf 131403384971431)) (node (lf 12396644407632502292552) (lf 1130537656284774412) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 132507192107217) (lf 6051207677487115059220) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3422740499) (lf 94569275613228) (lf 3422740499) (lf 3422740499)) (node (lf 1515577) (lf 864774699660869656) (lf 1515577) (lf 1515577)) (node (lf 2056415) (lf 1130537657895387172) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 1044925280483049504) (lf 2056427) (lf 2056427))) (node (node (lf 10268876937) (lf 900827140743299136) (lf 10268876937) (lf 10268876937)) (node (lf 516127) (lf 105564391571520) (lf 516127) (lf 516127)) (node (lf 1990819) (lf 9076437670186895654920) (lf 1990819) (lf 1990819)) (node (lf 3211559) (lf 8781532974780047196196) (lf 3211559) (lf 3211559))) (node (node (lf 127005338443943) (lf 13423149128) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107132035209) (lf 8265042163909842763828) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 1153051256106614792) (lf 16040960235) (lf 16040960235)) (node (lf 3424597) (lf 1108019656671526960) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597573) (lf 3195235) (lf 1153056756886061112) (lf 1597573)) (node (lf 1044928033423917192) (lf 98967723868206) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344237589254090412032012) (lf 1080981565829988406) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057823949) (lf 9076861010750892507148) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 900803497552822404) (lf 13087801408) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7717969971) (lf 15033401440) (lf 7717969971) (lf 7717969971)) (node (lf 1089988771729391762) (lf 1130504671472320532) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2007157) (lf 8707908119275567382548) (lf 2007157) (lf 2007157))) (node (node (lf 17044108140563) (lf 94568939175980) (lf 17044108140563) (lf 17044108140563)) (node (lf 105565532782744) (lf 774706005648179230) (lf 105565532782744) (lf 105565532782744)) (node (lf 6376054863) (lf 138005219033136) (lf 6376054863) (lf 6376054863)) (node (lf 3350935) (lf 140749836845088) (lf 3350935) (lf 3350935))) (node (node (lf 122056462221454) (lf 131954482479182) (lf 122056462221454) (lf 122056462221454)) (node (lf 140750441906360) (lf 900814488306368556) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443547845) (lf 882780298318970888) (lf 16443547845) (lf 16443547845)) (node (lf 3391797) (lf 828753594659766310) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409392645) (lf 3211631) (lf 1153056757691367492) (lf 1409392645)) (node (lf 26941055082509) (lf 12080283700) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960629901) (lf 138005084799003) (lf 130306960629901) (lf 130306960629901)) (node (lf 61030076637231) (lf 6125057700878335901710) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1206988890263601156) (lf 1597564) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 134702591025331) (lf 92369177968664) (lf 134702591025331) (lf 134702591025331)) (node (lf 12618104422856248672278) (lf 1130533258909286422) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443539636) (lf 1153011674626949142) (lf 16443539636) (lf 16443539636))) (node (node (lf 118208171532435) (lf 900827139535339566) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056383) (lf 7896125284738862252062) (lf 2056383) (lf 2056383)) (node (lf 1585320401323032608) (lf 140754334285892) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3195149) (lf 1099008059235991584) (lf 3195149) (lf 3195149))) (node (node (lf 1368227) (lf 10200989720) (lf 1368227) (lf 1368227)) (node (lf 1026930679425286276) (lf 95663149203502) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577798375) (lf 882780298319101960) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 1153049059096592422) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3539321) (lf 1153055660595642472) (lf 1105927)) (node (lf 1433647) (lf 12885540928) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465358) (lf 140754333794312) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856913489) (lf 8560226076996030562318) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9961593105863866925062) (lf 864780749256523806) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9002857885867424645268) (lf 810731499434704920) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761939) (lf 135247849324571) (lf 761939) (lf 761939)) (node (lf 16577773782) (lf 9076861016248450646038) (lf 16577773782) (lf 16577773782))) (node (node (lf 31338296188949) (lf 963877534721294388) (lf 31338296188949) (lf 31338296188949)) (node (lf 1548469) (lf 900818892795478068) (lf 1548469) (lf 1548469)) (node (lf 1925349) (lf 1130538762238869612) (lf 1925349) (lf 1925349)) (node (lf 3473695) (lf 1062939679261065252) (lf 3473695) (lf 3473695))) (node (node (lf 125906229502117) (lf 109961766567966) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874309) (lf 1008901980485746734) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388457) (lf 8560226073697495678984) (lf 132506789388457) (lf 132506789388457)) (node (lf 3342663) (lf 1071971067906097200) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208417415) (lf 3539327) (lf 11208417415) (lf 11208417415)) (node (lf 131403384938639) (lf 123158993305676) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709085556937) (lf 137998239006734) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419347177) (lf 1107966880112705556) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14161207443) (lf 11275624502) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558553) (lf 963853888912998424) (lf 35737953558553) (lf 35737953558553)) (node (lf 1126021967398977738) (lf 1130504672680280102) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 1711436585126035516) (lf 91262686642208) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 253979) (lf 105564056027200) (lf 253979) (lf 253979)) (node (lf 1581121) (lf 963880282695057480) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 6051198663690790535176) (lf 7852597349) (lf 7852597349)) (node (lf 3326247) (lf 8560226089090658467876) (lf 3326247) (lf 3326247))) (node (node (lf 1035923583082487970) (lf 14362673238) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 7181279307) (lf 1008905280899776564) (lf 7181279307) (lf 7181279307)) (node (lf 9224444023324234301610) (lf 1153056753664835592) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424599) (lf 9002893914660080746552) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597575) (lf 3424613) (lf 9002947964452679057476) (lf 1597575)) (node (lf 3154485291) (lf 112161863598126) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323595) (lf 105561438453824) (lf 130306155323595) (lf 130306155323595)) (node (lf 1080994218402152620) (lf 8781325797102559870990) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 900812294652502148) (lf 639011) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16308920467) (lf 6420178589958019465240) (lf 16308920467) (lf 16308920467)) (node (lf 64327672045637) (lf 1130533258775068692) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329415253) (lf 828744798566613014) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 47832446984211) (lf 918828892922937388) (lf 47832446984211) (lf 47832446984211)) (node (lf 499755) (lf 783713204902936606) (lf 499755) (lf 499755)) (node (lf 6375989279) (lf 1130531062167699512) (lf 6375989279) (lf 6375989279)) (node (lf 3547567) (lf 1098986069003108384) (lf 3547567) (lf 3547567))) (node (node (lf 35736342749209) (lf 10939760724) (lf 35736342749209) (lf 35736342749209)) (node (lf 1613893) (lf 94566321930284) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 140746615422984) (lf 1892455) (lf 1892455)) (node (lf 3408183) (lf 140748628820006) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630683653) (lf 3342703) (lf 9076843033735778336848) (lf 4630683653)) (node (lf 90671650296583557193433100) (lf 12080611380) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707854109071898132620) (lf 137997836353544) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192090799) (lf 7674584203072756809742) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11610988683) (lf 783715955561054232) (lf 11610988683) (lf 11610988683)) (node (lf 134702859493557) (lf 7084324427007554584600) (lf 134702859493557) (lf 134702859493557)) (node (lf 16577650839) (lf 140747554906134) (lf 16577650839) (lf 16577650839)) (node (lf 7986896951) (lf 1107967979624464406) (lf 7986896951) (lf 7986896951))) (node (node (lf 963857191877664914) (lf 1080959579020197934) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1126004373065187498) (lf 86869740781598) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 15101305041) (lf 1130537660848177232) (lf 15101305041) (lf 15101305041)) (node (lf 3211535) (lf 140753461166112) (lf 3211535) (lf 3211535))) (node (node (lf 55528357404677) (lf 10201186328) (lf 55528357404677) (lf 55528357404677)) (node (lf 1468229559387799624) (lf 864786791201767470) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 16577781927) (lf 7231952413996934955016) (lf 16577781927) (lf 16577781927)) (node (lf 3522881) (lf 1153052357631524902) (lf 3522881) (lf 3522881)))) (node (node (node (lf 73735) (lf 3391869) (lf 9076897092324469669996) (lf 73735)) (node (lf 61026184060943) (lf 131954281152576) (lf 61026184060943) (lf 61026184060943)) (node (lf 62127843434573) (lf 1130494775330652172) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722695729) (lf 1153035863346249742) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 783713206178758790) (lf 918841536971112478) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424767508503) (lf 8855247886883911794712) (lf 65424767508503) (lf 65424767508503)) (node (lf 680011) (lf 137999715532836) (lf 680011) (lf 680011)) (node (lf 7986815033) (lf 9076897045045469675542) (lf 7986815033) (lf 7986815033))) (node (node (lf 10330428896601853558792) (lf 105564055535670) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362592303) (lf 105564391079990) (lf 4362592303) (lf 4362592303)) (node (lf 1925351) (lf 140754334629998) (lf 1925351) (lf 1925351)) (node (lf 3244321) (lf 140748494602276) (lf 3244321) (lf 3244321))) (node (node (lf 8412526037914533249156) (lf 117658348077086) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027399365) (lf 900818886352879668) (lf 14027399365) (lf 14027399365)) (node (lf 1080992019110461608) (lf 9076734907762302648328) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3457359) (lf 1099005860212703280) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9740205143286557491204) (lf 10940039198) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1071961176664260750) (lf 14362001486) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1080987069898653896) (lf 137998239137806) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1153054011731837160) (lf 7231862348601457147924) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 46732801122309) (lf 109964250382408) (lf 46732801122309) (lf 46732801122309)) (node (lf 4362543157) (lf 83571205898264) (lf 4362543157) (lf 4362543157)) (node (lf 8389402717) (lf 1130533259983028262) (lf 8389402717) (lf 8389402717)) (node (lf 210014640521278) (lf 1107976775717404704) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 14765162636) (lf 109964249694280) (lf 14765162636) (lf 14765162636)) (node (lf 35737953509409) (lf 112161461010508) (lf 35737953509409) (lf 35737953509409)) (node (lf 7315693605) (lf 8707529810309797806088) (lf 7315693605) (lf 7315693605)) (node (lf 3457325) (lf 9076734923155465437220) (lf 3457325) (lf 3457325))) (node (node (lf 101716168335525) (lf 95669054717996) (lf 101716168335525) (lf 101716168335525)) (node (lf 1053954476615417994) (lf 105558753935414) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 62129722712109) (lf 76969035431948) (lf 62129722712109) (lf 62129722712109)) (node (lf 3440987) (lf 8781587028970692018232) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 90119) (lf 3375457) (lf 1153049060304551992) (lf 90119)) (node (lf 128104447402121) (lf 112161729380396) (lf 128104447402121) (lf 128104447402121)) (node (lf 42336231399437) (lf 1008916274136809526) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722466349) (lf 7674584201973245181964) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 92919001325703) (lf 13087637548) (lf 92919001325703) (lf 92919001325703)) (node (lf 62126769446957) (lf 15033172052) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839167571) (lf 1130533258372415502) (lf 5839167571) (lf 5839167571)) (node (lf 1990771) (lf 140747420860436) (lf 1990771) (lf 1990771))) (node (node (lf 12147925139) (lf 11275624532) (lf 12147925139) (lf 12147925139)) (node (lf 106115288703129) (lf 1080947481775046680) (lf 106115288703129) (lf 106115288703129)) (node (lf 1843421) (lf 138001057775664) (lf 1843421) (lf 1843421)) (node (lf 17248944320) (lf 134148203610144) (lf 17248944320) (lf 17248944320))) (node (node (lf 18144022421519) (lf 112163272949836) (lf 18144022421519) (lf 18144022421519)) (node (lf 11806208974138999439392) (lf 11275305044) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 15906709733) (lf 6124994647185017716744) (lf 15906709733) (lf 15906709733)) (node (lf 3211569) (lf 9076843009546522525732) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597587) (lf 3342697) (lf 1153049061109858372) (lf 1597587)) (node (lf 15772000427) (lf 131953073193006) (lf 15772000427) (lf 15772000427)) (node (lf 121510062301381) (lf 1008916274136907848) (lf 121510062301381) (lf 121510062301381)) (node (lf 1957999) (lf 747675606019473422) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 14362632278) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864357) (lf 8855148807692109463576) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544308438262509879316) (lf 137998775877654) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7852564533) (lf 738672805482364950) (lf 7852564533) (lf 7852564533))) (node (node (lf 84023517438318590189256710) (lf 94568939749420) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11584834534455200006170) (lf 1008893184392478750) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 123160269340830) (lf 140754334187576) (lf 123160269340830) (lf 123160269340830)) (node (lf 3293449) (lf 1071971067906097184) (lf 3293449) (lf 3293449))) (node (node (lf 1297089471455674392) (lf 131952335093872) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 11953940565910847266820) (lf 900814491796176940) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7986864231) (lf 8781388844198808289288) (lf 7986864231) (lf 7986864231)) (node (lf 3277113) (lf 8781532975879558823974) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13221568645) (lf 3424627) (lf 1153051260938453072) (lf 13221568645)) (node (lf 130303739076749) (lf 688182) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747535) (lf 1130511267736879112) (lf 7449747535) (lf 7449747535)) (node (lf 131957436268718) (lf 7674593210272011567118) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 13758734477) (lf 92369916772382) (lf 13758734477) (lf 13758734477)) (node (lf 134702859460773) (lf 774702707113295896) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101141145) (lf 138001057775648) (lf 15101141145) (lf 15101141145)) (node (lf 7986896951) (lf 7674728322658879438870) (lf 7986896951) (lf 7986896951))) (node (node (lf 18143619768341) (lf 864790095440904244) (lf 18143619768341) (lf 18143619768341)) (node (lf 4094074925) (lf 900814494748966956) (lf 4094074925) (lf 4094074925)) (node (lf 843877) (lf 1130537662458789992) (lf 843877) (lf 843877)) (node (lf 3195157) (lf 7231871364596804927524) (lf 3195157) (lf 3195157))) (node (node (lf 88255274414894044026257412) (lf 10201563160) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1646665) (lf 8265042160611307880494) (lf 1646665) (lf 1646665)) (node (lf 7047258185) (lf 7674728314962298044424) (lf 7047258185) (lf 7047258185)) (node (lf 3293509) (lf 1062950674377408560) (lf 3293509) (lf 3293509)))) (node (node (node (lf 188423) (lf 3539325) (lf 1153056760912593012) (lf 188423)) (node (lf 91277957943850287122169870) (lf 117661166649416) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843418185) (lf 1130531059214909452) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488242360368) (lf 1153052356020912142) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 783713206178758790) (lf 963877533244899358) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104730989123407855638) (lf 1080947480969265176) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056413) (lf 1130531060825522212) (lf 2056413) (lf 2056413)) (node (lf 206716105719864) (lf 828752495148040224) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 10268893321) (lf 117660831105078) (lf 10268893321) (lf 10268893321)) (node (lf 516151) (lf 11275305014) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 8707493781512778776584) (lf 1925315) (lf 1925315)) (node (lf 3309861) (lf 1153022670682914852) (lf 3309861) (lf 3309861))) (node (node (lf 10847144912192639614982) (lf 11678318638) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128106595131529) (lf 864790092823658548) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925227) (lf 1153049057083326472) (lf 1925227) (lf 1925227)) (node (lf 3342673) (lf 140753326932016) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1153052358839484472) (lf 1138821)) (node (lf 128105521160329) (lf 123156845821996) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928820162573) (lf 5637783606) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016382146554406048989228) (lf 8707691942095406694412) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 110512261111941) (lf 1335350) (lf 110512261111941) (lf 110512261111941)) (node (lf 1369155863667154990) (lf 131955757547606) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 16309215443) (lf 1130493676355878932) (lf 16309215443) (lf 16309215443)) (node (lf 16443662547) (lf 1153029266679037972) (lf 16443662547) (lf 16443662547))) (node (node (lf 12147925125) (lf 13087604860) (lf 12147925125) (lf 12147925125)) (node (lf 105565532881064) (lf 7084324430306089467934) (lf 105565532881064) (lf 105565532881064)) (node (lf 6510338127) (lf 138004547862576) (lf 6510338127) (lf 6510338127)) (node (lf 3187075) (lf 1071957873766367264) (lf 3187075) (lf 3187075))) (node (node (lf 86441664369572064459407374) (lf 112163273277516) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1153027620231151800) (lf 810742496161595436) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443613413) (lf 9002686722688942260232) (lf 16443613413) (lf 16443613413)) (node (lf 3195187) (lf 9076870031144286797860) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1409359877) (lf 3244397) (lf 1153052359644790852) (lf 1409359877)) (node (lf 26941055131685) (lf 109963242962996) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306960629957) (lf 8322187342) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856700463) (lf 1071934784021987342) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 13624270987) (lf 16107462768) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337364) (lf 864783497632940056) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839151127) (lf 1130504671606538262) (lf 5839151127) (lf 5839151127)) (node (lf 134706416615604) (lf 8560027923010472411158) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 87421443301511) (lf 107214061092910) (lf 87421443301511) (lf 87421443301511)) (node (lf 2056381) (lf 864777998195752990) (lf 2056381) (lf 2056381)) (node (lf 1585320401457348640) (lf 1130534361507938372) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3490059) (lf 1099005860212703264) (lf 3490059) (lf 3490059))) (node (node (lf 352291) (lf 94568200896536) (lf 352291) (lf 352291)) (node (lf 1026932878649893058) (lf 900815587817996334) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7986798631) (lf 9002758780282980319240) (lf 7986798631) (lf 7986798631)) (node (lf 3473723) (lf 9076734924254977064998) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074183301) (lf 3424633) (lf 1153056758496673872) (lf 11074183301)) (node (lf 1062952877763674252) (lf 1015862) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 61028197556239) (lf 1130534357481406472) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856946281) (lf 1107963581577953294) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 43432789794823) (lf 878300893987373086) (lf 43432789794823) (lf 43432789794823)) (node (lf 9002857885867424759956) (lf 8264925054926368129048) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159665246360) (lf 138004547862560) (lf 123159665246360) (lf 123159665246360)) (node (lf 16577872102) (lf 1153035863883120662) (lf 16577872102) (lf 16577872102))) (node (node (lf 31338296188951) (lf 98966985883700) (lf 31338296188951) (lf 31338296188951)) (node (lf 12953559213) (lf 95668786544686) (lf 12953559213) (lf 12953559213)) (node (lf 843811) (lf 1130534364192292972) (lf 843811) (lf 843811)) (node (lf 3424537) (lf 882795691481890852) (lf 3424537) (lf 3424537))) (node (node (lf 99517145063557) (lf 98966650126366) (lf 99517145063557) (lf 99517145063557)) (node (lf 7047094345) (lf 963865983540903982) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404841) (lf 9002893888271801679880) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227975) (lf 140750642249776) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208302727) (lf 3441023) (lf 11208302727) (lf 11208302727)) (node (lf 131403384971407) (lf 13690847308) (lf 131403384971407) (lf 131403384971407)) (node (lf 12396716465226540220488) (lf 1130538755796418572) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 141303419363561) (lf 6789077440436839301140) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10134659219) (lf 107213927809068) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558581) (lf 7527172385566955733016) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728715) (lf 1130538757407031332) (lf 1728715) (lf 1728715)) (node (lf 1711436585663037532) (lf 1098968476816801824) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 12416393365) (lf 918839888039215168) (lf 12416393365) (lf 12416393365)) (node (lf 12953575599) (lf 918844286421270600) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 1152999579059339272) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227943) (lf 9002893903664964468772) (lf 3227943) (lf 3227943))) (node (node (lf 127004935774343) (lf 13691584588) (lf 127004935774343) (lf 127004935774343)) (node (lf 15638012041) (lf 8855337974269622157364) (lf 15638012041) (lf 15638012041)) (node (lf 15906726091) (lf 9003083039456151584776) (lf 15906726091) (lf 15906726091)) (node (lf 3490133) (lf 140753863868464) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1138823) (lf 3260771) (lf 8560226106682844512324) (lf 1138823)) (node (lf 1044936279962468488) (lf 11677384750) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100344827939109294114947084) (lf 918839885421969472) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823917) (lf 1153055654421626892) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 900812293645844612) (lf 13423370312) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 92487031301390908245950482) (lf 16107143280) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135158341) (lf 1130511268542185492) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389566579) (lf 9076843000750429503508) (lf 8389566579) (lf 8389566579))) (node (node (lf 30238650343447) (lf 107213926875180) (lf 30238650343447) (lf 30238650343447)) (node (lf 864792845361676440) (lf 783713200205316126) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 778327) (lf 17181925424) (lf 778327) (lf 778327)) (node (lf 3416479) (lf 936856480001851424) (lf 3416479) (lf 3416479))) (node (node (lf 122058542669974) (lf 10939760718) (lf 122058542669974) (lf 122058542669974)) (node (lf 1614019) (lf 918828887084285996) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 936823494652723208) (lf 16443547813) (lf 16443547813)) (node (lf 3424565) (lf 936839987327270950) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483134469) (lf 3244399) (lf 8707908152260916215888) (lf 2483134469)) (node (lf 59926672416805) (lf 117659824472116) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898132676) (lf 1130480481410842632) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449927759) (lf 738668407435853838) (lf 7449927759) (lf 7449927759))) (node (node (lf 1207006482449645572) (lf 734173610880778264) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 134702322573477) (lf 1080956279747117080) (lf 134702322573477) (lf 134702322573477)) (node (lf 16577650899) (lf 1130534358420930582) (lf 16577650899) (lf 16577650899)) (node (lf 2023543) (lf 9076545764274534137878) (lf 2023543) (lf 2023543))) (node (node (lf 118208171532423) (lf 918829992434565166) (lf 118208171532423) (lf 118208171532423)) (node (lf 1466539) (lf 918821193724297246) (lf 1466539) (lf 1466539)) (node (lf 15101321425) (lf 1130531063778312272) (lf 15101321425) (lf 15101321425)) (node (lf 3244301) (lf 1108015258624950304) (lf 3244301) (lf 3244301))) (node (node (lf 1400995) (lf 105563317338136) (lf 1400995) (lf 1400995)) (node (lf 1026932878448541828) (lf 963865983540707374) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638257831) (lf 936823494652854280) (lf 15638257831) (lf 15638257831)) (node (lf 3375425) (lf 9076861025044543668262) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1006706695) (lf 3187075) (lf 1153056760107286632) (lf 1006706695)) (node (lf 26941189349415) (lf 12885590080) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712209) (lf 1130484879725854732) (lf 1712209) (lf 1712209)) (node (lf 62129856913457) (lf 8707800029585975410702) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9961593105864873598982) (lf 878307491057238046) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 31339772796951) (lf 7084360455804573614104) (lf 31339772796951) (lf 31339772796951)) (node (lf 778323) (lf 138005219033120) (lf 778323) (lf 778323)) (node (lf 135805928259798) (lf 1153051257046138902) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 31337759285257) (lf 1080962877555081268) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548461) (lf 918833291304992820) (lf 1548461) (lf 1548461)) (node (lf 1990885) (lf 140754334613612) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 1071946878650023972) (lf 3490079) (lf 3490079))) (node (node (lf 6641602578041397330052) (lf 112160789856286) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120437257) (lf 95665833803822) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108474212521) (lf 8707800026287440527368) (lf 128108474212521) (lf 128108474212521)) (node (lf 3391821) (lf 1098992666072973360) (lf 3391821) (lf 3391821)))) (node (node (node (lf 747680011046158471) (lf 13087604771) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 855780147877691534) (lf 131955086458956) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 132505178579145) (lf 738668406630473742) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856721) (lf 140747420729364) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 945853788350218387) (lf 13087604790) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4362543159) (lf 1080947480969461784) (lf 4362543159) (lf 4362543159)) (node (lf 1810525) (lf 1130511269750145062) (lf 1810525) (lf 1810525)) (node (lf 7986864191) (lf 828753594659684384) (lf 7986864191) (lf 7986864191))) (node (node (lf 12684796045) (lf 107215269625920) (lf 12684796045) (lf 12684796045)) (node (lf 35738356228145) (lf 1080973873006903368) (lf 35738356228145) (lf 35738356228145)) (node (lf 7047258181) (lf 6124985639985762959368) (lf 7047258181) (lf 7047258181)) (node (lf 3309867) (lf 8707800041680603316260) (lf 3309867) (lf 3309867))) (node (node (lf 8486285992611741450374) (lf 15033761888) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302214667) (lf 900825483422728246) (lf 5302214667) (lf 5302214667)) (node (lf 1941613) (lf 6051171644292049518604) (lf 1941613) (lf 1941613)) (node (lf 3490135) (lf 1153029269094957112) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204363) (lf 3178857) (lf 9076734940747651481668) (lf 1204363)) (node (lf 3154468875) (lf 11677581358) (lf 3154468875) (lf 3154468875)) (node (lf 114912724082829) (lf 918844280381472840) (lf 114912724082829) (lf 114912724082829)) (node (lf 8855504637150434525356) (lf 9002686725987477143566) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1138699) (lf 1597518) (lf 1138699) (lf 1138699)) (node (lf 1089970077883973778) (lf 7084261376612771282968) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 51132995510293) (lf 1130534358286712852) (lf 51132995510293) (lf 51132995510293)) (node (lf 64329148440629) (lf 936831191234117654) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 30238650327047) (lf 918841537910636588) (lf 30238650327047) (lf 30238650327047)) (node (lf 499739) (lf 810734799580200990) (lf 499739) (lf 499739)) (node (lf 778271) (lf 1130533261190987832) (lf 778271) (lf 778271)) (node (lf 3383707) (lf 1107993268392067104) (lf 3383707) (lf 3383707))) (node (node (lf 53328528793625) (lf 13087244372) (lf 53328528793625) (lf 53328528793625)) (node (lf 46734412161093) (lf 864785692092792876) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 6125057697579801018376) (lf 7449944167) (lf 7449944167)) (node (lf 3424567) (lf 9076626837863919976486) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630814725) (lf 3375473) (lf 1153049061915164752) (lf 4630814725)) (node (lf 90673421238059478307651596) (lf 12885426230) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854107422429315212) (lf 1130493675550572552) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192058031) (lf 8560027918612425900046) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 13758472331) (lf 864780748853870616) (lf 13758472331) (lf 13758472331)) (node (lf 101716973625493) (lf 7379472332187444281368) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553951382) (lf 140754333909014) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 974951) (lf 140747555078166) (lf 974951) (lf 974951))) (node (node (lf 963853893275631750) (lf 1080971124630487086) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1548349) (lf 963857189998084126) (lf 1548349) (lf 1548349)) (node (lf 17248821469) (lf 1130538760359821392) (lf 17248821469) (lf 17248821469)) (node (lf 3244303) (lf 1108019656671526944) (lf 3244303) (lf 3244303))) (node (node (lf 10773132750418740527108) (lf 10201235480) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1468220762757857286) (lf 8855301942174068244526) (lf 1468220762757857286) (lf 1468220762757857286)) (node (lf 1108016365787996326) (lf 7674674271766769500168) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3547567) (lf 9076897053841562697766) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543626759) (lf 3416479) (lf 1153055660864077932) (lf 1543626759)) (node (lf 25841409253391) (lf 12885917760) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412361) (lf 137998104920076) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722499121) (lf 9076842997451894620174) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 86871016292486) (lf 89620801503262) (lf 86871016292486) (lf 86871016292486)) (node (lf 30239992635415) (lf 864774695634255896) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765570287955020955674) (lf 1130504672546062372) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 7852597305) (lf 1153055655092715542) (lf 7852597305) (lf 7852597305))) (node (node (lf 84122774184073) (lf 109964249595958) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362592287) (lf 109962437656630) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 1108019656671526939) (lf 1990887) (lf 1990887)) (node (lf 3277089) (lf 7231952429390097743908) (lf 3277089) (lf 3277089))) (node (node (lf 8412526040113556504708) (lf 123155906297886) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107132035269) (lf 1008905279020384308) (lf 128107132035269) (lf 128107132035269)) (node (lf 8855486620552901755048) (lf 1153035862943596552) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3539279) (lf 1108013059601662000) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1188989884648439812) (lf 13087522846) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1071961176664227982) (lf 15033172046) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 123159329734856) (lf 1130504671069667342) (lf 123159329734856) (lf 123159329734856)) (node (lf 1085498367919587536) (lf 7674584206371291693076) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10182836929063844724740) (lf 112161460944931) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3825639449) (lf 8855401009271242670104) (lf 3825639449) (lf 3825639449)) (node (lf 6241820749) (lf 1130534359494672422) (lf 6241820749) (lf 6241820749)) (node (lf 210014103650366) (lf 140748628738080) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 14765490324) (lf 963880284506996808) (lf 14765490324) (lf 14765490324)) (node (lf 11806208975238779568176) (lf 1080976072030158924) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852564549) (lf 8781316786604770230280) (lf 7852564549) (lf 7852564549)) (node (lf 3408175) (lf 1153035864822644772) (lf 3408175) (lf 3408175))) (node (node (lf 92919941079177) (lf 98967589650476) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 1008911876090232886) (lf 1679437) (lf 1679437)) (node (lf 68726792478797) (lf 1107962482066194444) (lf 68726792478797) (lf 68726792478797)) (node (lf 3473755) (lf 9002947957855609290808) (lf 3473755) (lf 3473755)))))))
set_option maxRecDepth 524288 in
private def p36234 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a342ca856ea3f7019c1e584b323f247ec0945207829e3baa902c59522cd480e1cb9098a403053477551e185c647828ffc031005a381a8fec3c3024e47ee8ec87d0a3f316b425983c2a3ef209404091f5900a1c9a8f9c16700da02628f8c041236947be02f8187024d47b62c485e0a3d71ab414d86b0a3c306b48f051e98ede479e424873ea3cb00440068138a3c706b40f29191010147862d2806503cd477e0d680eb02960b640f391dd8252476e3b891d990721d3216ac20f07de026a168c2d506560b420a0c3df0b16176a09ec141003204f235ac1b30096075a358c6b50aae1ac2312c01f017e427a310c6250aaa18828ebc23f23ab218c3bec8450ef9474e35286a9183947460be80ef213d473e2cc81dea39b03dc01451cb8bda190a8e4c329238f148c0cc51c586e607ea8e1c0ef027547062a985550c851f6e31c84550fae217c3ed51bf8f6a209a0e1c1ab006e08ec0e151bd86e241ec0cb91bb81de04428dcc0a701c146de05380dca36b029c06446d581de029c01446d18da2157c36a50b5a16a13d28d9c1b5236316f40fd510186de44028d7c8750f670c9c3df87b2a35b0b9c437879f90a21e7a8d5c5530c8546a61cb8599076d469e05380dea34b06dc1128028a2f301748bc51a38b6619028d0c2db03cd467e1b7838aa33b0954322519b803615ba8ccc5b10781465e03483c2a32b06d42dd856ea327079c8c8c6470e41463e07a84b9092946361e88868a317080c2dd806f03ed45962dd9164a31309540725187a30e28f43518a34a30f1a943548a8aa30b01fc3b1c76323072164391478990921e228c0c5cb03ca45fe323881ea2fb215c3c24869a28621a403f517ba2b21f828bcc3c122ef01fc8bac7cb10d3215c39047e990d221ac3f451738032007c06f5171844609da8b7c44914c545b669182a5194145ae3518ca0a2d3129443087ed90a21fb28b3c39707ca011c1da51658cd619028a1c1ad0ed61f2c0f386c5078542262c7866b0c36422421991430c39458e1f185daa2c316cc2ee515f85f20c045fb485d86ba0dfa38bc85d0e2e2024297484f90c21b9438cc719109d457627e86eea2b71d848acc8570f95455e00380b8a2ab06ac0e15153935a454618089ea9cdf054c0a681591cdd453e0c389c8a29b27044da81231355452e25f84cca29316cc2ed50898cd6163c30e861b0cd61c1429f85390e0e0d3c2c7914b087213cc07290db211243341119148a297163c212868f0d59452635782b50679451e2bb83d50749451639b8764a2871c1c1a780e521b6422486682230d5e0b0412451418ed6215c3d2513f82ea0d9408b818aa27b05d41b480d1031944ee36086f8a2730d2c30586f4a26f203440787ba872b13e42964393836601142cb82c10412077204ec39506520e4a04dc09d001a026a89ac05107611c4e00587130e2144ce2f883fca26302ac20f80c8a25f14c4896c6ff225741f4403474f90a21d3a894c58b075d449e2c682010bbd44960da820503f1448e2bc81c2a2430144088511f81de04fa3d3c8390f4d0b1e1cb81b300a600a215bc2b7058e0cf288ec2230491446e42c87469067215c41951198b32014c1d95117900a1f1a88ac8590ec5444e34686d281e303c419e511181de1da602782c902211c5638a8768a20b072c0144751a20a1d42849c62704f91d5638d87548fbb424c3ee510f8bda1902886c5bd03f1442e0da81faa21303bc09c51078a0e41aa882c86b100d440e2b286aea203088c13e50ff86a20e4239bc8490e6d20be424882e8f331a34356471d8e3a1e6287ec8590f851fce43587f28e371c6c3ee477b90be1dea87dd085101143e63f9886b10b51fde40787f6a1ef1c643fa50f58a1243ce1a88180a1e31f1c4028766a1df0d3c862506d8a1241b2876c223217143ae3e18859104143a635283490de5439e1a8838aa1cb17b430e50e385da0e2a332d0d10cc91a3e375868f09e9438637e82af10d221ac3c950df844609e286ec5b50bb517962a986ce8bc7178c2a985e4a1b7157c2b28640a1b3154c2aa8640a1af146c84550d58b721b3a869c66721a321a4435883e90871c6c42150cfa0fa216a866c34f0715432e185838aa0f30c1c83c50c981860602863c1b703720cf2861d0c307014316111824ea18741bc37f50738c5641ca860c07101bd1c7e38f879b05cd42fe1ad909ca17b429c1c050bba14e0dfa85cc1c906a6092285bc0db033142d607a81968f2b217c3ca50b387320e6c27a50b1890e129a857c487096942b6302823ea157088c1a9833ca1530bf4352837f0de2429e84287b8a14b0d54851c10b02fd428653180d113a9427e0c0817d06aa044284ec29305cd426e2c485daa13316541da46498ec2191e42b876a81cb191c2ae864881c7038c00b80e4a12f21d41bf87bd8e3a1ef23c1c71d0f05425631686c30df5204e315851b0d861be2387c70f10261542849c84510e1424613388710f0321143c0508f8c5a423628f86fea11718ac37f508986de1c1a843c0ef0051421642f885ca1071edc840c86b0ea141fe4398757901e1d5a83ec86b10d141ee1829079869a0e2a83bc353049541d62a8881f10ae204a839c3610a361bfc838c38320df21a443587b6a0db031c835c35703010e1e231850f0a610e161c38319070941a60ba851306be062a29ac3f9086d14ce29a84d30a65) (ReplayFast.packedGroup 6 0x9b44d646c99b46490c02a80810e521c9c3da88050faa1dcc02a8ead23f23df42da81271e9216c413681ad03ca48cc7a882550aca096c7bc86450bb226e2136c08902d2049c7a48da300aa0514921826d01010ace2c585890d923da2136cead0e521ed43ea91f9249e3df2093cda30112015403a80730e9201d475692010112490c0398e3d00ea3ab410285b700aa006c672807d0e521ed43ea91f9077e3df47bc8313062a07d41a6836f04da0cf4159829b1cfe1b4c25681268e933ab46d187491c79049e01780eb024e01f23a4c145248605bc73f80eb00fa049c25684b3254902263a4808900de01b47568f6107de481c7a48f611d5a0b64570408980de01b404480871e923d847568b5f85b22d7a3a4cda31ec201543a4807500e23d2471e9243247e16c495d4749a4863d8402a8ead255e1d247a452af82a24aba3a4cf611d5a0544921805500e638f4775818700fa1c94424875d034a0df47a847118b0e17b4334861e8a9f3dec15484a302010efe2d484530781049e39088570e921ca43da87d50e46216438883c3024e0efc2a780cd00154aee8f182591ea14ae61b88192a56f0aa495ac4a316b14ace0c392b186fa0692957c08123224ab616c924aa55705b4954c04301294a060af8098a41f39fc0a38eea8a973dd42a58da3241e0fbc94052a78a4a0dc40cc52a58da23df2951c2391eed4a06107928102e20264021817d0a0e1342950c39707694a0602081710131483e7b09281241e0fbc0a28099008639fc0aa8eeaa41f081c7a483ef1ec201a40a292071d5a3bac0aa8e7f01de4a848d0920f1ef94a862d88069253f1dd43da87d5253b0f0c94dc4ad09994a661e0929781aa479c3e752958db63dea949ca5125230d440bd528fa2b20f0a944c041012d4a1636d8f7ca5034a0494292891d594a360f2828f22fb45f43b5528987de4a22945d0d51ef14a260b389b8a50f0cb413b528587de3d247b0928385b22902940c20707de27b293fc5b7040e0f9c932527d85b2079a935c397009a49aa93dc4530c7549e625e813ca4eb49d48fe42bb85760acc19e51a1835a468293bc5e90c1d49d60c291a6a4e70954070526d85c647e49259221a4421f4a935c433076510c6218842309e9483e25e813e8d93128c7bd454b9eea152c3645125a4b63dda434d1750105152e2a3805d10d20174935924300fe44947a4854b1ea14496935857124da3d4402e924300fe44947b081b50e4e20143c5926b0ae215fc7bd81fb04aa496c926920f24e3443c7bc454b8a96151c39388050ee6079412a825b1ef249be33491caa4db3da492d916290d316dc2da8f491efa490c434526b9eee15ec7b485710a8e01741cb924307c648c403f83b522521ca402687b50faa0f0c25684c90a0a05f2934c859102a1542933c1b503f149962c585e0a4c70b0c35952619cfe497e0a98eeaa4bb06b402d91a18b5e4682042c5ed0c3d020e04180010109491601983a6a483058488f47a98cd216cc32246c99eea1ea43645231872e49023d4c7a91ec248c47a492430b6206b402e924503ca095403f91790e461ca439088590f6a215c40a87d522863df42da92330aca1a1c2a886351ef219a4322524580ba48d63b588570e424912918c5870b6e081492d85dc8f530174921807f0e461ca4393872110b21ed44028857102a1f543b987a91e9206b42d8919903ca450c7be85b524661a1c2a886351ef219a491847a980ba490c03f8727100a1e2c3d487290f6a1f5439188590f86161c0da85b724ba0bdc0fd82551ea20a24147822d0c9a458c7b483a507fe187c2b285ed1ef216a41e186c5246a3df292ec5b72486161c92d91631ed20e941ff925d1efa1b6c7bd920b0c3549762db925b1ea2490c92e814502a2055c7568e7f097a447a92ec58722c63da41d387991ef61aa4929525b8cea3dfa92cc22b0679460e8c187c2a4af06b42d782e303cd1b267bb86c91ee949561be8302a4a74934181524180a24902925c1ad0b62079a364c05d248601fc39487b50faa1b2475691f91efa492c7a4924f8b624922364c727100a1e2c39188590f861c8442b924f1ec2491c3648f4924a316dc892524fa48e3df42d691430db63d247bd85891ea249342db81b51ea207ec12a828f0512193430385db07c60e947b4524d86fa3baa925c5b71efe48d492485a91ef219bc86d5249a44e0f0a923c4bd0da11b267be85b1035a1c8c394872710b21ed440288150faa1dcc1e181e703ca1b2412a85510bce17a47bc85b30c95491603f9243805600cc7b483970b1649061f183b4a32706b40a882d92326020a91fc1591dd548f6402877303ca096c91dcf79247319bc7bf523784b2079291ac6d321aa12b47bc85a9078548ce2d883c3095a1b4a918c5b1035a43543688565095a190c1e18255245f1f4c91081e4a45b05c404d522b9d5a1dac3e591e124530f0c7be9227895a1b4284cc00d003a4262912d0fd0f99488e1618110a3b706b40a782d9024a476c0f35221900a1dca90fc4eb086d48760d683cb0b9619343278f7924361db43ba88590f6a20543e187d5074a0f0c8fc85fb095a3df42a885b90d0e1b3290dc1ad23c207947be82550b7243542b28642a43316e436b92178aca192a25dc4bb242b12e427a5213a2b2207a908c25b03c9483e14782890ca608b47bb920d8c3a482e2b286aca413)) (q (ReplayFast.packedGroup 6 0x5e604385c1043220dc756821500ea06d46d18ce50b460f4c02e923707e20e5c91d9239095a0f0c3e588570e42497c73f80ef00a200a403f91ff02f248f605584baa47348ec0b48075247148ee02e808707a6168c0b480750f560f0c256813f027a03bc0c28e7f005e020439288490eba3bac2658529034d48de02e808707a6168c0b48075036a48dc91d84ad07861f2c42b872124be39fc077807f005600cc7b48397076200a426885050c4948ee0b49239827e03bc930523780ba021c1e985a302d21eac94e48379b46480441b52298066481e41291df900a1c9c03f51bf8b1e3dfe2f6861a9eeb1ca48df85ca906f20dc6d1483da37e1ca241bc059010e168c1e987ab23f248a241ac16f09991eae04383d310d11cfe32e85ca876b05ac39f42b3a32201ea093c551106a216440a408980ca477a043c12700aa3dd41da8da300da01bc0358ead1e9238f40d685b1010e16cc2da8f791efa099422984b305c60aca043cf51076a368c0438f750112083c1e385e10b0e3ddc2f1812700d638f40378f4900da3ab402a923b0e8b09642d881ad08a6481c41b883d10921ed43e7876f0e8a0f140f4812301ad021e09383b51b4601bc7a485b100d638f40368ead00aa3dd47b092ad0eea1ed43ea80870b6616d47bc8f7d08a60eee25983c4810f049c02a83b51b4601b4756806f1e923d847a892ad0eea1ed441e806b1c7a09642d88f7507763dfc7b48087240a152c7bd8e7f05a20aa40a589b28777049c1da8da300de3d240368ead1ec216c40358e3d00aa3dd412c92ad0eea1ed43ea883d1efe0eec7be84b3078a114c7bc87ab01120f1c7ba92390bb53dfe04483c71eea178c2f085871eee481c91d43bb824e01541da8da300da3ab40378f49255a1dd43da883d00d638f412c85b11eea3dfc2c385d51eee0eec903c4530bd2194c31d4f7f824e0ed46d1805500da3ab40378f49255a1dd43da883d0eda216440a806b1c7a09642d881ad0036007404483c71eea176c91b86870d1a3dec2bf85511efe19bc33a9206a46f19342b785e724f648ea1dac12701120f347b48f75078e162c00e800d0769449642c882c856707a491083c4824f0acc093473b90ae1cea5c7c849106d0ace04483c71eea3d445c7820f02e2178c3a380990c9a39fc02380411ed2381c159859d0b6e16cc2da8f491ef23df40d6825b00d21b0c0f4876d10b220b489287c7847215ec2099276856702241e38f750bc619342f085710b0e3ddc11c841305661f1c40288310c1e17a491d4b8f9ea202247ba8da300ba0f349218f690a9639fc5c7859d0b6e16cc7a48f79035a096c0f2876b10ae1c84775815300f52e4602e814901d62e425c7cf511b463dd404483c7079a3da42c585e1040a3d242d881ad0bb6152c73f924300ba3bac0a98b8ea46b45f4146523182d249e28eec01f01cd2e4617184b323ba492a5c7c07b247a1c9a3acc1ad25191d1e0b6873f808602622a7c63b0eea1ed441e454b8b1648c21ddd0d91ef10ace2c58f690ae20acc01e83a8824f3dd41dd85891ef6153c093854b1b463d8404483c70e8e4a121ddc1270a96368c2a781671e923d847a885b100d206b404483c71eea1d6471e825903ca1dd43b5876f0f6a215c42487d50f0a1cfc1dd85db0b663de422983c501ae12b43d2c18502791d66093854b1b4602241e392ab024e152c6d1854f02ce3d247b08f5100d202241e38e7f0e8e3df48d0876b10ae1d6404a800f01be0614775837d02aa06923a3c167097a13322a7c1271e9201a47b08ead0a96368c2d88089078e153c7be84b323be4aac73f43bb8c9a0eea2a7c089078e049c7a480691ec23d4475692ad0ed6215c3d282d90a96368c9558e7f0296153c7b492051ef60aa4929454f824e152c6d18089078e4aac7ba85b5024e3d240348f611d5a4ab43b688590e8e16c473f814b23be00f407584ad2226153a2a5cf491ec23d440348089078e3dd403c83cd04223da42f1858b0c9a17842d985b51ef23df412d91a10ed6215c3c283bba49a0a3a093cf6101120f1c7ba81b50b6e049c02e806700c60eec6d18ead1c7a081c8f985e103ee47b402180411ea2161c1358f7b1cfe0b447038f77049a0aa411c8b8e824f3d847ba8f510a963ab40938f750b6e06d45c88da3040e07e25c8ce3d1eea3d8404483c7079a490c0a88f6900f60e5c2c5872310b21cd41da9129009a0ffc70380a1016d049e7a88f751ec2049c2a5d2471efa152c3d5c5892529152e7ba85b71ec202241e385e1040e368c1e68f690a96055c9188e7e8a970e5c7ba8089078e16dc2f082071b46490c2ed83b5225201341ff8e0700f61c8c42c87351efe19d47bb8239017507ee43587ab064d049e7a88f750b6e06d47b08089078e049c10385e103ee47b42c3826b1ef63ddc2a58043008207ea2a5c089078e025a0fdce07049a39fc168823905660aa45c841279d5a3dd42db81b51ec202241e38da3079a490c0a88f69072e162c8b1864d00f61c9c402878b076a013470381fb04aa496c951828c8113152c7ba8089024e01bc7a4806b00da01547a88e3d1d5a09642d88171035a083c1f7929f03d20b8c7be85b50bc2155c367426da2ce3da2093cf750a96368c0938f490b6209b47a880711c7a015491a8748a40f3de42f48f768e9306b491b426d9b463ab4900826c8d930614071426d8d92) (q (ReplayFast.packedGroup 6 0x12b47b08f7d1eee1f2c25b8f4909ea108c31a8e068e9b3ab43a68f4904da021c9368f7d04d6168c35d8f790b7220543da87752496046c1e187d3100a2094775474d82f2010c135814500de1d347b0820301251d3604385a30e9a484c13680870dbe1b7439f8f7b23f63df23a6d24f0e9a3d828c0c59124d544be101806f105b06d42dd81f8816b08b405a476b854204423a6c1790f963df4101806f04d6051404385a3078647e4256912f1d5909ae1358179010e33940b6826d0e9a0f1c1e585c91ed20e5c9029167226a3dec26684d10aa615542c883ff0a0a1b7c36c84ad0a423ddc7b08f7d096e13d42118e070f963d247a88635810e168c11c91810eda1dd43b588590f6a215c41687d50f0a183c1e2828d0c6a09543258f788f9701bc101910c8e9b09ac136874d1e9217ec7b088271d5a49b47be87cb10ae207c7758f509533061c54c4eeb810e168c35d85cb1ef219342dc921b102a38f63da87748f97021c2fd8f61104e3ab49368f7d0b461f2c924482782f205b4021808700da03bc9118f7b0db23df425e92408bf709b404385a30dbe1b747bd8f7d0d1a48447bb85fb1d5a496c3ba87b50faa209c1e185cb095a193c5718f788bf709b40bc816d010e168c03680ef097a17ec57188571ef2207c93d474d82f209ac0b6808700de1d347b08203221a3df436c8f7b05860c4a3a6c26d010e168c36f86dd1ef63df492787d3100a20949088f770e7e3d422fdc7cb078612b409f426d82f2021c2b8857704d909ae1358f491dd6021c2fd83c707963da47a8808702f248147bd86d91efa491c75680870b4646043b888390e9a39fc0758179008e05c404a806b1c7a1b4425691eea30306b40f2825504b63de43e1c5b9242e43522fdc26b1e9217ec3e18eac95c716e436647c3810e168c9368f511efa1f0c7bd85750d763de42dc88150f6a1dd490d864d0da2172c256928f103d205604385a3104e48ea3e1d26d1efa021c2d18179240a1a347b4857725161aee0d686ba8bf739fc08980870bf6490a35dc25b0cae4602343d17f0b9517ee0bc8f51035a021c2d192051ed215dc01e86bb07861f343e98859100a20543e188250b9619747bb85fb0b1e1a1c35646bb835a12b435d924b0d8a4a9235dc179240a3da401e80870aee168c671876d0eea126442c87b50d7620543e188270bf50ad602383e523e509ae775808702f2080c037910d1efa1b647bd8171036a33940f981f906260c542dd834d056a0dbc7bc833d04d638f422986c315c544be0bc813f0022024a889c511225d3bae7b0808702f23bac1e58f69240a444a775cf61010e3bac75686dd248e3df224cc03d0eda1dd442c87b50f861f5424c449f807a208440f885910ae1f0c3e58499874a0e9c1e183c1093e126428a83f30feb137c3fa84b4a3fb46c47b051c5801e03828d8c087249a12f42de92529dd73d8473f8179243a3d240378eeb1cfe3d84043921d1e921b748868f7c9dd739fc07581131ec2021c2d19275243a3d2477591b11c7a061c8fe84b31efa16f44d581b5238a064a8d8c1791cfe3d8490e8f491ea206d407580870b4626e41f291b0a473484c2e5521d810e168c0bc926d24b61b7c7be87751ef61ed490288271ed215dc01e921d23f748447bb51b19ed215dc01e91fb1efa16f48d882751ef2195c2e58821103e216442b87c30f960e9c1e184a3095a48e28fdc2dd23f548ee91d85caa4eb05e477580911cfe03ac7b080870b463d441be9293251a4a142569274a51b3bac0898e3d030e294495c89d4a50b05e404886d11efa301616e84b3180947be8f78eea8c4b1424312510d836a443293ec8090fd7217c3f5527b8c9e172a93cc0f309e949c60d6826503c917ee0438577074a15442e583ff0bce19342fd8f7724c3163c30d525f89460e9a0f3c1ad03cd496e0d685a524f948be0d683bf04ca48ba8d9c075236505e60bc8f50a4a7021c36f92398da61a347bd52118b1e1e62900c1ad2421444e36f8f7a9b47137c3fac7f510a21ff23d5c5a50e911e2e0ac89ac8e4f15dc2cf86570b9505e66d1805d010e0f4c2d181790e4e444c7b0878b095a0f0c3e587ab10ae1c8418992011d5a12f47be86d91ef60b0c73f9237805e01fa3c5c78b1e92368c91c9261246e3ab48898f610e4e021c2e080ef099a0fc402881110586490e7bd92470db23df291fc03300fd48e604383d30106017404383d30b461c8442b9143254948de3c58f491b46021c1e9805d24da4a92889cda30e4e05e404385c122260fc404386df0dba3dec7be868d245716543565113810e0f4c91f8ab08f171c9c6d1805d010e0f4c2d18179036a444c7b0922b095a0f0c3e988050f1648dc756807503f20c540f985bb06ea09547bc8657051d48de04385a31b460f4c02e922b095a0f0c90087aaa457444c7b08da3245648e4756522b9b4648046d1805d010e0f4c3d591f92549444e6d1805d010e0f4c2d19237095a0f0c91f87aa8e4f368c02e808707a6168c0a287ab078612b492187290e4e1c843da880510ae209c3b991131e92494c7b081692455494e8d092a4a227021c2d183c3095a493c7b081691d5a12cc7be85bd2476444c2e585751ef5493e04385a3078612b491b524d8dba3df2921c145010e0f4c041523b810e193432e865724e23dda91bc0870dbe1b747bd8f7d23ff1a3441bc5bd0d99) (ReplayFast.packedGroup 6 0x4a367ae8f5510723d62945c06122523d6a8bfc7ab0cc245fa942c6550cc23d5c7ad926d1eb1390e9368e42a4f7172c8f785751c7648147215275a2f611ba8c5c039231549b63468ae2a4d715fc1d3525382360f0a8b1c46f0b960ffc8b14ea588923a92928c2070131493e023858b076549362c591668e7b1cf4266516f829e26f2844c25921112c7e2da85e08e7b05c48b78e3924122c7c39e8041249a381471f86dd1c8a16f436686df0d1a390a926c1711c72386c9418e34a2df2c7c8b7524b83260dcc0f9516fa2de021a921c35102fd458e2b883b29d4b3a9403091631d4d3aa67548ee305b2488c77185a500c2079c3b987d320d13ba614c80f6963f48240438b1f1dd148be03792178b6e499a774d24b242e3ba40c3816d089247a64ec8193032a0ca48f1c4e102fd44f633785da9dd30f247744b1f810e2c7c8f1816d02e2481470c8e391c860b44154913d215a28ca89ece391c4a162c2d985db1c6e19bc1be809d14592f3e5e7812317653816103806f012d2c7e0b6873d008248cc9029209010e05c416891e9245e44f40c38b1f03260dc404384491bef28cc17e8a54963f0f3c58f473d828a4824043924302da1cf47028df71c7610345308e7d8a1205f2702c0872412490c0b681450e7a45ba428c8511e8d1cf690b924b00be0f242248e051cfa3ba40508035030e034c39e87410e6a1d7c05b8465034d492e1e48eaa90a3018473e8f6b1dd23d7c075818710a149263f287c4a487011c0b6817d0a120ec2839c28720e548ee2918194a467162c9504b1f9f0a3a0422482a9163d0fee1fd80b0a45f0f3c75752239d5e061c7764ee39d4a061c7714ea99d52061c773521d881a0e9290dc3a50a8e0f0290bc3c91c75484687591eea2ff45fc8f7520fa3de15dc01e8821241b43f41d3520982ce13328fec5a307811eae03087aaa3f716940f251ef8aee172a8f4c3cf1ec5478e1e78e3ea3b7168c33083c1239f45ec23851bf80c209640f291e901ad46c633086591f0546660369132a31f48847bd518d8892096405085b12111462e2069146a2c716c412c886b90d63d828a4c5910765450e330865f1f0144f61e78eeca27719bc2f1513586de439a899c167012939e63ba8e7b1c3239e4894d0690b6209644355127a1b24522891d0db15c54466381809ca193154c8b350bf8b66443a85bc50702f942b622484471c81422606a91e903c921ae3ea8e3d03c9217e2dd81f690b301a491948578b5e46323a2c0610e8921462d291da9093016c8f146bb8b4a1aea39fc5730e7d211e2d4922e908b014c8d448398bda4222415c34b215907e61cb81f8905301d488f481d80ae1eaa3e3c6530f8d206e02d874890330e5c904481780d249b2407c069255920360d59122900b145c89d48038b16458a0c6c1750319200628490c8838306ac0e041c78356071a0dfc1ab037d07160d581c48fff0bbc85f418f82ea063a0c5c175031507a60d681e883c706b40f141e5835a07923dfc373216d1cbe3df872e8f471efc3d14791901e1e42396c80f0e591fbe407880c8f6b203c3f7478d8f6a1e32394c7b50e511f4e40287d28e8720143a14739900a1ce22f5c8450bd51c36422870c8fb321143ec468b90a21a2a2c2c8510b091e5e42887968ffb217c3fe478f90be1e3a398c85f0e611f5e42f87d68f5b21ac3d6479b90d61e6a395c8390e551d7e41c875e8fcb21243f2475d90921d7214bc859052d1cd642c87348017215c005468b908e1a2a2f5c82b0bd51ff641485ea8b0b20742c24551903615423fdc8190aa11fe640b855089bf200c26f47b18ffa137a3d7c7ff09bd1eb63fc84de8f23200426f478f8ff6137a193c7b1064d1dde3d783268e631eb419342978f1e0a5a395c791052d08863bb8220814b1cac052472f8e620292396c72f01491c3639680a480171c34005510d8b1e4832866c5650c3941a62d880691efb11241e043bf80c60efa16ac17105a93dee034924a9ef306cc8e74f77836a462a0e1c57d03853da61cd918e9ec301a48cc4f51873244ca7a4c51d22793bae1cb91349d5b0dbc8664e7f872e44a2703c5b7224d1a4e375869283ef06d40fb41f5836a07d21fec39907f933960d0906883bf06cc0ef41dd836607720ecc1b303b1076e0d981da83e706d40f943b1872e0ec21dbc397076d17d637685f4853f06e414f4495873612520ebc1b303ad0ece1cb83b2875f0e5c1d74ce380ea4432413c07524a120561cb91188eeb018c0348e3483f310ac1d9417986260d3418a4087810e01a47a4817903f201b43ba910d1efa1b0c4f44775810e01a47a4817903f2080c8fe45fb84ea03922e3c011027d09b6095802884d719343204253830a035a126c24d065a094a0fcc08700ce3ab2043c179010e171c0fc83cb1ed2481492141f99ea2171c1358f61104e39fc13680870b4605e42fd8f7d0db23dec9028f69007a07e47a486bb22863de442b87c1103e0e9439f85cb07fe3ddc32691be83f3171c1358f6102f2021c36c8f7b00da06d410181f90e9b157c31ac5530d5917ee92385c684d7171c089826b010e168c0bc8ce30dbe1b7417c8f7b04da48147b491b11e9217ec92584991cfd171e1358ead241e3d440bc804304d605140438ce50e9a0f1c1e585c70b923da41cb92051ef6459c1d884d1099a1b7c36c85530aaa16441ff85210a0a)))) (q (q (ReplayFast.packedGroup 6 0x1a435d90590ce61212220c6df20ba48148148fe523b619841ea91ef024a207c70a8f851f6e11047318f8780d6029c5594f8587aa3f9433081251c2a01048f7881f22b201bc7c383c100ce018c76a8e6302ce3e12899c06b2265476e8ed85a320a147a633d9060a3b7476c2d88fb6a3b70fbc2ce82ed00de49fc1038f6f20521d1c8f68f8b1d360b4482e82a52569476602f8f36a36700dc11a9154a2ff3abc830516f807a458e15281c4a27b0fbc022820d23e54316034806d02ce3f9404a800f005601140208f8b1c2a08d48aa885f90be1d82856c06505b2079a7c7c5770aea40a4902905c9f0b31dc7c280929f0f3f9433085a300de111c22490591cc631dc0bc8f8583fe3e2a3d8c7ed0f613e0e2cb81dc9f030d4c8624f71825a03da7b7c20d245d3db62c681da9ed70dbc83d4f63a22a20842e54f5f8892476a7a5c7c90e2a0712776c0691dcf16c49004ee388b626f2759c42b20893ac682290290b1607e2757c5b322793aa633090449cf316640ee4e4594ce26e408c89d49c870a044d74e418b32076a71fd11505e6071271dd115038938e602383e7012d38d616c8b649c4b150c8304e1b8dbe4172671c10b06aa14240bf4c77807e15e42e5882121fa44541d2915507fe08b48f8476b807e1dac0e244418b4a45fa21dc43b09ca110204fc5b100d206b4323915915663dec1e1809f023a002a59cc5b100d2096c223886a956716c4034885f8c8e1f2e93981e48e7b168c1e783c10f9e45643f2881f22c50ef613a85bb221505e613a885e824b48448c540d7810e1cf409280d718ee05e46718e1b00de0f1c1f78e3f0b462acc71c87cb1c8a12cc712924b225e42b41de8af5033e2ce2559c0d70e7a021c0928c7702f2338c70d8e25029e38d48568ab29c6b0fbc7218e3e99c7386c03383c7040e080c71f8e391c6e168c330927b103e45641e08e43215905e606b873d024a38d41f78e3f19c6391403786dd1c7249040bc43bd9c8242b432a91cf077938d606b8e25024a1cf41e38087040e080c71f8e391c6e168c330837d24f6208c3c4828f04aa46cc36e8e4498ef1cf404880d707de05c471f8e391c86021c85689f0905300e420687e188de1f8c3f090fd22b2486a3afc063077e097494b45498cc219547ab4253845615ba06bc73d010e152406b83ef0892018c1e38eed02e231dc77240d78e7a0fbc09285490f96080c037873d078e05c4416808700c6112406b8f5b1f1e0efc12e87cf23ce094c02f8eb281af018c22485ad07821f3c8f3825324961d7c7538eb104ba035c75791db033e1b0457a425383e604f412a82528ebf061c2598b388a93049439e854907de3b9c77686dd0dbe3bc48ff8eee8a931cf41f785488e8349d41e045499052021c0318449024a01bc2a48f631ea60df471a8f870b7a338c0fb8eaf244609540a780d70e821d7c0d24e358e7a0f947b5808700c611241e385ad0db60f047c28f890f9e1f9471a883922863e04205846e9c6b021c22480630e7a0f1c2d683c10f9e479c7c18e3b04ba035c3609223033e39e22a4c73d024a01bc41483e5010e0f1c75485491c693aa622480630b460f043e791e70b7a338c0fb825500be15247534e7982ce2bd271acf4d0dba3d6a414c08700c61124092873d078e081c04883e51d5215247b188291c69152603184490b4619841e087cf22b22e3c40f91ef0b963d7c2a485750dba39e47b78f7124da3db2754cf531e9e3d342d186dd0dbe0f04942915925253a968bd83c09d0348941df4e7984ba18ea71dc4491f0646c48e783be9c6b45bc757482990523a040aa89bc9c33157430d4179840605c403781f3027a0c540bc836f23c6066202fc05f1d511dd620087ac824b049471a80870e7a1dd41e38e3707de38fc33083e51c7616c48f7881f22b2191c0f2825503ce0f0c2bb86bb1c821b1490c8e448f4b0dc41c84125810e049439e87a51e8a38641f78f4a9c33018c22483c718ef168c33083c10f9e1f9473c47a58e7a0fbc39e83c7010e3d1c39e83c7010e04947a983e51e9e3864752806d20d21f3c3f291e70f9a43f403184490f4a09947ab8c771cf321442384c778aee193432d8f550bda31dc88f8e788f4b1e9406b4c77807a0e941d383ff094649847ac41258e7a0fbc043873d18ee059c0924eab8b66161c33485dc9d53061c06b4e6d8a12490a721c6dd0dbe390c72248518a52132a3e8c40b228d049622481251dc605b48f44125828a018c22483c70b6241a43e687d122b243f48ec881f07ca05b40b884c710a239b475792231d023d8c07582d9024939b67368ea923d139b6736803d228e27dc23491ee90a32144755528f9ec245ec236528b8b0e177292dc06524b544a61b7838e98ef1cf41f7873d078e021c63b8e3f1e963d4c7a3c061225131de39e83c718ee3d1c71a88170da239127a3c0870e7a31dc1e3805f25163d1433084491e8d4a2e39e80871c330f1c40b86d1251531de109873d01160f1c043928f18ee386c71a8e370b4a19843ba83e51c7615dc8f7881f0c8e45647bd83c30d8a490424f8e18a51f021c39e8213078e3a949478f450cc211240318f478b460f048ac881f23de0f947a3528f810e11249475293903e47ba947c087078e024403085a50116490409e8185237e39ec834884707ca1f348ac8f571e9e43f440f8577007a47bc1d3865b0946) (ReplayFast.packedGroup 6 0x354c7128e9b02a6020439190fd222a4a94814842b236a08b440691a91f15389682c873b20a2167c02f8deb00ba4b041e184ad078211442269217208a02cc6a992c5240640a495287c90e5202040a28e250995480e1ee9202a54b15dc95252c5a0b2017c6f5805d0e7641442cf92c10782114422683c3242e1cec828905d0aea41140598d53258a208487e92a5205210ac1ee8eeaa58b1cec828905d0aea41642cf85cb2587195c7f252c1a42e411402f8deb00ba1f54394807f250b017c6f5803100663e2c814859908560eda90bc05f1bd6017482c873b20a2167c32a844724020f042b885770f9e40a43f2846f07fe0eda900c59f0caa111c9004f8f8b060e948aa83ff045a46d2758c58b07be07e239dc73b1fca416402f8deb00ba3e3c1e38eb1079a3854814802d0a963a6c94287230e4244543238ee71f6e16dc03990891f1608d48d981bf0b020a9482e921720154a162a58e9b00be37ac70a802d249601ea7c7d0590b52017c6f5805d1fca3e3c814858b250a3edc12d8b3903ca41143b983df23ea07e495fc07f005a3852942cf8f205241642d4805f1bd6017439d807321123e2c95f8031250a411295fc58b07be07e470a8fe500be37ac7c5803100fe1c8c88a824d046a46cc0df8b470b02081482e900b054a3a6c956c051240507e602681f89f1f41642d4805f1bd601747f28d53006645e403f844d08a2111c3918721208a43f488a864722b23b9c1e18fb71f1e3e2c2c191b3254b0e9c1d284ff090e105c3ec87ae9f1f16dc2c682011f1d485e10291eca3b316048d950898402485a39dcfe520b2017c6f58e6304ba4a9480590890c8e1cec9568fb7104e3b5422991d8a1134a9480592bd00be37ac7f2805720b21c84399807f00f63ac470a80a1257e3a6c0a48ed50b52114c41390891f6d4afe7588e15078e017c6f5929f257a162c02892bb07663e2c1ff823501714af602f8deb005600c40178f8b1d364aee105858d25730afc0ee52a580be37ac95292b5806600bc81492af8a963a6a952d2a51c2a017c6f5905900ae4a8c39091591d620efa956c5ab10354a5e1539296a54b017c6f58fe520b2097402b802d01424a8c390873b08a60352951c05f1bd601fc03d81571d36152c94fc3cd20514a762c183a4a52f16040e2521d8b06487294ac5a9252700b4942c44722f149ee1e385e29d63017c6f58eb1079a0134814527582b23cda939c58b07c61782930c58b2051497e8c881e4a497054c79b523987d2178a8f4d25f20b9476e2db85e0a31b01d490b409f8b5201740168447013e0f02758c05f1bd60f1c1e883cd1d610c0e02b8302a283017c6f590c5829a3cda7c7d1e90bb90c0e1df809fa2ea01f202fc09f0082017c80581710606168c2d890511f6e0fbc1078b4980de0262181c05f20160c0c16a90508607027c0208fe51f1e0c0c037806b1f6e398c3d58647103e110482283eb16920f2c8148f8588560ec25a4cfe51f1e0c0c0378fb700d6398c3d58647103e110482283eb0ee61f4c02a805f201605c41e184ad1c4a133a181c09f0082017c8058171012a3e3c04f8fe5078e0fac1f29045205211047c2881f1f6e191c0348f4703ca398c12a91b8813f017c8058fe51c2a0c0c76a8b490412083c1018f8b20a23edc11a80370b4a019440687610c8e1d24731806b218a0f1c04f50c59692017c80582031f6e3f941818ed500ca083c82885a504123e2c70a8037046a20343b086470e92398c03581e504aa05c48e280949693017c805817116924114702c3eb01352d2670a805f201605c47f28e05169202641e383e507de43148144b499c2a3f94023804520523e2c1268235169138167f2805500de01ac7db918d1cc50c0e70a8fe506060ad48148e05078e0fac1f79045218b41442d186610249381670a830300be48b48054b4988ae103421d8b488607017c8058fe50412083c1018f8b20a23edc2bc85a523661d8488a864710421eac7318303208a110633083cf0b950c0e1f590c480bf3f9422083ef2472411402f8e15060608347028f8b049a3b5411a9199140a011c1e490288607017c18191409c0b3f9402f8e15088208341038f8b049a3edc11a82d91401017e22083ef0082466476a805f249a40a202fc4410082017c1068f8b007e160c1f78e051f6e476c16c90ad0eda44548b781c51d360bfc0b689b480bf017c22083ef012e47cc0358ed51e6e398c91d914ea283385491c904508820fbc814843b081a0f245b74303a49a110202fd239208a0c0c731844913e2110491c904507de0c0c73184491fca476c1038fb700c209643a4876f0ee6479c3e9805f099e12b41e2430388820fbc8ed8fe500d6492c02080971c0a02549558f37041a3edc0a281671d360df47c58ed5054a0b6485691410605492e0359239208a11041f7924b24c201141068096a4c33f9470a8f8b049a08d4502845f141d492e22083ef25563a6c91c904505da298c1e49029240a38e482e820d05520b445195239888247a47128441245f0fbc242522380c219243a4405f82ce3cdc02f8ed48883414436f905d240a40a41e58440a40348e41e04441a4023edc037905120c2110482285430dbe4174902902923b60fac7c792ab08fe121474d83ff0c9a00f490dc3a5242343ac2e55201a0a2418422090450a860fac36f905d240a40a47c78fe50796)) (q (ReplayFast.packedGroup 6 0x16642cb902907e241740198b5501021c8c354920c8943017c6f583d30b62016c0d680b7019611443138d5305420afc1608e9b20ba00bc2ba80810e461c848fa911b0e26191c8ac8825020207947b084410942087c22182670f06137a131c05f1bd602dc0ec905107a611440698fb70b6201c476a805b0196189c6a9845704c61dcc7bd80830e461c848ac8f61078612c4257811d0e8240a41ee89ec8e8343f402d81ad006615dc38983a7074a0fdc27f84550e371c6c3d7426380be37ac8fa8081006600b48148e251c29097e22880b701a63edc2d88ed500be37ac02d9193201507662c6845102f34b1c8b040d380e605e205bc0d300be37ac7318057016e40a4019807f0e42191c0ec87411f6d034e02f8deb253e02de7be81d91f6e017c6f58e6300ae354c05b8e150a9641440698f8b0062097c03f83c707b63acc775425f8af200c42d280570e461c8488a8647101a071440e91fb03ce0a4c1a3825f04c607ec3bc823e81a707647db8f7d00a2152c82885a5016e385402f8deb1cc6015c2cc884525420ffc21583c7208a41a422487cf0faa45e494791e70e52000c0698083033e3cda05bd27b20a23df402892af03b23edc2d2805f1bd6398c05083b107fe02dc3b692a2816f017c6f5802d016d4abe0ec8fb700be37ac93d90510b4a398c1e392c30e42191c951c81b1fc949ee2a58f7c816f1cd405b52258096076a8efc2a5037d3df674d8f7d20a2477c7f25217a44a3d828efc1d91f6e017c6f5802f1cc6015c3d5877323ea0f4c03f4f7d80be37ac01781d91f6e398c02b84510b6616c47f287490ee647d403f8e0787a20f348229029028319c40a047418e823f9255bc67120892aae1e391de8e8316c43a441d980be37ac731805708a24b243a090511c0e402c95e8827040a4b6476a905d03b23a6c0a48aab25aa3e2a555c581055601ec3b181c483b31d048288e0720162a640ec8f8a9533013c95d41d98e824144703900b040a4af4964805f1bd6398c02b81d90ece47d493d807e83b31144964874120a2381c80592d920ba16044138ed5257a017c6f59155218a1d048288e07201608140ec92c91fca114455b8283155609cc3a090511c0e402c4138ed5040a07647318f3703262a62703c74120a2017c6f58e631fca015c7038f8b00624a8c392875d1efa3b540a892b29efb017c6f5927500ea1d04828805f1bd63f947038f8b0062398c02b92a30e46445494b905d0b12076496484510b7606d47be82a51d3603bc90b8e15049a08d44d75217a5a20124814876b8b061daa703c74120a24b24966845083b31d0482892c91cc63f9422885bb028a0764814921720164abc7c583e31c0d4abe7be82a5255d485e2c592d708a107660a2874120a24b2402f8deb1cc6015c2288033242e41742bf92d320164b6c7c5807b0e4644540e282ab03b14b6e10292d58b1a4582969c05f1bd600cc22892a30e46445494b92d2a42f017c6f580331cc6015c7f2814508a216ec964874120a24b5403e921725b2402c392875d1daa4ace9598f36a5b3162496bc20522c14b562c483c70bb54b460248397005202fc1db4f7d80be37ac018805700f61c8c88a929720ba16243909159038a06fc2a38583046a40a470a8eb1208a176c02f8deb00ae0f1c7be52178e8241440a292c91cc611442dd92d1242e4b4e7c592cd8b1a4b3290bc05f1bd6015c018807b0e461c8488a9159038a151c2b885832052176c1ef83c7242d4b463a09051104e402c964845102c63a6c15482a520ba3e2c2c492cd840245820ecc16f1d3502d687e805f1bd600b48f48735016a07628f4c5710b32165c8f49028858b013c162835703ad4186027859705920772754c04d07611d0602f8deb1fca398c966902920c200c40168f8b1c2a21142158ea90e81418602f8deb07a6168c7319179089241141ee92c920c2150c24252cd8b46017c6f583d32592398c02b80330aee01fc8bc8723089243f482283a507fe41842a18482a593017c6f58e6300ae193496492cd0e83017c6f5805724c23e2c02985990b460f4c42283ff25420f7482284490e814b3e2bc91b2a59b193402f8deb20520f64019807f23ea2094965c5a323dd4b262289051258f19bc83052618b460f4c01885791ee9485e7be9044a407017c6f583c7079a49842ef50598066020239dc5650aaa1aca228d0590e7641442288e152406485c7c58fe5258b15e42cf86571ec646ca961c02d257f015c03f5217a0b21cec82892c3242d4a4e07782bf0221485e95f91f5104a480c2288e1520b21cec828859f00be37ac90b9292a57f017c6f5805d2406017c6f58451257d4b06016807ea5274a4c8225217a406416439d90510b3e172c8f7857120520f7490b52a5a18a02027bacf7500fd4a162cc921780a64a82901c05f1bd61cec1e9905088a31cec828805f1bd611441e383db07b241148148f85809a3e128d4c05f00fe37aa24fc05f249637aa228c05f1bd6017482c873b20a2167c6a984510056013402490291d3615dc8d485cb104a47d424f8149010146a639d905125864162228c05f1bd6416439d90510b3e1144731845322f2416473184530e76414494290450caa19fc540445180be37ac90b904508a200c40198f8b20523896215884488a3416402f8deb00ba1cec828859f1e6e4b041e08451089a0f0c90b90450166) (q (ReplayFast.packedGroup 6 0x75a10fc50721e507662838180834b017403480671b0d050e2c191b2816f26f44d880d1135502962c6804503b5017e02b807a8057055c8b787630105002e024811080130024005802b0b623edc102814280570adc131821f03b202dc015800b0012032c02f8deb1aa6029476a8fe502f2050c1028fb7254a04760d587230e424454323915922aa3dec1e083c3046608bc17082df023a1ddc38983f70e19050e05b805f043e06ec005800908a2084496385fa814b3f9422880b7014a0694391911502863a6c07782b704c6087c0dd81d90056002c004805f1bd605e470a8049058a40a43b5816101760842162c0492465069613181d903490ade15b80a508a2002c2d985710bb5050e228800b258e1144052800900160b1480582051f6e16c4131802b0b66017c6f58d53064e05242ed88030ae2155481486450932050a193c451014a002c13181d9005616cc02f8deb01021c8432381430c8a15542ed42c584c6087c0ec8451014a00ac00585b300be37ac0ab80810e46445494b905d21360ade00592c708a1098e228800b0b66017c7038dea843f3e2c22880a5001616348bf41d98016017c95a8dea835301c484340a580160f8c0524143805602dc228825504ea3edc07fc5b103c902967f2805f1bd640a4019800b001217641e3802b08a216cc05b80cb1aa603fc03980711f6e3b540d685b103521c8c39090fd222a191c8ac880f1ef607947b083c32016047416f825504ae12bc10587130c8a0fa47c583f70bce41142c19269243a0e9c0e2869f0d16029207fd02900be37ac01983c7005602dc07f8f8b0b0605e470a80a703521c8405b814308a106a61e381a5805646a20bcd1852365050e55980e104ea3eda07fd02900be37ac019800b00120f1c01580b70402082c8d48fb720161c8439285b10c8e45643ae90ad03ca0f0c76a8255095a050c0c28f3702b24ac2015c05f00ba37aa005c05f1bd6017402f8deb001600ac019802f005a40a474d8e1502f23e2c2cc81a5057e03fa0d2c1791f161664828900b0dbe417416480ff908a03a606381de8017017c6f5905107a602dc22891a90e42191c00591fb1f6e02ee03983bc801709540bc8f8b00be37ac82883d323521c848ac85a30c8e0f0c0ec87250eba002405b8f3700163edc0fe8fe520160df436481a4801741442d1805f1bd60f4c8d4872122b20f0c07484af0c8e07641e0851523ea2094392875d0e461cd405b80cb08a2189c6a981ad1ef60d8c16f8123023a002c10f8fe501760fdc397872d0fbe137c19384550a560dec0d440e99e6e02dc82885a300be37ac1e991a90e4245641e184ad1daa191c1318fb723f609540a1818500e21c8c39a911b0e4a1d748fa882503b20adc8058fe5017603a40b4813e81d3017c6f5864723f6095c76a85a307a645641e184ad1ef602dc038900b24823a6c1b181ad0782032c6a980e900160fdc39687a105ce0a4c07f414380e247740a140bb80be37ac82883d30b4605e47c581a5050a0a048f780bb20520ffc42242b780be0024176821684c702dc03883bd08a1076625681791f16002402f8deb056e0b1476a81d903fa098a0ecc05f0012085c92081d8858b002402f8deb02a2046c8058f7b03fa3eda15bc0b700e601c47db8ed502363dea0bcc009016e017c0dd817900e608520bcd05102f2385402f8deb00ba0f4c7f2825f80624614967417980be06ec00480b708a2029c10a810184ea0382004c17904be114405b80d31f6e16c4080805f1bd600247c5803100b6032c3138d5322f201fc391872121fa4454323915922aa07147bd81e507860d1c1498363043a145419387310efe099c141926120a20fa41f190452052110c1d283a70812121c3c8417980123e2c2bc905108a215c40bc425f93da040602f8deb07a6414422885b300be37ac1e88ab724050026228805f1bd600241e383d307a2414482285b30b1a03ae33885de8013114400490510b1a05e205ac4a324d5002602f8deb08a202dc0698fb700b6040407580091d36013c83082bf20ba07742ba8599205200cc040872321fa0e9c0b786a915590026075810108a202dc0698fb70b62017c6f5805b005e0204391872123ea191c8ac882503ca3d841e1825500120b0482e8575093d002628a805f1bd600bc87e91e908a202dc0698fb70196189c6a981dd00a6012c8148e150aee0e9c8c580b5090e00243a040eb8202114405b80d31f6e16c4075805f1bd6016c6aa900b04be0b1474d802f01021c8c39090fd223645648f483c3095a1b7c82e84a10aee40a402981dd054212c400f82b70322050a258c05f1bd600bc16380e901fd128622880b701a63edc2d8900b00be37ac080805b058a3a6c017808123ea20944248255093f172c24dc64d01c90ade00780ad056e0772162d0611c35040602f8deb0202098e93a900a8203017c6f58101057e492c74d4101a2823b5408081d9893e3a6a080c0eb036602dc02780ef058a07740eb855900524694053824e81d7017c6f580b700e23b5486280b700e2017c6f581d920a20f4c12f845101a63edc2d88ed500b6098c82284b1057e3a6c01780810e42191c0f280eb1ef60d8c02f8deb07a6016c15f8e9b005e020439091591ec21114391911b05824174150810109361282258c26300be37ac05b81d920a20f4c006845101a63edc02d81dd0ae2) (ReplayFast.packedGroup 6 0x6d413b52d7865e0602164c135026e00a213fc2c904fd4b4e1cb8399086d4b1e288927b225614ba935c525026206528f3c5250262065a89cc595255a4a84871c0c3030543860c687518ea214ba6ead017079a3752042c66d01092ebe1eb83d51bcd1fde8108dd307b6409a204cbaf08121fda862c5ef07f92fbe1b692da881310244ea8bef23ce294276ac10b05a13a6e2c791030c391ed627d87b5258d09fe2cb81de84f709fc199827a98530d549744c0789f6385489c4c038a3249aa5f7c40917de29425eec2fd05ee2f725f7ca6513aa0d7c28f8c030e5a1b042618a668e5b1bf43968bee8ccb11743324c03978e28ba5f7c2fd1da92fb636090ae978f141c8524baf88122942386c79b0f25114631c90910e01102696b840913aa1c3422889ec975713f487444998d4a3a6a228ca0508a212641a88bab17da2fc45ee8513069613f424f8e1b0e812eae085817f0a1229a45328a6d14c22904289860b1bd512661859119218a2fba228c17509321144381836d0a3e0d1c150835121962ebc5d54499978e0d4424c4baf843a4b946044499a1960c2c1b68513068e05d45d7849925ca21b4437821d0f2a1e7c38c92d317952ebe6058baf09fa43a442d907d180642325e3c17506da147c1a8834721962f1c603821d25c91c364ea84090e1a30a453650cb86de432a614ca69140a299428984fd06961d7443287ef0a5a118c531470d8e1a29025f5c36f21c51c36614840913aa2814302870d0696275428f92d7093e21b4842875d0de21a941a8817f02162faa386c34b0a3e13dc38686f49853141c20489d525ae281428f836d06a205fc61480f902162fc41a382930d860bcc35490e0a5bf147c1b686cb25bd43161a690c4a26b0c2c89a52ed80e607ca959d2b310c142361b6908ca11f0da484752eb8a2614b2974c10b02f54b661b79078a5af10244ea92d7140a29b41a592d910b641f48458a62a5cf140c37a52e58d860a4c8d786fca5c71b04970c6e50e5a1bf296fc12325bb1c0496dd07f031d4b5e20489d525ae0d445358a050e06179c5318a1b0a3a0da4536834b0c721bfc436908525b31d7453252d794d2067c4dc50938196424a96ac0b301f205ea969c29306ce1a9417986c3055a1b8c17281bb0b820784109438f86a20e3a968c307013912662888498847f0874141823ea59b115c95a52c98a0644e2963c7ef0956102c296422f864a08bc15652bd87e6105a95dc6a30dc94ad629085448ccb0d84315851b0cc94ace3f684a68c27185c309856ea5630d847dbc5171f6d4abe36092a586c21bf2822c6a52089102620489d4896b0c9c25a52a385260bcc7be529fa0fa49ee288849e8e3b1b0c372440988121c7452847e9890e1b0425387e90df949d628c907d24d70db47db524ba0fa422e28e836d211548360e482caa40718b437f51e989d610f2200c7ad0fda1004252511b8b224a8238ec35720da479c28387f714c205fc88d80f914ca13fc52082930e391fc685d86f28e3b0d042618a67090e1aa417e84a7055e1c743f851e7834229a28eec2930d563df28d4c85b20fa45fe28f849e877b140437283bd0de545061bf87b720fa126288dc3570a0e05fc0858a2ea18b141c851508789de10f2828c50720a1417628c81230d8a42ba828d10702fe012405e8103005141161498f7ca05307841724f7d86923df2805c50702fd3f9636186fd0e5a1b8a7dbc6c10df93e2e42d90e89efb0abc3cb8f3790c21bca759c10b059d309e28f836d184d38761a785e6984f1b0c37e8ab790de1c643734409956e102461383070a3e29045368a651c3a28ba613c51f06da3acc6138c0b17e21b0c17986fd10de30a438c8ed58d521b92613ceb30a3e0db47568bab184e216c83e86ff093e300e31c8c02984f3b546138d5517d93b5627e90e9145d3ace5208a6d0a3e127c436908514ca0d3c1c583330d46140437785f7049607244f64e9b8d5230a222ac3f308a92f16039802897572f2c5d58bc5175e38763868d54956f3874836821f0166147c1b68703156d398e0b7817e9c8b155c1314e1d8812141c1a7817f02de027270dc6a30d4a2faa204c4091371385643287ef0a59381e361872f093d37ae24f86a310da42148ae4d8785f21b0c24f86a30e5d355628090e8903b0b0c35846658cca1bfa204c19f14d2441c0a283570a0e02cc8368a61033a294440e836d0a3e102455b4d5398a2053465c4ab794d6298453183f30c56117437f8a6d10da140c30187d7082d102628f836d0e0615141c88a6308ae0dbc1f98a1b1482428431c811708111d563aa8454903b14847228a6714c6290409e86cb103a1c0c1c8836f01c6286c85086391c3a4864710481d94ce29043658a6314c229ac240862b08ba3b348918eca8fef27540ce89b88d171b2c149868a8fbf0db437e87dda0fe06323d7c51b07e61de23d0c6390dfd102620484548f2315742ed478390da1dfe84290e88ef31bfc3ee84548eef0cdc125475d8a021a8c3794741a19e1bca397c6e50e5b1c64437470da19e127a364c79110e51a2e8d787008bf703e40bf45e786de0e42295c0f909bf141c92144b18d5230ca257c6cb0df9128628d849f86ce126636186fc88a30c2c04e44098eaa063a1fbc5b703e90ef638c8860864f1fdc43942e187fa13d2162c05122910ade2c786af04c7159430d4233809e))))) (q (q (q (ReplayFast.packedGroup 6 0x2114026824883a70d4c0e99402a84f15842b38640a84b13ac05e80b0a8471b043ef5421842619d404e541f89ce4e8a609c6c118254e861b693a0a83b065c0388198a8370d4c08780c102f550660499415008605ea782c85b20fa12ba77acef51c5209947825417a372064aa0ac0410125504e35682cca823173c2b7540f8c723ceaa06c0410129502e2da86cea8130dac7db54078f3e0ba29d0c22304ee437c065862727424d22a02c06f24cd4e8683f908ca1570dcc85546178c2e4e82a01c0c10491500608b82e6a7ff044c0cb53fd8a3e44fa9fdc35b05ea0e029fcc3450de51bee26d86fc84c3098437d53f7839209329fac1cf05954fce0e782d08f43146c3d053f18e123c2a9f7c169032d3ace1988eb2a7d70d849f550a386a60dcc61490a3017a030427084e70f7e4f8c0145093a11a424c9a451e989c247a29f6c331059513de27b90a4a7d7216c433938fa71e4eba136c12f04d94fa60358096a7cf0f4c7fc4777839217dc34a877684c30c9413082e4a7cb421437a53e3853242aa9eac0db27a90ef635183bca1c7043c87153e18332029c9dc53df8d5a0b3a9eec107021e00a29edc4a3241d4f662f6824aa7af0cdc1968252a7ab036401453d3832e42d409f53d1859a0b3c02781daa79f0a6401453cda10206329e5c50906aa20040bf87bf0c4a041c01453c984f24f0c13e53c782fe4f040c04253a18e094c19e4b2786be0d6c59353c580963db29e1c07324cd4f0602480c8a77f06040bf804923694ef60e48214a7770a6c19e46d38aae154c36953b186a64ec29dcc197033201c407053b7809a0eda9dac01f027d4ece03781f2a763092c158c2b106794ebe3de8380a75b0d5c063824ea757089c2fa53a9824614640c552e78c064b9a0e8c1d104314e9e9ce867ca74b1a7493453a386aa05fa9d0c35303aa4e7e111824aa73b18f431f856e81d301240744fe586ce3f929b8c3cf26e14d162d29344a40313e4253422f868e08ba6f5c5111bd5464e1e792008883168c220518d8402463289cc05b2325189600786248b2b165489c520386d6480a9cdc50d215d4dd62c09374a6a301749a847df8a3e1f7a759c3551d65027e1e8809ea43b00dc90e474980c21d22395c1b10e550a5e0d88296844306bc11053918a3e4e42257c367095d4a7601f929ca6b716e49ad40ff80d203fa05ac03d016947fe25e91fea3f3019c8fc539986e2471a854c34521514e5e22986530b5209742f4863a8843164c210537d8b2a4df2720c0531c81029610680a4a49f0f9c9274f7980a63de29cac37123cd4e4e40a918104914e461b686fc895f145c2575139875e142489c538f8a3e420483e818b05ba1bf29c6c5110a5d41461ab9050a7170ccc194824aa713146408c818aa70f0a1442e53858a461c0c2a253838a5e44ac37e538189aa134c1b086c1096a1bf29bfc19908112f1613c827d014e2f123bbc3530eee0b32217c3450eb91086025824703bd0c86210842f09e90bae2c7930e85d30bac19082e8a3f7016c8fd476ba22a1daa9bec051076d4dee01f8583074d4de603680ef02be04fa9bbc5430e094dd615581c4a62f164498b537385421ac29b8c06924014dbe3628f7a8d0f1a1c0f2536d8852186a584c187161143c62c190f0a6d3160c01f9368a6d7025404b8171042542868508a1a90d701a443550f1807e43c2423c069108d4da605a82ab1e9546762d880690c8e46729b3c03f0b0645529b2c201179d466e00e919aa1e30e948789154a61b0f7c986531f888e4c7a435c5b110d549be12a926ea6c719d4886402b8b0600aa8b7c58322dd4d862249178a6bf15dc1d2535d8b62206a9adc5ed0cd6190a9acc66d0c894d5e2148814a63716ec98d4bcf80962f3a996c58726594d560af8092979f164c12381da963309942298bcf16314d4e12a864703c94d461e683c0a30b46148aa534f82a2020a9a6c4b313254d2e2d58655024b0f5409253498a3e06329a3d24907494d162b985caa687420c1c04f5f879e3d7a9a0c51f22fe41fc89f533fa59e4cf697b828ca67720f439f529587a24a5291ac25b246a3b9a99cc2d916954cde33880e4a66b19dc2ee53338cae260a997c03f0b064cbc0a1533188a624e2984c591008e0f84984532fa1e20e927b1d2cf0af23d8a003c447081a001a996c6750bb91ea62f687a8a65708d44fe51dfa5fe477a994c2a7168520a62d89178800f0f2401c846f10521f8c003873501714c9e2db85dca64b1964223846ea647092431042b380b60acc7735321841648e2925d24b2642280c1418a5ca6430a041428a10a49727f49908a26870f0e1c9258806a6430a1c50c531f8b5245e23c8c5870f22187a8a2d14501714c763248ee684ff013c13f428984aa1e24144531b8cda443a98cc2010bb902162c88084a62f0f7421483aea4c30174930531580d21aea3afc0a108a61d7a989c66b0b72443a94cc063253102162148084a33b46740f2531180ba0f0a987c5ed23294c362c89308a61716441ee930988520eca983c67724714c1638a8550a607161c33b83e90bb54c062c583e323b54bfe3b1807aa5fb028405c4f7580ba19742b983d30b463dd223ec54308f905062d98140a5f70e9497cd18300fd4bde88a8786a1c3144c87052f5a32201fa979c35f07014bc67b1880ca5df184430a856ea5d307b42df52db836e) (ReplayFast.packedGroup 6 0x45f4145552f80d60252a96c03100fd54ae02d807ea32f16c48cb552984aa03faa93c2a72039549688b83a8aa47021c82682a72005548608b83650ea1547e2838182aa3b0d149c693831012204484287bd27f21b6c1c04405909e4fe218fc6a30a06121c2868395100e20243f59085094a1bcc377831f080a1eb2a8dc28706fd54661c091370a65545e29991370545545617e9082aa2703443aa51af843a46bc90152b39aaa1aac959418f86da063aa88c36b2705543e33c93769ebf018c7af5389833a4e2284bc365212d0436184810c8f430dac3d0537580764dd2a28c29d28a1507e0188086823b01a408e4f8f807e3e3a5e2d45717891fa628b87e88d170d9c34552e586ce4b923f0c3c90fc1215e03488568e5b0d8439642b1857e507c158512d8a2244b4297550d859a4ab416553e586961bca7b8c34527c904160828f70a9f3162ca7c538986be4e22a85d46303014ede21993b6a54b1444952550986620ca41665507803e004406454f5836653d2a82c87b03462252a81c36122255406056833ca9ff4b1c4e854efa9de4b1c52054fd9136119444b54fba7ba05fa3acc25b0eb153e602692a0a9ef0e6c2b585610d9e12faa7ac1b7049553ce27e84f9133d5136a2691b49ee312447b854f186da4382a77c465258e290a905c58f2416188aa76d3d10abe1ab2a75c5890b1a0b323acc5ab0eb153a6a7083b0a9cf0c143844c1d89fa13e460e54e5a1f61bca4c3c4fb09f2261a9c1c5112705538e4d6819f139153861aa810f009a05eaa6fc509086d53766cb8f2324c2021aa6bc1b329ad536e4448281110953662ad85690c453dc614c8f70a9af06d410854d58b220eba9dbc591276d534e1768380a9a3104c5d051cd82d605948e647518a261d440c542b9808a4fa2158c2b90561533e286852ea99b163458f54cb943a0a0450353a9a75228faa56d4ad13d5305e27e84fb182d4f3e1aa90c7279e0cf277dc25d04b23beaa64c1b3298f06e4a0954c587a22ce2a19c34528664fe2a09c56d0ab6504a85ec42f068a42f2475c9eb0342272246ec02d1ee9232646e88c9259223aaa61c4fd09f613e461654c1a982067c0d189d2a98326ac0d089b68d1b0b3c34693dfa8764f7aa56d4ad13cd52fe17b89b4a97b0d0c1a28a12a9770d141de54b985f228fa9dac017276952b614089e4a12f1464091818ea1070d8484b8fb68d6715ac2ac86b28e1b067484142af8e1a0aba5fad0cf0de92fce2cb86ae97cb2fcc5f28bf497e71a945f9476381021d8c8aa5437860a0a7aa01d4ad286d072e0e59402a96f196c7ed54b5818204240bd544b801e512aa59c165032d52c6007800d01bd52be0ee80190aae0a7aa56c01f003203727c5c213042202442ed44db89b63e2a9f6c1c927d91bee28481090df552ae1a282ef1aaa429c42e4bf38d462fcaa54c2651f39529e1a082aea153181485454a5809e092237dc0c302f9098683e86fb04c1520e1a286f489b70d2483e948309b6127aa51c48f09e95286a31940ca93f03ec858549d843a0d1c398549b8c324eb2a00c29305e25002a4cc3eb2555525e007801f0221525687285ed23551e961a887a4a5b7008400d92daa8231754a0854938b26186aa48c02100360372618c6c50dc92ffe00f801901c12f963548c3097bf2ffc5ef8be497ff0bf41798bfea1070db484150c386c2430aa28c4930d2546b61b394510d96046c8d6548f8dd60a7419e5093a10241f4849548d8d56140407d8f7ca9170d0415154518a2e5142a41c293290552261a492e6811b023410c5487836606d410940c583960314126547d823651f2a42c34f0721520e361826085470d84151548185c64e42814c7b70fbf41f47db46a78d860d9c179829302ea147c9c887df25ca21bc065821b0f3e40a413b469b8d361a9c2a84bdf85ee2f7a3ffc79f0ffd51fe0f080cb04ed0a8e17e8380847b0c94151823ca8fb0d9c36591ad095d51ee2c681dca8f3433c7db54778b1217742af86aea78716dc9e1547586b60e02849c36d21254ea61b293a89cf3014c73c54738b121abaa38c06b01c1024e0088019012551be127824b1f07012c7c14c138d86304aa36c62b0a361b0483e86f8a8d70d8486b45c7a8c6171c06454698d861cbaa33d1a700d60fc2a32c27d04f201cc8d35463802e003406450158da24052a30c51f06da062a9a4c36d2691517e1e3929ca44b042c9128c28a7fb44240bf50838702420c9fe545d869a467a1fdc229017e0feaa2dc58d0b120b42a2cc627019609ea42ac58f0c391e8e3d18854a8af06dc0da82789c173f1c7a6823b1c151f76846836d0a3e1f7296dc0df25b551562c9861ca8a707b413d54518d961c0292cc6ed24b1513e2ae861ca7771bac9dd544d8092012c168482d84fa20b413b544b801a0382871c50906aa438aa24c68d0bca1ab29fac49109e91d4e1aa810f27e9056e3a9874f02b5511e28b94458d9612bc243811b0969510e8679408a44b50ec91282caa883216c37a543f90b61d72a1ec6c3077950ee1658597059d114628d8450a8730d2c3ae542f84260864037910aa7e750bc37a410d821a4fcaa1bc071027150d6436909484c30d8c83e879b04c207eaa19d0a7070550c6205929c84cf0dac3168266a85f134c37f542d8b7a1b3aa15c37120f150a626b87eb094d1de628d8778a12b0d8c84a4353876e)) (q (ReplayFast.packedGroup 6 0x18d4623492f988216c40348c4306760cd42e785b50b66314c13c8c4f23420b6c12d877317760eec3e984ad0c560f1231ac6ed0dd615bc31a826b18a518d66218c410dda0b6cab3895f125e176431a5567878e0f2462485db0cf63152ab1c02d005e315aab0c6df1a79557e2cc95578dd61ab2aaac6df18a1554e36c874d1a45416682c8d192ab6305468e85cf2aa3502c69350598122085c0488c45079a33d419d83350366163468390590b9e17442d982791a42096c43592198c562f2282ccd0719ea1bb419d86eb066a15bc82c82791a42096c43589350c56176449f5059a84e19bc693492f86760cd4313825b04f21b0c4974c158122170410b4c0988260e92602c6db0d5a351a31ac641189d06961ec90588113024427684f1042e078c31a859d0b9e17442d984bf0112502c6b24089834a0cec19a827924320224aa58c09180a32aa604c2db102e30241dd862d196d022619d833504f202246558cff05ba12cc1dd862d182902268d082db0ee61f4c0448cb70776096c65643bb8d822eda044c2db09660eec60a80890c56152c64f521986760cd413c8d0719ea32bc69082e309664862aa5d40b23ef34d41e68c548c6b06cc04882170b1a078c37686eb2ab615bc10b84ed09e212fc8fb86352a96554462983cd1a6555464b382db05c632baaa5cc41079a33da8fbc3c70bb247dca058d0509da13c425f8d6505b6259e3608966a8170cbc19a838b0e0d47de67a8caf102e349231ac4ed09e212fc4af897f0d96349468182d91975078e375940a8123082404881e323ee0f1c94283cb1a321bac36f86cf0c6a34c28fbc1e301220824aa883cb23ed491e9238d250dbe3582923c6dd2aa5486612d8bb6a3ef34cc36e8d18975b349c36e8d6489370f3c1e58d2883c708240ff820d06760cd468e8cfb1a1a126c0f182db1a921dc42dc82791a8a096cab18d0c83c7347437581e321aa352436d8d470f4f165c35641e39a1a33ec19d833504f2351412d81e28ee31bac135449b841a07fc67d82091a3a32cc40782d90ee21e9c6868d1d0dd60cbc19a838b199a0df48fb8c0105421a945f98d4683c7343468e832f066a0e2c666837d17590246048820d2abe191c1048d1d03fe33ec68681e3093632ca0f1c6ed00ca42b416c8ee70b3a078caac8d448123557c8ac8647041207fc92380912a965554657921919760b6c7bd521980d203fc8cb8ee704aa12b490c8cb6aaab16943768065215a47840f28ee71a42349412a955caa9707fc19a82090122557c923915906761bac2768cab0b46019c8fc83c31a0612b436b85b904f2552c63d819701c502462d1849b0121442636591968937557c8ac832f09ce465c256937902fd024604881ff0412557c9239159078612b488495610935442619d832f09da0cd427382792a9631ec07193e10301126e0ff82092aad0246034809084d712f436b409183fe0824ab39555041a557c923849b10461e2402286ed06760cd4048825504f216e4ab4837d04d60a3a048d567065e0cd41c5956906fa44244db809114a155560ff82092ace01a4aaa510980da05140aa8c91221213b419a84e727c24742ab4c0691985559e0348cf4a48f191c9238cf2a4b7341c36e8d14a48f341c92d8cad0dba491c68a555f84120834aaf8d0d1a0e1b7c68985970dba1e6468a55659a221954685555f903e08240ff820d0936347467d80692abe205c16d91a119661dcc0b387d3232e12b49bc8c9b1a3a0cbc19a838b199a0df40aa8adeaabf08340ff8209103e126c67d85b100d23524aaf81e50ee61f4c8cb84ad2aca55862dc9560aacb0cec19a82792ac734741978335071633341be8a18aac31bac366555f841a35240ff8cfb0dda095412d8d452abb16e4325555b8dda1bac0d983970b3215baaacc2550c95553636e8d328e7f1cfc9adc6df1aa1126e37681b32a9a55642d1849b04aa4d6caad8cf72aaa47bc2dc826aaab71bac07f87730fa6465c256955b0dba2b8c699555b8e7e15dc8f784410dba1934891955b00114d6e2d18d190aee47bc220864d1a364ddc693449b8b464d6c68c849b23dd4d6e376873f2aba16e4321864d23de34b49ad8d34aabb1cfc36e8d33001215dc220955b9a7e543c6b255598dda1bac0d983970b3215bc2dc9550aaaf33d4aaac6dd1a055546aa88d25240a554e36c8d22aaa31b7c90286dd1ac155362d1954d1a421cfc36f8d4f1ab255449028d2eaaa315dc2208d3b2a1e3572aa6c5a30cae1c9c2e585710ae615d4aa68cf71a5a2ce469a950f1a51553637686eb072e15bc2df954d00d23b9c3b987d32a9f489c8cb554da40a3402435c25b10d5552e8ac86470f560efc67f55499a560f3462555478aee15d46985347881615ec9a38472aa8b16c43a4864926cd550e0378203012d217e42f9366aa8301a4343553f846e4552a9ec06104b21a1aa9dc06f008a07fc04b5539a2aa4bde97b8290aa6f54dc54b860b14ed54de303860514f10eee03383baaa6b0f24205857b078200041d246878b4a1a1aa8ec36109fa5472a99c62d222554c60cb8408a8eb0bdca3a52818a460dc40cb415b822e44fc178815aa4ab00cc2bd83a6838f00ec2c081c691d723ac4fb51f7829e49523b1c2370ec53e0e1608f82a2fb00cc2d191f723dd455e036804325011dbe3a492fd0e6e1dba03dd15700f50a2e034825b1dce) (q (ReplayFast.packedGroup 6 0x1a6236ac6eb106d1a662d191ef0dbe02263269550810b024436a808519e6310434c8cf707b2168c46e882121fa022246ec577088247bc67c864d26ee3412044c0850daa0244620869919ee0f640448c151a0202d4648804f02de0afc08880ef1956017441291f5034a0534661469981220214620808919e61b54163c599058e33e41ee81f926ae317446e8cfc858f3054680857507a60174aad80532326110467f881f104a16e48ac91f51a0647e403f8083195600bc0a292931921095e1e580b4810b095c40f8647012202240428c430daa305462886d918a61bac86a8eed189d095e0488089010a310c36a85a504ae311c2cc8421182a31442ba85cb18aa0f3c624854329ce0b1a210c6ed0c9a198432e8c4926da313212bc091010a310c36a825718a21b6462983cb0dd61c9c86a8c4e84af305404440858112305436a82570c8e207c1e98089010a10845f0877323ea016c96085a50dda551c2e5864d15d61b6463686991aa12bae36a82570c8e207c1e985a50b96193402d808908422f843b991f525821f4c8cb84ad0da21ff6376800918de1a66123945488430f4c02d85a5182a344c36c8bf304d63452042c6d507a6095c323881f00b61694044955b182a02145f98d12810b022436a82570ee647d4323881f07a630543e99197095a016c9608be10daa1084aad86d50112082c0e491090da215d436c85bf088200240428d3e88430b1c34c84410aea31b42108d508d3334e42108c6487eb15dc1ec924484af1b541e98256858f3de4029833b065e2baa12bc0890dd6416404486d5058e322412b882523ea497402d80890daa0b1c644882523ea207c8ac8ee70f5647ec12a8c8107ea47846588071232e12b4920807f005e325a1facd2f0dda55746994257aa8e016c77385a523f609545f085cb0c9a1a6436c87fd006647ec12b805b1dce16940f381ad2a561c8c8fa90fd26be0fd492247fd8dd634cc86a8d2e8d3303946ac43f58d321fec1fa87fd286932262d2805b0dd6342460a8d1319121b6468a8bf30d9d3226410882521fa47d405a81a51926051402782bf022203bc656814d198930563759058858f1b5404482c71037206caad85a500b61bac5f990591a252fce2ba86d90b96345432685b91a2e344438291930a86342a40dd55b00b6207c412915923ea206c68885b91a2a47f48f08cad182a31f422492c317e6342a60ad159232e12b40389241198a324c0a980829037305440d8d0a982b20948fa805b00fe00b45f9ce2518bd206e41291f500b6206c03f802d18be108468785732325206e15f923719250b1e02d86d50b4a0224773881b17e634ec33082c705820afc6ac8c9f0aea00bc41ec5cb107a54aa163c05b1dce1eac64485a503ce30546ad8ca32582020c63584211a9e4d1440f9159232e046c65b8071058d328e39091592a9d305602d8ee70dd61b6460a42c780b610840538d4f058e4d140778825193e47d491b4bf390361b543d5955b23f609542d2805b03ce022437585b922be4b046518cbb17c21b6488493df08422fcc63653df8dd62fcc6a851098b321bb416081c91aa231b4219862299771b5404485a500b6079c3d5881b2ab616e48fd825522be328c40f91592211328e02d92c1191634fc637866100fe020c017814519460afc2108009268a207c8ac9197095a046c65d911f80e2447a8afc5a50dd61c848fa9159104a465c072864d0b961b142ba8d6120b30b045f9481baab61b542d2805b1dce206c40f882523ea4b0482c85b922b2079c8cb8e250d8a31ba82cce2518d5206e02d8ee72ab6014c36a808904162f8440d85b92616353a60acbf31ab12f8632e93449037556c8fd82550b7e039432686730cda4d146ab46d58112082c04881b31a1a312c67d8be1182a457cab3839700a6556c2ce85b91a92205c65990590ee6206c64286d527bd416602d9058aacf02241058091189634ac019915f17c233ec9ef877323ea54aa9efc05b27be35242d781e72212552e3ea87292a554f7e37590d4a2bf30545f08089041602446258cfb00b634346a28ee70ee647d48af8d2b24bb00cca95515f99f6016c6868d451dce1dcc82cd1f5258238946334c1597c202241058091189633ec02d8d0d1a6e30546a28ee70cb21dcc91a91f5045a01fc019802f1a56326c15f8f78982b02241058d3717c233ec5f7820b01224164aad826b182a352282cc20b0122312c69b81b30ac216e46a488171966305402988570dab01c4016802f18ce1b5464d4c15989634dc695803310ad2fbe67d8d0d1e8e32125f0c089041602445eed549078e4a12575ce252616093a31ac65324690e360408159199909ae37586ce811302240488216811341640448091065e0cd413585cf0ba218d4a05838d10922bac375832f0672058c9ef4bbb8d823592575d15f15c20bdc575484997ba2fdc1798be08c6b4a14aa5426b8366163431a905901121bb4375955b04d615ba3b8c51f17dd09ae1358033079a1dc44248bbb182a17648c7c6c312bd3056a058d0497770b6c49fc6c1125d212619d83351a2a340c2d888490bb2509c13c8d5b04b621ac315893e9093176c4af82f91092359412d866f1ab524be8c7919684d71bac497826b1a6524be67b85b124ba1dcc3e9805d0d8234d41e1940b07a219ec6944635982a416404480910366312c2c6892f2ab6) (ReplayFast.packedGroup 6 0x15bc2db85b51a02358416d8b60859f095c658808519321e9c1678b7d010a2e0460a916a8f4f0214205840d193a2f3c62b42cf84ae32c464c87a70dd61ab412b8c9903aa021437686eb065e0ce40d98ca1059e4ce40ee8015008a012c2b78c3b07e2315c94a85b3193d1e9e042832f0672164c2cb943b193a32842058b7d17021aac5ab438d895a4de212bc38d0f4e095c46e8846889b11343d648dd84ae301245dc32f066a2372423c6df1a4d0e36657917d1a921bac2f28caf22fa352412b8d1d1a561e9c0ea80850dda1bac0d98af1009e0e342de8aeb0daa15bc8cd8cb32452312c0a888fd098a22ea1c6cd1d03aa021467d838d18960fac8f98b5f19650e36034803304d616e46a28847190a447c390838ca23f191c8ac880f232e32cc2568163223d2bc668e8d2b0d2a02141978339059e4adc64d47a78f4e45f44348d468f4f1e9c2bb85731a5a543c69a47a784ae32bc0ea808509da0cd43d38821103e209487e915923ea21a46918c351a622bc462883eb23e654c46694af18b4600cc9228af126224d441d284870a2a1fd61f984ff0fe9324602e802f02ae02023d3c5a30dd61e9c6485211aa623312648c1d52421095e657917d03aa305412b8d471ac2168caa38c91103e48462e5864d26ee358a648d1f91a0201a42d186eb22b20f0c25686cd0b72356498a8d1284af32bc8be82571a9234cc6488c53006635949bb86791a2a38167ba80089923075404284ed066a0fac8f9953119ad095e8be81d5010a4db412b8c9124ba326a648d3451a55095e8fc864d03aa168c12b8cf71c0a4f6c6484e0584ae47e467b8085246e05bc2c98e0519fa310467980331ee947e6375942c84af3054aa3864d03aa02148fc867324224e9498a826b1a5e154c12b9237193d4e960428d0904ae324c92ed2370aa609aa908c5a3242147e660a81d523f249729b6c6eb0d9e4ddc2de8d05182a07548be937723f24db492ec6d1095a465c3e690fd24b94db66958c9b268b02d43e0915904d616f4aa78cfaa6732de45b986ab16a94b5e02292c3857e05ac049c093022132be6579293a0b247e604282bf02de0c4a657ccaf22fa30146a54cafa5864a4c32685ad03aa02148f7881f104a45648fa91f90dba32bc8f98c45247f017491f52c3a2fa4ae67128d2aa5274ddc94951f3808a0fac8f95293a2fa352c35b91e1182a2eb292ecd631a6a095c6525237809e4ae2914c3eb02da02628f0cd4b0db2358a4d0c9a10c56264a8bec3e91c69453e45a8603113538d604281d513d9308e31c862d18452f7612d8b4c83ab0f1c0ea8bdd1c6a20548888cab23ed444688883d1079a34a2888cc490792311a71ac3c7250a38d2884c3d1193233e469d8d0b199600bc0a982b29957150c6554e35810a2f746588e3508f248e271ac1d517ba32c465591f681d716cc0754cb1810a13cc2738439179e10da655c67b0e092f7665581d517b932ae0ea83c7250a322e1e983cb188d2c261e783d31891075604281d51cf20114a3d8335222201ac276806d033601bc1e3809b19162c246584c8b866a0cec13b83cb1a1a321467d825902e245f263fc49b221131ce2248a1e976f196412d844717a12c2619a833b04ee33dc6408d091992096458441d583aa02141e3809a9633139c96b41d5a22201b4037808503aa0f2c5db82ed18fe31cc1978339163232c263fc32f067233dc58cc16d163131ce16c89e8976f0cbc19c817102da346458cd205059d0756888833500d613b4036819b00de021419d84f104ee07548a785b50b6612fc8f08bb71a2231f46798b1919592ede19a84ed03362edc6558cb718e609642298b4e976f2edc63d8c7f1c6a322a5dbd22919ea340c67f84b305ba09745db5229963234846ad8e35896638d28f0c4e715324e8a8a7c33509da066c6428cb3229e33328beccb319f64ce468e41d5866a0cec888806b00de09dc00e80850dda1bac0d9856f0b1a075468690792959444602283c7010a025a2efc6770bbd442669583c91a6d2d7616c837d16b9416619784e702fd075e042833b065e075c0ee8593049d389636e86d91a3230546984cbb9ab61b646ac4cb98db231420f4c1ad0d120b8c2a88e3d03d132260c38ccc95e301640a881a495df54c46664abf95e22bbc3058abe8123346469586df1a61022689293a50c1902160448091010a080462581fd188a1bac64486df0d5a3142644c085040202440448c4b03fa31142cb9554987316ec37684490c9609d461c469987ba4a12044c085040202440448bdd0d313016197833517e7150c46ec38b0e111a66042820101121bac34c859d0b5a1b3c6a44699810a08040fe80891a3a017434c85970b32351c69586db0066237234cc085040207f40448d1d00ba1a6469580332aae351c36d88dd9a921b5425693110faa1ca404084bd02a232ca34cc085040207f468e86eb2ab616f46028d4881130214044955b0b7a1a6436f86dd2abe358241bc6610caa344234cc0850112556c2de81fd2aa63492044c3d30b46017404281fd0d323464914808923dd1a6634c808503fa20dc43488dd02a232e436e8d6115d712f436a48dd87a601748be864d2816358a434c6eb0f4d20de34c8d31106e05140ab8151192e4444658483787a6168c4349311095a021436a954c8d3302140fe86990dbe346234cc08503fa0f4c02e8033240e)))) (q (q (ReplayFast.packedGroup 6 0x312c2d98279189e111c12d8bc30b9a2f42163c1d5058e206c6218c411672313a40dc5c10122556c2df883d010a075402e881b194601fc0168877179e2bc4687487798be2ce4635481b907a021467e8cff179e4a5462e42c78122556c2dc8877103633cc68182c70dba33d240dc09100ba556c2dc883d03aa23f446e8d150dba341c97a881a91bb075446e952a91fb17040488599010a00bc4238bcf0012327436e92371a3d2376048955b0b720214720822d03aa1c84392864722b21e247bd80ff232e0a4412a82f70d8a457c692484781221664042802d2ac648dc42348778122556c2dc80851cf2314c36e8c45058232e2423cc6718de1b74630483d812221140428e4109e6139c2fb8457018e10f234bc69707491ff62d2866110791ec62058b6e8f4f01b49aa46c786fa27aa34bd1832a5517e602d925f2a55165e37691a2888b1bb4334861a85b71bb419d83350c8203942dd8276859f16ec32542578dda524a0fbc9950cb2343a048c2571962075404286ed059e34a42fc8c9720c20b6c69585a32a8e02446318bcf1a5a196c2e5881f104645643c48d09088a48dc15f8553046608b4146825503ee111c3258d2e83ef3d848fe8cf700aa07da222ccc91a120cbc19a8d1907162d820ebc063089247f2048c0b305b6021416785f9192e418402781d7057e024216dc2cf04ae32c40ea80850dda06cc2c684450b2e34b416d861a8bf30b3c042832f09ce03e42fc8d2d179e060a2fcc2cf0bf2154c34b826b1a651a5e1678445257117e622282cf1a5617e47128d328bf30b3c2228d2b0ae6095c69486ed0dd606cc2fc856f0b7a16e467b93711a5d17e612b8445059e34ac2b985a303aa34a432d85cb103e32c404286eb121e21dc48085ff0e1e1a5c3568d30888b0b3c12b8cb103aa021437686eb036616342cb82db088a34cc2da856f121e2404301890a8b2f34a437686eb11fa15bc2d98d2f088e2dc2222c1b3010a075412b82cf0b1a0b6c99386c30d8224bc67b42db9a521bb437585cd1a6a15bc3378d2f088e2412167c2571962075404286ed0dd606cc167803d05b615ec222858d0b2e102c5b78b81120223fc1d2856f0f8216742d985b50b9a2dfc32885f91ab61ae43874597888a163416d82cf04ae32c40ea80850366555c37686eb1a7a23e42518847170e2424301856f0b9a2e12222c2db059e00f412b8cb103aa021422285970d8e168c39f8d3d09462e1c5be8603241d1cfe3e890eb0e7d1b1e69b8d470816128c5be444585b615ec167803d04ae32c40ea80850dda1bac0d984450f4e34dc2058b81120223fc1d28b7f0bf215bc3e086510b3a191c6a2870f232a16e467d8d490d8e3dea3d3c44505b6095c65880850f4e102c32d8b7e8f4f168c16d82cf04ae07543758d0b0cba1ec2222c2db0af60b3c01e825703aa1bac32684450b46172c9078821094643f43e887a6888b193416d857b0bee0b3c01e82571962075404286ed06761bac1978d3708162dbc48083a507e21f043e28045105e076c11692771a8a46541278bef1f0e33ea16dc2cf04ae32c40ea86ed0dd60b6c69c85930c3619342228d370b461ec690784a30f4f1ab469e42db859e095c65881d5010a21a43d887a70d3a15fc2518b7312121ff46a188dd05b51ff604286ed0dd606cc5e7859318ce15bc2e6861a8f4f02142068b7d094635443d38eab1a8d1ec612b8cb110d20b3c04285a30f6210340928b7d0cc2128c68947b1859e095c65888690b460754042869d016a128c36c87c116fa483c8ac864d0cc211743fe8f6123f233ca39fc5a30cb647ba34ec0851aa22f3c63642db83aa02143d88bcf189a017401992f924890b3e04282cf20c2095c65881d505b634f439f869d18ca2d441f888f896a302148308d3d16a22dac69c4b518b1a1bb4222861a8d3b021483082571a7a15fc65881d50dda0cec375833503662f3c69c8d0b0d3a163454c88f916da243c2b785b70b6633e413c8d3b04b62d425b6c6ed0dd63504a0585cd0ade1a8c48448f996e61a8c5bc469d9a6e0fc42d1865d16e623e45bc8b6f0b961a742ff90748e7f0b6c16782570e7e342a5b5c413108f2e043518b7c8e7f013c04292c304ae32c4423808520c2075427683350e7e34dc1f7913d2a62332a39fcd1b1a720cbc19a85a30e7e197441187890716332c5b0c37d16da2dac305829096af00e46044847810a418469e86ed0b26186c91b8d1b088a1b7c69b44458cea350216dc085059e095c65886ed05b6102c20684450b1a211c46e8bcf0c3619d463848dd8b1a075404286ed0dd606cc68788dd0ade16dc2d98cfd15e32ce46a748dd87de23f2423c0850b1a41840ea86ed0dd606cc3d88bcf1aa231342bf805d006601fc39190fd074e4c7c6a785b30ade1a8c48747b18b1a07543768c3718d200cc30d8669263e31aa222c40d0816021483084450f6202148308bcf1a3e4d6c6a147b198c231b436f8c66888b0214830825703aa48dc15f85931aa2111499c42db859e095c65881d5010a2dbc5be82db1532111696b83f085b7095c658808517021a8c167808504ae32c45c0850103aa41843768c3505b6351c2d184451aa22f3c2c9861b18da193409244458aee168c32d85cb1042207c87e91590fa254d4000844508860f0c24387b121611e9e6ac844716f50b6e691808512021bb437581b30b1a) (q (ReplayFast.packedGroup 6 0x1e9449488b509fa246437a4929a84e19ac3d2885b20fa189c28886ff06c2225248cc3450696246248fc95312f5243e8238901923e26a44948607131d23be4778901180e243a4b3c6c312cd3896042824a9c2b0e5c81083cb207d2ebe5d787f69bab322caa44d59a10a1bba6a4c08506760cbc1254cbb99762252691c34525cd34864588463113d347e43f819f10f533d66ea83cb07a6371a664c399072e19c433494de9977068443f4cb1a26e0e02657c45b0a61328e3bf880891c3143c28988e082b703ec0ad4ca19c2a43a264fc509216532762ac856b0d5932663618008992f149409894f698df08342f04c0987320e5c30c8c0898cb117495e42a386c20d0481482a28fe30d143f84c5d869242ec6aa49538d46254a61ac34527f5255622d8c0691b3236485949538d4a254a46cc339065e021461a8c5d12aa021467883971a6a23646524955810a33c419a839702da058c0b791f71a4e33641539531098a255262ec2d302de0b3261acc350ac215ac35186cf1aca1b0c4b54c35872e34d42bf8c3518ba0f1c61d4c5d872e34d40428cf1007e3d2c0ea499b8ac215ac4cd8c578d9a2eea4aac5610ad61b345dd895498770e5c00e8015012a47da61ac08519e2009c00a82a1055604446524c1587320e6c6b184f498131424063843e97df20245eed0851aa92e1637e8ab7a25614b24c5c6c1156e3eda492d06d0c39247e48f898b0c16249248fc6030c0a247a5c1c64d0bb52e061b791708a9f111c2f4854e932308dc9b34985846e55124c1c37323cd153e2d4854e92e7114c44f48c3918625cc0ce88e692f7267c354895a91b3128c15589528a7722c445a8605110d0246283853b13222e0446c85610ab2009c00e80150ad60e5c5b584c709820ce419780910d5a1b343838cd702fe0444166830524ce49044b38cc305c6329a46cc5410ace15844c1850711b219044bd862b1e4d23662a0898307320e6c46c898509e92e062a08399073633647958b810a0e13d446cc52311b12e0666c85670ac2009c00e83990ad60e6c26384c10a0e13d436685231e86190409d8f3d1d46111c9a649918a0e14ec5c08f2b132215042b08559004e00741cc856b073613d4290852311b2131c36686ad02763d0c7a08ea309661a8c4cd48d992f6236422484470fb92e064c88b6a932b141496949918a7615042ac856b072e02446648cd91982332c4ca8cd1088e26443568b7f8d46334a4cac03f0cde19ac666873f199d14ee2a0853b112d26164bd85670ac22dfa29dc5670ac211d423d899513162614283853b16ff19043158cd0932b11d42b3855908f6186c5bf83970c16180c492899506ae141c29d833b0122092a29dc47b0ace1584320801d07320e6c011853b09ea3cf4291845301be38ca5bfcf39199e14ea2a0cb830a820f2c1e48b81199915065b58b7e8a770e641cd853b0a8213d25bfcb7f16dd2e0e1cb8cc916d63c825c0cb81078e0f345c28f2b170636725e8c649252d2e0e2ac85611e1617842ed9303041a081c3388f391de63bfc79e857b17052e165c083cd078e15842ac85e10bb63abc33d86751e4e365c7818f25041a081c2bd80871df22e0e01f8069263a54fa5c0c3c70ac215641cb8f211e2e19ec2ed454f80d2096c2a78ee696ff0e5c1e48f2096fb06bc0d8873096f7210c3314b6f96c2332c5b58f2a96db0dcc0cb4b6b8a7e14e485949938a1e14344c94b618a8614dc29e8cd921651086223842096af128c1d447638afa1d8a5a8c5530aba187a578c7490a9a183a485c06f0769237602c88dc920b191c8ac925303cd23fe02e8031230923f62bc85ca91bb00c40a8808090ef0a84357486986a2179a423c34b0c0a13f437a483d881a4cba40dc57b16ad1a7611c86348b031604153837d25ee070234cc57d2a7d10861e4921728610e9e2bc8440858f17b48d5861a83ab00fc1d3408581221a64163808503aa34da163c09104af0f8c94241d5a526021468d88692ac1027e13c8bdc810b021404883e51c69021616380912ab6095c2de86ed072e1bac2cc91950b6e027c34e80851ab61b7469040858d3a20dc22b809103aa02142238421263e2e0c8309563276e19fa34ec83d010a350c6a28bcf252a319a04fc0850122166491b8e7905820b1c37683970dd6095c8ca955b0b6e1a7441e80851a86351464d8ccd179e054c04f8c668d3b0b1c048955b04ae16f437683970dd616648ca8cbb0843017441e9295232615d434e42c78dda02441cb86eb0b32095c8ca955b0b6e20f40428e41189a312c6278837088e2a0430c884484af0244aad8599058e095c62184210cb2312c2d98c4e84af0b1c326883d0122556c0ea808504ae198432c881b1a8a353c43b8cfe90370244aad859d03aa02142d98d4319f62f3c633802d231217e212bc05d058e193441e80912ab602140ea8d0f19e62f3c12b8c5f07fe00b440d8d0d106e01fc39086472a52039240dccf30c9a16cc68884471a2e4a3c237c5290e090b1e048955b03aa0b1c40d8d0d19e616cc68884471ec21f3c3f288fd08dd206e0ea80912ab60b1c40d883d010a23742d985b91a8633ec6a48bcf108e215a46ec05d0122556c2ce81d511ba33ec67f844707821f3c3f2932511fb0ffc1f1881491bb20f4048955b010a075459c8d4f1a8a21de5e785b510ee356c016885690370cec19a8c431882) (ReplayFast.packedGroup 6 0x2f1c35986cd071e148c4b390b3123e35821c7c8a5072e005426188a90a82147c2b38397071e102400a8bc70d821cb41dc89508a830e5c00a8bc70986159c47288e71992233a226c6c10e590e5e456856706c2029465d8015192e22a44528fb710da421421788b4871f131c00a43238a2e121c27c852d100e41f437e86f906461132013c02711b1005631788ad002a02465b085410ac215ac44b889f09821b3445486c1071e02445b540158c5e22b428380a5003a005444a887b033a21fc29190b3116a0cbc0bf80f9111602541cb88969117029444a83610982229444188a8872f0e5c2a18c3a91071a8c28087e88c5f029444a862f2a3a22d2317c0a52a09159e05288948ab30d0417d8380872f0e5c8884091804e02445b78cd1088e266229dc6a30fd1076e29185070a89039e0658890814b18bc441853b0ace156430d80a5111622c48a781db01ce009c316848320810296052834f1231220e83680a48c5f14ec45880a501ce22b4013801d0046348444f80df2202222c441862f1cb2120c28480c721e524667818eac922f0daca9949099ca252a47f548f786de437a464c8c91c9d23be8318fbf04b63fb2464cf9b04ca3fa2448cefb1de914ee07388ad03b614440528c09130e22440efcab724f5076e05280e7115a41b473c40a581ce22b429d94f306a2076c0528457002a008c268847701924f1c94884e103be46f447741df81ce22b405284570a2214b4404908503b621ec68f88c92a4222420edc1db272a077c05280e7115a264c22b88f71212243e93d8887a2560e520edc0150ab2077c0ed80a508ae039c4568c9d121e247c45a84fd110e4f9443287ef25d623942888394921f0c1c76a41dfa26a029407385610ab200540118917019230a40ef890f0905245e89a80a50ac2156400a8ce303be14ec487c30b013a19eca17453b81ce22b429d890e87330dac8d740a581ce22b40528399072e537c2fb890f916a22946f5889091b32364480cf2708a638b246cc027088e112471748d7a1fa4a7238bc7170de9187e22f889e814b039c45688d929fa23642b085590c3e17841cb890111ae406430f88d90ac215ac052820f1bae1b3c1e6918f001102961cb890111ae406430f88d9014a081c6eb83cd06a23c941c583710811029648088d7072e406405280870b06009c8208fab00d2243c7e9825b1dce1db488a91b31c2247c472b827b2661243e10880a5804e240446b9041072e406430f88d90ab200540ef820b040202947e9834d1f56375c12d83cd233e24d246bc5670ab2188a30fc5670ab2243c46b861e921f240446c8027072e410480c90370796235c9998fd29203039c456898712021444296880720fa127c48b490181ce22b44c389010a2214b4403907d093e2582480c60b01ce22b44c385110a5a201c83e927b12d5236648088d901ce1c142b385590c3e243a480c0e7115a23641cb890107e21764477490187de235a477c51111dd23660738e791159235e01385670ab2188c33f41f7810a021c11b8d0a81cf009c2b3855901ce1c0c29f85390a86235c30e8995120242cc6a78d39088e07da46bc34f01ce14e429f87030ace156446b906d0c35235e85988c386763892073c50701cd0e3e013904f088e4192073c5670ab2039c1c78683924a186a1c7c35102fe087c2ac80150ad6008c1c780e71162007401180e127321a0c44f88c31107220c44548c3804e399a441c0d110fd1a0e316862b12710e3e1b78e1d071e03249318c151329039e48c90b30a4614dc2908869004e158400e856b0d06027416a86cd2216259c00e802301ce009c4418fe91f763994824825918e5220e00e802301ce25cc7278e5b1ada531472440278ace1584a138883115a009c3818bf49183433c9644027910622b428380272166230464e88d89183220c4568507065e0604042833b284e005401186730cd6092c4ca80c8804f252c43d8883115a252c29c85230a42009c00e813b118622d42b0856b0d9a23044a980909183235c46081190d823b824a9c883115a148c0ce887e9187220c45685230a4222d44a588c30121252e44188ad09862f1c4a58977133e2694664895a9297254c44188ad178e131c261896d12fa252c4bf8cc98d82145c3964953910622b45e386b30a0e33244a98c158a6e236646c8c149993220c4568507284e0e5c3378b6b065e37544d4c16d02fd254e44188ad178e1acc1cb895320660f248264919866a0cbc1c8489b9b4642ba441c9190c4e3bcc44185111136225427d89a891073be466483512196220a77cc5670ac2192ca138ef906e22464013801500460d443d290e70cd63c0c06493c7252213842738199022209bc15d4f0386e2156401380150ad63524111824b067a4ec4a1b81dc9df33bcc48c86271a3e261c889836d06ce234a779c9191cf3226c22d889e9c6b0cc483c4e1589c212fa664c5670ac2192a5fac8690c95246648c83ff284e19342b3856107320e5c664850917ea537c21c866b204240fc70a85a30aee263c0438bcf243600cc6ef81ff0c963ec412a954097eb509c48c86270ace1584339864b10d222d444f889509fa143c4d4c361156e1bfa4c7c577007e486a48cc399072e115ca6f8919284e18642fb88b5131e21b484284fd0dea0d2c443498f8c4e423443f497b869624a65fa908c9233509c2fb86190cd6))) (q (ReplayFast.packedGroup 6 0x139c279843722220cbc27383b523e2060a2cbc23918b5153e0428d0b19ba34446878d091a2634540d5803f0bd2102c2d386890ff6445ca188b5707ae324c4858c4283eb050c2db8205013e178c19d866f066a09f40fa425189ce13cc21b825119f2340c67e8cf7046e102c3618b9684a3153c128806505c600246ad82370c69094665b82511969153e5a58b4504b609aa15ac4e709e610dc0428cf31a16343c66e8d111a2a34246568d13035a16ac2f4840b007e0b8c3448c0d0ff61a8ca924143813e021419d832f066a078c65582b50bc61934337867504f2092c2a781270b2e10842d68cf71a5e050c12d8b4e8b5b187c2d68cf919fa0f2422382371745187e69d826b07922d1a2d6c06904b648d45a68237079234e2210ccf31a16343c68884211a11165e0b88085065e0ce42a5920505a60c4a093c08506760cbc125833504f23374675808719b633a467785a9088e06b412d85e917162f4c31d86b90c12049a2a7c08506760cbc125833504f2153c2cb8b4d16e216b45a342b5802a32ac04286ed06761bac1978335041e0ad4326866f0cea173c2ea8279049615bc2a7859712f2246c49985ad8c7209ac6884597a222152c884454f989231046218c4f0a9e313215ac20f1956078c19d83350b2e09e415a91110a9644246248c4118862edc62742b586760cd413c8085056a33ac6278cff1ab634ec0188856856b308c90c8bc284d7021467582371a9d094612d82371681050e69484471a5d027e04f81431a96187c12885b523f234142d8826b0d75094604f81431a96187c27684f11aca16b412886ad097e341413586b300d249cc15a85b318aa35741e88d41260e3ac468b8d570d3a31c2135c069013e050c6a5861f010a33c41078c5523ee345c01883d10b16152c6a081f9194a31c411a826b0ec2191c0f28ee704aa4cdc6ae426b810a33c43759375037e21dc6b142519aca050c6a5861f04d632fc1288205041e341462a8b91106a3292128c2511aca1b0c5b246bba4e61ace16a91f684d7187c0b484cc84a3050c6a584ad17761bac2da86cc813f0944256809f1a0a1b545dd409f8286352c128809f1aba16cc25686eb18ad027e135862703c20cec19a809f1a2d09ae00a862703c2050c6a586ed06761bac19a8d1704f2096c43589330c5650445e442518286352c30f826b04a235742d486b30faa38f43568d0500d23b9c68b46ad89da13c435646b3a32e0f0c6828067104e32fa128c01504d6050c6a5861f010a33c437686eb09da13c42d9825111f62de48f6856f1ac615c42c58d350c5e1f348cb8d050d5b209c8fc84be8c5f00fc87e911503aa1aac0e24251810a0944678426b8286352c30f808519e22dd4128c205041e341462a91970062552a0a1c5c10dd6050c8fc825118aa09ac1e583cf1a6a35049848d171aae197486a808519e2345c6ab823706760cbc1258d05066a357413c867d04b62e32135c14323f234140428cf10af209ac2dc8d5d262a345a128c1430b460214678803107a609ac2a985b91aba0944913931084a3021467886ed0f9a1f4c88a8825101a23f4116864d0c9e18746ab4143828631546b282511a0a0f4c0428cf10062168c2bc862f127e1b14356931122b64552356c22d0b8247841e9808519e200c42d1857903561b1435e93110f9a1f4c88a9269104a071430088fd0542355c3268e9a8c5f1b0c60542eb8d862e52128cd17002a0f4c2d1808519e21704375825111fa478432b865d1aba0bac6ab425187a60214678805d0062481a0a1cd650c3e05c435981430406026a0a1cd0500d201b430f81710b46021467885790dda0cec1978d170e5a1aec6ae86ad1a6a18bc6a0940d18e20924128932f028619b41ff876116a24672356c5c10d591cb62e083cb0d5a34d2359cd65010a33c419d832f09da13c465f84bf09661acc682881705c60f2c1e78d351a824c2468b824b1aae08dc5cd46b38c3e080c0378b7501320f2c0238d348d5b48148f0462f810a33c427683350cc220f46388c7726fe336230fcd270c3e078c6b286db0ad6358a30fcd271a961b7c5d694491ac515ae37585890d5910fe021806d02be0252128cd351aae0214678833b09e60cbc2738c7104a210fc11d94d08acf1ac466984991c362fc22b0c0f3216a1506194817e8737141c90a8196872f0054127824b014e44121c7c235267d02960528e9d1b26052473940a59cde35ec0a38d88812337041e78dbe804f008c55782fd1559008e17f830116a5000e94c800322f10076085920c802b008c052856706c20244456838f0d860054089875109f2259200ac015004600741cd86b7004e3854852401d803a1b0c4af83971289149e3d0907f1e910e5e04888ad0ace0e3c1a0861f2a2d02962b38361012222b41cb838f11ca13e42b59382804f259c011c091115a159c1b0838f29e64e0a00ec0a5072e0e3c00e802301be009c44f40a5814a0244456839711c20e3c00a845708ee18bc298880720fa13142b088a8814b15043178091115a13e4052870b072e0054262899b0a4e327a317c091130e22b22b5c3970d86234a2b0c567012222b41cb88e1255d15062b38361012222b41c78015098a4e34896880720fa02444568567072e238495789a0872f00540488c97014a0e3c2b0856b0d9a1c244b38f42812302441c7c0150ac215ac1cb84c30a0e) (q (ReplayFast.packedGroup 6 0x189c065843903ee08dc6a18cfd0af21984aa044398fba2c420eac14302d609ac1da8597012e011c0c181d50b5a12647a38cfb0cc2018c224873c83ab102427984e7087210f40ea8ba1199e332c2078c588b5b10246428c7b1906321c2bc8661046e01a43438b110a4e2e8a2cbc09704d60cec276833500de01b40359531033609dc8508c74893334dc69c8cf90af21974a9e4097828605ac135818306760cd404b806f00d6126413b859704b227f463981f68b2f165c6424097828605ac13580970406011c042936a8b2f0f3c641449999f60f3c67c4097808e025a21cc4ed066a187a1dac047030602146738085010e0f3c67485730882207c8ac81d718f201ac1da81d5014e550c5598cda876b01ac0428ce9010e13cc273891b0d3e10f462d840f174109ae0b581830286027c042826b08721264043914319ce33a461f83db174a15cc2208b470cfe207c10a915903ae0ed463c4499810a12645848579168e08542cb8821103e44548ac880d000200c4624919323fa30e46274597874e34e432e849b8b4623f224ccd371a86312c2be83d111fd10e613581830dda16448c0861d0c4619ac21c8d371896319c94a8d448873005421c864d010a1bac584891b168e2e8c97782150b3a07b447e8b89104218e488a92cf18d510e6042849884d7060c04286ed04d616448c0861d0c9a19ac21c8499810e30fc62d929519d510e611a8c6724c230da135c08503ee0b6c1358ce90a9e350a135c01505b607540268085046e197c67383db0ae611042d1805d1eea207c41291930e7a00bc8fa826b0892323c0418c79014e0ed410a8cdb11f624140d48ca8876b1bb42dd82750c950b6e0428c3f046e31320fbc1f71a71075604281d50b2e33a20eac237046a31a20c1c08506760cbc1249181118505ae0a1808502d6339c69b8d2b0b06060c11681d518960f5c47f41d586760cbc0428249045a339c2c1803f0d3a33ec8aa876122b20f248348f871909060e0a1816b1a5634dc1e4814302d634ac69b8183013e1bb40ea864d0cb2187486c8d4483ab0cd42768ccd26fe0214673883d18ce00fc1da8d4503aa0b6c1ff88d70fc50ed63358a6a85b707541ff932483ab47c498f8c4a82d7060c04f80850dda05ac0438d29007e160c0ea8d3b0b3e195c16d849b0e4e263c41083ff222a188c0e2858f093234f216dc657010a021c694803f06760cbc1168249101a1d9488a878910421c9c1ec8c490d3a33e412d828c83ab34a404280870dda19ac0ea8c4907b20ed41168621292a21541ff82551a7a4a743e0864723f60b6a1dac3d90cd60214043803f0dda43c440683ff0ec20b1c30d864704aa163c8fd8d3d05b71b642d641d583aa1bb416d855b21ca186c11683ff093643c20eac085067613cc19784e7087105ae0c1809f010a0cec279832f09ce19840b583d5076a0754335898105b610e621c932285b718bc16d869f802a010419c84f1014e473404a462f80d60b6a0eac3d503aa1acc02084ed066a18bc66841d583aa167c1ea8661010a049462d8041010a13b419a8cc10c5f4dfc899953083ab167c1ea85770cc21bb42768335107a263c47e83ff1042207c88a9367045a188c2c786bb18ee4dfc669803f222a071487e81d5035618bc34f8c250c621c3a35dc577007e44540e290fd03aa1aa463646b3810a33ac41e8c6a8d5b1acc62743b5813e050c0c1816b07aa198437683b50d5a1acc8b28c4e8d67021461f803f0aee1bb42cf8727131e20841ff90fd222a07549b381c5045a188c2c786a918a11ab604f818302d60f5433080850066153c356866b263e33aa356c3d514d50ed63308085042a0ed466d926118810ed61ea85770cc2021419d833516ee19ac13c8b4d04b633ac627803f0ff905ae330808519c215e41da823518c61ab467b816b188e0f6c01887fc82d733dc0428ce10af20cbc2738041093654f4640806b012a05ac0bf46ad810a33841da823518c61ab434e8c468d5b0214670854f8cc249821dac08519c219841da9261188d0ed619d832f010a0ed41248ce10af219842a78d2f0d3a4dc467b469d8082550a2a7c33b065e021412480410cd60394aa1854e8c3f0254a5991b68a9f33dc0428ce10af2095424d9540876b19841da8c4709360cec19a8ba5168e19ac1018d2f19ee09e412d8b88876b021467083db00622e94406866b222a34bc410859f11f9060e0a18085067613cc19784e7049610dc0c18d2919c234ac6968661035615f411b854f174e2e845a385ff081e318c1da8215188e47e40188d33101a168435c9304876b080c1da454f893634aa1dad1f119ee54f464041838286060c27384f3086e021419d832f0496153c1da85a10b4a126c2d6840b174208dc67791f919b516b669f91f919f1153e042833b065e092c0a18ce71a6e08dc20583c917410ed627384f3086e0f2c04281f5010e102c53041f58cba15ec01f823725e1060e0428d3919d2350c330803f0b060f540c181f523de208488a9373038907d62d085a5001247e467e4183802a350c04286ed0dd6166c6a881830b3a16942b781b519f9060e0428ce90b0600fc8f7882121fa44540ea86a90389050e00a809f010a1bb419d86eb065e13b419a8143036a16dc102882723f215bc2f1932d23da15c42c5866f0cf6092c0fa854f030654c46678085198208dc5a3418380e6) (ReplayFast.packedGroup 6 0x5a621c82eb087205ac04b81270b82021419784ed066a0ce4037816902da059c1659531059e33046638c8d03aa0a948dc842082d301bc21c816b012e049c2e084ed066a05a4a9882cf281a07560ea8cc4877f019c8c942cf82d60b3a0b4c2cf15d605a458c8041226505a60b484ed066a4dfc92d8cd10cae0efc04288fd09e50efe276833526fe207c8ac83bf18e913ce66f86dd19dd10e60b5809f012e049c197833509e62fcc2e08c7f2816011c21c82cf8dda0b3a279c1271612027c2a18097117505ae04f8097024e0cbc19a816b09e62fcc58444f382d60bae09385c1012e021410c8b79013e502c326832f066a0e2c3848b6905d62ac41808cdf24c23112175c36109862dcc5ba9479085d05ae04f8097024e021419784ed066a0ce40378c0502d60e2c95582cb05d6059ca98856685d701bc042833b0dd60cbc04d809503da010436788490492337c6928d0718c208d4175416b8b8231fc023940b02d609d421cd11b0cfd05ae21c83350b8231fc902816b28161934042833b04fa19ac1e78d1b010e34f40fb858088730f3c665442189da0cd49bf8be919a2114c63a42b5890e0aa628092b28517011c1d841698b42167c6ad415f81de057c021876a824f05a404b809f010a1bb419d84f30dd60cbc2738127056a51cc655940b0cea092c2b582a9084210e4145854b086e165c0438d1b054e34f22cbc5970b5a0f5c68c82a71a6116b65bc8b470d4a08dc6a84597810a338467483d70f6110e6042833b065e092c5aa8b4307a207da154c2a9188610e4685456b802a535ca08443987a22d52210c085188a30fc16d932918a10ad6042832f06720ad2093c169012e02141978339024e0ad62b582cc824f005404f809702d210e419a832f07161bb427986eb09ce049c0368cab0e0e19d40f184370b2e10842b785d505691086273832f00da173c15ac74702fd049e09381e38b16011c9504127813e0cd404b832f07161c1c21c81e30b6a16dc09341e3813e025c21c8335065e0e2c38380150dd61bb4655867509ce13cc21b85970ade17540f19405024d094617a870c824f005419d83350cde09e433a8cab09ce13cc21b8085065e092c32686eb28e61bb42cb82b50ade173c093825108410ad63378cab06760cd413c8085065e19d4125864d0ae2175415a8251024d165e042833b065e092c4a4894d1226253c22c81f688730cd4197838b010a0cec27986eb09ce0a84a39828b0a9632ac3838675049610dca85801505420a2c0b680430dda1bac04c85cf0baa15bc0128110855302146838cdd054e344a145c0850516337c67682a9191d0a2e8b682a7055632520c1c587030509de03782070e8d060e33a861c82d3025c04f905902d202140c1821302da010c0378094830705a40428ce71a3a13b419a81831a5609dc21c8b55054a0a2c64d4439830634ac13b8169010a0cbc276833506720b2c145d15715dd060e0428d1d065e0ce4145950d03050a2e0428ce7054e0a946a392ad193509de1978335073a2fcc63f4169810a339c68e832f067208640b482cd1a8e0a9c5aa8dd5030734340428ce703062d0c11b8235051505a604282191a3a3434197833502d233341c5837d16d105a621c8dd4828748748c192c0812f027c0a1809702d2165c6258d0d04ee05c4035808519ce026ca0680950406319c007804719f608d469585b100d2217a13bc597189605c46868c850b2e312c0428ce706760cbc19a809b040633ec13b82590b5a01b4a068c6704924caa2d6cc8509da0cd4659819b191227322cbcd0d010a339c01893770a86193433c87091a860dd411b857d2a710a2e63391811a8505a60a1808502d20a2c03c821507a627b224cc05b2a5910f621591b48517027c04b849902d2165c9bb85430c9a19e43848375087a310462782db0515165e339937682d312648fc859702d2314c2d691f918a6021461f84ed066a30f49bf80bb189e195c9628c370c3e1ab48c08c468c3f021419d832f04960b6c175416987a60cd40b484090c3e18bc8f38a668c5f027c04b854309a1187e0b4832f09ce0cd4276953100ea12b4920817e82d3027c04b91f90c3e12b466b84b30a86329c0b484ce8c3f027c04b91f9010a4ddc6608cd70c9a168447e9213262116b664584391971165e101922c8933025c24c809e82cb059404d449984d6126462193770c9a498224cc543087b05c426843b5a81a0602135c08519b9025e0428097093209ac2bc8cdc84d7165c04f809704d6050c1da843d093233cc2d6882523ea016c042952d19b916b62d295650b95165e2cb80971885165e24c843d013e050c04b826b076a165c0428cf31a1633746888c7d106e15e413280610d0d165e19a84ed242201ac0b2809519e6342c6888047008234249a58c5e8933050c04b8d0c887b025c0a1816a88731bac91543b582d634340428cdd19e6169468586eb076a3dec4978647095a207c57188fd1a2a196c36c8d0f1072344a1dac6eb21aa1b0c68a426b812e050c13584ed066a331405d816b26fd09ae0a1809702d634346858d11088e2dc40428cdd0af2080c8c9805d188505ae68683cf1a15025e0b5809723022c620eac0851982334466692c518b1025e0b5826b008e165c0ea9543012d075602384ed066a52cc04a4097812e050c0b5826b076a060c19d83350812075412a827904ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22142b48563036a06dc00d81b304a623dc456834f170235241248641234e19ac3d24253912622141668253060221e2129c5690ac6156c0da81b70ada06e40d9835729ea0924063861b0f7209e4129866b19b11ee61ab94f5036e06cc12480c70bee0dcc3dc886b068a23149a089688f7322dc47488db11a230d42818f710f710b364428357059a0d141a0890d12b2237e18494c8859b06dc0d983570492031ca7a85690ab6186c0db81b306ae092406394f5059a21ac454c2ed299223c2435c1b511850b362fb82cd06c221ac1c084d30a361ee48429483132d21ae12a81b5036e0d841c087b70f7241f484286ff0c4e09e41b9887b11b60dde2819482859b17dc12a82ed06ee237c454886d210a0b34486887b10d5237e28d88df06e621ac48148a9836a06dc37f862704f20dcc17b88d0859b06e40d986f129061a5428182cd1151230e46192f284c31b0c130491b806e45148aa491181ce244248cce2f04b6389a48ac5830d2d22fe184895d268222fa489c2ef0526529a456c36f115924467138e2f04b638a23acc6a90eb105860b08894921325741b18930920f21f447fc8ab0342224a47dc307299123d694f87b691e706d4009801b036611ec04a8671042923c617e82f7128523be0db81b919a20cf204fc449013d23b640b93b891871edc840907d1185217e87d94ce8dab217c36a8dfa91cf21e40d188aa91c70a4ca4648c98a2644fa463c5130d3d230e9a4945921191a7634e88e29173258c85e896884cb099412e8f9690ef144437f479d8ac6156c0da8013003606cc04a85db042907de4618fe28273224c4428287115d03762b681f70ac61b3c3ce80dd06de0dc41ac81b50036009443b8305060e04e446488c70a3e23c445c86c3022e3adc12c825b25b9232646388b90d86045c75e4877836607dc19494c701b91e7606e81f7065206e40d988f5060a504a321c6691ead037632188f501ba07dc321836f06e223c446388ed11e605d428f834b10ed190e44788a503ee0dbc2b1855b0ada1b3c357864312560bcc36190110712419a321c55b0ada190c35788a503ee15b42b186cf036a1b0c83388ef071219bca43464381ba22940fb836f0ad2158c2ad856d0c861b3c35785690ab618743ce8911127a181464c479d836a1d6636188ee85cb13f49f240dd83ee0dc4474888f0ada07dc2b186cf02ea147c473836f003600841b880dd06b20dd40da888d110a1b0c1798293293a21b43ce90950e020b9c1728627023e1d6446448e783ee0dbc44448e18c72034496f48d38c4e242412e825b1c9522a6352894c90ef087497241f78ab615b442c832f11a61abc43b81f707221c1432688a5012e0f1c2b481b5036633b46808d13046a08dc6368d5129b2060c1ff84331a8e34c42d2898e83ef2164197839110ee234c2ad856d10b21abc2b487030c3a23844548543134e07dc32f88e5914a344a470c55b0ada1abc4528d509153156c2b686af036618144548ced046e344a43bc8d30ab615b442c86af0ad221dc6898d6311c21c0c30e89231aa2197c2a18d3c91c3234c4938913124213f428890e910b641f424f891491a741ec46948d98d8625a2469c8d310b1235e182948691a70cbca6482ed11a5233e46789271246180c48e48d3921a241c47688f5069650f2467c8cf134e181c4c648cf8c1618144c448c3918608ec11c8f589187382411b8e0c91773fbc11b8f92916b0f5490d48b19eca3f1c11a8e0e915b06dc0dc834f067922a64ab86a5134d229645986a51119227e0aa8d7090bb1e84837885c912f0cbc0bf48958a46006c010923b032e0dcc070489186ae0322445c5690ab641b41ab861b29e921fe1ad835d125921ee474837312811b5611b8dfc870b1b541c2487792261a94493486b836a06dca43866904f1217e11d82391dc921661a890c688ab117422a48558d86292a424d537140e28443018a12906f276422d89d6902f09f4a2b85ac8ff7021419d88c3049219ac2c047e382460bcc36283652139062e9a1818a8fbb0dcc8e347d5956e1e823d8c37300291cf6140885c883313fc1cf84188e5b1aa43f447179aaa43ec1ca46bd86a2141c0ec86bd02fd1c3606094a502f51be6286869e8dab44dc29744438886111c3c7886d0df11af694086b327311aee1b78580802b148c8e38015032d0916a898f4882870f5c0a142438486091419e410180e6040234bc03307ae1a5a05cc23901711ace053804900291ab60cc832903010b5e3d5919100bd0a5e07682d7052e1d2c094469f89f214ba34ec3450eba429c61a45df8b0e177a343c5b90f8245648ce856510b106a62f780ab07f9020e1e88082802b00540d44673802a53ea317c015279d187e00a93dc84db00541364613802a4f2a2d6c01527a9094e00a82528b4300549eb4597802a428a2c0c015178915be00a930e8ad700548284567802a184a279c015273913b600a93a6859300541644439802a4bba210c01523490bae00a9194859f00542b74029802a00a20f3c3d7286105a610594cc824f169402d8031024e079c0b482f9010105a62bc8e3f0e45049e02d857900621db43b9911523ea071417f8080813f0f3c8e781d6812f027c04b812702d2301458485c118fe4814375924721921b3a0eac4fd0a224e0c297831929c905ae27e85110e2d05a60b481270b82025c042821313d9) (ReplayFast.packedGroup 6 0xf4453141e59c623c2479d825d04f6287a0f1c3d126c101ee03d80731dfa057c12b8ef080f7162c73a807b1de2422477e83e31e12078c106820b1b363c4c017816505663cec7578f4283c701ec778805307c6205478490891dfa01a47b6947b045a079479d81e31e524c3431a800883cb16cc93941e39e123bf479d81e321be0dcc2f18619234e3e020f1c25b088e2d3a0dfc235007649fc6cd805d26020814789816523bd01ee73a815f1dfa3c2401d858b07c649fc6cd9301040a3c4c0b282a5075e4a841ff804d1bfe08d40df87650ece1cdc8fa807a83774edc004416582ae152c73a415f806e3c220a0d205023b1b7c79f403780d2047401b815f1b360f441e68f291e3e3ac46ff823502823cec31a93170011057e01b83c7023a16c4034815f1e3e00fc2c183c91e520b5478981650eda44548d9869926ce4a5c6ff8009045a3cfc33b842d16a2426a0b2c1e50e9242b412a8e311d4201ac8e2919882bf00dc1e381e3023900de08e81bb07ce366c01b8f2907da057c78f93091d62002412686d51409057e08e83e71b3600dc79483ed0b3e057c789820f02c90f9e08e85b100d200c42038f2907ce37fc0bc85f90afa11ac12a80090f523cea203c031023a16c40348b391e7612642d987230e424454323869903ca49bc00443e7806204747588f1f0b060f9c3b087c10d32455494e8009045a0ffc1d143e78b6201a43238ee703ca3cec12a9336823b01a479885790c1a0f9c6cd80310ffa05e408e8f2887cf3cc42bc860d262a16c466a80371e520f9c9678f630ec21d9c32e864722b2445c00487ab1ec2465c98485151e3e4cbc9bd8411080e1154243871a8c1b3cc42d881bb03c20f1c1e983cf0796366c7948f1f07ce011c9b592cf00d61d8471886470e910f9e7988dff023a0f1c1e58f851e3d04766ff85790b6201a466a83e71b3600c4306864726ba47ec7188255014e03840388ea1120a0474040460d80621c8403f43e78af216c41c687610f82207c2e5864d0cba00249848f1f007e4d9c9bd81c5045a1aa48868f3e871b191c7c387ab1c6100de2d88f471c6200dc798857908820e3440f8f871bfd00de7a38e3100d600dc6ff80411f0e1d843e08f8f1e3e0f9c8c08e390012083c2be8699046e3c4c01d81c11cea0a9c9568f3e806f2ce479d85b100d206ec059883d046a3c7c1f3860d006e1d8432381e504aa1ea41268ba50cde3d0a01bc0370b661a648ec80091e7e19a484d460d8b620e3479885b3107a3c7c2c58b82871b19847b1415f82be39d48b7876122b2465c256920882bf057c3e6838d232d167e16a8ea125063c4a235c49923221ee21d1c6770c41022636f8f12800b102c2f486550b3e0f542bb844708d654d43e8929d07461f34002803d1de2022473a90611e7d11ae22385e90f821f14419882f0fca18ec306846b06d613f49c148a787c60fbc78f8d9b081615ec019805d25f52266055841f1ea1222627e86a5109e43a2121c085048521ee28892ae90d700f45ab485980b64b023dcc05b1dcd1e9e02187a684ef0fbc13b42ab8406242a0ebc3cf03ad071e15581c6831f147c0c745a1866616820d4c42503511e96179872e8deb50749e9461399c6184a2e3d3b50b8d1a2e28b868a8ce70d54339461b850e42a211ec31b047911461b5845082f300dc0bc436586ca50022d0c33b0b410de693a8806859b088ca4d4253996214ba0dcc2cd04a6221430d8357002600940dc86f5111106e64448379088a141c0bf80f90372224ca7a85f7116622344528859111d06e622294f5036a004c0db80250372224c43c819d10fa0dcc29190ab04f21fec3368544888b239c4494379836e06cca7a86190c9a156c0da8013004a0edc1bc890706e6431c13c87fb19e2341469a84450cda31fc2c195411a950de6a7a85f70c321e942ad856d0a0e2f1c0bf86af114a03e41bc87b906e6234446688d510b30dec37888610f2e244a3dcc013004a431c3fd8d6286f325d44c688e9133a21ec1bc91e709fe1fa44d147a591fe141c5e3817f114a03e445987a506f61bc48d4888e8f4b25bc4a3895d0a064a8a37ac5e706de1fec456461b91162212166c885059a09542b48563036a006c01080e10c961bd2166c2cd0c361e9444081b50026006c0d9835720da53d444c85f70cea22cc2819483042a216c83e870926d6502426088a68f4b0b34449461b918a224a166c34f29ea222c30c85f704aa06d44598899111e140c16687a5292221f437a88d30cd242344368881210a235c45286ee859b1c0c4558deb1145094e44282530c360b3237ac8d31cce09647de461b869e53d40db81b30492031c42c85690ab6186c2fb81b50f7225044958937125a0d2428186f510b6420483e886b1dfe1e94465948128c121ae381927b12751ee60da87b906e25244435866b01ce246242cc5690ab60d3ca7a81b703660924063861b036a21643dc8371299252441c4886b9dfe09647194859925a158c2b688fb117a1b3c9a086c311960dc466b8858859b22141668253110a224c435832906b2236c2fb8619116622641a285030dea219c3de88a9070121ae2fb88db0c3221ac1ab87b890d706e40db893710d60d5c19e48db9112231614288ae90d7025c1b088b311020d1428185d90dea521c43382ed275d1ee686381b51986336412d866b11dd0b361ab94f484a7)) (q (ReplayFast.packedGroup 6 0x1c6cd80031e3e020c73a803d00e60f3402e807d0e4643f405a8f3f00b200243b190891de101662c4802b0b6e4cd2015cf29000e01647898d9b010639d40018f1f07ae00ac77880a1135a46340b94059800e366c4138ea100b2000c78f83d70142020c73a803d00fa1c8c87e80b51e7e049c6ff8f831de2079c0048eab02874c7c79d412780063c7c90e8ef105821ac2050c0071b36020c73a815702923c4c4138ea0800f020c73a85b71ede3bc40938dff000e38c40a18f091c6237fc79480031e3e10340508583046a246a0a1c3ed0bbe002411d80031e3e104c01e92fd0e721d9c8f681c71e7d001e0938dff00063c7c7b78ef10b0616dc0418e7501a63c2479d80071e520fb42ef800908261f1c418911723da21ac79f4007846a000c78f8659000d049e037812707da4a22093cf291ede3bc40418e750b6e049c1f791ed1e7d049e0018f1f07924da2041c083024e3ca40018f1f00660f5c0a18ea100b2057c7788a9920c23c4c79f81510afe01f439190fd074a102c206800926ca37fa0afc1271e52050c750805900063c7c1eb80330b6e01fc39190fd03ce00249968f42828701d48448ef101de000c78f81271e520f5c019805d028637fc024807f0e46058c3b54127a47219ec7a1408384ee366a001c0030106049a05cc20d0239020e05c808307ca366a041c0030106049e2a58f30810702e41ee80831e52057c4228ef08107020c77e80b9078e000c1d581271e52057c7788165028201cc03a8f131c623a840eb9175269d057e2a78f08824f0f7405c4083824e020c001815f1de20afc8368f78824f211408ec15f1de1020e78480b9078e3c4c2e080790006020c6ff811d005a02e41e3805d04be3bc40b2807300ea38c47508151037d020e05c83c70006020c2e080791e26047677e8217024e3bc4830811c82033a843598e3081073c4c080816500ea020a080c1011e76168c05c85c100f23bc410c803101a638c40f183dd1e51059678481b5000616640a08f1302023cec0b28dff005a3dd4004856f0dbe3cfc9be827f0d22090c30c827301c905960b280839d4205442d180b9078e0f749db8f2900124cec041416580060144077802902c61894422414183fa48da080c05d01720f747949193252a15cc0dd40b980064ab479f86df02ca3c4c00192ad1e7e15d402880b90202057c77e82031e12366c0188eeb22360ffc00486990cba08dc3b29115105e2084307854d0b95040605c807b04060f4c6cd40b98172366c1e98003255a23e479f40b980060aac03dc15f1df9000e0018f08806f011c1f281711691000e01b8ef10b32459c001402f81c20644a8040039b36000c77e807b1e6239d401783d301723ca459c87fd1e7615d42b98f3f001220e47a140b980f63cc473a802f006e3bc405c8e04800701ec7988e75005e381401b8ef1000638c403d8f3102023cec06982750b7617b40fe8f1326b21b7c7a188391e7d040603d8f311cea00bc01b8ef101723ca41ed931e8173014c9854037800638c403d8f311cea00ec05c81e5001200dc4109115259e4edc6ff40379b3600dc77e8f3107a601740a0825f0cae37fc79d80a7020107966cd8f310076197434c9115104205061e9849a817300dc77e8f31008e02e488a882103ca002432e85a3028223f478983c704064fa20f2c5792612110479440b9a59e203434c8dff045a002421991f0800701ec79880031de215e405c81e51b360f8479481d7242611020f2c0b9078e000c778807b1e62015c12f81f3037706ec6ff40b980063bc401b8efd00f63cc473a803b0172095412e8f3b03ca002412681f31b35093603d8f311eee050478941f380f63cc40018ef10cba49820f2c0031de200dc77e807b1e6239d401d80b904ba3cec2dd82550af216448c08dff014208d448d83ff0766003488540b983ca366c02b80b9001246046ff83d304bd079602381f303ca37fa0f9c57901420e3c11a891b0cba0ffc8a4800883cb460400480b98cba00d634c82372679000e03d8f311cea16640018001006a00bc6ff8d9b01723bf43d587730fa6075c79483e103f102e60ff806f179e499c00485bb1e76114c9cb953b10760f1c3e991fc800701ec79880031b3602e40ff806f24ce16ec0318f3b08a654ec1e391fd0ebe1f3c6ff8b8f179e4e5c00440b98006366c2cc807b1e623bf43d5876d0ee61cd43e981d71e520f84984881503f200241ff8dff014202e2001c59900a601ec7988e75037e055c0a48f131d42000c77e87ab0ee647d4a9583c72541000e0fe807503e6499c12a859d0b760f4c00184531e7506fe0df83c700be1c848ac82d71dfa3dd418181d700123cec98d8f28837f017c3909159102a3dd40eb800908523ca20b2d2851de101ee784807b1c6239d40b28f291d620f7c6ff803503ca3bf41268815037e3bc2126c1e51dfa3ac46ff80a107be162c1ff8429001202e4399873910661d9c9cb8f3b01d608040e18ef083cb3ac46ff83df0b6200dc7789357102a00241ff82390edd0596784858b03ca16cc1f18165049a3bf401b8c6f1de109362c5825682cb39d403d8e3108920f8c0f285b31b3600bc1e888291dfa0a9478981651922078c4dc87230a8e05cc88a824c854b0814939424d80ea209c8448f1322c63bc20f2c3e300f638c422481e50b16093412bc20723b5093671884491b36) (q (ReplayFast.packedGroup 6 0x41340b889151be5011607580e7110203740c18101036a06cc109866f04220374022870901ba0644194835728ae0594478888d05e625720c8c5071351060e44080dd01ce05e438485071cc60d5c19480dd02f20c2417685690ac64b6c325816582ca158c2b686cf0ab61abc0da888d030625c4498875912b9060ea6d88b318ba228a0bcc0dd0203224c43c819d10f903ae44080dd0e0e220407380eb036606d410a855b0ad2222c30e80dd0026006c09c8fe7119e04049b540eb8ac6156c2ed855b0ad2222c30e888101ba039c0758fe7119e04062b48563120e11d43208fdb115e19447f540eb9116220406e813881cf220406e85630ada039c03d86cf01d6000c08088d5116e1a744684101808a0bb41b686c3117222fa073c88101ba156c2b686af01ce229408040e7836a25d4474895906820bf4a45851f11861edc86189412102189c0739348820303742b481b31e0e3d0477781b9046e08b41a58f350de2060c4338163290e1ef4a69889281bb156c06e856d111605e418286af045a06e408088a51fdd04062ad856d0d5e03741c488e5020105e606e834f29ea06d40d9942082cb21fc484416386c2224a0afc281043a0d743d086392121050e3fb8baf207e0f646ef4127802600942638110823b182c8eb92c882030d5c86340eb8ac615b436788d9000502e63608002816b006c012813f11290286217885b20fa4ac204cc50101131d0460140838a0e004c010817f112242da040cf6909e901ee1aa88de80c70bf43f8404586aa5322003c1cd273d001610b80450425000e0038f3100063c7c1e580051e11017e2d193508057478c0cb4005800a366c0018f1f005620948fa923e80b316ec13a91ca805700ac77e80071e62000c78f87271e7616ec02c80090bda017c326806304ea1912031c0071e62017c3308f291e86150c32680031e3e00146cd80331c624afc39190fd26be0ffc241405f800e3cc400192cb1e3d01660038f3100063c7c2bb865d0b46172a015c0051b36016c0018f1f0066481c0038f31000a366c0018f1f006615dc3fe8f2917c20024a878f42800b00ac02f8f09000a016477e4005800e3cc42d18f090056001c79880050cc2017a002c00500063c7c0038f310aee172c90d881f07fe45640318f29081604940048dff03ae38c463b91f1048e3bc2031c3eb005500160038f3100063c7c01c803d007e37fc73a8ef103fe41845e78f3f001202248978f3b0056001402fc3eb1e5100160038f310006001478f402b9e12001c79885a300063c7c0158d9b0066017c87e935f07fe15dc031844123de3ca4326847d1e85018e2d1805d103e20948ac91f52622069425681450999017e78488210f9a1c8c0018f1f0056366c0038f310aee01742d184410786069479484ad028a017c267402b80063c7c0038f310aee00ac77e85a31e1201ec04087cd104211043938f291e76034c7a18e310a86018c1e184ad099102060018f1f00563bf4037807b0e8e39d487e80b51e7e01bc3a6926680f700ac77e8f09000e3cc42d180031e3e07fc77881f50012080c78986df1e7e3d0c03d8821074e543c794407ba1fa445494e936707fe08b4905402b805600240038f3100063c7c2bb8f09262a3cec02c8f290cda121402fc5431e8501660038f310b4a000c78f85770882198440f8125071a37fa015c0031e3e001c79885a50aee00ac2e5882121fa206c6ff881f071a3c22015c0071e6219747844007800e3bf408e802b00be01646cd80031e3e163402283ef010239d403d8171072602642f08f3f00d616cc05a8e311d023cea03dc0591b3644f475083ef0056017c003807b1df9020602c8d9b227a3a841f7802b00be001c77e8a9900f72d7c789402b8056017e02c8d9b000e02e477e402b80be01646cd802b1de201142c683c700063c7c1e48f2901d64fa479d8e3108a6001c02c8d9b1dfa3c4c89e8ea105b22d8a02fc0071dfa047402c8d9b078e083c0b880071dfa000c78f858d008a44f42f080991d4216cc0358f0907923cec7188f290e8a049a02cc0031e3e0f3402c8f13000e3bf402f802b1de216341058f090f723cec2d991611d5617843388009114e3ca202fc0071dfa04743b991f50eda43f40038efd00b23c4c0018f1f1532082c73a80b51e7e3e0c42c8dfe80b3001c77e805b00063c7c0198cd500563bc402f80590eda1dcc87e91f50fa602040a2815702a239d475080ef0ed23cfc8cb8f610afe14541d2924507e613fc24b889a80bf000c1e68f1e80b3001c77e805b00063c7c01992f9000e3bf402d80031e3e00cc8bb8058805f01c4017940280b3001c77e80ff04aa203c8cb8f6100b200243d4940e80b314540018f1f006633542bd9255074a121c3fa402b80f6001e0018f1f000e081c6cd83cd005639d40018f1f000e08047788583040e366c01982051e263c240da805d02f237fc02f872321fa445494e869926ce01641ff8009045a3ca4388814280bf000c78f8033257e2374080405980063c7c00382011de2160c78482071b3601740bc8dff00661a649b38009045a10b41d1402b80063c7c00382071b36081478982011de245bc3b391f5079a3242003c0a1000e366c0018f1f010639d401e8f0900b238c401587c90e52017a093d307001100ae0038d9b0056020c73a85b700063c7c1f491ed1e7e0f3405a40598142) (ReplayFast.packedGroup 6 0x127c0b0c6c30f49047e08e81b313ba147c5248d8715090476546811d1446047c52c8a91014629f40d189c10a220584506836519c625545394161814606844ee8a7d03462704288906d02c229cc5428a370747116c38b411f951a047c1f08a0c823f2a448368a7309f6144453e845b07da047c296411d951a028c1f38a590346270454883450746283410e8281023a28dc52494ab150904766148ce30166047453943a38146068c4e081a113ba2a142098a3707463552209d06d14e60daca0d90a51852138405e8179032a032c53e84118c72116c3d744078f42116c55b43e7951a0f84506906d14e613ec54883ed07ce28da1f6d06d14e60d442888a49150a49ec3518deb10e6381c3da82ed01f20e2c9f689f487cf0e8c87443e195220d2c5248a8507bf1d74867927a8747216c83e87a114f90a661f98f4901a218e43aa40a38146146c53e40a38146277414c8a8d036629641d18a9087870c0412943b386c20d0c3d0828120e10e9e3ae90fb0d3d0e3e22d86392a050e26231862b2a050b463018d58853743ec657418b8f6e112c9e640a38146288c2938a7c823f20243bf8a3681ab0bb43bb40a381aa2a440518a0d0696047c51b818b151e0a1c1c78a588317283408f851f074e28dc1c682d11519047e08f8a8f050e062c52c411f8a3e047c1d34221824e519208fc11f04422a32051ca9101aa0ecc51b834905362a3c051822306de424c42d92e714e6031c1c4821f09fa2a3214dca91076628dc1a4829b14b229249f58d5515090a6e14d838d15190ece28f818b074f29641d1ca49072f0d1424f906f28e90e4e3618a488147296405182ef149103561b680d5146e0e5c52c834107060e4c3db439781aa28dc5488349071d0e4e83e917f14910e3e1b786a714910e36381886887130dbc11193ad212617dca204365946e0b460dd8a48853713f41b7851f04460b348498a73100e32bc53e40d585322a345e380d485332a44110c4fd0441047e1a68703023e44a2110d2c71491062ea2e811f860e0352051c287141a27d412a8a49014628dc08f80d581aa270208fc35703924e7c11181d32172042c18482d105960cc414c829b0b1e4e842b785808147147c1af817506820a4c86192f3031618a431587b7023e42040fd80a3269103569a08a488147028c06a874304410c0e89b9474859f0dc429282cf254d066e29280eb03350b9605f80c300510b5e651852e854b1b0c1b2879f05490b3e00981968593143c4aa42c1892204d40838ee8856705e4012419386e6058c0c942ab89fa217c874402586e2009492142a590de4e4213fc5c90dc109de290870308f21512139d08d08964d22136c357220e02f40bf80c10369097e355916884af065c2838357220e004c0bf42438f1e090a126c45d0ef1090e4368fb6842f0c0410b423590961b9210bc34525e507fe18090bc83fb1a8ca1941f78f5a50fa0fad0f710de300a0f9c4a909aa12aa0f3c2410561079620d92792241075e6aa82a910ca135c3f7869e839b199c868908c838f0bdc17c82f315ad06fe1a1951a837713f43c1927a8373158427a41b7907e210483e908527e5004e00986b2836b004c3d84015802600520d9c0130d79069600983968323004c33941838026187a0bcc01304d90596009861282c7004c2d641618026165a09cc0130acd049e00984f28203004c27640eb80260b22073c01308710376009856a816b004c40c408380260b3a014c013005101ee0cf9520808b019492b402589c2065a010c1871355006e27e850f08be3282009c01b0a52011444080dd0026008422293f08043220403d8021008a006c009888d1166229417e84fd0fe20d6c447402191020374449401381ba224c06e81b9045a004c0db802529b622cc0b183730a22205c31386ff10da42140bc82e48037020c4558881008a141c06e81b9045a04e4075888101ba01140dc822d036a004c0db801b0366008405a84c1012e025410883110c5e0dcca6d8892816b02d40224083808a22040da8013003606cc45585070a46039c0b08083030205fc09385450202059410a936b098202d20b2c17f0ab615b493188810042083c2a5867529ea4f1c1ff816502f322cc35188a282cb06d40d98f591f323f5c7e689151b71049e0da8013036e006c0d9802108f611e404a80c9042a19dc12540839102011407381610a46004c0db802500420ca404188f311d9020e2ad856d110201141aa86af06ae039c0b085230a0e06d4009801b03661514041816502ee049c04a82150cea221445281f682cb156c2b683550d5e229474240838a0e011429185450ab615b41aa86af0652039c32681b5002606dc01281b3004203e485b808307fe05940d484232772229440b8f591f323f5c7f18fcd0cde00ec2be8fdd0b4a22d20b2c5070a460cbc19480250ada13d41cd849482c3141c075c0eb065205fc0b78101836a006c0d982130422176495540eb8a4606d40d9819727de059c10840e79102011429185070ac6156c0da81b301ce3e2c0b0817f06524fba073c881008a037444585230a0e1c1c2ad85690c3a15147f388cf08ea1e72022c88101ba156c2b680e7008a05e403d86af01d622947f7901306fa224a075c88101ce01140bc855b0ada01ec3578569036a06cc4528fc11f263fbc0dc822d117608d482f8e170c464edc21683ff2066)))) (q (q (ReplayFast.packedGroup 6 0x922058c029046a02c2112c225056d19ce1e58f328ccf11a448b4465948211945214655808e4522325c64b08c6116c53b464b950211a453744d9a10a136231dca8308b629e231ad1871e2118a6a5f89b68c3f0c04a5c461d86ae05fa309ceeb1d5205ea307c5f10c1b02bc1fe41c78c1e071c306460f838e0c0417e8ad48c1b2b7c17f8bda8bf3474c5f386a317c517de1b08807271e20422efca290b7f149c541429b9486291c5158a45053635522ddc9db1aaa273a2d6ca7108b629ea2cfcee31375165e52b8a5f1aaa28b22c0d06d298600749638a3f2a3a293a2b3c6b10acd13664ed84d913a515a64de8a831466075c53d4567a30e3d022a6d51d13c512a627e84f9151511fe1b0855881d702f407541d781f6075a075c0c101d5072e11181ca83df07bc2df42e1803e124417041cb86ae072a096c133025908d605e84a8828714941b98199032e04d40b1401d846a067c00e8143298216044e3854d037626d211ac01d028641b42b384fb29821604288854d0ad2116c4ec41438286007423f8ead25b20bb42cf89e3149e461c2cb86c30469167e0a1847f25b200742b1c5631d5a0bb428884f30b2e216c6aa8a2b0b33461c703459786ae432c96c836f08a6088c83e908d0c4e4f242a981dd28ca0922279c9cf09db06ec4e8447f88fe068452f847f0342295c8368a53003a050c28882230a5213b451f8deb0bee41dc0e488ea89db295c516871708ca1314528447f803a41b44e989d713b611fc26cc42f13c504b609680288287050c00e84ed0b0213ca20bc46909f61a8c301915d10c2218c43287ed0fb21fbc29684d909ae105c96a92008b0341b42b383570a2216040cf89c7137e26d4351927b1bd6381c43987b505da03e487393ed29c516064f189ab13b615b66c389d089e7007427684f30ad727340cf89b089e70074276906d0ace15ac22d84f313b115ae00e851109da1534836856709f613cc2b4cca113c513ce0cf84f28acf26ec0cf89d68a9b26cc0cf89ce89e715344de44ed82860d5c08484ed09e6158e5458a350a9f06ec52344f3803a13cc289854f0ac628f452786a902c3058493d4563803a41b42b18a3108ca13142044563898a102423281bb1485153e2a785618e2e156e4878a4e8a9f243c515454d86d2034420844f3939e41b4a6189e321d2216c83e8511093e2742276d0a502160c1c0828c2909c6138405e8029026612fc272ce350d1911fe43287ef13b20e8e287845b07290d8e28783a2828700740a1830f8342276c4e6906d13ae14444ec82f188b6221c3d04143803a41b44e98a1906d22954068814285a7294c52f87170597116c52a401d8a4a0d5c00e8373044606640cb80d90e1a03aa15cc197026a0ae4953401d803a14941b88197026a4a9c9ca82b9026f04dc22042b986e2507407093e1001e044494841378a4a0dc40cb8135283a506c21093e121e64a4427382ba803b007483682b9034626c44dd84fb059626d41ab8525033206541998135026e26fc15b80290182506c4e3817b13661aac07c829305de3df2165c35d20da26ec065841113790ae64db82b90196286451f836320da050a15cca3f0a4a06640ca833314ae0adc075941b14be05a451642b7817a02c4272906a82d30bc447141439432294c2088a54803b479c198813120da0d5c2928529003a050c15b830f214a042c614870909c6131423f84bf28920b4c5e781690d090ade00e91e7066249ac0988357057249ac00e92ed0a5204c438486b109d9050e935801d25da14a4836870b056e0c3c24184c502e253a42f1814313d90ade8f38333066249ac0988357056e0ae608581730596131415c42b7a0da0d5c15b84eda30e404c76f8fc116ba3fba00ec52923ce0cc48368511003a0bb418484f3148e28ac5218a4f0e2e13142328a40803b007438486b109da293c51f8a2b0d4a0bf480944f38d8649ec4378719230e1b9200ec357003913b635891871fde404c1be82f31459135600c800d0221133e0a48e8a8127010c04944ab95fe18ac57a423d8ef608f2254c0c100510c2e185911889371c1487f41df8a22077a24cc37304460d5c229802b0326058c0bc9425033100ae0958103005511f6a03886e88d7155c86642b7856e51ba22ac32927c110561cf841488a70d5ca5a4445a3aa20aa159c0bd056511061b890e688730d2c1d343bb8d860eea219c34b0a220e9a084c10901824a42209c1c920ed09b6283826c87db1b0c60843e78196044c91d43e18e0e15121c9cea91dd642da1bfc5431e41098617c86a32576381ca14884c83a7088c1ab83730c2e4eec0e9812704fa205c06d80d904c24f8a156c16307f509862738190834f143c57a411f85fe2222031c6a500c504760688e6881472a441c9811d178e28dc0a2811f14b20d1429480a306c20bf435283e113ba069c291875b1492445414986c307ce288c13087930f6e212c48982ad06fe1b8c01d828110190f9e361837314fa065c25081130ffe21ba1f0c3e115220e4c08e8bc7146e1a9408f8a5905fa141c836835714e605fc28180f91efa0a4c52443e18a3e05d45488393023a2f1c51b86a5023e296417e8361068a2834524917f25ca21b443a87950f7a08bc1bf4393823e29644e0834506022a141c983bc823f2a4408e84df01f2047c5e38a85146e292435585012545047e08f89c086cb) (ReplayFast.packedGroup 6 0x148c12b91c685cf12b436286d11fd1099e17b909510ea1ef4438878110de1e7c3619387063a0c6c13383e705cd0936565836107e618ac1264743936e26ec4d589c5137a51ac43687d706be0fcc28f8175220e02cc3a180a30982102420a89be8e87090c4df427f98061b04437871904fd1cfe2e486628ccb1a8c8584607937627144db824b135e181c33289bc882b13fc1f984590829090e27f82428e5b13fc39647378c5a0fcc22e870485bf0b7c0c7422f845e1eca382c0d10ef113ce3e18002872f140c82240a9872e270c054838d036613cc4d54397872e26da2b7c7b720fa1e844de4397872e271a279c9b10a4e26f21cbc9b5072e146c4de4229865a08a49e342c7a96254ba121c4870485092e14389ae847f26c414289b6815308fc0548704847f02a45798b051606180c39b8869159e18b416340a993761cdc12580a909e6216c83e81b3154e45fc57340a9938e092c3018507043e0d440d993c7016602a42b789af06964b24431877d047e26c22b7c9af13564b2442d836f2125092e4dd89c70ade140c0d98aa704961cfc568424b83662a9c26f836f0446424c756885b21d22b7412582c316fe0aea2b7c56f036626aa163cf39058e3cf22b7c56f0e83271c30185031362423c43690850dde1a8c4df46af8c5a1aba2b7c56f04da26aa2b7c22306de271c30185032126216ca4486ef0d46092e56d8f6b15690506111946521b2436c2b7814104951cfe2938af68e6f271c39b89b68e7308d48834737938a26ec1a292e710b641f4a3589bc8e6b1b14444438586020e1225ac4af023612d2399c22900511c9e5fd83b917ed100642d840110c11c6e31c91ac8e230a1454b470d823604644e846ff8aba4f2217fc2ff14591bde39587f88de3190442844b58d9612d2371c0f90226009208fc6c1023d1a1e25786868dc31b4405c4687a8122c5a333c8f528e9190602582fb94f20bec521834b07be29c22adc34b07bd13ee1a1864088b70d0c1a089fe8097007427d845b009618ea27dc01d09f6199c2888c070ab62a2a333c1df140116ee30785bb07f919062888361078518f631f945281e303c408845bb845609e2208c36f0821056e0cf851302b511a62348c0684c31b0c13045af8c16285c6f58a208b2751a493d404b94f629140258dea8b0311a4513449ba58e2e72208c5290935099620882651c9a096c72344f3958a4b2458344218c06181c56344119faa3eb412c8e588163108405841e986d61042032c06503d111fe1a1907288df068c23f4443803a028a1d1c06b282900de1018036873715fc43542499d5a088c1b7834f04910e3e1e586868717146c22143818a420e6a0f4c5af03d10d4e6a493b086770f4498f433787921cfa178c4fd05e10bee00e8a0685e30d141e1425385f60d0412940d581aa0e02175cc0125922e4a165c3012a310ae627d838e85630bdc93d906f05350a7e1a2885c85370d0c39e42918d62404c35286a315b5098e21790fb07450976540862d143d07763168c1a83ab1444178404b94de182c504402f8596294a00ec581005e38742c0846f005e00749ca92d906de088c1a7804b22e652c43fd833d053e155c2af90cb044607749e4404b8b0200bc237801d25b20dbc111834f220218fc335864121de092c02590cb04b90076237802f059a160423794c3005e19341b78223069e007413181d528ba185c18293bb0562049c88e824b11ee19d433c8073282a0d4ca7794dc83ab00742c0802f08de098c065829129860754a7884f285230d3c18981cb0285098e1b78223069e44045c0863d0c7e19ac32090ef0496098c158945c84c7088c125804b05d60976a57882c83ab278c4e381c9a682293a09bc9e70c7227c2017c581005e04dc96881c8826f1604017948506e2007409b402f8b0200bc254801d039241e41ac912d258e291431c8a168393007428884a920da4b1c14d402f803a00bc09bc4a90a2214bc403907d04c654443d086c3148900be01781370b0100be254801d0d6214448c3852f03aa201c404907d210a00bc19b86f703924384148825d1e0d0a464d88a291442075c50a41c98b76278a017c581005e0d3c189402f8b0200bc1a78291060a072483d83332a12092c3a68675285d0a4601785810952007415c85110a5e201c83e864d06ea08b429486b1066e461c78381d50522134435f8789078e176483688231e5e1c9c47e8f1d108a3bba14dc4a90536293a19bd12d211a0dac4e642b98b020dc483d82b883ab54440ea8a28805f0074017906d13f2279c4f784fb0ccd098e4e68a17268226c2017d06d005d093e54b908f13c500be017801d0c96530c12792c7122e2932127ca27139a0e1c50f41a5902a4e4c125402f8b020dc41a7838b0b2616041b88525069e00742948197283a04d401781a50906192c9f08ccb049e0cf41319436805f14942c08371032e4e542c98337069e0cec01746d59bbe3b3c0a48e928d7b197482344cf899e3b12359c08f075b0eb41f843c58b620f12113c22727b10d4e1a983f083bb0774335824a85d7088c0f58007046a523c175464186de088c1a79259067a19043358d4884930ac412446af8c562b2a353c4e1243d1a76247832086270dc49ca8313071517962ab85e485bb0b745d94691a7222a7215cc52505711a360a88d728b274a9c2c042b78aa63862127c24f0b26)) (q (ReplayFast.packedGroup 6 0x201c83e93910d722024842807b06964f940b586a10c0204520fdc68b09fa0b04a7f4115a0fa42040ba836d212651848469391043604542d38b7d0dee07ea345c1c90582278a343c03103891a0e386914c8c4b142431281908cf3182c05146378c063192175c4e3210d05460a882ea8c6753ac9e8463182961a32311cfdb08923942305c4ad0dc11826399882c845708ac13e44038a66100c54443fb895e27a2160c0ed054209a4051864103370dcc16090e302c60fec0cd4607830605ea2dfc4a71369118e54f8aa301422aa217dd07d0d0d09a602580ed895a2142025c0a301da0ffc02540ed81da338c17d40ed8c0e0c7c00e80ed033e26bc4e3834b137a09a44da40ed863e007423185bf063e0da487080d1141222741a580ec8c0f0c7c012801d13c627642d7c7a110da42144e5943913b510ce54d8aa908662a8a222c21d050611144234593940610e452b40ed843a0da428981750a5e1d449639383225a05ac40386bf0d7218cc30481fb0ff203b4395426982ea1e84436887110e61e043ab826888c7149c231458181a22a0a2b5c4fd09f22cf2231c4fd09f230ba201c46314f50de643790f720b90c7e0178a14863b160450e402f805e009451484fd19c627340ba8513143a28841bc801d0146285c18f831d080637aa1bcca1d0b5e27f2130c379299d00be012856b139a144c0178acd0d3e201c83e86910d862b22017c9cd0a2600bc060c69f144100be4e68807210223242c984f9176900960608025005e2854a158a18805f009401786f1145226c427e8509248603e450b82611441164e9638a16805f00940608a18804b164c01780c1145a4e540518a3509f21b04a04886d10de1fac87b939b0226009407c86651479154671e85508b2700bc0608a2d06e20d4437890f50a12133e400924323761354a0b4151899e055c0a88e7085e3512ca9742eb9b2237140a58d8283bb18e40ee402f8b260304a158ce3182e14441b582eb003a028c01786c117090bae6718c290a22305c01782f124d6028c2968807101241f484284af05d62fe22c9c0c10b2517be17c871c8b2715bc4db856f0a22297c52b8d87147d163e16786408adf0d3429486f109960b3e2849243059e0602287c50f08be14b226bc2f709ad0eee36883bb00050ac617b859284c713e41e141a78a1a069a060c0c114520d1451083df142d03060608a3d14660ac44ff906d1462098c51a42b181820ac451544d78d8a52ea1c2ca7b0766282a0fed4cf0fbe201a060c1fd003a028c1c28ce301820c240ea80a113e50e161c2951d034641b44de89bf04c626ea1c2c01d014614344e381a30de2031c25483850e2218649fb89fa83fb52f40fe8ce318520754178926b0146028426b853b8502282a178d44b236907565418a7903aa2a2a0fec35d0a7613f40fe81a31c8626fc35194bf0fe107f61ae81fd0502390c1788a0883fb13f40fe8a7b137e0bc628782f08a7752f41ae8a83138e143c0d184a90785135e050908305ee291a255c7092029129e36584af064e4e6a060c10b18524e8c06080bd09c205e40ca947102e510862578a468833338ca268c28882b15bc14d43e78fc61e8c618432b8c6218dc93440f7865603da1c0c58f2206188a1a9cbe520250c762438da320b90b7e1b6873684d30db410e863901a21cc416f8268831f03443ab818e83e70d1c10e81f285cf1b647ad42998a3e0a62168c36d0e590a5e8b08f5685230c6c38f407d878e01f2121c6c10e5e50220f9c6390d1506be0ba907d03f64e4435c8296828306bc0d881fa815302a44e181f3036626ec0a082430e061484283821f071a13042a280b30812115c4d589bf137a02dc4d8851d07e61f6c20a4243937627144d589bf137a0db427f90d7138e21b435182d0828326ec121814084cf145c36090af21f21d72121c0a3071a06cc28b89bf135626f44d8817506da0fcc31c8242828305044dd422786da220a0fbc6a5069202220f3c6211dad050610f84df009203e40d9835101460a44133836f03ee3ab4111814128ca2e0486c91730222079c1a982270d050a465538afb160e0db427f853a84cf1d044d542578d82413a126c6390e09090e27f86c1090e1b2438041f78c42090c0fb8aff049a2a9a0fbc2430a0610840fb8ac3095625ec55241f78a06145c360824d00122a6c5508aa322460d2c1f9862b1a9a07da121caf916022aa457e83f30a3605d41b68242849b140c1b68c03047e21b456087eb0cc907ce0f989b683ef121c0fb423f91823eda0f9c23f138602a44dd89c7049a141c12b847b03e611ec1c985070a460b9c3df87dd01b2064435881c706220a4433c89bf0d463fd4804839f157d095e13380a30a0e130412b81f386ae05fc07c89bf0a061a8c217885b10c241f43f681f3094e0e7c26b849f15c1095e28382670146130404b852305ce0dcc3df87dd01b20e040c883fd0c1e071c12b85ef10c21c6433f85c10dce1ba436186a315c90b9e4df8345085e219c3de89af136a26c417b873c84cf02844df42578a064b248748ab8849b26fc4e385030a0e1a8c21780a110c2218c05187ed0fb21304204839f094a07cc26e80f9216e05fc05983570832182c4d7423f937626dc05489c30c0e27143a1826704ae0dcc11f80e51596093456491070c56032c91d80eb05ce028a133c743050a0d7413389b484af) (q (ReplayFast.packedGroup 6 0x1b2c02542458a021992118c5170969086e28091dc83f7147412241e986a2163a0f2c51717d906be2cf80a882c30d441674141828a01ea094c2a104d104860a286f081fb109c0f240cd87ba4a82044c2ab0145006e00d8a0b0036050435481611401006e017801b146a040c4ed80cd068e144c0ba835113e6432c510821d25ca291a00dc01b098a028c286802f0242193427c8103035e022438b81e902ea04a407e41e983f62742044c34b139e461c04441af93c606bc51e41218436006c01780cd03d205d428984c506a2028c1188121056a1c5c23480f924864a4428480b3088a0c7486589ee846313e451d9439082e218451887ed0a1217ec332421b803613140178a3d03d2028c0d7c18d149d048627c8487056a1c5c07c8121035d07a6066810303d20d444f0841713ae272487a90cb016611144e641e98206278a098c4391479006e081802f003610244ea8a2f0a260d1c1d38a6c8037040c017801b03d2461c289856102c204c20f4c4f9147a461c9f288650fde143c519401b939e278c00d89d8837b278c1608a4e835f39b453b4129890e0486964885b0eea04a207ec175090e1434354836d18061b043f4886d10de21cc07e87eb21ee1fbc2528bed072a04841c587e0831b1aa417983e6828300bc4ff412984be4b22067c44d13b5033606682670a22033c403907d24f628fa067c69f14ad033606682670206086c4e540cd84e60d0c133802f055a12b406680cf118e29ea067c8110f7a37dc97940cd828a00bc06680cf02521eda067c513005e1a7c067412983d214ca066c343100e202c40883030f7a0334067d48b14690336289835f2102063483e8877089e4a940ba834302820334067838325e6339427c87ad09161224094874b0e260cac1d081bd291606bc36d86dd04621612156c0a324ea201c37c834c85532fbc37c427384ce040c0178511139e522c3dd87ef0d3e276a133c273020600bc2888267145a295452f8a570552102415682b1898a028a156cd5510b61e6c3f18a3e8553117c38b426784ce09ce081802f0342273c0d089db0d520ac44e842678206274a0f4d08120fa09ca098ca4508be2902095cffb046e3f12081c103025600942a78a8a8257040c0158a0b14f629c41648a8a820704ac09880250206028c93580cb0a2207a40dd8717098a11920f4ca83145207a453c41938326355442d907d095e50245d84193979a04546064103890e009428881030c7611341a4826705521b8c16941318256260c051851102621b0422682d306a2064c31d8beb1111064e288871706462a0a098c02f13fe28cc51882c9147904ae095926b00562ffc28491e706520604172806b00e605fc0989395004a00bc29486b10e121aa40818fc11dbe37cc2d8816f07a244e4809412b80560094284851109f200bc05184870d521134095924301f20aa43f4836b145104ae2cb94431431040e28884f90e2e28a43ea8a8281ef097431c862b144d00ae37d802b02560ab40bc402b86e6064c0cb8103005613a407b4385870a295a1a6c2a3146908fe3c187a083f70bcc39a41158d520bcc121402f822a00bc27c81fb0de208fc184c9bf033e276a11fc1fb054209a40cd885083f713dc017408d860e467a017c02f011a045437881cf854209a4a6081650c4a066c871850b0032028c0c98113039e26dc51f944514ad073e0d185bf137d04362d085f4811b429427082a1039e00941b993ef03f60a840e7802519c630a485284e106e606648da808d29c247c48f38511014614a40858355244a10648f584c928b60fc422b852d100e41f41fd408d86121d4c086808d0baa47aa0e7c02f19c608fc2888837039d07ee01785290e16338c310864b0906212482341cf839e14b2025c47d095d00be025802f0add05ae36186e6809700bc08a82a104d23daca71402f869a0a84183849b19c610cc11f82a103f600bc02584ad0a1a129c0b588370a59129e2d78b1283f714a40fd4433860e0d3415084330937467c0124433847e278a1efc6a3109e4f921e1c6a3011108fe08a823f0342297c1b4ca5714060d2c1ef8a3e847f04540cf823f138e0b2e4d789bf0ab626d211fc2a10a5207ec025802f06d2338c11f82c111c229ea11fca01149e08fc52141fb860e07ec04e42c18246129a0e6c62b039904561508115004a012c28682cb0ad60b0429742cb80f613dc1508115005e0da402590e10ea203440918a448583201c83e9409005d05ae403880920fa42140b592c9164212bc59a416b965212bc59f4115822a05ac2a682c0839f1364404416b82d60b040e784f90686199c52341cf82d60b041a185130a5e20248428303149e10bc523408d839e02320b5c16b04370b2c289852f1012126c84283450bee2e742178b9882d7144c10d816a859713f427c8ba88583045410d816b0a26274a10dd2d900f507eea2e8708831753ac2f0416b8b26297a08ac37300f6479c33c407b80f6182c221407b80f60b04219851302d64b1c08a416b89fa13e457e411595d22b9421c8aba80f704549a0807b02d613e4180934106da144c5cc834325e6430c165818b181d05ae289934106da0f0c1a18a0080f701ec51f4115822a01ec27e85110a5e202484282c12a3a2c3c1a5875d16590456160856b00f60b0459784fb162901ee34581fb054209a427e807b06de280427e85130a5e) (ReplayFast.packedGroup 6 0x4566aa8a86819f21b45ee8a868133006c03d8099144a06cc5108cc91431026604c80c18a2e030204cc07b005e06cc51f811514ad02260448a5a80f704c403d8517019d01ee09889db00f6056c0908098826301ec0988a2114f62384523415b93a601ec0a0ca57026314040fb4099854201ec1a4801b17ca02644ef41298036304a04cc01b01322a1a090c4df023f03e415a40ed803643a46aa8503185501ee03d89e30a3203062268a8a8113006c2268a8680f728a452f807b005e02241858b0c8113293c4708a8280f7030403d8bd917ae2c74354827f098e2f2a03dc9e314be01ec87a80b320da05d428b82a1152e284c1278347050621b48c380888183297c03d801b01822c6c5ea818d1771030600d90f5016641b44ef81750036145c5438a93141e480c1a382830d5221b4044c399047a090a03dca5f005e137c07c807b17ae2c741688bcc80f7297c01784df01f20dac03d8b370e5a2cf203dca5f005e137c07c807b186630b416f8c2e80f70dac35487e909fe064a017c01b1529009610e8450803b296c00dc01b00f600bc0d181a106ea26ac01280a30c82073c4da89b305de00744d88143018639f44e380f9043626fa00ec07b005e068c00d8375004a028c32081cf136626d4177801d082a26ba012c0ed0037009403d802f0036007405181a10932276c05089e2804b03040448025003641b408f8a1f14420d8c50e411f803641b406084fd003a028c286811f14f6101c538411f8112006c0608025003a028ca218d54818300bc00d801d014621ec00d801d20da530c051850d10e61fbc31d852c811301ec017830f003500be04480c100f604a40988351233e0bb40a08121033e41b4017811f139e27fc0f4834b01461b041de8a34823f05040ad81e9023d056e03d819f09d905060a0906d0595050620884fd02b6069c0d7814103a6077c56a41a7936600bc1a8836f0446092430b93bb0441056e32081a709fa06bc6504141805e26ca098c0c1026204848368368826302244db4129811203040988141025207a4012811f823e028a094c07b0282067c09489cf139a27643d0886d210a3554184414189fa05044d8823f1379050609489b2826304c401280c1037628fa098c089298201ea044c1410182006c00e80a308a641b40988089004a056c07c82b50b5a13f400d801d04cd056e159929082630504060813100364b642b14131803641b400e80a302b606f409889d70582290a0dec01b20da16b2098c15b0282006c060801d0146143427e848702620c7c0de886d0fd642140ea8695230e0c1c759907883ab129420586ee837b006c00e9409014504c62438d550262216c0ba82fa82b7006c060801d0146143427e852d100e41f4210838328120c7a0a0c0c10036050424c8a57003a028c4e982c1147d050600d906d003a028c28684fd14a628642038a548263355435584008207077413440c18a52297c06081e9020602242654103818228a401282a10206271c16481208207097c0ea40c180f6278c0cf89c70036007454581bd0145022624c801a80f703041b08511011201ec0908131059a040c0a0845b04c628d2060c0c1020601ec0a081450a5228b40f484ca826304c4081807b028228ec51a84f9071228ca098c0c1020601ec0a08a3b146a28b4288869f03d2201c519946d01450306060851100f605040818a35020601ec0a0808902420b3409889fe820701ec081851106c2094a081c2d7020601ec0a0815b13c607a42208a8301460bb48c381d682b701ec545815b149d030628880c10d3e100a060c80720fa030427c8a8913b6422c53d40c1900e41f493d8a4d018253fa081c2d70205075e36086e51096214c83e87ef100a111c29941039802307496340c1870e291203dc0c100f60b3c4e382ab0a222eac27e951d0146216c43289b703d2420483e87ef13564d248468531089626f2060c08900360c0c24c81d701824b6408189ce8183022400d849906061434254852f0182201a0ebc0890036126418182d302070db425481fc8183420483e887b0729022608182610a22040c04481d7004a0a8c23787bb0fde0302151c0891431040e08184ad01120eea134cbbf0c562ef2081c089060626c2044c0890206098613081d6820702240eb80250a22040c22182690d3e0e12134c807102241f43de87a108de2952130c1450242009415082c884a712a41294103854209a41d0408984c2040c0eb802503d20222081c26103ae009408182a90546097c4df42a384c2075c012810305520d3453d82b914e109860eb82a304c207a4051426184c2097c4e3426186d60982151c1d70546040e22181028547075c01283a704be0a8c4db4103820626bc4db83b313790e9e52f8a7905722a0a164c3710a120d4426790f483af075c16489cc85af13f428882d68593075c1b589e309fa0b248964261a98607f20ebc26104be04a41d3831f144226c40eb8a28874f149c2b442618952190413080a2874328d41518a56872b4ea44e9438b949e348c52143838a1a1c5a1a6ca5f0552295a191c0f302210c7612589c484cf099c05143038886006a155c9b30556271a169c2ab13c50b3e03d89b2859318e44ec42ad8b0228a2139c06d027508ce35a823302f905e60bc819484d3143434f84f90d5249f4a4f42678a1a328212fd06d0035073e0e7807a8097))))) (q (q (q (ReplayFast.packedGroup 6 0xf241e88dbc834f187c31440dd9c825432067c3f1048602b2017c39f0159007600e80dd005e06bc0eb849f10da42146c39439034e033c0dd401d835e00bc0eb801d093e21b4842842f01b905ce28b92e282b714640ad413386ce05ca056ca6d045607ec167813320da02642048351140a2994a1c885b210241f49a4908d14c6428431580ad03a508ae167809913a907ee11582cb059e02644ea82d106a204cc1648a41015a026428380e30e0607ec1298e3283f71c0c53183f311c218e40fd92cd01450b4609982c906a202b450d42c994d604cc1688a6d05a60b5c1649489145d0b5e43187d910b629b4167821f0166026416882d70a063194599907d22fe290216bd07d059e0264598908b183d0b4e1678507214a006c04c840913aa4d0452042c985921bbc3518c2085a329b43018a60859f08ac52842cb8812026452842c98a02140c61042c18d82028a115ca410d860bdc53694bb14c905ce17c86c30bde4b8442684d32851055e2698e06814b02940ab814f0c6104b608981b280c72f1c031410b8cc2414a084c3fd0be208aa082c01f06aa1894a838606819f04241a780ed00f6042c6148307014602f4082812d005205cc27280ce8573141c85b817f281a01ac8e442ab855628ea0d7c51b035d0ad637f83fc8567083c2f142b18232046c59142af8a923d4a155c6a509610aa619184f485471dc484541418282382a141c40d0506462a148c039081a0f5c1d28283a49206fa13fc5ab24e109a60a38e8a84cf054c0a68e7084c7360c0a38d9084c3187c53c8a53297629c212fcff1079a36fa0f9cddf089235ba02bc05708923a941e881f284a72f0460f80d11661093e26092a084930f449f3424384860f3c67a424399ea0f241e88dc8847f154ca76423d86ea06820bdc17b1f6d08e60e98a968443023418841d383a62974544842f10b641f452684a11501074e0e9809913c1074e0e98221138a08be03d84c30145088611082a51499089e24881108443147c51d81d3152e141c85289c51512361c526421d9fce52dc7f041fd836e198a0f4c6c107d906ce17c81b2839f0c0484141b38d860d9c35185ef077a0a4442541838232300c0bdc32703c905862a9944e82af02940ab889f1b09055e0ab8e6f1cd502b638185e6813306cc0fe939502c2006c04c81cf005e03740dd850303ae07a417c83de813302641a8837103fa14940cb80eb0302139c0bd941d254e1104056831281330d441b881fd0a4a065c075817b01f206cc83d844105da0262056c183015a0aea10dcdd9029a3b2a0fec0a300f606cc26541f7803a0bdc0eb41f3889207520efc3d703bd02a65e3801b803602a20f4c01b10a9027e00d809e83bf006c9a341dd80363d7a0ebc01b1495075600d846c83a7006c54941cf803629d20dfc01b08e506f600d84708377006c50741af803629fa0d3c01b1385068e03d80a2829336740a48e768343141c852808c833f161c7bf41938dd61bb404141798b1a4c620bac6190189050645882370472380a097c5072745047e03d80a324d604bc8f3408d80f6028c261808c8183435c43a87bd037d023600d811f01da01ec0518be501820bb404640c193060504060408d803628e452d845b141e277c54a808d150e292c593817510c2219c62e82930f2e08ba08fc709023e05e20c6c07b056105e600d86b106a5050600d8a5b141e0a045124133803629a208fc01b17bd03b603d80a3098603b208ac115170e1a945ac41158d461aa45ad40ed8036018c03d80a3272a2f9400d8a3913be292c28f8364819f04cc0b6817f09c63852060c01b1472289452d8a95149652ac5434099803628e454a8a4b04362a1a046c01b1472045454a4089a756020a031c07b0146130c00d808914722a5453f8063059a29d428190e910b641f42508a4a80c7006c044849913be147c54a8a390d4a296c1b082fd06822a4c04c8a750a06180c03189290cae3f945254089803641b451c8a25152a03b442d907d0f4229fa03dc08906aa01ec0468089178e033a044c0890182047c0d984df01f228f44e782271469047e08f80c102f228f208fca2d0183030403d808909be03e41a890cb0366047c1a486a5056a291c585829305e60abc3f1411f961a300c437879f0fc62d9a060c11f05fa0304352851706c24b8a08fca5f06921a940a0807b147e274c08f802b0a06294a044c01b1472022403d83512196006c4fb415b8d820db4970409980362a4c01589df06be186c8368a0e8113006c28b808880f701ec04c8bc7142a056c04c81b3178e01ec4e78a2b11c228ca0adc15b01322f1c03d8a2d02f3028451a415b81322f1c03d8a3c823f3c14379409980f6047c04c80cf819e00ba04cc37120f2026208fc01b150e006c4ef8a4b06f245fa067c0dd019e007206ec01b150d033e00d84d71495026600d8a3880f7047c510811f00f6037404c853b031901ee256807b019e06cc06e82a10da21b0408f86b10bf22ff45cf8c191abe07ca08fc07b019e026408f8120826348ec0cb812f86524efa090c5070a4642dc22a817e81bb01ec04c80cf0a0e06cc29182a106ae41b406e845302fe005c097817900e60484098815a831b0d24a8a415b94e2291c28182ef09b504c636082fd2975048625686d10d6217e43608fbf1dba131c0b7872705b24042067c01b144a026400d80cf2811) (ReplayFast.packedGroup 6 0x99c32681e31c6e4c4c7ad805910ae3d1201cc08700fa3d4c01c809f1c6d00e60338e0100723d140008da1010e01f47a9805d019e4edc7aa85732326016a033c0391e8a00046d08087252a016e05d8f56807300046d0808702e201f47a985a500b600e4700802d024a01fc7a7872523ea1f9441281bf05fe4a54207857510ae3d5c7aa8f591eb617b405a4039814e000403e81e1042a36847a985a5007205c400e84c7019e4edc7aa857305fe207c32391fb04aa0c5407180e100e24a02000c03902e2007426084c7010e01f47a983e501ae3d3c03585770b46019c09282ff1c02208440f83a3014e43f432382031e8a00043e5406782e2007426080d700d60f947a78039098e021c03e8f5304d61934133865b1eba3d5429c853f00ce023c10180a31e8a034c70080a700524c4c7ad84b31d4e03d427a84250c1d034e8c587c1071e191c9b78f5a80cf021c1d180d31c023d148c5838f107207da01cc07d1ea605c403385a307ca3d3c00e84c101ae3d34263808704320e8c7008039024a0cdc13386df2519086603e8f5302e2019c1f28f4f0aee00742608f4d010e084c36e86df1eb63d648ff926d1d4e0efc7ab40679e9a05c400e84c700fa08646d0878b1dc900068c58e010002019c03491471d4e3d141ff80130406006c73d82911e990a5e213842b02f905c603e8f5302e20abc7a74171852e0b546d081711e9a01f47a992050dbe3d6216ac07d05a23d4a14bc297037a134214bc07d1ea60b2c04341f785ce3d6203ec07d1b420fbc14b81bd00fa368417e82d51e9a0c8c33d809d03ed0c8e03e8da1245e0bf603e8da107de0a5e04382ad249a3d3a148c1551dc901f603e808707d20b247a78eb10a9639f473f41bd8a863d7203ec05d059e0f8c7a780330522007426381bd0a8e16c47a282051e9a0c8c17e87c90e520a5c03e432387fe006c14bc1591dc906f616782910ba206f41f18f4f0066017403f833b0e461c847ab90fd22b24d4414b82fd063f117411c42978af6443c7aa4291852e380416783e31e9e10340de829122c217747ab859d088e4d440ead17b03a90a4616782971c020f8c7a781bd0ae2161c1488f550ca243647ab42979dca0b3c00e84c7037a0f8c7a78297029a05640a98ea71e9a39ec41380131e8a38dc2d8805707fe102c7aa82b725150a5e01982cf00ba01f400d87230e4a0ffc87e87e505fa07542b88447052d06f616783e31e9e19340ef81bd1eaa16a432141bd8c9a0b3c0ef8f550cd23d5c22381bd22f64d42130c6c304c10c660a68f32862714ac0d7430f9bc60b3c81d430b8a020f0a184c1af13b507d61fb93b3019d01ee00e8521014601ec4db8a57003a148405186c10a46274c285811903ea42ba05ac5b901690c1e0b182388607137c00e407f878e01fa17fc3c70b9507561e381d4837f0f1c0df41bd878e06f217ec3c707490bee1e383c0815b0f6405642f388c202b216cc45901590b5e1eb80ac85a70f5405642d187a602b2167c3d101590b2e1e780ac85930f3405642af879602b2156c3c901590a0e1ed80ac84cf46c4157410580320412131c26704c5015e1e8805681830d84060427f9c8626c2114c223045109de1f18e7e84eb0f54141426f8a0618da0efc03303bd05ee1b0817a80c3018413f419f8cd2067a0bcc5b702f1097e05785ba84a7141c85b8043213d092615689e2848b41b400d4243846e15f412c828d0f0e1e14892864715e106de23a801c8247090c4de862b0036048c23a80ad08ae26d41b3906d135e271c1a58605036e1cfa091c24302461304056824508c226f2122c9bd0132006c83682430246130405689ab0c56422c43888430b92198c4d78605138d048e4da80a30d96026409e86d11356048c76684af10e61d5c84b84491379090e4da801b0132141c4d58239071a09dc4d889bd11c2028a0d7c883048a1a8c28083190fda3cda0ccc5050039064e18082fe82c71724056412988ce02b2073c0ad0ce63c8206dc59122cd030e1dc80ac81233a2478881531b850016002802b8a460072002c02b013200142128435012202b41b980c302524fbc26540c386e6131c042c199032e1bd40098896805700142128435012202b4292802b0b9a036a015c615010a039a002c193000a0dcc061802b035e026409485230a0a471c368819702c60e8c0098373032e03d404880ad08ee05940bf86b1065e514437a843107f2033c2e685d3010506be01580050337026418a412983ee04a20c9c0c30285036e04880ad01b611dc1d6814281b701040a14005812202b423b85d9000a1acc0a140858326528a002c01d0fba024405684770336007428293850c9a176433f818d01461b4412a80db01b209d41378005042602140d781c70d8200248028f9f0ae655020d7c3730c5d066e04880ad031a024405684770bb21a1404c831129ce148c0b2409186e60f1c048801d035e066c266422b8c7e173c974419b803a02442828479270a0dcc0d7819a83f71a7407341af8a464fba0cdc19b0621024601580910376036406d81af0a0a11e49c28191038d06be04c81f68123007429180910376036c1e38373032e4aac0b382b8812300740eb83c70376036c04881af012e0dcc29181970a9642dc21880f505c9075e23c801c83a727cc4fd80a113d502461248090825304a425541bb86e6471c00e41af84be)) (q (ReplayFast.packedGroup 6 0x1b400d8099062e055209ac1bd003a141c8e4817f292e4f1a098c5070a4604c2042c5070a460b9420f80ef026a150404241c5838a00f404c801d042242dc077912100da0782108c475062e006c0118fc8838b007485b80ef00da448409fc6b1027e13048c3807c80db071403687a7282a42da0e2c5232476065c0358329283105560e2815902aa35e20e2cdb302a63a0a0dec01d037a41b404c8063003627a44f582f504da279c4f8829f13f506f604c89e913d60dec1be89fb0d860ef44f9412ba76e033a02dc20704f101662f180290bb500c6018807e807f40bc1648df0805300a412e858d0b16161c2c485d50bae0164043805b007e081c19b807d064e031415391270256194c51d950920f61c1a0d5c31d1e2d04ae1a68dd8807f00a412e80590b0e04ac7fd858920861634043858b203200fc94b87610c8e3eac2ea806901fe071477381aa825706f402c858d04ba021c014858b0b0e1624108876d222a04ac7e54211805209740e2cfc51f2e01a440791a11d763f6425e86d2837b15c42c485870b16097401480590b1a021c11b81bd0eca1e243b086470bae08442ea82390ca643640e28fad1ffa0954132880f05e2059c76541c5851a194c07f8fac837b04ac0e095271fe106ae12a91c12081016e12e80590b16175c02d820702df06f4810405b80b200a412e85d50bae016a095c03f26ce04ac94b8fd7046e410a062cff1059236fa02dc58d010e162c2c4857120423ec4a91803f038a1d842c4904d0b0e411c2c68087035615c4893904b0b5617a438786890bca413a02cc58d0b16161c2ea85d700b6081c0b7801d0472120401e8059018a4e2c29b9199032e449c86f80e304b60a2607b8fea84b7194c7de8f91205e2614733405980b6081c01e85d502de175c014858d0b16161c2c48571224e12041ff8239013a096c0008fef05b601647ce425b8ca63cf48078f9106fa08dc501416f8b0e162400e816f0a86417a0b7c029003a05bc2a1809c82df161c014801d02de150c806416f8baa161c02d82070e0e05bc7dc8fe704aa096c8e0905a82df161c2c5858d00b6081c7dc902b1f1a05bc07f405b803a175c014858d0b1617542a182fd0676016c0f08653059237146d58d9d1be20df411b899123820a243b2405b83c20dfc7fb8f731ba6056402e805a8677150c2c3858b04cd0bf62ea8238842b08546f942db800201ac7e78fc9054e00fc0e287672932445c1cd8e86842b0b24819416f807e2f4202cce511fce3f3c7f78feb007e016202dc03125fe1a62014c029042a00f62a1801c805300a4107858b1ba6161c2c58029205600a42c6858b1ee6175c2ea85870b160d1c014803d00621a643b0864701fe1ee412a91c1205d00f61028fa5040a08e432991271f4d00a62eb82c9007a175c01482fd02de13441078205042a150c6d840298ec200f410a8347041e16342c385d50bae15542b8833b007e4d9c4c881c523660b6c1508d6702de1354a4b804900b613342688507005214dc9fa433b841e369419d91271b4d0cee329823885fb0d1c034803d0c8e03fc7738255042a083c2ea85d7238205bc26885431be100f61a38205041e16342c385890baa175c1a4803d06760bf46d78de90d3201a43b0864701fe3b9c12a91c11bdd0d266bb8d751afa01a401f86990ec2191c07f8ee704aa47046bf433b894600f41a38205041e16342ea857106760ea43e087c90c8e1c549ba8d9f00d203fc77382552382369a1a0c069078908561a38205041e09742c6858b0b0e17542eb8087042a0c9c34c87610c8e0d042eb85d50b1609741078205068e163404382150b0e0c9c34c87610c8e0b246e38fa30f7203fc1a4901a864f0c9c80c434d8592406a1a0cdc71b5a0d0407f834984aa47021a3c20f04ba162c2eb8347066f0cdc7e54347841e162c2eb83470a8607821a3c5d50bae121219dc3ff040a083c12e858d0baa175c2408087067608b49b387610c8e0cdc8938341859236b47768dd886770ffc2408587064e0ffc4244337859236da193c2c91bad0c761648d9685fb0b246d442e7859e365212ec5d50472175c179812914de007422b858b0b0e1754353850507c2175c17985870b160b9c2c685890baa436417e831d04b90c8e28f8d871489097622b843b05e601f4a068207055a01ac13d825d20590c763528a33060a542483d42fd803a154c2ab84c314f6028c36686a30d820ab481842e78bae0bcc5414283855a0b3c6e5416d82da1332056c0ad05060b5c1698dc0815b3fc46df80ad1ff10a0e6de82831fe50b566e28ff705ae400a148c2ad059e374a03ec07d1bb60b2480e426b9b3a0b2479042679bda0b2481542198a3e07da10ac087283e00fc6e3407d80fa0b3c6e7407d85ae01f20fbc2f72281077e0ef82cb055a3c620f1c2c91b8907462ea81d083c33f3c1648dba83bf3c5c1578f22837b0b246ef417182460072085c65f0215029e04d80a6824b0ca4943408982720222069c47b003902ee32f81de816b0c744db40a78bc60182047c2ad1ba1019e80f82c91bb9016e055805a80c30184033407d855a376a033cd95055e3662030c2d105923c6202dc41f07f901660d585ab00c217a43b68e3d0d3638ea01cc0a7234e050c070402d88ea006a000c001037a0072000c0011b4201f47a980870072196c7aa80cf276e38040168f5d0b46) (q (ReplayFast.packedGroup 6 0x1ac434940f1803a024c0f681eb039602340428357044609b40e3831101e206e40a084ef09e20cf413880b1092203d424986d70179050600e826d011a06e40428093062207b40f581cb02821b442f284c12542025402c80cf0a8606d20a0c01d010a0c440e383570a0e4ff400e80bd0a4212fa078c01d010a072c1ab822306620ce407881a0817b062405140ada0160072049c01d010a023418881c70126150c35891872025024e00e83570a0e05fc00e8085011a0c440e3826d0126130405186b1027a461c3418ec081270074042808d0622071c0498357015a41b411181a505a902b600e8085011a0c440e3809306ae088c136850720da06040d280bd015a01d40a0827a8127007404283570a0e063c049817e831f00740d784c1031e06e600e80850489063e00e826d010a04f404680a30622071c0c741af803a072c04283570a0e02540d7817e836b071c06c41af803a00640e580850221068600e83572015066e09e818f8da20626360870d1d8504a609480628247441c00e40b3a30e354c669408d803a3ab417684df01f241b4042812304da018c0c4808d149e0a9451e408d803a09b426f80f91d5a0bb4836806303120e3411c821f0166063c515917f10da0234519418f803a41b4031850309be03e475682ed071a08e410f80b32912218c3ec826f208a29120c4c9e313a20e5c4e741859bda0b3c823416f9b2236740a78dc482d3046c08c8b29035e2c920a0c4d501bd03ee07d8132827f075417d4137a26212ea094c129047104b6261801c823f178c01490dc81530a440b7406380c628c4054806d14a502a603180a91461018e03189d701ba006c1528a4280c7018c04c8a5280c729e40548a3100c6006c08f8a4280c7068c0548a3106ea007452182ef14f2047c00d8063026d02a600e812d015104de4c194cb04b504b61ba82611485047e0b48a708227282c08f8a03142652f400e81130eba218438c86a30bde280208fca13023a028c505812d1396280428f917f219e047a096c01d272a4a04500812d135d047e00e8d871aaa26bc5e389fe823b04745018a0b003a0c4c509411d94020dd400e81a1135e511c5054113834226ba076c01d08f203b488c82ed022606241c6806d0b3229140688a16822703b400e847901ba006c0c280d3043e137c1c6806d0092038c8c386b109aa46ec70f940d029a35aa076c01d08f21c0c036856681bb08bc00e40bf86da02fa06cd007055e3fda065c2af1f9d02fe1f9824c814f078c7fb40918af20702042cbc701d9009626384c1137e05c40518025048a118c601886d210a021405089c6810b2bb4a1c8abc804b05c405186c10a2e148c0128aed035e03e4042885b20fa1fcc37e81e506b24ffa042cd55025e2b5a012c52301461b0400d80a102f6044c91d819701960dcc836827f15a62b1c0128af880eb44ec0148eae80db00745e3801b013201d428d806d0103276c2b689e280db0074036838d047201d410f80b3211621b43eb8081148609bc5274081803a01b41c6823900ea422c437879f0a0e08a41b78bc700360be43618117054651fc174406d80ea146c036801d178e006c04c808506ce1b0c040870113b628844398117031d02363eb826e810b291c040c09901c601d400e8bc70036137c04082390e06027416183050a3602144e88a4f142e1a8c08e40859b0e27ea040c51b0102361c53c89e305be28a2040ca4313a20b7c50b4075803a2f1c00d8099010101b600e8bc70036026403a806d0103276453d8323150501b600e8bc70036146c31c806c80eb189c00e84df020e043c10f850704521aea036ca291442361c50b4015803a2f1c00d8015033a27aa00ac00113910016a35862b21a5000600e807501320004671808c800301d483685230a120ffc04c806d000a20040ec817f017e00540e981b506620204082808503b60c5400080dd0862108c72084c1092a1a3ca844001a95a0cc40fa80cf1eda18cc8a9800126c63f1c2be80a6810b01d4284906d00da001440081d9017e05fc23a842b0a8602640da94ad03c1020603a8509000a05fc40081d9017e06d48dd923b09aa0382002c07500da41b4291850901320ca4196832f23920d54a0e819701020b94042817717fe06e4211830d07fe033c9e18279000a454c8b094770ae2029c05a91870121029e7e28f951f861a5c6d9408186aa026418b80750a12148c836832f0652065c1aa8e7d01de448406c847508f2020404c8233014e047c09b4081883a11ac040413786520d542918197283a071208fc6c70282279206cc35500ea39f41948523032e03bc890941d00da04fa03ac09900ea00740318507023d01d600e80d9025e041c1aa81d9003602640cd81bd042209b411a807524764bb48a88ef71d3a27a409b82e309e63c3a03ac26d0132004c03a825d22a238ac77b825913cd097604c91531e0108460de80d9025e043c1aa81d90a0e026410881310192171c662923c837b0364097810f06aa076428381bd02624efc06485c7238e02ac19a84ba84b729bc53c829f14390846a5691b50fb9036606c801b01321ac418b80230c69074e2838335065e00540bf413585060c9a06cc01d013206f409a94ad0a0e08a41b981310fba074c9df832f01b24a6c05184bb1ea20ad20e9c4c102ab074c0514135837a0074098813500e2071428393bf02ee) (ReplayFast.packedGroup 6 0x4e44e689d901aa274c0a0806d036a0c0c04e89cf00920bb431c89d105261c6c051818f044e02440e589db113200bc78d40d5827227644e681d700c6037400d835d0f420ecc4368875139642143de855913c627244e78503068a0ddc06a93f88273075c03180ed04ca04e49a490810f6e075c06e801b042e177a09cc0ed03ae037400d825901a3034409c426588ae286414c8a5484931aa43528c2e82b709240ad830884c302844ed407d80fa48cc187825d85a20b2c6ed41ab8c7a043201cc0490071031606281aa84b7413c1678df484b30db452a8a83033a0c0485e8a7a84a71b0ca5d424f81ea05040ea4129849e037400d812902fe028c53d94471489093e18f8062849b078c4de40c98c3a03240d2424796da0bc40d7424383ae41b49258288840f081c163827a847b3b3c1698ed2832b06540cb83732895086e10d8ec70592363210dc2cf043508be07a822e84670dc409e422f86060d4426a83b4844701cc06f416d82da0b441678ff8843f068c266421b855a362a0efc1df05960b3c6f341dfa07e0b446ef416d9b7e0b2c6e0415382a60cda062c2ad05cd008e18b80230189054e15682cf1b690046008804103b504d63308274806f003c01b813524660136026816c806f003c01b8dd70596378201bc2cf05a240da007c21f03be00dc0a9812d001e006a096c29701e704040c08eeb00a210ac20d80cd0122155c10d80f3025a12520a9c22f020206040a2815304463bac215841b04360242117c2d11e59088e1688e9483bf077c758854b0349087e01e8dec84370144079909e83ff016407a800d002e02440eb83fd0be644c42aa861d0bc2104c26a41a981ea04fa042c64926e900de01b902305a2372a01bc2af0351000e00181ff007a0abc81a4003810a011c88d8009028a0a2c1ff9285043607fc16580870006087c80080372a5e396a10fc047029e46647664037806e3ebc7ec865d0485086e0428101028a011c04a8019043502160ff8085007a0b446fa41ff828a07fc6f282c9059e409481e8101000605340a98ed11d2e0144077821b9f0a427a0ffc14503fe40f41569025008e086c76880952a5e01bc72f8fb3089216c40018187237e3f7a10dc1ff207a0ab48128047233107fe01e905683c340d41648df4811f449c0f0406780ce0b3c04741f581ea07520f7c06f24a107860f08653007d077e01e826683530b246f0416d80a20692007c12d075e0ec42ab8555002212540074167855e40aa007c1810202003c1fe809080eb01d4085c2af05a2374a048c4f5005b0cbc01640759bce0b24813406b9d920ab47674055812201548cc8075229200f403580ce812307d403a803d01220b1402480cf02461e42048c23d00eb0154085803d012e19d403a84bb29aa033c8cc800f218901d6266867500aa00f40b3821e80ab0244a6a80550cea00f403a81de8273273450c8a2914420d7c0ff407580aa051433a94d5007a025c08581890cd601d4067809b2556005c00c90c509ea05b425b848f03b607bc09c946280eb051409781a50c3a0e04a50918700ea3a4474682d71b0101d60a981471b1d015601e8055043e01ae15b805880ab188402a806b255608ca02ac129007a015474f81a90caa077c2c390dd00ea01642f185b70566000c488890128a60b7478641a9863a365c78b82d104ee3c8a02ac0550123037400d4055825200f402a807500b2178ca2980f704363b2c159814f1ff901560a281890252042c01e8097043e1954111809500aa01bc11e8621045a048c1238087049a168c12781a905520a84048876126a608ba127c2af1f45093680b8fd11f52551472a423d8c4208ce085861c845f03dc0729039055e406a111c03d03ea087ea6a80ce843b0b6403142118afa070c11d87610eca191c41780ff0c5a49da100c285139904360418127021907d602181ed808206920f2c1bf2492517a0e9c58b03a5078e1798238803b08f400e413182620072012c0250039076e129801c83b30ae400e41d5a56a00720e9c24f003904be097801c8243048400e41cb872600720e2c26d003907061c6801c837b076c00e41b983b200720dac21f003906be91d801c834b42dc00e41a1a39200720c7c5210039062629c801c830314dc00e417f898200720a0c703003904fe2a2801c821714fc00e41018a7a007207ac507003903c610e810b0d7a40fa018d45f230600c205ec4470b5204fa059c01d0a0a16cc3d485350c8902367668ebd03ba3882042c2cb05a23772016c01d010a2f1c273817f0302025c016801d0a860cd466c809707d60fa462a814d02b232fc6938013103a47848e392311ac9021600e822f09ce06040bf804909aa46eca4c809708ea1ac4059801a800f0074283835702fe00740038085011a0c5c13680f101ea470c0499267004e00742de808520da02f400d40f5803a021426a81a081e300741ab850702fe007404284d5003a1ce40038093003212440779267003a14842de84be800f007404981eb010a03c407a8007285a04040e58111003a024c07880f5000e50b437585650a420b3428382e08203007437585650a420b341ab85072a3e0b8411a4007803a03c404981eb039602141ab80070d62514411a81112a3d03d600e9107012603c436881eb06ae08d407a800783da04e49cf8201000e007409381010a8619fa07ac493053a)))) (q (q (ReplayFast.packedGroup 6 0xafc027949705520ff48628f510e763b5c76d8edf0c9e0aaa019c0dd003600c47678ea300260fac13180411d92003402f949700664d9c11693c11bf2070c0f3403380623b3c00983eb1b2201740208ec900662aac3b3405f802600c476783eb1b220144769817f0146037400d8ea302b23b1413180411d9232f415082c300e23b7c3b087670db2456488b805f07ea517c1f98515092e42bc24e8da2802700c40098ece80af00c4767800d0bc501460188ecf001a0fa4240403180623b2402880570b160b3c8b38d9080af01441658ed280a300c40208ec88063115c1ce808f00a20ffc03583ef1b2200cc03285d900ba015c018807f1db63ad439081790c8e3ae407f8255016501960358ebf011e0fbc6c880bb1dae0194047806b07de015c6c8406b873a115c035405780ba0224028c057011e0fbc0288056811f027c048808e813f3b4c6fc81351d7d024676986611d7d023e22b823d1da60e7404781bd28cd023e04f8e2280cb3aac76d4057873a115c031840b1dae04a401c80cf0cd2111c76d405188ae01ac165924f1da501061f28ea3004a0f8c76985a307ba3b3c06e8d9104c605640288ec500820ffc0cc83ab00ae04fc711802b00ca04ac8b9909e80cb3b3c8f48ed70cb6498475a82bf01d1010642283b71d6a1644930865b1dad000e10f80f5027e01d400880950032076ca50841f012212dc03280410006415c05a80ca80cb466421f81ec80831adc07a821f002e039c11c8075027e12fc24881db00825034a50952f00de10b405f924b04aa023c73090531da601940c385fd1395023e32e816680cb409c82a8ed31f6a15fc032402d81ba026c89382070485005e0c780dd003e03540de808f002e00b400d807500b2449c3a6803f042a1abc315816504922b6206ac0990e0d023e0a2801f037a005c0168075037a12048368145003e01640b0808f001d034e38680a2819310ac0dc81a506aa03f2061ce8f055e3a6205ec113136e26c405b815e81633dec9108340815f00e406180a2815753e417540a7a2a60c540b640a5888e0ab46e64077801a01dc942843b278a09049d64077801a0f8c03b408987fe02f2041d06d295901de2e685d300ed02060bf809a80f306dc04d40778332020c29a86110bb901ce119831480e315e43434061a09200f4832405b8332075201cc039001a037407a805b03aa0094266405b807200340de80dd00b6093c09e86d103d2028c1588ee080b7016c01c800d037a03d40ea80a3256221cc3ab938904c22cea02dc039001a06f407a8b2b03aa028c0c18c18807303744de8a8300720c0453d8253148900e60a08a54805b03d4079804d015a18740be843d0341005e006823880271204006c017001a026406980dd03ae006c009819301da00f403c8311014d005e00680f50056075c06980dd025e041c087909f099a050c02d93e1035e04c4199803900e601da009c0dd01a6003400f8099007a004c0978060802700f403880dd01a60034016809901ea00ac0eb8013289613345b680170975004e03880dd001a03d401581d700262db40cb813117fe0ccc835823500e6044403bc00d00020374069801f082619dc9de401381ea004c8e8407181ba034c00680f5005606ec0d786ad0242012402d84cc80c30c440e38dc480b700b407a80eb026d007e0ec8043087e54bc0d7401789de00ac06e80af0c1a183c86285650aaa157433e85e1002e038417880710d9e12fc1608df4802f18342f9860f06e6097c02d8205034e3712006c08103820034080801f0102005c0248061226202ac0c8800680c3020406a80ed01ba034c26681010302024424784b7007a018418a80750cee0292030c08101aa007c016800d03ae04041148017234e012406e81810552034c26693f50122123c0bb80ed00ee0cc40588089002a08fc0c58060811300f407680d50102034c0e881ab0cee01d203bc2bb04fa18240e88126802f003406e80d3099a02040eb810104520604016801f01da06e41948355292e1ac406f801701220aa4247804f00ee19b413e407784fa19c42cd8126802f003400f80dd03720d54a4b80df065202040eb8108801b007c06a80810192005c0eb807709de3d441fe90c50aba003400c8101030200f406980dd213e07fc33e4077801a006400b8101030200b40eb80d301ba024415484cd213e12ec24793c100ee185c0f8812701110326006801702020604016801f01da035406e81d701a6088c06486710c1e018408682a9236a4ef400a40c9801a00640808181007a00b400f80ed01aa02040eb80d301ba032404882a9099a427c25b848f236a185c044822b062a454c053410d801a006484f40c9802e06040eb80d307fa15742b284ef21820374367914a814b08ac014810c803f04040c0802d024a035406e81d7003603240be812f002e007c05584f502760c44052413b897204ea092c0dd23ca035406e81d70036029406e812f062103b60eb80d303950356076866d02020374069809b0102075c06a94a10452104c00340d581020374069809b058e03540f581250371035608080dd01a60352076c1010102037406982c704f601bc06ad2a9281a05f205fc0cb1fc1020606e81d70036115c03180d5010203b40ce8a19017e2952040c1d7010104e626c886c8103276428d80dd0102006a06ac1d700c603d406e801b01a6) (q (ReplayFast.packedGroup 6 0x56012811b02f6009417c811b06b619344508a8b084251f40b9851704624e044c5804b068a21b44378295230e1a840fb84dd0b4a42143a7812f05fe520c07c8821103e208c034815d24d2191c8ac87e50bfe17a49ae82fb037e1de2008c21b097a019a007c00f031e028a007c00f031e00ac00a400f831e068c0c780a3002201ec0078245004d003e008800f031e028c0158119027a1b440d386c11d8500460c780a3005601ec09c92b0801f063c26680230032003400085d90052003c00085d9001a048c270861d103a03e411282ed031e028c015812b0312080c04581910126461c0ad8e68801f062400c800d004600042ec80290066003c7958f3303ba38ca007c019000217640068025004600a401c84e1001e036c9db804d03e64744010400f803200042ec800d019e004400c800d031e008c00085d900520094067820901ae1934270800f213e0414110400f801e0414a8386b1230e0ffc82681e52065003e0c780a3005609cc386800e806700343118038805300ac27091732962427c9db94668033063c015813d004606240c0803302c2063c23586cd221e028c00780b905da063c051802b003200a423140198472063c0518119006a00648254035805608e431589d88067063c051906d0252391415b86cd04ad008e011802b031e04f2014c02700f5008e0c48022804f52f44df830b138d008e01181b709c213ac21b83e30d0a138427581b7086e0f8c07882388047006c0c780a300560c4409780f902d206240074019825241b403d802b033a276406089ca802b1b04004c00901a6004a004c6d101ba04f40118ecd1d7a00541ff8009015e3af47668009000219341ba81bf0bb21f9c3c6801904aa0a3a004c2390cc2196432f8ed11db242fc004402381ba04f401e800e802b037409e86d1002a3af47668ed10cc208e40e080199da2038c04640158da2037409e8ecd002a00642ec80ae8033037409e86d104723af432c865f1db2067c00440158da2037409e8ecd0252000601481c1002a0d5401c80190002087406e800d062e009c35881151ffd005600080190c2600e410e80dd0136006c0068015004500060bf80a301ba006400d8001062a454c0cd401981ba0554040815502fe00a40aa818f001a025c0198019000612e4054832124ca18fc3404019806a055401482cd0072003433a866f006e01dc01d801902a608dc089403b809a074a01ac5570abe1784019c00d01ba029a016c02d1b8d00c63618a46805b111c6e64029800200a40a0809d001a03741818171049e0d4405180f9072201cc0b4800e805300e406e8029139227ac0ce8245017900a601480e30072037471480b701a22722014c08300722724071800d01ba006c0688e2d043a05fc05194231391005600a80c4802f05fc00b4021829a003a00cc087059e0292001c0dd005200cc01680030032003c7998021035e54bc015819480430b1c0104019801a0c1a001c02d006600c4014800f028a00d400180e7028e030a001c09b001a010c9548019043e063c08883050586076c00180c7090100d60168031001e03640a780e6805b00a40078035005a051404d820f0076052c0a78e76807709a478a402d806600a406e8181048e003404d820f013a00b400d40358052037401a801b0136083c02180332a5e00340d7809d005900d601480dd0136083c1068043006654bc0f7800d0062003c0d7809d0c3e027478a8fa11fee3f247b38e53047255140c3828713a500ce0fa821e8063037494280290062011c04d80952a5e01bc019820f007600d4775805b106900ee01480472132025201ac035059639747498fb1209a021c7ed80850f5500d682a8e611f6a3e2474c8fe126ea16c491140338052011c04a806f01364a149268212806300a4023812d076100a601481010066154c01880f303f205f2018c07500520374018800d0472449c01f862b137900c601985530abe00a4006800f0062042c01a811f224e16dc13581e1007e05346e9816f1b624c8493184b3035a0b8c0228dab042a02c43b685830d120caa019c029001a01640198074806b0c646f3402180423982019c0290302037404b80f30062032400d4031801e098c0a44029805217040ef4029801e00a46f380330052379c0188ddf1cfe0a42018c0291bce016432680411bbe025c0cc82910a96499401880af02a2360c10584b7031e07ec6d584f5030a36ec340803b07f2556401a40418052379c00780dd003600cc02c8ddf012e02bc148818f03f6162c932803124664a14a7c818502ea36ac6b4823b0f322b1c56086a31be500ce6ef85b70b6616d46d88df104b60b8c22384b3016100a604b800f059e40fc054854b1d261b5413b8029209e00c42db8b911f6100c640180af031e07ec05584be8053025c13b858b01ba2c7c2da811f015e063c0fd84b7086248cc94290471c2605d4043823b0f322b1c56086a32099004e06e8170801f00cc76980311d9e004c0db83ff001a01046c88057059200a47648eb1100610a489380cd1bf216dc0078edb00a63ae41088eb4808303740198ed3002600c47678079041e3b140db8ebf001a06048938ea3013a3b6c1be810316da081a019c0311d9e004c0db8cbf01ba060415780c91d91004e0188ecf00260144769800d197e03740c0810107d6006c7518d9104c6056476280331d6a) (ReplayFast.packedGroup 4 0xa1c0e740138026026400ac0dd000228fc00c823914aa204c4378719000228fc00a8238803306340bf89b70146511c52b4015834e058c0b54013a0da000406e82390226004c4e989d913a20024409862b13c605fc438860503c6058c5bd4013801e00040cc8013036e05fc09f80090e0d004e0898015002600041b6823902c600645278a450696181431581e303f9006617c8c26802b26dc51f811700310026160800880230d9c10c400d86ce07da005c0ad001606e2000c001001a037400a89b50022187c51f8361148e028421786a3217a028c430819d02fe1c644e886e9003e170412e80cf02da1ac415e85948023003c0084015949e000600780010023050400681a88003008c17b80dd0002271c36194bb137d000601180dd0002028c00a84cc8003008c17b800115161b0c01089e30022461c07d8a3c802305fc00680dd003e2a2c097810f028628a401c87a1002221d483687bd0536044a008c063039600bc062801100ce1f0c0a6802c804306749a04001801e008c1a2800d05ee000407a813f02fe0094018825113b6009c8c38355025e06e40878143144200e49f0829f06660a04089906d0041009e17b81570809009601182f704a5008e06e89b7034e297c52b86a30d8604cc1de80f9067e02b2010c0550825006652b81b314bd))) (q (ReplayFast.packedGroup 3 0x262c28b8fb7009613742468325063606c42e185c5001a21c414286570cba03fc2f58550801f003c4f18005003606740e4400f801e044c0e2800705821b440008005025203dc0728060801f0004002801b060208e414383432106001c0514005801e0004009837503320014003821f036e1c1c09f40078002005a002c001000a004411c816300260374003824d137a0734836824a800f00040028239002600840ce906d022611fc52240058002004411c8163002603744d589d90602078c06080050226080400380c721da2722008c17f01460374009906d023a00041a18239050e00644d580111369006600083430472) (q (ReplayFast.packedGroup 2 0x6d403680490d62461c117807c8007000406e800500060c0c1a8806d01de002a000c0150002001c11c80050716216c83e946b1489001e000800d0146001400e801b060208e4031800f068a348c43387bd186a0674a1e800713b500360008005003a006c0068238801f0074007400d82360d6c180823128fa) (ReplayFast.packedGroup 0 0xc0bf800101320022001c003007a001400080dd0606)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36234 : (runProg 6 (evenMask 217) (s36234,get4 s36234 0) p36234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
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
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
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
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h35 h44 h60 h63 h64 h72 h78 h80 h88 h91 h103 h106 h108 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u99 := (R u35 Z1765 35)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s36234 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3739,Z7710,(R u1 Z3 1)⟩,⟨Z1019,(R (R (R Z4801 u8 8) u72 72) u91 91),Z1019,Z1019⟩,⟨Z1925,(R (R Z5661 u91 91) u126 126),Z1925,Z1925⟩,⟨Z2743,(R Z6947 u88 88),Z2743,Z2743⟩⟩,⟨⟨(R Z165 u20 20),(R (R (R Z3986 u8 8) u20 20) u72 72),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1203,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1203,Z1203⟩,⟨(R (R Z2079 u72 72) u103 103),Z6132,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R Z2890 u88 88),Z7209,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z483,(R Z4280 u20 20),Z483,Z483⟩,⟨(R u60 Z1432 60),(R Z5045 u126 126),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2335 45),Z6440,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7423 u80 80) u88 88),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4574,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R Z1629 u64 64),(R (R Z5388 u20 20) u126 126),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2531 49),Z6761,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3540,Z7552,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3794,(R Z7747 u64 64),(R u65 Z29 65)⟩,⟨Z1065,(R (R (R Z4819 u8 8) u72 72) u106 106),Z1065,Z1065⟩,⟨Z1956,(R Z5754 u106 106),Z1956,Z1956⟩,⟨(R Z2784 u126 126),Z7066,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4021 u8 8) u72 72) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1307,(R Z4929 u103 103),Z1307,Z1307⟩,⟨Z2155,Z6224,Z2155,Z2155⟩,⟨(R u60 Z2957 60),(R Z7305 u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z530,Z4350,Z530,Z530⟩,⟨(R u29 Z1473 29),(R Z5249 u91 91),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2409 109),Z6520,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3351,(R (R Z7452 u64 64) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z787,Z4680,Z787,Z787⟩,⟨Z1732,Z5464,Z1732,Z1732⟩,⟨(R u49 Z2577 49),(R Z6794 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3578,(R Z7587 u64 64),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3827,Z7808,(R u65 Z62 65)⟩,⟨Z1127,(R (R (R Z4839 u8 8) u72 72) u91 91),Z1127,Z1127⟩,⟨Z1976,Z5980,Z1976,Z1976⟩,⟨(R (R Z2834 u103 103) u127 127),Z7091,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u78 Z290 78),Z4080,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1348,(R Z4959 u106 106),Z1348,Z1348⟩,⟨(R u108 Z2273 108),(R Z6296 u80 80),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7350,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R Z563 u91 91),(R Z4414 u126 126),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u29 Z1501 29),(R Z5313 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2475,(R Z6628 u64 64),Z2475,Z2475⟩,⟨Z3386,(R (R Z7487 u64 64) u80 80),Z3386,Z3386⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4745 u8 8) u72 72),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u35 (R Z1788 u33 33) 35),Z5542,(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,⟨Z2628,Z6833,Z2628,Z2628⟩,⟨Z3632,(R Z7631 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3876,(R Z7848 u64 64),(R u1 Z100 1)⟩,⟨Z1161,(R (R Z4859 u8 8) u72 72),Z1161,Z1161⟩,⟨Z2036,Z6060,Z2036,Z2036⟩,⟨Z2859,(R Z7162 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4224 u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1377,(R Z4992 u91 91),Z1377,Z1377⟩,⟨(R u109 Z2313 109),Z6364,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z7397 u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z594,(R Z4480 u91 91),Z594,Z594⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5354 u20 20) u91 91),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2513 113),Z6704,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3488,Z7514,Z3488,Z3488⟩⟩,⟨⟨Z936,(R (R Z4780 u8 8) u72 72),Z936,Z936⟩,⟨Z1857,Z5598,Z1857,Z1857⟩,⟨(R Z2678 u124 124),Z6869,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3689,(R (R Z7677 u64 64) u88 88),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3759,Z7724,(R u1 Z12 1)⟩,⟨Z1029,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1029,Z1029⟩,⟨Z1935,(R Z5668 u91 91),Z1935,Z1935⟩,⟨Z2752,Z6956,Z2752,Z2752⟩⟩,⟨⟨Z176,(R (R Z3994 u8 8) u72 72),Z176,Z176⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R (R Z4885 u8 8) u72 72) u106 106),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u45 Z2089 45),Z6156,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u49 Z2895 49),Z7245,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4288 u20 20) u106 106),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1453,(R Z5194 u20 20),Z1453,Z1453⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6456 u88 88),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R Z7432 u80 80) u88 88),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z733,Z4606,Z733,Z733⟩,⟨Z1639,Z5421,Z1639,Z1639⟩,⟨(R u113 Z2550 113),Z6768,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3547,(R Z7556 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3803,Z7761,(R u65 Z34 65)⟩,⟨(R u93 Z1082 93),(R (R (R Z4824 u8 8) u72 72) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1962,(R (R Z5772 u106 106) u126 126),Z1962,Z1962⟩,⟨(R u63 Z2789 63),(R (R Z7070 u80 80) u88 88),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4028 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1323,(R Z4935 u126 126),Z1323,Z1323⟩,⟨(R Z2160 u44 44),Z6240,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u60 Z2962 60),Z7309,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z536,(R Z4364 u126 126),Z536,Z536⟩,⟨(R u93 Z1484 93),(R (R Z5256 u91 91) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2435,Z6540,Z2435,Z2435⟩,⟨Z3359,(R Z7466 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z802 u8 8),(R Z4716 u126 126),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R Z1737 u33 33),(R (R Z5492 u106 106) u126 126),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 (R u35 Z2587 35) 49),Z6803,(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩,⟨Z3586,Z7606,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,Z7813,(R u65 Z66 65)⟩,⟨(R Z1142 u88 88),(R (R (R Z4843 u8 8) u72 72) u91 91),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u35 Z1984 35),Z6000,(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7105,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R Z296 u72 72),Z4196,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1353,(R Z4967 u91 91),Z1353,Z1353⟩,⟨(R (R u108 (R Z2289 u106 106) 108) u124 124),(R Z6312 u80 80),(R (R u108 (R Z2289 u106 106) 108) u124 124),(R (R u108 (R Z2289 u106 106) 108) u124 124)⟩,⟨Z3015,(R Z7361 u64 64),Z3015,Z3015⟩⟩,⟨⟨Z567,Z4430,Z567,Z567⟩,⟨(R u29 Z1507 29),(R Z5318 u20 20),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2491 49),Z6668,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3422,Z7493,Z3422,Z3422⟩⟩,⟨⟨Z920,(R (R (R Z4768 u8 8) u20 20) u72 72),Z920,Z920⟩,⟨(R u35 Z1819 35),Z5547,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u60 Z2645 60),Z6842,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3641,(R (R Z7642 u64 64) u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3880,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨Z1174,(R (R Z4863 u8 8) u72 72),Z1174,Z1174⟩,⟨Z2044,Z6084,Z2044,Z2044⟩,⟨Z2867,(R Z7171 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z406,(R Z4246 u126 126),Z406,Z406⟩,⟨Z1384,(R (R Z5000 u91 91) u126 126),Z1384,Z1384⟩,⟨(R u109 Z2318 109),Z6384,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7401 u80 80),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4506 u91 91) u126 126),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u29 Z1567 29),(R Z5363 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2517 113),(R Z6730 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3496,Z7523,Z3496,Z3496⟩⟩,⟨⟨Z962,(R (R (R (R Z4787 u8 8) u20 20) u72 72) u91 91),Z962,Z962⟩,⟨(R u108 Z1861 108),(R Z5609 u103 103),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u49 Z2682 49),Z6875,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3707,(R Z7683 u88 88),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,Z7730,(R u65 Z21 65)⟩,⟨(R Z1036 u88 88),(R (R Z4809 u8 8) u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1942,(R (R Z5681 u91 91) u103 103),Z1942,Z1942⟩,⟨Z2763,Z7011,Z2763,Z2763⟩⟩,⟨⟨Z187,(R (R (R Z4004 u8 8) u72 72) u91 91),Z187,Z187⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R (R Z4892 u8 8) u72 72) u126 126),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u109 Z2122 109),Z6184,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2928 113),Z7269,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z509 u106 106),Z4314,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R (R Z1462 u91 91) u124 124),Z5212,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6480 u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3319,(R Z7441 u80 80),Z3319,Z3319⟩⟩,⟨⟨Z767,(R (R Z4624 u103 103) u106 106),Z767,Z767⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5436 u106 106),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2554 113),(R Z6778 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3559,(R Z7563 u64 64),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3816,Z7766,(R u1 Z38 1)⟩,⟨Z1099,(R (R Z4829 u8 8) u72 72),Z1099,Z1099⟩,⟨Z1968,(R (R Z5845 u106 106) u126 126),Z1968,Z1968⟩,⟨(R u63 Z2801 63),(R Z7080 u80 80),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z4036 u8 8) u72 72),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1335,(R Z4942 u20 20),Z1335,Z1335⟩,⟨(R u35 Z2207 35),Z6256,(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z7316,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z545,Z4378,Z545,Z545⟩,⟨(R u93 Z1489 93),Z5268,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2459 u64 64),Z6560,(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3370,(R Z7477 u80 80),Z3370,Z3370⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4737 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1760 u106 106),(R Z5523 u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 (R u35 Z2591 35) 49),(R Z6817 u64 64),(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩,⟨Z3595,(R Z7611 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,Z7835,(R u65 Z70 65)⟩,⟨Z1146,(R (R Z4849 u8 8) u72 72),Z1146,Z1146⟩,⟨(R u35 Z1994 35),Z6020,(R u35 Z1994 35),(R u35 Z1994 35)⟩,⟨Z2843,(R (R Z7117 u64 64) u88 88),Z2843,Z2843⟩⟩,⟨⟨Z320,(R Z4206 u91 91),Z320,Z320⟩,⟨Z1357,Z4975,Z1357,Z1357⟩,⟨(R (R u108 (R Z2294 u106 106) 108) u124 124),(R Z6336 u80 80),(R (R u108 (R Z2294 u106 106) 108) u124 124),(R (R u108 (R Z2294 u106 106) 108) u124 124)⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),Z7386,(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z573,(R Z4440 u103 103),Z573,Z573⟩,⟨(R u93 (R u78 Z1529 78) 93),(R (R Z5338 u20 20) u126 126),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6680,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,⟨Z3460,(R Z7504 u88 88),Z3460,Z3460⟩⟩,⟨⟨Z924,(R (R (R Z4772 u8 8) u72 72) u91 91),Z924,Z924⟩,⟨(R u35 Z1825 35),(R Z5562 u103 103),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨Z2664,Z6846,Z2664,Z2664⟩,⟨Z3647,(R Z7661 u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3884,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1191,(R (R (R Z4869 u8 8) u72 72) u106 106),Z1191,Z1191⟩,⟨(R Z2055 u8 8),(R Z6100 u64 64),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2872,(R Z7187 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z440 65),(R Z4258 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1416,(R Z5019 u126 126),Z1416,Z1416⟩,⟨(R u109 Z2323 109),(R Z6400 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7409 u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4526 u106 106),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u93 Z1582 93),(R (R Z5374 u20 20) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2522,Z6748,Z2522,Z2522⟩,⟨Z3503,Z7529,Z3503,Z3503⟩⟩,⟨⟨Z981,(R (R (R (R Z4791 u8 8) u20 20) u72 72) u103 103),Z981,Z981⟩,⟨(R Z1867 u99 99),(R Z5615 u126 126),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u113 Z2719 113),(R Z6880 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3715,Z7689,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3773,Z7743,(R u65 Z25 65)⟩,⟨(R Z1041 u88 88),(R (R Z4815 u8 8) u72 72),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1949,(R (R Z5725 u103 103) u106 106),Z1949,Z1949⟩,⟨Z2776,Z7039,Z2776,Z2776⟩⟩,⟨⟨Z191,(R (R Z4014 u8 8) u72 72),Z191,Z191⟩,⟨(R u93 Z1286 93),(R Z4921 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2145,Z6204,Z2145,Z2145⟩,⟨(R u60 Z2949 60),(R Z7282 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z519,Z4328,Z519,Z519⟩,⟨(R u29 Z1468 29),(R Z5227 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2395 45),Z6496,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3333,(R Z7447 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z4644 u103 103) u126 126),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5447 u91 91) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),(R Z6787 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3570,(R Z7575 u88 88),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,Z7804,(R u1 Z42 1)⟩,⟨Z1111,(R (R Z4833 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1972,Z5960,Z1972,Z1972⟩,⟨(R u63 Z2807 63),Z7084,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4058 u20 20),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1344,Z4953,Z1344,Z1344⟩,⟨(R u108 Z2219 108),Z6284,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7331 u64 64),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z559 u91 91),(R Z4392 u103 103),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1495 93),(R Z5286 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u108 Z2467 108),Z6612,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3378,(R (R Z7482 u64 64) u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4741 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u35 Z1770 35),(R Z5527 u91 91),(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u113 Z2612 113),(R Z6826 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3615,(R Z7626 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,Z7844,(R u1 Z90 1)⟩,⟨Z1154,(R (R Z4853 u8 8) u72 72),Z1154,Z1154⟩,⟨Z2031,(R Z6044 u80 80),Z2031,Z2031⟩,⟨Z2850,Z7148,Z2850,Z2850⟩⟩,⟨⟨Z340,Z4216,Z340,Z340⟩,⟨Z1368,(R Z4983 u103 103),Z1368,Z1368⟩,⟨(R u45 Z2303 45),(R (R Z6348 u64 64) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3054 60),Z7393,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z582,(R Z4462 u126 126),Z582,Z582⟩,⟨Z1553,(R (R Z5345 u20 20) u106 106),Z1553,Z1553⟩,⟨(R u113 Z2509 113),Z6692,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3469,(R Z7509 u88 88),Z3469,Z3469⟩⟩,⟨⟨Z931,(R (R (R Z4776 u8 8) u72 72) u103 103),Z931,Z931⟩,⟨Z1834,(R Z5582 u126 126),Z1834,Z1834⟩,⟨Z2673,Z6859,Z2673,Z2673⟩,⟨Z3675,(R Z7665 u88 88),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3974 u8 8) u72 72),Z141,Z141⟩,⟨(R Z1196 u88 88),(R (R (R Z4874 u8 8) u72 72) u126 126),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2070,Z6116,Z2070,Z2070⟩,⟨Z2880,Z7202,Z2880,Z2880⟩⟩,⟨⟨Z459,(R Z4273 u20 20),Z459,Z459⟩,⟨(R u60 Z1423 60),(R (R Z5034 u103 103) u126 126),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2330 45),Z6420,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7415 u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u78 Z715 78),(R Z4558 u103 103),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1614,(R (R Z5380 u20 20) u126 126),Z1614,Z1614⟩,⟨(R u49 Z2526 49),(R Z6752 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3527,Z7542,Z3527,Z3527⟩⟩,⟨⟨(R Z986 u91 91),(R (R (R Z4795 u8 8) u20 20) u72 72),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u109 Z1905 109),(R Z5654 u91 91),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2736,(R Z6931 u64 64),Z2736,Z2736⟩,⟨Z3733,Z7706,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3741,(R Z7711 u64 64),(R u1 Z4 1)⟩,⟨Z1023,(R (R Z4802 u8 8) u72 72),Z1023,Z1023⟩,⟨Z1927,(R (R Z5664 u91 91) u103 103),Z1927,Z1927⟩,⟨Z2748,Z6948,Z2748,Z2748⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),(R (R (R Z3988 u8 8) u20 20) u72 72),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1205,(R (R (R (R Z4881 u8 8) u72 72) u103 103) u126 126),Z1205,Z1205⟩,⟨(R (R Z2080 u72 72) u103 103),Z6140,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R Z2891 u88 88),(R Z7227 u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4282 u20 20) u103 103),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1434 u20 20),Z5047,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 Z2337 45),Z6444,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3310,(R (R Z7426 u80 80) u88 88),Z3310,Z3310⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4576,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R Z1630 u64 64),(R (R Z5393 u20 20) u103 103),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u49 Z2532 49),(R Z6763 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3543,Z7553,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3795,Z7754,(R u65 Z30 65)⟩,⟨(R u93 Z1070 93),(R (R Z4820 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1957,(R Z5764 u103 103),Z1957,Z1957⟩,⟨(R Z2785 u126 126),(R Z7067 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4022 u8 8) u72 72) u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1309,(R Z4930 u106 106),Z1309,Z1309⟩,⟨Z2156,Z6228,Z2156,Z2156⟩,⟨(R u60 Z2958 60),(R (R Z7306 u64 64) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z531,Z4354,Z531,Z531⟩,⟨(R u29 Z1475 29),(R (R Z5250 u91 91) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2412 109),Z6524,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3352,(R Z7462 u80 80),Z3352,Z3352⟩⟩,⟨⟨Z796,(R Z4686 u126 126),Z796,Z796⟩,⟨(R Z1733 u33 33),(R Z5465 u103 103),(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u49 (R u35 Z2578 35) 49),Z6798,(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩,⟨Z3579,Z7589,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,Z7809,(R u65 Z63 65)⟩,⟨Z1128,(R (R (R Z4840 u8 8) u72 72) u91 91),Z1128,Z1128⟩,⟨(R u35 Z1978 35),(R Z5984 u88 88),(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨(R Z2835 u127 127),Z7092,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u78 Z291 78),Z4100,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1349,Z4960,Z1349,Z1349⟩,⟨(R u108 Z2275 108),(R Z6300 u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7351,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R Z564 u91 91),(R Z4422 u91 91),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u29 Z1502 29),(R Z5314 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u108 Z2478 108),Z6656,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3388,(R (R Z7488 u64 64) u80 80),Z3388,Z3388⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4746 u8 8) u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u35 (R Z1789 u33 33) 35),(R Z5543 u103 103),(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u60 Z2633 60),Z6836,(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3633,(R Z7633 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3877,Z7849,(R u35 (R u1 Z101 1) 35)⟩,⟨Z1165,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1165,Z1165⟩,⟨Z2038,Z6064,Z2038,Z2038⟩,⟨(R Z2861 u64 64),Z7165,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4226 u106 106),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1380,(R (R Z4994 u91 91) u103 103),Z1380,Z1380⟩,⟨(R u109 Z2314 109),Z6369,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7398 u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4486 u91 91) u106 106),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u29 Z1564 29),(R (R (R Z5355 u20 20) u91 91) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2514 113),(R Z6708 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3489,Z7516,Z3489,Z3489⟩⟩,⟨⟨(R Z957 u20 20),(R (R (R Z4782 u8 8) u72 72) u126 126),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u108 Z1858 108),(R Z5601 u106 106),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2679 u124 124),Z6871,(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3690,(R Z7679 u88 88),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3760,Z7725,(R (R u1 Z18 1) u33 33)⟩,⟨Z1030,(R (R (R Z4806 u8 8) u72 72) u106 106),Z1030,Z1030⟩,⟨Z1936,(R (R Z5670 u91 91) u126 126),Z1936,Z1936⟩,⟨Z2754,(R Z6971 u88 88),Z2754,Z2754⟩⟩,⟨⟨Z177,(R (R Z3996 u8 8) u72 72),Z177,Z177⟩,⟨(R Z1223 u20 20),(R (R (R (R Z4887 u8 8) u72 72) u106 106) u126 126),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u45 Z2090 45),Z6164,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2916 u61 61),(R Z7247 u64 64),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u78 Z497 78),(R Z4300 u20 20),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1456,(R (R Z5201 u20 20) u106 106),Z1456,Z1456⟩,⟨Z2382,(R Z6464 u88 88),Z2382,Z2382⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R (R Z7433 u64 64) u80 80) u88 88),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z747,Z4608,Z747,Z747⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5423 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2551 113),Z6769,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3550,Z7559,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z35,Z3806,(R Z7762 u64 64),Z35⟩,⟨(R u93 Z1083 93),(R (R (R Z4826 u8 8) u72 72) u91 91),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1963,(R Z5797 u106 106),Z1963,Z1963⟩,⟨(R u63 Z2795 63),(R Z7071 u80 80),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4030 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1327,(R Z4938 u20 20),Z1327,Z1327⟩,⟨(R Z2162 u44 44),Z6244,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2965,Z7310,Z2965,Z2965⟩⟩,⟨⟨Z539,Z4370,Z539,Z539⟩,⟨(R u93 Z1485 93),(R Z5260 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2450,Z6548,Z2450,Z2450⟩,⟨Z3365,(R (R Z7467 u64 64) u80 80),Z3365,Z3365⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4734 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1750,Z5511,Z1750,Z1750⟩,⟨(R u49 Z2588 49),(R Z6805 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3589,Z7607,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3858,(R Z7814 u64 64),(R u65 Z67 65)⟩,⟨(R Z1143 u88 88),(R (R (R Z4844 u8 8) u72 72) u91 91),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1987,Z6008,Z1987,Z1987⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7106 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z300,Z4198,Z300,Z300⟩,⟨Z1354,(R Z4971 u103 103),Z1354,Z1354⟩,⟨(R (R u108 (R Z2291 u106 106) 108) u124 124),(R Z6320 u80 80),(R (R u108 (R Z2291 u106 106) 108) u124 124),(R (R u108 (R Z2291 u106 106) 108) u124 124)⟩,⟨(R u63 Z3018 63),Z7373,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z568,Z4432,Z568,Z568⟩,⟨(R u29 Z1509 29),(R (R Z5328 u20 20) u91 91),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2494 49),(R Z6672 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3424,Z7495,Z3424,Z3424⟩⟩,⟨⟨Z921,(R (R Z4769 u8 8) u72 72),Z921,Z921⟩,⟨(R u35 Z1821 35),(R Z5549 u126 126),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R Z2651 u20 20),Z6843,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3642,(R Z7644 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1186,(R (R Z4864 u8 8) u72 72),Z1186,Z1186⟩,⟨Z2051,Z6088,Z2051,Z2051⟩,⟨Z2868,(R Z7173 u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u1 Z408 1),(R Z4248 u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1385,Z5002,Z1385,Z1385⟩,⟨(R u109 Z2319 109),Z6388,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7403 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z605,(R (R Z4508 u91 91) u126 126),Z605,Z605⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5364 u20 20),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2518 113),Z6745,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3498,Z7525,Z3498,Z3498⟩⟩,⟨⟨Z968,(R (R (R Z4788 u8 8) u20 20) u72 72),Z968,Z968⟩,⟨(R u108 Z1862 108),(R Z5610 u106 106),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2705 u61 61),Z6876,(R Z2705 u61 61),(R Z2705 u61 61)⟩,⟨Z3708,(R (R Z7684 u64 64) u88 88),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3765,(R Z7731 u64 64),(R u65 Z22 65)⟩,⟨(R Z1037 u88 88),(R (R (R Z4811 u8 8) u72 72) u126 126),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1943,(R Z5693 u91 91),Z1943,Z1943⟩,⟨Z2764,(R Z7015 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R Z188 u72 72),(R (R Z4006 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u29 Z1255 29),(R (R Z4894 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2128 109),(R Z6188 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2942,(R Z7271 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z512,Z4318,Z512,Z512⟩,⟨(R (R Z1463 u91 91) u124 124),(R Z5214 u103 103),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u45 Z2386 45),(R Z6484 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3320,(R Z7442 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z4628 u103 103),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5443 u91 91),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),(R Z6782 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3563,(R Z7565 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3818,(R Z7767 u64 64),(R u1 Z39 1)⟩,⟨Z1106,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1106,Z1106⟩,⟨Z1969,(R (R Z5848 u106 106) u126 126),Z1969,Z1969⟩,⟨(R u63 Z2802 63),(R (R Z7081 u64 64) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z247,(R (R (R Z4042 u8 8) u72 72) u126 126),Z247,Z247⟩,⟨Z1336,(R (R Z4944 u20 20) u103 103),Z1336,Z1336⟩,⟨(R u35 Z2209 35),Z6272,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨(R (R Z2996 u106 106) u124 124),Z7318,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z547,Z4382,Z547,Z547⟩,⟨(R u93 Z1490 93),(R Z5269 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2460 u44 44) u64 64),Z6564,(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3372,(R (R Z7478 u64 64) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4738 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1761,(R (R Z5524 u91 91) u103 103),Z1761,Z1761⟩,⟨(R u113 Z2602 113),(R Z6818 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3596,Z7621,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3863,(R Z7836 u64 64),(R u65 Z71 65)⟩,⟨(R Z1147 u88 88),(R (R Z4850 u8 8) u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u35 Z1996 35),Z6024,(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨Z2844,(R Z7127 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R Z322 u8 8),(R Z4208 u91 91),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1358,(R Z4977 u126 126),Z1358,Z1358⟩,⟨(R u45 Z2297 45),(R Z6340 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3049 u91 91) u124 124),(R Z7387 u64 64),(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨Z576,(R Z4444 u106 106),Z576,Z576⟩,⟨(R u93 Z1531 93),(R Z5341 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),Z6681,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3463,(R Z7506 u88 88),Z3463,Z3463⟩⟩,⟨⟨Z926,(R (R Z4773 u8 8) u72 72),Z926,Z926⟩,⟨(R u35 Z1828 35),(R (R Z5564 u103 103) u126 126),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨Z2666,(R Z6847 u64 64),Z2666,Z2666⟩,⟨Z3649,(R Z7662 u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1192,(R (R Z4870 u8 8) u72 72),Z1192,Z1192⟩,⟨(R Z2056 u8 8),Z6108,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2874,(R Z7191 u80 80),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z441 65),(R Z4262 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1417 60),Z5024,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2325 109),(R Z6404 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7410 u64 64) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4532,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z5375 u20 20) u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2523 49),(R Z6749 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3505,(R Z7530 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R Z983 u91 91),(R (R (R (R Z4792 u8 8) u20 20) u72 72) u106 106),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R u45 Z1873 45),(R Z5633 u106 106),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2726 113),(R Z6882 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3716,Z7691,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3774,Z7744,(R u65 Z26 65)⟩,⟨Z1042,(R (R Z4816 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1951,(R Z5728 u103 103),Z1951,Z1951⟩,⟨(R Z2781 u126 126),Z7054,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z192 u72 72),(R (R Z4016 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u93 Z1287 93),Z4922,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2146,Z6212,Z2146,Z2146⟩,⟨(R u60 Z2950 60),Z7285,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z522,Z4330,Z522,Z522⟩,⟨(R u29 Z1469 29),Z5230,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6504,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3335,(R Z7449 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R Z776 u77 77),(R Z4652 u106 106),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5448 u91 91),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2574,(R Z6791 u80 80),Z2574,Z2574⟩,⟨Z3572,(R Z7576 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3824,Z7805,(R u1 Z43 1)⟩,⟨Z1114,(R (R Z4834 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1973,Z5964,Z1973,Z1973⟩,⟨Z2810,Z7085,Z2810,Z2810⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R Z4060 u20 20),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1345,(R Z4954 u91 91),Z1345,Z1345⟩,⟨(R u108 Z2222 108),Z6288,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u60 Z3002 60),(R Z7335 u88 88),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z560,Z4402,Z560,Z560⟩,⟨(R u93 Z1497 93),(R (R Z5290 u103 103) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2469,Z6616,Z2469,Z2469⟩,⟨Z3382,(R Z7484 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z883,(R (R Z4742 u8 8) u72 72),Z883,Z883⟩,⟨(R u35 Z1772 35),(R Z5528 u91 91),(R u35 Z1772 35),(R u35 Z1772 35)⟩,⟨(R u113 Z2614 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3618,Z7628,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R Z7845 u64 64),(R u1 Z91 1)⟩,⟨Z1155,(R (R Z4854 u8 8) u72 72),Z1155,Z1155⟩,⟨Z2032,Z6048,Z2032,Z2032⟩,⟨Z2852,Z7150,Z2852,Z2852⟩⟩,⟨⟨Z343,Z4218,Z343,Z343⟩,⟨Z1369,(R Z4984 u106 106),Z1369,Z1369⟩,⟨(R u45 Z2305 45),Z6352,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u60 Z3056 60),(R Z7394 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4464 u126 126),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u29 Z1554 29),(R (R Z5350 u20 20) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2510 113),Z6696,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3470,(R Z7510 u88 88),Z3470,Z3470⟩⟩,⟨⟨Z932,(R (R (R Z4777 u8 8) u72 72) u106 106),Z932,Z932⟩,⟨Z1837,(R Z5587 u91 91),Z1837,Z1837⟩,⟨(R Z2675 u124 124),Z6860,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3682,(R (R Z7666 u64 64) u88 88),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z3976 u8 8) u72 72),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R Z1197 u88 88),(R (R (R (R Z4876 u8 8) u72 72) u103 103) u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2073,Z6120,Z2073,Z2073⟩,⟨Z2883,(R Z7203 u88 88),Z2883,Z2883⟩⟩,⟨⟨Z475,(R Z4274 u20 20),Z475,Z475⟩,⟨Z1425,(R Z5038 u106 106),Z1425,Z1425⟩,⟨(R u45 Z2331 45),Z6428,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7419 u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R Z4560 u103 103),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨Z1620,(R (R Z5382 u20 20) u103 103),Z1620,Z1620⟩,⟨(R u49 Z2528 49),Z6753,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3528,Z7543,Z3528,Z3528⟩⟩,⟨⟨(R Z988 u91 91),(R (R (R (R Z4797 u8 8) u20 20) u72 72) u126 126),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u109 Z1906 109),(R (R Z5655 u91 91) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2737,(R Z6932 u80 80),Z2737,Z2737⟩,⟨Z3735,Z7707,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,Z7721,(R u1 Z6 1)⟩,⟨Z1024,(R (R Z4803 u8 8) u72 72),Z1024,Z1024⟩,⟨Z1930,(R Z5666 u91 91),Z1930,Z1930⟩,⟨Z2749,Z6949,Z2749,Z2749⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),(R (R Z3990 u8 8) u72 72),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1210,(R (R (R Z4883 u8 8) u72 72) u106 106),Z1210,Z1210⟩,⟨(R (R Z2081 u72 72) u103 103),Z6148,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R Z2892 u88 88),(R Z7235 u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z488,(R (R Z4284 u20 20) u103 103),Z488,Z488⟩,⟨Z1450,(R Z5049 u126 126),Z1450,Z1450⟩,⟨(R u109 Z2357 109),(R Z6448 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R Z7430 u80 80) u88 88),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z724,(R Z4592 u103 103),Z724,Z724⟩,⟨(R Z1631 u64 64),(R (R Z5399 u20 20) u106 106),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2548,(R Z6764 u80 80),Z2548,Z2548⟩,⟨Z3545,Z7554,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3799,Z7757,(R u65 Z31 65)⟩,⟨(R u93 Z1076 93),(R (R Z4821 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1960,(R (R Z5766 u103 103) u126 126),Z1960,Z1960⟩,⟨(R Z2786 u126 126),(R Z7068 u80 80),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z218,(R (R (R Z4024 u8 8) u72 72) u106 106),Z218,Z218⟩,⟨Z1321,Z4931,Z1321,Z1321⟩,⟨(R Z2157 u44 44),(R Z6232 u64 64),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u60 Z2959 60),Z7307,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z533,Z4356,Z533,Z533⟩,⟨(R u29 Z1477 29),(R (R Z5251 u91 91) u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2421 109),Z6528,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3353,(R Z7463 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R Z4688 u126 126),(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R Z1735 u33 33),Z5469,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2579 49),Z6801,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3581,Z7592,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,Z7810,(R u65 Z64 65)⟩,⟨Z1139,(R (R (R (R Z4841 u8 8) u72 72) u91 91) u103 103),Z1139,Z1139⟩,⟨(R u35 Z1982 35),Z5988,(R u35 Z1982 35),(R u35 Z1982 35)⟩,⟨(R Z2836 u103 103),Z7093,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z292,(R Z4114 u126 126),Z292,Z292⟩,⟨Z1350,Z4962,Z1350,Z1350⟩,⟨(R u108 Z2277 108),(R (R Z6304 u80 80) u88 88),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u60 Z3009 60),(R Z7352 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z565,(R Z4424 u91 91),Z565,Z565⟩,⟨(R u29 Z1504 29),(R (R Z5315 u20 20) u91 91),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2485 u80 80),Z6660,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3390,(R Z7489 u88 88),Z3390,Z3390⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4747 u8 8) u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u35 (R Z1791 u33 33) 35),(R Z5544 u106 106),(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨(R u60 Z2639 60),(R Z6838 u64 64),(R u60 Z2639 60),(R u60 Z2639 60)⟩,⟨Z3635,(R Z7635 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3878,(R Z7851 u64 64),(R u1 Z102 1)⟩,⟨Z1167,(R (R (R Z4861 u8 8) u72 72) u106 106),Z1167,Z1167⟩,⟨Z2041,Z6072,Z2041,Z2041⟩,⟨(R Z2864 u64 64),Z7168,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4228 u106 106),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1382,(R (R Z4995 u91 91) u106 106),Z1382,Z1382⟩,⟨(R u109 Z2315 109),Z6372,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z7399 u80 80) u88 88),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z599,(R (R Z4488 u91 91) u106 106),Z599,Z599⟩,⟨(R u29 Z1565 29),(R (R Z5357 u20 20) u91 91),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2515 113),(R Z6712 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3491,Z7517,Z3491,Z3491⟩⟩,⟨⟨(R Z959 u20 20),(R (R (R Z4784 u8 8) u20 20) u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u108 Z1859 108),Z5603,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2680 u124 124),Z6872,(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3691,(R Z7680 u88 88),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R Z7726 u64 64),(R u65 Z19 65)⟩,⟨Z1031,(R (R Z4807 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1937,(R (R Z5678 u91 91) u126 126),Z1937,Z1937⟩,⟨Z2755,(R Z6979 u88 88),Z2755,Z2755⟩⟩,⟨⟨Z181,(R (R Z3998 u8 8) u72 72),Z181,Z181⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z4889 u8 8) u72 72),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u45 Z2095 45),(R Z6176 u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2921 113),Z7254,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z499,(R (R Z4306 u20 20) u126 126),Z499,Z499⟩,⟨(R Z1460 u91 91),(R (R Z5206 u20 20) u126 126),(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u45 Z2383 45),(R Z6472 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3317,(R Z7436 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z748,(R Z4614 u126 126),Z748,Z748⟩,⟨(R Z1654 u88 88),Z5427,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2552 113),Z6771,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3551,(R Z7560 u64 64),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3811,Z7763,(R u1 Z36 1)⟩,⟨Z1095,(R (R Z4827 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1966,(R (R Z5800 u106 106) u126 126),Z1966,Z1966⟩,⟨(R u63 Z2796 63),(R Z7074 u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4032 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1329,(R Z4939 u20 20),Z1329,Z1329⟩,⟨Z2189,(R Z6248 u88 88),Z2189,Z2189⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z7312,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z542,(R Z4374 u91 91),Z542,Z542⟩,⟨(R u93 Z1486 93),(R Z5261 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6552,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3366,(R Z7474 u80 80),Z3366,Z3366⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4735 u8 8) u20 20) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1751,(R Z5521 u91 91),Z1751,Z1751⟩,⟨(R u49 (R u35 Z2589 35) 49),Z6810,(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩,⟨Z3591,Z7608,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3859,(R Z7816 u64 64),(R u65 Z68 65)⟩,⟨(R Z1144 u88 88),(R (R (R Z4845 u8 8) u72 72) u91 91),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u35 Z1989 35),Z6012,(R u35 Z1989 35),(R u35 Z1989 35)⟩,⟨Z2840,(R Z7110 u88 88),Z2840,Z2840⟩⟩,⟨⟨Z315,Z4202,Z315,Z315⟩,⟨Z1355,(R Z4972 u106 106),Z1355,Z1355⟩,⟨(R (R u108 (R Z2292 u106 106) 108) u124 124),(R Z6328 u80 80),(R (R u108 (R Z2292 u106 106) 108) u124 124),(R (R u108 (R Z2292 u106 106) 108) u124 124)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7375,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z570,Z4434,Z570,Z570⟩,⟨(R u93 Z1527 93),(R Z5330 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2495 49),Z6673,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3427,(R Z7501 u88 88),Z3427,Z3427⟩⟩,⟨⟨Z922,(R (R Z4770 u8 8) u72 72),Z922,Z922⟩,⟨(R u35 Z1822 35),(R Z5557 u126 126),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨Z2660,Z6844,Z2660,Z2660⟩,⟨Z3644,(R Z7649 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1187,(R (R (R Z4866 u8 8) u72 72) u126 126),Z1187,Z1187⟩,⟨(R Z2052 u8 8),Z6092,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2869,Z7174,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z420 1),(R Z4254 u20 20),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1413,(R Z5010 u126 126),Z1413,Z1413⟩,⟨(R u109 Z2320 109),Z6392,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7405 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u108 Z606 108),Z4516,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5371 u20 20) u126 126),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2519 113),Z6746,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3500,Z7527,Z3500,Z3500⟩⟩,⟨⟨Z969,(R (R (R Z4789 u8 8) u20 20) u72 72),Z969,Z969⟩,⟨Z1863,Z5612,Z1863,Z1863⟩,⟨(R u113 Z2708 113),(R Z6877 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3710,(R Z7685 u88 88),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3767,(R Z7732 u64 64),(R u65 Z23 65)⟩,⟨(R Z1038 u88 88),(R (R Z4813 u8 8) u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1946,(R Z5694 u91 91),Z1946,Z1946⟩,⟨Z2772,Z7029,Z2772,Z2772⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4008 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u29 Z1267 29),(R (R (R Z4896 u8 8) u72 72) u126 126),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2133 u106 106),Z6192,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2946,Z7278,Z2946,Z2946⟩⟩,⟨⟨Z513,(R Z4322 u91 91),Z513,Z513⟩,⟨(R (R Z1464 u91 91) u124 124),(R Z5220 u126 126),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u45 Z2393 45),(R Z6488 u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3328,(R (R Z7443 u64 64) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z4636 u103 103),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5444 u91 91),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),(R Z6783 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3564,(R Z7567 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3820,(R Z7768 u64 64),(R u1 Z40 1)⟩,⟨Z1107,(R (R (R Z4831 u8 8) u72 72) u106 106),Z1107,Z1107⟩,⟨Z1970,Z5942,Z1970,Z1970⟩,⟨Z2803,Z7082,Z2803,Z2803⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R (R (R Z4044 u8 8) u72 72) u126 126),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1337,(R (R Z4945 u20 20) u106 106),Z1337,Z1337⟩,⟨(R Z2212 u44 44),Z6276,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z7319 u64 64),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z551,Z4384,Z551,Z551⟩,⟨(R u93 Z1492 93),Z5279,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2461 u44 44) u64 64),(R Z6568 u64 64),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨Z3373,(R Z7480 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4739 u8 8) u72 72) u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1762 u106 106),(R (R Z5525 u91 91) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2603 113),(R Z6819 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3613,(R Z7622 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3864,(R Z7841 u64 64),Z88⟩,⟨Z1148,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1148,Z1148⟩,⟨Z2001,(R Z6028 u64 64),Z2001,Z2001⟩,⟨Z2846,Z7146,Z2846,Z2846⟩⟩,⟨⟨(R Z323 u8 8),Z4210,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1359,(R Z4979 u91 91),Z1359,Z1359⟩,⟨(R u45 Z2298 45),(R Z6341 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),Z7390,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z577,Z4448,Z577,Z577⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5342 u20 20),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2507 113),Z6684,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3464,(R Z7507 u88 88),Z3464,Z3464⟩⟩,⟨⟨Z927,(R (R Z4774 u8 8) u72 72),Z927,Z927⟩,⟨Z1830,(R Z5567 u106 106),Z1830,Z1830⟩,⟨Z2667,Z6857,Z2667,Z2667⟩,⟨Z3651,(R Z7663 u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3886,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1193,(R (R Z4871 u8 8) u72 72),Z1193,Z1193⟩,⟨Z2067,(R Z6112 u80 80),Z2067,Z2067⟩,⟨Z2877,(R Z7200 u80 80),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4266 u20 20) u91 91),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1419,(R Z5030 u103 103),Z1419,Z1419⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6408,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7411 u80 80) u88 88),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4546 u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1606,(R Z5376 u20 20),Z1606,Z1606⟩,⟨(R u49 Z2524 49),Z6750,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3506,Z7540,Z3506,Z3506⟩⟩,⟨⟨(R Z984 u91 91),(R (R (R Z4793 u8 8) u20 20) u72 72),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R u45 Z1879 45),(R Z5645 u126 126),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2731,(R Z6883 u64 64),Z2731,Z2731⟩,⟨Z3719,Z7694,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3778,Z7745,(R u65 Z27 65)⟩,⟨(R u29 Z1044 29),(R (R Z4817 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1953,(R (R Z5736 u106 106) u126 126),Z1953,Z1953⟩,⟨(R Z2782 u126 126),Z7064,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z193 u72 72),(R (R (R Z4017 u8 8) u72 72) u103 103),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u93 Z1299 93),Z4923,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2153,Z6216,Z2153,Z2153⟩,⟨Z2952,(R Z7296 u80 80),Z2952,Z2952⟩⟩,⟨⟨Z528,Z4334,Z528,Z528⟩,⟨(R u29 Z1470 29),(R Z5233 u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2397 45),Z6512,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3339,(R Z7450 u80 80),Z3339,Z3339⟩⟩,⟨⟨Z783,(R (R Z4666 u106 106) u126 126),Z783,Z783⟩,⟨Z1712,(R (R Z5452 u91 91) u126 126),Z1712,Z1712⟩,⟨Z2575,(R (R Z6792 u64 64) u80 80),Z2575,Z2575⟩,⟨Z3574,(R (R Z7577 u64 64) u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3825,Z7806,(R u1 Z44 1)⟩,⟨Z1116,(R (R (R Z4836 u8 8) u72 72) u126 126),Z1116,Z1116⟩,⟨Z1974,(R Z5972 u80 80),Z1974,Z1974⟩,⟨Z2817,Z7087,Z2817,Z2817⟩⟩,⟨⟨(R u78 Z281 78),Z4066,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1346,Z4955,Z1346,Z1346⟩,⟨(R u108 Z2225 108),(R Z6289 u64 64),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u60 Z3003 60),(R Z7341 u88 88),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R Z561 u91 91),Z4406,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5296 u106 106) u126 126),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u108 Z2472 108),Z6620,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3384,(R (R Z7485 u64 64) u80 80),Z3384,Z3384⟩⟩,⟨⟨Z902,(R (R (R Z4743 u8 8) u72 72) u103 103),Z902,Z902⟩,⟨(R u35 (R Z1786 u33 33) 35),(R Z5534 u103 103),(R u35 (R Z1786 u33 33) 35),(R u35 (R Z1786 u33 33) 35)⟩,⟨(R u113 Z2616 113),Z6829,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3619,(R Z7629 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3874,Z7846,(R u35 (R u1 Z92 1) 35)⟩,⟨Z1158,(R (R Z4855 u8 8) u72 72),Z1158,Z1158⟩,⟨Z2033,Z6052,Z2033,Z2033⟩,⟨Z2853,(R Z7151 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R Z347 u72 72),Z4220,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1370,Z4987,Z1370,Z1370⟩,⟨(R u45 Z2306 45),(R Z6356 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3061 60),Z7395,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4470 u91 91),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u29 Z1555 29),(R (R Z5352 u20 20) u91 91),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2511 113),(R Z6700 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3471,(R (R Z7511 u64 64) u88 88),Z3471,Z3471⟩⟩,⟨⟨Z933,(R (R Z4778 u8 8) u72 72),Z933,Z933⟩,⟨(R u108 Z1855 108),(R Z5588 u91 91),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2676 u124 124),Z6861,(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3684,(R Z7675 u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z3982 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1198 u88 88),(R (R (R Z4877 u8 8) u72 72) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2077 u103 103),(R Z6124 u88 88),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R Z2888 u88 88),Z7205,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z479,(R Z4276 u20 20),Z479,Z479⟩,⟨(R u60 Z1426 60),(R (R Z5040 u106 106) u126 126),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2332 45),Z6432,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7421 u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R Z4564 u106 106),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨Z1623,(R (R Z5383 u20 20) u106 106),Z1623,Z1623⟩,⟨(R u49 Z2529 49),Z6759,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3531,Z7544,Z3531,Z3531⟩⟩,⟨⟨Z1017,(R (R Z4799 u8 8) u72 72),Z1017,Z1017⟩,⟨(R Z1920 u103 103),(R (R Z5656 u91 91) u106 106),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2738,(R (R Z6934 u80 80) u88 88),Z2738,Z2738⟩,⟨Z3737,Z7708,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3758,(R Z7722 u64 64),(R u1 Z8 1)⟩,⟨Z1025,(R (R Z4804 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1931,(R Z5667 u91 91),Z1931,Z1931⟩,⟨Z2750,Z6951,Z2750,Z2750⟩⟩,⟨⟨Z175,(R (R Z3992 u8 8) u72 72),Z175,Z175⟩,⟨Z1216,(R (R (R Z4884 u8 8) u72 72) u106 106),Z1216,Z1216⟩,⟨(R u45 Z2084 45),Z6152,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2893,(R (R Z7237 u64 64) u88 88),Z2893,Z2893⟩⟩,⟨⟨(R u78 Z491 78),(R (R Z4286 u20 20) u106 106),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1451,(R Z5052 u126 126),Z1451,Z1451⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6452 u88 88),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R Z7431 u80 80) u88 88),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z729,(R Z4596 u106 106),Z729,Z729⟩,⟨(R Z1632 u64 64),(R (R (R Z5401 u20 20) u106 106) u126 126),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2549 113),Z6766,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3546,Z7555,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3800,(R Z7758 u64 64),(R u65 Z32 65)⟩,⟨(R u93 Z1077 93),(R (R Z4822 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1961,(R Z5769 u106 106),Z1961,Z1961⟩,⟨Z2787,(R Z7069 u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4026 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1322,Z4933,Z1322,Z1322⟩,⟨(R Z2159 u44 44),(R Z6236 u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u60 Z2961 60),(R Z7308 u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z534,(R Z4362 u126 126),Z534,Z534⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5253 u91 91),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z6532 u64 64),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3357,(R Z7464 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R Z4714 u126 126),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R Z1736 u33 33),(R Z5471 u126 126),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2586 49),Z6802,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3585,Z7593,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3837,(R Z7811 u64 64),(R u65 Z65 65)⟩,⟨Z1140,(R (R (R (R Z4842 u8 8) u72 72) u91 91) u106 106),Z1140,Z1140⟩,⟨(R u35 Z1983 35),Z5992,(R u35 Z1983 35),(R u35 Z1983 35)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7099,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4190 u20 20),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1351,(R Z4964 u126 126),Z1351,Z1351⟩,⟨(R u108 Z2286 108),(R Z6308 u80 80),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u63 Z3012 63),Z7354,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z566,Z4426,Z566,Z566⟩,⟨(R u29 Z1505 29),(R Z5317 u20 20),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2490 49),Z6664,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3413,Z7491,Z3413,Z3413⟩⟩,⟨⟨Z908,(R (R (R Z4749 u8 8) u72 72) u126 126),Z908,Z908⟩,⟨Z1818,Z5546,Z1818,Z1818⟩,⟨(R u60 Z2642 60),Z6840,(R u60 Z2642 60),(R u60 Z2642 60)⟩,⟨Z3639,(R Z7638 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3879,(R Z7852 u64 64),(R u35 (R u1 Z103 1) 35)⟩,⟨Z1172,(R (R Z4862 u8 8) u72 72),Z1172,Z1172⟩,⟨Z2042,Z6080,Z2042,Z2042⟩,⟨(R Z2865 u64 64),(R Z7169 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z352 u103 103),Z4232,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1383,(R Z4998 u91 91),Z1383,Z1383⟩,⟨(R u109 Z2316 109),Z6380,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7400 u80 80),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4492 u91 91),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R (R Z5361 u20 20) u91 91) u126 126),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2516 113),Z6726,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3495,(R Z7521 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R Z960 u20 20),(R (R (R Z4785 u8 8) u20 20) u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1860,(R Z5606 u126 126),Z1860,Z1860⟩,⟨Z2681,(R Z6873 u64 64),Z2681,Z2681⟩,⟨Z3696,(R (R Z7681 u64 64) u88 88),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R Z7729 u64 64),(R u65 Z20 65)⟩,⟨Z1035,(R (R Z4808 u8 8) u72 72),Z1035,Z1035⟩,⟨Z1940,(R (R (R Z5680 u91 91) u103 103) u106 106),Z1940,Z1940⟩,⟨Z2757,Z6987,Z2757,Z2757⟩⟩,⟨⟨Z183,(R (R (R Z4002 u8 8) u72 72) u91 91),Z183,Z183⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z4890 u8 8) u72 72),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u109 Z2121 109),Z6180,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2927 113),(R Z7256 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u78 Z502 78),(R (R Z4308 u20 20) u126 126),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R (R Z1461 u91 91) u124 124),Z5211,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u45 Z2384 45),(R Z6476 u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3318,(R Z7440 u80 80),Z3318,Z3318⟩⟩,⟨⟨Z750,(R Z4616 u126 126),Z750,Z750⟩,⟨(R Z1655 u80 80),(R Z5435 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2553 113),Z6776,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3555,Z7562,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3813,(R Z7765 u64 64),(R u1 Z37 1)⟩,⟨Z1096,(R (R Z4828 u8 8) u72 72),Z1096,Z1096⟩,⟨Z1967,(R (R (R Z5821 u103 103) u106 106) u126 126),Z1967,Z1967⟩,⟨Z2797,(R Z7078 u80 80),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4034 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1330,(R Z4941 u20 20),Z1330,Z1330⟩,⟨(R u35 Z2204 35),Z6252,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨(R (R Z2994 u124 124) u126 126),Z7314,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z543,(R Z4376 u91 91),Z543,Z543⟩,⟨(R u93 Z1488 93),(R Z5266 u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2458 u44 44) u64 64),Z6556,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3368,(R Z7476 u80 80),Z3368,Z3368⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4736 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1759 u106 106),(R Z5522 u91 91),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2590 49),Z6815,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3594,Z7610,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3860,(R Z7817 u64 64),(R u65 Z69 65)⟩,⟨(R Z1145 u88 88),(R (R (R (R Z4847 u8 8) u72 72) u91 91) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1993,Z6016,Z1993,Z1993⟩,⟨Z2841,(R Z7116 u88 88),Z2841,Z2841⟩⟩,⟨⟨Z318,Z4204,Z318,Z318⟩,⟨Z1356,Z4974,Z1356,Z1356⟩,⟨(R (R u108 Z2293 108) u124 124),(R Z6332 u80 80),(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),(R Z7376 u64 64),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z571,(R Z4438 u103 103),Z571,Z571⟩,⟨(R u93 Z1528 93),(R (R Z5332 u20 20) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2498 49),Z6676,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3434,(R Z7502 u88 88),Z3434,Z3434⟩⟩,⟨⟨Z923,(R (R Z4771 u8 8) u72 72),Z923,Z923⟩,⟨(R u35 Z1824 35),(R Z5560 u103 103),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨Z2661,Z6845,Z2661,Z2661⟩,⟨Z3645,(R (R Z7651 u64 64) u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1190,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1190,Z1190⟩,⟨(R Z2053 u8 8),Z6096,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2871,Z7177,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z434 65),(R Z4256 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1414,Z5012,Z1414,Z1414⟩,⟨(R u109 Z2322 109),Z6396,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7408 u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u108 Z607 108),Z4518,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u93 Z1581 93),(R Z5373 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2521 113),(R Z6747 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3501,Z7528,Z3501,Z3501⟩⟩,⟨⟨Z972,(R (R (R Z4790 u8 8) u20 20) u72 72),Z972,Z972⟩,⟨(R u108 Z1864 108),Z5613,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2713 113),Z6878,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3713,(R (R Z7686 u64 64) u88 88),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3771,Z7742,(R u65 Z24 65)⟩,⟨(R Z1040 u88 88),(R (R (R Z4814 u8 8) u72 72) u91 91),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1948,(R Z5723 u126 126),Z1948,Z1948⟩,⟨Z2773,(R Z7035 u64 64),Z2773,Z2773⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z4012 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1278,(R (R (R Z4899 u8 8) u72 72) u126 126),Z1278,Z1278⟩,⟨Z2144,Z6196,Z2144,Z2144⟩,⟨(R u60 Z2947 60),Z7281,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z518,(R Z4324 u91 91),Z518,Z518⟩,⟨(R Z1465 u124 124),(R Z5223 u91 91),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6492 u64 64) u88 88),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3331,(R Z7445 u80 80),Z3331,Z3331⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z4642 u103 103) u126 126),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5445 u91 91),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2557 113),(R Z6785 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3566,(R Z7570 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3821,Z7803,(R u1 Z41 1)⟩,⟨Z1108,(R (R Z4832 u8 8) u72 72),Z1108,Z1108⟩,⟨Z1971,Z5956,Z1971,Z1971⟩,⟨(R u63 Z2804 63),(R Z7083 u88 88),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4054,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1342,(R Z4948 u20 20),Z1342,Z1342⟩,⟨(R u108 Z2218 108),Z6280,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2999,Z7330,Z2999,Z2999⟩⟩,⟨⟨Z556,Z4386,Z556,Z556⟩,⟨(R u93 Z1493 93),(R Z5283 u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u108 Z2466 108),Z6608,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3375,(R Z7481 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4740 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1763 u106 106),(R Z5526 u91 91),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2605 113),(R Z6821 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3614,Z7625,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,(R Z7842 u64 64),(R u1 Z89 1)⟩,⟨Z1149,(R (R (R Z4852 u8 8) u72 72) u106 106),Z1149,Z1149⟩,⟨Z2030,Z6036,Z2030,Z2030⟩,⟨Z2847,Z7147,Z2847,Z2847⟩⟩,⟨⟨(R Z325 u8 8),Z4212,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1363,Z4980,Z1363,Z1363⟩,⟨(R u45 Z2302 45),(R Z6344 u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R Z3051 u91 91) u127 127),(R Z7391 u64 64),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨Z579,Z4454,Z579,Z579⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5343 u20 20),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2508 113),(R Z6688 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3465,(R Z7508 u88 88),Z3465,Z3465⟩⟩,⟨⟨Z930,(R (R Z4775 u8 8) u72 72),Z930,Z930⟩,⟨Z1831,(R (R Z5570 u106 106) u126 126),Z1831,Z1831⟩,⟨Z2670,Z6858,Z2670,Z2670⟩,⟨Z3672,(R Z7664 u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),(R Z3910 u20 20),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R Z1195 u88 88),(R (R Z4872 u8 8) u72 72),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2068,Z6113,Z2068,Z2068⟩,⟨Z2878,(R (R Z7201 u64 64) u80 80),Z2878,Z2878⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4268 u20 20) u91 91),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u60 Z1420 60),(R Z5032 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2329,Z6412,Z2329,Z2329⟩,⟨(R u63 Z3229 63),(R Z7412 u80 80),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u78 Z714 78),(R Z4548 u126 126),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1611,(R Z5378 u20 20),Z1611,Z1611⟩,⟨(R u49 Z2525 49),Z6751,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3524,Z7541,Z3524,Z3524⟩⟩,⟨⟨Z985,(R (R (R Z4794 u8 8) u20 20) u72 72),Z985,Z985⟩,⟨(R u45 Z1886 45),(R Z5653 u91 91),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2734,Z6887,Z2734,Z2734⟩,⟨Z3722,(R Z7696 u64 64),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3793,Z7746,(R u65 Z28 65)⟩,⟨(R u29 Z1056 29),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1954,(R Z5753 u103 103),Z1954,Z1954⟩,⟨Z2783,Z7065,Z2783,Z2783⟩⟩,⟨⟨Z194,(R (R (R Z4020 u8 8) u72 72) u103 103),Z194,Z194⟩,⟨(R Z1304 u91 91),Z4926,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2154,Z6220,Z2154,Z2154⟩,⟨Z2956,(R Z7299 u80 80),Z2956,Z2956⟩⟩,⟨⟨Z529,Z4336,Z529,Z529⟩,⟨(R u29 Z1471 29),(R Z5239 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6516,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3341,(R Z7451 u80 80),Z3341,Z3341⟩⟩,⟨⟨Z784,(R (R Z4668 u106 106) u126 126),Z784,Z784⟩,⟨Z1723,(R Z5457 u106 106),Z1723,Z1723⟩,⟨(R u49 Z2576 49),Z6793,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3575,Z7586,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3826,(R Z7807 u64 64),(R u1 Z45 1)⟩,⟨Z1119,(R (R (R Z4838 u8 8) u72 72) u91 91),Z1119,Z1119⟩,⟨Z1975,Z5976,Z1975,Z1975⟩,⟨Z2820,Z7089,Z2820,Z2820⟩⟩,⟨⟨(R u78 Z282 78),Z4078,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1347,Z4956,Z1347,Z1347⟩,⟨(R Z2241 u99 99),(R Z6292 u64 64),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7342 u64 64) u88 88),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R Z562 u91 91),Z4408,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨Z1500,(R Z5301 u126 126),Z1500,Z1500⟩,⟨(R u108 Z2473 108),Z6624,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3385,(R Z7486 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R Z904 u20 20),(R (R (R Z4744 u8 8) u72 72) u106 106),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u35 (R Z1787 u33 33) 35),Z5538,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,⟨(R Z2626 u99 99),Z6831,(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3620,Z7630,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3875,(R Z7847 u64 64),(R u1 Z99 1)⟩,⟨Z1160,(R (R (R Z4857 u8 8) u72 72) u126 126),Z1160,Z1160⟩,⟨Z2035,(R Z6056 u88 88),Z2035,Z2035⟩,⟨Z2856,Z7161,Z2856,Z2856⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4222 u103 103),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1374,(R Z4991 u91 91),Z1374,Z1374⟩,⟨(R (R u45 Z2312 45) u61 61),Z6360,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u60 Z3067 60),(R Z7396 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z593,(R Z4476 u91 91),Z593,Z593⟩,⟨(R u29 Z1556 29),(R (R Z5353 u20 20) u91 91),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2512 113),Z6701,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3472,Z7512,Z3472,Z3472⟩⟩,⟨⟨Z934,(R (R Z4779 u8 8) u72 72),Z934,Z934⟩,⟨Z1856,(R Z5593 u91 91),Z1856,Z1856⟩,⟨Z2677,(R Z6862 u64 64),Z2677,Z2677⟩,⟨Z3688,(R Z7676 u88 88),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z3984 u8 8) u72 72),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1199 u88 88),(R (R (R Z4878 u8 8) u72 72) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6128,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R Z2889 u88 88),Z7207,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z480 u14 14),(R Z4277 u20 20),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u60 Z1429 60),Z5043,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2334 45),Z6436,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7422 u64 64) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4568,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R Z1628 u64 64),(R Z5386 u20 20),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2530 49),Z6760,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3538,(R Z7545 u64 64),Z3538,Z3538⟩⟩,⟨⟨Z1018,(R (R Z4800 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1924,(R Z5658 u91 91),Z1924,Z1924⟩,⟨Z2742,(R Z6944 u80 80),Z2742,Z2742⟩,⟨Z3738,Z7709,Z3738,Z3738⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36234 ok36234)
