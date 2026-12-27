import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s35196 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391829) (lf 7305739397988488773654) (lf 57349)) (node (lf 15772016811) (lf 94568200896536) (lf 15772016811) (lf 15772016811)) (node (lf 14497161414) (lf 8855355988668131672116) (lf 14497161414) (lf 14497161414)) (node (lf 68726792233005) (lf 1130531062167699512) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624254603) (lf 1597584) (lf 135247849619488) (lf 13624254603)) (node (lf 16308953267) (lf 11543085086) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632852) (lf 108856348991496) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986913395) (lf 1108016360619688046) (lf 7986913395) (lf 7986913395))) (node (node (lf 810731505810817156) (lf 10939383838) (lf 1098979471933243440) (lf 810731505810817156)) (node (lf 3825639449) (lf 13422411848) (lf 3825639449) (lf 3825639449)) (node (lf 1728715) (lf 85222083821588) (lf 1728715) (lf 1728715)) (node (lf 1711436585663037500) (lf 127550328537096) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 86441664369572614550798350) (lf 13086933070) (lf 9076870068527682142312) (lf 86441664369572614550798350)) (node (lf 35738356228145) (lf 138546787237918) (lf 35738356228145) (lf 35738356228145)) (node (lf 1876069) (lf 891802896575283236) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 8707538824106122330132) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335435) (lf 3539297) (lf 9076843001849941131286) (lf 1335435)) (node (lf 130303739125901) (lf 864774695634059288) (lf 130303739125901) (lf 130303739125901)) (node (lf 7315496973) (lf 100061330128950) (lf 7315496973) (lf 7315496973)) (node (lf 139104127590573) (lf 138004547862596) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7527046280383705464964) (lf 783709901133471768) (lf 1071986461069115424) (lf 7527046280383705464964)) (node (lf 103916265447589) (lf 105564659515436) (lf 103916265447589) (lf 103916265447589)) (node (lf 47834326425623) (lf 17181138952) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727329169461) (lf 81368424022024) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 84022336846697872777953286) (lf 954857689941966892) (lf 1108016358136594480) (lf 84022336846697872777953286)) (node (lf 516147) (lf 16912449614) (lf 516147) (lf 516147)) (node (lf 14832804045) (lf 1130493676490096662) (lf 14832804045) (lf 14832804045)) (node (lf 1720439936224313406) (lf 130849266237448) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 1400995) (lf 810731505474502680) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 8855256905078282829868) (lf 565315) (lf 565315)) (node (lf 1099008067021611172) (lf 91269867372582) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3211569) (lf 1153011674492731412) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074117765) (lf 3244399) (lf 140748494503968) (lf 11074117765)) (node (lf 25841409253391) (lf 783709903281045528) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644899552838074382) (lf 1135012667535835200) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449731119) (lf 1098987171132375110) (lf 7449731119) (lf 7449731119))) (node (node (lf 95667176464522) (lf 12215148598) (lf 1071946878650023972) (lf 95667176464522)) (node (lf 65424767508519) (lf 11677646894) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288981) (lf 1098963530625744908) (lf 6510288981) (lf 6510288981)) (node (lf 974951) (lf 1062931982679457800) (lf 974951) (lf 974951))) (node (node (lf 31338296188951) (lf 1080971124630487086) (lf 1153056756886061112) (lf 31338296188951)) (node (lf 1400987) (lf 1008900880973791262) (lf 1400987) (lf 1400987)) (node (lf 53332555800609) (lf 140754333909014) (lf 53332555800609) (lf 53332555800609)) (node (lf 3416479) (lf 140753058463752) (lf 3416479) (lf 3416479))) (node (node (lf 1368103) (lf 16107307120) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 819750795464851502) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577847527) (lf 1098969578946330662) (lf 16577847527) (lf 16577847527)) (node (lf 3391803) (lf 1098959680724041748) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208417415) (lf 3391869) (lf 135247849455648) (lf 11208417415)) (node (lf 1071961176664227982) (lf 7822284261949826400280) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839167571) (lf 85222083428360) (lf 5839167571) (lf 5839167571)) (node (lf 7584194665) (lf 1130533264412213352) (lf 7584194665) (lf 7584194665))) (node (node (lf 12013723795) (lf 14228676692) (lf 972868784883105830) (lf 12013723795)) (node (lf 135801968320663) (lf 112162400469046) (lf 135801968320663) (lf 135801968320663)) (node (lf 761939) (lf 1062934733740933134) (lf 761939) (lf 761939)) (node (lf 7986683961) (lf 135247849324552) (lf 7986683961) (lf 7986683961))) (node (node (lf 119307280507029) (lf 100066497577014) (lf 140753461166148) (lf 119307280507029)) (node (lf 1564735) (lf 1008906378532012062) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 130852286480416) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162383) (lf 78068547059726) (lf 3162383) (lf 3162383))) (node (node (lf 15637880999) (lf 1080959577745129518) (lf 15637880999) (lf 15637880999)) (node (lf 4899528713) (lf 1008901980485697582) (lf 4899528713) (lf 4899528713)) (node (lf 16175145161) (lf 129752774836272) (lf 16175145161) (lf 16175145161)) (node (lf 3260741) (lf 1044917583901622294) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 286731) (lf 3424599) (lf 9076626829067826954262) (lf 286731)) (node (lf 59926672416811) (lf 105563317338136) (lf 59926672416811) (lf 59926672416811)) (node (lf 15571026121) (lf 7379562420672666271798) (lf 15571026121) (lf 15571026121)) (node (lf 139104396091627) (lf 1130534360702631992) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1155085) (lf 95667175841838) (lf 1062958370958917664) (lf 1155085)) (node (lf 64324987412517) (lf 12885426206) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007239381) (lf 138003205521416) (lf 134705007239381) (lf 134705007239381)) (node (lf 16443662515) (lf 1130538762775740532) (lf 16443662515) (lf 16443662515))) (node (node (lf 954862087049461892) (lf 138549404860446) (lf 972886377069330480) (lf 954862087049461892)) (node (lf 12416639157) (lf 131954818023496) (lf 12416639157) (lf 12416639157)) (node (lf 1663131) (lf 972862741596012564) (lf 1663131) (lf 1663131)) (node (lf 141304224719085) (lf 17180262408) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 53330676293663) (lf 1008922875703066708) (lf 1153055660864077932) (lf 53330676293663)) (node (lf 11806208975238779568160) (lf 6715398563727063498796) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047258149) (lf 1044925283906158628) (lf 7047258149) (lf 7047258149)) (node (lf 3162407) (lf 747678904554356756) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3309923) (lf 9076870023447705403414) (lf 7158066364012550996100)) (node (lf 1062952877763674276) (lf 83568655319064) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 129757137707210) (lf 918839882334961728) (lf 129757137707210) (lf 129757137707210)) (node (lf 8855504637150434525356) (lf 138005084799044) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1171471) (lf 83568655622168) (lf 140753461166112) (lf 1171471)) (node (lf 134702591025301) (lf 116559775957036) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 698140415009931276) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664461525) (lf 1062930883167813640) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 819738705199775878) (lf 1080971124496269356) (lf 891813885987291192) (lf 819738705199775878)) (node (lf 1564861) (lf 138552693194836) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 137998776008726) (lf 6510338135) (lf 6510338135)) (node (lf 141303419248833) (lf 972886377069330440) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 10773348923200854310916) (lf 1179678) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630403) (lf 7527172396562072010796) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 91269867536422) (lf 7047274567) (lf 7047274567)) (node (lf 3195187) (lf 972858889278455828) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1006706695) (lf 3457393) (lf 1062940778772611104) (lf 1006706695)) (node (lf 91276186993368266130636814) (lf 6715425574329711493144) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 6510207049) (lf 1008916274136858696) (lf 6510207049) (lf 6510207049)) (node (lf 131957436268774) (lf 140750776483867) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 9731948684) (lf 13422362659) (lf 8707691955289546227748) (lf 9731948684)) (node (lf 34638307581975) (lf 100067638165556) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288969) (lf 85221680873486) (lf 6510288969) (lf 6510288969)) (node (lf 7986667575) (lf 140747554865160) (lf 7986667575) (lf 7986667575))) (node (node (lf 48932092846103) (lf 918841538447507508) (lf 1071965570347876420) (lf 48932092846103)) (node (lf 4362575925) (lf 918829986595848222) (lf 4362575925) (lf 4362575925)) (node (lf 141302345490649) (lf 137999849668640) (lf 141302345490649) (lf 141302345490649)) (node (lf 3178761) (lf 1108016358136594440) (lf 3178761) (lf 3178761))) (node (node (lf 10847144912192639614982) (lf 112159850332190) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 126457260597442) (lf 864786791201767470) (lf 126457260597442) (lf 126457260597442)) (node (lf 16577781927) (lf 140748629696550) (lf 16577781927) (lf 16577781927)) (node (lf 3522875) (lf 8781713109969049321492) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1188963496369373188) (lf 3506557) (lf 972878680487821344) (lf 1188963496369373188)) (node (lf 62126769446957) (lf 9298023787849274884120) (lf 62126769446957) (lf 62126769446957)) (node (lf 16309199059) (lf 10402136072) (lf 16309199059) (lf 16309199059)) (node (lf 13577312605488510992432) (lf 1130537662458789992) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1220629) (lf 15033720928) (lf 891803990382641190) (lf 1220629)) (node (lf 9076626847213796245654) (lf 123157516910646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778267) (lf 1107970730014720014) (lf 778267) (lf 778267)) (node (lf 7047159865) (lf 891802890870751240) (lf 7047159865) (lf 7047159865))) (node (node (lf 118757524684948) (lf 1135007172595253302) (lf 1153040265150922822) (lf 118757524684948)) (node (lf 532543) (lf 105558351282206) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 135247849324571) (lf 1876163) (lf 1876163)) (node (lf 3162391) (lf 738668407435853838) (lf 3162391) (lf 3162391))) (node (node (lf 15570616484) (lf 1135006071808557108) (lf 15570616484) (lf 15570616484)) (node (lf 5973286981) (lf 1080959575597432878) (lf 5973286981) (lf 5973286981)) (node (lf 13355938164705535279146) (lf 134150821412912) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3211591) (lf 140747554947094) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 7969885235038023893014) (lf 1204357)) (node (lf 26941055082509) (lf 116558433779736) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214667) (lf 8265006136212335362102) (lf 5302214667) (lf 5302214667)) (node (lf 139104127639725) (lf 140754334187576) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95117487743115) (lf 112159850332195) (lf 1062968266563715104) (lf 95117487743115)) (node (lf 64324987297813) (lf 14227767326) (lf 64324987297813) (lf 64324987297813)) (node (lf 990910679573217428) (lf 138004547862536) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2007157) (lf 140754334695542) (lf 2007157) (lf 2007157))) (node (node (lf 30238650343447) (lf 810742501865848876) (lf 1062968266563715120) (lf 30238650343447)) (node (lf 12416639129) (lf 13690912844) (lf 12416639129) (lf 12416639129)) (node (lf 6510321741) (lf 1130533258775068692) (lf 6510321741) (lf 6510321741)) (node (lf 9445872513900345131196) (lf 1062950674377408520) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10625756967207516225560) (lf 138551552344150) (lf 1153056760912593012) (lf 10625756967207516225560)) (node (lf 141300197744825) (lf 7527082324569524437036) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852564517) (lf 1071946881670430756) (lf 7852564517) (lf 7852564517)) (node (lf 3309863) (lf 891794094777696276) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3309929) (lf 747687700647411744) (lf 2483101701)) (node (lf 1062952877763625100) (lf 6641602569237720039448) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062970472097464460) (lf 8855355995265201438784) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1957999) (lf 17181925444) (lf 1957999) (lf 1957999))) (node (node (lf 9961448981879698046982) (lf 548894) (lf 747687701318516772) (lf 9961448981879698046982)) (node (lf 9002857885867424759956) (lf 138550008840236) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777753) (lf 85221546786828) (lf 1777753) (lf 1777753)) (node (lf 1135041812513980628) (lf 82465519747080) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 100065759912070) (lf 819750800632234030) (lf 1153030368606601272) (lf 100065759912070)) (node (lf 2056381) (lf 131956428636256) (lf 2056381) (lf 2056381)) (node (lf 6376054863) (lf 1044920335768289302) (lf 6376054863) (lf 6376054863)) (node (lf 1157563658807279808) (lf 1098987168514752520) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 11611185285) (lf 12214992950) (lf 11611185285) (lf 11611185285)) (node (lf 46734143692805) (lf 94563771990060) (lf 46734143692805) (lf 46734143692805)) (node (lf 7449927719) (lf 972868789379727398) (lf 7449927719) (lf 7449927719)) (node (lf 3424565) (lf 1098959680723877908) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617368583) (lf 3252619) (lf 140748628738080) (lf 2617368583)) (node (lf 96218744414351) (lf 7084369463003828371480) (lf 96218744414351) (lf 96218744414351)) (node (lf 7583932489) (lf 131948912230478) (lf 7583932489) (lf 7583932489)) (node (lf 131957436235950) (lf 1062968269717995608) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1187980) (lf 13691543628) (lf 8781541981979301953572) (lf 1187980)) (node (lf 93696104730989123407855638) (lf 12080234548) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311307448473) (lf 137998239137806) (lf 119311307448473) (lf 119311307448473)) (node (lf 135805928259766) (lf 101158828113928) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 31337759285257) (lf 98966985949236) (lf 1044953867785797700) (lf 31337759285257)) (node (lf 8389107765) (lf 1008901980485435422) (lf 8389107765) (lf 8389107765)) (node (lf 140752589668572) (lf 10402431008) (lf 140752589668572) (lf 140752589668572)) (node (lf 3293449) (lf 140746883858444) (lf 3293449) (lf 3293449))) (node (node (lf 12282290311) (lf 138548129792030) (lf 12282290311) (lf 12282290311)) (node (lf 126457193447558) (lf 7527172397661583638574) (lf 126457193447558) (lf 126457193447558)) (node (lf 7047258185) (lf 10402431024) (lf 7047258185) (lf 7047258185)) (node (lf 3440961) (lf 1153055654958497812) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1188989885655097350) (lf 3408255) (lf 1107986671322202144) (lf 1188989885655097350)) (node (lf 1369155863667154988) (lf 918817892639277080) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1744981) (lf 137999849668616) (lf 1744981) (lf 1744981)) (node (lf 141303419347177) (lf 140754334580840) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 83418980840614172431630340) (lf 16107044931) (lf 1153040263003439142) (lf 83418980840614172431630340)) (node (lf 35737953558581) (lf 112163071557696) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810643) (lf 85222083526676) (lf 1810643) (lf 1810643)) (node (lf 13872483031964266987576) (lf 91262686642184) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 1269787) (lf 918844286085726280) (lf 9076870049835984470086) (lf 1269787)) (node (lf 4228243487) (lf 918844280247222302) (lf 4228243487) (lf 4228243487)) (node (lf 1892547) (lf 17181925408) (lf 1892547) (lf 1892547)) (node (lf 3408159) (lf 9076870019049658892302) (lf 3408159) (lf 3408159))) (node (node (lf 1400875) (lf 1080973871396290632) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 7527136372163099492404) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943819) (lf 17181138992) (lf 16040943819) (lf 16040943819)) (node (lf 3457357) (lf 7305658333195195957270) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 9076770944255903072278) (lf 1204359)) (node (lf 90673421238059478307651620) (lf 138548666662936) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679437) (lf 900819986804178998) (lf 1679437) (lf 1679437)) (node (lf 139104396091597) (lf 138003205521476) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112711552868493) (lf 13087408214) (lf 1062977062656868384) (lf 112711552868493)) (node (lf 101716973740197) (lf 16912449566) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269854716052) (lf 138005084798984) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 8389566549) (lf 738671705165299720) (lf 8389566549) (lf 8389566549))) (node (node (lf 47830836371475) (lf 918828892922937388) (lf 1071984262045827120) (lf 47830836371475)) (node (lf 12953526425) (lf 14227767374) (lf 12953526425) (lf 12953526425)) (node (lf 8389369933) (lf 140754333892628) (lf 8389369933) (lf 8389369933)) (node (lf 210014640652382) (lf 108856349327368) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 352291) (lf 10201727000) (lf 352291) (lf 352291)) (node (lf 1153027620231151800) (lf 7084369473998944649260) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241445) (lf 1107975678689460260) (lf 15638241445) (lf 15638241445)) (node (lf 3457325) (lf 1107966880112705556) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483200005) (lf 3244397) (lf 1062939679260966944) (lf 2483200005)) (node (lf 34637904994343) (lf 9297933715856727310360) (lf 34637904994343) (lf 34637904994343)) (node (lf 7449731143) (lf 1080969471202017344) (lf 7449731143) (lf 7449731143)) (node (lf 7584210991) (lf 1062958374113345606) (lf 7584210991) (lf 7584210991))) (node (node (lf 96216999387275) (lf 11678277678) (lf 891802890870849572) (lf 96216999387275)) (node (lf 1499191) (lf 109962840309806) (lf 1499191) (lf 1499191)) (node (lf 6510288983) (lf 1130512367516958732) (lf 6510288983) (lf 6510288983)) (node (lf 1135041811574325428) (lf 828744798566531080) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 13745439023113) (lf 900827139535339566) (lf 9076861034940148318264) (lf 13745439023113)) (node (lf 2056383) (lf 864785690750451742) (lf 2056383) (lf 2056383)) (node (lf 6375989279) (lf 1098963531296833558) (lf 6375989279) (lf 6375989279)) (node (lf 3195139) (lf 1071975465952673800) (lf 3195139) (lf 3195139))) (node (node (lf 15369281669) (lf 1179726) (lf 15369281669) (lf 15369281669)) (node (lf 97926681079912863791333380) (lf 1080958476085805100) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 1062940781927301158) (lf 16040927463) (lf 16040927463)) (node (lf 3506487) (lf 9002839851673342902292) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4765048839) (lf 3539321) (lf 118753161773088) (lf 4765048839)) (node (lf 855780147877691534) (lf 8264961083723387158552) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1513262256589733960) (lf 8855446078252865290324) (lf 1513262256589733960) (lf 1513262256589733960)) (node (lf 62129856946225) (lf 1108004263508508699) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 82814444134824463330082835) (lf 639043) (lf 9076861023945032040484) (lf 82814444134824463330082835)) (node (lf 135802505339063) (lf 131953475846196) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311240331416) (lf 891797947900542990) (lf 119311240331416) (lf 119311240331416)) (node (lf 7986913369) (lf 127550328406024) (lf 7986913369) (lf 7986913369))) (node (node (lf 48930482233353) (lf 1135006073083625524) (lf 1071986461069115460) (lf 48930482233353)) (node (lf 16980123837) (lf 98961281417246) (lf 16980123837) (lf 16980123837)) (node (lf 876645) (lf 118757658394656) (lf 876645) (lf 876645)) (node (lf 3457291) (lf 9076861010750892507148) (lf 3457291) (lf 3457291))) (node (node (lf 127005875364007) (lf 864786795630952494) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 9298059828740921819182) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145191) (lf 118757658394672) (lf 16175145191) (lf 16175145191)) (node (lf 3547567) (lf 828744798566613014) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2885804043) (lf 3539327) (lf 127550328700960) (lf 2885804043)) (node (lf 12282405043) (lf 1134990677303214104) (lf 12282405043) (lf 12282405043)) (node (lf 48933972254741) (lf 101165472088072) (lf 48933972254741) (lf 48933972254741)) (node (lf 140753663541484) (lf 1108015258624950299) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 99516071190661) (lf 16913031292) (lf 1153056755678101542) (lf 99516071190661)) (node (lf 4362543159) (lf 123158187999296) (lf 4362543159) (lf 4362543159)) (node (lf 1827027) (lf 1130494775867523092) (lf 1827027) (lf 1827027)) (node (lf 2056435) (lf 101158828245000) (lf 2056435) (lf 2056435))) (node (node (lf 1269899) (lf 1080976071694614604) (lf 1153052360986968152) (lf 1269899)) (node (lf 12953575599) (lf 1080976068271767582) (lf 12953575599) (lf 12953575599)) (node (lf 1925283) (lf 137999715532836) (lf 1925283) (lf 1925283)) (node (lf 3211553) (lf 675621311187435540) (lf 3211553) (lf 3211553))) (node (node (lf 11745468587) (lf 131951059927118) (lf 11745468587) (lf 11745468587)) (node (lf 7047028745) (lf 9298023803242437673012) (lf 7047028745) (lf 7047028745)) (node (lf 68726792478765) (lf 891813891691561016) (lf 68726792478765) (lf 68726792478765)) (node (lf 3244369) (lf 1062931982679670806) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 90119) (lf 3424597) (lf 7969822184643240591382) (lf 90119)) (node (lf 8633859947400709554314) (lf 95667712540696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15570903238) (lf 9298077846437966217268) (lf 15570903238) (lf 15570903238)) (node (lf 110016824881924623630630988) (lf 1062950677531951160) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11476787339) (lf 13087408158) (lf 17180426272) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 11677319198) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974708232082422267924) (lf 108862053597192) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13651122103080490516530) (lf 1130538762373087342) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 954846693886673028) (lf 13086867486) (lf 1107986671322202160) (lf 954846693886673028)) (node (lf 4362543129) (lf 116561655005256) (lf 4362543129) (lf 4362543129)) (node (lf 2056403) (lf 137998641954836) (lf 2056403) (lf 2056403)) (node (lf 1711436585662906428) (lf 129749620228104) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 86441664369572064459407374) (lf 123156241842254) (lf 9076870070726705397868) (lf 86441664369572064459407374)) (node (lf 35738221944865) (lf 116554004594718) (lf 35738221944865) (lf 35738221944865)) (node (lf 7315726437) (lf 1130512369127571492) (lf 7315726437) (lf 7315726437)) (node (lf 3227941) (lf 8781325800401094754324) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597579) (lf 3195235) (lf 1153049058022850582) (lf 1597579)) (node (lf 130303739076749) (lf 918817891967811608) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 1008906378532208694) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127393965) (lf 130852286480452) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918828891648401546) (lf 810737553325326360) (lf 1108015258624950304) (lf 918828891648401546)) (node (lf 103916265447573) (lf 109962706092076) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426780905495) (lf 17181925384) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576213) (lf 891794094777597960) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 84023517546404981246148614) (lf 94568939438124) (lf 140753461166128) (lf 84023517546404981246148614)) (node (lf 516123) (lf 14227783764) (lf 516123) (lf 516123)) (node (lf 16980353237) (lf 747682760361295894) (lf 16980353237) (lf 16980353237)) (node (lf 141304224686305) (lf 134148203773960) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1466531) (lf 819738704729260056) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 864785691690139692) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 137999849750566) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 828743699055116308) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 91262686642208) (lf 11074183301)) (node (lf 61026049810471) (lf 7822203197156533583896) (lf 61026049810471) (lf 61026049810471)) (node (lf 5302231113) (lf 8855446067257749012544) (lf 5302231113) (lf 5302231113)) (node (lf 110620845065368920025317422) (lf 1130537660177088582) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 95667176464518) (lf 12886237248) (lf 1098968476816900132) (lf 95667176464518)) (node (lf 65424767508503) (lf 123156980039726) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287332377) (lf 1107970729880502284) (lf 53332287332377) (lf 53332287332377)) (node (lf 974935) (lf 1071939182068416520) (lf 974935) (lf 974935))) (node (node (lf 48930482233367) (lf 1135002774548742190) (lf 972886377069330500) (lf 48930482233367)) (node (lf 2056363) (lf 1080958476085461022) (lf 2056363) (lf 2056363)) (node (lf 6510321697) (lf 90170355646496) (lf 6510321697) (lf 6510321697)) (node (lf 3449251) (lf 1071986461069115400) (lf 3449251) (lf 3449251))) (node (node (lf 56628540203047) (lf 16912613500) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687948871) (lf 8264961095818015064110) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911047) (lf 1130537658029604902) (lf 16040911047) (lf 16040911047)) (node (lf 3440955) (lf 1107966880113000468) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13355901063) (lf 3416479) (lf 17180262432) (lf 13355901063)) (node (lf 35737416622125) (lf 864774697110732824) (lf 35737416622125) (lf 35737416622125)) (node (lf 5704933395) (lf 137998641561608) (lf 5704933395) (lf 5704933395)) (node (lf 62129722695729) (lf 1071984265065775208) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14161207443) (lf 1335382) (lf 1071947978161651750) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 12214452278) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761931) (lf 1071941932995690510) (lf 761931) (lf 761931)) (node (lf 7852597337) (lf 17180131336) (lf 7852597337) (lf 7852597337))) (node (node (lf 119309428007063) (lf 107214598225974) (lf 140753863868484) (lf 119309428007063)) (node (lf 4362592311) (lf 1080963973643681822) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 138004682096672) (lf 1892581) (lf 1892581)) (node (lf 3244303) (lf 1071934784021987342) (lf 3244303) (lf 3244303))) (node (node (lf 15637880997) (lf 1135002773273673774) (lf 15637880997) (lf 15637880997)) (node (lf 57730333745223) (lf 1080959575597367342) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080992019110461640) (lf 138004547862576) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3293509) (lf 1062931982679539734) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 891795194289618966) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 109961363914776) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 7527136373262611120182) (lf 1663051) (lf 1663051)) (node (lf 132507057873101) (lf 1107986671322202139) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1206988890263601156) (lf 98965710725172) (lf 1071965570347876384) (lf 1206988890263601156)) (node (lf 31339638464533) (lf 13422362654) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510599237781) (lf 127553751547912) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577880243) (lf 140753864188020) (lf 16577880243) (lf 16577880243))) (node (node (lf 954862087250813060) (lf 138551552344094) (lf 1071965570347876400) (lf 954862087250813060)) (node (lf 101717107974297) (lf 138551887888456) (lf 101717107974297) (lf 101717107974297)) (node (lf 9224371956932425629850) (lf 1044920335634071572) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224719037) (lf 101159633616904) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 53330676293657) (lf 1135023665269669972) (lf 1153056760375722092) (lf 53330676293657)) (node (lf 11806208975238779502624) (lf 8264925065921484406828) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 7315693637) (lf 1130531060825522212) (lf 7315693637) (lf 7315693637)) (node (lf 3211559) (lf 81367081943060) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3342691) (lf 1153052356557783062) (lf 1089541)) (node (lf 1062944631225090188) (lf 1008889885857398808) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 120960038027404) (lf 7822338327135587500096) (lf 120960038027404) (lf 120960038027404)) (node (lf 9298240007368015970476) (lf 135250333057092) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 25840603750411) (lf 107212584960024) (lf 1108019656671526944) (lf 25840603750411)) (node (lf 134702322458773) (lf 11543429164) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511405016791359471638) (lf 85221546655756) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 139104664461493) (lf 1071938082556772360) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 83573018345606) (lf 1135001675037114412) (lf 1071957873766465592) (lf 83573018345606)) (node (lf 1548467) (lf 15033172054) (lf 1548467) (lf 1548467)) (node (lf 6510338127) (lf 85222218039318) (lf 6510338127) (lf 6510338127)) (node (lf 141304157569248) (lf 1044943972181000200) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 10773348927598900822020) (lf 11543904300) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663171) (lf 8855337969871575646252) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 137999849914406) (lf 7047274535) (lf 7047274535)) (node (lf 3277107) (lf 1044916484390125588) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1543577607) (lf 3482023) (lf 1071947978161569824) (lf 1543577607)) (node (lf 91277957943850287122169894) (lf 7084360455804573614104) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7583948873) (lf 1080973869248528456) (lf 7583948873) (lf 7583948873)) (node (lf 1080995317913796782) (lf 140750777180230) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9731948684) (lf 13423108168) (lf 9076626836764408348708) (lf 9731948684)) (node (lf 65425170161703) (lf 105565196386356) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510288921) (lf 738675560569667598) (lf 6510288921) (lf 6510288921)) (node (lf 16577872102) (lf 90162369658888) (lf 16577872102) (lf 16577872102))) (node (node (lf 18143619751945) (lf 98966985883700) (lf 1098987168514752580) (lf 18143619751945)) (node (lf 4362575917) (lf 95662746484766) (lf 4362575917) (lf 4362575917)) (node (lf 141302345474265) (lf 10402267168) (lf 141302345474265) (lf 141302345474265)) (node (lf 3211529) (lf 140753461166088) (lf 3211529) (lf 3211529))) (node (node (lf 12282355879) (lf 9664315422) (lf 12282355879) (lf 12282355879)) (node (lf 109964519030918) (lf 7822284274044454305838) (lf 109964519030918) (lf 109964519030918)) (node (lf 15503777959) (lf 140754334040102) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 9076861015148939018260) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205143286557491204) (lf 3539325) (lf 1062950674377408544) (lf 9740205143286557491204)) (node (lf 1369129474381430828) (lf 900803493592891416) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14295916691) (lf 90170355646472) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107241) (lf 1108013062084804712) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 46730922074117) (lf 15033172035) (lf 1071947978161815590) (lf 46730922074117)) (node (lf 9076653869361651826838) (lf 131953610063926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 680011) (lf 140747891392526) (lf 680011) (lf 680011)) (node (lf 1693418338862825560) (lf 1071946878649925640) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 972878684850667668) (lf 105564055650368) (lf 9076843028238220197958) (lf 972878684850667668)) (node (lf 4228309039) (lf 954868679756480542) (lf 4228309039) (lf 4228309039)) (node (lf 1876131) (lf 135250333057056) (lf 1876131) (lf 1876131)) (node (lf 3211543) (lf 1153022669206519822) (lf 3211543) (lf 3211543))) (node (node (lf 127555698213028) (lf 918834389206007862) (lf 127555698213028) (lf 127555698213028)) (node (lf 7047028805) (lf 7084369478396991160372) (lf 7047028805) (lf 7047028805)) (node (lf 16040960235) (lf 138005084799024) (lf 16040960235) (lf 16040960235)) (node (lf 3227975) (lf 738672805482364950) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 9076689879462610255894) (lf 1335429)) (node (lf 59926672416805) (lf 10201251864) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772262603) (lf 8855301946572114755638) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091621) (lf 108862053597252) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 112709673787531) (lf 112163273441356) (lf 1071975465952673824) (lf 112709673787531)) (node (lf 93091568025198314593337380) (lf 704542) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834406036) (lf 130852286480392) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852679253) (lf 1062927584632881160) (lf 7852679253) (lf 7852679253))) (node (node (lf 47830836387863) (lf 819749701120606252) (lf 1108004263508508720) (lf 47830836387863)) (node (lf 12953526453) (lf 123158993305676) (lf 12953526453) (lf 12953526453)) (node (lf 8389402717) (lf 1071941933398343700) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345000124) (lf 1071957873766367240) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1297089473536073752) (lf 1135030262339436640) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 141300197728441) (lf 8264952087519248678956) (lf 141300197728441) (lf 141300197728441)) (node (lf 6778560549) (lf 1130534359360454692) (lf 6778560549) (lf 6778560549)) (node (lf 3326247) (lf 972858889278324756) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3342697) (lf 90163174998048) (lf 4630585349)) (node (lf 1433647) (lf 7084324427007554584600) (lf 1433647) (lf 1433647)) (node (lf 129757137707148) (lf 954868679756595264) (lf 129757137707148) (lf 129757137707148)) (node (lf 7584211051) (lf 1130522267014070342) (lf 7584211051) (lf 7584211051))) (node (node (lf 9961593105863866925062) (lf 1597470) (lf 9076545771971115532324) (lf 9961593105863866925062)) (node (lf 9002839869819446395028) (lf 98967723868206) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348821) (lf 828747552983023628) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135041812513980596) (lf 738672804676943880) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 100065692762246) (lf 819750794189783086) (lf 8781623057767711047736) (lf 100065692762246)) (node (lf 1564851) (lf 138553498501216) (lf 1564851) (lf 1564851)) (node (lf 778327) (lf 1062934734277804054) (lf 778327) (lf 778327)) (node (lf 141303352131776) (lf 1107994367903711240) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 15369347237) (lf 12886081600) (lf 15369347237) (lf 15369347237)) (node (lf 55531042086981) (lf 1080958476085739564) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986798663) (lf 1130522264866586662) (lf 7986798663) (lf 7986798663)) (node (lf 3359031) (lf 140747420860436) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764852231) (lf 3375481) (lf 101158828245024) (lf 4764852231)) (node (lf 131403384971407) (lf 7527091320773662916632) (lf 131403384971407) (lf 131403384971407)) (node (lf 7584096333) (lf 138546787303502) (lf 7584096333) (lf 7584096333)) (node (lf 131407344877742) (lf 1130533263338471512) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1204243) (lf 13690830915) (lf 9076689887159191650340) (lf 1204243)) (node (lf 93696104703966975552176150) (lf 116560312827956) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709622395033) (lf 828747553117241358) (lf 123709622395033) (lf 123709622395033)) (node (lf 16577773750) (lf 4563664904) (lf 16577773750) (lf 16577773750))) (node (node (lf 48929945329673) (lf 107214464008244) (lf 1062977062656868420) (lf 48929945329673)) (node (lf 8389107757) (lf 1080959575597105182) (lf 8389107757) (lf 8389107757)) (node (lf 140752589668568) (lf 16844881952) (lf 140752589668568) (lf 140752589668568)) (node (lf 3326217) (lf 6789140486433576091660) (lf 3326217) (lf 3326217))) (node (node (lf 15503646887) (lf 819749699845537836) (lf 15503646887) (lf 15503646887)) (node (lf 1646665) (lf 900815588220796974) (lf 1646665) (lf 1646665)) (node (lf 7584161865) (lf 16844881968) (lf 7584161865) (lf 7584161865)) (node (lf 3473729) (lf 738672804677025814) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1188989885655097348) (lf 3441023) (lf 140749836845088) (lf 1188989885655097348)) (node (lf 1466419) (lf 954846689524039704) (lf 1466419) (lf 1466419)) (node (lf 64327135158341) (lf 3221446664) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153054011731837160) (lf 1071986464089030764) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 99516071190675) (lf 16107724912) (lf 9076861025044543668262) (lf 99516071190675)) (node (lf 31339772813337) (lf 12885540928) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810635) (lf 738675560972320788) (lf 1810635) (lf 1810635)) (node (lf 1693418338057388088) (lf 91264028819464) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 253979) (lf 918844288233209928) (lf 1153056757825585222) (lf 253979)) (node (lf 516143) (lf 109956397858846) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 747687708499165220) (lf 1892515) (lf 1892515)) (node (lf 3440927) (lf 1153052356020912142) (lf 3440927) (lf 3440927))) (node (node (lf 3154485291) (lf 112159850348620) (lf 3154485291) (lf 3154485291)) (node (lf 57729259970569) (lf 864790089736650804) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224444023324234301610) (lf 17181925424) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457359) (lf 1153012774138593302) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 1153040261929697302) (lf 1335431)) (node (lf 90673421238059478307651596) (lf 774702701744472088) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5167996997) (lf 8855337975369133785142) (lf 5167996997) (lf 5167996997)) (node (lf 139104396091565) (lf 127553751547972) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112711552835717) (lf 10939990040) (lf 1071984262045827104) (lf 112711552835717)) (node (lf 101716973740181) (lf 95669054717996) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426915254343) (lf 135247849283592) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389566517) (lf 747678904554258440) (lf 8389566517) (lf 8389566517))) (node (node (lf 47832446984211) (lf 918841537910636588) (lf 140753058463792) (lf 47832446984211)) (node (lf 864792845495992472) (lf 704590) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101305045) (lf 85222217744406) (lf 15101305045) (lf 15101305045)) (node (lf 210014640652350) (lf 118753161936904) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 417827) (lf 83572547633176) (lf 417827) (lf 417827)) (node (lf 140750441922748) (lf 7527091331768779194412) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443613413) (lf 1130538757407031332) (lf 16443613413) (lf 16443613413)) (node (lf 3359023) (lf 140747420729364) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630683653) (lf 3309933) (lf 1071946878649925664) (lf 4630683653)) (node (lf 26941189316623) (lf 7084333434206809341976) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302181903) (lf 954868679890862144) (lf 5302181903) (lf 5302181903)) (node (lf 62129856700463) (lf 1130533262130511942) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 96216999387271) (lf 13087653934) (lf 972867685371478052) (lf 96216999387271)) (node (lf 31339772796967) (lf 112161863598126) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348761) (lf 1044920335097200652) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023543) (lf 82467935666184) (lf 2023543) (lf 2023543))) (node (node (lf 31337759301653) (lf 107214061289518) (lf 9076870042139403075640) (lf 31337759301653)) (node (lf 1466539) (lf 918828887084204062) (lf 1466539) (lf 1466539)) (node (lf 778271) (lf 1130537656955863062) (lf 778271) (lf 778271)) (node (lf 3219847) (lf 1108004263508508680) (lf 3219847) (lf 3219847))) (node (node (lf 99517413499013) (lf 14228258900) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 8264952088618760306734) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 1130533259983028262) (lf 16577798375) (lf 16577798375)) (node (lf 3522871) (lf 9076626827968315326484) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10134610055) (lf 3187075) (lf 127550328537120) (lf 10134610055)) (node (lf 1071961176664260774) (lf 9297978751853001097240) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1513271052682756168) (lf 9298239993616737894484) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 7584211049) (lf 140751985139800) (lf 7584211049) (lf 7584211049))) (node (node (lf 10134659219) (lf 1597518) (lf 9003083054849314373668) (lf 10134659219)) (node (lf 101717107859607) (lf 138550545711156) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159866572952) (lf 972862741193359374) (lf 123159866572952) (lf 123159866572952)) (node (lf 7986913337) (lf 129749620097032) (lf 7986913337) (lf 7986913337))) (node (node (lf 48932092911641) (lf 900819991971561526) (lf 1108015258624950340) (lf 48932092911641)) (node (lf 12685058221) (lf 1008905279020367902) (lf 12685058221) (lf 12685058221)) (node (lf 942181) (lf 127553751547936) (lf 942181) (lf 942181)) (node (lf 3490059) (lf 1153051256375050252) (lf 3490059) (lf 3490059))) (node (node (lf 8486322024707295297670) (lf 918829991159496750) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 8855355985369596788782) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257865) (lf 138003205521456) (lf 15638257865) (lf 15638257865)) (node (lf 3178821) (lf 82467935748118) (lf 3178821) (lf 3178821)))) (node (node (node (lf 80396297311661228071944203) (lf 107212585435160) (lf 129749620391968) (lf 80396297311661228071944203)) (node (lf 12148170899) (lf 9298113859841822457880) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 138001057775624) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753663541480) (lf 140754334613612) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 117108257235077) (lf 107213926793246) (lf 972878680487821360) (lf 117108257235077)) (node (lf 3825655833) (lf 131954281152576) (lf 3825655833) (lf 3825655833)) (node (lf 1827019) (lf 85222083657748) (lf 1827019) (lf 1827019)) (node (lf 2056427) (lf 4563795976) (lf 2056427) (lf 2056427))) (node (node (lf 18144022421519) (lf 1080976073842098252) (lf 1153056759033544792) (lf 18144022421519)) (node (lf 12819292335) (lf 5772001310) (lf 12819292335) (lf 12819292335)) (node (lf 1990851) (lf 828752501791981604) (lf 1990851) (lf 1990851)) (node (lf 3244321) (lf 6789077440436839301140) (lf 3244321) (lf 3244321))) (node (node (lf 11611234443) (lf 138548129792078) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745161) (lf 7822338320538517733428) (lf 57730333745161) (lf 57730333745161)) (node (lf 68727060930637) (lf 1130512370469748792) (lf 68727060930637) (lf 68727060930637)) (node (lf 3293521) (lf 1071939182068629526) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 548871) (lf 3359063) (lf 8707691947592964833302) (lf 548871)) (node (lf 1417261) (lf 98966247473176) (lf 1417261) (lf 1417261)) (node (lf 127557845983430) (lf 1008905279020580916) (lf 127557845983430) (lf 127557845983430)) (node (lf 110016824881924623630630956) (lf 1130533261190987832) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624270987) (lf 94567664214060) (lf 972886377069330464) (lf 13624270987)) (node (lf 1482805) (lf 12080021534) (lf 1482805) (lf 1482805)) (node (lf 134704738771155) (lf 138001997414408) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577896691) (lf 140753461534830) (lf 16577896691) (lf 16577896691))) (node (node (lf 954862087250813074) (lf 13086933022) (lf 108856349327408) (lf 954862087250813074)) (node (lf 11511056563710617616408) (lf 13422477384) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1728667) (lf 891797948303196180) (lf 1728667) (lf 1728667)) (node (lf 1711436585126035516) (lf 130849266073608) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 35736342749209) (lf 131954482479182) (lf 1153052362329145452) (lf 35736342749209)) (node (lf 35737953509409) (lf 1135023662652096542) (lf 35737953509409) (lf 35737953509409)) (node (lf 7852597349) (lf 972867689868099620) (lf 7852597349) (lf 7852597349)) (node (lf 3309861) (lf 9002686729286012026900) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335443) (lf 3228003) (lf 9076861016248450646038) (lf 1335443)) (node (lf 130304812884109) (lf 83568118448152) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939107644646129676) (lf 1008906378532274230) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9298240007368016167116) (lf 138004682096708) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 918828891447050372) (lf 89620398850072) (lf 140753326932000) (lf 918828891447050372)) (node (lf 101716973625493) (lf 112161729380396) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 698136016963354636) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664576181) (lf 972858889278226440) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100615582834835) (lf 1008900885470511148) (lf 1108019656671526960) (lf 100615582834835)) (node (lf 417835) (lf 123159530176596) (lf 417835) (lf 417835)) (node (lf 16980353229) (lf 1130494776001740822) (lf 16980353229) (lf 16980353229)) (node (lf 141304224686273) (lf 135247849619464) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1351717) (lf 864774701003046936) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 864785692227010604) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 828753601303609382) (lf 7449944167) (lf 7449944167)) (node (lf 3309873) (lf 81368424251412) (lf 3309873) (lf 3309873)))) (node (node (node (lf 90169886736517) (lf 3342703) (lf 91264028819488) (lf 90169886736517)) (node (lf 34637770711055) (lf 783709903817916440) (lf 34637770711055) (lf 34637770711055)) (node (lf 6510207053) (lf 8855355999663247949896) (lf 6510207053) (lf 6510207053)) (node (lf 132507192090799) (lf 1107994370387132486) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 95667109314694) (lf 12885450816) (lf 1107975676205858852) (lf 95667109314694)) (node (lf 30239992635415) (lf 131953073193006) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973385289) (lf 698139315632504846) (lf 5973385289) (lf 5973385289)) (node (lf 974903) (lf 1098960780235292680) (lf 974903) (lf 974903))) (node (node (lf 31337759301641) (lf 819754099167117364) (lf 1044943972181000260) (lf 31337759301641)) (node (lf 9224227824150015983770) (lf 819750793317302302) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510288929) (lf 137999715434528) (lf 6510288929) (lf 6510288929)) (node (lf 3482023) (lf 1108015258624950280) (lf 3482023) (lf 3482023))) (node (node (lf 10846928735012479320070) (lf 95667175669790) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217785703672605851654) (lf 8855256906177794457646) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 1107976778201088038) (lf 16040911015) (lf 16040911015)) (node (lf 3473723) (lf 9076689878363098628116) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13356032135) (lf 3441021) (lf 101159633616928) (lf 13356032135)) (node (lf 62125695688749) (lf 8265006119719660945432) (lf 62125695688749) (lf 62125695688749)) (node (lf 7718232147) (lf 85222217662472) (lf 7718232147) (lf 7718232147)) (node (lf 7584194609) (lf 1130534363923857512) (lf 7584194609) (lf 7584194609))) (node (node (lf 14161436819) (lf 704579) (lf 1107976775717486630) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 116560447045686) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761883) (lf 1130534357884059662) (lf 761883) (lf 761883)) (node (lf 7852597305) (lf 90163174998024) (lf 7852597305) (lf 7852597305))) (node (node (lf 119309428007061) (lf 1008906383028650038) (lf 8560262136579375169606) (lf 119309428007061)) (node (lf 4362592303) (lf 1135007169977434142) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 134150821412896) (lf 1925349) (lf 1925349)) (node (lf 3522835) (lf 1107963581577822222) (lf 3522835) (lf 3522835))) (node (node (lf 12349391012) (lf 98965710815284) (lf 12349391012) (lf 12349391012)) (node (lf 48933166964745) (lf 8855392014166615818286) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925227) (lf 130852286480432) (lf 1925227) (lf 1925227)) (node (lf 3342661) (lf 1071939182068498454) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 1107967979624628246) (lf 1106053)) (node (lf 59926403964965) (lf 112160387203096) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302231115) (lf 7822284278442500816950) (lf 5302231115) (lf 5302231115)) (node (lf 132507057873069) (lf 1130538758749208632) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9887797121270128132100) (lf 100065222352950) (lf 1107994367903711264) (lf 9887797121270128132100)) (node (lf 64325255864357) (lf 13690830878) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771093) (lf 138004279394312) (lf 134704738771093) (lf 134704738771093)) (node (lf 16309182643) (lf 140754334679156) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237015) (lf 783720904101576748) (lf 1107994367903711280) (lf 1237015)) (node (lf 12953526455) (lf 13690847308) (lf 12953526455) (lf 12953526455)) (node (lf 1810525) (lf 1130531059751780372) (lf 1810525) (lf 1810525)) (node (lf 141304224653533) (lf 891813885987192840) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1297071879269629976) (lf 131948912230467) (lf 9076897093423981297774) (lf 1297071879269629976)) (node (lf 11806208975238511067168) (lf 8855220876281263800364) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7315693605) (lf 1062939682415673380) (lf 7315693605) (lf 7315693605)) (node (lf 3227943) (lf 828743699054985236) (lf 3227943) (lf 3227943)))) (node (node (node (lf 872488965) (lf 3178857) (lf 9076897045045469675542) (lf 872488965)) (node (lf 1062952877763674252) (lf 1134990677302820888) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 129756131049612) (lf 918839882871832640) (lf 129756131049612) (lf 129756131049612)) (node (lf 9298226494919463764140) (lf 138005219033156) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 43433863536651) (lf 1134996726496591896) (lf 140753863868448) (lf 43433863536651)) (node (lf 6936804533563976614036) (lf 123156845821996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215052822) (lf 738675560435449868) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664330421) (lf 1098959680723648520) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 100065759912082) (lf 1135014320024813612) (lf 1098979471933341752) (lf 100065759912082)) (node (lf 1548459) (lf 16107044950) (lf 1548459) (lf 1548459)) (node (lf 794719) (lf 137998776172566) (lf 794719) (lf 794719)) (node (lf 141304157569216) (lf 1062958370958917640) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 88255274414894044026257412) (lf 11678122030) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 9298059827641410191404) (lf 1728707) (lf 1728707)) (node (lf 7986864231) (lf 891803996086911014) (lf 7986864231) (lf 7986864231)) (node (lf 3375413) (lf 1062930883168043028) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617319431) (lf 3391859) (lf 1098969576328445984) (lf 2617319431)) (node (lf 91277957943850287122169870) (lf 7379508360984463310872) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7584096335) (lf 1135017065582280776) (lf 7584096335) (lf 7584096335)) (node (lf 1080995317913796782) (lf 140754334302278) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9731948684) (lf 13422362691) (lf 891802890871013412) (lf 9731948684)) (node (lf 65424633159703) (lf 109963242962996) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622493385) (lf 747682759824424974) (lf 123709622493385) (lf 123709622493385)) (node (lf 135805928259766) (lf 91262015504392) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 31338296188949) (lf 954862087988478004) (lf 1107994367903711300) (lf 31338296188949)) (node (lf 8389140541) (lf 954858784151683102) (lf 8389140541) (lf 8389140541)) (node (lf 123709958095064) (lf 16844718112) (lf 123709958095064) (lf 123709958095064)) (node (lf 3227913) (lf 9076473701182937939980) (lf 3227913) (lf 3227913))) (node (node (lf 11745419399) (lf 116557896908830) (lf 11745419399) (lf 11745419399)) (node (lf 1035937878814244998) (lf 864786791738638382) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1908841) (lf 101165472088112) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 1153051256911921172) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1188989884648439812) (lf 3359103) (lf 1071957873766367264) (lf 1188989884648439812)) (node (lf 1369155862660497452) (lf 900803494129762328) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 16309182611) (lf 137999715434504) (lf 16309182611) (lf 16309182611)) (node (lf 141303419363565) (lf 1130538761970434152) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 46732801155093) (lf 15033983072) (lf 1153030367398641702) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 138550679928886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765570287955020955674) (lf 698140415546802196) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 1693418338862825528) (lf 1107975676205760520) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 118759605084310) (lf 107215269314624) (lf 9076861042636729712710) (lf 118759605084310)) (node (lf 4228309023) (lf 1080969471201902622) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 138005219033120) (lf 1925351) (lf 1925351)) (node (lf 3277079) (lf 8781623034677966864398) (lf 3277079) (lf 3277079))) (node (node (lf 15570763942) (lf 105562780581952) (lf 15570763942) (lf 15570763942)) (node (lf 4899512329) (lf 7527091336166825705524) (lf 4899512329) (lf 4899512329)) (node (lf 15906726091) (lf 135250333057072) (lf 15906726091) (lf 15906726091)) (node (lf 3293511) (lf 9076536757075279380502) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597573) (lf 3539291) (lf 1153030366324899862) (lf 1597573)) (node (lf 59926672416781) (lf 123155503644696) (lf 59926672416781) (lf 59926672416781)) (node (lf 13758980235) (lf 9298023804341949300790) (lf 13758980235) (lf 13758980235)) (node (lf 132507057823949) (lf 138001997414468) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 95117487743109) (lf 13087408206) (lf 1108004263508508704) (lf 95117487743109)) (node (lf 93091568025198314593337364) (lf 15033171998) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098997070630109332) (lf 138004682096648) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 64329148440629) (lf 675621309442588680) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 47832447000599) (lf 900814494413422636) (lf 140751984590896) (lf 47832447000599)) (node (lf 106115288703129) (lf 131955086458956) (lf 106115288703129) (lf 106115288703129)) (node (lf 6241820749) (lf 1130538756333289492) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513899808129212) (lf 1098979471933243400) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 303139) (lf 1135039058432458864) (lf 303139) (lf 303139)) (node (lf 106115624304824) (lf 8855247897879028072492) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906709733) (lf 1098968479434702884) (lf 15906709733) (lf 15906709733)) (node (lf 3375405) (lf 1062930883167911956) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483134469) (lf 3391851) (lf 90164517175328) (lf 2483134469)) (node (lf 26941189349415) (lf 774702704563159064) (lf 26941189349415) (lf 26941189349415)) (node (lf 5302214727) (lf 105558888267840) (lf 5302214727) (lf 5302214727)) (node (lf 7584211047) (lf 1044943975603830854) (lf 7584211047) (lf 7584211047))) (node (node (lf 9961593105864873598986) (lf 11544059948) (lf 828752495148138532) (lf 9961593105864873598986)) (node (lf 9002857884217955877012) (lf 100067235512366) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973401685) (lf 85221546950668) (lf 5973401685) (lf 5973401685)) (node (lf 1135041812513849524) (lf 747680004065902600) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1253401) (lf 878301994572759086) (lf 9003056044246666379320) (lf 1253401)) (node (lf 1564843) (lf 138554572243056) (lf 1564843) (lf 1564843)) (node (lf 6376054815) (lf 1130533258909286422) (lf 6376054815) (lf 6376054815)) (node (lf 1157563658807279808) (lf 140750776483848) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 12148056197) (lf 13422952520) (lf 12148056197) (lf 12148056197)) (node (lf 97926681115943860034904130) (lf 8265096202707324796972) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986798631) (lf 1044926383417786406) (lf 7986798631) (lf 7986798631)) (node (lf 3408183) (lf 7969822183543728963604) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2617434119) (lf 3424633) (lf 4563796000) (lf 2617434119)) (node (lf 105015105872015) (lf 819738700300075032) (lf 105015105872015) (lf 105015105872015)) (node (lf 7584096329) (lf 1135030259721961550) (lf 7584096329) (lf 7584096329)) (node (lf 1974385) (lf 1071975468972752984) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 13691805772) (lf 8781695104366632828964) (lf 1543675923)) (node (lf 93696104730989123407757334) (lf 12080300084) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123159866671304) (lf 85221681168398) (lf 123159866671304) (lf 123159866671304)) (node (lf 135805928259766) (lf 108856349032456) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 48932092846101) (lf 1008905283517022260) (lf 1108013059601662020) (lf 48932092846101)) (node (lf 12953559221) (lf 1135002771930857502) (lf 12953559221) (lf 12953559221)) (node (lf 140752589652184) (lf 108862053597216) (lf 140752589652184) (lf 140752589652184)) (node (lf 3358987) (lf 828739301008605196) (lf 3358987) (lf 3358987))) (node (node (lf 15503515783) (lf 918828891647868972) (lf 15503515783) (lf 15503515783)) (node (lf 4899528773) (lf 8265042160611307880494) (lf 4899528773) (lf 4899528773)) (node (lf 13282160193960349040712) (lf 108862053597232) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3506497) (lf 747680004065984534) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1138699) (lf 3473791) (lf 108856349327392) (lf 1138699)) (node (lf 3691421747) (lf 83568655712280) (lf 3691421747) (lf 3691421747)) (node (lf 46734814781461) (lf 10402267144) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153054011731837160) (lf 1130534364192292972) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 117108257235091) (lf 16912769148) (lf 9076897053841562697766) (lf 117108257235091)) (node (lf 3825655861) (lf 116561118134336) (lf 3825655861) (lf 3825655861)) (node (lf 2056413) (lf 1130493676355878932) (lf 2056413) (lf 2056413)) (node (lf 1693417238545760312) (lf 891803990382395400) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 221203) (lf 109962102161480) (lf 9076861052532334362712) (lf 221203)) (node (lf 516127) (lf 109956934729758) (lf 516127) (lf 516127)) (node (lf 1990891) (lf 1130494776941264932) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 1153056754067488782) (lf 3490079) (lf 3490079))) (node (node (lf 3020251147) (lf 1080976070419546188) (lf 3020251147) (lf 3020251147)) (node (lf 7047159881) (lf 7822284277342989189172) (lf 7047159881) (lf 7047159881)) (node (lf 1941613) (lf 101165472186424) (lf 1941613) (lf 1941613)) (node (lf 3178833) (lf 972859988790083606) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 8707908120375079010326) (lf 1597575)) (node (lf 90673421238057828838834188) (lf 783709901133430808) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7315497029) (lf 9298059833138968330294) (lf 7315497029) (lf 7315497029)) (node (lf 132507057627309) (lf 138004279394372) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 774698310208405636) (lf 10201096216) (lf 1108013059601661984) (lf 774698310208405636)) (node (lf 134702322573477) (lf 98967589650476) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106488855) (lf 135250333057032) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564533) (lf 81367081844744) (lf 7852564533) (lf 7852564533))) (node (node (lf 47830836371463) (lf 94568939372588) (lf 1071986461069115440) (lf 47830836371463)) (node (lf 516157) (lf 15033172046) (lf 516157) (lf 516157)) (node (lf 15101305037) (lf 137998775877654) (lf 15101305037) (lf 15101305037)) (node (lf 210014640521278) (lf 127550328700936) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1351843) (lf 774702708455473176) (lf 1351843) (lf 1351843)) (node (lf 140750441922744) (lf 819749695953223724) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906676901) (lf 140748495478820) (lf 15906676901) (lf 15906676901)) (node (lf 3457327) (lf 738671705970737172) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630814725) (lf 3342701) (lf 1098968476816801824) (lf 4630814725)) (node (lf 61026184060967) (lf 7379481339386699038744) (lf 61026184060967) (lf 61026184060967)) (node (lf 7449731087) (lf 9298113881832055013440) (lf 7449731087) (lf 7449731087)) (node (lf 7449960527) (lf 1071965573368102982) (lf 7449960527) (lf 7449960527))) (node (node (lf 783705509597364358) (lf 12080930868) (lf 1044925280483147812) (lf 783705509597364358)) (node (lf 31339772796951) (lf 11677581358) (lf 31339772796951) (lf 31339772796951)) (node (lf 5973401673) (lf 1062934733606715404) (lf 5973401673) (lf 5973401673)) (node (lf 974963) (lf 891795194289242120) (lf 974963) (lf 974963))) (node (node (lf 48929945346069) (lf 1008901984982138926) (lf 9076897063737167347768) (lf 48929945346069)) (node (lf 1466523) (lf 954857684640038942) (lf 1466523) (lf 1466523)) (node (lf 1843297) (lf 1107970730551590934) (lf 1843297) (lf 1843297)) (node (lf 3293443) (lf 1062977062656868360) (lf 3293443) (lf 3293443))) (node (node (lf 125906229502117) (lf 1179734) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943859833552900) (lf 7379517380278345973806) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257863) (lf 1071947981182058534) (lf 15638257863) (lf 15638257863)) (node (lf 3277113) (lf 891794094777991188) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 129749620228128) (lf 11208351879)) (node (lf 1071952929991475342) (lf 7527136356769936703512) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1513271053890732104) (lf 85221546491912) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 62129856913457) (lf 140754334449752) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013707411) (lf 14228414548) (lf 1153052357497307172) (lf 12013707411)) (node (lf 135802102669479) (lf 105565330604086) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008925627771322520) (lf 1044920335231418382) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 7986815065) (lf 130849265942536) (lf 7986815065) (lf 7986815065))) (node (node (lf 48932092846089) (lf 900827140072210486) (lf 140753326932036) (lf 48932092846089)) (node (lf 16980091061) (lf 900819985864507422) (lf 16980091061) (lf 16980091061)) (node (lf 827427) (lf 138004279394336) (lf 827427) (lf 827427)) (node (lf 3522827) (lf 9076473702282449567758) (lf 3522827) (lf 3522827))) (node (node (lf 12416508069) (lf 95667175931950) (lf 12416508069) (lf 12416508069)) (node (lf 5973286983) (lf 954858784151945262) (lf 5973286983) (lf 5973286983)) (node (lf 16175145189) (lf 127553751547952) (lf 16175145189) (lf 16175145189)) (node (lf 3195205) (lf 891795194289324054) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9597722763) (lf 1335440) (lf 130849266237472) (lf 9597722763)) (node (lf 16308936883) (lf 1008889885857857560) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632900) (lf 10402430984) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140753663525096) (lf 1099009161364930670) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 117110136316053) (lf 98966985670686) (lf 1062950674377408560) (lf 117110136316053)) (node (lf 35737953542169) (lf 138551351017536) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056415) (lf 137998641790996) (lf 2056415) (lf 2056415)) (node (lf 2072701) (lf 108856349163528) (lf 2072701) (lf 2072701))) (node (node (lf 86441664234464075638292494) (lf 1135019267223158860) (lf 8781713156148537688168) (lf 86441664234464075638292494)) (node (lf 105565935550638) (lf 123151745400862) (lf 105565935550638) (lf 105565935550638)) (node (lf 1990819) (lf 90170355908644) (lf 1990819) (lf 1990819)) (node (lf 3293473) (lf 7305586274501646270484) (lf 3293473) (lf 3293473))) (node (node (lf 15772000427) (lf 1135023663994601556) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906183) (lf 918833285802065972) (lf 128107668906183) (lf 128107668906183)) (node (lf 68727060930605) (lf 972878684984377400) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342673) (lf 1107967979624464406) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 155659) (lf 3408215) (lf 8781478923887937257494) (lf 155659)) (node (lf 26941055131685) (lf 100065759117336) (lf 26941055131685) (lf 26941055131685)) (node (lf 127557845983430) (lf 9298239976024551850036) (lf 127557845983430) (lf 127557845983430)) (node (lf 110016382146554406048989228) (lf 1071957876786708536) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7453250302387237781643) (lf 95668451541038) (lf 1044943972181000224) (lf 7453250302387237781643)) (node (lf 31339638579237) (lf 12214255646) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311307530389) (lf 118757658394632) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443662547) (lf 140754334629998) (lf 16443662547) (lf 16443662547))) (node (node (lf 7822230218758660702340) (lf 123156241842206) (lf 130849266237488) (lf 7822230218758660702340)) (node (lf 106115288719541) (lf 123158724870216) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056395) (lf 1130512368053829652) (lf 2056395) (lf 2056395)) (node (lf 14020088509751603462204) (lf 135247849455624) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 53328528793625) (lf 138551552344142) (lf 9076897092324469669996) (lf 53328528793625)) (node (lf 11806208975238779568176) (lf 131948912230430) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258181) (lf 1130522264732368932) (lf 7047258181) (lf 7047258181)) (node (lf 3326245) (lf 738671705165398036) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597587) (lf 3260771) (lf 1153051257046138902) (lf 1597587)) (node (lf 846771849111306380) (lf 954846689523646488) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886871693) (lf 1080963973643943990) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007368016167084) (lf 134150821412932) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 918828891648401540) (lf 107212584894488) (lf 1108016358136594464) (lf 918828891648401540)) (node (lf 134702591025317) (lf 11543363628) (lf 134702591025317) (lf 134702591025317)) (node (lf 103366625961301253300994070) (lf 698139315498287116) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 134706483601589) (lf 1044916484389896200) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 100615582834823) (lf 1080958479508570156) (lf 140753863868464) (lf 100615582834823)) (node (lf 11584834534455200006170) (lf 131955623329876) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1826911) (lf 85222217875478) (lf 1826911) (lf 1826911)) (node (lf 141304224555201) (lf 17180426248) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 10773132750418740527108) (lf 83572548026392) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 680003) (lf 8855301941074556616748) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 1130504672680280102) (lf 7986815079) (lf 7986815079)) (node (lf 3326257) (lf 891794094777827348) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1105927) (lf 3375473) (lf 891803990382395424) (lf 1105927)) (node (lf 61026049777679) (lf 9297942723055982067736) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583948877) (lf 954873077803106376) (lf 7583948877) (lf 7583948877)) (node (lf 132507192058031) (lf 1130538759688732742) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9731948684) (lf 13087801408) (lf 140748494602276) (lf 9731948684)) (node (lf 65424633258023) (lf 138550143057966) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973385241) (lf 698140415144149006) (lf 5973385241) (lf 5973385241)) (node (lf 7986667575) (lf 1107967979624251400) (lf 7986667575) (lf 7986667575))) (node (node (lf 48929945346057) (lf 918833290969448500) (lf 1062958370958917700) (lf 48929945346057)) (node (lf 1548349) (lf 864786790262095902) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600517664) (lf 91269867290656) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3547567) (lf 140753326931976) (lf 3547567) (lf 3547567))) (node (node (lf 10847144907794593103878) (lf 105562780467230) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821732469624815622) (lf 7527136368864564609070) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 1130538757541249062) (lf 16577781959) (lf 16577781959)) (node (lf 3506491) (lf 8707908119275567382548) (lf 3506491) (lf 3506491)))) (node (node (node (lf 891803995751956615) (lf 3473789) (lf 891813885987192864) (lf 891803995751956615)) (node (lf 62126769446959) (lf 8855301930079440338968) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839151123) (lf 137998775795720) (lf 5839151123) (lf 5839151123)) (node (lf 7584161841) (lf 1099005862830047336) (lf 7584161841) (lf 7584161841))) (node (node (lf 7748434236364146507923) (lf 1597526) (lf 8781478932684030279718) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 12214517814) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778323) (lf 1098963530759962638) (lf 778323) (lf 778323)) (node (lf 7852466233) (lf 90164517175304) (lf 7852466233) (lf 7852466233))) (node (node (lf 101165338640532) (lf 1080963977066709046) (lf 8781623065464292442182) (lf 101165338640532)) (node (lf 4362592287) (lf 918839882200645662) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 138005084799008) (lf 1990885) (lf 1990885)) (node (lf 3277077) (lf 140747018076174) (lf 3277077) (lf 3277077))) (node (node (lf 127555698213028) (lf 954862086713409588) (lf 127555698213028) (lf 127555698213028)) (node (lf 57729259986953) (lf 1008901980485763118) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 138004682096688) (lf 7449976939) (lf 7449976939)) (node (lf 3162439) (lf 1107967979624333334) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 140747555242006) (lf 1138821)) (node (lf 33538393350181) (lf 10201186328) (lf 33538393350181) (lf 33538393350181)) (node (lf 7181279307) (lf 864791189785149494) (lf 7181279307) (lf 7181279307)) (node (lf 139104127639757) (lf 140749837656120) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1207006484530044932) (lf 107214598701110) (lf 140750776483872) (lf 1207006484530044932)) (node (lf 64325255864341) (lf 639006) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269854716114) (lf 129752774836232) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9224480056519836713138) (lf 140753998405750) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 17044108140563) (lf 878297596391964716) (lf 140750776483888) (lf 17044108140563)) (node (lf 106115288719513) (lf 116561923440716) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321749) (lf 1062934734143586324) (lf 6510321749) (lf 6510321749)) (node (lf 9445872513900345131228) (lf 972878680487821320) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1297089471455674392) (lf 138549404860502) (lf 1153056760509939822) (lf 1297089471455674392)) (node (lf 11806208974138999439392) (lf 7379508371979579588652) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 7852564549) (lf 1130533259848810532) (lf 7852564549) (lf 7852564549)) (node (lf 3260711) (lf 81368424120340) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409359877) (lf 3211625) (lf 1153056754604359702) (lf 1409359877)) (node (lf 8707709974640019669132) (lf 6420241640352802766872) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097464460) (lf 8265060184905422045248) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007367613317292) (lf 17181139012) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 43433863667727) (lf 1335326) (lf 140753998102560) (lf 43433863667727)) (node (lf 9002857885867424759972) (lf 131952938975276) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038389123694614) (lf 747682759690207244) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 134705544077493) (lf 1107966880112607240) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 819738705199775878) (lf 810743601377476654) (lf 7969885253729721565240) (lf 819738705199775878)) (node (lf 1548443) (lf 16912449622) (lf 1548443) (lf 1548443)) (node (lf 6510338079) (lf 891797948437413910) (lf 6510338079) (lf 6510338079)) (node (lf 141304157438144) (lf 1071965570347876360) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 12148121765) (lf 12080775220) (lf 12148121765) (lf 12148121765)) (node (lf 46734412161093) (lf 8855355984270085161004) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927751) (lf 1130512369261789222) (lf 7449927751) (lf 7449927751)) (node (lf 3391797) (lf 1071938082557001748) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764803079) (lf 3424627) (lf 1107976775717404704) (lf 4764803079)) (node (lf 91277957943849737030778894) (lf 8264952076524132401176) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6510190665) (lf 116554004594766) (lf 6510190665) (lf 6510190665)) (node (lf 131957436268718) (lf 1044953871208480856) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1187982) (lf 13423370312) (lf 1071946878650187812) (lf 1187982)) (node (lf 93696104730989123407855654) (lf 112162266251316) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622493337) (lf 85221681004558) (lf 123709622493337) (lf 123709622493337)) (node (lf 16577872054) (lf 3221487624) (lf 16577872054) (lf 16577872054))) (node (node (lf 48930482233365) (lf 954870335466537012) (lf 140750776483908) (lf 48930482233365)) (node (lf 4094074925) (lf 95663283355678) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214564942040) (lf 101165472088096) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260681) (lf 1107962482066194444) (lf 3260681) (lf 3260681))) (node (node (lf 15503581351) (lf 131951059927070) (lf 15503581351) (lf 15503581351)) (node (lf 1035937878814244998) (lf 8855301942174068244526) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584161893) (lf 138001057775664) (lf 7584161893) (lf 7584161893)) (node (lf 3408193) (lf 1153052356423565332) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740205143286557491204) (lf 3383707) (lf 1098979471933243424) (lf 9740205143286557491204)) (node (lf 1369155863667154990) (lf 918817892102406168) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1089987672217763986) (lf 91269867290632) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 141303419363561) (lf 140753058881640) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 46732801122309) (lf 16107462768) (lf 8707836071577133973542) (lf 46732801122309)) (node (lf 1515577) (lf 109964048269376) (lf 1515577) (lf 1515577)) (node (lf 1827037) (lf 1130485979774369812) (lf 1827037) (lf 1827037)) (node (lf 1693418338862694456) (lf 140748494503944) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 118759605084308) (lf 1080971125838446656) (lf 1153051260267364422) (lf 118759605084308)) (node (lf 516151) (lf 1135012667535654942) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 17181138976) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 9076861011850404134926) (lf 3359007) (lf 3359007))) (node (node (lf 15570763940) (lf 954868683783176256) (lf 15570763940) (lf 15570763940)) (node (lf 57730333745221) (lf 8264961099116549947444) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726059) (lf 138005219033136) (lf 15906726059) (lf 15906726059)) (node (lf 3342663) (lf 1153011674626949142) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 8781623039076013375510) (lf 1138823)) (node (lf 59926403915789) (lf 131951596797976) (lf 59926403915789) (lf 59926403915789)) (node (lf 1053954476615417994) (lf 900819986267308086) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507057823917) (lf 118757658394692) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 112709673787525) (lf 9664380995) (lf 140751984590880) (lf 112709673787525)) (node (lf 93091568007182266614972436) (lf 16107044894) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1098999269653364884) (lf 134150821412872) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389566565) (lf 81366008102920) (lf 8389566565) (lf 8389566565))) (node (node (lf 30238650327059) (lf 900814488306475052) (lf 1062977062656868400) (lf 30238650327059)) (node (lf 12416622745) (lf 138552156323916) (lf 12416622745) (lf 12416622745)) (node (lf 8389369941) (lf 140747891441684) (lf 8389369941) (lf 8389369941)) (node (lf 9335178535360133824700) (lf 140749836845064) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 319523) (lf 1135039060579942512) (lf 319523) (lf 319523)) (node (lf 1153027620231151800) (lf 9297969755648862617644) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 1130537657895387172) (lf 16443580645) (lf 16443580645)) (node (lf 3391789) (lf 1071938082556870676) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630618117) (lf 3195245) (lf 891802890870751264) (lf 4630618117)) (node (lf 26941189349391) (lf 8855211858086892765208) (lf 26941189349391) (lf 26941189349391)) (node (lf 6375989319) (lf 1008911876090347584) (lf 6375989319) (lf 6375989319)) (node (lf 7584211023) (lf 1130531063107223622) (lf 7584211023) (lf 7584211023))) (node (node (lf 9961593105864873598982) (lf 13087637548) (lf 90164517273636) (lf 9961593105864873598982)) (node (lf 9002857885867424645268) (lf 105564793733166) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106603545) (lf 891797947766325260) (lf 48934106603545) (lf 48934106603545)) (node (lf 1103514964915290292) (lf 82466593488904) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 18143619768341) (lf 900815593925050414) (lf 1153049060304551992) (lf 18143619768341)) (node (lf 1564827) (lf 783720896249823262) (lf 1564827) (lf 1564827)) (node (lf 778319) (lf 1071941933532561430) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 1044953867785797640) (lf 3162371) (lf 3162371))) (node (node (lf 15369412773) (lf 13691387980) (lf 15369412773) (lf 15369412773)) (node (lf 97926090784102505085681668) (lf 1008900880974135340) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6912794663) (lf 1130531060959739942) (lf 6912794663) (lf 6912794663)) (node (lf 3424567) (lf 8707691946493453205524) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764917767) (lf 3449251) (lf 108856349163552) (lf 4764917767)) (node (lf 131403384938639) (lf 7822239225953552613400) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396716473472877428808) (lf 1008922871206690900) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 7584211053) (lf 1130534362850115672) (lf 7584211053) (lf 7584211053))) (node (node (lf 3422740499) (lf 1335374) (lf 8781713118765142343716) (lf 3422740499)) (node (lf 101717107957911) (lf 123157382692916) (lf 101717107957911) (lf 101717107957911)) (node (lf 123159866671256) (lf 137998239301646) (lf 123159866671256) (lf 123159866671256)) (node (lf 7986913385) (lf 118753161641992) (lf 7986913385) (lf 7986913385))) (node (node (lf 31338296188937) (lf 1080962877555081268) (lf 140753058463812) (lf 31338296188937)) (node (lf 12953559213) (lf 918833285130780702) (lf 12953559213) (lf 12953559213)) (node (lf 843877) (lf 138001997414432) (lf 843877) (lf 843877)) (node (lf 3440907) (lf 8707691942095406694412) (lf 3440907) (lf 3440907))) (node (node (lf 100617059360903) (lf 819750799357165614) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166964805) (lf 8855337970971087274030) (lf 48933166964805) (lf 48933166964805)) (node (lf 132506789404873) (lf 138001997414448) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522881) (lf 82466593570838) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1006739467) (lf 3506559) (lf 118753161936928) (lf 1006739467)) (node (lf 92487031301390908245950482) (lf 1080947480969461784) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327403610181) (lf 16844718088) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507124990184) (lf 1130537662727225452) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 117110136283283) (lf 16912449603) (lf 1153055656166457382) (lf 117110136283283)) (node (lf 35737953558553) (lf 12885606464) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810587) (lf 747682760227078164) (lf 1810587) (lf 1810587)) (node (lf 2072827) (lf 1071947978161569800) (lf 2072827) (lf 2072827))) (node (node (lf 1269907) (lf 954875284275494988) (lf 9076870059731589120088) (lf 1269907)) (node (lf 12953575607) (lf 1080973869248479262) (lf 12953575607) (lf 12953575607)) (node (lf 1925315) (lf 90170355744804) (lf 1925315) (lf 1925315)) (node (lf 3178785) (lf 675621310113693716) (lf 3178785) (lf 3178785))) (node (node (lf 7181017131) (lf 116557896908878) (lf 7181017131) (lf 7181017131)) (node (lf 5973286921) (lf 8265006135112823734324) (lf 5973286921) (lf 5973286921)) (node (lf 68726792478797) (lf 138001057873976) (lf 68726792478797) (lf 68726792478797)) (node (lf 3211601) (lf 1044917583901753366) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 8781695096670051434518) (lf 1204363)) (node (lf 90673421238059478307602444) (lf 819738698689265688) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5167947789) (lf 954863182198456374) (lf 5167947789) (lf 5167947789)) (node (lf 139104127590605) (lf 129752774836292) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918813498284261508) (lf 13087473688) (lf 140753058463776) (lf 918813498284261508)) (node (lf 134702322573461) (lf 100067101294636) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426915254295) (lf 138005219033096) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852433461) (lf 828743699054886920) (lf 7852433461) (lf 7852433461))) (node (node (lf 47832447049751) (lf 107213927071788) (lf 1108015258624950320) (lf 47832447049751)) (node (lf 499763) (lf 16107044942) (lf 499763) (lf 499763)) (node (lf 16980386013) (lf 738675561106538518) (lf 16980386013) (lf 16980386013)) (node (lf 210014103650366) (lf 129749620391944) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1368227) (lf 783709907710230552) (lf 1368227) (lf 1368227)) (node (lf 140750441906360) (lf 8264961094718503436332) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443547813) (lf 140754334023716) (lf 16443547813) (lf 16443547813)) (node (lf 3178801) (lf 9002749779680795328532) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000375941) (lf 3162479) (lf 1107975676205760544) (lf 10000375941)) (node (lf 61026184060943) (lf 7527055291976643887128) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028197523471) (lf 1080969471202082880) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449927759) (lf 1130534361642156102) (lf 7449927759) (lf 7449927759))) (node (node (lf 79174434898054) (lf 13087703092) (lf 1062939679261065252) (lf 79174434898054)) (node (lf 31339772698647) (lf 116559910174766) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401625) (lf 1071941932861472780) (lf 5973401625) (lf 5973401625)) (node (lf 7986896951) (lf 972859988789870600) (lf 7986896951) (lf 7986896951))) (node (node (lf 18143619768329) (lf 1080959579020197934) (lf 1153055657374416952) (lf 18143619768329)) (node (lf 2056371) (lf 94563771711518) (lf 2056371) (lf 2056371)) (node (lf 6510321753) (lf 1130538756467507222) (lf 6510321753) (lf 6510321753)) (node (lf 3350935) (lf 1108013059601661960) (lf 3350935) (lf 3350935))) (node (node (lf 8412526040113556504708) (lf 15033565280) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 819750794927980590) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 1130534359494672422) (lf 15638257831) (lf 15638257831)) (node (lf 3359035) (lf 1044916484390289428) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355835527) (lf 3375485) (lf 130849266073632) (lf 13355835527)) (node (lf 1071961176664260750) (lf 864774696573861912) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1513271053890715720) (lf 85221680726024) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 7584210993) (lf 1062977065811017832) (lf 7584210993) (lf 7584210993))) (node (node (lf 14161191059) (lf 14227767363) (lf 1153055656032239652) (lf 14161191059)) (node (lf 135802102669463) (lf 109963377180726) (lf 135802102669463) (lf 135802102669463)) (node (lf 778333) (lf 1130531059349127182) (lf 778333) (lf 778333)) (node (lf 7986815033) (lf 134148203479048) (lf 7986815033) (lf 7986815033))) (node (node (lf 101715094462613) (lf 100066497511478) (lf 1099009158747635780) (lf 101715094462613)) (node (lf 16980091053) (lf 954863182198259742) (lf 16980091053) (lf 16980091053)) (node (lf 843843) (lf 129752774836256) (lf 843843) (lf 843843)) (node (lf 3195149) (lf 747675606019473422) (lf 3195149) (lf 3195149))) (node (node (lf 15637733541) (lf 95667175997486) (lf 15637733541) (lf 15637733541)) (node (lf 7047028807) (lf 95663283617838) (lf 7047028807) (lf 7047028807)) (node (lf 15638241481) (lf 138004279394352) (lf 15638241481) (lf 15638241481)) (node (lf 3227973) (lf 972859988789952534) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11476770955) (lf 1179715) (lf 134148203773984) (lf 11476770955)) (node (lf 12282388627) (lf 1134990677303279640) (lf 12282388627) (lf 12282388627)) (node (lf 102762089264516544363790356) (lf 16844881928) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1990771) (lf 1130537662861443182) (lf 1990771) (lf 1990771))) (node (node (lf 117110136283269) (lf 100066497314846) (lf 1071957873766367280) (lf 117110136283269)) (node (lf 4362543157) (lf 112163608428616) (lf 4362543157) (lf 4362543157)) (node (lf 1826971) (lf 828747553519894548) (lf 1826971) (lf 1826971)) (node (lf 1711436585663037532) (lf 118753161773064) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 86441664369572614550798358) (lf 1135019269370642508) (lf 9076861061328427384936) (lf 86441664369572614550798358)) (node (lf 1581121) (lf 131948912164894) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 137999715696676) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178789) (lf 7969669061156398088212) (lf 3178789) (lf 3178789))) (node (node (lf 11745452171) (lf 10200793112) (lf 11745452171) (lf 11745452171)) (node (lf 127557845983430) (lf 8265060178308352278580) (lf 127557845983430) (lf 127557845983430)) (node (lf 62129722466349) (lf 1044936279022436408) (lf 62129722466349) (lf 62129722466349)) (node (lf 3375445) (lf 140747555078166) (lf 3375445) (lf 3375445)))))))
set_option maxRecDepth 524288 in
private def p35196 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x312994c7ed263e071a993c03f014d4c961d185b309360f1a991c8050fd14c860068019091a0aa4083531f902e1e4298ec4fb08514c6e2e091f30aea192a98cc5c10daa4c5e2ba8652a62b4a3c4165313847a071a988c627261f15d4358530d8742163c23b83baa617019491b530988f20eea983c2cd25f94c162d984a3078d1d4603782eb902e1d42174c2e906660baa93bc19524ed4bf60cb92fc8ec721443b15303802200340945301801a04aa97fc197038e4ad403752fd8b5601540e452fb87520f223b6c8430ed90ade02f83cc85670adc19582b2a5f304c47c6815320d104c60a8815d1f2504b6098801902594bde856904105223e6a97ace971dbe0a4476552f386ce14bc93352f1a5e23e4c834813b1fbd4bc69788f8d02923dda978c155027a3f62977c0db02011ae628d86b5899a1532317c6b90ace1ad2315c62f0aca18aa976c51f0e4615423ccc84b0f3130f634d869f18794bae3968552a5d317ac32552e78d0a1aca972c37b05c54b8e2be8028a5c3036c09552df8ac6159432552dd89822842419c7cb106506a60ca8035042e06a2369c0db020d1b3e37b872e8aab1b3c2b786d283b7067c2e481da8aa7155427785528f9321e419387d90f914b6e16892d990e61ede42b87b6a5af0de432552d588d21a3a05fc07d017d4b4e0d081fb00514b462d9804f259f0f143f38070a553013c95452cda33e0c6408052cb8b721922964c2c103914b1e1bc8394a58b08cc32652c38b6e0f161d183c4a5830e8c02c83c6a57f09e41a252bd865e0d0411352bb833e17142bf52b9832e04fc1668069256f072495ac6510e914a6e02c886d87c221b24fec5c5253527a64fe89e90d32279a4fec69b0d3e27f2959c06d0f031e04958c85d0e951e8e42887a2a55f17540e392ad8ca220b23fdc8170ff54a6642d879e90db4a64436806ca5574a3c3fa52a987460f14953c06d0fcf1f9c436c85b0e911ffe436886f0ffd4a9600c801f017d4a8e1fc83df19094a860fc8258a53f11f494ec8651007215c401529b8cda192294cc3a3032e1e243f381c90d8e0f1a94bc195241a06b2430c365070d1d0643087411036151a94ac86510ab1bbc3a1c74310a94a4e1a6870087730e841dc52918efe4a3e42d87e6a51b13dc284842aa51706540d4528995de2a2c0c28a0aa50f052c09f81571ef54a1612c864ca50707343265281a4fe319409b8c60a4ff052c09f8ceca4fb0d44380527b8b72178a93cc3a10b0e0fac1dc52778516162401c81aaa4eb1ab438940a781b6040a051c0a3001e029a933d2670a8d49ce290842aa4e305cc1b6811102fd49be0b98371015e060292ac36524a949b635486a30afd49ae3618718a4d30d4c3008704a4cf0e2c932c81d103e1f5239dc4a90e2b48443b9439f8a4a1c52085c6f70e261c54342859b0afd0416082801102150e761cf832907391ce6005873b0e71498e0319224a4c31c7c92fd1a3103149762c481a8a4b70b84925525985020d1292bc27905c949561a6838aa4a7007c095525186ba0d7c0df47bd90861ef2927c1f9044d20fe42d883e99cb3394671850a8fc7205c3f1524d90ba1e02925c6850da14926142831aa48f16f4920524581ba0d12921c0db0f0f010c15581068e7f1cfc3c3408782f2021a1e5c3a9079549061d483cca47f170c2e5825aa46f0ea491b523d836200a2917c01f02651dbe917876ea47718c412f52398bd6192291bc5cb079948d60cf81daa4670384094523181b604a2917c86f103148b607a80fb005148ae2ba86b2a45307e412f52278a421242912c5c707a30ea41e852238752172c1e85221833e172c0ed521f86b20e6a90ec7e10ecf210c3b3483990a220e290dc6850d61486628f835d242f1bdc38a480590ba1f72002c0050002162c30383b9107221443ef47f390de20123a2c7450fe51e5e4318796a42b46b440d5213900a21bc42f480b903e202a908c7431011483e405881f0f7148363f188170f09482e3ee885d105d48260bc80bea40f1a6c1a88702a40b17ac313520390da21bc3d6520183f2096a8ffc5bb0bc547f62cb86b30ade178a8fdc5630d9947e62b785750c9147de2b185650c9147d629b91b0a3e7170436648498e8a21228f8d1a310bd47be29b86370e3147b61ab8394a3d70d5c18c8394a33b0c548ce51e9863e0b428f3c1a103460d128f1d1e3071147960fc822ca3c70e3c38f51998c6e46628f0c78910b61f6a8efc32d04b5477637b835f0c461c5a8edc363238d47668e48388a3af47241c351d5835e0d6c11347af90c61eba8e9c3ab075a142a117c4610951026e04d81bb045d474613c91cca39f0d3458551cd83f20d6c1a251cb85fe1a6c1c38701239346b43e751c784ea0b428e2c31102d9470e07e816ea383165c2f151bf8efe194642d8788818702bc061464f8c9e15b432840c38c763d8a060c0c1002e030a3ebc879070e1d1e3a387d6a37b18e4362871aa377049c0b651b98e3e46de12688750f3b212c3ce51b58c7246ce29d871ea36318dc38f479b90de1e6a8d7c0db005146b64318860a3571f348d4c86f0edd469e29c81730c6e0dd438f8181234b21dc3bac81f0ee9468e437886ca3430cac172519f862646761aa8394a3370d6c114519986d214dc38f919787160e3e436886f0f990e361c7831d071946560b9852f06ce05fa8c9c4130851) (ReplayFast.packedGroup 6 0xb42216c42d09e610ca9f1c5b700b208f421c886ca79700ec9e553e184ae171491a53a3a7464a6a245c46d0d16039a243c48b090d4f7e06a813b02414f762e4925aa7b70c3c1ca407f844217bc03f53d986ee0e5a9d2c45b0fee1fd4402928f27491d8e029935b047e1d8a9ebc6670cb643029eac279055902de100857e816b02dc00180b4a78b4a3c9e253d3847e27729e8c56d0c4901fe03f8202a79f106c3e153cd883a49e29e5c479076d4f261bc8398a78f170c1e852758a361242028c05124e94f164169308a55b4cb433392aca787046439c53c18a3a10a29dfc0f701cd4a6e01b929aa7131a149c44b758b1e0eea5aecb5d16ea044460c4b5d822a044c5ae53bda176127c86253bb86520bb29dcc4fb0aa14ede33785e2a76b2f7c08f8bbea76716ec99a53b18aae0ee2991d323078d4ebe27d854ca75b1fe43ef519984d246629d5c43b13714ea66c08d830a154e9e20f83b8a74b0ee42ab83c4a747482c98452ada55a4c229bfd3090b0e00ec417880507754dc60c28a0ea6d312e42658a6ca6a316a41e2532d80a24dfa994c5ab038d1fee3fd8830a613161c2ea53058b52199c1e292ffa556117286ac6670cbe4352979d2c325734c7c99952af8b2a178a94dc41f24f121b643692c2a4eb4e842db823b10d949ae8fb927aa4bb47e49c451db8e520e72437c5b9247121b63f78793038d218e15c812c815702ac39c485d80b24cb242dc5b510d9215e02592b890a316cc94d484f809a4bfa426c18925e5212e2d592ae9087160c9b848358b5e4ca2415c04926fd20a632c9368904f0134998455d80aa1572412c05926a1207e1d1930489bb016426e481d832a4972098c1570261205e37b9274902b14cc935418182e606020d6c1950359069e0ca81a6835706540d543b587420ed21dbc3a1076d0ef61d083bc90270bc48ed418382e6060a0bfc17302fd05f60b9817c838b065c0e243c787460f1a0e3c197038d1f661f7930881b31f6406c475b8fb21d6a3ddc7d90f751f0640f87c08eb3207c3ac47cb903e20723d3c7cb0f4d1d4e3e587528e7b205c39e47ed902e1fb23bec8170ef91cde42587368fe3212c3f8468390ae1a0a3d8c8570f61204643188108bd3218c2f447ab90c61eaa3aec8630eb91f0e43787c28eab21bc3aa47b390de1eca3abc8430ead1fe642887f88ef721443bd427790ba09da3afc85d0ebd002e42d800a8d07213c3414811909a1a0a2f4c8350bd115864158560901f20a42b0480d904e15823e3c8250ac113b640a84ec8f8b204427647c3901a13b23e0c81309d91eae40784ec864f1f1c19347a98f860c9a3b2c7c5064d1d763e0832684ef1ea413b47578f5609da06cc76501b101ee3ab807a8eab1d5403d475b8eba01ea3acc75b00f51cde3ac807a80171cdc005473d8e7a002a988c7090b364c429d0c5b700b24e7e21d83c4a73b170c97d535b80a64d6a990c16526414cce02c9332a64b0f9499242b787520ada96ac6f925a906a62c681a8a5870164961439f8dee0e7a937c53924dd47b61bc91eca4a3067492840e782ee039a347c6f90d1d080e0d08202882f0eac20b5195831246520dfc19d037d17ce37d85f28e271bdc38947118dee1c42387c6f70e1d0a0e0d1828288df0eb423747178dee1c5a1e7c5c7079d48860329220a3bb14948ee539b86760cd4172539984ae193a9cbc1cb02594e5632a864884631564321422b84560cb4118538d89da0c9c9c68812a61300ec9845393803e02729c8c5c324814e3e2f58624a3a30dec8e8538d903e1f1a045c20501154e2e14281068f271f2c3c953898b821b2a957c197047a19749575315a62a17521e4c5c7079120064318800a6130e842c39308a497172416e924aa70f018c911538580ca488a9c1c0df0a150eee1d083ba8393065c0e45359832e16ac9ac5329832e4d6c1239328a67f166c99f5381805e054c0375313832e4c4a404c4ed1012215c408537f8b564cc29bec05f07a14dee2c385a50cba17529bcc68526ef172436553758bd61c2431248338ea620cc2ea537390661d4a9b8c6630ba94dbe95a8068a6db16f41e99240a6d7018c99c4487890e142a1e7c3a900c60f3a41bc85d106d1d8642d8760908321444205369842a162c2118606a6cf1e24136536582c60a8a9b1c01f01894a660cb9298908b190c3c987cb10894d8610a842301191efe43787bf064d4d7e0cb823b00e24ad40e25331832e4cc29aec5950bd619ac314428f851e11ec078535b8b5e10fc1e244dd857e4cca24cc48d09b9125624a84f109311fae1ab82268ec702cc3b187eaa533071c1378789a5321e223b4c85b0ed115762ae855726b30afc0e442a385be04b214dc2a305360d12039c19700e5181e2f38606a6af0aa40825355807e46ba9a9c5710ae600a29a8c3a3059a4c14999931fa63e1fb21e6c3a90b760f32992c04f26494d3e3448344a69b19ac974482390ba208c2b052c9832e0134039c5b5259101c6038800100e54d2e1d0803307754d260af9230a68f19ac2dc864ca68b19ac91c53438cd619329a0d30f0c494cfe34287090d614ac610083448fbb4ac43ee533d80664c3299dc1970b6a0b340e453398b7a4cde1d483cd87fa0f3299ac6850d954cce0cb85b703914ade0cb8145057e4adc03853318476071a997c1cb0c9d4cb60cb85b703920ae4368532b8466)) (q (ReplayFast.packedGroup 6 0xe048798f451ede01247e5802f282e44e40a880690e9602ac40290250ed2155c2db85ab22da45fc9b58634a7bf00bc1f893ee8ed33dbc7a28049070243cc7e5802f282e44e40a8943c81571d243b486510e96065ca0182bf01aa157c0e280ab27bd50f603487490ca250de998911e834f0a2c0d354179f96505c8bf9437223d483e168920f095150de1c090f31e8a00bc7b78049265a1e44175941b87f201b2a0bcf45005e0e048798f6f0092506ca0b916d0b6e447c998879105d60f84036541b9e8a00bc7b7804900d20e048798f4503c643640178f6f00921d2c3a488050ca2447c998899d0aae16dc8c3916d0b2e506c31ad17507ee18d2a0dc00707fa501a31acf45005e4fbc8ad4381a88245fc1c08634933b164414880690f0206aa1c0c381288245fc7a28f6f0092513486c8031286e1d2c402924d0012461c4ce9025028a513c8ad82850516164c7e5941b020926767a29423288245fc7a2911f289a43640188f6f009250dc3a5924d0012461c2cb8805070250f400385c5289e0a2c7e580db0bc60f4ca298f5904560844065899ca8a700fc8ad938b8b264e2aa26d44103be45fa1c0d15b288245fc7a28f6f009251348c386351e8a00cca1b874b249a00241c0544d9e8a00cc7b78049223e04d400385c5287a51048bf945300d61d2c92681df21b2164c01a8f59288245fca268f4500663dbc0248135000e1714a1e944122fe514c035874b249a20141dc8419288245fc0ef90d92516081406780a2a8a7165c1e985e2a8373d140198471091a506c1dd54518d120a0aa27cf45009200c4034874b249a06ac2c9915aa89b164c1c0544b807e0422a23c01902015106a20915b0b523d141f38f6f006650e2a1ecf451ede0124a23943ca893162401a54478caa3d148ad83f3006601b41758831261216a4a20d44122d9511603283d0a8870ddc8ce5441800e0194a1fc5c507a150f6003917f231719bc8c5539f8e924a3c9cf543b8b520f9c01888338b1220caa1cc43b255150be019806e8acb15d42b286b6a82716242d2865d27f200d298ac02d230701240364007a8264c547ac9183000e45fc2d2865b2746456aa14c02d00d95036a06806e906720cc03654139e8a001c1fc917ea62b001c8bf8f4507f24c529aac41907714c56003917f282643642c491830b4a4c54a1482eb10624d5298ad31522da3d14025804d204a4e1c8795429a81e50660368f44a82b50647a25413a82a3f2c8c1800722fe16947a290a30cb6052ca098070a82b01040ce940f262a45b41d49183000e45fc2d28f45282a3dbc03e805f0052036c812804b00da0bac418865b28215056a07911f1e8a01248c1800722fe169432e806d28270bac4189411a612456aa07c21d1e894d562ea865d223d4c567a2804f2306001c8bf93130b0e456a989c5a50cb610e498a40798b264fba003c00722da503c8c1800722da447c03c93e321e501e68c1800722da16bc7a281df21b200c4a144007800e3d1403c80010096013481290f326d650548ba83f700e21d2c402924d22b60e047a2936b22ea0fdc0cf805f075250b49898f591f9601f49aa4079a306447c7a280791f9600bca0b80690e92194414390f30e9649348ad83812627164ca02863583c244e203ccf450ab6087403c455b9e8a0fb48ad4079a23e460c7a2806d0e961d243a688050ca21e8c3fc828721e6156c03c8f588ab7456ca16838183be436203cc00700be01f403c80c4850f16c49894079807e447c8c180070cbe08cc136820500fa017c052841908be428c923854507fa45d2003d11f23063d147b7800722720a1c328807903c243ca143c00722720a1c7a280490e9201b4034915b281e45b47a283f122ea4daca0842879e8a00c40f190d8800f3d14003821d8066456a05ac3f700e1001e7a29183009250dc3a4928f016a001c8b640b5a81e4d6a03cc5b1104d0026146942e800f447c8c18e79047e3d14a1c8049286e1d2c3a4874d0f4650ec3b080b5016600240038079043a50f432886352662504c879421da49a09b4137834b070a0e0429d871d10e221dc3cb875d0eea0874143817f03560af42ad8276a87b3d14024911f286e460c11f943b0e9a1fe43d183d30cbe1174137853d06fe462c2f08732a87710f48c154399e8a447c8c1823f009200b403b94370e921d8421e80b2a86f3d14036806902ba05148ba902526d645b41ed915aa86b018c9235433883250c62c983b8a85f16440d5542d8b264e9aa15c5af005a50a621c92a88be7104c2f9542784f20b9aa12c5bd056d508e0ab90a2a84316c40268247283f01b4a0ed2b5038d506e1f89174a833052c85154179e8a04e40a9902526d645d2a0acf4503c24dac89c815d22e9504e0329246a8235034812540f87c23d123f3c0490fcd503609f90a28fcf4d6c3f3806aa817199c1ef85d4a8130ddc8cf5315a62a0f12905c3b92416175201ac03504224a2aa03d3b72315501601d828b0355500e02a82bf0391500613c837b05cd4ffe1ad91e4a7fb026421653fb86f2467a9fcd24d105e1752982c43b26094fde24893f589f215329f9c03d0b264fbc14593f18fca1cfc0d54193870a056c0c953ef88f20eea9f6c28b22714fae89c828b1f954fa624e83dd078d4ede2dc93b6a7cf199c2ea53e582f626a29c5c03d077606ac238938aa55b16ac95644338f6a) (q (ReplayFast.packedGroup 6 0x34ee64c813f1a7546be1ab92889f971b2413a8fcaa3170d647ac518786ea1c748d28180a2ff190438f516d90e2456e8d69206a1e743cc58f51398a2e1a64381511f8d8a463a879c641158943668f88702a1471bbc812c74310e53fc63e088769f971f243904f5986f20e6a242c4850a153d161e084ac9d6b11842524e798d921c724d3c53711430dbc405c6c50e391e1e27c848e8a9f146c2a7476586320e723adc74310c91d5640588768e6f105c28546958086505a341c59b0d6615d4312455b891a18ba208c37503061c74193c10d0d760b9a164c1cb04b1083e055820f00b2015c75a420f81563bd402a8ebc8157012c026804f1fe100d62c980348143269c4cf80af1335022e024806880f70544a02878100e1001e00380a1011601ec5ba916d015616dc87981e10ea902ae34a855b0d06503c00380a100f62dd48b680ab011602a47a28e79064e409488f86f10eaa0784879940d032a0e8c3a58749249a1944947928b26660f141e3820f040e0b24162811b0eca1ce420887368eab028434181a50116001c0f2918b27310c9e88f8007014201ec5ba916d0eaa1d24328832700b61a542ad8683281e02ac7a286f128451d562ad940f0ea91a5634a807b000e022c2dc85810bc51a56045918b000d1a0e86c800700f6022c2cc94068bcb016c8d7432781560284003823304ae43cc10ec5b7038d01ee88f8f4522b600cc1d0808b0bc20f4c05580070b7202840548e79271645b410e805d00b643cc81281970b6e1d6c3a58749100a4934328928f09ba4ccc0e392c3078e44e408d82c5046608d425081e30e72193486c84110bca164c411942d077606ac34a868300f508768ad938b22da3d14019808b0bc20f4c05580a1000e39e410e90d90b260c9c812875b0e961d24402924d0ca24a3c1dc83bb251606ac28a834f040e106c9cc90f30b6e4ccc96183c7059209d4298846127191d6e1e9875581565062193cf4501560f4c8ad8033043a43642c986f1064e3d62378d2b300690c9e10e90d922b64e2c20080890b264e2c8b68f4500660f4c055808b00da1d2c3a4924d0ca24a2c0d58207064e1bc409782b90eaa4ccc01f90f31f9607849f647559e8a00cc2c983d3015601b43a5924d2516081440283b90832028403e80a48de305840b193ea864f022c7a280330b260f4c40283b9083649340d584b1032a0e8405585cd014202a473c80d301b61ce47e5875505160e0442986f0843b456c9c5916d1e8a00cc04583d3015602840ef81e3283243cc89c87490b6e1944a0181c70392409411982b926c502ae003808b0b723d14023804f07a245b2045c0071e8a022c023804d009e43cca1f916c8117022c9c5916c81173d1410e8f4522fe0f9c2d483a327ce4364050800728321d2c3a4874d0ca24a3c3d183c70156022c0868327265243cc02e825703ba447c89c86e5230e167c3ad81672146010c1558385037e0814135475b814222840628a1d00ea4f0a3acc05d27c1150e2468786864f08cc05090a3064e43cc02e80c5018201f40684327a2fe16a47a283e728321d2494783c70116194405582eb10621d343bd9333023e50420c8c4110eb61d6427683270a860e0c0c8408b814245fc7a283e728321d248128651011643cc99982b9265208cc9b15411a822447a9b1c05b26c604caa08cf4522fe0f9c2d4818d04ce5042045c0a100b64f9c86c8f4522fe0f9ca0c87490ca216a494783c701561d3c3de874b0ebe001c9f0825703ba447c89c93e721b245fc37291870b3e0ae4050805b21460e1418282850116508e7ac819380fa0312045c0c5001e01d404581be81574f9c86c8f45284650dc81280ab03ba064a055d0f303da4ccc15c9349015550de7a28145022a44e499981dd21e5508e050805d00b643cc81281152665505e06f8100a82b00c49599448a7cf3d149c5916d009e45fc88f866728754e462e1937ca717028402f93c7000d4d7e2d5804d2652072413a935986d609343ce8764a2eb16ac2c493e69edf00fc0524b7580be4e423d6c04101a10e0623d8b748327508c89c40aba82a3f2a050c1930ab63d147b7804922b600cc03687490ca20e0487980a121b2078ca0b40a19e8a456c019855b1ede0124036874b100a064c05580a102ca45d4986943d02be409409a82ef249a03a41c090f31cf24a2c0d5834f223e081c9af82c505921efc3d682948143156c7a28f6f0092456c019806d0e9219441c090f3286e064c2ad8f451ede01248ad803300da1d2c926880501560e0487985570b560ee48bf841903c643649458205223e00d47ac803f2716007c06780a0832744e42ad8f451ede01241c090f32146055c0c99025057e4d620c9c55b1e8a3dbc024915b006601b43a48651070243cc0c9916d0b6e50da0c9c193288202ac06d8063025d51067a291392146055c2ad8f6f00920e0487982b926b34d7c88f4193a272156c7a28f6f0092456c019806d0e9219441c090f30326409426e92b726b245b42d1917f02da0ff497d4193a272156c7a28f6f0092456c019806d0e9a1dec0558161214645d42a28193223d50f62ad8f451ede01248ad803300da1d24328838121e6155ca1b4245822e1ce2120c589006216ac024874b0e924934328881d035620ac99481c904ea0d3c12082450f7e1e5410d5417a2fe20ac88f4769850a18d60b281048157) (ReplayFast.packedGroup 6 0x4b643904a3d8a760dd45358a6d147a1b1405786412963047c39094afa34a060a91dc0a9247552b65058187160d1ea63db87a8a957072c12d54a984ea0dbc34d82f50d8a0a4c37682cf034a17340e081e6a94f03a4258816ea94b09d417a8292a947170432554a18e4a0e72a4fc31507395276296880aa93707cc132821aa4d31464934549986220792a4bc1cb03d9525618b816ea927118425a84a8a923200c240548f83ae4b9239ec73d101d52361b483868c1b185c306857ea9170da4a31c53328c55226361948186d21c720d9c1b315154f6e1bb93daa8fb214c379546d8eaa12a2a33c30d072951760d7827b0559516e8d187b98a5a22820d9c7b903662bba3ffc461096a1b0c24087ff0e39504629a91a3241f0dd4a3151e986be47a28d8c51d0a99440604a945a8fa314e41ba91b0836751b43dc928928c226d40d991010fa22b3434d8b0b06be147c8f4913f161251f457f47d1a8c244041ad87d123d2470ca408b0aa39f143428b8b0301fa4fd424947d1936a51848808b0928ce1f4487d91c3160612d458251018d220d9c0b984cf160a2c0c29a84610d322c2c8ee8aff0a2a1b0c38e88710f56103458041b38f725184944836728da06cc566835b241e12c42678b05160611848808383070a473ca088b08a39f47a458585170e06522c432510186b644048f48b0b239e145c381886510d6200c3a38481070e03a417c8adf04f250f2880c35b22020be456f827928b951fe2df85e2a8e718e438f54679196233c1338ab9035e07e40b7816d03ca475407c80f300c2516e0488028a82306bc13381ef03ca2ae42df81f90bc616541145101a8b64402907c3670f724a24a3089b503662b34a088b0106b6483c8f491cf28cd483e2a98b090e5a147c907546786b647a458594731606145c381885f2346519c38f88a109ea13dc3208adf23a22ae2a08c53916014b4e0d781e48fa3232c46782f915be09e40b7816d01f203cc09392d3005202448ea41b38f72518494481b31606133c4da851b16020d9c3e8835f23d22c24907d13f088e2bfa89fc0990c4650423e8cb0b16060d24a3941b3850a26d43dc9461251251b40b9847128fe2c1429a846105fe06cc1af8b0b0c5e522428b93c3227e2bfc42f854b01321f0c205842a83670bfc9078adf160a14d41b3817305fe2c14230834928f22bfca4491e9291a2c240d987d11572099c1c3520f84ea483a0d9c1f906f6072c0f281ed04b606cc93d548d960a12c4a45c7430d861bbaa44c51509622c2c9e1885f10ca1f0c4019483883611f2a3fc471050a26d43dc928928da05bc0b680db289603428ebd1d70e054b4e19a92d3024e0744171546d8f7251b4a30543784ea1a84a1b546d8f724a24a36948328fd521e42f91a3290b14ec450548384ea0c5c566475b8a2e1bbc3ad8702a8ff0c5ca3f54818d322c0aa3fd46d05de26d4566947915fe483c1b6947d1612154c391853b0d8a2c2c38e851922d9483e1b684b1099e2c145818535023e1b1c230920ea8fb111c580547b8a3e1c4aa3cc09901a150de1a89436a8ef0db429a811f0d8e060c16887b70ee547a628f91e8a8eb1a6c28c8702a8e7146c26794670a9a21c427d91ad0e061c0428c85f515fe0264217546d8f7251b4944547188d6039aa37c0bb04b151b61888adea8d71d1c42c51e98e4647a2a34c7230aa5519e2a6852728cb2c14a31c6c30e3951865778189160d517e42f9206a8bb515ca2dc1af03de07942df91c0a8a714e40578182a86f0a543d8940f90ca1c0a3dcc35728a6503ca1b839506ee0cd41998655073a1cac29d837515be1b1438e88730f6e516456682f504ea1ee416785cd038207b2a2cc1af28ae515638482288f730d5ca29839506ee2b7c29d83750d8a1c7443987430f6e0ccc3dc86f30dda12c4348945728aa2b32a2bc1af055d515613a82d1021a05b2a29c3190f7151361ab8f58a86f1ee43b29453281e1ee4a1b830f062a2b7ca268b0aa8a71c945845437a86e2c2aa27c69f0ddd50dea1b8357072a0ddc56f944d8a76228443891ad160e144c9038acca87f190460b543786ae0e541bb8adf16160d5c1ca83330a76228443891ad286e50faa20c0fd0d220ac2a1fcb0301fa50f60d782aca86f0d5c1ca83350d32145c37f85f5284706bc11454199612505e18c91daa81f1ee43b287b906321ca458491ed0a760dd4a0793eb0e3d503e393940f161550469d7842ea81f503c06889b4a81f21c48d68357072a0ccca078aff013226d2a06c7050e02145c348869b2819503e28c85fb240e1bfc3488699281b2c0c566940781fa0ac29f6c05d00514fae31c863717a51ee63dc8a0aa3d3186c90b51af8d321b1485188a08f7304d40c391af136a4a248f487b9160d4e6617d86c511421a6426390a28f731ca41cd8f5906ee476c29d837515722b7c08893e70f721dd49cc53e785de0c4c56686c5238d4f8630e938b813208b28f4d1e901322c241ba853b27160334054871f10ee1dd40c1811316094f0e28b9206a3d32bfc5838b09271614ec1ba871f10e221cc43b91ad0f6e1dd49e1839d072a1c9c1bb8b0b15be14642fd811105f61b148f48704a7870dd417793c30e4e2c2c28c85fb240e1c14566831f28122b7c08886c505a14f0e29d837507363d641bb8ab915be04449ccc183271b02bc580538b8c6e2c02624c0af1891)))) (q (q (ReplayFast.packedGroup 6 0x534e4878179197e08fc0628ca4a96f534ca5b8cbca9ab142427b8430a9a7084410a8d8ca9a3534411f823b1b79534628484ff09ee1414666823d19c9533e0bc80c4923f0cbc1a0822d0a1213dc6f0891f19614e561978341045a142427b93951bc232c4a66891f885e35dc10b8421123d53366588de10a1205dc27b8179033a00a42188dd1084623529cad3950a1205dc27b81792986084c10a8cad033a00a42188cb5075232dca5f866507aa25ec4b994cb8bc2100aa64c179018a08cca0f54c7a56a01b2a61c32f068208b4a6154c586ce0e2248fc17702f2246448d802891f7247c48d88fb015e33542118ca4a98705dc0bc88b5116e00a29cac17702f232f49ca8029033a3634108832f068208b445a5395865e0d041169395197a36e41d48e3900b216dc70f803702f2323c1ed806d0e92194499894c1838e4cac670539582ee05e40cf85c500520ea42bb94c1197a387c71c8037298636340ef8c8f1cbe0fcc02785a90b0e01b41758831272a1752a61c211116d52f670f8593006e0ea471c8c8f07b652f2a60d4c129754fe69fc881ca98313dc28484310426246ca5fc421083a32d2a5ec04f0de152ee1d494bb042a22daa5dc177196a32dc656858b03ba077c6598c5d197600cc1f9804f0cc616a42ea882f1062201417583bb00de11c409a81510206329aa5cccbf197a160c1978341045a32c40bb833702f232bc12d823d121e084c656819d005232d41d48cb700b20f64425490f82ee05e4487890d005152de1098caca96b32d40218c5d194e0fcc2ea883105d601c40a881dd1965205e291835d102d52c60e58615862207b2305c60b0c2a15faa57c6fb0be2142aa56c2ab119552a60ff825ea93b0eac21446098c2618242bf54918d4a1aac2bf546f8a5a1ee492f8546a8c315bc2b186b6a89f102420085bd07a151061b9864123714a760e592e503da0cec337825aa51306043b7c76f0a8d483e1ea83ed1e19455e1f683eb1e812f5679383f922ad28f60e5825c823328f408c92888e0f145c3508707253a118425b8480977b0dd4a574119947a2a2c08c946084370d2c131821a95730cb419481cd28dd232e2cf81be88ff07340f2441b862207440f2426189d6106c23f425d84c20cd412e421b83e6086a464c17b0951204630c8428836714d49074119957228f454581b302311cf60e582e88b9f0dec0e58483a736096a1e1c0a90191087e2cc81be83ef1c7481281f4823305cc5778aa306ce2f5428f94410962133c5818b050a6a118408c8b090e462c04361871d10e221cc3a181f5159a0d7490b861915fe103428a87aa83eb0bfca27411995de2a8c1b38bd504d251042678b03160a118429a84b10a3e0d2c3618bbd0e3a21c4439887524221d0c42484a50952043408e811902ce2c0417f8acd06ba0be456f8b050d862a8c1348b0308c20d2c46488cd0c6e0f0c46581f50bea1c5c34886610dd507d6074835d04f220043cb86550cd2173437285cf0906524415781a50432087c19281f703ea00dc408873ca9231a9498882ab000e07ac0e986ca919718dc1ae88cb119e485c38985f50b361a941558669088e173457f81eb0c1e074c2bf544186960d9c580853b28d22c2413487d110e621e49088747070e0bfc56691c302da2c0c0868b05189b1b0ca494bd595de0d9c29d8c4d15de2c2c551834b22722c0c267851b0a9a13ec5ea85f50c0210a457f4bd5a2722c0c26787010e0a1a4434d8bd495730c5c55c4bbd86ce0e1c3e691a323ea2c0255cc31115160bbc4da80cf01522b3456f827528ee2c1251ec1b3151628f455c8bbca87f09d4a3b54198a3e52b25ecc513240d2ef65518319177a506458494a117b20d545664bd986324f6c1ca8333159a2c1ca5a8b0b15be14bc28988a110e246b489c870328822c0a5ded41906ea2c1ca4893eb0a5e0d3c0b98bbd17ae07cc9ed87c918352ef69f5831929424f6c1ba852f069e05cc5de949d0f9221c443981f30f5e1edc3a194a917b12ef660e8bbd0a26481c42f91a3287e3122a48c52f06b22c2c2898375189a481aa32c359242d50361ac87270735473e29d83750d9252c255cca3d151606cc55c8aa2a3670d5418a8398982f133c8e14ab995721d925ead1cf15992ae68d98ab9182e1c9c43891ad17aa17f41a98319072a0ccca064bd5a7d62f641328bd4a7d70c649634c17a7d60c3c29d87d11142305a9f5d1b3258e4fac624538da92221928d9c34706b20d5458585fd159a1a6c1ba853b0e02313642f91a328c931261ba91b297ab14ec1ba81f30c721c7c43a879d049a02bc6264ab995720c641ac86550e560e7255ccaa306324b1c55c8bd506e209940f9853b0c721c7c43a879d1892093255cc52f258e2ae41b8826503e618e438f88750f3a4e3412651b586e246d2a5ac353161552ce1bc919ca95b1c9c90b523185521aca3e4c6c504ea1f2438e51b785b601849184a3d947a2a2c0d98a0b06ea52b455194b316160d643938f5916024fac55c91f503e6099405791b6a96714ec1a985fd296621c443991ad24221c142708b05022612fc36184a8a9671f4458053e786aa0e6251eca3d161129b60768fd0947b2a2ca5691db05de1ca42a984b10a760dd451e835906aa2b345828b0b0d361b0c535c6ef204a1c7251eca8b0a760dd47ac839b06ee2b7c51e8b5d16022ae4362864127ce) (ReplayFast.packedGroup 6 0x166c342933f1d0a372431ac5eb257503fe7228e4b267e390205ac0b51bba18d407f83f51a960464258817702f210146f88028880b0ea42024df1816a22da07fc635016a377400184b109ee141436e8ded0dc637a46f8859b0d0a1c2499f86b301fe1242449c2dd0d9918d605a8ddd29b218d23b4c177025518d605a8ddd1126538431a802b1bb2000c63a94c300da53743b48dcca9c3161c6e847698e964934402802b29c237b4a718dd10ed2010c67d83811bd21a1415386b68ed300ac6bb80450ed206aaa71c8050056538aa70c2eb10621d2c402802b0b4e175432a86d71bd237c4a7094e388e20eec6e854e18e120d0419793110c5e537e0dd8226a9bb1d2c402802b1ba2161c1dd847129ba1b7c6f654dd8dca37a499f8df0a98705dc026804b1b42349c09982e105b637b436f8dcc8c6b224c0158013002a376405a8ddd1962000c0bc85810b3a166c6e88d771bd231d402283f30c6a11c491683bb0fca1d4c39f80091b9a01b4026804b298518d66ee8c7507e635dca6e87850356002414286351b9953763f1942ca9b71c246f852e382ee05e42bd92e2a9b30fe463a4893816a05e40bb8893005222de0ce819f03d1224e658850909ee224a05accb10a1205dc27b8179116e02d401488939ba210ac20f80d11125535e02794d382ba01ba05ac19d065e0d041138579116e4d4c0018595016a17849468628816b165405a535382ee05e49a948b7916e37646e88cb118ea0fc420f94d319f6054c9e594d58fba01c2a69c3f10056010c6bb942d0fca1d4c038806d026a05740a3804d1b9a530e69391b71b4122de6e8802b000632c41a0832f116e010c63a82271aee5304a618de4a99b1cfc2b054c387da50aca168dd50fca4dac3a98d27009601b2a60c5950a1213dc33585eb085618a245bc0030b2a22dc33585eb251a01149cac1b10c5122de6e88cb11bca31d41f6942b2672375205ac0b50bc510c66938177066e0cf4095813302c60b92211c1191a9502d63388df08007000c05a8dd080d31e0403440b5800632c46f088b70b16108c2188217016a35da4eac479161d02d663a802b016a0ee43f28753008633ec63a817700e204d409c812b1a4d02d61e983f307b602d46ee443189ee14242188003196237842119394816b491c6ea40038006323c00188b71c3e32f401589d51b1a010c05a8e5f07e653049b094c31ce54d86a67825726c236e2a61c65d0b4a4e8aa60c003116e387c0158cbd13aa363402180b51cbe0fcc67093150e9652e6402929a816b387c05a83d307b6491c71c40b59c3e27546c68d0f016a1d2c3a488050ca2530ca668e39297205e42db882729815336a6683cd000e077c0f18db900e6380aa66cd0f1c3e394420f93caa9870134a5cc1df1b7102d605a842100da3944699804f26d638e24eac0350f0a0baca5c8e5f13aa38e402783db00d952e601a878505d60fcc98a806d282633840268e73299e095c6dc49d5806a1e143f1936d28591086025813900d102d60a980b4811b01dc0464003865e0d04116800318ba085428484f7085e10844ea54b787aa320a001c003296e52e49e38cb6a97352dc45b83e10056013c036874b100a00aca5c54bf809e05e40628257195e52f62db94c8a977386c9b08da8a96f108428484f7085e08549cac32f068208b44ea5361809a16aca644b9b87a60fe45ba8e3493ab03444ea48bb8fba01b2414c179000b095c0624003917608cc0018c93000a31723d2d24d0f41001632c821504da1e8441b882918f9000e45d8233116e00ac00194b7272a163494587830f461994136400386820cdc45d825b04be22dc197822d0a1213dc2188043046600ac00180050cb22e6c9b0821504da1e843d2883705d620a40348d01026a04e40a88d2b1bea52d616d9302a6c332d41ed94ba97371964036874b0e9a20143d194bc800b32fc7118215084606d40e581dd17222e6c17a8e068007000ca5a800500e21d2c3a688050ebe1e8ca5f8cbf26c2388aa5fc659297b09b410a94b9996a162ca5f83b8800b012c0bb8135297204ac32c85e7195234ac10a8423000952e6689815103ba381aa5ac04f07a652eca5c94b51c7952ee1e994b5196d52e632c821504da1e8441b88291c2652d62e582b6a72b52dc6568d910cb209b43d08837105235f268fc177026a054409c8d7b1a3e0b6c094491f8a5e4a22487d37300d922ee45d94b702f203141978341045a031c4d548fb818a339245dc32f068208b428484f7086222ec71188fb197d22ee27b8509086222dc1978341045a196402188bb042a23ec63e8d01121e36a43c4c23d0b6201341368789038d243e0ee81df1bea386c0a885a507f2210c9b9807091f708542118aa4917719642f38cb518ba162c45d8caf03be32ec2d294b4917705e411e85b1009a071c3c688410c86031421e8ca4916f0cbc1a0822d02ee0cdc0bc9395116e06740d294cd00520ea4a6188bb042a52ec65f8cb5196e32bca5c825b0cb208f465d89410bc231741ed893891770ea41a08337197a39cc70f8e3911f6096c6dc823d117523ee2d7803703be323c72f83db009e01b432e9373261122de9ca832f068208b40bb833702f2247ca6a88fb04b6067c01494b7116d23eea5b817702f2243ca6988fb1ce6363411e8db9033e52f401448fb921e05e4062817702f253440cf88fb0051)) (q (ReplayFast.packedGroup 6 0x2526027850909ee10aca14802d016a00145e894c300063694036942b0e961d343af87a3011a23ee0ef819d02ee05e447d85eb0cd616e49ae864d036206bc119802912920bfc1354da5805a369247dc509068213fc19b84f70a0a05e412d88faa9cb197c21c845aa9bb10e47034da5809e077c0f18da5274216dca648cd2a85350a43a486510e9602d41088205000600145e894c329ba5394a1594e7298353046c854e7a8562014102802d0a1213fc27b850508564d7471183b90aae4aa421d8ce52992077c6de54e58422081428484f71b0210ac9ae8e3d050e077c6d654dd800a2f44a6e94c2a85302d4108800517a2530ca1494dd809e01346d681df1b01530e65d8c8b1c6a530c1f0850909ee10ac2018afea9b31f741db54c3883e386a5e8d22317a1023e3af808ea85b0fb4a16535787ee0fb470b5337823235425edc67119412f469ab936d26ae0ea428484f717a210aca6c4bd1a66e31bc9ab80b506820cdc12d8c93047a197c62e850909ee10ac63e841f17a217845ed5337816a4d5c0018595075214241a08177065e13dc0bc9337195e0134a6e842b26f201b43a48651050e530c65f54dda66e0fb465a5337a6ae4db499b536f809a4dbc14354d9800616541a08177065e05e4a615337816a4d5c0018595075214241a08177065e13dc0bc842b266e530e2f5866b0c52089c0ce923ca66f00b41d4817702f252e40ce802900864cdc026806d0e961d244028651050e388c689841f27964ce472a5337a97205e40bb83a9033a00a4021802d0b7a36a467b841f29761d2c40293cb266e36c2a5dc0710842054c691936b1b6152e601694b91b5235cca16c035241a50b2a5cc02d009a01b43a58749249a19441438d91006a388a9abc005016a32ec6458db51c360134016841f07da01b43a58749100a19441dc8557104e071c9ab8cdca87705dc02182a502ca0402a09ccaf1b7a36b43b18ccca72b096ca675379805a00cc65a4e0f870a383a915d22b0c4d4dd62d792a8995b00c40168caca61b010ca5652c58ca2209c66e4d5b8232356a6f8c04f254e4c9269ccc8307b231f2002c00519830fe41f58c7c994f031406340458ca220aa002c0b51a72000c0028667258a329c656858900624c34175883126f21752002cd39000a142427b817902ee37c421580030b3a067466083a9005201142f59394a6af08cca6740458a1213dc21580b5198201142e6866726ae385c204841f18894d5e05a8d391be2199c0bc8177033a0ea401480430a1213dc2158cc10006504c6808e23287616942ea85851c4e4dd43a5880526ae285c2ce81b5036218a42ba856d0d6e13449205357826a04e49ab5375805a01c42108135267f1da46954df1816a34e499f86671be14cfe05a8667297234e499f874b100a4a6c6be4cc1816a34e40018cc126ea0012a24ce13246235f2002c02d0b9a142427b81790856100ca248e130b524aa4a15843b1c46335400294baa893107c57f5375800602d469c8cc10caa37c49ba9449297336442d293a31af951262e68003016a34e466093750cf619541d4850902ee13dc0bc819d005210ac02194131c4634042d2943b0baa161471387090b3a06d40d886b30aea18b2a1dc02d105e20c440282eb00e2108409a93578ed24d5aa09d413297220baa09d30926f3168c1e853758cda4cfc3a58805253638ba9abd29b1a554cfe0168071262a01b409a804d00961da46918829198d37c61089449282a1e0c3c2804900961e8c175826d00e208cc09a8769299e331a660c655258a0ea46538cad0b1200c4986874b05d620149268831035645d4657819f196a19541428cad0062162419784f707764dec98484710d3e32fc2d185a7198217ac3368df1021618ba986c07100da04d4025933e994f4b141d4817702f206742ce8029196a00ac0218ca7261a01c42108135267f1da4654530d8e960bac402883107024dec9848cc1197e169c2d585eb198632bc34292baa58b32dc2d4804f196a00cc4879308a463013ca1d51b7823231a2745c05910951d8e03b843f0ec534e663e8c5d016a199c9d185a30b520f446414045808a12c400186e90dc61b7469c4df199863664a0a9413009a01247408dc5105233a269cc4f70a0a37d47138e2f1a7238aa022c4b100061ba437186dd008a13dc2828c79192e328464e8d398b364cfc342870924621242022c003016a1b7437186e9006634e402287db100a4a3c417937b1be23a3c8db8e8b009e1f6425f806e9d173a2c72051b787a2170c2e38e809d1f01340364df18dba1b8c25884f70a0a168c2d485ab1be2123c1e88e8b9c8a4de46d64df180060f4407f4d3980661b7437185870e960bac402883107764dec23884b5236e34e42d185a90b5603fc1d492c50cda3a3c6f88e8aa58b00cc2c383bb08e203fc1d493749a730bac418937b0066161c3a58805077611c48db8749251e4c243ec86551a7203fa8dbce811d0a4cfc73e4d398b8617ac1d482eb10624dec3a486510e9620142c39375009a4b140e347d9809e0f1a022c0330b0e1f641dd930d08e2011403881591a9d0116038806d026a01140268dc126ae33da022c06d009e01c40a3813502ee05e40cf81dd1a72341402294c29a7346dc08282a91a71530e1d48028a6eb00cc99e83b9077610642389375247239f29bac59b1be23a049ba8e8e9be3) (q (ReplayFast.packedGroup 6 0x3742728d4131b4138e62a6872a9c3f10f40bd89ca9c07061c58e4cab995604fc6544de1a46e31ba6dcc8c7031223b26c6ccfb08f237426afc247087e34ce9da8b4a9a1f0cbc27b862b0c52166c3894ce182ee05e42bb8579005132f6016931500ee002c3a448578b6a215a045c23b028a0afc04592b50389323e8df928a822f0d041978179013e028c020822881630f6c1e2408d807e0272001c0b1011a000c65e8341065e08a406781168eff05dc0bc819f00ca00a22afc593007a4acc94540b19bc202340018cbd0a120d0419784f702f208a42af80b100be02346c68003197a323c0188d5f007e387c68783ed0b26052c08c80710e960bac402883127be39441fe8e5f26c24dec73940b1811a36340018cbd06820cbc1148c8f1abe02c40bb81791c720f8408c877f1b72067c02e8029007e387c2018d0f0b2601ec0f08e028eff000c65e8341011a0cbc1148c8f07c23634018850909ee05e402c85b7299200342afc4290149045e28484f70852028a058c4f702f20054a4e80a4811b000c65e817702f2067402080b11b724e9c08b80291c3e0ea471c80590b6e02346478033299102360018cbd02f201040bb81171bc2067401483a91c7202c46dc8341066e338412c808c822f045c02393a7016237842af8c8f1abe1dfc08c81e30805157e08b8e39274e02c46dc805b00a2338208bc047274e02c46dc805f00c6323c6708d331c3e00cc6f0823b255a01b472f87490ca2071415f81e31c0502c664781170162011c02e806500c233846478e391a6610ec2af52cf828a01c22afc1dd03be380c72f81450b524b3a058c003197a05e40208177033a00a41d48d5f0232077c2014003811202c467093a72756157c64780b119c20224a168e5f000601340e0805f00b6078c3bf542d991e00b4026806d0e96201494d8e1ea75736e402e80048abf36342af8e1ea74f045c647455f991e00b4a168de08163323c0548089016200140658065275638e2058c0b1022f0fb470f40b180ee01246dc80b11a6600b498a8749001608ec6f040b19b7200b40248117262a1d2c3a488050abe19440e482b90161157e2ab93a71c3d045e1f083f907ee38e472f936b1ca102c63a4928f02ee4e8471c80630265002e0cb87610ca2071c0e280b10abe045c005483387f216ac419537195e64dc454749db8476276aa61c53b0301530602f94ce97370f845cd54bf801a0312a5ed3ad077150ae2c185d4a7cb017406253a3887237529cac11f0d9234f29b3d1ab07114c1606880c0a47b04fc9b74e0f9bba0f9c6ea4983974225ae21e843b1c792406480896b0312260a3e9c7990fa5317621e8cbe9743142427f84f70a0a339421c8cd897130f7c98249f58a7652148d2927093a71e94136477f9b7234cc71c8e030b6e0f8495b41a9800a011c63a8c5d1c1e317c02e923d13ea323c10a9367272a00147078c5f00ba31bc02d8c65247a06a40f18c79057e317463a89f5191e08541978341045a0cf419b82e313a602ec5c48ba104ce0e545cc41a9800a31d47078c5f00ba48f44fa8047191e317410a936700be320c63785b718d606a43bf8651038e08cc32793958cde32829b3cc6f18ea324c32cc659268d27d663a89f526ce197c6495367a47a27d432a886e93eb48f40028e0f18be0174637805b18ca317463a8337067a4d9c1088c6b03c631e417182bf13ea31bc63a8341066e324c12d823d17b62f129b3c0051c1e317c02e8c6f18ea011c9a38c9313eb48f44a483d313e94d1e11e9367050d27d691e80051c1e317c02d8c6500ba31bc02f8c8318ba31d428484f7104a4f8c64e8c930b7619ac2f58c7d0856107c4fa80bb0c9948f60028e0f18be017c641805d18de16dc62e8c751916199c1ef93a318f9383e0028e0f00c2319405480c727ca31a2707c0a918ea0d0419b8c6f04b208ec06389ac996b00f42c98035241a0ee25e8ce130872388a383c0ed0e0d24ee7078d6e91f7142427f84f70a0a32dc10893a8907f337411d8db48ebf17ac9a340b58876332a047c341066e4e52046c43b047624ea01bc49708f62382002c08d26f200dc0028bd12986000c04784430ebe107c65b88fb01691d7e709804f087210ec7118cd50bd619ac2dc864d04ae52f46d440b5996a32da047c08d17a2023c65b83e100060014a6192a90b4616bc9a28cbe811f023401b8419000a2f44a618003083e384c1f0875f000a2f44a618037083e02d40468e1307c2000c41f866b011d20fe1978341044e06740bb8179130a48f205ac003016a195432f886f1c45023601b8c5d083e31f201bc003016a00145e894c3011a317463e8037046316e49a2403799060f5401b81791926197c21c85af0ec6539462f87f70fea0314402883f046608c41dc5429862e07924a4c595129102365e8808d1b4b0f841f68e12929319ac93d408d97a202344a48cb6996b10e465f4949809e02d49bc8cb500da1d2c3a688050ff20ee4a728557197e4aa447dc43b297e3292046c0b5000a2f44a6180030a120d0419784f7005a02340d2942d044e10ac709875fa6ba023ea158e22811b00145e894c3000614241a0832f09fe13dc282808d044e4ea4a1594c0811b50a401680b5000600145e894c30a1213dc215808f03be078c6d68df9009a01b43a587490e9a1d7c32887a3011a0a1c47d408fa85200b44a4808f0fd1) (ReplayFast.packedGroup 6 0x2c4158041007e004c2ac803501120bac418885b008a0134120404585d620c43a588050752000c6d08da9008a33dc33385eb0b860e049848dc10b4e166c6e286850afd09062c4874b249a06ac40e834f05d620c43a4865102e245d441993290cb607cc120935e90b735f46bb8d730b0e199c2d585d49057156401a83a902ee05e43bf8b9b083232ac656806d0e961d24402865110b649e46be8da9033a20ac014805f19a932b60bb8179008e0134014819d1ae532ae01a83a90efe2f460d281e8973700d41d4877f0016000c0bc80a5044607a22acc0350752002c001802b006600c4017877f1afa34042ce8223037e0a940f640358016000c01a85eb0ab22e6c0198caa97372f445cd874b00da01c4027804d0092012c66c8dad1a5e1d646aa82db02ae37e25cdc0030a1213fc27b850502f220149268cab24f210640528205044620745cd93a89957100c99b4bd1800617ac0068041195a2f4420c8097195620143b18e131afa199c9184cad8082003428484ff09ee141410280951956493440e93a9173635f2655ccab0e9601b2655c179009e01340248dad19b2095c05e4bd1808200fc5e8874b00da01c4027804d009604d47098d051b0236b4697858700f652d46fc4bd1800649345e88d01289235f432a8589035618a4148859b1c4d2f4692688050006161c1dd8471173634146c083810356390414280ed0b3601c435b862905d61a1432a88311c8a169c9844b9b809e01b4175883113bd156600181791baa013c2d4884b00da1d2c1758805249a20c42ac885b014a00fca708dd119f617541dd83810caa11c46f493111a1d216e20c92791ba115660018205044620746bb4035801605dc2ac885b006a2e6c71e8e1326f6161c4178831100a0bac1dd806d00e211c4023804b026a34bc09482db1bf205449938d049737013c2d492a900da0bac418843917352e8610280a493bf16a44ef4b9b8b52388c4efc587281500d60018001005600cc0178e230cba384ca248d01044652b401a8e2690b737546f285a90ec3216c6ea45598ec216ac2ac8dd51bca216e9d192a9109700cc6e8484184460292321c04d001a00aca6445598ec215646b08403023115662d5804d047a1974143884b0f1a15642c3884117a2190a3b0c00b000636846d68dbd009e19749188d730b3a088c02081ed037e0a9c6e080358b0a4c4a005c035001602ca05ad3a3255102ce0028341066e017412d9304801702cc00185eb000a00d402d805d00162e6c42d80b51c6a36d46988825294639aa05ac0351736001402380b50f220bac9bc806c816b002c01a80b31736216c00185eb000a016c02e92e9294602d46d68d2f260e391205ac005006a016c02e8047016a1d84016806d0e924a3c333896b9a4e207c6f6485b800a016c02e8047046602ec4b58e351b5a216c994496b800a011c4b58cbb1b6a00b42db941e92d70014023885b2652368433389c090b70014023879105d601b4038802d195502ce0018005006a002c3368e4b016602ec1f0800b080626d23b0c0b5005a1d841f08db51a62209473547618b460f9c036874905d64a3c41893090ec2348c42d8d3c8ec3207c71540b5997632a46578cc307ce2092059d305006b002c0028047006a38d46ea8cd9196e01dc1fc93150e9219443b0932d1b5a02d4059823f12d638f205accd91baa32dc1fc93150e9219449968dad016a25ae00280030b8a0734974866d1c9502d64b58cd8806b00d40058005008e02d41f385a913be0184656802d00da4aa43a482eb251e20c421d8ba1008e0184663881f19d2333c2d480030b3a00742f592bb19ce502a656c5a907ce32949cf8e7293bf0f9c4ef802d196232940288cae93bf0cdc1a08259000a019c1f380470006142427f84f70a0a01b43a4865113be333c66682872666339415c812d195a33a42e088fb19d532b603687490ca237c40398cdb02c6334a4efc3e70b5250e23b1c587077102d600280471bba32ec66e802d07c201b43a48651016a34c40308db50b6e209a05ac0031bba337465d800507c21d8c731800b021a019c2e280b5046639bc47dc5eb0cda192a05ac3e1008e00b403687490ec201dc21d80b2806b002c002804706820cdc6568ccb00da1d2c92680b5006a073412c40b59c6a375447d881d1b0100d600281e903aa011c656800b199601b43a4928f006a16a495480b5197a48c44ef94150cba32fa05ac0030bd6193432a9231016900d60028047195a002c665806d0e9649346ee8d89197600d470d4ccb87c20fe471a4cbd99964d6c6c849df9c1e37546678ddd1bca169421fc43f2551002e0028065001607a241fc5b1050e071c1238cce808b36d46de937b1b51002e002806503da0cdc02f834104b2018c02380cb1cbe011400583f919b9002e1fc8cbb1a6236d441f802d00ee0fdc0058e4f0e9250ec2108d0a808b017c0318065008e011465d8d3119ba36d441f8cbc808b0194031805f237e53444e289dd13be01146668cc719c63294089802d26dd0116739843d0e9201146de51bf8036000c2f5859d003a170c2bf805f00c601940238667237e33346638ca50b5600b4036874905d6194441893070baa33a4673c5850d0a339a8dfc06300ca39cc3a58749100a19449968caf253636a2739c071262a32aa72fc00500be333c6ee8cb107f24c543a588052536))))) (q (q (q (ReplayFast.packedGroup 6 0x2c2de8003109601bc3a48651107e4d346f24079875200d43bf8da1009a002c0bb8179000a00a4425819d1ba235dc2c983ed00f237641e68d27028e01bc3a58805249a50c4945855988322e821e6c19d03ca376427f84f70a0a1da40af84911b1a352c2a68545131101e66d08337067a0f349b583fd1bda0bb469382cd12b500d601a8dd107da0034002803f006a33ec0208d771ba200ac00580791baa15640f08dcd27e61d446ec804b26d6349a2acc03500f2375400680051ba201046bb8593007e33ec015800b1b4201340368d4b0e96046440283fd27be376221fc5bd268901e60068005007e00d467d80411aee374401580030016013c3a88dcd03c208c46d08de5011e20d46674035801a0014020803f0056002c01a80790ab2369432181e11276013c4ce843f02a21f9c03787510e924a3c65e47e79c461f9c66a443f801a001401f802b1a2610fc662499d9c0e334c21fc5af087d1d4652681510ea21e1249dce131a0a360403d8df890db1d2c3a4924d251e0f142ab85af25163642321c00d000a00fc01a85591b4a190c28284f70922100408c8d591aaa33c46b08d5108f210e46234643801600d403c85591b4a00340028041007e00ac0bc9209018a025404b86430bc204646aa8d610d0710e49ba46438b7e000c2ca86290c5615d42f181cb03c2000c197833d055a4b1c32187090d0635546788d4f1a863594027815113391a0e0bb8683026a04a493f4827831227fa341c1770d9a1ccc269812926e21a0c1c294dd1bf11a0e5288a21272a298a321c177065e13dc389893b0d9a1adc26881330c864a0450446439aaa33c46a78d611ad610e40a892d08ab3002c03c85bf04834d14001407980f200d4001800b046200346d48dad07b600ac6de808f0b5e10fc6664079806a000c0058da5046201e20edc5b710d901e60e0802b001a023c03c8cd927c6338a03cc04d00da1d24328928f050e4e8471e4035801a00140058035267201342de8041007e00ac009800d002a000c2ca935700f2076c679806d0abe1d2c3a48205100a1944a18828708324d7468941dba6ae0134020802b000601b43a58749100a194414381db27be0ee46c28e550832157c102935c83b7010400185570b26071c6c882332699069e2ca832f067a1a1435b86cd06120ab203cd357009a000c6808d7d1c2e076c9c0936f133a1d247118e270ca217ac2bf86851c5616d441394c919a900d6005800d000a010401a82410ab200ac32181e11736054c038874b100a49340d38df500f235ea0d3c00d000a00fc020832f067a0ab428284f7092200ac00181a71afa0e049e58d950832367433887090d05069e0018a4d034e00241028e271c5e2f4633893109737385c6c28dfd00f7164c03d4a4d8b26501242dc9af01da2662321c00b001a001401a82410c8600fc2ac8d0910b6078467f485b801a0014020803f19e634042c9802b0016000c0ae80710e961d34402924d0f4650c49458419040a4d740068005007e344c32f8341066e216c12f8cc5047e10f42f08be290b705e4062823319e20e141374643807e156408c81e119e204640208d430c8637d46fe859327be054ca6a48338ea601c2321c32f00820cf401f82ad051605440b78a4c8ab3003499c4241806a002c0068005008200fc0158da919ee35cc2c994bb0e9620149f78db107fa04646a34035801a4db4005c00b198200d20edc13502724cfa01ac00b07da386a005c0351bba386c01982411b6a156471a800b0b6e01340368643258a1d22005c035048236d4026800b1c3600cc00181db00da36243a5859d044606fc40281ed054a0a9c68583811ccd156601a82411b6a01340058ddd1c3600cc00181790ab2003402f81db19ba01b46c4874b0e92088c4028651014a4cc420c93b08ab30ea401a800b02ee05e42ac8d891057067402080288ab32f44120c0350016386c12083a90efe00fc0208d0b1b12164c03d85591bfe012c69894b5026a058c0388e4f0e9620149ef4559806a002c70d824107521dfc0208d890b2600fc6858033000601b42af874b040a201492683b907760e040d5841908e2399c14280a30b361adc31785750e1218a4032867b084320a406742418806356a0edce1b008b164c019817900da157c3a58205100a4d540524035806a002c2ac882b001a00fc02080450482199c41988290842161c42d937b2612364468985a700f63a0470382dd03b608cc5cd87df0fca1e8c3a9873f04de01c40d5837f026a49225cdd37b0702492c73e485b801a20bc4188805249a0bac1dd806d00e2012c09a885b0ed233b242dcb9b1a3d10866be8d010b12388c2d285d5105e20c492682eb24ee01c42108df5026a52d469548338cce010401f83a90006216c6be8d0119aa1624024806d0e960bac92688310356175414885a70b4a389c71588331c45216e3338041007e0ea40018cab24f2106406780a3040a32b43a582eb249a20c440e937b261233cc2d3838110b532b60368071009233140a58cc899571f944028753105e01b403893090092012c09a85a7198e33a41709302973703b40d5485b9b2236646ca88338bd61a142cd92ba848320aca70800b008235dc6e88559007e33ec0018d4b029601c43a58805249a538c1c081ab1bd20a14a6d862e808b20ac0068559008a01b4038804d009604d43b48d22808b) (ReplayFast.packedGroup 6 0x161c1d4808b0efe00ac0d4803f18c201046358077192e166c032819f18ea199c0bb9101012e023c64985a526f64dfc4178471249a06ac142862f0d6e1c242ba867b1a1d023e0058073006a022c0328420811731f41fe8c8b18ea0f4c63792ad18be017c9e3805f011d00d6039800b0116322ca12800b000601cc0458c8b26d6319463a83a906820cdc19e8c5f1292324c12f843d047e491c1e48065193a0bb401a8c6e8117330400591b680e7002c04580731a7246da039c0730016322a05ac05903b502ce01e85b2811701cc201407787020a449f840738016000c5ed800b18ea01dc03985b90c8501de005807718fa320c63a81a907a6000c2ca8179033e16fc0ef81e118f2022c05986852712324c32f8439130a15fc05a86b1034e183c3088f6e816b13442468a7727ba318409d8c64816731e4635803d0b2605dc197833d055e325c00487850fc60eec1c0847128963182045c1e1001631f400181df18d60f4c2ca8c790116328438480b30fca1cfc03c8a4d040a31842468bd0816700f42c99431077610642389340811731e464e86db192d01de001859500ee51fc03b80030b2a49ec0058c75001601ca03cc03d0b264a2a03bc0030ce2002c65040739906324c63e8c6f07aa4f8a016c61d013d002e0168da5005a0f4c00580458b7a4bea01ac2cd177d00b60598079006a002c0bb832f02f200b403b8073033e077c6c082411c7a197c7098045008e01240148cd9018a07846aa92c71bf204641c285e112dd01ce0598077005a00d4001800b02f236b4026808b0446384c0f180a5006637e420c806d0e961d244028651076e0ee403984710b1e03fa045c077016636b402680790006002c6c0803100da1d2432880b480ef00b403c8035001605dc27f84f702f20ea43bf8171005201dc11c808b1aa204641fe81911c2d022e1d4877f02f205dc014819d011613fc27b803300da1d2c3a4874d100a19443d1828702362dd4a6494c107fa155c119854d0772106405282050abe09ac1368d4306fe111c480408b811636a211cc4ff09ee01340258d471a464dac6d881918a9a15144744077875200d43bf8077009a01246664077866e0ea401a877f0682096403c817902ee05c4014819d19c200b400580030b7a4d0c03b408b82f235cc04585590abd05c6016800b00060ea401a877f00f20d0419b8179008e018c02f825902c2534403b822303c6029420c8191006601b43a58749100a19441db83b902e211c42ab8bd1038e37220c8cd2b1b52388c6fa85b1256d05c601983b90aae163c0e38dc082c316f49a6407780ee046e0bc8d911c4600c42af806d040a1d2c0528805286501de0bc865f00ee0814052841901160a1c3c687910ff20bac22d806d087a00cc66a408b9ae636a401888bb286101de9a38d730abe36a2016c079006a000c0058341066e001400e928d005a1dfc02f807704b2032c95e935d29a252e44ee8c5d194900b603c80b3000a011c001800b196e00b403687490ca2022c02e8dad016b0a1c1188e3c81170d0419b8cd901960f3471e898304be4f4a03bc03500f200149468047003a002c1a083370efe018c02f825901964de4036874b03c601dc6578ca9194a022c6594077867a0cdc17180b51b52348c66683a1083e01dc44889c9048a27aa05ac161016a34ac08d8cc682c337d4669811b883e276a05ac337067a0bbc15f808b05c6335420f89ea816702cc01880331afa002c01a80b3005e00cc02783bf00f205dc0bc819d03be078c6808da91bea16dc02892b719aa34ac02d8d51005204640ab840102c2227a059c2410166013c1df8079006a002c05a81df023601b43a4928f197a260c027806d0e9620140bc92a910da16bc10280a5083250c4711411b809e05e402e92e3018a01b43a4928f02e24aa42d7811a82e3013c0368749251e4b8c21c811b82ee046c740881f1a6e072c099411b8b7e1b2a05ac089009e0e8c0b88423086202a4047805b00da4aa43a587490e9a1944947877b016a0f1c21c84371b7a34dc0cb821d266604fc2508239046a0b1408d811f03221ce2218c4230861090600585b90481190e91c80028167000c005823101650f362dc85eb0cd60d0419b92850b7219ac2f59283000902ce027806d0e924a3c3288079001602cc1e684310aae16bc65f86f103be32f2218c50909fe13dc28292a9087210ec67244238b5e16dc6de43cd877e3944a68821c816b35841438d4680f30f3401a80791baa0f840058dd1006602d42dd864326a502d60058dd1006601e46ea83e1084610c4667805d1b4216dc12080b48b670ee4906928a886300cc00180791baa0f84005843b255216bc9a28de48847002c2118dd10066000c01a80791baa0f840278341066e4b8c670806d0e921944947885d1b4210c4667935b1bca19ac32682c90da110c603c8dd507c220a46f285af0ec1108e6e8803300f237541f08ded0b66108c05ac0b51bc9108e03c8dd500060f84211800b1ba200cc32184311bda16cc2f5866b255210ec3268257199d10c66f68da1104a10c2321cded0b66013c03692a90e9210ec9478ccf00b625aa211c07908010f3603c8dd507c2108a03cc07907da374203cc07900be333c1d480350efe36840058003079a37641fe89491bca212ca1043cd80f2018c6938147066e0ea401a877f0682017c12c8da1009a)) (q (ReplayFast.packedGroup 6 0x1be44e44cab807e32aa69cc6c515d134de57489f51529315e2638c569a671a148fd86b09a631d542524d2f86960e2a695c10d03820b8a693c5330d9211e425b8461022a51b2193c53b06ea0c9a691c85f22710c9e8d491a3064d339629a84b719c9347e43b87209a27149430c87169a1f21dc3ba8422858f0dcc3cd82c699d7016c09447b390e233aa121c36b23461ecc12187be9a1747241c54d09883a1d32682c373049b18e41264d018d8e118425a811f095133fe3998816887f14d421f4cfb8e66485a67bc5d70ced33ce093948e99db0cec14e822899d70dac8de4ce98ae215dc3244c938d76043464946758e4a186c33a4ce78d861dea672c461087d322e1ba853b19163122662c3751989338e13c82e2805b00b41134ce1a0863d84123905e99bb08f48534cdb8bb215fa66cc6c50ef5335632090a699a716ec3664ccf88de142a666c53506ea11e408f8c8a99970dcca314cc988de52ba663c7b702e133160fc8259240202a431894c3234a312230bc273056906f630b81bc845f12dc1174cc382220b42660c10d05d932fe29d9270997b07f41144cbb869a1c0a367c6cf1ae132de0fc835d0c361c5c153822899670d2c556424384861c6a658c1af045532be30e822a995b0d74a2c4cab836a0ab24b5c6ad12d532a60868166994b03e4156439f8c320e7a64ec53722fd325e39790629203240443c4c938b66322e8d2817e864f16cc193817e990f068c5cd486b86d221aa641cc492476530a63ccd6f1ae24742163c2c7049521ae42f886b05870b0c48043258d221da2121c32504860b3a63ac17704f64732637c1bb01f20aca3adc699098e1d6a635c2f915d131962f081da94b30c0c17c8a5898c314842144c5f86ce0c0c9b3842298bb1784a4b4c5981be0aca623c2f916c102de19d832d068202da5edc33b065a0aba5dfc27d0d1d2e8628c8b12973709ec0144a778a4221742474a4d81fa25aa05bd1e7016e0d124edc36513b527ae0d781e893b70d8c5e149c984fa0d124cec56723f5262641c878293074d9c938496f803e04ba101c6b12159020e041820292d7134424a495b9ade47424a4c299068924ee234848e92031d1c1c448fb835e09b4156489186060e22436c11f0a6a05fa42ec5010851212e0ff82c8837b0d6c0de883f83f208a2322c6450c8e15fa41ac03110a106461ec819089c716aca15426189c60982415c04d29a520a61f294d6903f147c89f47e78b52502a3c6c04d256d1e161b99472864314a4190408f8b22023a058c04f01611c1e1a887068eff02ec067477b8a76461a3b4c35b28ad1d8602b93e8899300ec9f7417589924da206cc17501b11d5e0cd875684ef066c13b45b38a7616ca23cc36f08f11d3601e9430843b016410e473b87e24cf21c0c03b07011c7602b881e853f0d348e541a98b3a06a20b0c29f02c11bc61ac94188c8714ec42f886b2352468c3a38181189208fc92a45b386ea1c722acc35d01fa1ab415844ed83964b9223cc5331cf10b0e29d91a9234605fc161871c88b714b42a3438d86060e3221fc73b02fd0b1e8d1871f0e3613a416387be886f0cd4218c3290451108e29a811302fd10861338860879b1c9490f43c98a8e497c38e4321896608ba164c37b05910b56206851509d90b4e27084df06d21b0ca36871c84db0cec1959422848b096c12f807d27d909061a691388473188c1cf41db835e07ba0d4c041044606fa0d3c59b0c69064601985870b520644037874b0e92201494783bb096a1f620c8c5a90066161c26384bf26460eea0b8c2d506420b4a0b0c0dd28a1046e026932881ff00f42c983ba816705dc0bc882a8147061c4df408f852206aa03bc2850c5d00d602d80c48017000c1a08337001600d463a8c8700ee317c04780a3190616f463e83e9016631bc12c823b023603fc5e9411b887a4d3464940ff801631d403b8c5f016631bc11d8337068209640518c830752023c01a8177067a05e407f811b033a078c014806318ca0b8c699411b801600d40518c83011e000c19b8077068202cc12c8c7518be31bc11d80ff0752046c031816118ca2d2c5ef93b51926044c2f0841b0cbe29da08dc337068209640bb81790052033c44340ff98ea317c637823b066e0d0412c81a918fa321c27b8505007e3184248847917b902ce01a800b190e023c0d480a3190631f41f483a90efe077c01f8c6b18c24fcc0f08c788147002c01a8c8707ba0efc20091b6811f002c03b8c5f006a321c63a8c8b0cce0fd40478c830876014c2d483c5278a31f2047c0350016321c64583f518ea01dc62f83a9011e1dfc63792ad18f9023e6438c8b07ea31d40068c7d08124ab46f04077801601dc02f8c83006a321c02d8c6500ba31bc2db804718ea000c1ee93e327d2209464987ef193a1e4c2e0821d046623ec6504077806a002c643800309fe13dc634854d18fa0fa408c840108120ea46438c7d07d204642a2817702f2178403b8c7d190e31d40d484f70a0a00fc21f8c610922324c23c865f18b1022e18c81e480ef23a401440738b2602ca032c0990c4900d603983a90016000c0d48c75006a0f4c1fe8c8b18fa199c2c3808b0efe00ac01f804118c231ac03b8c970b360194047882f26f6175464985a70bd64aec3428c9c811f2014926927900f2106410280a280cb000c005803507a601cc63e83fd1916) (q (ReplayFast.packedGroup 6 0x16dc960520d807a48329f4c50109e6123a94bd29707794f9e04c822aa41b48341de4eb587823ad29efc11106da1dba9e9c7270e254f2e13a8e2aa78b09a469753bf869a116c1e4881b104246b43a38cbb0db60e229dac2790616501a9a6d29519754cfe1ab93da8e1709a41c3439f86b21c941cf409d8a1e26ec43e8881269a4cfc286809d137211344e08619262a10b48c98501082a49b424b91dd01191aa64e085d7889a26e204ec09d1372113422489c1136a175c201409d813a26e2339c2ff24e1027628789bb10fa22049a6933f0a1a11344e08619085a464c04e85c324da0f448ee9368813b186498a8501085a02048c986a906be4da404e83d1007e16f424b870b0ce51aa630c887d1102344c93685bd0ced17ce30785f28c3f187c35487169be30d246f853b18a7a08e63998238a75714a425c8546a71b4f0c350938ca7530dd40c153a78d8612b29d2c3730791340629a8d0092d703f44b54c5d862231720c8c04f03212e260298b88905300c4414536d830a4db293bc36d24ed37b61888dec9743144c5d04c9d86e63272047c039011d4e8e03193c686830d0400585f5065e08b2208c53b082109166b882448fff14cc3ff47c986de1f229d0c3d527494e7e02d92e0a53b0dec94e41f786d207da9cac8b3030e227a321c3650c85498629692610a8d3cde78d83eb1e6d28d62658a34a7130d4c381538190d649a29bcc479150d4b1696288c2a6eb005c00680a49b7336e4459536f91c21a6447c536d86ce108a9b4c017001a02729b3c5cb0afd4d068b28f1b26823cda9b0c35d0e2d4d7e2969480a6b70ccc19482aea6af037c0815343833a4d0a9aac1d90d954d3628989c2a68b14f405152e988d64ba299fc511136d122613e8488a533186c6c44989847a4a62302c9890c0931be1ad81bb18de33b41565165a67e45441ed9164a6870684114534187b23ca299fc3e707e6450a99ec5f500154ce62ec9234a61f166c987862ca66f165c2cc82aea53316c494c53318a22143c58740a39352028c4cc53298d8a2b9a993c4b909822e0a676c35b19d94c8ea3789b0a62f0d74a488716879314b41e453158a4a10a2667c27b067e09f466750ad81fa42b295bc19d256d4c4e65580a4a60b025c01452e984f64efa971c56b0af218b296ed2dd031212e457b52dd89722a4a357c6af055d4b462898511162d122635392d4890b122424252c5831222ba95ec5130a1e2ca295bc19f03c94ad605280d0a5672bc40c48a8c904f209c9598a89104f062c41352b3830e2822958c34b069a2ac24a4c4cb25b91dbe297876f02fd0a861508948987712e42608c3aa55b016c02e8ce2a53726cc946c18913512e6e8f38b9b068908fe11f823b20954a262b785630d61342e1a68d0b19754a0e0d79428a3b309041a691d8a4ff0d8c1674a35897228d293dc52f06ce4a224b7c01712dd320e8d191a903f20dec64152778a6a047c0c1527186d21f5ca31525f8af615a435b5249a3e21c1291dc27522fd48de2cf86b28ea300cc3a8522b861a0c4c1414bf780b604aa532c59d037d293e5328a4f17ed487e18b81b503c948260b98a94a3f736f443844e989d2517a6f6c1251bd9478e8e48860a39b40943794de183e637828e5c30f0739376608f8dd8a37f0c4c9f34d6b86de35aa6e2c37b1b8944fe2fe913e949f0dfc52751bd869a1c128c3c41d188913a61a88243a346090c27488a0997f461c65f51b7863252828c3c77322eb1edc8ba517f83e60d3c3ae51758d8a330a89fc69b0e01330e13a82f31985343e2b7931699270dd4687946285130dec0e583750a7613b464982e484331e5c3ae8289043108e61af8238949f29941818a4ea15b13440b74fcb86be0d1266dc5dd19b53d5611385eb0b3a189205ec021003602f2740c6c7096a1bba6fec521092d30466088dfd17ed304617f82f5182139f614082e49cf3072c1bd8cc49ce709d41494e6f839639ae1bd92009ccf0da48f14e638ae615e43244e5fa352468c6414e558692385a728c37728cd35ae2998d6a848709d41214e4f81da2c92720c1b103dd38f60ce819f03cd38d631b8be09c5704546ec4e2784fe0b9a711c3570735090e36282429c3712f43794e1786d237c2387c6190e1d384e3e68e0fa346518a532c2ff06022992703c37928cd0e5e1bb830d072d37fe2de857e83eb12d40fa4dfd85f22fba0f5c68528c21b320e9c1d303d5120e1bd81cb061a37f43ba88770b66312435d8631090537f618683750a7636040bf80a9021a37d66fa82c89bf3096c1888df5867613b26f8c2ff071137b613f84ec9bd311ac23482829bcb0c341ce4de186d618e42998fca90ab219418088549bbb02a41644dd986de1b2496d84789bab166c9154dd183ae09626e6c27f0689372609294709b8b46a48d183270676320a6e0d1f128c536f63d782929b6b0d8c1c44c8386ea320a436c36d10d936c68b694849b5b165c3594da98042004c04f4da19a261cca6cec379079936661b491f49b2b0d2c10c4d918aaa4502652c1b51949363629d837502fd36261ae86ad1b0b148c38b4d8186ea530a6bec3d30e99296652c8af89af70d549634d77841a1c026b9c6310152097242cc59b0c4d1eee3dd88589ae306840cf825a842f43f485a82171ea935ae36487209ac31bec9584d5b84a24b926a7c521091d351e2b686269393) (ReplayFast.packedGroup 6 0x38dc6eb8667054a07746fd86fb0dee100c24c8419083e18b41118cb88933161c01983b90fbe1f943fc875308be01c429e813502ba054471984991a0d0e0602881df023606740dc859f0d2638dc6eb86670df6141c37c84f50bea10a42018e15083a25cc62292bb0ced06e60289385037217d427182a5023601440ee81df1bf638dc6eb884310620bac03881571aad06e62f484e3054a01440ee86c10b3a06e40db8e051c42378c73b8843105e20c440282eb081e0e04967807108e2344449a8d348d8317a408d805103ba067472186938df61be41d493668bd3046c02881df0df61be40ce8e371cc20ea42e5859d0afd138e02881df03ba046c2d185e90b4e138c34945e9a88a38da271c6c1058239b43728e0c854b046c02881dd03be1bec37c819d191a31ec64283a90b96138c2bf411b823631fc152805103be32342d481dd18f61be437b85e90dca326465192370d620aaca1d847118c619549bf45e980a2077c08d8c8d03ba31ec271c59f1c110a9602881df023632341df92a282370f8402881df03ba046c70082a50b3e138a152c05103be077408d8e01009e387415284e39cd21b6c1608e6c854b00cc02881df03ba380437d86f90dee48dc35881af055611c4686815100de1d2c4029405076e398420c862c82370f9c2d4804f00a2077408d8df709c60a9498444e38066243a08dc11b00a2138c2f486df0d270b0474445e9809e014437c86f70b3e17a41558693285e1d2c40286b108e2103a349c151028a33bc9ee86df1a2917a637c86f7246d138e08d8e2909c604d40ae8151028a38646818d2d091a490a271c3e709c620cc3f74585855606a2271c05107ce138c69694190df2172417086d489c71be438e93771c59046e02881dd02350b0637c9376854b19546d3411b8df21b5c37293771c19014616080510236368c6d584e31b5e277c4178805023601446388dab07e60b042718daf032236cc5de8dc3070233e4021840f08e20594152810701b63494027883105d650bc09f8d4889c72ef46e182df0dae371a16fc6f90bd1046e271882d0ca20b0408d8051177a326436b8c9f0aaa0ae416f92fd18cd138e08d8c7f0582046c63b80510b56138c64c86f90dae327c651858507b232142f4c5c70d95161637c86f726124dec32a8c950e5a0c348f944e3977a0b02207c58707e64d2a08dc2c1177a046c328882d0f220bac028858507f216ac2ea84e30cce374a08dc05107f20b0437c86f710a20b040288cdf081e20c417584e3009a0b040288cdf10620bac143932d0b56072415c811b0466335c2f493071a5a016c9a4806d005e340a2f4ce250df6507c71644e380663a3a207c585009a0a1c2d581c90572046c11984e30baa19542f486d70d2600cc1d0811b046a013414385ab0392065c747874b05d620143b1840f26951a4e37c8e2d23e638922f4c64f1cfd103e349880f081e17a43d94cdf8b5601340e482b9177a37ac36b85551bdd2ef637c86f710a124e62ea93731d1d2146153923689c7198c271405192720b040f18c8d1b6e01346ef80511cca0a1c3c882eb00da00cc70e40518582078c49c8db700a24e440f18bbd285621425dec1e30b8221467368e37191a3874019885080a336dc6ef86fb06860ce412c8cdf0ca601444a0c5c31c6d24e616081e3191a0fb470e4935826a1b4a160c1ed126a24e419c833f058217642dd85db0b720b944a0943b177a3064964c6c31d212ef63628e9092830cfc19c82e5033a16646ff83e128a2391a160c19d0b3237fc49a89390df61be42bf82c11c2a00cc1f686f90d9625024aec53b177925066d7804d1c8e531c96442c186720cfca25803307b650ac1728941067e0ce417282c128ae1784362895ca8af50ec6e542c185824ae636192b892830d0c19c8def1b8e16dca2b85e119d2096c741823d016a18dc4a054578bc6257417d884f1d2208f43378e82a5734ae4960544b8df2512c3658e2ca89736ac2db92c90f221fb402786c307c20f1a49ad459127206746468599289624d463f544b98e231dc1a18339067e16ec2dc82e5193e096ca258c94926b37fc37d86f90afe24d4a158c9e926b31dc63886fb06720cfc35d82c105ca519c4ae89350bc2515aa33c3d5190937fe37d86f9075237fa704c6e51931373e2de81ec927324e46fb4da7a876384249cc1ed18f6519c6fd83db1b4e0d0c19c819d0b32373c49c85d90bb616e412d8e09047a02d4a39c63717ad24e66e78da70df60d0c37c83390afe51cc12d8e09047a02d449c86370bc22502a39cce90cde384249ac343067218c411e825b0d8a24d2a33c6fb0df206741d494591c0216646ff54598b9a07b2a2bc649192950be1f9942ea8a30d0c19c825b1bae36bc71f944b858208f45e0c6c31781512671883db1945258e3618962a8770cc419c86f728730e543964cd38df2334a721ce431bf550ce24686b09c871b947215431904e285454a818515f150b670886df1d211bfe34885f50dfd50ae37c86caa853158c365541f8b82194aa0cc6df1c59210e42186e51ced02d611e80b48b0b161c2c28e28a82b10742c594bd08bd4f4e1ac93d2a827084c945540b842601e43d2c7a504e1347e29d837324de19043ba8d1ea77f0da428993be9b6b0be46da54058066162c1dd52978b264a5a9f9c0390b2206b29f7c65f268d4fb6018806ca583)))) (q (q (ReplayFast.packedGroup 6 0x15ec1d686cb11c2258c43d48e1861e476a43dc7070752463c21c9172875b0eb40678880875b1c1c1d585770ad2009c00e801500460314a268f590cf20e74316834706aa0bbc08083ad113e23e447088e70d861d6a24cc3a91b4a52dc63e438189320e021d5c90b0aee15a4013801d02560eac312887b1106254c813487b8ae215ec3658357289a0e6c1bb894e87570ffc2bb8569075634d42158627013221ea485c70707fe15c42b4857b09a61b2c2f1890b17aa0462674c0990855265e2b8857b0d9615dc2b486271a6a220c00391cb12c5253e4b1892d803a15c491a8023018a1c1c1d4918f22e640bc7ba8d5f21f1231e8f89268917f145c23080ed27191c1e3838ce9132e24b44768d350c3a17d4336881107fe18c446388f911664ac41b4853b0e3e21c48d687050a2e23842678405129d1c1e49688ed132e33a469a85f50cda20442bb8571004e00543298f5906aa349408083ad11f2239c45f8707113d34966748997125a23b469a866d0ec90eb62b4857b0d660eb24cbc8d511b638cc4cb8ce9125a23b4692872907fe390c2668443119d390e2b4857b0d624dbc8c4841d22c538ce4cb8ce9125a23b469287290aee15c42b4862d289a194a4cbcce9125a23b469287290aee15c41ac8996901320241174d25925a23b41ff8d25080a134c7194e37803a00148e98331068601441134d25925a23b46928c7b19d138ce08c88db08862352717c0c5019d34fe199919c9a7b50cc1564cdf86aa337a4cbcf590ca525fe2c3803d241524b667488db089231ec467491ba492312244cc3672789220e48d8997125a17fc4bf4405880a22ca43dc87b110615c4013801d0af61b2c44c812b0d86044c69e902f1a7e318c39549638d8a258a70cc05104512f568ab8bd49c2f01441a18331045138360a88f7e9c134db48d594c49323044c4c849819302044c4534e05a4ca0e22700d15b10350eb61d68dfc8e0f1c1c4704dfb8d8a001a388c35f0c361c42408c525102137de29187250c3651926f1d1f11891374e30d883e9b8f1c9440b4db9a39253126a9c31307393546a3586f49a2f3af41ea8eba92f70da44bd4cdf860e4f62650c6c3087d25ee1a48e131c2d11de199883287330d348eb426d84da1da201bc0370732146c29088d511da111446d4399806e0e646a8851f26dd0e668418027002a040c470847b1f35041e1b99260806f041c8e98399006e11dc6b74953913e239c08988b2929f33e426688ce88ef15446a843999c5e0eb42478e5b08ee238201bc10723a638bc1d48e4b065e0cdc01b816519420e646b783db1b72134c08c40379c5e0eb401b8d16820f0cfc198805107fe041c4a7895300a2367c71883ad1a32125c6a9495380a2367c0b28e11051a254a4a7c2b502ca0aba083c10708e2009c00a8e3108f6040c68c410780a20cc419f8027002a25ec083894f02060ad266bc6cb259125ee71880511b3e00f42c783ad092e25ec1428cd707a64fc44074cd7919e0ea4a248e4c92f7009c00a810092a715c42bd86cb2592254a083c0511b3e009c00a82850522041c68c49299a1a23ca45fc355117d20461d58810880b24a446343ff880a0ffc66b4929830a227a485ccb5130e242c4c886c3214e10f43bd44058752100466f840519ad246e48d897b0c0224a248dc5fb0bfa246a6dbc2751bb132fe1b68cbe99af335c4674da786f24a826b2c385220925b621c85e7108924161098078908b16bc42248ab915625b40c289049aa34e5447643fba2ca0f941fd83f1228918162c5803d04261814a0943e387ae0f8c78e4cd799ae35426aac03d252d354e23d8291129d0fbe1f78f2a9a0f341c83b4d518752354478d83d51e5135461d483e107da450a688c8f311f215dc2b488d50c4a17ec0034d0d889a236a65ac6fd1a1a34441018d250ad215ec65a8c63099a1ac49b78d66996b32d469242039a1a154c46785690af613349b7820287ff0ea42f083fe9a6b1474a4e4d259a1a233a688c8cf09fe15a42bd86b926de1ac46b24d0d875234446928d0d07aa3552692c3a907aa355a686ccf91a220eac1d68d0d1a2b15242a5850a9a1b0ea46864d118752354c84190751aa20f7463190769a1b0fa4683c3d52109211602c823d108a0a1a681c3a91a0641d41ef90789a070f541f5908699f30ea4677d08307aa423a66fc5710ad2178a66bc3f707520fa41ee8f18833709e41ad943c833306640cd875c9973099c92a4cb5803a513a63dc3a92995318e2a5854923a5312e36186ea92ef1a644bb4be388f60ef22f7c3f90b0e00cc1dc87dd13bd097e2f585ef04bd2ef62b1856d0c51277e024941a92e7012c4b949858b1217524b9c031028a01ba49cc6ad276924d61a985fd0a261c12449c41f196921462c694129087146c2a64833873a0e541ac872a8f1b16dc1f0878c901f00f41dd47f98a3e4f4a3efce110dd239c236ac6d507711c762d5866712711b7e32b86068dab1f7474746c18df64b2a349c6fb0dee19ac3124659930a197c6f1405380a610ec9a845c98df2172444945e99ce21b5c74644e38c8218e4625449987c20f5463f4381990a0fb470a42a5990a38fc6eb8e3b0373013432c411b8cbe08f421c8be280a301440dc83d3261606e408d805103be32141fc8e368373046c028819d0372167c3498e15033a01440dc859f0d26046c1c08e3b03be) (ReplayFast.packedGroup 6 0x2fa21e7cbdf0c723142173c4e328e62f4a160c0511b26084c73a42a58ce238e2145cdaf0df61bdc6428dd7009a0a2c2ca8671276e189c71f820527dd0a2e6eb80511b061bec71d8213054a19bc96540b585ce3934a2480b4834f1be444f40b5851602d46e582c1259102d60d38e71051602d474385b90df2335a05ac0030c6207040d38e7105ce393437d83430df20ce46f9825b047a02d449b863719b62f5a145c1a71ce20b9c726828b00a2367c0f08dcb19464b0401887ef0ea63a3a0d3c2e71c9a0f7c14581a70b92372c0288d9f0b120b9c726942b0b823a1c7458df2834f0b9c7268ca307ce3a440d38dcb079e0ae495c43cf85ce39341f380511b3e00c42d48589079e4ae4363849f0fb24a44945449f840a17342f483e700a2367c01885a90b120e8c0ca86f70d8e1afc3ec87e90fda49344118831035617e44c282851cf619546ea43cf8dee1b1460e41a785ce39346f9800307ce16a40288d9f0b9a1be41e789850bd219743318e87034e39ea1e7c3e700a2367c0278031121d0b9e65183cf00a2367c7188593007a0b9c72e8df3093e39c49b58d41009601b42af874b0426201473d83b908320a2c2de86fb0dee16542f181e10d2618b432a8dcb1d0e08149a3449f994637cc1e780511b3e38c42c9803d0e3a4c2c6e543cf9c620fb465142e785be3a4419c833f1c620b9c6a0849f2616372c17682cd18320fc465142e785be3a4436e94351ce10a2e1458e1105ce334c74886db0dc23a344408e5c85cf384402886f906621bdc19f8e710fbe1b94a168e5d1d1a1b3469985630ab50a2e14582e726163932173c0030516067c70880511b3e1bec1a186f906620cfc1738e710b7e15fc2cb8595266e3a34a248e7b1be608a41468213171d0b9e14586f906720cfc1e7937705cd0f3e14582e128590a2e15c8e1100a2367c651803106720cfc6e582e505c60f3c72693330f161e4492682eb001220a47468e5d051606ac9d985891ce1227e2dd86ca9103014437c83310dee0cfc2cb8d3d1b59156e973848d05590a2e0288d9f0dee0a14146828b1d1a156c68c487b85fa3822408c00306f607e413c91d118ea05e41a08cab00524ab46e8475186760cb41564405880a2ab2383c00301264c1232cc6591fb23b4409c8f8c8cb34a1c74f81371d711676001859d0c6902ce00180b3000915ee01994d900d915c600893008ad31a1473e42d782de0b5c0b44499a5662c4a202ca8103122a821ffca81030e28021d5c31f07110ea664e91a524dd0e06185940084071b0c0fb400391ce080c47685710af61b2c00183ff0752233c46d86c3078221ec7228e4718c5080e1d5800398f624a41018002850f09e4193420389a60ffa013c6990a2e1ffa001c0031101008e1a482fd071100761a6884c802b0fb41ea8ed4800700744678571003a15a400185e31206340a001c01d119e00544768003272a33e2001c01511da000c3978811089e235200ac01d07fe005446780230932318a011c3a90701005600a802301a2009c40891e90149009e00184050405007600e88ed272a00741e98c7b00061c1c1d487332152420c8478ee30cb216bc01992a8803b0a1c0018571004e007400a857b07fe133444f86f702561b2c3a88c63067a0cdc081840505ce258c4534751913e0a1c28f85710af60ffc3658027003a04ac1d48403099a0f4c00a810312061d44389925f114e258c174827903be0ab2453c707075242348538ee120e23e6421c8151114d1d462b8857b0d9615a41d4801506560ca492882e712c642348408ee1207e41c47cc804f0ea1227e1d48403125a227c455490380061012455c0030ae215ec365890310f61b0c45548b389ea13f42a8489f87fe000c00a8023113e318c198872d0ce2034433c8d350149227e0018027003a04ac202889f196a22cc4c88d1a925b000c4c393711969240e013801d02563fa432c898112050a1e013801d0256000c1d4840303c2083c20283d30e0e0ea40f180cf050e41147669047209600cc34142878e0e0ea449682871daa3b749f18ece850f1c1c1d493ed0e9219444a7908b050e415a4a7c01d00464cac10e492d8e0e0ea4819903b27c640da11fc0a9047d24a649488ec911f0ddc447490b860e495a47cc52d0f0923ce8c690f5047a4492123d0e5048e4482470c35727d508fe11f8ce0912b0d5c728488f860e509a441c69927111d0636191768aef0d649f54003800623cc63d85768cb31c1c1d4908f087242a2001c0031a1a23b22bbc00311da0eae467844911b500de3a0870480071c1c2bb856907520ffc01b87290e4e152c2a483ab0c4e34d4441800323a638ec73a84390cb10eae440835707fe00dc2a4854b0e4e1ca42bb85691c6e0264312867918c60cdc1d583948cf30d0c70c43ab87fe00dc2a487290e4e152c71b809907560c344b143ab8ae215ec3658d10806f007401180370756513471743ab8756147c28d85690af61ac438383a90a3a15dc00a80230c5a029433c888322de3d6c8c2915d231210e420f8977130d00de1d5851d0a3e146c2b4857b0d621c1c2778577111e18b401b8679132d223e2b8857b06ae0e6c1bb86cd112a223c362887a806f1c1c2bb85690c5a19e4441803723110eae4708963004e0eac00e81330ae215ec365918b125923861d58359072d0eb61ef83f91e310eae46d83ab0ae2)) (q (ReplayFast.packedGroup 6 0xe6c094c8290342068c481834512060e54487801300360094045830d259a04a4940889a921f06746a18d4b103b084c45a47e9903a1a6c3f448298016479c414890387264ada414c08b10520e741aa856b002600942be81010d6622f446d830d1182226c00d8025025222bc0888ec502963e12476c3eb2415239e86490fd04223d5a414c3550ad6067c00980250afa06740f28393259a1acc0ce88288117067c0ce808a91b71a6c47a48d58342068c1ab9343267a0d12467c9550d36264a455d2c511d1053e0a68e94826304c40a7815902b63a7a098c1311e1e053475241318262052c7da48a7914e22ac09f814b1efd22ae4538ea5026e3afa453c14f02b2050c74a48a382ae04fc801402d86ae004c0d0819d004200b49a142c18582341a44fc0ed1179220644083e107da3ef2440cea307aa3a8243dc9110d3624aa42bc8a30d3622b2414d2f7117920764ac869f1315203e19482e28fd31a644a647df836207923ecc5bd26f91e4e0e592568cf30f8c78c409f80a20d0c33c82270cda091200bc017001a027a3b5c11f05ea1b1c1b691c68be708042f946e5822612ec3b746d7a35649ba339c3490ce51b5613188608d83165c90d46bf8976151a349c5290c1110d621a84390f5621c438c459d83f248a412c91e50b3a089a32ec303069a0614704464586ba1c4a31ac369079118ce34d82ff269918b60898ce48c1b00c40268c8f0391182e01983ed0da917062c583ed29aa0ee2218c07d007e000a085c5c1242e17ac085427783f210c4900412380be0f2a06bc0d7057a09dc3b581228c13143c2a345f7830a21ea2f4c51d0aa1179609281270e0d02062f68081082d000e00185e48b93000c98b45a78006321a2d0c003173502de00180b6848b000c122459b800618d22c4c0030c1915fe00186448ac3000c916455b80061822271c0030c15127e001949087ff000c88043d7800649b2085c00302150ce6001857e8053000c01442e787da342216fc56d082d014e1ef92ff00a50b061608ed507ae3b4a160c3f107ca41d201bc5130a5a00da152c4610a2e4e32145d1f10b65069e0d3828b172217ec5ca428b8c0217f460041a798062e5c2ff8c0680ef01dc0d340b580064adc66d40778dee02d403b833106720a2c2ee94388517000c02886fb0df24adc2bf85bf03c906e62ca86710c4d069e03b805103dd06561ff8aac823701446bc407780ee046c6ef8d4d02320fe463b4077823601dc70e819507da32320cac11b00ee04646ae4077816a046c03b819507d6199c37d81a703720a2c4fe8c9485170144636803d0b0e1bec37b85a526f625fc4178419100a4934407807903560814316859b0d3e32620dcc19503720fac02881191a8906e608d81a707d6199c918930b0232355a0d3c05103d106560288d7f0b12199c63f83f900621c7491881a71b5501de08d80510686141c19884f50dee08a421480771afe387471081950b1a084c0dc8bad1752245c2fb81e918fe17240188e2d103a169c35e94cc837338741fc8c7e80ef13d428384290236014403b828b0b420a9400182c10cc6014437d86f9083a0fac62281b912e219dc6cb857f0b821b5c6cd42c1800601441a1833104521bec37c8d8b042610743328ba9175e24641ea8677128215fa152c00309ea141c214805106860cc411486fb0df2168c2bf82a51b16084c20e8918854b0fac20e89708517046c03b84f50a0e10a40288343066208a4152828b0b4e16ac1f5841d1752084c6cd85c91ae90a96348805106860cc4114811b05de362c109841d0cca2ea45d783e90cee1bd431888532346312459d428b87d6198c2c581b9083a014437b85d5241620bc01d880519ea0ed415484710c5d06e6331858b007a084c9fc407780a21bdc6c78e610cce00f42c983eb03720a2c984882f100a493440781ab08e201da145c5a70b56001c2e48dba8373000c73080510df61be42d08e770372168c2d5857f033e36ea0dcc0511b1e164c01e9309105e2014926880f0d3e06aa08dc1e10235069e9858e14823702d437d83430672046c0d385bd16ea19bc94241a785be01441a1833109fa0ce427a86f7054a096c11482e7034e325472b8e7505820fdc332891505162eaa0d3c0510372361c6d98c89034e394a0dcc0510cbe06e46388c6d192208f41098b8d121a0a2a0dcc05107ee06e46dd8d8f067f08f42d8804d283a4fb20dcc65f0a0e13d419f8dff0bba10a48c381b8867f014448a8937042608f46ba42e780a2376c6d18d791bce31dc1fb80312842509466842df80a20d0c19c82df26d6096c1738da31af237bc6a68d2909c631da173c33f06724dac17682e7093e3524638811907da36aa24fc55b093e35b47418c9f006248f22add36b1a3a319c08c83ed1a59127e0ca849f192a358c271c03110ad127e2da8055059a07243c9823d126624c46ff86bd0b0217742b0863317890b9e19f833905da01446c98d751b36348411e865f059a24c45e2828b8bba37fa0dcc0511b56388463f8d7f1c4a069e10981b8823702d4001828b00a21bec1a186f906620ce408d86550cde19c42ec85dd04b608a42bf81a707c225d448a89370c820b046f341a798e231dc64a896d1921046e14581a706860ce4360825b05ce0f846388c7702363252173c3430672096c02882e71b2632546df88351d050f3e1e786410c6e) (q (ReplayFast.packedGroup 6 0x221e13f812525c9140e1af862327150ca645a832909eb22ac00d432989ea22d4194850306ae1b42281c6d1013f004c01288b91eb20de404f890e865313d445a8887033e068419488ad117113d645a84f50a06230c13388ee8a0722d428188ab86be244a284c099195d140e31988b5118613d61ab93430a1213d433888b689eb0d5c9a185090c3618742fa839b11ea22ac1bb88c11aa623d42b5857d0d66521427a8502915721c48d688d10a321c141a88d53117914261ab8509110f019443e46d18c66230a2bcc6f71f9508fe26792ea84331b44a6240bd9cc642a4731819f00360ca410c83790116019405e8f63047e221a10cc01b0e5901962bc856b0342067411380652685030e1a588b48037030c28485730ad6067c00d819d1156192c10c81e9289e178a061c5790ae6067c32480c304ba02a447788d7234e22ba486c23f1219030e00d8021018a15e42b98649018524662c9860a843315cc2b5819f033a134c10c491789a6154a48ac0cf00360084062464b918622bc0c2889a8a13192c28486f711ab2354045464b86b20e6c8c583770afa15cc36685790c96237488f88c09227186c9a1491186be374a487c37911a924367af8f63047a3d82484c2a90635241e1bd82ec9207230c45e897b11c5237645c863911dd030e47788b9115e030c46b48dba8b61f32029c43b00a51e4e1848792915b398c12d4633833e0674319889b06060da44719463097e1b0c43987430de617340f44857830a317a368c7cd2352468c4054633915a230417c86330ae615f436888e30d8e450442b837f11b61cba319c8f5115a230417c88e30d8e23fc46e88db11d2144c25c8633062e22f247fc5170d3212d49a648db915a230447186c70ae615f4368856b003600942678133115e047c47f80fd0d6622f446d902c91ff006c012813302d123f6a43824091e7144c0c488cf869a0bfc6dc9206915b0c4495b48a58312144c414889fa42a4eaa43dc4b90edd215e46088e311ba23d42b9856b0afa1ac436882f90d8e1a6489e47879086146c3c348298a2632ea40ec4cb28dd202e6c08d7318910e3645a889b1172098c1c687cd2346327446b47b58982182235ac52f0996141e289854687870f0c0c042c783e618e416344298ae615ac0cf819d0433178c0f441a39136227c46e408b8346022a094c66b2181022e045837706f210a44988913115e086437e81290ad615f435985070a130e4495b450786a6067c0ce912721ee207411e8de30e0110a610c86fd0252022c1bc83770ae615ac2be86cd0d6610a449782f50d8a44f41c89190885315ac2be82190dfa10a435981290116140e2be83770ae61b340cf86c5232223cc1c8866f1c7910a610c86fd0252022c1bc83770af215cc2b5857d0c961b3435985790ad61bf43138429121a24fc2fe8dfa8853067c36288f28663144c9c44219915e022c10c83791171086610c808b06f20ddc1b083310afa15cc36685790036008432980c50852257c4b08641015e1b0c7b8442982e609d48bf891d049a248a198c94512962544126c641015e473a10cc53b01160ddc1b088710432251436287210c82252a10cc08b06ee0d8410c824d11821ed4438853b0d8a1c846618641114909360458377049a21c429d808b06c2202a126c56b0afa25a43fc87270d6e091e2678552843321c429d817304321ee44604219924a10a44b241298d22022c194819f033a0cc409489110d3e2484291871307220792094c6910662022c194812904321c5a094c3310afa022c1bb85730d9a17d4348832902521c4c10cc523117a1a7c46e412986ee0de434887f902520d842bc85730e4a0e4496b852d048e259c4a288ff126209943c2834f02e607cc10c8870848f14b40ce86c50f7221d43ce824705ea382c2814247833e24bc4ab81f304ca091c12645038d8a0d3c17a87c92206081c8654129920e259449e812912a910a60f9834f0f910cc6045887b06ee0de4214833089eb1a6c47e44298d3622f2198c959121225a44a18129869e05cc29d81f30f91022e8cf808b0dee10a44ac856b0afa1acc2848331073604a4395865510521fa41ca82ef09ea140c24b848f02ca0c34456898f279625a2214c08b233e15ac2be86f70d661424198839b02521cac32a88290d360e5435a851306a614b442b869b06a6141c27a88cf0c0210a44a348cf8d361c1442f91a311420c344a24857833e06842fa866d0e0a096c42f892f2346332c4a8482980ee0f4c37b8579033e06746cb8dc31bd6084c73b92e3037210647348e290b5625fa35ac56b0afa1bdc3598573119e0c3436689650d8a3a22094c08b06620e6c284919f0ad6022c37b850709ea15e439480770c4e1ad421481288d6b15ac2be86f70d6613f427a8e770d6a1fa2284d19f0ad615f404586f70d6615e443d8deb1d1a14243948627124e199473b4509a33e15ac2be808b0dee1acc43d892b1d1a01dc48889250e56144c29685e1240e38f442f830d2346228448941a386264ada045c08b0026008400d81a103460d641a28005014a002c2fa8509262904a609489950bfe25f2094c6010bfa25e2045c8290252240c1ce835501152076893821321bd022e2b58013004a15f40ce808b259a1acc40e887b10ae243c7d082131f65243e48782132082052c777490fa0c6052c784481d833a449c40e90de9207) (ReplayFast.packedGroup 6 0xe943e187ab10be21c465d86d90b65167605480ce8b130dd47f891f48b0b1614472457d8afa150a27ac7ab09e915fe25884d30afe22a42c2c535074e0e8c361857d094915fe47284b10a6a129c2bed21110e606ca253c3a70746044c25344f5900e13d22b9c355257d0b36166860c8ad71a449c4456183f20cac13f822923ca0104014455d86f6072c12d821906760bbc144455b925e2a122a1c4e109be13d636184a489c70be417d82f51495132628f871689530d2c385449f8a2645b43dc449586d20d349df851307121b8437390d926bd11ce5668a0b01da2c0a218c3f900e1004e009859c8853004c49643ff802624aa1ebc01308610e4600985e48217004c085438d8026204219cc0130e0d000e00980028653004c2e442cb80261622108c0130afd068e00985608343004c2ad419f8026138a0cec013093d046e00983fe8187004c1eb40bd80260ce2014c0130051028e0c393de8117015499d4073a69e1c4a032c5250e1d0096267946880430dcc8dc4013833e0674012801301160d5c10293430652353483188d5121e0e440f3867111ba02f2009c0250236008400988c30da223a427a80c311360c0c1c487cd23460194061889b06060e243e691a30a5a1c7c1c686311ae1019627a87b9071a0dec46040138026230a00dc51f25da186498e40138c66004c00d4021804a0082009c7230025008695b83171205004e27a8013033a00848319041065208441098f51214a1864052402d8d8e01ba012c2cb004a13d404588c2804b0b2c2b58013004a15f403288c30116068401682051b52106495b8319062610a408086b307a601cc24a84cd014501ce2b5857d0d66004c0128101033a068c3f48f9f00e63f0204fc4cf1085019616588c301160d5c032809f04662452165c87d06fe067c0ce88af0c960b2c0f2831711820bbc45e80cf04ea238c05494768597067c0ce82ca8237046c045847285975264325411b86d2230c27a820506c215cc2b5819f002600942be88d5233e0d5c1ca830d259a1acc19486cd19fa37ac08d8da31bde0a44165894488e70da446141a1834206743f5808a88c71b5c92a440f815e0ece0f98d0487431b14037433f8d8601ba16ac24110be468ca4542bba1b206ca0e2d12d07d644d20c8c735214903fe0a481451dad036633d85eb0cf902b63619463097e473203dc5bd00eb018c1e8406f80de427484083eb20c201ec8278ee1210200cc056883105d6460c7b2805d00ea01bc9118402815b01bc84e866700f6413c037909d21024dec85385c50b0e17542d49445211901ee7709081006601bc84e85870e3901d603a90ae80f30a9c0d440759dc24204037909d006601e44028763083e3d3c9e68007015a1064207858700f6429c2d285d510620bac4ef8f6500fa01d481f8041108101d6926908100de42742c381ab0d3e42ac384807480f74204770803300f22014037909d279a001c056807b211a2dd433680cf13e102b6037909d0cce418203dd06100de42748408ee100f2201420784710b0e064484a87e7009e20c4175942f026a136203cd061105e1d2c8408ee1006601bc84e858726f6460c8538f6516ea1f9c8464075900a49343a680ff00f210642388205261d01be770807b209e0cfc49b807b209e013484080331ad2224c81f80ad00ea1e2c3c8880505d61fb4415806f212a04d40a881451f323f9c06d936b0a86423485592c12586163c29883b92696103428a8473101102b61f6908080eb01ec827804d210200cc45d8893207e01ec827804d210200cc03a908d01b23f9c9b590950e7642ac0e285570b16071c0568006838b42041dc84c9083a107c7cc80070b0a3d3a06cc07b209e01348408033057e500c2ae81c50b620ee411990a70ebe1074003407580f6413c026908100664a9c03d904f26660aec10e823309ba224c81f92c1258601d4003875f19a901d6298804d210200cc0cb8d690b1650141dc84610a2a103403a87c50e96484441584a8815b08cc03d904f0ebe33748304075881a14c47f3819d21020e846b48461076614543e29211095213247cc80d900861ce403a80ad00063d9206cc46301b20b52449c93d00f7420477083ed21023b8401981e120e241840ef903f00f61d2c402924d01fe214403c800908e2001c102893f215501ee03d8f9921023b8401981e120e241840ef903f033e460c4b98f651fce10c44498f4e80f7420477081e120e2077c81f83ed00f524fe5e890ae867f0cfc81f493d867e413a49cc8510426274a49bc1e320e10cfe8308ee121020fb449b909d2102164c026833f0c16157c8538419083a08149ae8006926f42042c9803107e61c72499c5130d364a54903493187da01c2497ca9927862a42496c09107fe15846e4492b82ee0ffc1a042c983f20b222cec37b03f209640eb86f706be16741ff81771b9916761af86f706f607e41a092590b390e2e1a68771235246b43e691bd0cca0e2a494cfb502723c3a493c533274d17de1a485f6924b14b4a44492380762f8a1f1c3e507c5248617993ca92170ddc485491d86ba24e230fc5250c3d244e14893f291eb14ec9d440b7866a02da040c427010123be1a78de091af03e4637433d867a333a468c18924f50a861a7913e80a3014415048b986da330a45bc317194902de1a180b6916b0ddc1e648ada8222062455ce050a8d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29f60c38a8294e7114c54b498b9982060a33ac4451371167e39283590e22186c6fb82290b3e0a9c4c5867494a3061c4c74a4b86e648ea524c335079914ae295888a9473046c0684a378e060d445424a0b9d9e3e2c09c8fd693fb17ec2ff8a3893f306745df49f186ee14f441949df8c6e2d2a4a8c4c114851d461b787508c971484325440f84ca103a147c03b051d04c6098895093bb0d6ca2e43b384ca0eca349c4b30d2515ce1bb857293a70d2c8cc40ff828203fa45fc4b7117d1ad60c386b48047062c01148f186be23c23c9c37b0f25248e2c7892292bf0c4c3174341a3da07e41bc834106ae257a21ac537086923b62c388ec8dcb061c372438d86b60e3238ec3f90e391a0e1f086829393198ca054997a5322b3a4cac35f0c361c5a4c9c09501a1261e2898986931b144c4c64991815e247a4c7c445151d26361a688aa9317343c35b4987869a1c3e265870e930b114c4c1c445163d26062228a0e92ff0d740ce871292fb1114579497995f6113457949778a222aea4bac511151925ce2958b4a92e3098c51b496d86ca25b2448c34b06d222424b6c2631a5d1b561a586d487470d341d14969823647524b3c9f90c7227724b2c6391871045e00581170681258e4d683a9137125862f08736820f18e408341fd817a22c40fe45b593c211344ee42cd8b6a0b3233ac3570c3619d40f182288e6f0c640f6470d8e1a184439b456180b648ca08bc5f5022d0a0614081d90ac1257e028822692b318dc520495789de4c72080c01f020125563ac81ec92a70414245492da442373c0f6892d03c9130e50b84c3164d06c60d8924e92a34be474b8ed102aa3b5a4a7c56327a1194e0bb924481b319ec06c8652875f303460583af1811026e1ad809a929b0274991485d89e2217246cc8d9137123ee1ad88fa929703dc91347b98f72307a4a3c4c11651251629283289287130458c494186d222aa49fc9b5089226e249ecdf115a124de2898afc925f143c57a492d8b32178a495c31b09c641ca48ac69f135d216e42d89ba845b0c5c63241fd83fa08b2042c5f1010a105a271c92b09c62452495c4e306060bfc524491594a20c045f5490f987a2fe434c8bf485870da440c82c31041241e13c82ec80470da401149038d32120223fc317035e11fa47bc6210d6d23c630d91e491d7132c2608a7291d309fc2bc48e5a80e26ea471d31b21fd237e4e28187133d23763dc86c505ea428a46cc445136d1d4636292db0f710ace3a89455056508ae0d791d504561c245ed48d58102142a469c5750ada1b2a193c327103123364a48c5714f9231613c88c383b2241a460c4cd08011316262869f0de922f6262869f0ba635423a6c9490e9922ee596844d163522c63108611017922be4a484d7222922a63628c0e913f0deca55489d8d8a309a44dc7c71581225e6638872817f005c05f489389a646c23ebc7d7134d0c8e1918606911b1b145ce488b86a61c2a444c6c5178122161a9852d0e1521fe8d18d99163521f66cc8b7a908306bc8cd432390720c8a415d1a30f8f327458d432386461f1a411c32310452036191880c90531b146104811a72604aa404c5d30de5201e59687ed9622111c58d47eb8e5a15423f4c3cf21511f9e1d08c248f8b0c4c0ed47c3860224ca17bc2f7130516a62d487028ac30b2c2b047918152369a3b1d13923e21ee23a6c4d7212d1ce61b48267232e1e12387c30311551c2e89c92150f691c1e8d483898f9a206442f83890a0e1b9c41446d984f20c24144438f869a22841c78db48daf07e41bd91d1198a272470b81d905950e862aa83a0850f0ddc18382868da30a9c8cd46cd860e35ea1d2c6d90e050c8e1d288e509720c8a325d3e9085513d67008546894f22e43db84f4874749a413191e2864723941d2864b118a0e8c1918543242221cc25346a18a26227c903460d8d224772253c5110a26234c47b839f11e21b0c8f788d8874b129c4754323874a0c8c30644a7894e233447288b106ea1a8227ac8730b650e9e2e986ea874b0e9c1d183a50a6613d2359c6ad23b91a8625e860c8cfb1a8494f402d857200b2325c3690c1900b62aa802c8c1b0e9c1d1860c8c671b0c69894628c1b1b0ca3185331a6117263d585c88bcb0da41a683031c260e222d4c6910e0a17d453b457f8e52388a253c4a7116114368c980c2895f05ec22044a7894e16a439388c511b214ec1d183a50a1a18dc3e8887310ea48443a284410afe05ec47283a707461b0c257457f874a143431b83a30a761f4443a8745088202bc43c8747094e147c37b857f1132153427f85e51112221444b8e55199a222c8e8888c8bcb143431b87d1074a0e8c29d88750e8a1674220450d894e16a439188f0894f143447283a3097e15f425345c990e2518a2e2c34d2989129e0b983a7074a14d425f87ab100e129a2c4d1a90eea1f3443b94c50dc25202286c57f0a1a16242a987291189162643f88f70b1215fc8d8852709f613e40b983a7074a17143d588710b9206cc4c645c98fa223622e2c4190a2e22742e288df244e318493980fd013237522c4c53b02e60e9c1d288d311e2236428c85888b5315fc2a9450d8a7614322c2c7c31a45143647b85850afe16a428685190a2e153427c85c90bca17d4949885f234606cc47245e589f6237c63088d28b931a442e2c8d31a9e237a2d4c173074e) (ReplayFast.packedGroup 6 0x1d1c4b4c2ff0951108617f842081f303cc07c802888ff11fc4b44a23866a0ccc18b8cac923703cc01444e985ea13a2435c5330d86524c9099138908310343208a308e3f18dc48d457f8d360d4415d43a393fe047c5034325941a0c9450a80d717d62104394839d05de154c38f857f06ee27fc2aa812d096221ac266811907461b0c8178443023e2952435c8c718411c7e50a8beb064a035c42087291aa61c7c50c48419b3a50341bb886b14e22104511486b8ff21ca42a9886b099a04642218a0e90d736746a9886a9463145436184611fe21c82250c4a10881262e28f87270aa1240e1a98a00918f14cc29b8a74908329bc51f824d14a51c7e4ff83751426370438f479b88c2240a2c2c4610b09035e06b8a08837706ec0144799918e518a06bc0d713311c7e28c9269240e28c206bc0d714190a7e0f982632881035e50a8beb053e035a1d1c44314e90a7e8f48a190a320d341b4829f140607e4509946310e246b438292070bea2104502429f86d247a450c8519069a284ca31887110ee46b43ba87050e06481c2fa8691140a09b41848a0713fe283c05792768493217c8d18bf881af2fac50a832514020d2c507829f143249a442f91a923460da406b8537134e280c38f9481140e18c435d837b039628f412d80a9049227fa14fca0f081a4bb4a348527053e13342218118853f27fc1b481731422315c50942498676262a10dc1f304c614ec62840d786ca27fc50081730a7618040f98263074649a414f885f10ce46a48d1879b0f7e1e640d9948104361af404480cd015223d4124805501ad0e9e0d986c3097a21cc3a183a68f8305cc29a84b508c21f02157c309055d30f661e949a98af14542e4497198ae25c45334c5784ce09945194c518c8202bc0104c458b9a100a61ec7d30da92dee8cf833510810b1616288f48dff06bc189919f086e1bfc9ad4a258f6e49fa192cbeb142a0c945bd8a250e525132512c7291c460ddc60f8a1d144a287c32086c521524c640374c219432281c8d78a1096f70c9450a8beb141a27fc6108c190e523d641aa832d06f22864502851916f530864cc80cf01a24dd40c9486b89b2518443548cf8d86284a435c5e101b10e3e18691da864b28545f5886b064a28244ff91e9071e286236bc35b0dad0e3e29d8e79071d0eae29d83670d8a0be43bd9481015221cc43c825d0f6e1d1c0e083ab059d0e3e1c78a06864b28345048a1517d621ac19289fe8c87281c0168a12864b47a450c85190a760e3c467834d140628145038643061209e4192870290d728545f5886b1841068635281a0984b384c6974c1d83e22e72435ca0d141221ac5004c0398064bea435c86b1432146430091bd10be27fc8d491a3183a202c0e58a0690d7147c4358c2506ba1c4c90b86ab0d4a08440d085d90cf53096502897b142521ae1a587231432146493489ff10d6233c50386d91409172623085c8984327fc60fca030752283a60ec34b270124064809480912321b431c889098331c9c8c549d39412283c4e98a00981b197c84d4c0b81523362310c35f0c42165c38b4c09a6ae142a603c2b7019d300e0918c0291d307e41bd88e88cf34d041fd86789807170c985825c980310242de840097f3327450749598c7225625f5ca0d142e111c5074be3999a296a5efc6c712652ec656780ed161d2e6e25d852d06de1b2459b84e1079115ae8d6856a967704b4978443f86da1b1c21f4b3788f204545ef47c389761f0a51ac4cb09e9233646680a71676324c54648cd814e2c42448c77510ee35aa35fc5290d7d22361848ce2901b2d4c1348b368fab099c55747c1a9061f023a6c53d0e991f2e56a80ed16451b960ff8b9c814f1b940c5851117d6029a3abc33b065a0ac222dc7571019029e05386e508b6062c28887cb03161444448818b111a28d431a445b97c61b9422d84cb0316144431a86bb0f262b0222dc18b0a2211143e5818b12da2ec2053cbe30dca062c28887d5014e2fac2888a51031614f494c88cd265218d2053c7d517c61b940c5851117d626f428880a70a22132c1b4818b08b6498440c863123462e6c7378ac0973723e459640a7831614f494c861b119a18d435d80a691f71bdc8e8838d09ee32da053c1af061232c447d8437012a029ca1347d58dca2fe4288818b17d51f2e3ea87cb17352fe61b4852d0316261c5974be38dca062c2888beb17c52fd62268ad097c72f8c56a4beb89761b0c31a4be9a61a07ba5f1c18b0a220d245d64bdf8d9251b251bca370d362a125edc6c907911b96372898494a3114c59647c38d861f0a372ca510dc92f1623c8bc4924324845434bd388f2332c55a489b830e1b0ca048555025a2a1c08a82fb06264022372c89b0a222f4c2888bd509761b94a378a870d9a367454286a115312f5e2aa833e97ab111458d4bd395ee2a24372c3750dc9226e28884cb0a5a151c40c91a31136324c6658a82913714b42a388192346226a5e2cccb16892f0636193a4892b0dc437243a5869a0da429693bf092a0e243e791a3235a0e949af48db91b636d25dfc44d16192ebe1a98762836b06d40f74b97810a2e5c20b48f1823623c25d6c52d06d21c3a5d5c663000d2ea61b493c4973b0dec95f4b9b8996116a5cbc20104b52e5605c80bb00512e461a68a98971f0d2c5404b8d83c219ea5bdce5f28bd2cee50681871519)) (q (ReplayFast.packedGroup 6 0x51e41218325236e2be454a80d70486063c90492990a760da428a8b12831f035c121818f1222069417b8c11086e148c57c824301ae2654348862d16c22df45ad85370b3d18b65748ad70a76090c06b89950d22167e1a486c51ce6480ca40443781ae063c12182f7182224440d28af9152a2b5c1a4853b15d22c9436282750d3e47eca4042f7802602ec47883ff11d10a5e0938296831f2be40c78b12852f049408d4243848651e406b424385ee0c943b280d705ee0c941218a232339090e06b835f05ee0c9406893eb0c5a035c1af93db063247ac1b08437034a2cc457482430d8a1c6c439874310e21ebc3ca82970b3e1a446c2462d81ae0d7c11193eb01220c640f293e5019d167e36282970d3e2c9214bc27505ea0a5ca5386ee85ef035c11c8a5485a729242cf410b86d22cac36184bf28c60c0c85140d7955a035c085839f05a62be2162c37503e61904057875d058a093a169c10b01ae0e7c316920928622a54595853b05ee0d7406b810b0c32362459283691a261a4436184b528c61b5443982d30e86043437786eb05de17345f481669027344c35286ab0c3208442f986770bb22512407c5330dab172420593148c5b042c06b839f15f20bdc085835d01ae344c35286ab0c5a2ba436a8a95158608441d5480995860ea458e462d86d20bdc54a8b2b28c621e43a3896d0db22b0a06bc0d715591086392949e81af0bdc08580d70e4a354a06bc0d715f108661ba86c30c59035e06b81350841035e06b8219286234da10cc0d7101250c456183030431202606b8c5704c60d2c181886085ef0bdc55647e7a6ea068c24847d3817252a23d9c32b101d19a613f80f528e10bde17b810b236e2b5c62f866905ee042c6318ac28eef18644ab466995f2301454a442198422c4a17bc10b0cd20bdc5a08421173e2e4c1cf8325032a32fa17bc777021619a41cf83590e4a2b5c1b78325069e3d643628ac303e60bdc54a47a9997e2a523bbc42115d119a656b842115d209d452c8a151c562caa210c10b116a50c457c8421149e08660e58cb304322a52210ca4f15f232cc5618aad1656098c938410b82162cc217bc27502e61ea445c410b821610841ac93eb05ed108617b810b06b20c647288395066610842ac866917162d045cf8bb5236a21cc9088d01176d19a6561826503e629d454a442182160d6417b83191ca2193c121920908422ab41328bbb16a22f0c33482751bb22f9a210d0ff0cd210845c982f5173d19a65dd82f5178510860f98a750cd22d6a17bc2f702164fec3bb819502160bdc1898421142a2ba417d86c51586099431c88e322051e5e3cb815702823b0a3cbcf13027e401a210c10b28120bda179c2f308410bde3bb8a1505ee2b5c3cb8a9506ea3124574917510e51e5e31b8e0316f91e5651e8bfe8efb12f47a2477782160d6472887e68ec312fc632471589a229da334cb6114961eca2cdc9f515d110861808bee85ef042c163c3591ca1090e31c8e348217042c57c41fb86c6061417b410b96622ab4085826919662c741b491f510f21d1c181948c83a70d7467d410b848609a4659836902162df48fa88790e8e311c1c3410b84860da40fd837f14aa14941348cb306f62df48fa88790e8e0e1c177896916b6074c8fc91f70e660d7408592170b36495a0e9c24303f628ac1b48a5516fa18dc8fa8875109221e43a3896916b621c43cb835d06fe1bdc39981d31d0a30720fdc421196631ac134948d0f9a468c0fd91a304d20b1c6cc8c22884328541218a5516a218e40f9842116b629bc3ca884703a70c2c1ae852504d20dfc39992170bea183c3348d9512fe17340d281d288432d446598a6f0f9a108234ec4d1289d110625e8808859f0da41348c2484872954167826919662cac220835d0a4a0dfc39992170e2649c4307819d05de31ac0ec82430f25110659582690ce62b5a167cc051585090e2dd81ec80d70f4c035423583e625b43e98d94845b0d2c61e41fb9b322f820e1c41b03f603e20c7ca551842063c19281c315ad07d6680871524ed070e58e8443045a2c1a0c7c28503ea304452a823513b60d2432a8ae9158609d436282430f9a214c72a8387031e1ddc3be928f10622c742068641193a14dc43988750f6e1d1440982cf038608ec22084430ec21bbc379869d0ba908d60b989db06922ba4561827504861b1429d87cd29021f241c38873046a28920faca55184207d41924c658d86428c66541f595860c4417f8b2b0d86332c439874303ea2c9429189950d221bb437785cd096212f40f68b0703a2513a610c3251842319454a8ae915ae31ac18b8b2b0d8a16cc43992110a76047c6ec949304e615645924c65850a317e6088ae9152a09d46ec8b2a98430c9452a8c5f1841318e18881cb296207942ee87ad037d317e9048369152a14ec62f8ad7123a14565928515165617242068b1c98bf2cac17f8a950d8606cc439874318ba52c458385cd1c3530866108ac28dab31ac36a8c578f9a468c64e8b1c98a303e40b34c21952a2ab4602c21b1639295652a8b1288ff0c5c23f80f313b92fe613a82f11bb1295652a8b3097d7193c5294a758c7214ec538c59d004129be8d18d9916f91f9e574802d0fcd29562238b1c94a718e413391228fbf072c6f682c906221f7a51ec44718091f7e05d80b90fbe00a23f9c7f328f911fe0fc847e9463) (q (ReplayFast.packedGroup 6 0x1d74139876914011256065842314420cd41b8849514d2144c25c891f015e297a24ac53d092a298431f897f14b91256287862c88471afc19a80cb119a12ec50e8365130e1254211851323521f344b68ab1035e14244e14987897628741b28529130e2a6225dc4bb119a0d7468986ad145e0d9451e8113092a13846504a3d945e0d94423862c945f28bc519c37108461dd443b8cca945f2dac515c50f10a51afe19a80cb0c1e1afc51589ff142e099c25c801d143128ae533844d14bd1afe50e86bf092a144c59a8a25889a2c8235fc8df0d7e20843a38a9719722a6250ec937092a2a22448ca171122281a3a6cccd14ad183e29e87330e9915ee027857a866b032c3078355117628745128a23233a26f419a93e117aa2c42512ca23084250245498aab165e2b9c1a982c51635288e5498187142528760658a9314370ea458d474d902e1d324edc44512872b8c4a1946e93af2a0454c8a91175e2a1a4e7c3d702d9267ea048b64932b286c5168885144d2616320863916fd260e22689ce8c1f2f543074981874a2cba307c60f162125ce2228af08c1f2a4c0658af70c1e06241b8852f165e0d34383926f1635183e29e89bd0c7e51e40c4898112e60ea4307495592aa19ea162c173193a21c443a88770f3a1dd416249818a1e0ea458c4977815e2a9a4b9c52f11a2151c05788210e8e25b4553491180fa00a247fc93706e2247c0578af291bf144c54c48ad971e499a423c50f15211bfe2898b2e8ddf260c58a46b58a26143c5c2460f8982313a2dac4db166915ce2878b268ad715ac5bb844916fd15ae226845516e511de54b8363889a2a3a143c28704ce098c5a1428796da099459c40cb956601fe03f80cb050e0d542898a8306c64f6c55a948510e246b437f436395060c541aa851306c603f454d9443233a2ad41999485056215ac4384363a8862afc54d8baf15690c9e45693aa850f0a1c0658513074a2ada065c07f01962b1c2108950860f11dc2ac40cb81960a1e5418189156d032e1438ac70a7a0c1c4bb863f01950c1e18383670c5a2b02183c53d179a504440c93ab0d2614445e5863f178d0a1e5a38b55169e0da4316853d0a22143c5a4863f1699032e2878abe814f047c21f4083873e233203fcab3014e01fc5018a7d119a0e7c5418363158e0ddc13c8307064e1ad203fc0a7140629f4143853d150601fc3958cdf06c501fe26588cd00fe1acc31191dd0a064f9c6768335054e16d41b1407f8dee1bbc6c485f50c1e0d8c0058573010601fc06546ef89960d8c1bb8279060e16d62978abf064e18221b1c9f515690a1e4888a030b6a2a0c46f83630d6a206414383630996144c05189d686c70e7c4f140a7935a2adc4c08ab70a7a50c4053836309b6291a1b1c8471505029e29e9431014e2adca3c86191b120da447f8363143a290c287926111a210f452043638c32362454d8abf06961bba053c53d014e1cd4a188ab714060d8c423c52f06ce261c563436396aa0c0c8398973130e0d8c1848b44814f211c0538981919a291450e8a3f03120d9c4bfc5110c59211e29e9431108e259604c86231961211e29e863f108d2546562844d1579211e4238ab6925709a45174899953609a4562484791fe24ac423852f0c1220843a38a9b11322b12495cb53089a2d2a00ec51300392446466899e91ff132c4a840a79476029c5e342838d1a0a0a357c5130c5914ae57e8af3154214ac57a41b7836e1aba441ca6914c2220c51948f18c822592454c6c31151203e30c880e91c72bcc2248aee917310d425248b58b522bd2444c45315b121865688859889a2b6236ac2f90da9214e25c8bc090931554444806e908f2f942268bdc901326145df47d5964e113458c47cf89961eee25c8a128f5f12e42608b228f531b0c44e47959302283238dc2630fa91c46507844d142d1bbe2878bac8dab1b1c47f464b8a4a188c0e9463f86ba1ab46d088168c5b4eac70788188c371cbc6c844db8a260e920bac53d02ea136c84b459b8d9211e43aa8320864711e454f42958bce0c8a149c293052a069407481ef02de173425886f4886709d41b5917f086516161b89452886f09d41a787cf086e1ebc73945378ed61eec7404515872219a419c44378f9a1f3c3df91ad1aed104e31e863f10450fd60928e2685ef49cc209842d10b2192a179c5170b090b4e0fb8f3685670cac9dd424380220034099422b9e2241ac0a58fb683ef0fa41fa83f71e3907568488edb02a63e520d8c05b24a600d20c7cf931eee051c74b410b801e52fa06bc0d728f2042c0d88d530362042c06b818f026a0d7c0d7831304560acc04a81f704f607520fbc313195a0cd48cf41d583aa040a0d8ca95031e06c409a94310b3507566c486ad04561da408d827d1162075496941b18216035c0f59409036107ae37b801323a202ec1ff41b1831e04d4a1888091529042e08581b11b3a29520d8c10b0362295456b872501ae1c446fb818f026a07ac08282f3031e035c6fb8e4f15d21b141698fba8363035c085835f1ca1042e06b810b031e04d40d882f715d250c43d48ad68363042c0c7813503621ccca18892a8363035c1af8013017202ec1ff88e9023606c4014410b95f2035c121861b031e0d7c56b8b2b0a6612fc361810b03ee1a446c28b248487090c6218c2f088e30da121c73316622fac561418f81ae) (ReplayFast.packedGroup 6 0x5f20dbc1b70d4e1d5a0cec03702f224741fd41798a5a05e40ce8b3d006e1ed440c91a3167e2494a598b38839b2aac0e68a9e833b05e4554850f06ea18b4555417983d606744238209264e00dc0bc8a89069618d446d86bb03e108260ce8847152e08dc5448269264e08220cec2a707020d2c0ce84c105850676153838106960674161c8db08b50676153838106ce0d2c29781eb0a1e182446888ab103202a4177819d058637144ed8ae0870307ac01b8179125e0e020bcc35d062a05e2153c4cb06ce0a9c59393c50f9a468c4928b228997132c11b8af48997143c01b94b3070300dc61d8375079251bc3b786bb15ba04341c042a78a1e130414cc367069614bc2a3884d11a222ac3b7882104d202a4177810d0e8e37d46da8aea83d707ac95e8037053252cc1d28aa085332ac40f5c1eb053108262968369115907ae15392bd006e132ca5983530a5e07ac3858af483d714bc2a3881b235a0d4c3829389103246a40b98367109a23444c69195041202a408687bf0f720af40f544cb8a5e151c4108747103246a401b94b315fa0d2c4689195015204343dc8db515d90a9e95e8037128e52cc1d28c3a85332a644428a90851f130455442458a262ac211bd4b3006d07ae34c8ae483b31a6457a41cd86da047c05384e10edd06f66bd872e82f31c949e4411784f233cc07c80a382f21b9204dc923243a0a3a01bc037050a08dc04d853d014607ac366872f0d9a1b3c4ad40a397ae0144509409b850a08dc01b853d01360fec36686cf022e474204dc037050a08dc29e80a30d9e0fec8e88d6f013623ec397409b806e14f439a809b0d6625246ac40a3937a0a1411b86cd17ad026e39a86b309ad0146466803706b60a1411b81f90a7a028c9f0861d137a026c8f2919b1c2e0734028872f03b101460de81f906f235ec3668c7500a20a9c14c8555048a14143478210839b07e430e919b06b6344c35988fb054e0aac26b8b3a8147233401b835b050a08dc0fc853d01461caca2681cd137a1b3c0eccbd71ade2e720e6c285046e00dc466819183f205d604c91d4814707e432591dd0c461b446bd4037806e028c46687ba81471afc01bc0a3006e1eea051c1910a7a05d4051810f006e14bc25185471032468c0e64191806e27fa087c39f0c7d028e01b80a303220a1411b89950a5e151c40d91ad021e220c0c8852f0a8e20641ba92b111560b0c1778dc5140d0646289850f14f5043e0518037094627fc29785471032468c8d48d8d1b0216cc624810d0d76223c21e86ae814705d41428813046d00de26580a3021e06449df89f5050a08dc56e837b15420a1401b8236821f028c4fa810f0146324c0c88175050a08dc29e81d90b5a18fc35545ad8a1e27d422dc6d915c907664fa83750a5e247c930870f015218c4958834b0be6186454f825d03b22512087c1910a7a043c31f8afc821f028c1ba819102ea0a1411b8afd125e18643b792610792043431886bb0be62b7446289448147028c0c8810e83e31e4c543410fa77e2a22051c191021e14f431f8b6f11be028a087c8471512028e1b4852d171e1c3a01bc5130a5e151c40c91a30b661af440d91ad01460d4c9c480370d2e17e4087419189965024142823706f20644307852f0a26151c40c91a30b66312440d91ad01461af45718a9f0c7a0d4c1988697021f468c8d4817306ea397c6c68c490b6607c408785ad0332116c3df460fa8120644289881d150d0646a04819102ea0e7c4fa8aec832305d41cf88df099651bc4cf417582ea183c466862b0a7a285c50689fd0dfe0642307c60f0dff50240ba88cd0c851afe46686bf0a5a151c4668819234627fc0e6c1b3142505d637f8175102a0a1411b889b109e12c445781cd11d522be235894a909f0a1411b88151136006437f83d304663b8c457837b03961e4c446830920a2498c9709073211e3e6c0a885b7005e213a457d0970a7a135c452c12d25d1021e0ff80b9082a024c043489b819e034405d833889872cbc4368aec839b113426141b580de497484940b383da07bc0e680b3036a07b401485a70b42073c6b080b708da27e2324d1930c912056142823707f6072c1bd888d102a19e69528bf687f72f5c4de43ef86f220ca033c1cd00cd0f8e9a0867907f60f8c1f74891a47e4df243dc63f0e5d06de19d81b7016d204e1ae8812902b1e4c0e5925d04b91ee61848df48e67176c2ef80bc8d274e14349825c8dff14f437f87328e9b313457246ff850a4fec11b46af9032468c3dc850f12851aae37f898115ed06761ae86191a261aac35282110be6097433b85bf03391a4e12c91f923ee170c05b450983f20d6ca6f4495866a032c11b8495104e1424a048a070a7f0934507450993fe125644d8826846f08dca0484948947144c50c4495892a08dc19a80cb094614fc1b88be30a26142229fca1f145a0dac35744a38a7e1554096853d1b8e1c9426b89490e9a22bc80d917b0d26128c40c916923464884878823d10291d363a68a268a7f22444ff4509940e047c43d443f90da047c8d488192756138429f843e8977383475f4495866a08dc649940917362a1a211c81923462f1211bc0cb066a108c24a89ff046e2864284853d097618fc35fc5111419142625d850f142112ee1b2862c846f0d34289817306ca14a425c88a52756263400e88d10d22206c1778263046e)))) (q (q (ReplayFast.packedGroup 6 0x1fc19a8ccb10e6484436180a702d64b742948461094a0efca6540c9821e11da044c285016a0cd40b5810f014e0224294937910e6484454386c90a7a15548bd8e59151e111445c92b308c221ec5484089850a02d419a8529014e043c0b59379011221cc908887110022a1c364813509a215545488461094a263c4eb92b306ba186468980070d222a3c23e8481086a00ec2e08c9a8113029c087816b050a02d419a937910ea1e74439921110e246b454386c900fe0dcc29e840503e6069454b82870c720ecc49a8453049602a454c92b3019225ac29280891522074c19085f5057e08b454440b5816a073c0d2889b01e6525205ac317034a073c04380b504f20dec67980f911360fd4092888709164d5205ac1cf021e069429e816b08ee155440980cf0e5e25542f085d909aa1224290819f232602d20e7c317034a07ac0d280cf01a202ec05c8c5104864dd491780a4833b225c23c416b850a05ac0d294b3033a1bf418a8355021e4f6c0f889d6837b1cac3b2419d821e06742108a98833b06940ce810f152e0a14a59807f03e60cd413285290c7229c20d2c10f135106760878a80832b1a6415d410f832a14f405384050312043c57e83532862067443891ad22720cc457a8691149a04642248af2833b06cc57b4195821e029c0c3852f050a14f40ce849514324d140ca94091206281c3b188a1142221c48d69269141a229444d419d86aa043c142853d062a067403f8335034a4f6c0de81f1039e2b920f8c0fd02ce4d8c06741cf849a2c620dec285066a1184259852f02e62f4c361817f10e62b8c90888b8834b0dc40b989c31356518c1a981f310e21d7415d82730d221a64472419d862a06f41ce417f823e166a087c10f014e062429e817f0c7e06720bfc10f014e06241ba853d286214bc0b98c3b15ea05fc0bc85c9036621c44398801242234046268add021a0c2c0b3880f01d20984959419d92fa4aca0bfc0a70312043c57a853d080a50c41ae86f70a5e0a1457d8179036621cc43a92110f3a34046268add021a05ec18581670766045c03f417983122bda087c10f050a05ae9fd8494821f14f418a8421060e10843ea8285296601fc210816b014e043c1ae8ccb10e621d4908879d02f234040bece5115d505e60f983710a5e099431c802102f6092c19081c10d761b24485874c82d70c541428d7b0669043e053818714020d740538285062a4b1c210807f066a2abc66588732422115408c896b15523404059ce51153d029e053816b11be05e2053c0b30a22029c0b580370a7a2a344b5810f0ad502ce14280b3066a12e414280b302d600dc053891d066a14a4211854682d70a140598335097205fc289816b02fa0a14059807f126e09144b687cd235249bc590417f850a02cc19a85290a8e20843a3807f06e2247c057816b02fa2a9c4b688fe82d70a140598335097200dc0be817f0a26510c0b5417f850a00dc18a80a7016601fc1b880fd19521dba0bec285006e029c0be8d890bea2474356835d016601fc1b8817301fa0cd40bf819d03e625b4131834b046a1f343df81a50c2d067621f8a9e82fb00dc053853d1b8e0c5418340a7850a02cc19a8529014e05f435a9327033a151a0e6ca911502222c54c417d814e0a140598335257a12e40be8285016601fc05383350a52151c40d8821235a1d1c0e6896d0a5507365588aa904822a820bec28501660cd425c8285006e029c95e80b300fe0dc419a85290a8e1dbc40d810d023e20040be80e928862bb43cd8ae4814f0a140598335014e01fc5158a90814f0a14059807f014e0734287892f155225b43e691a924de2c620e6c28501660cd43d780a700fe0dc4294891f0a8e02bc4108747039a25b457941cd850a02cc3d7807f06e225dc48f40a7850a02cc03f837106ba0cd472887af0c5a138428780a715c906de08f89b0833b20648d18ccb00fd05f618a816682f30a14059833510a601fa059c0b302f205f4540834b033a237c1d28a98833b00dc48e88db150d05f6059803729662a22059c17d016607ac01b40b3833a06dc05984db0696236c576416b95da10fc59740b382fa05ac01b80b302f106de0ce816b006e05e40db8245074a2ac20dbc8171b12247433683ab153d067601b817d296607ac0bf40b383d60c5c37b835d102e36242ac866d0ce2184c2aa83330fa602ca0bfcadd087e2bda0b5c03702f205f4a59852f01fa14f418b81cf03d605fc1b392b1036e06740e68507096205ac0868707232907361b381cd0f9a46a426141cda78a2cd20cec367104206743a3810d278a05ac59a84b10a260a620dbc3670a5e06dc8ca810d02d612c40e641eb862e09e40e58ded19e6487c01480b9109505fe49b852f03d607c42a384b102d604340ff820910be46a40bf836d2756303a104c35324d224d42d48c3083ff4eac62041f19032206c0ce91a9235a07c449a8c1310da30fa0f8cc41023e30520f5cb99087e2e920e7d4b319fd06de8d492b107122ac20cec52f103246a48ca817f06da2b720bec17902fa06748d489bd013a20649d5419d806e0c5c07e8ca9232905f60ce89bd02fa144c36c8ccd15d905f64de93ab0a5e00dc40c91a9137a21b40be8add006e0c5c0bc80fd036d05f618b817c836f0de41aa91a32352397c40581cf036d05f613c837b039637b467982e3243e00a408681ff1bba) (ReplayFast.packedGroup 6 0x1860bc8319016a02cc01083591ca24b1c030820b02fe2b645758b2d03fe2b120bfc17302fe114c162417f88a62b3a063c3c10af902d605980b509a2031c2f08408820f18c419694aa816b02d454540ef82de03441eb80ce818f26a454b81790166008429e87650632031c268816f01f61cac41983590a460ddc1bc828b00c1031e0bc83190eca031c05980210a7a1cac419835906ee0de44968061041625d40bf82c1096229cc08340c782f202cc06382430a7a0c6407783ef150503be4e081f311f218e41b9887310ea48443ce82650496115408c84d102da04340e989bd0972249c4c192f2818f05e40878a9701de02cc0bc835900420c64728828f00c307bc0f285bf246a0064006806100ba07c406385e30c3e4dd2147c17906b20c6405985230042115408c84d102de03ec145d30d14ca1c5a105c3590c3e06fc007800d0082329a077c57702f102ce0778aa90166082c0778021153a2ac49e1885f23460dd4a318aaa816703bc145817906b205e4077828f0d3e2374059428b80422a72105ca8101df03bc4dd820b01de26f42878021135e270c2bf89a8846b26144ef420b81de08d4260820a846b03bc4e080ef0bad041e5bc810727d62d22105c02102f226bc3928359122a23741cb89b081df05e407784b1031b033c0688319031907360688195819e06364e7816e82ff114c5b8417d85ea09d4149411d95a60a2c89c410f8a7a06f2083c10708aa0462077c02102f20474077818d032a14bc2888419039a1a6c06780d1015201f4052803f021e49a4432880310be46a4434817302fa05fc1058ae711ea0c3c65441cd8a222cbc594869f036621c443b88010f8106364c780ee82ff1a643e0417da4d2217c9e7829e823b05e48db817901de008408e888914a20d642298b27058605f208eca7301df00840bf8195257a03bc5488b29021f15fc59140ef804205e40bf819501de2a4c5978bd910be46a48d1849f15ce0c3c1bb93db0656167420840ef804205fc11a81950caa4af4087817308c214a434f837503661b0c3ff887110e603bc400921108fa3134252811d086a4e82087c4610a521a7c95e817906fe04d4010855b15320734432810f031a200c3a180ef0ef211f440292791895065695e8adb150a2b4c56a8353032908d63ea88bb02f205fc010886106420b0c11a830f13e108d65768aeb089a08d2190ca9315222a3454c810f033e03a4543830f01a20e440b3417f82f200841ac8321073e4f6c0bf8a8d15c22c3c1618b1082ff2fb45ab8bfb02fe2ff2190c477064205e41ac8e5106622b9459182f51b6d0cc634f833111ba2b9a198c69f0a5e11841618aeb03661b0c1d3887315be48443a184a50dd60efc622432180422182162cb1515c22c444778aba841713ac0b9926910ce1fc443287b110be18041a9836d05ea09d4a1b94a50f7e11d4105842485871a7c17a8536853f19f493442618a5a2502116c3ed1e6105e61308179136507c60b6816709a204220bcc26115e609844b9817904c22a2411680a903e200845658aa1069e238c6c091a910321dc48d683750a5e0a7c49b8afd123e4f0c25888b4853f0c843da8af483e309841168a8902f22bec05491a715e505e61308aa102f22adc0f98a8906e22bcc14f802115960d3c11680a9193a1904162887515ba1e74188824f01a2070404b81ed03ca17740df41798042098444d8a891bda2b740f8811f02f107fe0b9811f03fd0a7e130897885330494334426184c208b414c81890a5e02a41b3818123521f34010829f088a24f214fc0211be22b3a14cc2c304c308b414c829f0a5e02a41b3818123521f34130833115360ea4553433192da395406542618a5e02a41b3818123521f3401082611be22a72130c52f06ce06048d487cd004237c42978367030246a43e6834b0eea21dc13082a7989218c42ae429f854e0a662968189151e0a640c48021046e14f4202822d01520a7c5418545089204641988a99093e3174543433183120c84548820302f108b6067929b004208b44de432189a2300429086190a1a1c52183c0cb07522b42171d2d1074a2c5a161c98f15190a9e0108a8512f62a4a152c8f316690a660c48a97004208dc29e8405151e09ce1b491f5146221e2130cdb515910916143880c848700845424237846e2b2a120c10902ee4e0a0bcc179152508de0c48a84846b067c571422d935e25ec4d942098b8e4df20ffc2f50d8e10ca0f8cacb03a70bd413a8750839f259c320863713c10696188873c833f12e417a8bde821f12cc15240a784c619ca044c71b1131008604485110042029c4668a0c814f0a14010849527f6029c01080890a26043c251818b15f9043e087853d0c7d043e01080a70112150428784e109be28440c5892f28122c8c59b8ae48043022404e80a701121444010933125a2073c9594021834a029c044850f0a26043c010819f06aa0c549ed81f0839f0c5469f8558833f14f40cf4021850a0cd403f80a70112150428784e109be4af4423892f155210840f98ccb0ae61b0c43982650c7248444648020821f14f41bf8189021d069605380892966143c289853d021e0624497819f8c7e24da087ca990c7e2a42079c8cd0f290226044816b104e029a064c8090ddd0226053810f0112046405ac449151d0226053810f02d64b74044830b019242b45488285016a)) (q (ReplayFast.packedGroup 6 0xb45038db713fd00de163801d0046288c00e802303fe0a940f8802d8046061c490402380fe008c01b808305e200b4543407f80fe008c01b851305ed020e0118021006e020ca59853d0d9e02d203fc023004200dc1788083296606ec03f8a991512028c94c8369108e0b1203fc0230042020c01b82f1003a333403f861d1c2e02d44d8407f804600dc178837500420a1403f862c8377008c01b801d1352008c0108037010652cc29e82f1199a06ec325873118f22bb20ddc023006e0bc466681bb15c2114c57541bb804600dc010808301462cd42298b1681471bdc10580a2804706ec01182a700a22b52153c02310c106ee4d7802383761f3c01141bb804612e41784023804602761d08bd715cd008e04e8023054e14b400e832103762a62190c4a309ea2862011c09d01e6008c1cf8477054f0c9c011c3310642020c57b834900461f348d182a715250cc604e805112f625e2193c48301050c8604e801d020f041c509409d813a144c29684f4813b02744e1426186220f04898409d929a02741ac8e070105027604e89b306d20d24041863504c2498435d82ef0c62173a183cc93138d0bde19382f1803a26f2171cbcf0c6e2f2216bc05115ed092628983510d360924381408385c62a0c17182d7003a07fc542808303760bc2041c2e305ae00740ff8a8505e214b4171808315120d2417e8e670c822a3a041c2e305ae0074041847685e30b8c16b801d13fd0b8e17182d7158201444a842e385ae286c51983a9003a283a041ca99010627fa16bc96313510b169938bdb150d06ee289852d1469045e3ba887728c5028e1ad830b0146045c13c93d519e606ea161c26708c50a96502818715090a7e4dc80af135908e62df82e8846f1b0c99441898312286211ac1f30eb907c64ff8a070a7e280a0cfc0ed15e905d604c862306be4792083c051003a1c42028c10702ea067c0288c931509067e079801d030e067c289816b81e6007429e9431150a05ac0ff419f8a7a06241cf943082eb041c3e1817483230c046324189830e2a620bac10702ea06240418c93153106260838175192625ec5444175820e061c0798175073e2a62083c01d020e00dc50281070d4200740798189073e128c083862d06ea28b20c4c01d020e00dc5028107003a062425c8a210d860dd43bd83c90afa10ec52f418992f6041e079801d020e05d41cf84a302fa28140b5c16b030302641a0417d83fe2812083c01d01e605d41cf84a302fa06041bc852909722f640cf857f0d8624cc42f8a1f05de468c96381070e3106060be8bd910be468c665801d140505f60ba80f3073e007450c4175803a209a079c01d01e5043e4c2823516a5032600f80c8816707e41bd80130af202e405d81a305ad01fe28892d1132e4cc200ec07f00c2034404c810f003a2384578401d80c2007405980d101322a3406780a9031231743bd86c515c1043e030801d0166034404880cf018a017ca65407f821e01fc03088e112f9043e03f8061003a02cc0688091019e4f944b0897c80ff1444030801d019e02a403f80bb07fe043c2228a8f15a20da40c486d70c5a4ca43bd410f8a5a144406780a9069211145478369031223440be818080ff0dfc296851106d2263c0c488d1030212e48d481f10f9a37c403f40c9862e03e44ee40b380c251e4059806128f2113c2248b0c816b0c2c1c640b39602111457f407f846e0c1c542401d82ea043c4bc801d00fe2a5c152807f016a1bba03fc0b306c603242898a25016600741b180c9069201840c885110a5e14f411c807e832301840fc85030a2214bc58681f90a060d248d386370152399c00982f115c103260ba80c900c20d9c2978099089a2c841c583c282eb018406480cb8c464ff203fc7391575007600e80b303220d9c2da8ad900c21bbc1ad80990c461acc8f2807f0ae607c458f84b9132100762298bf5053e02cc0c88175019607c4133844d164212e400e4175816601840fc817505c50a7e03088090132188c2268cb115a1064654b8a85032207c403f852906ca099c14f88df15320d3468592670d2211549938a4d15150a7e0308965053d06460308191053f114c54640b381660322149c447157902ce4bc853d083202cc37e873103122a5c547836923ea21c48d682930c9e294c5414293869a144c38285f500c202649ff9207046d0676364819c840712d410141178616045a0c7c8a7031d0a3e298877c8517145c3cd42818a662cda0ebc1d70501020e09a808280cf02ec033424b8a663132121c0950a11082e0bb88e880a304d402841ff850a12520f8c2850669074e072828280ff0a1403f41bd826a23320c6c6f70e1905f629d858880e71be403940b38a7a126405980b5a7620182059cafd03122a62030c0b300c226ac05a8aa308922a9a05ac1bd019d01860c688d9016605f4030835309a2144c2d4885f2346063405a8179836626f2030c061031a2362030c18d00c205e41cf89c2831b02cc0be84d1031a05e20dec4d1032b10043ec840882ff134417b8319032901860bc853d037a01844e080610bad05f649f817902fe00843b2872502fa04645668b0b0d422c120bec179063202d40e9834f03e21a6c2248bd910be21948d491a30f621d0c0be80cf01522b8c1bb8e51065610420f8c17f02f21d9439284491641074e010844915a105fe0bc853d037a) (q (ReplayFast.packedGroup 6 0x1162178c01d08bd0b8e00e845c85af007459542d3803a2a52165c01d14290b1e00e8aac858b007458942a7803a26fa152c01d08ad0a6600e8c54852f007458e4293933a47fa13ed2892381098607e86ad092509260318402842b27a410a424395f6061454b421590b63f42103cafd030a2a62101c1f91eaa4792007c00f001a090c06241ff8ee6484449341f7a2f249748bd41d78b2a4e3a0e2c30b02d902f637c86fb0179070e0d7835b23aa070c9ea41bd803a2ba20ddc35b062e390446b88b70bb209f41654195803a2cca0c5c01d1661047600e8ac281e700745618ae9166613a456b40ef91ce084c10a8f52816b00cc2c3871c814f007457c4061888e2a9a009c01d014e2cac053801315aa018417f8369016a133c2698b23160a03bc59688bd12d103be58292ed0eee2c6c2218b10816b51a458d80b51659018600980a715aa0bfc1b4834b165e2a4c29d869b02e603bc56080f315ce1f2403082070b3d03ce18880cf1bda072c06881e500822e52077c21b1635029e0448013003a035c08382ff16662a54053857f0a66080c6db8ba1164a2ba414c889a814f00740538ac28113004c01282690ce60094009826906962a141b486c30a66518c938887310ea0bbc17c92110f3a2b240448ad308c212d412584a5021a47142698acd07822b42044c4cf237605bc56881a3088e103c567808715650096009811d01e60bfc1028025152e14d43398db704062c9c0448aeb099e0c440e594b102de079407d821e804b009454c8533040651a42678a90804b14d417f86731b6e080c131802501de133c2698b2915ca2c645818c030e460982077d46915da471418880ee804b2b1c0128abe81e71bf4009811d01e61a6c17f818b06d21b0c299867305aa29ac1318a91097a2a0c545877f0d39062e29a83670d360bfc361897b28c629ac4388873096212f48d68743023249f437680cf0bea173433b9391080d047608e8adb15b20da4361853328c61c8ca348873122e2b4425884cf24222b3475a8ad2823b0d2c54283690d86518c3cc811d10ee2b3c3ba8ad1043603440678ab3015202ec93b85151591062659386d515d5061e2ca93b68047147467440138026008c0c38189165e06240c5887f10bd062e00e8b2b0caa4f0c11f8b2283130bfc1a4865506d21b0c299867328c6080c4388873235a1d0c0c4801d165208fc59941898d361c0433186ec830f007456b801300462b5432a8adb05aa08fc56940238026008c083801d16560da4a318871235a0074556801d16660606903817da8f22e82083c01d15ad008e009802315aa0da4361853328c621c443a8877235a1d143ba8adb153a2a141a6947902e6047456784cf0a36027c28c84f90e062b44348840d09261eac07d80f5020e2acc0b5cb95019d041e29985850c8202bc25040238026008c555834906d214cca31820310e246b45548a811562027c2bf869b09f614643808aa50bea3182011c10728f20d24011816b15262cbc588869b0a321c0c42f91a30b6631243e393290c622b040fc837b2452096c3e980bb03ae10a4068416b85fe0d243178a9316462cbc34c851711fa1c0c57388650e8605ac25884d30dea2c142e683110389008ea3c8023099e0da4a3188730f6e21c48d69479069205f43b5816b15da51d4570417d953251d4546416b81a20a5c8e2402386d2518c43891ad0a66080c2ad8b2900462c3a083cb2d01e714cc101823f164d004e0b580f300262b6400e80d715a2111c2258acf159a134c40f4013803a035c08384cf103e004c40340b399061f32009c01d05fe035c08384cf103e0da4361897b0ce6518c43987430026099c22081190d72154c06780d109f213fc04a80b305262aea059c01d01ae133c28f8b95016603d42aa84930d221c245d586ec802700741b4946310ee1dd417f80d7099e2a5c6db8b1f15d605f4562801301760ffc059417d8b0a04348e24107803a035c0be8b2d020e2c14269881f0fd9041e0be8b2d0ba6060408386371635041e17f8107189106062e982ff170621f481284c482fb007417f836901ae1b0c299897b28c6080c4398743164e110408c84d3032a033a083c8730e86131459140f3953a041c079801d01ae147c26788430aa613e427d817598c21c24247410781e6007406b84cf0a3e153427c80cf01a201f43f340f3820e2cfc29980f2820f14ec083416b803a035c8f492ed28d2149c2678a9d020f2aa41018aaa81e72cfc1018b3c816b47d443c87470951028e16981f707f20fb48a840838d16191c365407f8d860dd4535406186a20e1c1cc84e5086d01460e58df8805b14cc10140238a3215fa010cd39003b008c010818b016a008c010801d251900860168061010601fc051810700422b4456a805110b1008607981810041041e01180b50f86288a05ac10701474d14011407f8a26008c051818700fe05ac05187c315822f64415885e80ff028c0ff807f135d028e501824902f9020e0308827004501fe3e189bc80c300b403f801d010601844de8513136e26a405189c10c3a15fc5bd89ae814700742eb4083803a19d203fc01d136500de47882e2805b00b401b89c300a22cba01bc02d006e0e7c39281bd01e61d944cc4037805a0b5c4d9402d804600b44e1801d031100b64bc86a9006e1aa407981750042008c1ac92c705de00741528e511446) (ReplayFast.packedGroup 6 0xa448184445864a0de41cd840d1572084419691bf073a5134a06837f019e02e406880a500564c0c020845303c2491c12d935d088a146c2a884f9092e47f432a845b02322d741d08fdb064e3ac222dc5551102116422a4445888a22046778459826e052c0308ec11d6e084c759445381a2033c05c80a500824c0c19281e90eb24c2c22982610c5604641d08b5d07bf3f6c7eb8fd313923f82140c281027e04e47c842819fba052c7be421184220de48df8105091a154a108c379237e041428d8551019e154c1bc91bf020a0e6c196889101720cac206855525aa0e74a26940d099a084411b806f02320f7c14080d112ae3dba22bca97165a50fc57542119122155422982110bba027408c823707bd115611b806e88a72e3412d444f8892113634d869f165111267c2813f1d59111623981191f35110609f8ea8887f0414243854e886b159ca144429a7ae42f2206c429081a0de4186839523b610d221bc69b0d3e316a21ac32d24ba52aa219c4d3039910a66f2830d039600741bc8395065a52ac0f684258cde1caa211d1170cae4462210c51f0039104600280ce881b0c34206421792ba1f42077c0ef042d10361bd8405a58e0cac0e582e4833f067c56543fb9d3a3e2c0ac8fa887df195c82f43df87de0f7c1ea915487df45341f5916a82bb0574808912f028a3ca20aec15d2002051c786415d8292057475e40738e26485c03988f683370c240cd43c98486112c1d943c384860ecc223834986922a321d9ca8f030a2bca1d6d0931dba051c7f24037821e061401b43ab8756056c0a09016875744cc0a19006874f13c49fa43a5a11e4144854843925e5098613083eb07590e867f18edb02723e521cccfe502723e5a1cbc397207a163c81a43978b26164483f438d95ee1d8455b4389830a02b454943519d420fac7534349830a2bc20c7c8a7031d0c8e0ae8fde831f063c191813902a63f7a191ced7027a3ac218ac56307a1098613083ed07aa3caa130cf1d07c24512125cbcf18722db461f824d1825062627993b8813f13cc9d7408995f62cb41258117004a0dfc0c4818b0a3e133c044826109f2027a012ca97022e0092125c117142d08fe1c69462838b12d42308632804b062c11f836706fe285c593802528c621cc9088d0104962bac08681c4847f12c40c5853506ce285c59384d308c21b0ca318b0910e6484425283c1163d062659a818b142e0dfc00981890616305c16a8b2683130dfc11f8188822f045c54b40ed95b203b459342c786d2240215dc51f0c890a3e109806085030e2495742478896114461441918cca44820bfc6c31051031e361824b0eaa47ba030ca8113560c8c1478a01058e018455781910e462a845588367256205fc554851b099e004c07e809f155613e45539463092621c434891ad05764a4c28c85f5154a0e2c55184bd018d05fe163832300c22abc3918ab103222a8416a8aaa80c30a3c50082c70646018418e853b02fe2a843938ab106a22a74a59831515361e1443992111556091c5548027049603a46544247851e28040bf8aa100c20c8c163872715620d4454e8315215a0a020bfc28100c20d2454e82c72562147c18e828f1402134c2a68aab09f2518c1308873155248441258d01021a071454f406180c219541478a01058e0c8c28e82471546134c44984f909f60e5c554817502fe1cb21cbc32306ea2aaca318873242221c48d6828f14020b1c680913904962a7c558810d0e4e05b4550830b00250c8e1cb8aa1051e28041638323155602244d54323872e2a841478a01058e2aac4d58553099e2aa41cc83a1153e3404908887306450e86163891715460c2c06783a1070a3c5c1f083f92262509489b43a19e120f841fc910f284a446a1ccc28f14020b1c4d589171546033c77183e107f2423ca12909e872f0a3c3b28a008367044c0d9838d8eaa092a147c53b06ea2aac08984bf036621cc43b92110eea249c0c1843b154d01860308aa485032a8c123c44b154d045e1b3811726d906460c882811401064616381910e52091a140c2c70e522a0455581910226154c2668aa715461b0c0d98755051d0646163872903222a0414083791b3a46cc1c68ab083232aac554819114010a0616387290502280448b8aa3072e2ac41cf8aa508862a9a1cbc2c7071a0c548ed438d9552145c54e857f15550a061638729026a0e34558853b05010e3654d8aa9073e2a9429d837102e62a9c4208aaa85032aa450086fd0d324e6454f8cdf153a04143178a6c832311841638729098e0a0454f8cdf153a1a7c45f81911562367454d438b98c213ec35c43898ac6351a1c3c3871f0240140a88ec0870f0e1c7db81391e210e1e0a2813b1d51053e32c8387029e3ac21c3c151250e3dda0aac387097605740aa8e94870f3ae480181531ef50dce91c8648865f044c08a8b62800b0dcc0bb832f172a02ec0028e51007e0ce4675832507034a046788c690272346a1b9c31906f20cbc1ca436d9f5a41740a58f0286cb01bc783813f1ff90d8e3cb906c86b312fc3a0434180de3d240ab913a845708ac1a08edb029a3aa21a0c15102ae3e520ddc1c3035e06ec0cd80910836246a19ac6650cbe199c8be433183c619da193c3ed064d035e908887308f1007600e80d6864b00741924053803a014a193c01d28290c8600e920885ff00745c442f7803a))))) (q (q (q (ReplayFast.packedGroup 6 0xc9408182b5276601bc4838025115221241338a0a831b046494182b50029007e00f80918122034200fc0190216032c00e91e9040a00d406293e5008e017c00f818d0e4e1bc422b837701a24c8411187650e4e1554327832509b20f4c0cd806f0d861fa20cdc555040608dc0cd4203827e04dc101419b9fda40342af8ec6831b0df400f8337031a4a0c081819a831b0074348842104c218842e680cb23d21bdc35b856528c21a1434384170bc60ba428583d309a60bbc2a4818d06490ad61e18324831b00748f4864f05720e341d2401f88420cdc19980cb003a47a41af82050ff21c5c389854906fa03440c6822303ca0c449ab82b506fa09842e6836105de0b641888325003e0f4c19f820307860e5c0378f891eee0b347c3433f833e1f2c1c4833e803f0464440808908a22ec200cc01f0032031222cc167064a138c32c42ab8a02105c07382ab0ac907be39981ee88af0074393839c88130d7c0f187330c2232f2051c0a308120462229cff50cbe405a227c4510231009645480251139052609d8149028a3a92222c36d0cae417c782814b1f5d0e361c683690711101e606905a802b0054203443788d6125a113c119044e491c44044118842147c1534259a70a4df412c43c187820462203ced307c241d2201cfb920de052c78a43cb88060f2a015c7290055100e9e38cf707a108b611683d507c23c8a116c22d22950f8e78383e122190f7e18182fb15b903be07780608737008430d4351a41e3c2c1f09128868b101c1a0c3e302310986201826102310a8625684e709550a0e29986c3097e29aa03fc53500fd05760ae83dd07c23c3a046c08d1bf9099632d905e84bf0a8434d885484a71b0c4de4179a34605e2113c35107da0fe47df42039d463a5474d88251d5d046608c89b483cf14cc3618303058d04665458119160a1b0c2ce877a83bb06144d4405186f60142079c2a7003a1d9439580f30f8a03cc3b2867116f503ce99f801d06ae0c64963947902d62e8407941db83e609949ac41d3886e2b620dcc539052d064605381bd052e0d343eb4187862e4a0c0ed805d267105ae0ca8161803a0a9a07bc37f002503961808ad881c30cec6ad40879f5619847d6400584221ca41bc940d06ae07e48f68005044e0774a3c820304b5001603391ed06324fec08281f906ae08443948379281a103404c800501ee1654043807708062244067408786f21034a0682110e520d5c9fd91ed0632019c0828099000a03dc2b385f500160c940fc834503a648ac07085f5001608440c785490a962352002d1ed06320264192809500ce4fec08281f906ae084420683790452385c0ee825b04b2021400280bb172a0d1491980e5010d03de19285f50c4a002c37d825f0bda35842b081d3010f34540c7406780ce08442a480f707a601dc04391ed03f20d5c28d840d06f24fec3bf80cf07fe02e4448834528f237a4285826103c22e5a033c51b042203dc1e98077010e07e41ab872906f25034206816b02c204b49fd806707fe0d146f483e323fa123a0b0c37923d6021a07bc08706f247ac04381f906ae08443948379081a03dc28d84cd0d720e9c27e84ff068a12440b0878682d7224434940f7825a04643218b5d03ce3f5c33286670cbe3f8c7f081871fc9021e108872906f250342068087040203dc0968191099a05ac08c864316ba3f5c0f386650cce3f8c0dc8fe083cf046460d89f516ed05ae0c884cd081a0de4043832d072a080410880cf0152094c601826105de1ca41bc940d03724fec0b541a7a1160f8476e41a39d620f847ee419181ee0de4043832d072a08041088729281a103406780a901760944129944f1806068c9fd8190834704b408c8643075a2d747ea8fd727c63f720c8c2ef07a6300c1f181b902d7155411b819108ae2b6207bc087065a4faa043c0870a3603dc26793f681ef03dc0b5801f00224ad20b5c40d025a03dc192808708220de4a0682110e5218ac28d837f27f605ac0d18393019e22440c784cd00ee0f7c8fe83450506125a0d1c12d064a18ac11586590602069a0b5c7ad02d503de9fd80f7010e133c1d3922681ef226c2068211010e1ca41bc940d06fe004423580cf112203dc1c58dfd025a232c8fe83de81ef37546fe40878736021c20c847104221ca41bc840d019e034400280bb07ae224401f8339034603dc2228549099a01dc32984870726109c1a081bf03ce1664227826102322d747588fdb0af63f721a0c39b01a208442228549019e00142668077090e109c05d833906f2194c1c980f7010e068c01f889107ae10342aa84190e5208cc1bf81e7085616042278341046e06421a0c555046e01bc00383650682046413787a1106e181c10990d307c23bb2227c555046e285c0c8c0070cae06421efc26107be046432144458736033c05d80d10672037c07b83790a360844394940d2362255c6ea848e885707bca3f81e487370e6c06843df82322d741ef8fe283cf1d648fb93b7037e079a1cdc03f014a02e40674211873a0c64015c37907360cac2068211157200ac28e85e9031213e4096842b01ce0ce2015c40d06f208441cd832d237e0e74a26940d04660c9422283d30aa6033c068812d099a02e4448862f014a100c015804103c21784315845308b2113c0d38fcc88a718ac10783a1034e4bd4140806d0e92194410e904d1f12) (ReplayFast.packedGroup 6 0xca406584d3025242f415590b1066a42e49c38337216e3fac0198327083223b2155c129038207a2065d0b706523b940198129217a161c065882f1062201417582ab067e04d4218433f88e2135a193c32706490cde2d293912181032e0658335217204a485e90b70b0e0ca49c893d721821694161433582520efc1304329825242f41018ee4864f04fc81941299dca02c619490b9009e08a485b8033066a134c05885570b6e42c40f090b5064e0a2c3f28753025201aa193c419064a04a60ab903281630ca485c8229066a134c2ed8129216e00cc027806d0d061d2c3a490c1100a4a3c0588337051610642238325064e270219bc58b247242fa19ad0c7065242e485b80330d060a9c860801d08490b0695582c082530ca485c90b70caa075c19a90bf0b5e04a219ac6550452075c85f866b218210e415a92ab01610ca61fe8ee5049642da193d0331dca033c068814b027e3e741eb8fea8637048c06743018a2e1c7a17bc79706c63b740a28fe483b709d41a781da83ff10f421c81ff11e903360668e79183d033650383250132302c06642f19da241a40a38fd88287050c80c813f1e750b8e5088a13074621aa0a1c06f02b2050c76342df8ae24da440842cd86a60182163c5330d860b1a036c3d300d90b0e1e985d485830f4c17b42bb87a60bc215ac3d305c50abe1e983b485570f4c1dd42a587a60eda145c3d307710a1e1e983c680e30f4c038427b87a60f1213bc3d3054904661f8811884db0fcc08c426b87620462132c44b02310966221811884970fb408c424787d60462122c3f70231090625e8118847f0f9c08c422d87ca0462114c3e10231089e1ee811884470f6c08c422187b20462105c3d50231080e1fc811883fb174408c4027896a009a0fcd23f04b107be86a842883bb01cc1d641c586d207120ddc3110375070e18b81c2833f067c50441d780660c9a0d3c369047d068e33581d683371044194418da8d200720afc2bb02c1057660c801c82ab10449b0400d801a513a0a7c3e90231052608e82d305860a5a09ec10b0032040a098c287048a2d1a08dcad904da2e9a087c1610e5d03ee0de82d3020e008425340f5a01a04641f68ec6804f009c14586990a2e0c74401940e81cb25c449540cb819e0a9a064c3350846196c330911c818707744d940b982de04c41924013802605240a7409587323b72039c07302b2050c7614073a02e04fc79c401f8ba60462007c4070cce0992001c01d0842000c00f800f27ed004e0aa8929027a051c74f400f800600741d3801d23d2000c21080a3001e007c04a8409023201cc065848f0d5a02e407d80f5063247140678013172a091c12540b981960c942108003003e123c0518621003a47a400780950812178c2dc8045023207840f1807301721bc413b83c9021d02e6001801d0e12154a04ac6a31275003e065801d000601cc0b68325001e007c21080a30c4247a41af80b9018615d42b685e303fa513c04a94468187028c064848f0d46030c39985bd02ba0462064c4690d2a1ccc21540b9803a47a42108d890d5a06bc3b48611091e10ac34681ee801f01cc00f801d0842000c06591e905de115c0b680b91b121ab424784691162003c96940b9864a0394180830317e6111c5f84073800601cc0af81cc80e7007c1af8571025a4bbc3568279035e0aba00fc0030146007c3ec80ce803f108400180a30c42007406591e9080204642f1800f003e1fe403983252506004c1238b15088630e2039c01f000600743fc91e90196100408c83c30581007e00180a30842188400e91e90802178c00780cb28c24a0c96982a906120c94096818e8007000c067400f8b9616fc1304003819600748f4842106be081437b801f0466001405c80bb07fe06340398003132600a4007820b09a603442aa81190246089c13086210bc6168c2b7856d0b7e032435b841700261c5c116850b1152088c07183e3041e09ac3d0879f249a194448981c72165003e001801f017602e400e8005019600a4105800f063604b422c40e786a20462007c01f017602e40148073031a0ffc1af81f90196108437b85a104aa003c20b84d90a1611b439989ea801f007c0fc835f0c22508a001c073031a007c05d83ff017207e4065801d08420d7c37b80e7020a003c2d3802900064d5c28584170bda1324155822881cf01cc0c6801f017602e4065801d23d2108437b84d301f20344091809504c2090431082df0bc501ce0c6801f01760ffc00e835f000a07e421084f90a92485c38980d10236088c10580730af209540cd80e7034605940f241a3921207920cdc12d02c60792039c35f066609ec039418d803e02ec05c801d000a032c8f4842106be133c2668c0304c218842f1856d0b72105c737812d031a15243898817091a066a0c6c3ff08421bdc2428487086e28e200fc01d003e133c26681230362007400f84cd0232032c267832523d206343fc810f091a220409b814b1a2d063600e801f099a47a408c80cb099e0c9415a810f8c9e069c0d18091821e044c1e7401f81960074210835f0dee006400f8091031a1c5c38985f50c221524005841701a2142c11085790d1a11ba00ac01502310636210801f0122031402f82610c424f9401a801d23d2006408580cb281a063408486b728c21a1434485e305da134c0cdc31b08b10636130818d09a6)) (q (ReplayFast.packedGroup 6 0x23456c41af8bbe158c2ee801d180e27020c8c5dd003a06444e0419d84963b6a0c8c5dd003a10642cc85df0ac60644603819d0416075c2c08efd1dd2084c01e890512721e0c119883925be1b7c797419d8bbe17742cc801d083216549f381910ac6301c2c0819d045244148668213006224e442882330f064b7c41c86df229106760c5851d0ac63bec7738f1904262ecc21c83731e41065683a82291da506462ca85df0ac6061e6038180803b177c00e85950bba061a00ec5df04ca113c4f982a7003a1bf42ca85dd12ae14743f585df04ca00742cc85970322011406541918d362794189808da6b6467a00ec5df04ca0234153801d053102362ef8265089e16542cb8563032226dc42e93c1085a10544fd91dd02aa4da404689e5248227dc34f80ca832316542ee85df030f158c8fb8c07030706043328657220e092c78241818302082c1148f1e8303451c1258f2c82fb19ec0b9d39104c105c6269816b8fb210020b0caf7030a2a4a0a4c3490bfe018208fd01d027e426208ed263270a0b9208cc119041608a479341199e6a092c8a7410f84963cf2065c0cb229608a479140cb8496032a083c96f2606029207dc53105e503ce1d080f3029604dc76040f388823e02059c34b00c102be78f814b20f5029e548818515e901fe2de8c06804303ec05782a700fe018405381bb004202bc07d827905a60a5ca1880b307520bbc144811c814f0084153801d00fe018407d835b015e0654053818b01e6070c0d79431249e052207dc1070042029c07d82cb28620bf4059c0af05a60a5c153801d032a01fc0308021014e0ea42e280b3023903ee08382a7021e047414b801d032a01fc0308c9d01f621c2087c0af054e01fc3ef8060815f008408780ae81f746b40c040af8042029c153801d032a06f416982f906ce064401080a7054e00740ca834d037a0a5c169853903f60b2c17c807f00c2046408e80af04ce062c07d8317030e3daa08cc021014e0a9c00e8195069a06f414b82d30a7207ec165807f00c211fc07dc107054e00740ca81bd05a601fc030817d1b6103ce14b82a700fe018404c8447058901fe15380f3020e01fc0de811903d60b4c01080fb014d04660109431004203cc083807f037a029c169811904c61b6408e41198042058464b40fb823a086c14b40f3854e0b4c1428021014e0b5c07b85f7059501fe0b58021014e0d2c169807f059606e40fd407f8042029c17c82a70dfa0ae407b8317073500860f881bd01f604741b5802105f60b2c0b080f3032a0184166832105a607cca42887110ee1d743ba82bd054e167447a402185a607c40de853b00fe09d408388a110ee1dd401080fb023a0b5c2aa811f033a49dc11d8313220501fe0b5853b02e607c40de80fb023a0dac01088a110e221cc3db82d100fe0b2c0798061059a08d207dc16b023203ec42f91a303e206f44d38296823305ac1bc81f1037a0c7418f8347059a0e5407982ef05960b4c03f811881f703ec03091ed05de03cc16581f1037a00841b782d300fe521429d887310ee1edc3ba8171030607043c840fb85a60de40f881bd02e603ec165919d020e09d417a869b240e49f426f94850f9221c41068dbc81f74fec0f880fa84431a6c3b041f186ee0b4c153840d023a225403081f3061a3944195829706e202bc3208c9d10ea21dc3ce8775049e34ac2c2407f837a0444169402b933227fc50788c700fe0b2c509832500560e7c0f88a47049a0e3c52d41f18d861ca42a984b123b60bbc015837514d61a6c5028cdf03e101fe507899904420b2c50b863713fe3124439887524221e74207807f14061034033822314fe296c6808a7a8447081448182e280ff0b2c3fc872702ba115c3488553148a0bbc258807e84430c944cc947900c107be0d880ce83d3379409640e592e2039451d41a58cca075a094c5af0872197c09441a18ce2028a07ed19d06aa0ccc9ad82ad01fa09f208cc02105a24b64a42407b9e4a082c799405380a601ea065c20b1e61020e0d0815e80f73b4c76c82211da9014602881a5010613b2029c05320f2088c8434053847e09b483a4049809242ec77282450097012c772804921760924029404b9dca012485d804b009a013c7f590b12172032c85a81e1217a1b7403d40cb9dca0134858804f2172172c0258feb009242ec37386e12186496c862405383d242f402980cb217216f44de937d019d032e02490bb023243140658ee4823307a485e8ee5009242ec08c90b683d301242e680a2825304a413d407ba4c64312029c1e900a6012485d807b009242ec12084bf064a106425a82a303de3faa151c04921764ecc86186e7054642d20f7d0b71dca00cc15287e50ea6012c035407ba18a4ef424d8feb00f642e2029cee50092014c85c85bd03de4ef403a8fea83df07a40f78ee483d3012485d90bd0dba1b8c37490c5218642d492581e88493056481941efa16e09247f5804b026a012485d8119823200cc9d990c303de1cea124c05324c642e2029c0492176014c11641ef8fca1d4c0354129a5560ad2065d3250fde1d4c0384053877e1004024c12904c23b940658129217a012481981ef0652134c9c890b71ed217bc20c8325027e3fac12493c680933b9409490bd05563da40248053217242dc2c38033270a3b941948129217a42c42d582eb80da4dcc16142ab9dca) (q (ReplayFast.packedGroup 6 0x7e13c829907820a8c00e81e900560c6c00f9015027e3cd200ec27905320074056401f84f20a6400f401d84f20a6400e805502c2007a02ac01d04f20a6400f83b300aa019200ec279053200741518a08815b0074544406584f212c408986c303fe083202ac16107820eca00fc31b003d007618d801d003f423c1148ee2803b0a5c133852704f20a8c18d84b1003e0da400e8a0f1426443c72481c30d86522c1c2838322e621c4439855526ca0b740cc92110e860ae480a90ed094a1bcc02a92fd08ce11940fe878b0f1e104c3b6820d0241007e1bf829704ce149c13c831b0962061418181610766007c1e0825906d21b0ca40910f03862a34141917310e221cc348855526ca0b6416e91ad242201944468543146e081a00fc1170606007c1b480ac821f091c087412388d61362029c1fb00a60c94091867104c24c2c30a855504a6093a029c053024707ec33880c386360982029c1fb0cda0a24338827d0186014c09189bd2616243412e831e824707ec33880c30246014a061c1fb04fa030a18fc9c513b219744f142ff829604dc76241fb83f60c7c13082ff03f50c8e18d834086433594894431f8ce203340c343118ce247fa0a7c14f06223c6c1058f28863b030c4cc43118452092c8a1430585764eb46be430184ca270210bc21713710bfe0668c0680434864010417182e200820e0c1c10041006e00d802085fb505c01042fba4ea008217cd3c100410bd6a3d8020800b001401042f3887e0082033c06700410bc621980208423084401042e5871600820c4c18900410b8e1d38020813f027c01040238046008216bc38f00410b4e4c5802085a346c401042cb91660082162c7f900410b06a068020857b1bc401042b5a3d20082156d1db00410aae9768020854f1ae401042a58a920082151c4cf00410a662668020852f146c010428d89a60082144c723004109f6394802084f71c9c01042798aa60082133c5510041088e2a68020841f152c01041c78a3a0082004c009142d03365de8003129d0026010800904ce0334033815d000a28644ff8a0f00c2284448185fd0601033600489d3019a27fa0bbd391019d05ae82e866120b503969be938504b902c66be87dd025d01c681990551d9e2464821406b887216bc111401d94260f0450740098012033c13093910412283c50986370d8644843339180801303440678009141e05ac1324009864a1954136802101ca08cc1928a0f04ca00ac1fe84cd019e02a404c809708321954035865f0cca002400e81e3043e0a1405880710e961d243a788050ca21ef40bb90eb21ce00cc1528385060a28840fa8a6282ef01340e3821d0aae182c8a440b180563bdc7978f1300b216dc0e383850f1e28845318a610f7a07d4182401d803a3bdc7908f2f1dd601642db8d7d23c2071a00ec01d2292433c875804f025e16dca0e401d841e1f943a9893080130c9404c8a0f01ca01ac332865f019e025c5ca826503be00842df8177064a00ac1fe84cd0a3a106432a801d03c2072c05e80b100123d0c7a58f13084e4c442a484e318b2142a004c071009e1d2c402820f22c2433c895915900124c448af420f806635f414590dd21ae163c98890da8163452479790d112621f746be406b84660994192863707fa10648858f05220e013c019806b0e961d2440286511afa0a2c058855703be071c87140e5864a283c132802b07fa033c049809908321954072803527ca280c107863b04ea438c8858f05220e3fec2db8033123201ac058874903c61944a0190fe84eb008428e85b90ebe464c326426d804214742dc837284cf256432a864f20be00ac0688655064a02640724263a0263ff417f8f5c849f093c12582471e7d093e8aa82031e4907ee0fd89b6849b230401042499a76359a122d38504c109061bb91a127b508fe06780d1047701f4989423990e64844150423584163af20f6c11502262d940138b5e82b33f5c0ac8ff4808707940f68043043d089e11381591145089e17881450645088e160827a84371b0c3208d1f041b0dd429a872110e621d49088745094a0a8427584ae83f7113c4e041f3862202140f882390bc5053e1228227029e3c620f8c08523fd07ae32d85a505761fec16141c3870a44c20e0c4d31426134c19284cd003606f6508802b14320b5450441bb80be09820bec17d019d06e69d6828a835f02149db4143828601ba0adc15b21f6056477c415b82ae056c77f41918322055c0a68e9c83233be40a58fa28317071c98f827a830f02142f1412f806201b2034d20d1209002601880690011046e1bc839524d6477a07bcecf1d6e04dc74e408d862e03da042c5950bba177c2b1801d03222c544e08085083a061a042c01d0bba177c2cc85950b2e06bc0658085142e06540c0812f023608a48669105011a44a2097c31715b204bc7738f190522089c75081651e3504be1228229219a450c14881651f7902162ef85970b2a00742ee8191138206bc06580770b3206e40f081810232033c0688195010a08a40a5813f1f7a0f5c8054085826a062c63e8ee71e323bec7798213044e01649a38f1b1e42152c2a480850a1606ec23584871d4204dc1488ebb15b2016c184812e83773c6411384d91e3506e62ef85970b2a00742ee81af019616640c08195023608a40ab912882373b9c77d8f0b011b0e14109828d0236) (ReplayFast.packedGroup 6 0x6bc3328285070a3cbc2f3809b01e20af415680fc8137179c76a8f0d070a162c13081e903be3bd40cb85b1047a262413780470f4203e441b88230136180c33f80cb0dfa1ac2078cc811dd2070c6aa8605174a2e8c16680fa81a70a3418d826101a600ec15180d5862e03a2069c08f051a082c01d82a30636034c0438665162a092c76a8f0d055a0e14615826b01aa3ba40e187a510a10356047828d041600ec151831b01a6021c3328b15055a092c76a8f0d070a30b406880cf00fa010406a8ebd01e20ebc15f81df1de903c6146820b00760a8c18d808f019e034403e80d3010e199458a82ad04963b547868385185a010406a805103be2f1c77a823d1e5e06bc08c40d5985602a402d802916ce04940fa83ae81a70a34087408f851a00ec20e810e80770a3418d80d1011e1064146824b041604d407980cb02423a8c01d892308f61f843b3809b02c63af406a80f1050a0a440d48ee881373a8c06780d1083204d40b38f0d00b6026c069833882430a3407980cb0496082c0b28f0d04c2165408c83110db601ea079c28d04c2023c068809905462f4408c40ed80a60462047c28d00a6091c125808f1e8103a614680c3051a00f4047c07f023100f601c80cf284a00e40d7810f0096021c01e820b0452065479085e7087206bc79088451de616fc0f081871e160a2413e83850c5e243c065403d810e06bc087803d2292065478c8031219a1eb40ef821f21d2081409040318062084c42887890f0643a43d1827103c20c8201ec087035e043c2c5824b083a3b54797808f051209f431780cb121e0e14786833103863ba436f803d107620f43f1873f077a1a7c0d6408f81a2043c0f88187162a01ec2d185bf28c24ff404b8ef50196087c0cb868103860a52043c0870416092c77e40879df608a4882404b8072012c06480cf16ea0982025c0390caa49ac0c385bd030500e614c828d020a0a3414c80e902d2021c047800901da033c05486650cae1984767804b1d3a31cc2228f010322163401c81e127223bc477e8efb083a35f43ed87e50ca21cfc999821d2516076c0d540ed851a002414c80ed1d320604750408f819e0024082808f01e619940768ea70b0605ac0f581731d5505ae20e8ea081e73a74780866101d9023e3d681e3043e000c31780f303a619940c88ece810f0a340b4800901d20a6404787ad020a021c0cf821f000619940b5419f851a0a6404787ad020a021c067816904c20a3400480e90532017c9c880c902d6000c18a81be82d703b431781d3034a3f02043c08f051a05a40048299010e3e2c0a8905303c605ac0764087811e0a340b4800901d2052c0c881e3010e075c7d2408f851a05a400480e90532023c106804b0382067c0768fb1040618ba0cfc58d0062033c2229391033e013c036874b100a493494585ff05163e940a59054827304e47bc814b1fad04e609c813f1f15083604781c1051a05a400480e9053208843328203053218bc0eb8fc0811f0a340b480e905320414106808e84431994076420d8cca0832047c28d02d2002407482990096023c106c1d304070af4044408f8062033c2229391033e013c036874b100a493404782e71f49067e82b814b1f4d04be01888510f0204ba0c0c41d060903ce76f8403029a3ab2017c3fd005d03a60e080af01e605a4074872d1e8e3f340a590a481e705a4146818101e608440f74169819e17840b9867681d30a3405781c101e615c406780af03820af4146829901a205a403e8003014a006c0cf8ea91f2a090c333865f01d209b47e441c1851a0a6408241699e06417409f836d02d23fe2057c28d015d067e0cf80ed036309a4030418185320a340048105045603cc1c98e51025905a601f86d2823f013c09440e9823e42641eb814b1f8d02be0e08008805f0604074810f036210640178203041a05a4057819c82d30a340b4420d830206c410180e9021e17840f1838705e20022101c0e9040608340f1822a841b043c0ce81e3051a05ba101c02f0e924a3c328841901d202bc08780d1019e024c0ce828d02de0e440f080350aaa08cc0039325043a43ba057c74b100a043c0a580af1afa40e2017c04f005e01b408741b18302013c017810f040601b4192814b01d21d2432880cf01e608ac0f09049043a08cc0d84203821e0a342004181821e1004796810f051a06040cec5e1001106060a59088821f06040ce810f0405067610185bd286a0adc1068221035e033c125819d1d82387c7a1422184963a4a106c20304963d1a101c203008a454a101c2031e3d07f6152801c80f701ec1258229229907ee26c811683d3166413041c39dfa3cb41098ee8803f284c00f8ae6833309f413c41218cbe1e2208bc32300fe053a056c2070d32029a009c571002501561a482430bf6081a00fc11502222a4a00ec0ad003a007c16083770aaa08dc02a40ad84f20a8c14c801d003e0b041bb8555058a1234015831b046e01bc09b8fc504163f0a032c11502262a1a00fc01f163609e4151801d0056007c549839d04222b0464e88770eea1614088830d15cd007e00e839d05de09e4151802b0422007c0328b81169608846a98b5880cb09e4151801d0056044c00f839d061a019202ac27905460a6400e81e906360152032c27905460a6400e81e9063615540bf8055a02609e414c822904f20a8c00e81e91d8d)))) (q (q (ReplayFast.packedGroup 6 0xc600a80b90026002401880d08083034402880410202030a020c0410162021c03b809900d2025c0e380b5022e02e42fa84270016121c6044051810e045c0208077012e02640e382610026061c05c8009016a005406780b1026e014402d93530672048c285842700d30a3c087404184c202e4009800903c60054018c13b019d004e13080d1017207ec2388013023219c433786550082021c00a810f0b1a01a478c80312291010600980b9022e07ec08c827d0ce217642588087002a033c05881e301ce04e41c283250082298c42e808300f64cd42aa8dfd273e288494e821b147502c6058822904163b9a09dc0e70273055c0a0814d00a20f5c0614133861a1ea205ac117017207f40fd40b19dd2092c866406b80d60722049c1e3068901ae08a828680570034015404da01e024c0268419016a3b2401985e104f20ff480a804f00d602c4036902b1fde1d240ef86511fe608741198274816b092c764406b809e013420c806a8127024c81186671ffd024e04990231d920134019841924f24eb415d404d9d92092c019804d1ffe0694813827902723b248118261016a04ca09cc3fd202a1a0c81581358022068a026cec90066092c4db841d204e09e406580630caa04d481182610b0e4e147f985ab009a0baa09ac3fd0cd6405421c902a82674e147f941278c6e26e202ac2430292000c02a411b801a26ca034c41d00d103ce00980f31379004e1df82610452004c08d80628027035400981fa824b095c9f240f38782018a059c34d004e2a4a016c30301662a4c0138369050600b4079869102be2a12090c18d0241009e361886b004e04ec3ad412183322a2454c819901aa048454882d500760b541b480d523b20c0c514412182420d340cc812503ce2a4a092c303052e0da4171816105061a442474121822e0354192827903420b92059c0b3056a2e4208dc43904163c8207bc13901ed04260848ff70cb63fea084c65f0cce407a083caf703662a2203ac0b901aa01d2047c08f05fe1122080c24b04523ef207ed25d00dd03be0ac813f028e416205cc0250146009405c811680eb27044dd80c713710096146802501aa010a010c1b71351003601080d5001a0a34021c30113710086012800d801a1cdc00693850689003606a8075008600841bb830f07ea05bca0482410b7e061c126800d0211008603a8319039a010c06a8021030e49ac2df811b01b6094c8b88f49045a45da010c319004205b2021c555061e4f6c0b7816d06ae0b84a04804280eb16f418c807502d9036e87986370c722af2069c3170546470a031c9b901b62c6407e80ef01a612c40318af316420ab4108869905de2af46328b1a81fb03bc07e8b2105aa2c6a07ec0db163103be208806304ce149c06984b101de0ab41e682c505de0d841bb869102fe29aa077c08301b60ad41d980ef060602cc1638b1a81df2da461982191869036e031801c81a709e4031c27d00c60ecc041c0d5141d018e14480d501a6020c53c806318a5020e069834d01aa2c6c0f38a0e80c7079c1a68b2080430a340b780db0266018c20040138cde0072008c0110cde0074001935d002219bc06a85b90106063401c84d88023000c9ae84110b72061c00980ef051a0a6401c832502aa066c01082a906121a9415280d1019e01f4052810700220e0466440ef8b72061c327877f289d02e60b880ce802716e40c3800326ba004c0aa819b00421ab42f880b903ca03bc9c2840081df0d740018411054a0344067833d047502e61ae815500060a7411f40138b72061c178832500064d7401c80b90b32077c0df8043002502e6001935d0b72061c01c80b900064d742dc818705e203f4077803f0202029207ec2f1057a138c99781e481f702949ba925281f309f40be40f390ae2a62078c29b020903b64e382d51399035606a85e1051a028a06ac0d5029e011406a80a281d309f433d40d5804a26f414682a305fa26e44dd8533078207144d940d384fa2bca041c0830041032e4db89b9088e270200fc065003d030e751820b1d41026e1978c2702222e1a049c2472045014602882290496402a047c44d15a61a6456d408d9d86052c7c1407f826e3aaa029c2370285014611a8eba809706c4044403d807a01063618a62807b1b0c0b0403b82c2284a012c02500820ab4146809b00fe00f401d8195010e039c1c288a90aaa01ea020c28d013601fc151803d004a00ec1498187032a021c073807b070a1b6c065811925120a9416988a8807b026c146807f0546009401e803b01a2033c0ca807d0082059c02880c503a2106c17487b30096000c144930d05e9012e03f808701ce0e141568afd0d8207640654041804a034409380cf00fa0494014804103ca072c9f2403d804a0a3404d81f3010a049c092842b01a2033c0208910804b0a340b1803d004a07cc0614025851a0c5c061803d06320a8c146808d00fe0a4c0c3807b019a012c012403d851a0234029807f007a0c2c2aa823700f5014e067826102fa2dd40298676807b0a8c146808d00fe03b401e8118811b0c640b1828d0126030c03f81f305260234047409381260a3404d807f0ce2046204dc28d0185024e14682a305f2062418d8261062e00f2047c8a900f500ee151803b01aa00ec06982f90312102c216809327fa023c14682a30636092c105810f04c2021c76a80e91e1a) (ReplayFast.packedGroup 6 0x3c01181dd002a0a6408140238062002c06d4015811a04fc03f400f802602e400480af0331000e00980b9033a033c068807d0016031402f8013002a000c9ba824d007d000e0318013019e034403e800b018a017c01a80010006003c14c816100e610e4011401581a2000400a80990785005606780d100fa002c062805f021600d400c8001002602e41268161020600dc07b80410119002e06880cf002602e405d800b06f6005401483d70ae204ac13f811d04c202142ed81cb1cde227c0f2832d016e087c2b482b08053005400580cf01c2227a00ac029019e02ec00a40298052002c06780bb01a200bc130803b002617840f0804e8077002c0098309007100be1bd83d1244a07e419d88c28053000405c80d100160b6c0148013005e02bc1d9803b0532029c028810d007e031c121403f8036003a005c03f0052011c5438001017200fc004802900160f7c1d9801302c214c425f812d0486173408a86c708a60a6405387f3045d011e00080b90012090c000818515ba044406780a9002602e40b0812d097e07d42298299014d00fe018800b8052004c01f86770cf6002c05781a080170a24009800b0532028a005c5f5001609840688081019e000405c80a3015a0a94107812d02c24df42b7928904920bfc28581ed08de037c7c2403f817204b40008009005205841218065021100a605c821104fa0024033827b00024fec082862f00d2023a007c00f0001008e25f80630242459c08981fe802306f401d400f814e01dc0834001800200a401180110466003c00980b9019e3b7476c87d91daa10e4094805500ae3b349cb8eb0800300040bb803384620982014c5cd04c205dc9c2801104ba082403780e50b46008c333800f0002004c7668edd1da6161c16181eb105a1064328805901163ac2011c00f1d9d004600780010026033c767801100be011c76a81291dba1d7c0dd4011819e064c068400f8066003c0678001002602e43ec801101761d7c01180630ce209e400e80af027a016a011c033019e004405d8029001e1f6405580230066033c000801101761d7c01f8013053202e4004800f027a0252011c0b90012004c04880231fad00fe05c8009000200cc067801101761d7c014800f0fb202ac00980ef03ba0244011c1291fb9004601980010052003c009809d007e513c06780d100fa031402780d10b2a02042f5806d0022008a027c01305320dec2ca80b91cd6096c19d820105da18a42dd86cb067222344a9403f806200ca011c6250046189a019c029001e0344067807d03760984062922500660dec176833b112100ce06781bb04c2489422a4029848a003c05c8029001200cc0f08226806702e4014800901a2033c03e8125001e004c1fe81e1009e0bdc01986831fba051483340298b7e00042ca80bd01a2077c067807d27ca0954128812500ba003c2fa800b002602e432a80630ce209e400e80af07fa013c02d803f0052194c11280a501e2106417b8305087240da02dc09508720a02007c0d1019e01f405c8035025a072c05c80cf00b60004017812b01c6034403e8035025a0dec20680810bea002c02c81c700da096c1a1850b054a01c4007867b011101c600985e1000200bc2ca8059038e034404080b9019e016c09580e30bea002c03e8035025a0dec036825b0686142c1528201065a008c20c840d0c4e0bd49d9939b00f20224038865f215101b60bb82610cd609b202cc0d1019e01f401a805102ee04d41304051817204b41bd8571240203ea017c0cf00b60056a27801280030054000802f1dae42440d29076802b014400a8059028e00bc7f181a51fb501660688015000201440c7803f019e01f40178edb1d62199402c805f018a00a406e805f07964df491288c30135016600a800100a23ac407f8ed1005e3b6c33280d1019e01f413c8013068a3b540f18057093a3b2c094821303ba19bc92e81250c9e026c5dc82b3107d014600a800101a2033c1eb81d500a2054c04f82e300f60be476982fb13a9014606780d107ae00bc74b81a51f1d00be0009059019e0344767801501de054c1eb83fa802b033c05480010172002402881208003033c068807d0002004c01c8261037605dc1e59225018a032403787930f51000600983fd002a0004027802f20ba428408f9088809f004c83a9055023e41f2017c1a507de075a000c0131db63b547698ecf00f63b7432b81290b1610e413b80010371005600980cf01a201f41fe80af024a016400a8edb1daa3b4c7668ecf0b16199415d83050fee1fd476588050ca20a2c15780eb1d2e0f5c0f18eb109ba3b4200ac013019e034403e812500b20ff405780b9005e01b483a9055208a013c33282bb0fea194400a933310c63f6a036c0cf01a201f409281a50b16182c821402f8026034406783fd005e02ba02cc01307fa034406780af00f6020c017d07b20924224017803300b23e5403683d70e9200547f14083802602e420e907520aa4114027812f206a078c832878d02a23f6c9cf8f8e80f73b6c20e8ed280ef0dfc0c28a910166081a035c0070cca0d92034c0b903de103409640558b6e01640c54051919e1dea020c113026100c62f08012802b4a3c32885b700d5004e18d80b90026002413081870082033401882bd021e015400a4031802609840c38041019a49ac018818302321cb40f8813300f5)) (q (ReplayFast.packedGroup 5 0x12fc0018299291603cc11c400d852e000a003c0d514120024006800f054e001a007c001137a045425f86c501e6035c150400d8002349c4de400b855600260008011001e005c4e08015001600344dc81270012337c00982650532216c0828fce8013000400b89c10012002c006812700560044007801509f613bc13d82a506b2032c21a88d3061a22541d5862705be10ba00bc01100160b5c00740158022002c327837924ba003c1868404802300044de4009800200244de4005846e0012004c00b0012004416b800a8027002c01586c3097e07da008c013021a005c00a8c8b002100561528014802f00044e0800b005618dc64989ca802b0004005800d0cf23d9c08690a919164e8c4e5843b211d004e00089c1001600ac00982a5009a044c4e586370d8603f48544013801600ac649801180022704005802b139618dc36184bf0369003e004800b800226a4000800b01aa003c32780c1004a26f427d84ef09f227040e789b9053e111c7b98f6d136e1cb425a81751375003e000800b01aa26f400789b31382333400887cd1752018473c89b0802300040bc400f8002002c06a89c1004a26f40078217021a4714010400f800205ec054800b137203544e089b3137a01d406989af17f209cc4d882c900c1002e000831d137a002c0008c931331002e00089a880131b0c0024007800226ea002c0050056003400f40058aaa00340968ffd000a1064003800901e6404c022939d01d100267fe800704fa19541bf82bb0bc21ff407487a7001608cc137400780022704333865f0cca4084814886f000d0016006812d0aaa00140008ffd2042199c4e080e9136e00247a6841f2019002e000902101b203042e182628013000405f8017278e098a002c555001a04b400285e101e90016000800d025a15544e0804d04f63ff432f86652052068c00340038002069c4dd4001802602e40008003000a002419280af001e006c13c809f0cda318400840058026001400585e101f1002e000800b014e001400a8185005a0a2403b40158002002c08380a68017004c0028003053200740bb866f06890016068800302ee00cc00080050172000c009864f0486002c01c925d0f2604b411b806a80170004002801302c2000c0bb824d014e12dc32780cf04ae090c92e800b0cca056c889910921c23bfc04988350091002e0098001000a02e4001800b02ee49740b0824d014e12dc04c9111000e012c01e400b87860002002c0030c9e10348fc91f3000a02e40968052800b000c8fb864f02ba0014902801327f600e2001c0cf01a201f400580c500be0984067800b0216034403e80350032000400980b90006) (q (ReplayFast.packedGroup 3 0xc72002c001000a00344de800f0022009414c89a513de06cc4e3401180120b42007c00300020014006830113d9003600482d10012000400682d3053200ac4de889500c200044e18003000212fc36189c106a6097c013940913cd0016002809c801700040018300800b000400580050639003600180010085002e000811a800f0dd40008369138d000e00080031362000406a82d7063a001c4de800b0bca2662005c001060e2692003c0010016270a001c0090002000c13e82ad0016099c14b895f01aa0b2c27b831303120bcc10a400380020ae406a8003063a190a001c001000e26f408a86c7001200044de800d0446) (ReplayFast.packedGroup 2 0x18001019600241688001000a002c4dc40058002001401289bd001a003c030829906fe001c008899b01da0c0c4e8860d050500460008005004a26f4006897b199a339c64989a113461b64050400f8006000416789c0801b0004012800506fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35196 : (runProg 6 (evenMask 217) (s35196,get4 s35196 0) p35196).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 58] [12] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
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
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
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
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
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
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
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
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h40 h60 h63 h64 h68 h78 h79 h80 h84 h88 h98 h103 h104 h107 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s35196 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3708,Z7344,(R u1 Z3 1)⟩,⟨(R u93 Z1083 93),(R (R Z4906 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R (R Z1866 u68 68) u98 98) u104 104),Z5621,(R (R (R Z1866 u68 68) u98 98) u104 104),(R (R (R Z1866 u68 68) u98 98) u104 104)⟩,⟨Z2754,Z6512,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z3980 u8 8) u14 14) u78 78),(R (R Z7451 u80 80) u98 98),(R u65 Z227 65)⟩,⟨(R u93 Z1293 93),(R (R (R Z5058 u14 14) u78 78) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2159,(R Z5993 u68 68),Z2159,Z2159⟩,⟨(R u49 Z2895 49),Z6694,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4222 u79 79) u103 103),(R Z7640 u88 88),(R Z506 u78 78)⟩,⟨(R u60 Z1429 60),(R (R (R Z5149 u14 14) u78 78) u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2322 109),(R Z6194 u98 98),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z6823 u68 68) u88 88),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z748,(R (R Z4628 u103 103) u107 107),Z7838,Z748⟩,⟨Z1611,(R (R Z5290 u79 79) u103 103),Z1611,Z1611⟩,⟨Z2522,Z6366,Z2522,Z2522⟩,⟨Z3489,Z7183,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3764,Z7386,(R u65 Z29 65)⟩,⟨Z1131,(R Z4926 u79 79),Z1131,Z1131⟩,⟨(R u40 Z1940 40),(R (R Z5681 u103 103) u107 107),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2778,(R Z6552 u98 98),Z2778,Z2778⟩⟩,⟨⟨Z296,Z4065,(R Z7479 u80 80),Z296⟩,⟨Z1344,(R (R Z5091 u14 14) u78 78),Z1344,Z1344⟩,⟨Z2204,(R (R Z6026 u64 64) u68 68),Z2204,Z2204⟩,⟨Z2965,(R (R Z6754 u68 68) u98 98),Z2965,Z2965⟩⟩,⟨⟨Z533,Z4342,(R Z7683 u88 88),Z533⟩,⟨(R u29 Z1473 29),(R (R (R Z5170 u14 14) u78 78) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2360 109),Z6240,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z6844 u68 68) u98 98),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4738 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5450,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2574 u98 98),(R Z6402 u88 88),(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3546,(R Z7214 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3821,(R (R Z7410 u64 64) u80 80),(R u65 Z67 65)⟩,⟨Z1160,(R Z4971 u103 103),Z1160,Z1160⟩,⟨Z2003,(R Z5741 u107 107),Z2003,Z2003⟩,⟨(R u63 Z2807 63),Z6590,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z4142 u14 14) u78 78),(R Z7508 u88 88),(R (R Z350 u79 79) u103 103)⟩,⟨Z1369,(R (R (R Z5109 u14 14) u78 78) u107 107),Z1369,Z1369⟩,⟨(R u60 Z2254 60),Z6090,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z6774 u68 68),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z571,Z4408,(R Z7732 u64 64),Z571⟩,⟨(R u93 Z1496 93),(R Z5217 u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2448,(R Z6292 u64 64),Z2448,Z2448⟩,⟨Z3331,(R (R Z6873 u64 64) u68 68),Z3331,Z3331⟩⟩,⟨⟨Z936,(R (R (R Z4764 u8 8) u14 14) u78 78),Z936,Z936⟩,⟨Z1770,(R Z5526 u107 107),Z1770,Z1770⟩,⟨(R u113 Z2612 113),Z6438,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3591,(R Z7254 u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,(R (R Z7432 u80 80) u88 88),(R u65 Z128 65)⟩,⟨(R Z1199 u88 88),Z5005,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2084 45),(R Z5962 u68 68),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u40 Z2852 40),Z6656,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4164 u14 14) u78 78),(R Z7571 u88 88),(R u65 Z446 65)⟩,⟨Z1406,(R (R Z5129 u14 14) u78 78),Z1406,Z1406⟩,⟨(R u45 Z2298 45),Z6150,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3062 60),(R (R Z6791 u68 68) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z595,(R Z4490 u107 107),(R (R Z7765 u64 64) u98 98),Z595⟩,⟨Z1553,(R Z5253 u79 79),Z1553,Z1553⟩,⟨(R u49 Z2505 49),(R Z6334 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3382,(R (R Z7070 u80 80) u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u84 Z1024 84),(R Z4822 u8 8),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u40 Z1825 40),(R Z5561 u103 103),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u84 Z2673 84),(R Z6474 u88 88),(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3637,(R Z7301 u80 80),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3719,Z7351,(R u1 Z13 1)⟩,⟨Z1099,(R (R Z4910 u14 14) u78 78),Z1099,Z1099⟩,⟨(R (R (R Z1870 u68 68) u98 98) u104 104),Z5653,(R (R (R Z1870 u68 68) u98 98) u104 104),(R (R (R Z1870 u68 68) u98 98) u104 104)⟩,⟨Z2762,Z6520,Z2762,Z2762⟩⟩,⟨⟨Z247,(R Z3995 u8 8),(R Z7456 u80 80),Z247⟩,⟨Z1316,(R (R (R Z5062 u14 14) u78 78) u79 79),Z1316,Z1316⟩,⟨Z2174,(R Z6004 u68 68),Z2174,Z2174⟩,⟨(R u113 Z2928 113),Z6704,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4246 u79 79),(R Z7653 u88 88),(R Z510 u78 78)⟩,⟨(R u84 Z1441 84),(R (R Z5153 u14 14) u78 78),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2326 109),Z6206,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3195,(R (R (R Z6828 u64 64) u68 68) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z787,Z4654,(R Z7847 u64 64),Z787⟩,⟨(R Z1629 u64 64),Z5419,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2526 49),Z6378,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3498,(R Z7189 u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3773,Z7393,(R u65 Z34 65)⟩,⟨(R Z1143 u88 88),(R (R Z4931 u79 79) u107 107),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z5717 u103 103),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2783,(R Z6560 u98 98),Z2783,Z2783⟩⟩,⟨⟨Z300,(R Z4099 u107 107),(R (R Z7485 u64 64) u80 80),Z300⟩,⟨Z1349,(R (R Z5095 u14 14) u78 78),Z1349,Z1349⟩,⟨Z2212,Z6038,Z2212,Z2212⟩,⟨Z2989,(R Z6759 u68 68),Z2989,Z2989⟩⟩,⟨⟨(R Z559 u79 79),Z4356,(R Z7688 u98 98),(R Z559 u79 79)⟩,⟨(R u93 Z1484 93),(R (R Z5176 u14 14) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),(R Z6248 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3310,(R Z6849 u68 68),Z3310,Z3310⟩⟩,⟨⟨(R Z906 u20 20),(R (R (R (R Z4751 u8 8) u14 14) u78 78) u79 79),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5464,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2578 49),(R Z6410 u98 98),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3555,(R Z7231 u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3829,(R Z7418 u80 80),(R u1 Z89 1)⟩,⟨Z1169,Z4979,Z1169,Z1169⟩,⟨(R u40 Z2035 40),(R Z5763 u103 103),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6597 u64 64),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),(R (R Z4149 u14 14) u78 78),Z7517,(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨Z1377,(R (R Z5115 u14 14) u78 78),Z1377,Z1377⟩,⟨(R u60 Z2259 60),(R Z6110 u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u63 Z3018 63),(R (R Z6778 u64 64) u68 68),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z575,Z4436,(R Z7737 u98 98),Z575⟩,⟨(R u29 Z1501 29),(R Z5226 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2467,(R Z6300 u80 80),Z2467,Z2467⟩,⟨Z3351,(R Z6879 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4775 u8 8) u79 79),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1812 u103 103) u107 107),(R Z5534 u103 103),(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨(R u113 Z2616 113),(R Z6446 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3596,Z7283,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3878,(R Z7437 u80 80),(R (R Z162 u8 8) u20 20)⟩,⟨Z1216,Z5010,Z1216,Z1216⟩,⟨(R u109 Z2115 109),(R (R Z5970 u68 68) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2862 u64 64),Z6664,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z459,(R (R Z4170 u14 14) u78 78),(R Z7588 u98 98),Z459⟩,⟨Z1410,(R (R Z5133 u14 14) u78 78),Z1410,Z1410⟩,⟨(R u45 Z2305 45),Z6162,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u60 Z3072 60),(R Z6797 u68 68),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),Z4506,(R Z7781 u64 64),(R (R Z613 u68 68) u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5260 u79 79) u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2509 113),(R Z6341 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3422,(R Z7083 u88 88),Z3422,Z3422⟩⟩,⟨⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),(R Z4836 u8 8),(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨(R u40 Z1829 40),(R Z5573 u107 107),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z2705 u61 61),(R Z6482 u88 88),(R Z2705 u61 61),(R Z2705 u61 61)⟩,⟨Z3644,(R (R Z7306 u64 64) u80 80),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,Z7363,(R u65 Z21 65)⟩,⟨Z1107,(R (R Z4914 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u45 Z1886 45),Z5658,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2769,(R Z6532 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z276,(R Z4013 u8 8),(R Z7469 u80 80),Z276⟩,⟨Z1327,(R (R (R Z5066 u14 14) u78 78) u79 79),Z1327,Z1327⟩,⟨(R Z2184 u98 98),(R Z6012 u68 68),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2946,(R Z6712 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z518,Z4318,(R Z7668 u88 88),Z518⟩,⟨(R u84 Z1447 84),(R (R (R Z5159 u14 14) u78 78) u107 107),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2331 45),Z6216,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3206,(R Z6834 u68 68),Z3206,Z3206⟩⟩,⟨⟨(R Z802 u8 8),(R Z4688 u107 107),(R Z7852 u64 64),(R Z802 u8 8)⟩,⟨Z1639,Z5434,Z1639,Z1639⟩,⟨(R u49 Z2531 49),Z6386,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3505,(R Z7193 u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3799,(R Z7398 u80 80),(R u1 Z38 1)⟩,⟨(R Z1147 u88 88),Z4953,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1975 u98 98),Z5721,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2787,(R (R Z6568 u64 64) u98 98),Z2787,Z2787⟩⟩,⟨⟨(R Z321 u8 8),(R (R (R Z4123 u14 14) u78 78) u79 79),(R Z7489 u88 88),(R Z321 u8 8)⟩,⟨Z1356,(R (R Z5100 u14 14) u78 78),Z1356,Z1356⟩,⟨Z2242,(R Z6054 u88 88),Z2242,Z2242⟩,⟨(R Z2993 u124 124),(R (R Z6764 u68 68) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R Z563 u79 79) u107 107),Z4374,(R Z7704 u64 64),(R (R Z563 u79 79) u107 107)⟩,⟨(R u93 Z1488 93),(R (R Z5183 u14 14) u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2393 45),Z6270,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3314 u127 127),(R Z6853 u68 68),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R u84 Z921 84),(R (R (R Z4756 u8 8) u14 14) u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1727,(R (R Z5482 u103 103) u107 107),Z1727,Z1727⟩,⟨(R u49 Z2588 49),Z6422,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3566,(R Z7235 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3854,(R (R Z7422 u64 64) u80 80),(R u1 Z100 1)⟩,⟨Z1186,Z4991,Z1186,Z1186⟩,⟨(R u40 Z2042 40),(R (R Z5824 u103 103) u107 107),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R (R Z2838 u103 103) u127 127),Z6634,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R (R Z4154 u14 14) u78 78),Z7535,(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1383,(R (R (R Z5119 u14 14) u78 78) u103 103),Z1383,Z1383⟩,⟨Z2283,(R Z6124 u88 88),Z2283,Z2283⟩,⟨(R (R Z3049 u107 107) u124 124),(R (R Z6782 u68 68) u80 80),(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩,⟨⟨Z579,(R Z4446 u107 107),(R Z7748 u98 98),Z579⟩,⟨(R u29 Z1507 29),(R Z5230 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6310 u80 80) u98 98),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3357,(R (R Z6945 u64 64) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u84 Z970 84),(R (R Z4782 u8 8) u79 79),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R Z1817 u103 103) u107 107),Z5542,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u60 Z2642 60),(R (R Z6454 u88 88) u98 98),(R u60 Z2642 60),(R u60 Z2642 60)⟩,⟨Z3616,(R Z7291 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3882,(R Z7442 u80 80),(R (R Z166 u8 8) u20 20)⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z5023 u107 107),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2136,(R Z5980 u68 68),Z2136,Z2136⟩,⟨Z2877,(R Z6672 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z483,(R (R Z4175 u14 14) u78 78),(R Z7617 u64 64),Z483⟩,⟨Z1414,(R (R Z5139 u14 14) u78 78),Z1414,Z1414⟩,⟨(R u109 Z2314 109),(R Z6174 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u60 Z3076 60),(R (R Z6806 u68 68) u88 88),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z618,Z4554,Z7792,Z618⟩,⟨(R u29 Z1567 29),(R Z5268 u79 79),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2513 113),(R (R Z6348 u64 64) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3462,Z7168,Z3462,Z3462⟩⟩,⟨⟨Z1042,(R Z4864 u8 8),Z1042,Z1042⟩,⟨Z1833,Z5599,Z1833,Z1833⟩,⟨(R u113 Z2719 113),(R (R Z6490 u64 64) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3675,Z7323,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,Z7381,(R u65 Z25 65)⟩,⟨Z1117,(R (R Z4919 u14 14) u78 78),Z1117,Z1117⟩,⟨Z1924,(R Z5666 u107 107),Z1924,Z1924⟩,⟨Z2774,(R Z6544 u98 98),Z2774,Z2774⟩⟩,⟨⟨Z289,(R (R Z4028 u8 8) u107 107),(R Z7474 u80 80),Z289⟩,⟨Z1335,(R (R (R Z5071 u14 14) u78 78) u79 79),Z1335,Z1335⟩,⟨(R Z2188 u98 98),(R Z6020 u68 68),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u60 Z2958 60),(R Z6750 u68 68),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z525,Z4334,(R Z7674 u88 88),Z525⟩,⟨(R u84 Z1456 84),(R (R (R Z5165 u14 14) u78 78) u103 103),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2337 45),(R Z6232 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z6839 u68 68) u98 98),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4733 u8 8) u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1655 u80 80),Z5443,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2552 113),Z6394,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3531,(R Z7200 u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3813,(R Z7406 u80 80),(R u1 Z43 1)⟩,⟨Z1153,Z4964,Z1153,Z1153⟩,⟨(R u40 Z1983 40),(R Z5728 u103 103),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u63 Z2796 63),Z6582,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z329,(R (R Z4134 u14 14) u78 78),(R Z7503 u88 88),Z329⟩,⟨Z1360,(R (R Z5105 u14 14) u78 78),Z1360,Z1360⟩,⟨(R u60 Z2248 60),Z6068,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z2998 u124 124),(R Z6768 u68 68),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z567,Z4384,Z7725,Z567⟩,⟨(R u93 Z1492 93),(R Z5211 u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2397 45),Z6282,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3319,(R Z6865 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u84 Z925 84),(R (R (R (R Z4760 u8 8) u14 14) u78 78) u103 103),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1735,(R Z5495 u107 107),Z1735,Z1735⟩,⟨(R u113 Z2602 113),Z6430,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3578,Z7245,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3864,(R (R Z7427 u80 80) u88 88),(R u1 Z104 1)⟩,⟨(R Z1195 u88 88),Z4997,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u40 (R Z2052 u8 8) 40),Z5843,(R u40 (R Z2052 u8 8) 40),(R u40 (R Z2052 u8 8) 40)⟩,⟨Z2844,Z6645,Z2844,Z2844⟩⟩,⟨⟨Z429,(R (R (R Z4159 u14 14) u78 78) u103 103),Z7559,Z429⟩,⟨Z1393,(R (R Z5123 u14 14) u78 78),Z1393,Z1393⟩,⟨(R (R Z2292 u107 107) u124 124),Z6134,(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨(R u60 Z3055 60),(R (R Z6787 u68 68) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z583,Z4462,(R Z7759 u98 98),Z583⟩,⟨(R u93 Z1530 93),(R (R Z5239 u79 79) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2491 49),(R Z6322 u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3366,Z7029,Z3366,Z3366⟩⟩,⟨⟨Z980,(R Z4815 u8 8),Z980,Z980⟩,⟨Z1821,Z5549,Z1821,Z1821⟩,⟨(R u84 Z2661 84),(R Z6466 u88 88),(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3620,(R Z7296 u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3886,(R (R Z7447 u80 80) u98 98),(R u1 Z206 1)⟩,⟨(R u93 Z1281 93),(R Z5034 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2151,(R Z5986 u68 68),Z2151,Z2151⟩,⟨(R (R Z2890 u88 88) u104 104),Z6681,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z499,(R (R Z4184 u14 14) u78 78),(R Z7632 u64 64),Z499⟩,⟨(R u60 Z1420 60),(R (R Z5143 u14 14) u78 78),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2318 109),Z6184,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6818 u68 68) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4606,(R Z7829 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1581 93),(R Z5281 u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2517 113),(R Z6356 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3470,(R Z7176 u88 88),Z3470,Z3470⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4879 u8 8) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 Z1837 40),Z5606,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2743,Z6498,Z2743,Z2743⟩,⟨Z3691,(R Z7338 u88 88),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3710,Z7346,(R u1 Z8 1)⟩,⟨Z1091,(R (R Z4907 u14 14) u78 78),Z1091,Z1091⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),Z5623,(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨Z2755,Z6514,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z3984 u8 8) u79 79),(R (R (R Z7452 u64 64) u80 80) u98 98),(R u65 Z232 65)⟩,⟨Z1304,(R (R (R Z5059 u14 14) u78 78) u79 79),Z1304,Z1304⟩,⟨Z2160,(R Z5994 u68 68),Z2160,Z2160⟩,⟨(R Z2916 u61 61),Z6696,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4224 u79 79) u103 103),(R Z7641 u88 88),(R Z507 u78 78)⟩,⟨(R u60 Z1432 60),(R (R Z5150 u14 14) u78 78),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2323 109),(R Z6196 u98 98),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z6824 u68 68) u88 88),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z750,(R Z4630 u103 103),Z7844,Z750⟩,⟨Z1620,(R (R Z5292 u79 79) u107 107),Z1620,Z1620⟩,⟨(R u49 Z2523 49),Z6368,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3491,Z7184,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3767,(R Z7387 u64 64),(R u65 Z30 65)⟩,⟨Z1140,(R Z4928 u79 79),Z1140,Z1140⟩,⟨Z1943,(R Z5682 u103 103),Z1943,Z1943⟩,⟨Z2780,(R Z6554 u98 98),Z2780,Z2780⟩⟩,⟨⟨(R Z297 u78 78),Z4070,(R Z7481 u80 80),(R Z297 u78 78)⟩,⟨Z1345,(R (R Z5092 u14 14) u78 78),Z1345,Z1345⟩,⟨Z2209,(R (R Z6028 u64 64) u68 68),Z2209,Z2209⟩,⟨Z2978,(R Z6755 u68 68),Z2978,Z2978⟩⟩,⟨⟨Z536,(R Z4346 u107 107),(R (R Z7684 u64 64) u88 88),Z536⟩,⟨(R u29 Z1475 29),(R (R (R Z5172 u14 14) u78 78) u107 107),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2361 109),Z6242,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3304,(R (R Z6845 u68 68) u98 98),Z3304,Z3304⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4739 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5456 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,(R Z6404 u88 88),Z2575,Z2575⟩,⟨Z3547,(R Z7227 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R (R Z7411 u80 80) u88 88),(R u65 Z69 65)⟩,⟨Z1161,Z4972,Z1161,Z1161⟩,⟨(R u40 Z2031 40),Z5743,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2810,Z6592,Z2810,Z2810⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z4146 u14 14) u78 78),(R Z7509 u88 88),(R (R Z351 u79 79) u103 103)⟩,⟨Z1370,(R (R Z5110 u14 14) u78 78),Z1370,Z1370⟩,⟨Z2255,Z6094,Z2255,Z2255⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z6775 u68 68),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z572,Z4414,(R Z7734 u98 98),Z572⟩,⟨(R u93 Z1497 93),(R Z5218 u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u40 Z2450 40),(R Z6294 u80 80),(R u40 Z2450 40),(R u40 Z2450 40)⟩,⟨Z3333,(R Z6874 u68 68),Z3333,Z3333⟩⟩,⟨⟨Z954,(R (R (R Z4766 u8 8) u14 14) u78 78),Z954,Z954⟩,⟨Z1782,Z5527,Z1782,Z1782⟩,⟨(R u113 Z2613 113),Z6440,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3593,(R Z7255 u98 98),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,(R (R (R Z7433 u64 64) u80 80) u88 88),(R u65 Z129 65)⟩,⟨Z1203,(R Z5006 u107 107),Z1203,Z1203⟩,⟨(R u45 Z2090 45),(R Z5964 u68 68),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2853,Z6658,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4166 u14 14) u78 78) u107 107),(R Z7574 u88 88),(R u65 Z447 65)⟩,⟨Z1407,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1407,Z1407⟩,⟨(R u45 Z2299 45),Z6154,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3066 60),(R (R (R Z6792 u64 64) u68 68) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z601,(R Z4492 u107 107),(R (R Z7767 u64 64) u98 98),Z601⟩,⟨(R u29 Z1554 29),(R Z5254 u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),(R Z6336 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3385,(R Z7078 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u84 Z1030 84),(R Z4824 u8 8),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1826,(R Z5562 u103 103),Z1826,Z1826⟩,⟨(R Z2675 u124 124),(R Z6476 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3639,(R Z7302 u80 80),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3722,(R Z7353 u98 98),(R u1 Z18 1)⟩,⟨Z1101,(R (R Z4911 u14 14) u78 78),Z1101,Z1101⟩,⟨Z1871,Z5654,Z1871,Z1871⟩,⟨Z2763,Z6525,Z2763,Z2763⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z3999 u8 8),(R Z7457 u80 80),(R (R Z268 u8 8) u14 14)⟩,⟨Z1321,(R (R (R Z5063 u14 14) u78 78) u79 79),Z1321,Z1321⟩,⟨Z2175,(R Z6006 u68 68),Z2175,Z2175⟩,⟨(R u113 Z2934 113),(R Z6706 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4248 u79 79),(R Z7656 u88 88),(R Z511 u78 78)⟩,⟨Z1442,(R (R Z5155 u14 14) u78 78),Z1442,Z1442⟩,⟨(R u109 Z2328 109),Z6210,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3197,(R (R Z6829 u68 68) u98 98),Z3197,Z3197⟩⟩,⟨⟨Z796,Z4666,(R Z7848 u64 64),Z796⟩,⟨(R Z1630 u64 64),Z5426,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u49 Z2528 49),Z6380,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3500,(R (R Z7190 u80 80) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3774,(R Z7394 u64 64),Z35⟩,⟨(R Z1144 u88 88),(R Z4932 u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z1972 u98 98) u104 104),Z5718,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2784,(R Z6562 u98 98),Z2784,Z2784⟩⟩,⟨⟨Z314,(R Z4100 u107 107),(R Z7486 u80 80),Z314⟩,⟨Z1353,(R (R (R Z5096 u14 14) u78 78) u107 107),Z1353,Z1353⟩,⟨Z2213,(R Z6042 u80 80),Z2213,Z2213⟩,⟨Z2990,(R Z6760 u68 68),Z2990,Z2990⟩⟩,⟨⟨(R (R Z560 u79 79) u107 107),Z4362,(R Z7693 u98 98),(R (R Z560 u79 79) u107 107)⟩,⟨(R u93 Z1485 93),(R (R (R Z5178 u14 14) u78 78) u107 107),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2384 45),(R Z6254 u98 98),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z6850 u68 68),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R Z907 u20 20),(R (R (R Z4753 u8 8) u14 14) u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5469,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2579 49),(R Z6412 u98 98),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3559,(R Z7232 u88 88),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3830,(R Z7419 u80 80),(R u1 Z90 1)⟩,⟨Z1170,Z4980,Z1170,Z1170⟩,⟨(R u40 Z2036 40),(R Z5764 u103 103),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R Z2835 u127 127),(R Z6598 u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),(R (R Z4150 u14 14) u78 78),Z7520,(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1378,(R (R Z5116 u14 14) u78 78),Z1378,Z1378⟩,⟨(R u60 Z2261 60),Z6114,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R Z6779 u68 68) u80 80),(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z576,(R Z4438 u103 103),(R Z7738 u98 98),Z576⟩,⟨(R u29 Z1502 29),(R (R Z5227 u79 79) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2473,(R (R Z6302 u80 80) u88 88),Z2473,Z2473⟩,⟨Z3352,(R (R Z6880 u64 64) u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u84 Z967 84),(R (R (R Z4776 u8 8) u79 79) u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R Z1813 u103 103) u107 107),Z5535,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u113 Z2617 113),(R Z6448 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3613,Z7285,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3879,(R Z7439 u80 80),(R Z163 u8 8)⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z5013 u103 103),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u109 Z2116 109),(R Z5974 u68 68),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2867,Z6666,Z2867,Z2867⟩⟩,⟨⟨Z474,(R (R Z4171 u14 14) u78 78),(R Z7593 u98 98),Z474⟩,⟨Z1411,(R (R Z5134 u14 14) u78 78),Z1411,Z1411⟩,⟨(R u45 Z2306 45),(R Z6166 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z6802 u68 68),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z615 u68 68),(R Z4522 u103 103),Z7785,(R Z615 u68 68)⟩,⟨(R u29 Z1564 29),(R Z5261 u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2510 113),(R Z6342 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3424,(R Z7127 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u84 (R Z1039 u68 68) 84),(R Z4840 u8 8),(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨(R u40 Z1830 40),Z5587,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2708 113),(R Z6484 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3645,(R Z7308 u88 88),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,Z7368,(R u65 Z22 65)⟩,⟨Z1108,(R (R (R Z4915 u14 14) u78 78) u107 107),Z1108,Z1108⟩,⟨(R u109 Z1905 109),Z5659,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2771,(R Z6534 u98 98),Z2771,Z2771⟩⟩,⟨⟨Z277,(R Z4016 u8 8),(R Z7470 u80 80),Z277⟩,⟨Z1329,(R (R (R (R Z5067 u14 14) u78 78) u79 79) u107 107),Z1329,Z1329⟩,⟨Z2185,(R Z6014 u68 68),Z2185,Z2185⟩,⟨(R u60 Z2949 60),(R Z6743 u68 68),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z519,Z4322,(R Z7671 u88 88),Z519⟩,⟨(R u84 Z1450 84),(R (R Z5160 u14 14) u78 78),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2332 45),Z6218,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3207,(R Z6835 u68 68),Z3207,Z3207⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z4702,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨Z1645,Z5438,Z1645,Z1645⟩,⟨(R u49 Z2532 49),Z6388,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3506,(R Z7195 u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3800,(R (R Z7399 u80 80) u88 88),(R u1 Z39 1)⟩,⟨Z1148,Z4955,Z1148,Z1148⟩,⟨(R (R Z1976 u98 98) u104 104),(R Z5725 u103 103),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R u63 Z2789 63),Z6576,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R Z323 u8 8),(R (R (R Z4124 u14 14) u78 78) u79 79),Z7499,(R Z323 u8 8)⟩,⟨Z1357,(R (R Z5102 u14 14) u78 78),Z1357,Z1357⟩,⟨Z2243,Z6058,Z2243,Z2243⟩,⟨(R Z2994 u124 124),(R Z6765 u68 68),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z564 u79 79) u107 107),Z4375,Z7714,(R (R Z564 u79 79) u107 107)⟩,⟨(R u93 Z1489 93),(R (R Z5185 u14 14) u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6274,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z6854 u68 68),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u84 Z922 84),(R (R (R Z4757 u8 8) u14 14) u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1729,(R Z5484 u103 103),Z1729,Z1729⟩,⟨(R u49 Z2589 49),Z6424,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3572,(R (R Z7237 u64 64) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3858,(R (R Z7423 u80 80) u88 88),(R u1 Z101 1)⟩,⟨Z1190,Z4993,Z1190,Z1190⟩,⟨(R u40 Z2044 40),(R (R Z5826 u103 103) u107 107),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6636,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z406,(R (R Z4155 u14 14) u78 78),Z7537,Z406⟩,⟨Z1384,(R (R Z5120 u14 14) u78 78),Z1384,Z1384⟩,⟨Z2286,Z6126,Z2286,Z2286⟩,⟨(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z6783 u68 68) u80 80) u98 98),(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z580,(R Z4448 u107 107),(R Z7754 u98 98),Z580⟩,⟨(R u29 Z1509 29),(R Z5231 u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6312 u80 80) u98 98),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3359,Z6948,Z3359,Z3359⟩⟩,⟨⟨(R u84 Z971 84),(R Z4801 u8 8),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1818,(R Z5543 u103 103),Z1818,Z1818⟩,⟨(R u60 Z2645 60),(R (R Z6456 u88 88) u98 98),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3617,(R Z7293 u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3883,(R (R Z7443 u64 64) u80 80),(R (R Z167 u8 8) u20 20)⟩,⟨Z1254,(R Z5029 u103 103),Z1254,Z1254⟩,⟨Z2144,(R (R Z5981 u68 68) u88 88),Z2144,Z2144⟩,⟨(R Z2887 u104 104),Z6674,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z488,(R (R Z4176 u14 14) u78 78),Z7625,Z488⟩,⟨Z1416,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1416,Z1416⟩,⟨(R u109 Z2315 109),Z6178,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z6808 u68 68) u98 98),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4556,(R Z7796 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5269 u79 79) u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2514 113),Z6350,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3463,(R Z7169 u64 64),Z3463,Z3463⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4868 u8 8) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1834,(R Z5600 u103 103),Z1834,Z1834⟩,⟨Z2731,(R (R Z6492 u64 64) u88 88),Z2731,Z2731⟩,⟨Z3684,(R Z7331 u64 64),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,(R Z7382 u64 64),(R u65 Z26 65)⟩,⟨Z1119,(R Z4922 u79 79),Z1119,Z1119⟩,⟨(R u40 Z1925 40),Z5668,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2775,(R Z6546 u98 98),Z2775,Z2775⟩⟩,⟨⟨Z292,(R (R Z4050 u14 14) u78 78),(R Z7475 u80 80),Z292⟩,⟨Z1336,(R (R Z5088 u14 14) u78 78),Z1336,Z1336⟩,⟨Z2197,(R Z6021 u68 68),Z2197,Z2197⟩,⟨(R u60 Z2959 60),(R Z6751 u68 68),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z528,Z4336,(R (R Z7677 u64 64) u88 88),Z528⟩,⟨(R Z1462 u124 124),(R (R (R (R Z5166 u14 14) u78 78) u103 103) u107 107),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2356 109),(R Z6234 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z6841 u68 68) u98 98),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4734 u8 8) u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5445,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),Z6396,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3536,(R (R Z7201 u64 64) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3816,(R Z7407 u80 80),(R u1 Z44 1)⟩,⟨Z1154,Z4968,Z1154,Z1154⟩,⟨(R u40 Z1984 40),(R Z5732 u107 107),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2797,Z6584,Z2797,Z2797⟩⟩,⟨⟨Z332,(R (R Z4136 u14 14) u78 78),(R Z7505 u88 88),Z332⟩,⟨Z1362,(R (R Z5106 u14 14) u78 78),Z1362,Z1362⟩,⟨Z2249,Z6078,Z2249,Z2249⟩,⟨Z2999,(R (R Z6769 u68 68) u98 98),Z2999,Z2999⟩⟩,⟨⟨Z568,(R Z4392 u103 103),Z7728,Z568⟩,⟨(R u93 Z1493 93),(R Z5213 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6284,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3320,(R Z6867 u68 68),Z3320,Z3320⟩⟩,⟨⟨Z926,(R (R (R Z4761 u8 8) u14 14) u78 78),Z926,Z926⟩,⟨Z1736,Z5516,Z1736,Z1736⟩,⟨(R u113 Z2603 113),Z6432,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3579,Z7246,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,(R (R Z7428 u80 80) u88 88),(R u65 Z125 65)⟩,⟨(R Z1196 u88 88),Z5000,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u40 (R Z2053 u8 8) 40),Z5848,(R u40 (R Z2053 u8 8) 40),(R u40 (R Z2053 u8 8) 40)⟩,⟨(R u40 Z2846 40),(R Z6650 u64 64),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4160 u14 14) u78 78) u103 103),Z7561,(R u65 Z434 65)⟩,⟨Z1394,(R (R Z5125 u14 14) u78 78),Z1394,Z1394⟩,⟨(R (R Z2293 u107 107) u124 124),Z6142,(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,⟨(R u60 Z3056 60),(R (R Z6788 u68 68) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z584,Z4474,(R Z7761 u98 98),Z584⟩,⟨(R u93 Z1531 93),(R Z5242 u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2492 49),(R Z6326 u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3368,(R Z7030 u64 64),Z3368,Z3368⟩⟩,⟨⟨Z988,(R Z4817 u8 8),Z988,Z988⟩,⟨Z1822,Z5555,Z1822,Z1822⟩,⟨(R u84 Z2664 84),(R Z6468 u88 88),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3632,(R (R Z7297 u80 80) u98 98),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z218,(R Z3976 u8 8),(R (R Z7448 u80 80) u98 98),Z218⟩,⟨(R u93 Z1286 93),Z5040,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,(R Z5988 u68 68),Z2156,Z2156⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6688 u64 64),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z500,(R Z4196 u79 79),(R Z7636 u88 88),Z500⟩,⟨(R u60 Z1423 60),(R (R Z5144 u14 14) u78 78),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2319 109),(R Z6186 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z6819 u68 68) u88 88) u98 98),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z729,Z4608,(R Z7832 u64 64),Z729⟩,⟨(R u93 Z1590 93),(R (R (R Z5286 u79 79) u103 103) u107 107),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2518 113),Z6358,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3471,Z7177,Z3471,Z3471⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4881 u8 8) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1838,Z5618,Z1838,Z1838⟩,⟨Z2748,Z6500,Z2748,Z2748⟩,⟨Z3694,(R Z7339 u88 88),Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3716,Z7348,(R u1 Z11 1)⟩,⟨Z1095,(R (R Z4908 u14 14) u78 78),Z1095,Z1095⟩,⟨(R (R Z1868 u68 68) u98 98),(R Z5627 u103 103),(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨Z2756,Z6516,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z233 65),(R Z3991 u8 8),(R Z7454 u80 80),(R u65 Z233 65)⟩,⟨Z1307,(R (R (R Z5060 u14 14) u78 78) u79 79),Z1307,Z1307⟩,⟨Z2165,(R Z5996 u68 68),Z2165,Z2165⟩,⟨(R u113 Z2921 113),(R Z6698 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4232 u79 79) u107 107),(R (R Z7643 u88 88) u98 98),(R Z508 u78 78)⟩,⟨(R Z1434 u20 20),(R (R (R Z5151 u14 14) u78 78) u107 107),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2324 109),Z6198,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z6825 u68 68) u88 88),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z783,(R Z4636 u103 103),(R Z7845 u64 64),Z783⟩,⟨Z1623,(R Z5296 u79 79),Z1623,Z1623⟩,⟨(R u49 Z2524 49),Z6374,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3495,Z7185,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3769,Z7390,(R u65 Z31 65)⟩,⟨Z1141,(R (R Z4929 u79 79) u103 103),Z1141,Z1141⟩,⟨Z1949,(R Z5693 u107 107),Z1949,Z1949⟩,⟨Z2781,(R Z6556 u98 98),Z2781,Z2781⟩⟩,⟨⟨(R Z298 u78 78),(R Z4090 u103 103),(R (R Z7482 u64 64) u80 80),(R Z298 u78 78)⟩,⟨Z1347,(R (R Z5093 u14 14) u78 78),Z1347,Z1347⟩,⟨Z2210,Z6030,Z2210,Z2210⟩,⟨Z2979,(R Z6757 u68 68),Z2979,Z2979⟩⟩,⟨⟨Z541,Z4350,(R Z7685 u88 88),Z541⟩,⟨(R u29 Z1477 29),(R (R Z5173 u14 14) u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2363 109),Z6244,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3305,(R (R Z6846 u68 68) u98 98),Z3305,Z3305⟩⟩,⟨⟨Z883,(R Z4740 u8 8),Z883,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5458 u107 107),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2576 49),Z6406,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3550,(R (R Z7228 u88 88) u98 98),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3825,(R (R Z7413 u80 80) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z1165,(R Z4973 u107 107),Z1165,Z1165⟩,⟨(R u40 Z2032 40),Z5757,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2817,Z6594,Z2817,Z2817⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4147 u14 14) u78 78),(R Z7510 u88 88),(R (R Z352 u79 79) u103 103)⟩,⟨Z1374,(R (R Z5111 u14 14) u78 78),Z1374,Z1374⟩,⟨(R u60 Z2256 60),Z6102,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z6776 u68 68),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z573,Z4422,(R Z7735 u98 98),Z573⟩,⟨(R u93 Z1499 93),(R Z5223 u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u40 Z2453 40),(R Z6296 u80 80),(R u40 Z2453 40),(R u40 Z2453 40)⟩,⟨Z3335,(R Z6876 u68 68),Z3335,Z3335⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4770 u8 8) u79 79),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1788,Z5528,Z1788,Z1788⟩,⟨(R u113 Z2614 113),Z6442,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3594,Z7263,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3876,(R (R Z7434 u80 80) u98 98),(R u65 Z130 65)⟩,⟨Z1205,Z5007,Z1205,Z1205⟩,⟨(R u45 Z2095 45),(R Z5966 u68 68),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u40 Z2856 40),Z6660,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4167 u14 14) u78 78) u107 107),(R Z7576 u88 88),(R u65 Z452 65)⟩,⟨Z1408,(R (R Z5131 u14 14) u78 78),Z1408,Z1408⟩,⟨(R u45 Z2301 45),Z6156,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u60 Z3067 60),(R (R Z6794 u68 68) u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z607,Z4494,Z7776,Z607⟩,⟨(R u29 Z1555 29),(R Z5256 u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),(R Z6338 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3410,(R Z7080 u80 80),Z3410,Z3410⟩⟩,⟨⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R Z4830 u8 8) u103 103),(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨Z1827,Z5568,Z1827,Z1827⟩,⟨Z2681,(R Z6478 u88 88),Z2681,Z2681⟩,⟨Z3641,(R Z7303 u80 80),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R Z7360 u98 98),(R u65 Z19 65)⟩,⟨Z1102,(R (R Z4912 u14 14) u78 78),Z1102,Z1102⟩,⟨(R u45 Z1873 45),Z5656,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2764,Z6528,Z2764,Z2764⟩⟩,⟨⟨(R Z270 u8 8),(R Z4003 u8 8),(R Z7459 u80 80),(R Z270 u8 8)⟩,⟨Z1322,(R (R (R Z5064 u14 14) u78 78) u79 79),Z1322,Z1322⟩,⟨Z2178,(R Z6008 u68 68),Z2178,Z2178⟩,⟨(R u113 Z2939 113),(R Z6708 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z512,Z4314,(R Z7658 u88 88),Z512⟩,⟨(R u84 Z1444 84),(R (R (R Z5157 u14 14) u78 78) u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2329,Z6212,Z2329,Z2329⟩,⟨Z3198,(R Z6830 u68 68),Z3198,Z3198⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R Z4679 u107 107),Z7849,(R (R Z798 u8 8) u14 14)⟩,⟨(R Z1631 u64 64),Z5427,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u49 Z2529 49),Z6382,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3501,(R Z7191 u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3793,Z7395,(R u1 Z36 1)⟩,⟨(R Z1145 u88 88),(R Z4935 u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z1973 u98 98) u104 104),(R Z5719 u107 107),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2785,(R Z6564 u98 98),Z2785,Z2785⟩⟩,⟨⟨Z316,Z4114,(R (R Z7487 u64 64) u80 80),Z316⟩,⟨Z1354,(R (R Z5097 u14 14) u78 78),Z1354,Z1354⟩,⟨Z2214,Z6046,Z2214,Z2214⟩,⟨Z2991,(R Z6761 u68 68),Z2991,Z2991⟩⟩,⟨⟨(R (R Z561 u79 79) u107 107),Z4364,(R Z7694 u98 98),(R (R Z561 u79 79) u107 107)⟩,⟨(R u93 Z1486 93),(R (R (R Z5179 u14 14) u78 78) u107 107),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6256 u98 98),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z6851 u68 68),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨Z908,(R (R (R Z4754 u8 8) u14 14) u78 78),Z908,Z908⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5471,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2586 49),Z6414,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3563,(R Z7233 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3835,(R Z7420 u80 80),(R u1 Z91 1)⟩,⟨Z1172,Z4981,Z1172,Z1172⟩,⟨(R u40 Z2038 40),(R Z5766 u103 103),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R Z2836 u103 103),(R Z6600 u64 64),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4151 u14 14) u78 78),(R Z7522 u98 98),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1380,(R (R Z5117 u14 14) u78 78),Z1380,Z1380⟩,⟨Z2279,Z6118,Z2279,Z2279⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z6780 u68 68) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z577,Z4442,(R Z7739 u98 98),Z577⟩,⟨(R u29 Z1504 29),(R Z5228 u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6304 u80 80) u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3353,Z6930,Z3353,Z3353⟩⟩,⟨⟨(R u84 Z968 84),(R (R Z4777 u8 8) u79 79),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1814 u103 103),(R Z5536 u107 107),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2628,(R Z6450 u88 88),Z2628,Z2628⟩,⟨Z3614,(R Z7286 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3880,(R Z7440 u80 80),(R (R Z164 u8 8) u20 20)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z5015 u107 107),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u109 Z2128 109),(R Z5976 u68 68),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2868,Z6668,Z2868,Z2868⟩⟩,⟨⟨Z475,(R (R Z4172 u14 14) u78 78),(R Z7604 u64 64),Z475⟩,⟨Z1412,(R (R Z5136 u14 14) u78 78),Z1412,Z1412⟩,⟨(R (R u45 Z2312 45) u61 61),Z6170,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6804 u68 68),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R Z4532 u107 107),Z7789,(R (R Z616 u68 68) u80 80)⟩,⟨(R u29 Z1565 29),(R Z5264 u79 79),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2511 113),(R Z6344 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3427,Z7154,Z3427,Z3427⟩⟩,⟨⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R Z4851 u8 8) u103 103),(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨(R u40 Z1831 40),Z5589,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2713 113),(R Z6486 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3649,Z7318,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3741,(R Z7369 u64 64),(R u65 Z23 65)⟩,⟨Z1111,(R (R Z4916 u14 14) u78 78),Z1111,Z1111⟩,⟨(R u109 Z1906 109),Z5661,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2772,(R Z6536 u98 98),Z2772,Z2772⟩⟩,⟨⟨Z285,(R (R Z4020 u8 8) u103 103),(R Z7472 u80 80),Z285⟩,⟨Z1330,(R (R (R Z5068 u14 14) u78 78) u79 79),Z1330,Z1330⟩,⟨(R Z2186 u98 98),(R Z6016 u68 68),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2956,(R Z6748 u68 68),Z2956,Z2956⟩⟩,⟨⟨Z522,Z4330,(R (R Z7672 u64 64) u88 88),Z522⟩,⟨Z1451,(R (R Z5161 u14 14) u78 78),Z1451,Z1451⟩,⟨(R u45 Z2334 45),Z6228,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3208,(R Z6836 u68 68),Z3208,Z3208⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4714,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5439,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2549 113),Z6390,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3527,(R Z7197 u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3803,(R (R Z7401 u80 80) u98 98),(R u1 Z41 1)⟩,⟨Z1149,(R Z4960 u107 107),Z1149,Z1149⟩,⟨(R u40 Z1978 40),(R (R Z5726 u103 103) u107 107),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z2792 63),Z6578,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R Z324 u8 8),(R (R Z4130 u14 14) u78 78),(R Z7501 u88 88),(R Z324 u8 8)⟩,⟨Z1358,(R (R Z5103 u14 14) u78 78),Z1358,Z1358⟩,⟨(R u60 Z2245 60),(R Z6062 u98 98),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z2995 u124 124),(R Z6766 u68 68),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z565,Z4376,Z7720,Z565⟩,⟨(R u93 Z1490 93),(R (R Z5188 u14 14) u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2395 45),Z6276,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3316 u124 124),(R (R Z6855 u64 64) u68 68),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u84 Z923 84),(R (R (R Z4758 u8 8) u14 14) u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1733,Z5489,Z1733,Z1733⟩,⟨(R u49 Z2590 49),Z6426,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3574,Z7241,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3860,(R (R (R Z7424 u80 80) u88 88) u98 98),(R u1 Z102 1)⟩,⟨Z1191,(R Z4994 u103 103),Z1191,Z1191⟩,⟨(R u40 Z2047 40),(R Z5830 u103 103),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2840,Z6638,Z2840,Z2840⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4156 u14 14) u78 78),Z7553,(R u1 Z408 1)⟩,⟨Z1385,(R (R (R Z5121 u14 14) u78 78) u107 107),Z1385,Z1385⟩,⟨(R (R Z2289 u107 107) u124 124),(R Z6130 u98 98),(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,⟨(R (R Z3051 u107 107) u127 127),(R (R Z6784 u68 68) u80 80),(R (R Z3051 u107 107) u127 127),(R (R Z3051 u107 107) u127 127)⟩⟩,⟨⟨Z581,Z4450,(R Z7757 u98 98),Z581⟩,⟨(R u93 Z1527 93),(R Z5233 u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6314 u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3361,(R Z6971 u88 88),Z3361,Z3361⟩⟩,⟨⟨(R u84 Z972 84),(R Z4804 u8 8),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u40 Z1819 40),Z5546,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2651 u20 20),(R Z6458 u88 88),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3618,(R Z7294 u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z194,Z3884,(R (R Z7444 u80 80) u98 98),Z194⟩,⟨(R u29 Z1255 29),(R (R Z5030 u103 103) u107 107),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2145,(R (R Z5982 u68 68) u88 88),Z2145,Z2145⟩,⟨(R Z2888 u88 88),Z6676,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z489,(R (R Z4182 u14 14) u78 78),Z7630,Z489⟩,⟨(R u60 Z1417 60),(R (R Z5141 u14 14) u78 78),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2316 109),Z6180,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6809 u68 68),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4558 u103 103),Z7825,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5271 u79 79) u107 107),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2515 113),Z6352,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3465,(R Z7172 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u29 Z1050 29),(R Z4872 u8 8),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u40 Z1835 40),Z5601,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2734,(R Z6494 u98 98),Z2734,Z2734⟩,⟨Z3689,(R Z7336 u88 88),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,Z7383,(R u65 Z27 65)⟩,⟨Z1120,(R Z4923 u79 79),Z1120,Z1120⟩,⟨(R u40 Z1936 40),Z5670,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2776,(R Z6548 u98 98),Z2776,Z2776⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4051 u14 14) u78 78),(R Z7477 u80 80),(R Z294 u78 78)⟩,⟨Z1342,(R (R Z5089 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2198,(R Z6022 u68 68),Z2198,Z2198⟩,⟨(R u60 Z2961 60),(R (R Z6752 u68 68) u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z530,(R Z4338 u103 103),(R Z7678 u88 88),Z530⟩,⟨(R u29 Z1468 29),(R (R (R Z5167 u14 14) u78 78) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2357 109),(R Z6236 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z6842 u68 68) u98 98),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4736 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5448 u107 107),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),(R Z6398 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3540,(R Z7203 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3817,(R Z7408 u80 80),(R u1 Z45 1)⟩,⟨Z1155,Z4969,Z1155,Z1155⟩,⟨(R u40 Z1987 40),Z5736,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨(R u63 Z2801 63),Z6586,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z4138 u14 14) u78 78),(R Z7506 u88 88),(R Z347 u79 79)⟩,⟨Z1363,(R (R (R Z5107 u14 14) u78 78) u103 103),Z1363,Z1363⟩,⟨(R u60 Z2250 60),Z6082,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6770 u68 68),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z569,Z4402,Z7730,Z569⟩,⟨(R u93 Z1494 93),(R Z5215 u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2435,Z6286,Z2435,Z2435⟩,⟨Z3325,(R Z6869 u68 68),Z3325,Z3325⟩⟩,⟨⟨Z927,(R (R (R (R Z4762 u8 8) u14 14) u78 78) u107 107),Z927,Z927⟩,⟨Z1737,Z5522,Z1737,Z1737⟩,⟨(R u113 Z2604 113),Z6434,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3585,(R Z7248 u98 98),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R (R Z7429 u80 80) u88 88),(R u65 Z126 65)⟩,⟨(R Z1197 u88 88),Z5003,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u40 (R Z2055 u8 8) 40),(R Z5954 u68 68),(R u40 (R Z2055 u8 8) 40),(R u40 (R Z2055 u8 8) 40)⟩,⟨Z2847,(R Z6652 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4162 u14 14) u78 78),(R Z7563 u64 64),(R u65 Z440 65)⟩,⟨Z1395,(R (R Z5127 u14 14) u78 78),Z1395,Z1395⟩,⟨(R Z2294 u124 124),Z6146,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u60 Z3060 60),(R (R Z6789 u68 68) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z585,Z4476,(R (R Z7762 u64 64) u98 98),Z585⟩,⟨(R u93 Z1533 93),(R Z5248 u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2494 49),(R Z6328 u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3370,Z7066,Z3370,Z3370⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z4818 u8 8) u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u40 Z1823 40),(R Z5559 u103 103),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u84 Z2667 84),(R Z6470 u88 88),(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3633,(R Z7298 u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z3978 u8 8) u14 14) u78 78),(R (R Z7449 u80 80) u98 98),(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),(R Z5042 u107 107),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2157,(R (R Z5990 u68 68) u98 98),Z2157,Z2157⟩,⟨(R (R Z2892 u88 88) u104 104),Z6690,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z501,(R Z4202 u79 79),(R Z7638 u88 88),Z501⟩,⟨Z1425,(R (R Z5146 u14 14) u78 78),Z1425,Z1425⟩,⟨(R u109 Z2320 109),(R Z6188 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3158,(R (R Z6820 u68 68) u88 88),Z3158,Z3158⟩⟩,⟨⟨Z746,Z4614,Z7833,Z746⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5287 u79 79) u103 103),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u113 Z2519 113),(R Z6362 u98 98),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3473,Z7179,Z3473,Z3473⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4887 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1852,(R Z5619 u107 107),Z1852,Z1852⟩,⟨Z2749,Z6506,Z2749,Z2749⟩,⟨Z3696,(R Z7341 u88 88),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3718,Z7349,(R u1 Z12 1)⟩,⟨Z1096,(R (R Z4909 u14 14) u78 78),Z1096,Z1096⟩,⟨(R (R Z1869 u68 68) u104 104),Z5648,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2757,Z6518,Z2757,Z2757⟩⟩,⟨⟨Z244,(R Z3994 u8 8),(R Z7455 u80 80),Z244⟩,⟨Z1309,(R (R (R Z5061 u14 14) u78 78) u79 79),Z1309,Z1309⟩,⟨Z2166,(R Z6002 u68 68),Z2166,Z2166⟩,⟨(R u113 Z2927 113),(R Z6700 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z509,(R Z4234 u79 79),(R (R Z7648 u88 88) u98 98),Z509⟩,⟨Z1440,(R (R Z5152 u14 14) u78 78),Z1440,Z1440⟩,⟨(R u109 Z2325 109),Z6200,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3183 u61 61),(R (R Z6827 u68 68) u88 88),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z784,(R Z4644 u103 103),Z7846,Z784⟩,⟨(R Z1628 u64 64),(R (R Z5299 u79 79) u107 107),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2525 49),Z6376,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3496,(R Z7188 u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3771,(R Z7391 u64 64),(R u65 Z32 65)⟩,⟨(R Z1142 u88 88),(R Z4930 u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1960,(R Z5694 u107 107),Z1960,Z1960⟩,⟨Z2782,(R Z6558 u98 98),Z2782,Z2782⟩⟩,⟨⟨(R Z299 u78 78),(R Z4092 u103 103),(R Z7484 u80 80),(R Z299 u78 78)⟩,⟨Z1348,(R (R (R Z5094 u14 14) u78 78) u103 103),Z1348,Z1348⟩,⟨Z2211,Z6034,Z2211,Z2211⟩,⟨Z2982,(R Z6758 u68 68),Z2982,Z2982⟩⟩,⟨⟨Z546,Z4354,(R (R Z7686 u64 64) u88 88),Z546⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5174 u14 14) u78 78),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2382,(R Z6246 u88 88),Z2382,Z2382⟩,⟨Z3306,(R (R (R Z6847 u64 64) u68 68) u98 98),Z3306,Z3306⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4743 u8 8) u103 103),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5460,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),Z6408,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3551,(R Z7229 u88 88),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z88,Z3826,(R Z7414 u80 80),Z88⟩,⟨Z1167,Z4977,Z1167,Z1167⟩,⟨(R u40 Z2033 40),(R Z5761 u103 103),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2820,Z6596,Z2820,Z2820⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),(R (R Z4148 u14 14) u78 78),(R (R Z7511 u64 64) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1375,(R (R Z5113 u14 14) u78 78),Z1375,Z1375⟩,⟨(R u60 Z2258 60),Z6106,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3009 60),(R Z6777 u68 68),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z574,Z4434,(R Z7736 u98 98),Z574⟩,⟨Z1500,(R Z5224 u79 79),Z1500,Z1500⟩,⟨(R Z2458 u64 64),(R Z6298 u80 80),(R Z2458 u64 64),(R Z2458 u64 64)⟩,⟨Z3339,(R (R Z6877 u64 64) u68 68),Z3339,Z3339⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4773 u8 8) u79 79),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1789,Z5533,Z1789,Z1789⟩,⟨(R u113 Z2615 113),Z6444,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3595,Z7278,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3877,(R Z7435 u80 80),(R Z139 u68 68)⟩,⟨Z1210,Z5008,Z1210,Z1210⟩,⟨(R u45 Z2096 45),(R Z5968 u68 68),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u40 Z2859 40),Z6662,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨Z455,(R (R (R Z4168 u14 14) u78 78) u107 107),Z7584,Z455⟩,⟨Z1409,(R (R (R Z5132 u14 14) u78 78) u107 107),Z1409,Z1409⟩,⟨(R u45 Z2302 45),Z6158,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3068 60),(R (R Z6796 u68 68) u98 98),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4498,Z7778,(R (R Z612 u68 68) u80 80)⟩,⟨(R u29 Z1556 29),(R Z5259 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2508 113),(R Z6340 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3417,(R (R Z7081 u64 64) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R Z4831 u8 8),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1828,(R Z5572 u107 107),Z1828,Z1828⟩,⟨(R u49 Z2682 49),(R Z6480 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3642,(R Z7305 u80 80),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R (R Z7361 u64 64) u98 98),(R u65 Z20 65)⟩,⟨Z1106,(R (R (R Z4913 u14 14) u78 78) u103 103),Z1106,Z1106⟩,⟨(R u45 Z1879 45),(R Z5657 u107 107),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2768,(R Z6530 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R Z4004 u8 8),(R (R Z7460 u64 64) u80 80),(R (R Z273 u8 8) u14 14)⟩,⟨Z1323,(R (R (R (R Z5065 u14 14) u78 78) u79 79) u103 103),Z1323,Z1323⟩,⟨(R Z2183 u98 98),(R Z6010 u68 68),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2942,(R Z6710 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z513,Z4316,(R (R Z7659 u64 64) u88 88),Z513⟩,⟨Z1445,(R (R Z5158 u14 14) u78 78),Z1445,Z1445⟩,⟨(R u45 Z2330 45),Z6214,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3205,(R Z6832 u68 68),Z3205,Z3205⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R Z4686 u107 107),(R Z7851 u64 64),(R (R Z799 u8 8) u14 14)⟩,⟨(R Z1632 u64 64),Z5433,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u49 Z2530 49),Z6384,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3503,(R (R Z7192 u80 80) u98 98),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3794,(R Z7397 u64 64),(R u1 Z37 1)⟩,⟨Z1146,Z4952,Z1146,Z1146⟩,⟨(R Z1974 u104 104),Z5720,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2786,(R (R Z6566 u64 64) u98 98),Z2786,Z2786⟩⟩,⟨⟨Z320,(R (R (R Z4122 u14 14) u78 78) u79 79),(R (R Z7488 u64 64) u80 80),Z320⟩,⟨Z1355,(R (R Z5098 u14 14) u78 78),Z1355,Z1355⟩,⟨Z2215,Z6050,Z2215,Z2215⟩,⟨Z2992,(R Z6762 u68 68),Z2992,Z2992⟩⟩,⟨⟨(R Z562 u107 107),Z4370,Z7698,(R Z562 u107 107)⟩,⟨(R u93 Z1487 93),(R (R (R Z5181 u14 14) u78 78) u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2386 45),Z6258,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z6852 u68 68),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u84 Z920 84),(R (R (R Z4755 u8 8) u14 14) u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1723,Z5477,Z1723,Z1723⟩,⟨(R u49 Z2587 49),Z6416,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3564,(R Z7234 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3837,(R Z7421 u80 80),(R u1 Z92 1)⟩,⟨Z1174,Z4986,Z1174,Z1174⟩,⟨(R u40 Z2041 40),(R (R Z5817 u103 103) u107 107),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R (R Z2837 u103 103) u127 127),Z6630,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R (R Z4152 u14 14) u78 78),(R Z7527 u98 98),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1382,(R (R Z5118 u14 14) u78 78),Z1382,Z1382⟩,⟨Z2281,(R Z6122 u88 88),Z2281,Z2281⟩,⟨(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z6781 u68 68) u80 80) u88 88),(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z3048 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z578,Z4444,(R (R Z7740 u64 64) u98 98),Z578⟩,⟨(R u29 Z1505 29),(R (R Z5229 u79 79) u107 107),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2484 u80 80),(R Z6306 u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3355,(R Z6944 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u84 Z969 84),(R (R Z4780 u8 8) u79 79),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1815 u107 107),Z5538,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u60 Z2639 60),(R Z6452 u88 88),(R u60 Z2639 60),(R u60 Z2639 60)⟩,⟨Z3615,(R Z7289 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3881,(R Z7441 u80 80),(R Z165 u20 20)⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z5021 u103 103),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R Z2133 u107 107),(R Z5978 u68 68),(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨Z2871,(R Z6670 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z479,(R (R Z4174 u14 14) u78 78),Z7613,Z479⟩,⟨Z1413,(R (R Z5138 u14 14) u78 78),Z1413,Z1413⟩,⟨(R u109 Z2313 109),Z6172,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z6805 u64 64) u68 68),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),Z4540,(R Z7790 u64 64),(R (R Z617 u68 68) u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5266 u79 79),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2512 113),(R (R Z6346 u64 64) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3460,Z7165,Z3460,Z3460⟩⟩,⟨⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),(R Z4852 u8 8),(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨Z1832,Z5593,Z1832,Z1832⟩,⟨(R u113 Z2714 113),(R Z6488 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3651,(R Z7319 u64 64),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,Z7379,(R u65 Z24 65)⟩,⟨Z1114,(R (R Z4917 u14 14) u78 78),Z1114,Z1114⟩,⟨(R Z1920 u103 103),(R Z5664 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2773,(R Z6542 u98 98),Z2773,Z2773⟩⟩,⟨⟨Z286,(R (R Z4027 u8 8) u107 107),(R (R Z7473 u64 64) u80 80),Z286⟩,⟨Z1331,(R (R (R Z5069 u14 14) u78 78) u79 79),Z1331,Z1331⟩,⟨(R Z2187 u98 98),(R Z6018 u68 68),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u60 Z2957 60),(R (R Z6749 u68 68) u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z524,Z4331,(R Z7673 u88 88),Z524⟩,⟨(R u84 Z1453 84),(R (R Z5163 u14 14) u78 78),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2335 45),(R Z6230 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3209,(R (R Z6838 u64 64) u68 68),Z3209,Z3209⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4716,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1654 u88 88),Z5441,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2550 113),Z6392,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3528,(R Z7198 u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3811,(R Z7402 u80 80),(R u1 Z42 1)⟩,⟨Z1151,Z4962,Z1151,Z1151⟩,⟨(R u40 Z1982 40),(R Z5727 u103 103),(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨(R u63 Z2795 63),Z6580,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4132 u14 14) u78 78),(R (R Z7502 u88 88) u98 98),(R Z325 u8 8)⟩,⟨Z1359,(R (R Z5104 u14 14) u78 78),Z1359,Z1359⟩,⟨Z2246,Z6066,Z2246,Z2246⟩,⟨(R Z2996 u124 124),(R (R Z6767 u68 68) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z566,Z4382,(R Z7722 u64 64),Z566⟩,⟨(R u93 Z1491 93),(R Z5208 u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6278,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3317,(R Z6863 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u84 Z924 84),(R (R (R Z4759 u8 8) u14 14) u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1734,(R Z5494 u107 107),Z1734,Z1734⟩,⟨(R u49 Z2591 49),Z6428,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3575,Z7243,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3861,(R (R Z7425 u80 80) u88 88),(R u1 Z103 1)⟩,⟨Z1193,Z4995,Z1193,Z1193⟩,⟨(R u40 Z2051 40),(R Z5838 u107 107),(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨(R u40 Z2843 40),Z6640,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4158 u14 14) u78 78) u103 103),Z7557,(R u1 Z420 1)⟩,⟨Z1389,(R (R Z5122 u14 14) u78 78),Z1389,Z1389⟩,⟨(R (R Z2291 u107 107) u124 124),(R Z6132 u98 98),(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,⟨(R u60 Z3054 60),(R (R Z6786 u68 68) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z582,Z4454,(R (R Z7758 u64 64) u98 98),Z582⟩,⟨(R u93 Z1528 93),(R Z5238 u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2490 49),(R Z6316 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3365,Z6987,Z3365,Z3365⟩⟩,⟨⟨Z979,(R Z4814 u8 8),Z979,Z979⟩,⟨Z1820,Z5547,Z1820,Z1820⟩,⟨Z2660,(R Z6460 u88 88),Z2660,Z2660⟩,⟨Z3619,(R (R Z7295 u80 80) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3885,(R (R Z7446 u80 80) u98 98),(R u1 Z195 1)⟩,⟨Z1278,(R Z5032 u103 103),Z1278,Z1278⟩,⟨Z2150,(R (R Z5984 u68 68) u88 88),Z2150,Z2150⟩,⟨(R (R Z2889 u88 88) u104 104),Z6680,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z495,(R (R Z4183 u14 14) u78 78),(R Z7631 u64 64),Z495⟩,⟨Z1419,(R (R (R Z5142 u14 14) u78 78) u107 107),Z1419,Z1419⟩,⟨(R u109 Z2317 109),Z6182,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6814 u68 68),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4596,Z7828,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1580 93),(R Z5273 u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2516 113),(R Z6354 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3469,(R Z7173 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R u29 Z1051 29),(R (R Z4876 u8 8) u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u40 Z1836 40),Z5603,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2742,(R Z6496 u98 98),Z2742,Z2742⟩,⟨Z3690,(R Z7337 u88 88),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,Z7384,(R u65 Z28 65)⟩,⟨Z1121,(R Z4925 u79 79),Z1121,Z1121⟩,⟨(R u40 Z1937 40),(R Z5680 u103 103),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2777,(R Z6550 u98 98),Z2777,Z2777⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4052 u14 14) u78 78),(R (R Z7478 u64 64) u80 80),(R Z295 u78 78)⟩,⟨Z1343,(R (R Z5090 u14 14) u78 78),Z1343,Z1343⟩,⟨Z2199,(R Z6024 u68 68),Z2199,Z2199⟩,⟨(R u60 Z2962 60),(R Z6753 u68 68),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z531,(R Z4340 u103 103),(R Z7680 u88 88),Z531⟩,⟨(R u29 Z1469 29),(R (R (R Z5168 u14 14) u78 78) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2358 109),Z6238,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z6843 u68 68) u98 98),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4737 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5449,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),(R Z6400 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3545,Z7212,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3818,(R Z7409 u80 80),(R u65 Z66 65)⟩,⟨Z1158,Z4970,Z1158,Z1158⟩,⟨Z1996,(R Z5739 u107 107),Z1996,Z1996⟩,⟨(R u63 Z2804 63),Z6588,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z4140 u14 14) u78 78),(R Z7507 u88 88),(R (R Z348 u79 79) u103 103)⟩,⟨Z1368,(R (R Z5108 u14 14) u78 78),Z1368,Z1368⟩,⟨(R u60 Z2252 60),Z6086,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3003 60),(R Z6772 u68 68),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z570,Z4406,(R Z7731 u64 64),Z570⟩,⟨(R u93 Z1495 93),(R (R Z5216 u79 79) u107 107),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u40 Z2446 40),Z6288,(R u40 Z2446 40),(R u40 Z2446 40)⟩,⟨Z3328,(R Z6872 u68 68),Z3328,Z3328⟩⟩,⟨⟨Z934,(R (R (R Z4763 u8 8) u14 14) u78 78),Z934,Z934⟩,⟨Z1765,(R Z5524 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2605 113),Z6436,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3589,(R Z7251 u98 98),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3873,(R (R Z7430 u80 80) u88 88),(R u65 Z127 65)⟩,⟨(R Z1198 u88 88),(R Z5004 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u40 (R Z2056 u8 8) 40),(R Z5958 u68 68),(R u40 (R Z2056 u8 8) 40),(R u40 (R Z2056 u8 8) 40)⟩,⟨(R u40 Z2850 40),Z6654,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4163 u14 14) u78 78),(R Z7565 u64 64),(R u65 Z441 65)⟩,⟨Z1396,(R (R Z5128 u14 14) u78 78),Z1396,Z1396⟩,⟨(R u45 Z2297 45),Z6148,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3061 60),(R (R Z6790 u68 68) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z594,(R Z4482 u103 103),(R Z7763 u98 98),Z594⟩,⟨(R u93 Z1535 93),(R Z5251 u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2497 49),(R Z6330 u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3373,(R Z7069 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z4820 u8 8) u107 107),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u40 Z1824 40),(R (R Z5560 u103 103) u107 107),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u84 Z2670 84),(R Z6472 u88 88),(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3635,(R Z7300 u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z3979 u8 8) u14 14) u78 78),(R (R Z7450 u80 80) u98 98),(R u65 Z226 65)⟩,⟨(R u93 Z1292 93),(R Z5045 u107 107),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2158,(R (R Z5992 u68 68) u98 98),Z2158,Z2158⟩,⟨Z2893,Z6692,Z2893,Z2893⟩⟩,⟨⟨Z505,(R Z4206 u79 79),(R Z7639 u88 88),Z505⟩,⟨(R u60 Z1426 60),(R (R Z5148 u14 14) u78 78),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2321 109),Z6190,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z6822 u68 68) u88 88),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z747,Z4616,Z7835,Z747⟩,⟨Z1606,(R (R Z5288 u79 79) u103 103),Z1606,Z1606⟩,⟨(R u113 Z2521 113),(R Z6364 u98 98),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3488,Z7181,Z3488,Z3488⟩⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z4904 u14 14) u78 78) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1865 u98 98) u104 104),Z5620,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2750,Z6510,Z2750,Z2750⟩,⟨Z3707,(R (R Z7342 u64 64) u88 88),Z3707,Z3707⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35196 ok35196)
