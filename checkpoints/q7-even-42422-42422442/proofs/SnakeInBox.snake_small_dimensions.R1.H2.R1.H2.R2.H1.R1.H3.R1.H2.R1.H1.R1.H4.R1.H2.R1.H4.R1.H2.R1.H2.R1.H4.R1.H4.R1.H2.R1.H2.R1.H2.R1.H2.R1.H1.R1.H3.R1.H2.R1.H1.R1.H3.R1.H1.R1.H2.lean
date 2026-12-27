import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s25406 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109960827142216) (lf 57349) (lf 57349)) (node (lf 64324987297813) (lf 1080973870054113352) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709622509769) (lf 17181098006) (lf 123709622509769) (lf 123709622509769)) (lf 3457327)) (node (node (lf 900803498022609028) (lf 112163072180300) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1564843) (lf 11007123492) (lf 1564843) (lf 1564843)) (node (lf 1876131) (lf 972885277557686320) (lf 1876131) (lf 1876131)) (lf 3539325)) (node (node (lf 118209782145171) (lf 9371909854331165917228) (lf 118209782145171) (lf 118209782145171)) (node (lf 98531217821732469624815622) (lf 9002758780282980319240) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175194287) (lf 118760544075846) (lf 16175194287) (lf 16175194287)) (lf 123157383241780)) (node (node (lf 1400875) (lf 900825490804768822) (lf 1400875) (lf 1400875)) (node (lf 16040648847) (lf 1153022669206519822) (lf 16040648847) (lf 16040648847)) (lf 1024123) (lf 15033983100))) (node (node (node (lf 1597587) (lf 1080981567977685078) (lf 1597587) (lf 1597587)) (node (lf 9002839869819446395028) (lf 139653010145364) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810635) (lf 1153022670682914852) (lf 1810635) (lf 1810635)) (lf 3350935)) (node (node (lf 112711552868493) (lf 123158993764428) (lf 112711552868493) (lf 112711552868493)) (node (lf 1024061) (lf 129752774836272) (lf 1024061) (lf 1024061)) (node (lf 15906676901) (lf 1099008059235991600) (lf 15906676901) (lf 15906676901)) (lf 131954482741360)) (node (node (lf 119309428007049) (lf 7527172397661583638574) (lf 119309428007049) (lf 119309428007049)) (node (lf 48933166948361) (lf 140746615816200) (lf 48933166948361) (lf 48933166948361)) (node (lf 1657386792527724592) (lf 1099008059235991632) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 109964250579016)) (node (node (lf 90673421238059478307651596) (lf 8855355989767643299894) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430134419) (lf 90169885884436) (lf 14430134419) (lf 14430134419)) (lf 141304358887647) (lf 10201727060))) (node (node (node (lf 1543577607) (lf 1080958478770372652) (lf 1543577607) (lf 1543577607)) (node (lf 101717107859607) (lf 16845438984) (lf 101717107859607) (lf 101717107859607)) (node (lf 761941) (lf 828753594659766310) (lf 761941) (lf 761941)) (lf 3391829)) (node (node (lf 11745222791) (lf 131951596896368) (lf 11745222791) (lf 11745222791)) (node (lf 17114325167) (lf 1130522267014070342) (lf 17114325167) (lf 17114325167)) (node (lf 16040960235) (lf 118759604551736) (lf 16040960235) (lf 16040960235)) (lf 117657945423939)) (node (node (lf 1368227) (lf 7379517383576880857140) (lf 1368227) (lf 1368227)) (node (lf 1925323) (lf 1153012773467504652) (lf 1925323) (lf 1925323)) (node (lf 8389566517) (lf 17181868148) (lf 8389566517) (lf 8389566517)) (lf 12885917763)) (node (node (lf 1433647) (lf 1144024269400817736) (lf 1433647) (lf 1433647)) (node (lf 65426915254343) (lf 1107966880113098772) (lf 65426915254343) (lf 65426915254343)) (lf 141303352131776) (lf 94567664681004))) (node (node (node (lf 13355901063) (lf 98966247735348) (lf 13355901063) (lf 13355901063)) (node (lf 101717107974297) (lf 1098963530759962638) (lf 101717107974297) (lf 101717107974297)) (node (lf 141302345490649) (lf 11140726822) (lf 141302345490649) (lf 141302345490649)) (lf 3457393)) (node (node (lf 5704425491) (lf 123158188621868) (lf 5704425491) (lf 5704425491)) (node (lf 1663171) (lf 2097403) (lf 1663171) (lf 1663171)) (node (lf 130307497500845) (lf 140750642348100) (lf 130307497500845) (lf 130307497500845)) (lf 918841537910636588)) (node (node (lf 1035927981531652258) (lf 900818889842688052) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 112713566560397) (lf 1098955282677628940) (lf 112713566560397) (lf 112713566560397)) (lf 140204310192311) (lf 1080976073842098252)) (node (node (lf 3288719405) (lf 139650862661756) (lf 3288719405) (lf 3288719405)) (node (lf 135804250415255) (lf 1107967979624464406) (lf 135804250415255) (lf 135804250415255)) (lf 3490077) (lf 105565331259446)))) (node (node (node (node (lf 1138821) (lf 109960827469896) (lf 1138821) (lf 1138821)) (node (lf 93091568025198314593222676) (lf 1080976068271833164) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123159866687688) (lf 91270471270436) (lf 123159866687688) (lf 123159866687688)) (lf 3506485)) (node (node (lf 13624254603) (lf 131954281480304) (lf 13624254603) (lf 13624254603)) (node (lf 1466523) (lf 1130512369261789222) (lf 1466523) (lf 1466523)) (node (lf 1892515) (lf 655408) (lf 1892515) (lf 1892515)) (lf 3441023)) (node (node (lf 963870386017198226) (lf 1144008871808827436) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 15503909063) (lf 140746615554056) (lf 15503909063) (lf 15503909063)) (node (lf 140203773452463) (lf 135253218738246) (lf 140203773452463) (lf 140203773452463)) (lf 98966986260532)) (node (node (lf 15772000427) (lf 123158188703798) (lf 15772000427) (lf 15772000427)) (node (lf 130855441318030) (lf 9530114062) (lf 130855441318030) (lf 130855441318030)) (lf 2056427) (lf 131949717749827))) (node (node (node (lf 4630618117) (lf 15033565308) (lf 4630618117) (lf 4630618117)) (node (lf 31339772796967) (lf 123159664623702) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827019) (lf 7969885242734605287460) (lf 1827019) (lf 1827019)) (lf 3227973)) (node (node (lf 7527046280383705464964) (lf 117657945423956) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1564735) (lf 12349300792) (lf 1564735) (lf 1564735)) (node (lf 1099008066820014244) (lf 140753863868464) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 94568939978796)) (node (node (lf 7969822186296669536392) (lf 8855337970971087274030) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 110514274869385) (lf 134149546344456) (lf 110514274869385) (lf 110514274869385)) (node (lf 17181843694) (lf 140753863868496) (lf 17181843694) (lf 17181843694)) (lf 12885590083)) (node (node (lf 130303739125925) (lf 1008923976489680950) (lf 130303739125925) (lf 130303739125925)) (node (lf 46734814781461) (lf 91269397528596) (lf 46734814781461) (lf 46734814781461)) (lf 9445881521099734106302) (lf 10201727100))) (node (node (node (lf 4764852231) (lf 105564794454062) (lf 4764852231) (lf 4764852231)) (node (lf 7010591510958326464662) (lf 882790748511567884) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305037) (lf 1098969576328527910) (lf 15101305037) (lf 15101305037)) (lf 3408215)) (node (node (lf 79724123619464) (lf 1008901985585709100) (lf 79724123619464) (lf 79724123619464)) (node (lf 106115624304824) (lf 1269840) (lf 106115624304824) (lf 106115624304824)) (node (lf 1941613) (lf 17181376568) (lf 1941613) (lf 1941613)) (lf 131954482806896)) (node (node (lf 3557138469) (lf 8855256909476329340980) (lf 3557138469) (lf 3557138469)) (node (lf 59928551710789) (lf 7231952416195958210572) (lf 59928551710789) (lf 59928551710789)) (lf 134706416615604) (lf 139651064529022)) (node (node (lf 61026049777679) (lf 117660629778516) (lf 61026049777679) (lf 61026049777679)) (node (lf 52232641372183) (lf 134150351650836) (lf 52232641372183) (lf 52232641372183)) (lf 3482023) (lf 963865987433283630))) (node (node (node (lf 84122371432583) (lf 98966248063028) (lf 84122371432583) (lf 84122371432583)) (node (lf 101717040857240) (lf 891797948303196180) (lf 101717040857240) (lf 101717040857240)) (node (lf 1153045214564942040) (lf 134151559610406) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3408249)) (node (node (lf 99516071190661) (lf 7896107278036934131756) (lf 99516071190661) (lf 99516071190661)) (node (lf 97926090784102505085681668) (lf 6124994647185017716744) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1067481769849749676) (lf 9076770969544670511172) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 107213927448620)) (node (node (lf 3288653861) (lf 918833288352202804) (lf 3288653861) (lf 3288653861)) (node (lf 130305886822541) (lf 134149814779916) (lf 130305886822541) (lf 130305886822541)) (lf 1144050111280234678) (lf 1144026468625399884)) (node (node (lf 1466419) (lf 9371864833728054919240) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 107762206408726) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3440927) (lf 123157517303862)))) (node (node (node (node (lf 1138823) (lf 112159850725452) (lf 1138823) (lf 1138823)) (node (lf 103916265447589) (lf 1080987069562355788) (lf 103916265447589) (lf 103916265447589)) (node (lf 778333) (lf 891802890870849572) (lf 778333) (lf 778333)) (lf 3424567)) (node (node (lf 3020005387) (lf 109961364013128) (lf 3020005387) (lf 3020005387)) (node (lf 2056347) (lf 16845684774) (lf 2056347) (lf 2056347)) (node (lf 1990851) (lf 17180524592) (lf 1990851) (lf 1990851)) (lf 95668451541038)) (node (node (lf 101715094462613) (lf 7379517380278345973806) (lf 101715094462613) (lf 101715094462613)) (node (lf 44535120453701) (lf 107761266884616) (lf 44535120453701) (lf 44535120453701)) (node (lf 1974385) (lf 14496235600) (lf 1974385) (lf 1974385)) (lf 918841538581725238)) (node (node (lf 1417261) (lf 900819986669961270) (lf 1417261) (lf 1417261)) (node (lf 62127843418185) (lf 129751902421006) (lf 62127843418185) (lf 62127843418185)) (lf 14020088513050138345532) (lf 139646433460291))) (node (node (node (lf 11074084997) (lf 783720903363379244) (lf 11074084997) (lf 11074084997)) (node (lf 30239992635415) (lf 1144046261780856944) (lf 30239992635415) (lf 30239992635415)) (node (lf 2056403) (lf 129753378816036) (lf 2056403) (lf 2056403)) (lf 3342663)) (node (node (lf 1171471) (lf 139648178307156) (lf 1171471) (lf 1171471)) (node (lf 516143) (lf 107762542051396) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 7969876246530466807864) (lf 6912794663) (lf 6912794663)) (lf 12886237336)) (node (node (lf 1269899) (lf 8855355985369596788782) (lf 1269899) (lf 1269899)) (node (lf 972888033719779464) (lf 666609716033650700) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16443662515) (lf 135254426697816) (lf 16443662515) (lf 16443662515)) (lf 117660831973462)) (node (node (lf 130303739076749) (lf 1144037462869262390) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327135043605) (lf 9002839851673342902292) (lf 64327135043605) (lf 64327135043605)) (lf 141304358904033) (lf 819749699845537836))) (node (node (node (lf 9597689991) (lf 963865987970154542) (lf 9597689991) (lf 9597689991)) (node (lf 9076653869361651826838) (lf 10403020812) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778327) (lf 101166210285606) (lf 778327) (lf 778327)) (lf 3359067)) (node (node (lf 1543675923) (lf 1008905284120641580) (lf 1543675923) (lf 1543675923)) (node (lf 140750441922744) (lf 16846094424) (lf 140750441922744) (lf 140750441922744)) (node (lf 68726792233005) (lf 9002902928456405270596) (lf 68726792233005) (lf 68726792233005)) (lf 139648916717694)) (node (node (lf 1026919682631049378) (lf 123158188687412) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535388872717) (lf 107761535320076) (lf 44535388872717) (lf 44535388872717)) (lf 2023543) (lf 963880277192015939)) (node (node (lf 96218744414351) (lf 123159665180758) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215151126) (lf 9002749780780306956310) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227913) (lf 105565197041716))) (node (node (node (lf 110510650499205) (lf 918834389742878774) (lf 110510650499205) (lf 110510650499205)) (node (lf 417835) (lf 1071941933398343700) (lf 417835) (lf 417835)) (node (lf 843877) (lf 1153055656166457382) (lf 843877) (lf 843877)) (lf 3187075)) (node (node (lf 98966248267908) (lf 9371846803936382615596) (lf 98966248267908) (lf 98966248267908)) (node (lf 112713432342661) (lf 90169080578056) (lf 112713432342661) (lf 112713432342661)) (node (lf 62129856897071) (lf 17181474884) (lf 62129856897071) (lf 62129856897071)) (lf 105564794544174)) (node (node (lf 3288653833) (lf 1144013269855010868) (lf 3288653833) (lf 3288653833)) (node (lf 1062962225558880396) (lf 90169483231246) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7986913337) (lf 131948912214083)) (node (node (lf 16308936883) (lf 109959484964936) (lf 16308936883) (lf 16308936883)) (node (lf 9076798002144061472918) (lf 10066984982) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326247) (lf 112163072114764)))) (node (node (node (node (lf 1204363) (lf 131951059927124) (lf 1204363) (lf 1204363)) (node (lf 134702322458773) (lf 9372026965513663807564) (lf 134702322458773) (lf 134702322458773)) (node (lf 680011) (lf 140748494602276) (lf 680011) (lf 680011)) (lf 3391803)) (node (node (lf 112709673787531) (lf 109961364340808) (lf 112709673787531) (lf 112709673787531)) (node (lf 499765) (lf 10402529328) (lf 499765) (lf 499765)) (node (lf 7315693637) (lf 15972810800) (lf 7315693637) (lf 7315693637)) (lf 112163273441356)) (node (node (lf 119309428007063) (lf 900825490267897902) (lf 119309428007063) (lf 119309428007063)) (node (lf 44535120453641) (lf 9002902895471056437256) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129722499121) (lf 15972810832) (lf 62129722499121) (lf 62129722499121)) (lf 1144014369366499382)) (node (node (lf 59926672416781) (lf 900819989354315830) (lf 59926672416781) (lf 59926672416781)) (node (lf 184725470322760) (lf 7969669061156398088212) (lf 184725470322760) (lf 184725470322760)) (lf 14093884496544902398014) (lf 100065759854646))) (node (node (node (lf 13221601413) (lf 918828892184739884) (lf 13221601413) (lf 13221601413)) (node (lf 93696104730989123407855638) (lf 1130512367248523272) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956932425629850) (lf 17181212708) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3178833)) (node (node (lf 96216999387271) (lf 1144031963297857622) (lf 96216999387271) (lf 96216999387271)) (node (lf 12953575599) (lf 16845930564) (lf 12953575599) (lf 12953575599)) (node (lf 16577781959) (lf 108863999754296) (lf 16577781959) (lf 16577781959)) (lf 109964250251336)) (node (node (lf 778263) (lf 9371909855430677545006) (lf 778263) (lf 778263)) (node (lf 118760746287240) (lf 7231862344203410636812) (lf 118760746287240) (lf 118760746287240)) (node (lf 2007157) (lf 134156257230956) (lf 2007157) (lf 2007157)) (lf 131954281570416)) (node (node (lf 1062944631225090188) (lf 963880284305670216) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762974708232082422267924) (lf 108861583835156) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 141304291786976) (lf 94567664353324))) (node (node (node (lf 10134610055) (lf 1144009973065302062) (lf 10134610055) (lf 10134610055)) (node (lf 3825655861) (lf 1071941932861472780) (lf 3825655861) (lf 3825655861)) (node (lf 17114603743) (lf 7969876236634862157862) (lf 17114603743) (lf 17114603743)) (lf 3514795)) (node (node (lf 14161207443) (lf 7379517379178834346028) (lf 14161207443) (lf 14161207443)) (node (lf 614467) (lf 16846274670) (lf 614467) (lf 614467)) (node (lf 130307900154029) (lf 13153992772) (lf 130307900154029) (lf 130307900154029)) (lf 810742501865848876)) (node (node (lf 3691372583) (lf 900818887158333492) (lf 3691372583) (lf 3691372583)) (node (lf 100344827885064449117683724) (lf 9076689873965052117004) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 69826975031351) (lf 1144024264971190339)) (node (node (lf 1071961176664260774) (lf 131956429291632) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 122610110881991) (lf 9076545764274534137878) (lf 122610110881991) (lf 122610110881991)) (lf 3244303) (lf 963869285968166964))) (node (node (node (lf 7379382255801213173892) (lf 1080963976328511542) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1548459) (lf 16845553686) (lf 1548459) (lf 1548459)) (node (lf 1892581) (lf 1062950674377408560) (lf 1892581) (lf 1892581)) (lf 3416479)) (node (node (lf 118207768879251) (lf 123156845723692) (lf 118207768879251) (lf 118207768879251)) (node (lf 1026930679425286276) (lf 7231871349203642138632) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175194343) (lf 1153056757691367492) (lf 16175194343) (lf 16175194343)) (lf 819754099167117364)) (node (node (lf 3825508361) (lf 123157382922292) (lf 3825508361) (lf 3825508361)) (node (lf 16040681671) (lf 78070694674446) (lf 16040681671) (lf 16040681671)) (lf 206716105818168) (lf 1080981565829988419)) (node (node (lf 8929043885775664726162) (lf 963880279742267464) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5973401685) (lf 9076770944255903072278) (lf 5973401685) (lf 5973401685)) (lf 3391789) (lf 131954281414768))))) (node (node (node (node (node (lf 90117) (lf 963880281084444744) (lf 90117) (lf 90117)) (node (lf 93089501971846011145191444) (lf 9372026963314640552008) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123709622509721) (lf 9076870023447705403414) (lf 123709622509721) (lf 123709622509721)) (lf 3375413)) (node (node (lf 1006739467) (lf 12886147156) (lf 1006739467) (lf 1006739467)) (node (lf 1564827) (lf 16845668388) (lf 1564827) (lf 1564827)) (node (lf 1925351) (lf 13153894448) (lf 1925351) (lf 1925351)) (lf 3359103)) (node (node (lf 118209782145159) (lf 1080987067414872108) (lf 118209782145159) (lf 118209782145159)) (node (lf 14430052551) (lf 882780298319101960) (lf 14430052551) (lf 14430052551)) (node (lf 17114718443) (lf 9002983994349209714758) (lf 17114718443) (lf 17114718443)) (lf 123157382455348)) (node (node (lf 3154485291) (lf 918839889314283574) (lf 3154485291) (lf 3154485291)) (node (lf 16040845455) (lf 107761669537806) (lf 16040845455) (lf 16040845455)) (lf 1040507) (lf 139653010145347))) (node (node (node (lf 7158066364012550996100) (lf 117657408864342) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9002857884217955877012) (lf 131949717749844) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056413) (lf 7305793448880598712356) (lf 2056413) (lf 2056413)) (lf 3547567)) (node (node (lf 112711552835717) (lf 1080976070956417100) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953559221) (lf 134150821412912) (lf 12953559221) (lf 12953559221)) (node (lf 16443547845) (lf 140753326932016) (lf 16443547845) (lf 16443547845)) (lf 13087408252)) (node (node (lf 828746454143238280) (lf 900815588623450158) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 48933703852041) (lf 118756383326216) (lf 48933703852041) (lf 48933703852041)) (node (lf 141303419363565) (lf 140753326932048) (lf 141303419363565) (lf 141303419363565)) (lf 112163071557699)) (node (node (lf 90673421238057828838834188) (lf 123157516812342) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16309182611) (lf 9002749779680795328532) (lf 16309182611) (lf 16309182611)) (lf 141304358887615) (lf 117657945899094))) (node (node (node (lf 2617319431) (lf 94568201551916) (lf 2617319431) (lf 2617319431)) (node (lf 135802102669479) (lf 1062934733338279944) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369933) (lf 882796790993518630) (lf 8389369933) (lf 8389369933)) (lf 3424597)) (node (node (lf 783705509597364358) (lf 1144046256949018736) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1144019871287656622) (lf 13288824902) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15906726091) (lf 129754720993336) (lf 15906726091) (lf 15906726091)) (lf 15033630755)) (node (node (lf 1400995) (lf 7527091336166825705524) (lf 1400995) (lf 1400995)) (node (lf 1663115) (lf 882782497342357516) (lf 1663115) (lf 1663115)) (node (lf 7852433461) (lf 17181884534) (lf 7852433461) (lf 7852433461)) (lf 13087801468)) (node (node (lf 26941189316623) (lf 123158994092108) (lf 26941189316623) (lf 26941189316623)) (node (lf 48934106488855) (lf 118757188632596) (lf 48934106488855) (lf 48934106488855)) (lf 3195139) (lf 1144008873016803372))) (node (node (node (lf 13356032135) (lf 963869286505037876) (lf 13356032135) (lf 13356032135)) (node (lf 106115288719513) (lf 738675560972320788) (lf 106115288719513) (lf 106115288719513)) (node (lf 141302345474265) (lf 1071947978161913894) (lf 141302345474265) (lf 141302345474265)) (lf 3482023)) (node (node (lf 5704687637) (lf 105564660006956) (lf 5704687637) (lf 5704687637)) (node (lf 1728707) (lf 140753998405750) (lf 1728707) (lf 1728707)) (node (lf 1080994218402152652) (lf 118760409858116) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 123158389948460)) (node (node (lf 1035923583015338118) (lf 9371846808334429126708) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886871693) (lf 118756651761676) (lf 130305886871693) (lf 130305886871693)) (lf 135805189939383) (lf 112158508154947)) (node (node (lf 62125695688749) (lf 1008918480139419720) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804116164807) (lf 101165136543766) (lf 135804116164807) (lf 135804116164807)) (lf 3522845) (lf 900819990696493110)))) (node (node (node (node (lf 1204357) (lf 1144024266179592264) (lf 1204357) (lf 1204357)) (node (lf 101716973740197) (lf 1008923977966075980) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159866687640) (lf 9002758795676143108132) (lf 123159866687640) (lf 123159866687640)) (lf 3522869)) (node (node (lf 11476787339) (lf 12886147196) (lf 11476787339) (lf 11476787339)) (node (lf 2056371) (lf 91269867634726) (lf 2056371) (lf 2056371)) (node (lf 1990891) (lf 129749620490288) (lf 1990891) (lf 1990891)) (lf 3473791)) (node (node (lf 963870386017198214) (lf 7379508373079091216430) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 14430036103) (lf 7231952413996934955016) (lf 14430036103) (lf 14430036103)) (node (lf 16040911023) (lf 17181491270) (lf 16040911023) (lf 16040911023)) (lf 98964368547892)) (node (node (lf 11745452171) (lf 1080969475899916342) (lf 11745452171) (lf 11745452171)) (node (lf 130856783528078) (lf 1071934784022380558) (lf 130856783528078) (lf 130856783528078)) (lf 14020088513050675347548) (lf 131954482577520))) (node (node (node (lf 4630683653) (lf 139653010292862) (lf 4630683653) (lf 4630683653)) (node (lf 31339772698647) (lf 1144037465016746070) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056415) (lf 108862657576996) (lf 2056415) (lf 2056415)) (lf 3260741)) (node (node (lf 918828891648401546) (lf 15033630804) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4228309039) (lf 16845832248) (lf 4228309039) (lf 4228309039)) (node (lf 1892455) (lf 140753998102576) (lf 1892455) (lf 1892455)) (lf 107213927677996)) (node (node (lf 972878684850667656) (lf 900815591307804718) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 119310502125705) (lf 135249057988616) (lf 119310502125705) (lf 119310502125705)) (node (lf 17181843692) (lf 129756868477016) (lf 17181843692) (lf 17181843692)) (lf 13087801428)) (node (node (lf 130303739125901) (lf 8855401025763917086774) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327403610181) (lf 9002758786880050085908) (lf 64327403610181) (lf 64327403610181)) (lf 9445881521099733975230) (lf 139648178454654))) (node (node (node (lf 2617434119) (lf 900815593186852910) (lf 2617434119) (lf 2617434119)) (node (lf 9076653869361651925158) (lf 1130511268005314572) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15034196172) (lf 1107976775717486630) (lf 15034196172) (lf 15034196172)) (lf 3424599)) (node (node (lf 9731948684) (lf 7379508371979579588652) (lf 9731948684) (lf 9731948684)) (node (lf 1153027620231151800) (lf 2056272) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 68727060930637) (lf 1153055657374416952) (lf 68727060930637) (lf 68727060930637)) (lf 10939990140)) (node (node (lf 99517413499013) (lf 900825490670551092) (lf 99517413499013) (lf 99517413499013)) (node (lf 42336231399437) (lf 8707691942095406694412) (lf 42336231399437) (lf 42336231399437)) (lf 16443654324) (lf 918844280247222307)) (node (node (lf 91276186993368266130636814) (lf 15033958484) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 65426780905495) (lf 9003074038853966594068) (lf 65426780905495) (lf 65426780905495)) (lf 3514795) (lf 123156980432942))) (node (node (node (lf 110510650499207) (lf 1144013271600185396) (lf 110510650499207) (lf 110510650499207)) (node (lf 105565532897432) (lf 85222083919892) (lf 105565532897432) (lf 105565532897432)) (node (lf 140752589668572) (lf 135251071254566) (lf 140752589668572) (lf 140752589668572)) (lf 3424633)) (node (node (lf 83572884127876) (lf 1008916279237083180) (lf 83572884127876) (lf 83572884127876)) (node (lf 97926681079912863791333380) (lf 7305586267904576503816) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1080994217999302828) (lf 129755526299716) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1144008874291871788)) (node (node (lf 3825524773) (lf 123157382594612) (lf 3825524773) (lf 3825524773)) (node (lf 130306960629901) (lf 9003074034455920082956) (lf 130306960629901) (lf 130306960629901)) (lf 1112522164304265398) (lf 117653516222531)) (node (node (lf 3691421747) (lf 963880277192114248) (lf 3691421747) (lf 3691421747)) (node (lf 8191327264458147414166) (lf 9076680872263355498518) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3490079) (lf 1080963975791640630)))) (node (node (node (node (lf 1204359) (lf 1144026465202847820) (lf 1204359) (lf 1204359)) (node (lf 101716973625493) (lf 123158993535052) (lf 101716973625493) (lf 101716973625493)) (node (lf 761939) (lf 11006246948) (lf 761939) (lf 761939)) (lf 3473719)) (node (node (lf 5167751181) (lf 963880281621315656) (lf 5167751181) (lf 5167751181)) (node (lf 9224227824150015983770) (lf 1062940781927301158) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990819) (lf 14496235568) (lf 1990819) (lf 1990819)) (lf 12886237328)) (node (node (lf 119307280507029) (lf 7896026214343152943150) (lf 119307280507029) (lf 119307280507029)) (node (lf 48933166964805) (lf 9002893888271801679880) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856946257) (lf 1062968266563715152) (lf 62129856946257) (lf 62129856946257)) (lf 963877534855512118)) (node (node (lf 26941055131685) (lf 7896107283534492270646) (lf 26941055131685) (lf 26941055131685)) (node (lf 184723389907016) (lf 134149948997646) (lf 184723389907016) (lf 184723389907016)) (lf 114852565098911132447113276) (lf 94568201715756))) (node (node (node (lf 13221568645) (lf 810742501127651372) (lf 13221568645) (lf 13221568645)) (node (lf 65424633159703) (lf 139653010145404) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728667) (lf 130852890460196) (lf 1728667) (lf 1728667)) (lf 3408201)) (node (node (lf 1215997189164187654) (lf 123159664853078) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 8523341871) (lf 138001863278660) (lf 8523341871) (lf 8523341871)) (node (lf 16577847527) (lf 107764488110136) (lf 16577847527) (lf 16577847527)) (lf 12886147139)) (node (node (lf 172045) (lf 1080959575597416494) (lf 172045) (lf 172045)) (node (lf 110514207752328) (lf 9002677717688710758412) (lf 110514207752328) (lf 110514207752328)) (node (lf 16577880275) (lf 17181638744) (lf 16577880275) (lf 16577880275)) (lf 15033958563)) (node (node (lf 130304812884109) (lf 9372026953419035902006) (lf 130304812884109) (lf 130304812884109)) (node (lf 102762974726248130400632900) (lf 7969876226739257507860) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141304358904001) (lf 105564660170796))) (node (node (node (lf 10134560903) (lf 123156980498478) (lf 10134560903) (lf 10134560903)) (node (lf 9076653868811560468630) (lf 16845471756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1040479) (lf 9002839861568947552294) (lf 1040479) (lf 1040479)) (lf 3391835)) (node (node (lf 10134659219) (lf 8855247897879028072492) (lf 10134659219) (lf 10134659219)) (node (lf 140750441906360) (lf 15838961772) (lf 140750441906360) (lf 140750441906360)) (node (lf 110016382146554406048989228) (lf 9076689904751377694788) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 139648178307139)) (node (node (lf 1026915284114751620) (lf 1080969475765698612) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928820162573) (lf 9002893890470824935436) (lf 59928820162573) (lf 59928820162573)) (lf 8523800663) (lf 123158725419080)) (node (node (lf 131403384971431) (lf 1080981571198910550) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311441748167) (lf 747680004737122326) (lf 119311441748167) (lf 119311441748167)) (lf 3195149) (lf 900818891184865332))) (node (node (node (lf 110511187370117) (lf 100065759363126) (lf 110511187370117) (lf 110511187370117)) (node (lf 11585104751533025017898) (lf 1098963531162615828) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 876647) (lf 1153056755678101542) (lf 876647) (lf 876647)) (lf 3219847)) (node (node (lf 1237015) (lf 1008918478260371500) (lf 1237015) (lf 1237015)) (node (lf 1026932878649893058) (lf 9002749773083725561864) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 69826572574767) (lf 8781713136357328388164) (lf 69826572574767) (lf 69826572574767)) (lf 123158389964846)) (node (node (lf 3825524745) (lf 1008923976355463220) (lf 3825524745) (lf 3825524745)) (node (lf 1062970472097464460) (lf 747675608838094862) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 7986683961) (lf 10939760724)) (node (node (lf 12282388627) (lf 1144024264971288648) (lf 12282388627) (lf 12282388627)) (node (lf 9076798001593970114710) (lf 1107967979624726550) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3375401) (lf 12886081620)))) (node (node (node (node (lf 1335435) (lf 9664692308) (lf 1335435) (lf 1335435)) (node (lf 6936804533563976614036) (lf 123159664312404) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12765696389844770111562) (lf 101166076067876) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3440955)) (node (node (lf 112711552835723) (lf 1144024266716463176) (lf 112711552835723) (lf 112711552835723)) (node (lf 8389107765) (lf 16844980272) (lf 8389107765) (lf 8389107765)) (node (lf 7852564549) (lf 16375513136) (lf 7852564549) (lf 7852564549)) (lf 13087408212)) (node (node (lf 101715094446217) (lf 123158188638254) (lf 101715094446217) (lf 101715094446217)) (node (lf 48933166964745) (lf 1153030365385375752) (lf 48933166964745) (lf 48933166964745)) (node (lf 1657386792662171728) (lf 16375513168) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 1144021519950659638)) (node (node (lf 59926403915789) (lf 9371846809433940754486) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 82473304375316) (lf 1728595) (lf 1728595)) (lf 14093884496544365527102) (lf 12886147216))) (node (node (node (lf 11074183301) (lf 94568201224236) (lf 11074183301) (lf 11074183301)) (node (lf 93696104703966975552176150) (lf 85221278613512) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810525) (lf 9076897052742051069988) (lf 1810525) (lf 1810525)) (lf 3211601)) (node (node (lf 9731956871) (lf 131956428963952) (lf 9731956871) (lf 9731956871)) (node (lf 17114341567) (lf 1062957274601717828) (lf 17114341567) (lf 17114341567)) (node (lf 16577781927) (lf 972878680488017976) (lf 16577781927) (lf 16577781927)) (lf 112163273506892)) (node (node (lf 1288081174635397134) (lf 1080987067549089838) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 1663051) (lf 90169349013516) (lf 1663051) (lf 1663051)) (node (lf 8389566579) (lf 135255768875116) (lf 8389566579) (lf 8389566579)) (lf 131954281152579)) (node (node (lf 1062952877763674252) (lf 123158725656648) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102762974726246480931749908) (lf 972858889278717972) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 141304291786944) (lf 963864887921655852))) (node (node (node (lf 11208351879) (lf 105565197107252) (lf 11208351879) (lf 11208351879)) (node (lf 466999) (lf 10403037198) (lf 466999) (lf 466999)) (node (lf 1827031) (lf 107763280150566) (lf 1827031) (lf 1827031)) (lf 3195235)) (node (node (lf 14161436819) (lf 7896026213243641315372) (lf 14161436819) (lf 14161436819)) (node (lf 680003) (lf 16846323828) (lf 680003) (lf 680003)) (node (lf 132507057823949) (lf 1071964470836330564) (lf 132507057823949) (lf 132507057823949)) (lf 819749701120606252)) (node (node (lf 88859811120685952352403462) (lf 7896107282434980642868) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939107644646129676) (lf 972854491232206860) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 140204310421719) (lf 112155823800387)) (node (node (lf 1071952929991475342) (lf 15033958524) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 122610110881943) (lf 828744798566744086) (lf 122610110881943) (lf 122610110881943)) (lf 3277077) (lf 123157383086132))) (node (node (node (lf 900799099506311300) (lf 100065759690806) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1548443) (lf 90170355744804) (lf 1548443) (lf 1548443)) (node (lf 1925349) (lf 1098979471933243440) (lf 1925349) (lf 1925349)) (lf 3441021)) (node (node (lf 100615582834823) (lf 1080958476085788716) (lf 100615582834823) (lf 100615582834823)) (node (lf 1026932878448541828) (lf 7305658325498614562824) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132507192058031) (lf 13288210502) (lf 132507192058031) (lf 132507192058031)) (lf 105565197197364)) (node (node (lf 3825606665) (lf 1144037462735044660) (lf 3825606665) (lf 3825606665)) (node (lf 13624729743) (lf 972855590743572494) (lf 13624729743) (lf 13624729743)) (lf 1693418338862694456) (lf 117656066375747)) (node (node (lf 1482805) (lf 1080987069293920328) (lf 1482805) (lf 1482805)) (node (lf 5973401673) (lf 129752439291926) (lf 5973401673) (lf 5973401673)) (lf 3457325) (lf 12886081660))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 123158725263432) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 93091568025198314593337380) (lf 1144024264971616328) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441666201) (lf 9076897045045469675542) (lf 119311441666201) (lf 119311441666201)) (lf 3391797)) (node (node (lf 9597722763) (lf 117660630319190) (lf 9597722763) (lf 9597722763)) (node (lf 2056383) (lf 1062939682415673380) (lf 2056383) (lf 2056383)) (node (lf 1990887) (lf 1062957271447273520) (lf 1990887) (lf 1990887)) (lf 3383707)) (node (node (lf 819738705199775878) (lf 123156846051372) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 15503794375) (lf 9127198728) (lf 15503794375) (lf 15503794375)) (node (lf 16040943791) (lf 129755660517446) (lf 16040943791) (lf 16040943791)) (lf 123158390014004)) (node (node (lf 11745468587) (lf 105565330767926) (lf 11745468587) (lf 11745468587)) (node (lf 130856783528134) (lf 108861181181966) (lf 130856783528134) (lf 130856783528134)) (lf 2089211) (lf 139653010710654))) (node (node (node (lf 872488965) (lf 1144031962760986710) (lf 872488965) (lf 872488965)) (node (lf 9002857885867424645268) (lf 139646433460308) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810587) (lf 7969876235535350530084) (lf 1810587) (lf 1810587)) (lf 3178821)) (node (node (lf 774698310208405636) (lf 112160387596364) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12953559213) (lf 1130512370469748792) (lf 12953559213) (lf 12953559213)) (node (lf 16443547813) (lf 1108016358136594480) (lf 16443547813) (lf 16443547813)) (lf 139647641436227)) (node (node (lf 972861642219094152) (lf 7896107279136445759534) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12101460473106039095364) (lf 129751499767816) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16175186156) (lf 1108016358136594512) (lf 16175186156) (lf 16175186156)) (lf 112163273834572)) (node (node (lf 90673421238059478307602444) (lf 100063880314934) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1089988771729391762) (lf 7231871355800711905300) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 140204310388927) (lf 15033630864))) (node (node (node (lf 4764803079) (lf 1144008873553674284) (lf 4764803079) (lf 4764803079)) (node (lf 135802102669463) (lf 738675560435449868) (lf 135802102669463) (lf 135802102669463)) (node (lf 761933) (lf 91264834207782) (lf 761933) (lf 761933)) (lf 3539285)) (node (node (lf 79724190736521) (lf 139648178307196) (lf 79724190736521) (lf 79724190736521)) (node (lf 141300197744825) (lf 16845946950) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906726059) (lf 134152767569976) (lf 15906726059) (lf 15906726059)) (lf 15033630787)) (node (node (lf 1466531) (lf 819754093865517108) (lf 1466531) (lf 1466531)) (node (lf 1679437) (lf 76971183046668) (lf 1679437) (lf 1679437)) (node (lf 68727329169461) (lf 1153055660864077932) (lf 68727329169461) (lf 68727329169461)) (lf 139650862964862)) (node (node (lf 61026184060967) (lf 1080976073640771660) (lf 61026184060967) (lf 61026184060967)) (node (lf 65426915254295) (lf 9002983966861419020308) (lf 65426915254295) (lf 65426915254295)) (lf 3219847) (lf 105564794388526))) (node (node (node (lf 1122313) (lf 123157383151668) (lf 1122313) (lf 1122313)) (node (lf 106115288703129) (lf 747682760227078164) (lf 106115288703129) (lf 106115288703129)) (node (lf 1153045214564942040) (lf 118758396592166) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3252619)) (node (node (lf 10182981059645083369476) (lf 7527172396562072010796) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1613893) (lf 76974940848136) (lf 1613893) (lf 1613893)) (node (lf 1080994218402152620) (lf 8707836088069808390212) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 1080971124496269356)) (node (node (lf 1035927981061849222) (lf 918833285667848244) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306960629957) (lf 8707836057283482812428) (lf 130306960629957) (lf 130306960629957)) (lf 1144050111280365782) (lf 112163273277516)) (node (node (lf 7583703087) (lf 8855355999663247949896) (lf 7583703087) (lf 7583703087)) (node (lf 135804653068487) (lf 1153022669743390742) (lf 135804653068487) (lf 135804653068487)) (lf 3359007) (lf 918834389206007862)))) (node (node (node (node (lf 1335429) (lf 112159850397772) (lf 1335429) (lf 1335429)) (node (lf 134702591025331) (lf 8855401037858544992332) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311374549144) (lf 9076545771971115532324) (lf 119311374549144) (lf 119311374549144)) (lf 3359031)) (node (node (lf 7453250302387237781643) (lf 139650862874750) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1400987) (lf 137999850012710) (lf 1400987) (lf 1400987)) (node (lf 1925315) (lf 130849266335792) (lf 1925315) (lf 1925315)) (lf 3506559)) (node (node (lf 963870385950048390) (lf 1008905284254859310) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8486466154191170060422) (lf 101164197019656) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17114718383) (lf 9076897071433748742214) (lf 17114718383) (lf 17114718383)) (lf 1144013272338382900)) (node (node (lf 15772016811) (lf 105565331095606) (lf 15772016811) (lf 15772016811)) (node (lf 130856783495310) (lf 118756785979406) (lf 130856783495310) (lf 130856783495310)) (lf 14020088513050675347516) (lf 1144046255204073539))) (node (node (node (lf 9463472261) (lf 131951060025456) (lf 9463472261) (lf 9463472261)) (node (lf 65424767508519) (lf 9372026971011221946454) (lf 65424767508519) (lf 65424767508519)) (node (lf 1826971) (lf 11006509092) (lf 1826971) (lf 1826971)) (lf 3162439)) (node (node (lf 918828891447050372) (lf 131951596798036) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 516151) (lf 891820488761327684) (lf 516151) (lf 516151)) (node (lf 7986798663) (lf 7305793459875714990136) (lf 7986798663) (lf 7986798663)) (lf 95668451606574)) (node (node (lf 972878684850651272) (lf 9371846805035894243374) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 119310502109321) (lf 17180983304) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577896691) (lf 130856380121176) (lf 16577896691) (lf 16577896691)) (lf 117660630409302)) (node (node (lf 103915460010125) (lf 1080987068085960758) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933972254741) (lf 9932505108) (lf 48933972254741) (lf 48933972254741)) (lf 9445881521099197104318) (lf 783720902826508332))) (node (node (node (lf 4764917767) (lf 918829991696367662) (lf 4764917767) (lf 4764917767)) (node (lf 9076653869361651925142) (lf 891797947766325260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 140748628820006) (lf 1826911) (lf 1826911)) (lf 3490135)) (node (node (lf 9731948680) (lf 7527082324569524437036) (lf 9731948680) (lf 9731948680)) (node (lf 1153027620231151800) (lf 129752774836304) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 68727060930605) (lf 7969885260326791331908) (lf 68727060930605) (lf 68727060930605)) (lf 10201563203)) (node (node (lf 125906229502117) (lf 918839889180065844) (lf 125906229502117) (lf 125906229502117)) (node (lf 59928551710733) (lf 882782498147827724) (lf 59928551710733) (lf 59928551710733)) (lf 134706416615604) (lf 918844288233209928)) (node (node (lf 91277957943850287122169894) (lf 131954281152596) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 103367511432038939215151174) (lf 1153055654958497812) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3547567) (lf 1080959577745129518))) (node (node (node (lf 110511187370119) (lf 105565331324982) (lf 110511187370119) (lf 110511187370119)) (node (lf 499763) (lf 10403086356) (lf 499763) (lf 499763)) (node (lf 140752589668568) (lf 17181229094) (lf 140752589668568) (lf 140752589668568)) (lf 3449251)) (node (node (lf 98966248267922) (lf 8855337969871575646252) (lf 98966248267922) (lf 98966248267922)) (node (lf 97926681115943859833552900) (lf 82472499068936) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1957999) (lf 134153572876356) (lf 1957999) (lf 1957999)) (lf 810743601377476654)) (node (node (lf 2617548809) (lf 1080962874132299828) (lf 2617548809) (lf 2617548809)) (node (lf 1062970472097464516) (lf 1153051256375050252) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1144050110474928310) (lf 15033073731)) (node (node (lf 12282405043) (lf 123158724771912) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061571222) (lf 108861718052886) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162407) (lf 1144014370574942262)))) (node (node (node (node (lf 1335431) (lf 117657408553044) (lf 1335431) (lf 1335431)) (node (lf 134702591025317) (lf 1144037464345657420) (lf 134702591025317) (lf 134702591025317)) (node (lf 761931) (lf 1098968476816900132) (lf 761931) (lf 761931)) (lf 3506487)) (node (node (lf 9887797121270128132100) (lf 123158725328968) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1548349) (lf 1098969578946330662) (lf 1548349) (lf 1548349)) (node (lf 8929278100447367282850) (lf 1062968266563715120) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 13087801488)) (node (node (lf 101715094462601) (lf 1008906383766503470) (lf 101715094462601) (lf 101715094462601)) (node (lf 40136939708425) (lf 1153029265873731592) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856946225) (lf 1098997064119550032) (lf 62129856946225) (lf 62129856946225)) (lf 123158390030390)) (node (node (lf 26941055082509) (lf 1008916279908171830) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513271052884082760) (lf 17181032462) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 2089087) (lf 95667713343534))) (node (node (node (lf 10000375941) (lf 105564660236332) (lf 10000375941) (lf 10000375941)) (node (lf 93694038668630720082395158) (lf 1144046255204171888) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056395) (lf 134151425392676) (lf 2056395) (lf 2056395)) (lf 3457357)) (node (node (lf 96216999387275) (lf 1080981568514555990) (lf 96216999387275) (lf 96216999387275)) (node (lf 1040447) (lf 1130522266879852612) (lf 1040447) (lf 1040447)) (node (lf 16040911047) (lf 891813886658396216) (lf 16040911047) (lf 16040911047)) (lf 13087801496)) (node (node (lf 1279072875734794252) (lf 95665833803822) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 972888033719779464) (lf 7305586270103599759372) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16309182643) (lf 1153055659521900632) (lf 16309182643) (lf 16309182643)) (lf 15033958467)) (node (node (lf 846771849111306380) (lf 918844288031883336) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 102762089264516544363790356) (lf 107762072190996) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 141304358772929) (lf 900814493138354220))) (node (node (node (lf 11208302727) (lf 1080959578282000430) (lf 11208302727) (lf 11208302727)) (node (lf 1515577) (lf 1062934733606715404) (lf 1515577) (lf 1515577)) (node (lf 15101321431) (lf 9076626837863919976486) (lf 15101321431) (lf 15101321431)) (lf 3440987)) (node (node (lf 12013707411) (lf 810742499248603180) (lf 12013707411) (lf 12013707411)) (node (lf 565315) (lf 16846258284) (lf 565315) (lf 565315)) (node (lf 132507057873101) (lf 1153030369411907652) (lf 132507057873101) (lf 132507057873101)) (lf 783720904101576748)) (node (node (lf 1026919682161262724) (lf 105565196877876) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 59928551661581) (lf 108861046964236) (lf 59928551661581) (lf 59928551661581)) (lf 8523800631) (lf 123158725681224)) (node (node (lf 131403384938639) (lf 117660630089814) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804250415315) (lf 7305658333195195957270) (lf 135804250415315) (lf 135804250415315)) (lf 3162383) (lf 918833289694380084))) (node (node (node (lf 110511187435657) (lf 963870386016665654) (lf 110511187435657) (lf 110511187435657)) (node (lf 1564861) (lf 1130537656821645332) (lf 1564861) (lf 1564861)) (node (lf 843811) (lf 882806686598234160) (lf 843811) (lf 843811)) (lf 3375485)) (node (node (lf 5838921751) (lf 8855355984270085161004) (lf 5838921751) (lf 5838921751)) (node (lf 918844288368394372) (lf 9076536749378697986056) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16175194347) (lf 9076897070334237114436) (lf 16175194347) (lf 16175194347)) (lf 95668451377198)) (node (node (lf 3825606693) (lf 8855401024664405458996) (lf 3825606693) (lf 3825606693)) (node (lf 8707854107422429315212) (lf 91268994875406) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7852466233) (lf 8322187331)) (node (node (lf 16308953267) (lf 1008923977697640520) (lf 16308953267) (lf 16308953267)) (node (lf 1777753) (lf 118757322850326) (lf 1777753) (lf 1777753)) (lf 3424553) (lf 117660630253654)))) (node (node (node (node (lf 1597579) (lf 139647641436244) (lf 1597579) (lf 1597579)) (node (lf 9002857885867424759972) (lf 131956428636244) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827037) (lf 9002839860469435924516) (lf 1827037) (lf 1827037)) (lf 3473723)) (node (node (lf 95117487743109) (lf 112160387268684) (lf 95117487743109) (lf 95117487743109)) (node (lf 499757) (lf 1269808) (lf 499757) (lf 499757)) (node (lf 16443613413) (lf 16509747248) (lf 16443613413) (lf 16443613413)) (lf 117660831580246)) (node (node (lf 119307280490633) (lf 105564794224686) (lf 119307280490633) (lf 119307280490633)) (node (lf 48933703852101) (lf 9127460872) (lf 48933703852101) (lf 48933703852101)) (node (lf 1657386792662171696) (lf 16509747280) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 109964049014856)) (node (node (lf 90671650296583557193433100) (lf 7896125297933001785398) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5839167571) (lf 9002686729286012026900) (lf 5839167571) (lf 5839167571)) (lf 115457101795695841518534718) (lf 109961364504648))) (node (node (node (lf 13221666949) (lf 963864888458526764) (lf 13221666949) (lf 13221666949)) (node (lf 93696104730989123407757334) (lf 137997836746760) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241820749) (lf 1153055656032239652) (lf 6241820749) (lf 6241820749)) (lf 3244369)) (node (node (lf 11745239183) (lf 15033630844) (lf 11745239183) (lf 11745239183)) (node (lf 12819292335) (lf 1107993268728021060) (lf 12819292335) (lf 12819292335)) (node (lf 15503777959) (lf 12348686392) (lf 15503777959) (lf 15503777959)) (lf 10201235523)) (node (node (lf 319523) (lf 123156980269102) (lf 319523) (lf 319523)) (node (lf 1679563) (lf 7231871351402665394188) (lf 1679563) (lf 1679563)) (node (lf 8389566565) (lf 17181802604) (lf 8389566565) (lf 8389566565)) (lf 131954483134576)) (node (node (lf 8707709974640019669132) (lf 1080973874617516104) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762974726248130400518164) (lf 9932767252) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 141304291655872) (lf 123156846215212))) (node (node (node (lf 13355835527) (lf 900818891721736244) (lf 13355835527) (lf 13355835527)) (node (lf 466997) (lf 16845488142) (lf 466997) (lf 466997)) (node (lf 17114587351) (lf 1153029267886997542) (lf 17114587351) (lf 17114587351)) (lf 3195245)) (node (node (lf 7748434236364146507923) (lf 1008906383632285740) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1614019) (lf 16510050422) (lf 1614019) (lf 1614019)) (node (lf 132507057823917) (lf 1098986069003206724) (lf 132507057823917) (lf 132507057823917)) (lf 105564660326444)) (node (node (lf 100617059360903) (lf 1008916279773954100) (lf 100617059360903) (lf 100617059360903)) (node (lf 100344827939109294114897932) (lf 9395896332) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 135805995245751) (lf 963882476215304259)) (node (node (lf 1071961176664260750) (lf 139653010686078) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804250415303) (lf 10066722838) (lf 135804250415303) (lf 135804250415303)) (lf 3391773) (lf 98965711192116))) (node (node (node (lf 900803497552822404) (lf 1144014371111813174) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 2056381) (lf 90168208261156) (lf 2056381) (lf 2056381)) (node (lf 1990885) (lf 1107986671322202160) (lf 1990885) (lf 1990885)) (lf 3473789)) (node (node (lf 118207768879239) (lf 94566322176044) (lf 118207768879239) (lf 118207768879239)) (node (lf 1630279) (lf 747672310303211528) (lf 1630279) (lf 1630279)) (node (lf 17114734831) (lf 1098987168514834502) (lf 17114734831) (lf 17114734831)) (lf 98966985932852)) (node (node (lf 1333096279248781320) (lf 1080962874937835572) (lf 1333096279248781320) (lf 1333096279248781320)) (node (lf 16040681615) (lf 9529851918) (lf 16040681615) (lf 16040681615)) (lf 206716105588792) (lf 1144031961552699459)) (node (node (lf 29140480991253) (lf 123158725099592) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973385289) (lf 134150485868566) (lf 5973385289) (lf 5973385289)) (lf 3359023) (lf 139650862809214))))) (node (node (node (node (node (lf 1106053) (lf 1080973871396290632) (lf 1106053) (lf 1106053)) (node (lf 93091568025198314593337364) (lf 123158993207372) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709622395033) (lf 747687701318516772) (lf 123709622395033) (lf 123709622395033)) (lf 3424565)) (node (node (lf 11476770955) (lf 15033958552) (lf 11476770955) (lf 11476770955)) (node (lf 1466539) (lf 1098968479434702884) (lf 1466539) (lf 1466539)) (node (lf 1892547) (lf 13288128560) (lf 1892547) (lf 1892547)) (lf 3408255)) (node (node (lf 963853893275631750) (lf 1144037462198173740) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 127008023060679) (lf 1098953083654111240) (lf 127008023060679) (lf 127008023060679)) (node (lf 17114718439) (lf 134153707094086) (lf 17114718439) (lf 17114718439)) (lf 1080962877555081268)) (node (node (lf 11611234443) (lf 963875885588070454) (lf 11611234443) (lf 11611234443)) (node (lf 122059348295822) (lf 8707754993589701623822) (lf 122059348295822) (lf 122059348295822)) (lf 2056435) (lf 131952335093872))) (node (node (node (lf 4630585349) (lf 131956428898416) (lf 4630585349) (lf 4630585349)) (node (lf 1499191) (lf 1080987070233444438) (lf 1499191) (lf 1499191)) (node (lf 1827027) (lf 107763145932836) (lf 1827027) (lf 1827027)) (lf 3195205)) (node (node (lf 918813498284261508) (lf 1144026465739718732) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12685058221) (lf 138001057972280) (lf 12685058221) (lf 12685058221)) (node (lf 15369543845) (lf 140753461166128) (lf 15369543845) (lf 15369543845)) (lf 139651064135806)) (node (node (lf 972878684850667668) (lf 1008916279371300910) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 119310502125765) (lf 130851011411976) (lf 119310502125765) (lf 119310502125765)) (node (lf 140753663541484) (lf 1108019656671526992) (lf 140753663541484) (lf 140753663541484)) (lf 12886237268)) (node (node (lf 95119232770189) (lf 1144014369366638646) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972369477) (lf 747678907372978196) (lf 48933972369477) (lf 48933972369477)) (lf 9445881521099734106334) (lf 131951597060208))) (node (node (node (lf 2617368583) (lf 810743600639279150) (lf 2617368583) (lf 2617368583)) (node (lf 135801968320663) (lf 85221546786828) (lf 135801968320663) (lf 135801968320663)) (node (lf 1024093) (lf 11140464678) (lf 1024093) (lf 1024093)) (lf 3359063)) (node (node (lf 79724123619464) (lf 7379481350381815316524) (lf 79724123619464) (lf 79724123619464)) (node (lf 141300197728441) (lf 138003205521488) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040943819) (lf 135252279214136) (lf 16040943819) (lf 16040943819)) (lf 15033983128)) (node (node (lf 1351717) (lf 1008906384169156660) (lf 1351717) (lf 1351717)) (node (lf 44535388921925) (lf 9395634188) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443654372) (lf 1153056760912593012) (lf 16443654372) (lf 16443654372)) (lf 139650862661699)) (node (node (lf 61026184060943) (lf 112163071950924) (lf 61026184060943) (lf 61026184060943)) (node (lf 47834326425623) (lf 9076770943156391444500) (lf 47834326425623) (lf 47834326425623)) (lf 3449251) (lf 918829991159496750))) (node (node (node (lf 1188989884648439812) (lf 1080962876816883764) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 105565532897460) (lf 1130511268542185492) (lf 105565532897460) (lf 105565532897460)) (node (lf 123709958095064) (lf 129753513033766) (lf 123709958095064) (lf 123709958095064)) (lf 3375481)) (node (node (lf 99516071190675) (lf 900814489111822380) (lf 99516071190675) (lf 99516071190675)) (node (lf 46734412161093) (lf 81372987424776) (lf 46734412161093) (lf 46734412161093)) (node (lf 1080994218401956012) (lf 9002983993249698086980) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 94568939749420)) (node (node (lf 8486322024707295297670) (lf 8855355988668131672116) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793800333) (lf 129751768203276) (lf 121509793800333) (lf 121509793800333)) (lf 1144050111280365750) (lf 1144026463994478659)) (node (node (lf 7583703085) (lf 918844283468480584) (lf 7583703085) (lf 7583703085)) (node (lf 135804116066455) (lf 7969876227838769135638) (lf 135804116066455) (lf 135804116066455)) (lf 3408159) (lf 963870385479794742)))) (node (node (node (node (lf 1597573) (lf 1080976070419546188) (lf 1597573) (lf 1597573)) (node (lf 134702322573477) (lf 9371909871923351961676) (lf 134702322573477) (lf 134702322573477)) (node (lf 123159866572952) (lf 1153012775078117412) (lf 123159866572952) (lf 123159866572952)) (lf 3408183)) (node (node (lf 1155085) (lf 918844285347528776) (lf 1155085) (lf 1155085)) (node (lf 2056363) (lf 11141341222) (lf 2056363) (lf 2056363)) (node (lf 1925283) (lf 135247849717808) (lf 1925283) (lf 1925283)) (lf 13087473808)) (node (node (lf 84122774184073) (lf 864791195690647598) (lf 84122774184073) (lf 84122774184073)) (node (lf 1646665) (lf 9076626821371245559816) (lf 1646665) (lf 1646665)) (node (lf 9372026984762366017710) (lf 1153055658313941062) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 105565331415094)) (node (node (lf 8633859947400709554314) (lf 1144019870683217974) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1071978770662473870) (lf 9002983963562884136974) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 14020088513050675216444) (lf 139648916504700))) (node (node (node (lf 10000343173) (lf 1144046256412147824) (lf 10000343173) (lf 10000343173)) (node (lf 65424767508503) (lf 131956428734576) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728715) (lf 118758262374436) (lf 1728715) (lf 1728715)) (lf 3227975)) (node (node (lf 918828891648401540) (lf 10201563220) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8523341879) (lf 1130512371275055172) (lf 8523341879) (lf 8523341879)) (node (lf 7986798631) (lf 882806687403638840) (lf 7986798631) (lf 7986798631)) (lf 98966986489908)) (node (node (lf 1269907) (lf 1008918478394589230) (lf 1269907) (lf 1269907)) (node (lf 118760746303684) (lf 1153055654153191432) (lf 118760746303684) (lf 118760746303684)) (node (lf 16443662547) (lf 134154915053656) (lf 16443662547) (lf 16443662547)) (lf 117660629778499)) (node (node (lf 130304812884133) (lf 123157517140022) (lf 130304812884133) (lf 130304812884133)) (node (lf 64327403610133) (lf 1098959680723877908) (lf 64327403610133) (lf 64327403610133)) (lf 9408965512754617893054) (lf 810742500590780460))) (node (node (node (lf 4765048839) (lf 95667712852014) (lf 4765048839) (lf 4765048839)) (node (lf 9076626847213796245654) (lf 85221547048972) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8523604055) (lf 7231952430489609371686) (lf 8523604055) (lf 8523604055)) (lf 3211609)) (node (node (lf 9731932296) (lf 810742496564248620) (lf 9731932296) (lf 9731932296)) (node (lf 140750441922748) (lf 14496784472) (lf 140750441922748) (lf 140750441922748)) (node (lf 62129722466349) (lf 108864805060676) (lf 62129722466349) (lf 62129722466349)) (lf 13087473788)) (node (node (lf 810742502000967812) (lf 105565196550196) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 59928820162629) (lf 7969876222341210996748) (lf 59928820162629) (lf 59928820162629)) (lf 16443539636) (lf 109956800512067)) (node (node (lf 91277957943850287122169870) (lf 12885917780) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 103366625961301253300994070) (lf 90170020102166) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3211529) (lf 1144009972528431150))) (node (node (node (lf 84122371432581) (lf 900819991233364022) (lf 84122371432581) (lf 84122371432581)) (node (lf 516147) (lf 16845537300) (lf 516147) (lf 516147)) (node (lf 140752589652184) (lf 9076897053841562697766) (lf 140752589652184) (lf 140752589652184)) (lf 3506553)) (node (node (lf 98966046916740) (lf 900814491796176940) (lf 98966046916740) (lf 98966046916740)) (node (lf 125907840344261) (lf 9002686722688942260232) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129856929839) (lf 135253084520516) (lf 62129856929839) (lf 62129856929839)) (lf 819750800632234030)) (node (node (lf 3825606695) (lf 98964368687156) (lf 3825606695) (lf 3825606695)) (node (lf 990904631520952460) (lf 81373390077966) (lf 990904631520952460) (lf 990904631520952460)) (lf 7986913369) (lf 15033983060)) (node (node (lf 12148170899) (lf 1080973869248577608) (lf 12148170899) (lf 12148170899)) (node (lf 9076770979996205891734) (lf 8707754997987748134934) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227943) (lf 109964048859208)))) (node (node (node (node (lf 1597575) (lf 15033565268) (lf 1597575) (lf 1597575)) (node (lf 134702591025301) (lf 1080976069077368908) (lf 134702591025301) (lf 134702591025301)) (node (lf 778323) (lf 1107975676205858852) (lf 778323) (lf 778323)) (lf 3359035)) (node (node (lf 95117487743115) (lf 1080973871933161544) (lf 95117487743115) (lf 95117487743115)) (node (lf 4094074925) (lf 138001997414448) (lf 4094074925) (lf 4094074925)) (node (lf 1876069) (lf 15838576688) (lf 1876069) (lf 1876069)) (lf 109964250185800)) (node (node (lf 119307280507017) (lf 9371765740242601426990) (lf 119307280507017) (lf 119307280507017)) (node (lf 48933703852103) (lf 108860778528776) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129856716849) (lf 15838576720) (lf 62129856716849) (lf 62129856716849)) (lf 100066497888310)) (node (node (lf 59926672416805) (lf 8855337975369133785142) (lf 59926672416805) (lf 59926672416805)) (node (lf 184725470322764) (lf 675621313334919188) (lf 184725470322764) (lf 184725470322764)) (lf 14093884496544902529086) (lf 98966248226868))) (node (node (node (lf 11074117765) (lf 900814493675225132) (lf 11074117765) (lf 11074117765)) (node (lf 93696104730989123407855654) (lf 1130511267736879112) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1663131) (lf 135250937036836) (lf 1663131) (lf 1663131)) (lf 3490125)) (node (node (lf 9731956875) (lf 117657945735254) (lf 9731956875) (lf 9731956875)) (node (lf 12953575607) (lf 13154607172) (lf 12953575607) (lf 12953575607)) (node (lf 16040911015) (lf 7969885253729721565240) (lf 16040911015) (lf 16040911015)) (lf 109962102767688)) (node (node (lf 188431) (lf 1008923975952810030) (lf 188431) (lf 188431)) (node (lf 118760746303624) (lf 7969669056758351577100) (lf 118760746303624) (lf 118760746303624)) (node (lf 9224480056519836713138) (lf 130857722298476) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 15033983168)) (node (node (lf 1062952877763674276) (lf 109964048367688) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 102762974726248130400632852) (lf 9002893894868871446548) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141303419248833) (lf 918828891647868972))) (node (node (node (lf 13355786375) (lf 95667713179694) (lf 13355786375) (lf 13355786375)) (node (lf 3825655861) (lf 1130533258238197772) (lf 3825655861) (lf 3825655861)) (node (lf 1843423) (lf 1153022670817132582) (lf 1843423) (lf 1843423)) (lf 3490139)) (node (node (lf 14161191059) (lf 9371756731943835041836) (lf 14161191059) (lf 14161191059)) (node (lf 581699) (lf 15973179502) (lf 581699) (lf 581699)) (node (lf 132507057873069) (lf 972885277557784644) (lf 132507057873069) (lf 132507057873069)) (lf 878297596391964716)) (node (node (lf 1368103) (lf 7527172400960118521908) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947140) (lf 8707754992490189996044) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7986667575) (lf 109959484866627)) (node (node (lf 855780147877691534) (lf 1144031965982212182) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311441748119) (lf 91269531746326) (lf 119311441748119) (lf 119311441748119)) (lf 3211535) (lf 98965710864436))) (node (node (node (lf 684626317392527492) (lf 123157517369398) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1548467) (lf 10403102742) (lf 1548467) (lf 1548467)) (node (lf 106994141370981130044981282) (lf 12348489776) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391869)) (node (node (lf 100615582834835) (lf 9371864818334892130348) (lf 100615582834835) (lf 100615582834835)) (node (lf 8412634141899923931268) (lf 1153011673687425032) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132507192090799) (lf 1153055658179723332) (lf 132507192090799) (lf 132507192090799)) (lf 1144009973803499566)) (node (node (lf 3288637449) (lf 1080987067951743028) (lf 3288637449) (lf 3288637449)) (node (lf 1062970472097415308) (lf 882783596853985294) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 206716105818200) (lf 139646433132611)) (node (node (lf 16308920467) (lf 8855401035659521736776) (lf 16308920467) (lf 16308920467)) (node (lf 48934106603593) (lf 9002983967960930648086) (lf 48934106603593) (lf 48934106603593)) (lf 3375405) (lf 15033958544)))) (node (node (node (node (lf 1335443) (lf 123159664787542) (lf 1335443) (lf 1335443)) (node (lf 9002857885867424759956) (lf 15033401428) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810643) (lf 9076626836764408348708) (lf 1810643) (lf 1810643)) (lf 3522875)) (node (node (lf 112709673787525) (lf 963882480644571212) (lf 112709673787525) (lf 112709673787525)) (node (lf 8389107757) (lf 2056240) (lf 8389107757) (lf 8389107757)) (node (lf 15906676933) (lf 2097200) (lf 15906676933) (lf 15906676933)) (lf 131951059927107)) (node (node (lf 119309428007061) (lf 1144019870146347054) (lf 119309428007061) (lf 119309428007061)) (node (lf 44535120437257) (lf 1098953083654373384) (lf 44535120437257) (lf 44535120437257)) (node (lf 1657386792661942320) (lf 2097232) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 109964048269379)) (node (node (lf 90673421238059478307651620) (lf 1008918478931460150) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16309215443) (lf 738671705970737172) (lf 16309215443) (lf 16309215443)) (lf 141304358953199) (lf 112160387760204))) (node (node (node (lf 13221798021) (lf 123156846280748) (lf 13221798021) (lf 13221798021)) (node (lf 101717107957927) (lf 10402988040) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369941) (lf 1153056755543883812) (lf 8389369941) (lf 8389369941)) (lf 3375445)) (node (node (lf 11745222795) (lf 139653010358398) (lf 11745222795) (lf 11745222795)) (node (lf 17114325175) (lf 138001997496390) (lf 17114325175) (lf 17114325175)) (node (lf 1108016365720617126) (lf 1098979471933440056) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 13087473748)) (node (node (lf 1351843) (lf 1144037462332391470) (lf 1351843) (lf 1351843)) (node (lf 13758980235) (lf 91268860657676) (lf 13758980235) (lf 13758980235)) (node (lf 8389566549) (lf 135256305746036) (lf 8389566549) (lf 8389566549)) (lf 12886237308)) (node (node (lf 1062952877763625100) (lf 109964048695368) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1761367) (lf 1062930883168305172) (lf 1761367) (lf 1761367)) (lf 1157564758318907584) (lf 1080958478233501740))) (node (node (node (lf 11208417415) (lf 918833290231250996) (lf 11208417415) (lf 11208417415)) (node (lf 106115288719541) (lf 1062934733740933134) (lf 106115288719541) (lf 106115288719541)) (node (lf 2089183) (lf 108862791794726) (lf 2089183) (lf 2089183)) (lf 3285391)) (node (node (lf 1220629) (lf 900825490133680172) (lf 1220629) (lf 1220629)) (node (lf 1630403) (lf 16846340214) (lf 1630403) (lf 1630403)) (node (lf 132507057627309) (lf 1107993268392165444) (lf 132507057627309) (lf 132507057627309)) (lf 918828892922937388)) (node (node (lf 819750800901554310) (lf 8855337974269622157364) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130305886871749) (lf 1062926485121794060) (lf 130305886871749) (lf 130305886871749)) (lf 140204310323415) (lf 963882483530252364)) (node (node (lf 1071961176664227982) (lf 131954281250928) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441649815) (lf 1098960780235505686) (lf 119311441649815) (lf 119311441649815)) (lf 3440925) (lf 1144013271063314484))) (node (node (node (lf 900803498022609030) (lf 109964048924744) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1564851) (lf 882795697320525860) (lf 1564851) (lf 1564851)) (node (lf 1876163) (lf 140749836845104) (lf 1876163) (lf 1876163)) (lf 3506557)) (node (node (lf 118209782161559) (lf 1008923975818592300) (lf 118209782161559) (lf 118209782161559)) (node (lf 12027736542807803314182) (lf 91268592222216) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 140203907735727) (lf 140750776565830) (lf 140203907735727) (lf 140203907735727)) (lf 963869282075697204)) (node (node (lf 1333096279248764936) (lf 9372026952319524274228) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 14966907023) (lf 101164599672846) (lf 14966907023) (lf 14966907023)) (lf 206715971371064) (lf 15033401411)) (node (node (lf 64325255864341) (lf 1144037464077221960) (lf 64325255864341) (lf 64325255864341)) (node (lf 1549287205854937160) (lf 135249997512726) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3408175) (lf 918844284810657864))))))
set_option maxRecDepth 524288 in
private def p25406 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38be19e838a9c5b085c0764e2b890e12240114e2986d20bda713c36706c210e232dc3e3087111de339865b08ed389600c80ac82cb090c0b24e2387e2138a710c0bd019936ee1c080cc8c4f36ec3134e1f8282059270ec5690ad612cc1ae4e1b9bd20f6e245850e87af0f6c1eb84389c3313941f8c48b0a8d086616f832904310fbe1f7842707e1385e05b80ca9c2b128c1b14d5385ba354a709c1171c23014c03e42518972015c186424f849e09fc12840a9805a031405445d98cca1762707c491090a0f7c18642258016001c0824221844a09dc1104e0d88b60c0c1f44d8b80c6362a705c45708d5364e22f84fd0b4d042e1608d928213042c00981088a9f04fc01b814e8a970cf41c344eb8a9e11f42a544e789d611ec2734e098cfa17ee33185fa9c0f15042a189ce839f060c0e74e05810a0292701c4ed0709380615e82489bff124c0114dfd88f211ec2874dfb88560e1a6a8c1cf0b0635426fccd1b1a2215d465e4df78a5a37a26fac085018502a604280a89be716142de456d8a5a15322b4c569090a15b26f8c14102cf12ec0b34def889236fa6f6c2b91b2d37ae20e8421070911be16e844905f511b6237841d08d9187e13986230c3d184633686109bd312cc2cf85669bcf0b7425182fa9bcb13f42de4de38572143a6f0c131014d377e0a181870045377615c82c89bb702ec0664dd989620bfe16b82fe85e70b74179430185ae013c1804dd785ba00cc17d4dd583da0a4a6e9c5710ade33026e8c03d01d537360a084b70929168e2d182c50b75370606c83d7074936f622b83868fbb12dc02a81628faf36f43ee853f0fad36f62a08543103536ee33985ce9b73163431c4da7830a075a5d0c2a51b4d2cfe02883868c8719ec316c66d0c8514c628680c3070d0d8e16e832d043300cc17c40af892a161c29984388137148c24e84e309ca026c1b4835f06ca02bc2c28db906d212742a78a5106c62a0410c836b826629b21b1c2a7051a051c0da40af8b7616e42da8dc108c2153c2a380af05060a341528dbd1add083629885468137127429184e301360dac10685a309ca0d8c0a18279030a06a419e862c8cd719ec2bd85c78b8e19aa59dc1e502b2311a316c36f089217042a785470592097c10b848502c22e840998b47167e05a459d42eb85aa0baa2c6c6710c590dae212843706dd0d8e04d820d0b46161424e852309c613941b1849d035e0a4c298820f0a910d8e0da82a51b421702051c5810b19026e10685a1093a148c27184e5014606c41b1809b06d636ec2d0812f0a8e12442498dcd0045373e0288057070d37366e28dcb953a2a040b48a8e8b1716042c54dc580b6371a106c20d0a46127427284e30b7211842318dc5025e04c4141828d086e0dbc0518547090a1244249850f004603040eb8dc780c60e1a6e2c5230b72118c2308da1093a0d8c6ddc547015f161c057420d8a461274271820d0b7211246e0420d893a148c2d085a3041a109423385c10a9e09ec1648d6d042e2b3c55b8dc514d908362d185a10b0a148c24e84e509c636ec1b1836b035606cc23384390526170429782c9041a15226ddc5a30b0a127429184e309ca36ec24284930a62367c22485c10a9e0a946ac829303520b246b6821704be05846e38dc998ca324c0b48c2e9b8f2d446e28ba197522e840b48bac96a32ed40998b509b8b0eb44554dc3830a0a4a6ddc49d0a8d36e624e852306be0d946dd8dc10b4236e26e0c5b91b7f115c2334dbd842a06d26ddc5231b7611842d085b89b7712741af83651b73151c057c52f087102ae0558009015d17162c2845d0ac216aa20ac29f09a216421aec4590b890d661ac841506b917162c285b505a70aec2d640f19b0e17a2076c0ed001603c2168c13f0062129410a815481030b4c13a82d080ff0204003807e8b8700f417a4005800a17142e14db7992631dc2b98c9c9b6b0b042d74db3828209040b24db1849a07b4077408b811607440614daf83da092a2d7c5850b5d36b616e813f007e008a6d5c49f06ca0bca6d4c49f06ca0bea6d3c18503693696253803f05ed368e296856a811b04c40464da18892367e19e836e9b3b12ec0b24d9b8282059a6ccc48b0a91365e0c281dc9b2b14341c54d938b0a117c28685ac9b23050425e81668cbf16cc4ed462b8c5616d42d889c48c5728442d989c28bb718ac32f85da9b1f14b42a3460b88920dba2e6c5cd0c15363633986269b1712f40b246478d0a191a2fcc6790bf1362632386850ce9193632c864c9b0f171c3254d858c9a196430a4d69854a35a22d4c5850b51360e2a0829b0b1d36060a48c129aff13042724d7d8c0e19b433d46838d061a143014d7b830a07626bcc4790acd35de2e5867e8cc312cc2b345c98b9219826aec29d1ab935d66a586749ae71a1c6b8c6771acd35be15282c89acf0a646b34d6d84ca35226b5c143028a0a4a6b4c185037535562c08d549acf160422385410b1d177633c85dc8c0b19e43024d6585c20b8c21c4d6387f20e741db4d61873a0f426afc4cd0341357622384cd0b21356e0f68d59830a0a9c1494d5783d608e26aac4470b1d354e25182f88bdb19c42f64d518b361a2c300c6630c0117f634285fc9a9f034c01146778cf219da2f2c6850bc9353634685eb8cb217aa6a5c6850d05352615182c88bc30a9c0db45cb8b9617821a0c3410709) (q (ReplayFast.packedGroup 6 0x12742a48d498916138a5eac2b704be352257dc25d12bd2bae01d814e95d30ad409d859901e6013e2a8824c809b05440a78479000e058a021c2b704c60b32020c0410086013c0268ae88087010457d804b15d501060208043008a2f5275dc03102a5353e02c8d4e8c7b016c31e4eb9894e00fc0a94eb7806e054a75ac00702a93ace01a80ee9d63129c01f8e769d5f054c756c1631ab6387a755c64907990d9e1b38ea980720bd2753c4a7007e0bea752c2b71ad93a8e1ef83270cbd0f66253803f05f10f4e1ec83d308713a8601e8d5286ff0dec1bf4e9f8426055274ec1ed04993a6e25e81629d330edc316841a9d2f12940aa4e9583da0af41264e93883a0fb2748c47902a53a3e07c80dc9abb014c6ae4e8d806206e273bce1f02c605546ad81529cd3129c0aa4dd9854a0b246c5c281037530ce01982f4984b00c40a74c23865601f25b8c009018519b60628df486ef17042dc82c50b5d0dc61b8842106ed198e25e80bd02c518f60ea86728357098c1644047808e2dc20c7c1ab098a063a165c2b7059518c6014835108e30e5431d86391b1a163423845f183da086a257c4bb02c506360c68494884f0774143818b00460374122c427085e0e2a04dc0dd0045011e023809b048a015425784b71c3e090473b409b808e18c460d8c13013617c461b409b8cda0cb46138c2d048a012418784ad0ae20bfc61a8c390c5e18f4331809b184630c41a783948cc712bc1224631985e30942f8cd9d1ced17be2168437070d12be17e8388848b19b42578244831f021c0c744af9856011c2578e4d1ced12be6128d8b1ced011e5b88c090cda0c3c0238dd90c6217c425880491d1a304c0e186631ced0e6624f8e68808f30243368047048b30ac1958c2e808f39dc33c80471d1a19b41878c13038604246168227048a30dc257856f027a30d461c85ef0c7a0e64611809b1865198e331813c9d1b19e408a8e768c5318a41ca4e8b8a66395a744c44906d93a1e03e8e85805a032a741c50102c53a0602a807a9cff1fac07a88209cfb050425b8e1f004639ee0f980dc8cf319e460d466d8cda2dc2214c42908cd18a631e86288cdb19b473b4e79893e398a6c1c03300ae360a612cc25183539de09b8bce88e311c4175466d9cee014c336800b020d39de73c8c2d0cda002c0198e77022e01bc32c88049cf319b40058053020e014c7328c2d0cda002c0198e77022e01bc34288049cef014c73b8107022e30ba73bc31d184d357e6af8dd89ccb12d41864d83861a11e417c4d5f9b720e62336c66d00a6306c6aec11500f930ce28b8c329853127c17b4c258ae630da611c5191861305e213842f070d30462db80808cdb014c616807b00fa384c06586790282367432f83890cb212dc0b18e1f0a0203dc611866d185e27d43aa89fb0046025c47581e718220f0460b4c2385ba008c04c82f48d0b36fc22b8e708cf3304c0b78c088ce712dc0b1466d8cda30a41888c248cdb0c7418b8c228ccb115c2a54663844e042232fc4bd061919666df84571cc9026e260809a8caf0a7c6af44158b0210522c9c5b10cbd0bb62c0859285d30b54174415b85aa0bb209ec13d02b5165e2c185968b3b160c2ce45998b06166232ac5811ab9188e2c08d828b1f16042c745918b0216422cdc5830b35178e31185e28ca7196432946378cb218da31ac6630c69181e33686068beb19b42fa461b8cf2186a30cc6790c31194634286508c1b1a14306463d8cca18f22e9c6730ba5106e32a841a8ca3194420d46538cae106a30dc653083509ce30d82728c3b187413946198c3209ca70cc49d1c3139d624584e49c1f0184707425185be09423eec1410fb937061718dc09b2716146c94dd9809e37622e1c2dd0b8539ce15c8d6e85a716141694dab85ba36aa6d4c2dd1b5136ce02f8db28117016c04540dd825e037229bc5870a6d063e0a1818e8b4f16142d345ab8b0a16aa2d6c5850b59058e0a0816282c305040b04155827e05520a8c13f02a1054e09f815282bf05040af42f585ba0bd217dc2dd05f50c3616f830c83f305140fc43a585c60e920a7c13f029d35561508d5485ef0b7417b4d9d80be3672722c45f1c8919c625c86708b8b0afc2e24d9180c636426d2c2dd1b4909ae1438281049506fe13482a304d506e60dc8279037d39c6210838a9cdf037c0934e6d817a032a735c32b05be0f741284e698982138a733c41d1ccb10841c34e29893e38a26adc2bd1ab5188602a81648be318842f84e63867a0dca72bc4b31cad3986019832d1c250d0626083409b3b05041238d9c9cbf10bc1f94e5d8282090c25d81609cb70cf41c2416582820592320c6790c81396606b84389caf167c2b2416780be050412381669cab12746c74e4d82823932729c0bf0045394608c840c9b1705041238d8a9c9f0f34325c41b0c9619b432a4e4d8482362a725c0890871059625d81649c93155444d4e458a1a36d232dc11b1c890f961f2865a86ff0dfc21c467185be01841f3830c8cbb19cc32e438d867a10e21c4c38908520e322eac6710ba9391e08e8e45805e01f2721c5b11c8311642354e3f817a01fa30bc6850c2e09ca71ec2bb0b660b3a71dc52d0ac903960ff83b101c911c623882fe9c73120c2714e378282362a71ac10f00f90be616e82f89c6710bc21483e89c630adc1248277059138a616e80391c51) (ReplayFast.packedGroup 6 0xbb220ac44308293d9619e836c832709c40c982049ec7140405e838a9ebf0fe429f857a9eaf0e741fc83d09e2718b41db4ecd86863d5a69ac15d1c01248e2758d3489af137426b84948c1301bc067452d889e248a0d5c2b703550e6e05e81d682231824088887f13761fbc1cd89bf136e110420189b9073a0fd429f8cbf1dd2270433a867b08b2191c3168d61076e260406f80e3057e252c15381ed043e086c25285470a5a16bc125824d0c7a045c0664e6f8b6211643238d6113020afc27e85ac997f114415a85530e433b34774439b8fde26ec799839b137a2ea44e082b508a626fc15084470b1e19d46a585991daa15442a98981137203fc22a8f1287373ccc4df82a1088e163c33f85cb0cf618b433a85e50a221c8438e839b08ae36fc236841f089216ec4da89b71ec224641588f5f016202dc05d8e6f13723d9407c80ff00462604037812d01be03a409a83bb129613ac1a88259197d39be22883f902760edc0798e6e9ebf36fc20f86851cce3d8c732806900c204aa20bc44908cd0e6e79989bf0542111c2c786750bca0e6c20b8f5f13721154288846d0b763d8448c82b11ec602c405d813b01e63d961f583ed0972158470f898104b605646284f6388da1154390871d0d0a19642cf830b07da03e40658f59813a3d627b0c185017a143416081dc9ebf0e744db4f5d8c7a093a7adc4f30b353d6604b80229eaf02dc0464f5588da119c22c85ba9ea70d1c1d94f398aa23ce27a8c49f05f13d3e0f58f4d8a8a3ca27a5c4531da93d2631b83569e8f028406741118c123ccc0884f438a7e26da799c9b70a7e26fa088c60910fe3ccc7a189bb022235544df41118cea191c6b0867b0b8e36fc6d58453022136ae33d85c70cea352c76a8111822227025d4c5b108d904464df89b7089226d420e841f044e095423685b1137a132c2bc857f0aa2155c72289b91232057c1f6815918ce04445d48dab075a316a6b0c3f5080626e44db845101ea155c6b04f438c123d0c43f4f4583d63ca614d8f2884730ab422882389e871fbc6edc0691bb508e607a8557027608e430885e89e83128c17b4f3f896e058279ec0f501c62e72771c5550b323b8c2bc4f3981fe0fb2799c609137621fc79c841f083a3cca79dc50103b13cce4c089b7137e09844a584eb0a8a09844a580e31792326c799811b022234bc59483f902e226e4634824307d93ce630489bb10fe2604130894b1e6636fa79bc16d188d3cd60ae80b903ad3cce14c825507ea100c08f8121137226dc220854301c60e745d68ae7076e05dc32285cd04113bee2f186449247154c2cc4609854a3bec49182bb1dda38f41648d6d04aa098c30489948c3313ac64d4609855a27ec4ae89fd053607ac2c086090302061430c89270bfe183c0ac81e51e5f08d409b81ca8c1327f44ae84470c1227b2491c9231df628144ff8f3304c6266c156826512c6098c4cd81eb04aa111c1508581054a359c33a861703023cba799c2a51ce60b2449682b71e63266c788cc111e22280a797c60913e53cb60da84a102a93cae0ac8c6c9e53081c303867b0b1d3c9e15282ce9e4b16e40404e1b8966386a790c2a51db9248e4918efb1e42098c132899513fa3c8e2298ed50d0e19dc6b3895c9e430a9416482b7132a27f42298ed50d0e19dc77489ec9e3f14e410f49f982b208da491cefb124627e278cc1eb0aaa056411b86110d123b524fcc2a500860204132846d0b2a100c08c856909d627c64f889939dfe351c2a98555132527c64cc896113f227c42aa80f50a863012491c453056a3bec2db892304c6099478b8f190b36166427684f30aaa24446f680bd0fc53c6634386771df6248c131826504aa3c644b089991e3b1a242e385550af23c6e2a189f09e333bfc6aa4f179402265c4af8d731da9248e2db8453054a248c50082c9056e265c76a86870cee355429f89ee924739cc22982b51246166c2cc84f30aa2154c2aa8457124a244478ac0ff08063c4e1f68f07883e36fa491c6870cee3c1c739892b1aaa14fc4914f07854a3c1c16482b713323c460f2825b18ed3c1e34386771e0e0a84223859109923762784c0df04413c1e04786870cee177415282c904fe3c3478480a1054235546b38447026a14e478387d29e1f100c6df4f0d8886132c785c2a10b213c2633b85dd1aaa359c1508447026a14e44ab8f0781be087a782c05b00453c0e201830b01fa0fba77fc53f0a82256277dc8951dfe225c1528eed11360ad4229879d054a3bb444d8efb1132166c34386771e06355277dc4ed09e63bec4254f038a7e2242780c6010c253bfe44a85b708da226415285b7059e0adc43783f5182238f444d845311220954724c53f113639247728ed49dfb10fc3114efb817a37b277cc5b71c15182614d854501c6081c30486070b9619ec09a82ed011e13240dd4ef78a823bd60718bcc9de71a1c33b86229de3088c14381b69ddf0a040db4eed857616d41674eeb887e14fc2c74ee98a7e3552773cd750b1d3b962bd8ee38b8e1a22770cd751da93b7e31683b29dbb0ae41674edb8572077276cc39d07993b5e2ac85989dab0abc2aa85989da707ac30b4ed1852e10f40498ecf81c604d2766cd750b313b2e2bc85c70cf53b26018807c9d8f193434646378c6e19fa762c4a502a13b0e33d85c70afd3b065c6813717e93afe0998bb29d7b))) (q (ReplayFast.packedGroup 6 0x6ac40348c781621a12403cc11132d089e0e08427022208a414a82030d7209941138c111e22231c47646b9857616d435c48018b6e11b211cc40308d9080e088842704520a5440082030b6e3b7477681ab18220b3c2368255023e048408c82a90806033406780b1011e153c40588071216244411c89249017236446588e9047307ac11c4807830615a40f0880712c6256c4a0855301ea2f82403c29d029229f45cf819d01c617dc769899084070a544768afb12be0a740a482030b6a280c22981ab1e2d080e0218edd08da265c4948403055a05640f589ef13ee038c07a8203046a183430148018452201c400880b084e044411482950b6e010c23684030ad2202427589929003109c08882291f060a52341c4eb183917fe275856913e2202a14ac8eb0d0609dc13a8295054625744fe8801132a098c040826313f616cc6b389ff0cea0ad422985fe900325742a08581055a09640f58f2313fe27ec0a48447040a180c30386170cf6060c1768927099213fc2d985268d0723ac0d588010d060204167825504ca0aa415c89ff132a249c4ae84531e311a0e0d5868305720b144ff8995124e231e2aa825b03c2056463e8c41100b12ec0b0468383560b246b6825512ba0a5c4fe89ff132a150422981eb029208143418ed49007150478d48019c7a27ea103c545040d1f4e1d080dc8bff352c2cc85510aa6093407f89f4845308a42ff8804834b0a5c0f381a4815302a41c5475388b60c2c2a545ff8452109c08887b50bfe0aec2da86b910120a7426686550ea61f4a3ffc8010fa6178c3ff45ff8452202c213822902221ed42ff880904c6114c15a86550cea352c2cc85510aa6200c20180ff1e0604ac09387e3805e01ea2ffc2290bfe1f8a0d2c149034917fe229811104521ed42ff8ee10ca917fe11488088bbf114c15a85591a9908a621381110bbe08a447785ff11e20aec2da84590b56154422386b911961504311825d1d951ae61518265059917fe47785ff118e13cc6c086870cee3ba447345ff88a60ad4477884b1196150412e8ee311b2098c2758cc48463016c0af422993da177c35c80431dba08a42ff8231055a0ac448845ff8bfe17e4705844912560a744f381e30306133c04981a084633b7411884ed06ba24ac2798a0484633b74495899903c6060c798422993da1ae476e80430bbe08a47b98efe84530a7c26685811dba010c32a86750cfa1a042fe85fb1dda266c49682ad03c6060c7b5819f0c3e024c0a381e903d627a44b1844904ca086c7c6846d022608c41148be48d7327b42ef85b50d721a1c33b8f1d140a0a7c77589f29ee71a1c33b86549e3b1a1c33b865503560ad4345860113323c7449581e3030613cc798c15903993c760d58999109637744b082551e391ae62ef85b513da1ae450282b508a616642aa81ab13311ae62ef85b5099a3cc41328263058a1ae46c08eff09da02f40ef8f719c6e0e2235cc6b712c63cbc35c4f318bbe16d44f68ddd1e612fee338865f04952e465fd813717213c4e789867a9e6306ac77f8f3112593bfe2298d811daa13cc4884ef789e63602724c0ff0499360615a84530b3527b62ef89ed054609d413b80810b6a14440f38f7718ee25844b1825b099a195415a84531282325c33a84e70bca352c2cd8ae909da02c46bbc4571c5d27b6163879c93c7079c35c814f0a9e00ec3aacb4702662eb22efc5df0eaa23aa3cec1e7193d1d56151895d052a27f426686550ea7150433d867d0c0e17ec12e8f7e8bbf23ac2ef84cd13f9177e2ef89ed1bba0a7449387530eaa278c15881e303061e744ff89fd0b02195433a867d1ee6185c2fd84ed03d2067c0a38149067a117c4ae838b043602ec05b80e701d2008a3cec1e30562114c3ce49ed84ca098c4ae899503d6052414b825513fa19542a08f849127181c10245df93da35dc4ae85431da2038c44985de9aef212c49381e303060a7404981a10bf619f477489fc912f19ec449c60711230a5c0a4825d0411223e1a1808c90df12840a9485d888e13347be484b857235b22f1c29d1da215142f186811ecd0f6e24283da906f110c2c8479d89e6166c7b8868a8d73079c6c046b783ce325a213c89702221e7444a885d056a114c41b86b70d72226432a86751a96166c2cc8ed509da13cc2a9886f1096224c15b80bd17aa077c06580cd07121a14076815d005a0f7c213485d912a225c0888837113616d444c84cd0caa19f433f85fb0b96382c14e8449111e22440498ed11ed6217442582a31db9225e0888895112e392441b889b053a3e0471e8e431132223c151843b09a2217477f889105da35dc7684e4988a6165444a85b708da30441fa82551dee097c43788991c92224277bc85d01da13ac44c8ef711213e463358d549a9b03d42ce8d4d027539062da8e409a8f15046a34f8f857224a27c6c1cd09da13cc70589ff08be0b4a7c5c05f02bd3e2660c8ca31e5f12840a8461d82b20ab4139861d0c22180479741cb82b2072a7c3c4491c1507f60fe81349f0b35f41024f8389fa0d727c0c4491c85028e266829f0a82028c33d867d0c0e17ec7bfc1e70292067c13882049efb3dcc2c8459789e6165a7bdc0bd03b93de60f5825904093dde0f38f7584ba31da7b9c67d1ee3172428e4f6f8cfa17ec7b54f6d840e185c3014f6b8306078c0d04f69829208127b3c4d10886) (q (ReplayFast.packedGroup 6 0xbc1b5490b9216008a473c02f01dd1d2e564809105d2050421b812f085a04c43a5803112ad1d2e54e809105d21d2c21b84250282189c1b7828d04f60a0c0da894b1d3607745288ab7017a239a4abc02311d70b7c1c2474b83221d2c3a6c03111d51d2e528819515010ba61748dca8c4f04bc09882dd0066008a2e7c311156d0ba65648131025e36b421b842506de04fc048803100460ba45288131025e04fc01880231b5a2adc1a883110d321d3403a86ba85d30b7c048827b050629345568351026629a435d872502360b22070c13f0062008a048ca9d132610dc09784250262294451f8ac91586009418c82d7008a25843138195150204fc6d6836f06662adc3a5874d0122008c01d8a6d01c2173c03340e19b1a001407082e88c4f294451f8ac9158625840228319004a10dc0978425026205dc540813f1b5a0dbc1998ab711ca1d34011803b029629b44ab80e300ce189c1744961825e04c41a88961156d264e54e8a3f14a204c409782df12ba05040118177150200ec1b54991836a139a4aeca9d12ba28fa4b1c17b155125866d6892492bf09ec14182c8866b0cd4054495d82e22a3a3d6c0930f59256e19980a892b3122c274494b886e10b41c24941825e03aa496c12f026212446ff492b825e04c47154929862202a248cc48309d123b609782830512041c0868119049523a619180a886eb0dd454e48e786a21eda1bac37515a50256041809486eb09ec14681bb11ce23a44768a51033210dc212837506e628ec1a9891886eb29440198ab7084a10dc0198375005e00c40cc83550266298c535851911ea05a453284b71d0523b64768a50924b05dc54048ed886e10941b9819900ca09ec14681bb11da246606787b691db0d4c56448e9924a2a044748177147d23a65288425086e239c019837504f60a340dd892515ae23a401988ed0a2a2462492c8e70076249452c813314e124962128437026204bc6d6837504f60a340dd8a510a2a066455b83551233149447a48f182ee290a474c8f111d22952478c19503322a12473c27b051a06ec21b842511ce2a84523891906e629ec0cd88f106a62a6248cc27b051a06ec4754911885a242e16f838691d704bc098890a91cf239c13d828d037623ac21b842506e629440978131033223c447783531b5a2a2c0b48c2c9217054c09f847f004523c609781310dbe1b8401148ef91de0d4c1a78a4891df293c1aa8ab091cf09ec14681bb11d604bc0988a9311ce008c09f88ee91cf09ec14681bb11d62a4c47388ef82d22a12475c437025e1094098814100460b7423f837511d629544778153150923be16e8abb032a1b841a88acc91d7109421b82dd06ea23ac0cb86e114a20b74476c35506a62ac2475c47f05ba23ac0cc86e106aa054c53f48eb82a6291236bc12f02621b5c36a802291d3065c52248e788fe054a46fc4bd00c63ac246cc4d509b61252263c589098e10e2465c1430282075a405c18b03b9202616e82e106d9200e24284790a990c1e183832e8fff116c72f838e8fdf336458e831519f50ea618f8b2c840702ec18583888153080c43f8203015226ea106c20d04350d1e20e84211ec508266be8208844f12746cc84e483bf11742d541db83be0a040ed4111817a14040ee40a98406044411388df053a200c21d8449136a26fc4db858109a202a41fa840308c626e4228839d1e6632fc17689c10cea19ec73786510c5a139c1d983471a4502a63f788df100610ec22489b5137e26dc26880930842107414e846d0ffe19f433f85fb0c6a172c09a80df025a01bc17a83a901520eb448c8f63137a139c0f38c84875b07840c181a081530d1c1d68d1316b6139c29180a8875326d446f89bf09a216041ad83ad0752194c22989c11752139c6954803900636fc46f8093088a0a743f78403136e26e41ce8451137e16042688cbf0a7e270417684591c8619d433e89bd0ca217ec19d8f6b123202f46ca4803936a200c4df4807811e0322401c7ef1e1e26e422888df0b02111c3ff86750cf618b46df83f5136e0e7465f853f0ca227041db83b30676390c06f80e305ca252c305836d013e386443782208fff111c14e8f430b1d1ed62d8842789fe109a35bc5611c91191607985ff816204ea1d3c3a70ca1109e16085ac852b115478a4227840604441138261052a237c4df89811382109c22889b9080636fc5d48449137a139c26686b6884f26fc2138d61136e19242e6c6771dd1109e22c89bf11be2ea44de84cd0caa119c2248f331b56139c4da8011000e024c0568b66852b080c113826108a626fc4c08ed50d0e19dc7a18d54845319142e68890844f0954101811111be252c4df80a3137a08a422482268453390c78789c1137232fc4db422791be252c4df89b50bc626da101c111084e08a414a82030546089c2db880704c6200c2368809080604643da85ff1f021ffa401c25508da100c08f8121023213ac06680cf0162153c405880312b225844ad89410a7e03d45e88aef02ee2f7a401c4030292200c5e88ba301c6264407a89ea900f044421382290406089c6088294844f0a8c14a88ed12be280412e81490a82089c4f784eb01c630745758bb0844f0a8c4af8263058e265c2368403023e04644f784eb1e7a27da101c111084e08a414a820304ca089c6088f8f1ad9089e213811104520a541018265044e) (ReplayFast.packedGroup 6 0x388e0dd81b7006e3a5a6ffc037006a086a554cdff155226c26ffc5550aae28aa6f0c5551dc935f610f803b043922566be8031043518de45583fd11290d661ac86370829372e29f8ec29b8f13445084dc58a723c226d6c30314d7116c535456b9ee2076a241c48b090615aa6d5c4cd0341223e0c5888e9b33050c0a081d89b2b11742d74d7d84362f440a94d619c12068a282c5050a1612526acc48309c935362768d8093e3161c4f84acf959e077269ac4b71c3d321676383cc983b0e8421c4be597a23adc10d4bdf8cea3baa5e8c21b094a087a5d8c4190765068614f81a11c120bb25cfc44309960bb2584c29f1dd50d5e1d9841906ad2bbe15d8aee833b060c0ce4afb8072381257cc557073a0fe407a83d095df16cc2d64ad798263cdc5824ad39e7e3132567c50b1c3e075a566c0fb1a69083e143820f036d165e155859695772c24626816d183129ee153814b14f52ade0bd817118a12ac60b78af8955b15546554aa98aa626a2550c1ed04910abe33a8d4b055d2a66016807695270c0c547c45b07092a2e14381b4950b151c1114a0188b62802540c159135929fe159852c94fb12cc1ed856694f700b40da45a99e7e20142d44a7780aa12ba538c1dd03ae12dc02a8e1e94db13f42944a6388b60afc2b08a6294d33cfc53447ff80be1ffa535cc1707d529a66c88231071129960f780d30435295652a89ae94c713f42d74a5f8aa2242a2cbc5550b2d14262848db494b7137c0dc4a0194020faa52cc303066116b627e85ac94ab056449e4a5186060e22527c14514052936028807a8b5b117c2d640c18182394a524c12f03de3562523c405025529162a3821c9487017c0b14a3f8a8e087a51dc0e7004528160f8853691e713344794a0383de008a500c42f070927de0ec89f303b9265e2128437132e0dca4fac039067106366b5818d052527ce02d8e1e93e307c414949ef88fa11e42b541bd837a088a475c2e111d527b603b833293d714cc24a49e982b231324f3c05502bd270613881cc937b3bac45549b984160a4a41bc4cb106d13ee75c815300620ce20dec287037913d627a84f9092913de27b84fb092918c6188863088cb115c2324193852e064a488c2b31eb518be19e862e8d6f0afc35b40a384ba028a331c0630cc5242e2298910855f0abc48549b78892398a4b1c29f1ecd252e0308ea2885b128c216494185be26da32fc0630cbd24966d28e290369244615a85989217113c76b48ed89720f8c186462f9cf20dba2ecc5c1021511961c5842108c9175e0ec81dd010a3c121b2c3650715174e1ec837086cb37d402e838484df0b0427f85a8847b0d7c1b28438847708f4137823a8ba300d47128eb288eb12840d78152885b00f417d4067825e04c4033438f893a388a10ac0610ce20f7c47641c180b2030a070c0511371025605084e28107038c3cb4067827e00dc0114045893e00e41b482fa804b0dd4002c02512960114174809100c6009402282e90122252c02d8004808b249454e4005804a10dc2168005071d00960708a3e800b13041448433129612dc4858db3153a05dc5618a5b14ee2a0416b804509420ba40488a51002e001c01280831b9a05540a98213042a0644536853701a239740e080b30bae17642e980050c5e174404a84751222019c1a28ab7061e3692485c96315390ba601b82e88e9b00f44a0474b947e2a3c0b68a808d2b127c17945cf8b9e2b22313c0ff024d03864de80e085d312840d8815281c30244016874d025e04c407089c10045038614180e104f60b2421b842d05be1a544dc838681c310b4219890b024204544de80e10282059431383ed05d2197c3a542e9828204bc098807500e624ac0118e1f04c61a52070c9bd05d20b7c0708dca85d326f4097813105d236b46e542e9937a242c09085ef13720cbc03d80a900660ba24dcc0c501211d360d8874c8b9f173c561490b9216001c016809086d704bc098836a921726f44dc8077012203146e58437025e10b40988141121527060a08dca937b10dc2168dce937310dc21684a102a606c46e7809093370c4c0544911862a0bfa478c31501510dd621b842d11e20e1c4cd837514aa244401c82dd025e04c402b83290046120417c49b7825e04c40a08063004524464888425086e0db41ba8a55136e266e4cd8a42936f0a3413d8131005a06dc056499b92222a140bb8aa0933306dc4cb48f195422444542837514aa0a3413d81b7132e03144784997886e109409880ab014a00e41b6491186ea295421b812f084a04c401b8997152626646d6836d1bc22a8448880c5133524461ba8a55026200dc21b812f133204fc48880229333266421b842d070e2a840288a43132e05c4549499b82e2290a4ccc0571486266c4cbc437085a37141ba8a55006e04fc21b812f085a04c401182df070e0dd452a8131006e10dc097813f00460b7c216863d07090dd6047837514be26dc4cb8999148526de549805b0121265e1ba8a5f011e265a070c12f026203821bac437011e26dc521842d01620e1c02b8374936f02c421b808f085a266c6e38090936b00f4077499b952626660b88aa0932f01441ba4993863202a24b0c4471e15255e0318e9a92972a3c0b88a9c8e9702a4174cab705d22b0a1b5c47f0902008a174c313159d0246174809102821d2c31e8a51025e04c42f782df0046)))) (q (q (ReplayFast.packedGroup 6 0xa14211828b15960db418e834f15a2384c72381211cd629e41268a6f17a22aac56f822f03fe250a057cfe514820c3c02b803100fa0b7c2c484350b0e0a44215828508460a2c09f8fbd015e125456f84b515960c745688e13024229e41268aab045e243a7f2c31f15953ef62c4858705be3ef27f1c4b515893f8616f80ae9fbf0d541754913861e0f6238dc9130aa6245a389c71b0aa61c4a7eec4a70431243e54f8a91051e0a140ec8ad9038a09f414282c9121d3f6e2c48587027e0b7425384949fb33f6441684d1101d3f6626784cd10210006188834f09320bfc00082ea9c6b014c0178e34896329341c4430189620c0278dcf1b12ed23ee47d84d114111a0e34187e29faf228c04988409fab0a8c7db82cc9fa7096c2bf4fd184ca35b404082bb0b713f3e15281aa8cdf193433745078a0e117c1c24fcd856a14b2789cefd0a8a3c4a75ac2b502752be60b0815f08f23ad2447c45115f1184e1568612817f02fc4474d99851a0094264827b03752ba62298ae88baf36642eb4471862211c25fdc06117f53f2e0b48c609f930b7416f833298a714fc6294fad87be3f02750c21d1d42086a747c29f0b1d05ee0bd817515e131d613a824c989f0a747d64b0b8022001c0564b0381ce3a3a57ecafd15ad2ac65588c4f02e22c2a558c17b156105ce5818c4302e631d27e3c65f07113f16215843507153f0e22d83ea9f8301841864fbf8022001c0524fbd897a12526cecd9d07d106f60de82f49f773eac5914fb988f20c327dbc27f04ea08727dac0d701d52bf6616816902ee2bf27d4c13f1f513ece19982dd05de12527d8c42b086a0e127d7c2a31bb93eb615088e296bb2ef40998b5c85c70b8c24884870ace0fca7d5cce3062a34027d4c143036d3d6e25084e89d1f0e847474ab7956e3d6a7d3c231095e3a72550c0ff15413e960cb819516bd3e8e6d282f30b86128c11043f1893a0fc42744fa19d4e08725fcc55717f106f601f81bc841f0a9c1074ab7956e2bfc0b78b0c92b311f44ac4dff9bfe02b27cfc09f00453e760f682bf04913e6e2508eba9d1f07bc747491988f224627ccc10901b93e5e004800701853b5e07b8ed69f2b01d40664ef1854e3bc251dc02f147601f27c9c1ef0445026e08d811501353e3e3f9853f0ff53e2602b803100f526e60188a4c842308444dc4f7f9efe3e240b5817915fd3e26628816d16193dfe60d8c0902e62bc27becc2f164605b463241bd854e00e401e81bc9eb7311c582817318ed3cae1868485074931ee0f78c7a9e3b14fc7c843e387c60dfa63dc0e701b9016e02c805b1541280e6b58a0305252b4e24284790a8d291609f81450926120452241a189a2068251fc30d070927e615589f890bb2f4451f46838026001c077461388a203d409d45a9872214822a6c49108fe1532169cc7b1ed5073656981cd12ee3d34468810b121a117c14e81e505a613b442e8978839b2b4c15d8f270c262b4c08586830c2607947bf8ad30216117c15d85ab05a613b412e8551056216a44d7890514aa07ac0c181cd1e0208da2d4cad302160aec3098f7f0b52028c79588dc8d072324051893c8c272b4c085893b08be0b4c15882bb0b5615442768683135a3d6c12b81eb13f2184c3008e5f1e4e240a72fc1e11cbd1a0e569810b127622ec1318043054a28bc2a0844704ba3c6c48181e103061a0c50888f31833024c0d046839f0a1a0a569cf8f183225dc4bd89471e3a23447908ad312193c7660c879d12ed397e0c181cc98333e4c60c8f1d1e423df449f4c199f263e3c60c8f211f122b4c72f4f89935e24542298f711acd2b4e0f284f315a530667c98f8f1f12306472989049f1326bc46e84cd0292079c7c44f939f1e28c44d68e53145d397e72f893c9f1f3dfc7c188649f1b13cc14e885c9f0b3ae4797854f06e13dfe7bf8f8384c602027bfc8bb1efe0a9441f8c198292079c60c4f7f856e0b3a60ccc191f123ae4797854f06e223ca78ecf1d120d3b167628cca98f731ec2fb4f7d83ca327a7b9c9111aea20da7b8cd75122138962a08e248b2335d42c84f67852608fc0eb4eff89d632a4779cef31dfe25e2779c5411de52dc60288b7100f13d6e540893a9e9b0aec7934f43806201da79ec0190026030a4f5cd6513d610e279bc381065d3b3e079813a994f0a642208ece9383056412d89c113f1279e0af89e700be048a569cca702b22b4a799c25d12a13cc677084149e5309940404f2381fa01440954f1984ae0acc78c4f1d814628ca78dc14912053c5e77e88f89e2b0e8406e828b087102be25c80ae9a9b1a346a64f1188620372785c39d05ce0eca784c2ad056a26c26e3c4430c450bb614d82ec9aff35fc2608eb691e723cc5098905099e28ba479cdc7099623ca6e3cdc712053c1606c84389e071284271457b8aae0fe42bd4ed385563b4a77fc543143d3bce29f896a9dcb09dc0dd4ee38a6a0e840fc4ee19aea3d2a738c41d1ce13b5e1d180dc9d97006400580a69d8f0c0c19b4ec3805a029a75bc4790a1d224e0f9824c84e7224c1394eb388a228aa758c6870a593a8e13b824c98f7352c4884c7982ae02c40eb422798f6089c63c4e9b836a3a5e250803102a93a0e33a8d669cf335d4296420781c6081a737c44701c63d32734c55107d9397e49f8e53888e3bcc7a54e49807e39a2715c98904ae2542712c4471e51) (q (ReplayFast.packedGroup 6 0x18a4691469b862a16d42a646298c521e2c37484cf0ec914c618a869b0a620bac39b82a505761a7405486c7059204843b7469d8d8e01d47e4469b862a0bac347858505be0b7435a84070152173c48945318a620c5234bc4030086387228fc1e50a3d1a3e1528eec862b0c54243848d0a1e0bac27683f505be0b7434786a10d4e360422986891b0e153422b84490806101c34e869b0d2e154c1ce85cf079a250c6b246a185be0b8405e838708ae1532347c2df05c21a3c05e838708ae1b1a18ac487091a143c17582df002e003c17082dd0a9a115c1c380bd062a101c4f6431581521a84246847f09c61a6418a83911a2d244e2398d1e912300040db43a9875233c23c2c5b91db91e06000828f04fa06da298c45f05be005c170801d0a620e123b7c2df05ba1fba38acc3d195205a4638454d8a9a1cda382c0011ced1bce06281228dc711042a18d628a9b1bcc010800f01de1b8c37987051226121c23f8017001e05540b187150a9a2ebc5d5816917451c562a1876e8dc711fc00786f302aa1c1414c89130f02111c2a08d670cf619fc30385cb112204d4371808f17411bce36382a30356005c243884b02c61bcc132876f054611fc38a825b02b21e143c08d8f18a51e1612d8c550aaa1e144dcc2bb0591244e48986c68597097c165476185461d82489c9130e6d250612d815918a924ce2a989319ae6242a490cc15181605c4579491381be1dbc071870504ca0a8c248885d04fe0b22487c07502591d860f6825f043d1b961d886be8dc3056462c46298c521d8426886e48c53132c26686e085d718a416f82dd05d523ae0b48c6491bf11541f547c78a862f12351c2b91b4d18a631486a30c520c7418982df19f51a8e16f82dd0cdb333c18b8cd88cbb13f42b3462985be18a46804631854a38f2314c2dd1a220c4467146259f560c6c1908cce8bab0c4c588458d9bc23b5227dc4491011134e22b88ea898b115c21c449984c22a8224bc4471e922582239c46308c23592238c2a3059d0eae2c284591ac905ce558817282b70ec40ad4395805a27d2182c4c1098a0772180c0550cb50bae19780a8852307fc1488bed026e2e12148c3171d8107fe5f88137171100fe65e8175191100a62608eb709c5000e01f80011282237a000c0030002129c56a82e914a600a401d813314dd02be0e28932805300a40008a9f015e129c16e85890b0e2aac0b786a3152102be00082e5122500a600080291482243c562402985fa162400082dd0b0e129c3518027953e0c045204003800629040008eb909920a3c13e81bb0052009c0008fdb086a10ac1c3850b00a219b2014c0011d721324147827d03763ec4013c0011d720ca47c480a11b49000e0ff800300ca00047ed8305066d000e0008fdb000612dc1484003800207fc1938fb0800304fc00083951f7a125c0018029159602bc55c8a9f004e0d3c17585190c510e561488028860305c45484003953e000416f80291496161c09f817115aa2a445338003097a135a014c0290001012621a842b167d00060008ac4805300a416f8acb149602bc2c4828f0b0e0a1409f8ad51572290417484a114a63ef424a8a9f06a22a4425a8ad903b2071449087c700ea2132014c2df1596292c05785890b0e04fc0148a4115722b641a784b5092a129456d804915a20eac215842308ce281a059c057065639ac03e8e1302420932024c32b015100a65208acb0a26132455c834f153e2ae42768a4b015e14944f2832b15a200a42528adb07562822014c0af149627942768285027e3ef427d8a911af6071449840038b123d6a000cacb157200041a7835100062b52000ca3d1572292c17e80af0002299c56a8a39153e02c431e8519152227940b7832f06662aac02881211e860314570802914a50006180800100070ba452940018602144451e8ab905fa02bc56a8a9f14a6000452e863d152205c40b78a41155601440628f43146e26e2000c49900920e54238863b0c72000c32e8d8d0b1a175400080b308e607842694301953e29e455c85110c6228f452580af0a5600a6047828f04fa06ec2c3858515aa297424c8029033218f431288f71522163418083bf0aa6395c56f4a79947a148c5704631809218c2533c5891e0528f617e8fb0947310d46fd4a3782420cba351cdcd1f6100a60148fde807700ec74f43158d46132c34c41ff815202be18781ff14ce36940578a3706320c545594a37947a0c4451b40af83fe0c3c5338da5015e28e4557831f157d299e18783d9149710d4211836f05d20db20ffc1ff00a210ac0578435070d07fe05781ff05ba2b144a1cab906222b2a0ffc30f006201f413e828b12862b040ff8e4892870c3c018807b1286006403e80af04fa0a2c09f8ab51c8e04845258f5917ca053a525c031061e01f40578435051e01ec4a18ab50242391c7098285011a02d453c8fa7151a292c1888a89154a05bc54b4a4b949604cc5334a8d95362a9c0b78a8c928700c4187828b086204fc0118943158302bc5688acb062e2b1255acab517a22b041888ac697a30c741898abe956b2abc5598317156929e6147827d029e055425081ba9287384c72380dc83ff38540ff49139fba2ae2487c13f094e3ef4148ca9102e22a7a057c0af12262ae20ffce470242087a057cfe5148200c405784a1094a2b6c56a830f00ae01f4172843504fa) (ReplayFast.packedGroup 6 0x1b9c13187170db21d9455d814109211d9637c84890282050c249813f1012079c0f087070dda076427f88910e1a159c46547178102098c3db8749029212240a08143092604fc2a087171012079c0f087650dea076427f88910ace1e3c465c55515e922460a0813f02e23022404c141027e2aea3dbc481092615240a0813f0ebf24843af8c4902da2c1a373c141027e1b9c3c3c49115ad1b9e1518481092615240a0813f0d962482357c0251ad60a8c3b982c70d5e1e1c3738481092615242a08d408f1704fc61a478782921c0609f8c388d5f0a8c16386af024211b438046af85461aba3b9c141027e0baa3b7c00d002a006c05280908ed3050c0a282a51f52001414947658e0e15043c3475f82ee05a458046fd87220b9c66c45d78dfa175c38446fd8a821bf23a4c6d90a821b9a365c6af0a821b2a37ec5430ee5175e29f86fc851f13fc2d740c39fb21edc3df84cb0f81029e000828f018606d429185d68023004400380a68e87116c181854a8e7b03d412c8557055a355a39bc1ed04c2087a398c581087e186a1adc43d05ce0d6a395c43d1ea61942392c55f0ab61252389c3031f8508be22c85b5057616aa0d7c1a9035e0a4a115c22f0456312a116cbe1045a2f4a388c07300da008a374cc171c19003e0428035001d1b9626084b509291b7e224846a81f703dc07d8678801f003c6a746cf801e293a364c00f14051b1e0078a3a8a0b003c28244f5801e13d2060c00f01810636007818c8baf003c2eb44d7801e135a27bc00f09ed1afe00788d88d77003c7ac46b5801e39f2257c00f1bbd125600784948047003c011442b887e3c4a180c4af049a057a148cd75121506560ca8291119a132c469429189a213344b3419592d22354267897c809301240008a83155605d454f4049953e012418080331ea202a418084350856373c0248301032a00cc21a84231aba01f403d812105ea0dcc0628290832b1aac019819500fa0484211842b08ce09f456a819711c206ac0b48e3715211aae0008a82860300041808a82832b0004147827d036a38a4061404980022a0c0248195060305dc5204195851e09f400081b515060c0404dc1691521012655c8acb00022a0c3558ae1086a108c2c280a9063e0c745208ad10242012404d8fc516e20314529836f032a0d4441c409b8a4635fa024c28f050a38fc0ee88cb0a46012403cc001051e10d413e842306de2642024c049051e10ac142828b086200b435a80791472075c25e865f0c42393470f80b307d901e6007802d051610c40628085013601e235ac5850d6a35fa024c05700910c06007802d051610c40a0830100aa3a046ae80dd1eb11ad62c4842b0b0a143c01484b50a9602840288df48d572ae4211843506da000456a86ab0952003c000828f04fa06dc2c4858715062b2c0cb834f0a32239447a86df062214947f184948d572b54211843506da14e4000828f04fa06dc12a858515062b2c0cb834f0a32239447a88f7063a14942bf84ed0cce352c6c046a7805a01f234ec54311f91a6e23c85648d330aec6ca4697850e09e410d4679801e02647cf4067801e019c04846298c5219e45ad834f169d19e61a9835519ad18a66898b6506a233922e7c2611d2915361738cdc89f7108c215846a89d30a8409a44d389c606e223fc2b708fd123612f8dae890f0ae46bd447f84be3a7218acb2d02da31b2175c67905d605d40b48c5085d731dc0b58c4685c702f40ed42e183ce2b5a16fc2b71d4606aa16ec19b032a322a007c54d001e134a061c28f1121008618f80a8803b35d420a401799ee34a41888d0e801f15340078449062a13ec2918e0a801f173c06183150a9a16dc17584ed05be008400b800f003a0b74314841d08fe02b47938f4d056e1da417087110162177c171875e88ff0c542a685b701020bac06781210d750b7634c80c3862a15342e785b705be005c16e801d091a3c8417080c308fe03142438333075202a2248c17702d22bfa243c017003a0c542a685cf0b6e3c8417080c3018a1dbc00b801d062a15342e785b71e420b8406180c505be0b744ad447f802e007418a854d0b6e3c8479384871e9a0b8406182b71b360a0404082a505d611fc010800f05ba06d406782d10076048403e8105061e100434b849116622d343728b60892312440998ba6892304cc24384910ace2e5c2748bc08d2f0c5428882df05ba1a5c1a8869b1abe335234dc2dd18b91a5e5a084870922159c18a851105be357c59a8b5909d308cc389448d8b9e123423f84e9062a15342db852a8c530c542a68ef90b9d0b8e201810505c5173e18a84fd0a9a0bac3a486b508061cc43958cbf0e850b8616f82e11b7916861a88b668b23098c73942cb85460b2a298c2e719ed11ce0aa81b6875716446c043158a620c54175854d075611cc36486b509f611fc0078491003a1b3c35d86bf09961a3c29f80ad0d56024c2a38b6a88e716842c28473075613ec22c8491080e02a42e782bb0b561a5c15286291a79173e39e83910e49168616f82dd084a390435a84070b9e02a21d5c48d08fe13242718449004a0eaa298c3150a621a6c34e85a10e6e116423584490c52345a350cd411a8615c466445a18d3a1a6c298831505d6168435084630b811a862c28d6506ea2024314469d8a62123423f84e48d37153434d85311c16123423f84e50892))) (q (ReplayFast.packedGroup 6 0x3832208c4110d6636fc236841f08761dd435982db05b21d042da879107f2160c229877b0c3638343438a5e8dd315841f7441188221bdc3bd84550d660b6c16c86e90e821bbc2da87910b06114c1818dbf0ca635346f546f788221bbc378858105b60b6437a87290b6a16dc36887770ee210ec22484530ca61d6c33f8f0c8deb0b5416d853f087e0ecc316867b1aa91bc6397876b0b6a106c229877c8ddf1acc23646e58996125a208c45105b60b5c37285830aa60f3432484110dad1b9622882db05ae0b6437286ef0b02186c32483cd0aa2106c394822f0eed1bbe35987910e821bb62da846c8dd310ec23346e588761acc6df44118dca1042359c3f50802101c359441b887e106a372cd870d123f3220dc2d505b60b642c0853f1dbe106a359c2db05ae1b0435e84510dca19241e685510aa61b4c11786b28dcb0b6c16c87310d99104e1518dd487730ee420983bc8dc723ac61746db834e006a36bc2d905b6186a208c4130822154c1e642dd9f4a0b72363c17102ee303235fc43f0d77095c7a746b188ae396a2eac0c51531003600685d4886f003421b400f801a003a33cc00d0e2103ee00680fa8a0b003437244f7801a1c9227ac00d0cf1135e0068fb2898300343634495801a3f82249c00d0a09122600684f4818300340604481801a135a1c1c00d09ed050e00686be8283003435d413f801a1252011c00d004503ae00684c109660e0c4f5400d8ee603ac3588141027e0bac07584930e72050c0f3800c828703ac240826109121ba438784930e721b5c37882c10282050c0ec859f027e2b5c6238c9d022a08cc5ee46d782822cea249c0eb0902098424486e30dd11226387848909261d142b38555193a1b5c0a0816918d51b5e09f8c36890303ac36b800d0df6052424084930a921bec3c585430e4d03ae07586da8daf1cfc24084930a921b5c64d46db8dd20b1436d46e38b621cca36ec46d1c160cac73342b38566354236bc5410df50ea61d48d1e862b0c5461c46cb9dce3f32356c4071b7d1a4e71b8d9c8d23052c36745e1827e008c0c584af1d22058a2ebc1f30fa517560178e350046035c1f6435989a20d62246c2630ad110de09786bb1b310db67248370807f00fc61642dd85ba2d120d7c001035d0a5607186e282b700ac0ad428f86361752108c2c1051d081e15b848c838f114c75a41bd82823ef20a2c2bd1ecd029e15589c08137078c7c640958d2a06f200fc2a1040d006e0008210802b07d429b400d802a006c0a08143012a003413a82a51e761bc2006cfa90992003437881c70d621cfc3a289610d960a42006c00d003e026c76e82b9014e1b5a04dc6ad1f52132401286dd0dee1bd40d585d70dde394c3764095802a006c04d80950d2610dc348409b8282050c13a82a50de2075c05e8692802b006c04d80150e65005e0508a5a802b006c0a2809b09121204006801509261cfc23686b10806101c2a3830d0e4e1c7417c853f002d051604d8143027e1ac439981450b621d1439f8453052a1a1c33b89611ace13242f086fa852b0acc2cc8a7f1daa154439682950e1d05160f2873881370a947d484c9004a1ba40a08143028a04fc04d836d05251b760a181450b0a0aec149401b80361b7236cc2c10db1123e15d8de2812b123c2408143027e06d404a8fa88df339942a546eb880e11b2374c1410e021b9e64f816918d91b6e3b4801a8db314340ec41c78282050c0e346d785721da236ac3030dd11b462008dbe8d9705040a285510aaa154c387872d01fe0af412946af822a04841f646a9860601f20e3c2c1038d10de15c80eb0ed108b61c880a8845711643da41c982d231a20e3c4ff03b1065e0e481c7188904161ee8388803710dc0cb801b05720adc15d82750912005400f84930ace08b437586f703c208ac08285d784ca2912115c14104560994368422d8926006c15d82b70912159c21b8197057208b413285d70d5a078435445d78aaa050462581590d5908b6249801b05760adc2448567086e175c357422b8d9608ac1168bda845708cc1158c408d9731f41158be08d5f155412d8c7c8baf006c24982bb056e12242b38437028204fc2aa825b18aa05a460f443780360adc36d82b705721bbc0f08c9f028204fc1b6c2c505d5065e00d82b9056e1204249813f0bae15240cb86db0df21bbc0f081491829065e00d82b905760db438681970dd50db624084930a92006c15d82b70912159c2eb82b9027e0db436a86ed0292155461d436d8902124c2a4814102b2155463741978dee050409f81e102b20524603401b803603ae54f809b828204fc04d8a8280371dcc00d82a3058e1b5c35785d70902124c2a484c90a56065c26680eb0e0d065e38480eb82921e2a00dc773032e1abc2648481001a050c00a814500360a4c212843701221dbc056836d01d61b2c03a82f88d97120424985490d961b9a075c481001a007c2498145027e09940758a848daf1dcc36b82650d511b5e3b98197090205040068143002a124c0a286d9052602443b78549018a075c36b874915462a540e18a608db30b1c2408141092604fc2a487490e29065e35786d90e2e0a8c3db8141027e1d2455d819715ee05c460747178db20b3a373c13f15462a1c0cb86a88db3050c0a286e7052604fc0a0874a8d5f00946b586af0db21b9e16387728db30a8c0a0813f0102) (q (ReplayFast.packedGroup 6 0x1d9461644c7860617bc263476d9b4a24940db44c78606116c52885d7182e131a29bc4eb0a6d1dae0b88c6c8ed305dc61c46a195a61a8238ec5870e391d9e38d87128ecb3f2c64446e981fe1ba2257c28701ba12ba1cfc47d1af100561cf801482cf059c1f545d78606399a080c1010bad00562ae80148ec700cc6f3475d88f238e2218c43308611d6e3ad8c88860b0ae40c282a51ad21d4418284e28eb7345c3acc5151a311d5e27c848082bf36441188f3f02be20143ff450f95ae124457844c7898e143a3a8c1bb094206d2218c4311dc60a4a21ac43515260122389c4050e250c1e18384808e9f26144c182e713011d2624483091cb5025617984a301291d1e1818a008e8b0f640dc474186f20f4a39fc12f18391cee019803d02491ce609588e7024d020e04187a08e6b07dc3e9473382060404011472f9c0e255429f894e8e5b107c74944d989c2136409f43b78a7e0eda394c37f1f8514de1cf85368e4f0dfc1f9471b81fa1c6a392c0fd07d6015c09240a78aaa029a391c25b13f11c7e12b81eb02b208d234ccf3f100a1a6238ec4810f011c6e07c80228e3330b4630816b19791c5e57d8f648e1f0ff42a1857e8e1b004c186470b93ae15544c34703945a15544d546f58dea2402380c47d1ce90836251820c8dff3af471146f983d639ba32bc6551c12195a213c5b3084d1bd62aa88da8de309742bf46e59272155438d46d3941e15544ce46cd814a1a92362c07f1efd1b0606e802288ef1be46bb42d585aa11da35ec5010a511a964db8f511b410bb621f854505d91a7e024837e8c9316d47c34645857e16b62d885ac8c6707ac4fc45318fea207c2988eed06ba08bc34785b5054612cc41187bb01021f643d1826313de368c2a080a3029205444108c15045607843e44531904a208c3d186330fb22f543f38f4b0a621a1a319c81f1ace19d46a585e51ca636043f384ed056e06ac131827704f23044574882101623bdc0ee87c88a6319dc7748814882316d408542db8a7e14c216cc2bf0ac2104216bc4a305e50b5616b876d08820b5c16a87830efe3ba416c867485ab0b5c3bf82d70e6a0b5c15d86c50c66111c16b8d670a8219ec316876d05aa0b6c07183ba8c6735b4381441188be104216cc2db05b2160c386459b8c860eea226c5990b361544276844c892f060c159441b81e6071a208c5ab0b5e13f42e043cf80ae3992192c15904750b5e352849708220f3c3a883fd079e1af424b877d064a1a9422082d505b61a7c16b43258e3a1a9424b80e30d821ae437f42d7879e125c208875108360b5416b863306490f3e35e86e50c921b4c38e86bd0dca192422883cf01ea1c6415b80f30d4a11043228263008609dc3c8871f04990f3e3528441079e16043c8464988a21a94220871d05aa0b6c16b822f0aa20f3437a86490b02190436683b50d72038c38546e587f21a9235ec41101521b94352844107ee1af2372c6a5092e104437246458d4a125c20886450dcb1b943a846458836191435284410e45191638e85b50d4a125c208877d0eb21e441fb8ee90e1e191220dc6a5092e104420d843f0de21c043bd46f18e3a106c21d8e410d4a10fc3c8441b8e3a1a9424b8411083616d4378877d0eb21c5c3c846f18d4a125c20887250ea21dec1fe86f08e4b1a94391c3f90d79106e24b841108da0fd420d87510e461af43ac4723892e104420d875108da0fd438e822f0e461d5a20dce0b0d4a125c20d86e58dca1dea20dc46d07ea1af420d471f8b02154437a441b88921c7c23683f50e3a106c3b38763045e1c8e2c085510e45106e224871f08da0fd41c886a50e4a106c3c847258e3a08bc57785510f121604391c4510de91c7e38e84970efa1d741c88aef0ef11c763a086a5092e1cbc208871f0e2f0fdc20dc45108351c3e33b86328d4b1a9439446f585b60b5c38746a58dea1ddc11785510d4a1dd42c084110e9e125c3b582db05ae0fec228870e8deb125c3b584110dea1d3a380c7570deb0ad438046bd8b060b6c16b82d9089e154c7274497892e100c35e849708060fd437a86cc8daf023c067464585aa0b5c19244979bde104432287170dae37bc32287170dda1d9c3c88411092e1d6238bc71708da16dc2da878c8e2f1cec5d487468dcb0ff437a46459bde1c5c32246d78e3e1c8c1c886e50e8119162c184530dae1a1c2f382b508a611546df841f0b3236042a884ed07da19143424717888e11143b143cf85b60b5c1e747158072354a380c3fb0e011c461fe80a88e1f1b5c755470d88a61942384c2f505e6001c7dc46e585aa0b64372449789960b5416c8391092d1c1e2dd846c8e030b6c16b85530a5a113c64246fb83da098435b461b8c363ac2359c41f0e251a9622384410ee90f3e36b8649079d1a7e32083b48cb316dc793444d860638cc549441188221acc226846d0b6e16c43a384530cb1113620886b31bde115c34f844d0b021acc16d82d908ce10ec32887070cea0a8437d88370ee119663808728889b1acc236844d08a2119c20f84210e121acc22684670842107c228845308da1b4c3be83031c1a2a4c32c83eb017a03fc70d469f8d6636fc236841f084210ec34f845308a21a94384c5b50dde1cba34fc58105b60b6432886750e0e0a8441b869e8e0f1d6c380c2a10df7160416d82d9087e19445ef46f780ea033a377ca930b3e) (ReplayFast.packedGroup 6 0x15a41db80f50ab22fcc601851717c11486229844305423dcc42385410d9510663c58850876f32fc439435b91b222dc457890b089e0ad422283f9073a186c344833b1b0e207c1c241a5820e069444f8839114a0a7c7e6886d0d0d06960828107034a073c0838105003a22d441e86550cea352c7a58bd510e9007615a8fcd003a1a1c2e6883a839f0ad40e78e790a41073e41e88a90bc6218a0d2c4e70b2a236446088b710861ddc0498fcd1a761a1c2b485f917aa06944344107820a067c083868f1186229c45c88c51e1a19d433d86470c5a22c4447829510fa2f544354107833e041408388a3113e229c41c88a5057608bc2da8655088e1544236867b113a0fd4316841902660d6a083c4e7039e0edc46188450eee024c15086550cfa17ec7b58859017a032c3dd8b0b0032041c5c843b78b6a11b41fa810b076e14f629e88ad1076213c3bb8f0d05423dba29ec22f0aa216d415d84198a7e139c7c88ee904aa19fc16685cb0546329c27581951a890ede2738fd70eee34f20e7c8c1116e2314421877701260a741ae822f0b6a042c22884ed0aa2215c45782b103c63dac2fb85fd0c8e073c09b8f5686b70e741db41058f362204082819f0a7a10d4446888b0542220c775867d0c6a19ec31686751a9618c441a853f088a114c15a8d8112161134276876f10fe080c17383fd07660ee420c80df0266038c080835b10b61dc40a084c9016e06e40a5c14b004518c6268809311060a84222853f082a19ec33e862d0c6a16a443f86d108422a4c27683aa8b530b9c1fe8bb106b514f60cf853b0209007600e852c8a7722144458435111a32fc44145218886105431188328a3f39c47328e668a37050474680ce886b16c45364105833e10d408244f187b60e9221ac4350f3513be2e38576886b222444588810886132c1508435111a114c1d589611ee613b433f88490b9602f406580cd1b2e09141c481db0d0a023c04e809704fe015c25e832b026a008c7d680df01b910d644588810996258433e85c91ec2212421a80a903ca16a221acf611092220426589610cfa172433d862d0cfe110c2c088830a7e133c44284350a41133e3688401083e1084377846c886b11441fc839d0ca50ffe05483910a3d09b61c8851a820b1e6c082888083bb13cc1d541059112067c44581dd109220d414f87770886195433a8647017a041473884ed0a1a0eac4464105817a36fc70585bb07ea0414722850d110a15441c4845105fa226a0eec8890eee20d414f80931ed617ec33e8654834722240f18834833f1e9444381dd117a067c31888bf1142110c0d183ff10ee3d2c34386770d1218442aa872304da26f21ffc7b710a5068e31888bf054a0adc5ea82c910ca095414d85410c461b2c33a867b116617946a585c7121636042a884ed056a114c21a8203086e1e0c054870f1155067e450888703ba20fc14f84d107fe21942a0819f12c619ec33e86070bf609740a481930126068a1ffc2a317aa38f44658876833f15044b1867b0c0e0a7c0cf827105ab09747b4426f856e16cc27f882304dd067e4b1867d0bf60a7c268819e83bb1e9444381dd11420b5445d8f61017a22fc6f684ed1b021a1c33b8f0d11790b5642988bb11420b5445f8453117a132c22189110d0e19dc2c5853f1155029e34586010d12184405342d59176228445e84cb1e1a19f42e485211176079445088bb0722077444388bd1e1a19f42e4867b0b8e19d430684cb054a0aec164825508be1b0c28e84ed09e213bc2d785510af215f42a0853d0a7614fc43282d517aa193c43b83ff01ea0c920eec7a5107e228414e84450ea222fc36e8887057222ec26780bd117a0eac276878503b91d4636e88870572143405e87c88dbb20fc45d88531142133c14e80931ed617ec33e88bb0caa22f22c6c53f0b1900ee0da80cf01961d44766803100a23b2401d802308023e62004c0cb0f76033458580090dba01f246cc553116d234e42288c510d6178c458444d88021132466c6950a55186e2c1839d0c35232e79888be91373b64441420f841e388a190ccd91a220c8458e469783521a5a448c0930f2521b633b8eeb113904162868e451b7e02f408248259e021e320cec1e10339208e76e808104f2090c0ec482184be17c240fc2fd0799194e7a9865282bb23ec5114145854a06140eb814502ba10da3fac18b0fe920561438279043d1e1613c878489f313e429448098b7a14a23ffc0bb0ffd067e0a4819e8fff01ac06647f5857a37523f3c0bd0a0215aa213c45d084d1f6612f8fae8f93202c3ddc0cb019a00b405647b785721ed60c281108f4716a4054452183ca14823c8c69916751e36155878c8f1f078c159478d82b2397a3c5c2a11ee51e0e22d8303152629446f587828f13096c1924783885e02c476787268a4f1224293477f8306078c6d541c38b6617120cbc1c3032e2de40e28b728efb32243bdc77b18c112de25b8a428ef705bc65e47799082105446047778996133c421475991360b9c458416782ce0fa20e1cc8d18c6070c5c540e5825e3c52015c02b01c914161ed85048dab14643ac4413856e104a2eac3291b05126e02885d482b7126c0ad44c794a2131c25986d48eeb215c78688548ee7070c62b47718282032a3b7c55510d914166fe85048ecb00c4017869714f509060af845b12ae397412083f28bdf))))) (q (q (q (ReplayFast.packedGroup 6 0x111c2c08297012617e420a86750cfe185c2e581fc8bf313440498d610829177e037811b0d8116a62dc81cc84133bf42a280e30411165e5fe81371725163638083a4840703dc44940c9840603222c5c0bb061915360388b228a7b002c003810c80e30c8418e8323162101ae038806b004514867798cca8a17034c6e843018602092227dc91b03ca2762277c0bd0926076a263c39d0c96223a25bc45b0e360fca00ec59703ca0072243c50105c5113605a880a883731344028caa88330ff44dd43ff8e7e13d2169c54f184a031a159c18303c60acc058880705a50ee644a812286b707a4027430588a63aca16dc45f017a143471740f1911e03c4309421780ea291a101c0bb0045073e07f871283870a7416941bf8aae096c07a888f1b0a0c920d2cca71df60a520cfc62d052a272a0c3c06900450516202874682170afc6d78e9d096e16ba082c0e701d2008a053cbdd026e2df2045c1871d9900ee04988e0805315fc1e285788013067c08280090f3e00a401d85b70f422bbc4008e0b09f61eac3d483f5080202a4173853f084a3ba433a867b1a9618b46c0890b1e960ee427685510f32020c73884130116081a01dc79f0f42029c01487a9087a1e9c265853f0b1619fc2e586751a96114c15a8d8112163d2c01d84ed0aa21e64085808f194e1f643cb410b8f4e1ea426580250572042c1528e73030a121c6b481b5047e06ba085c7a70f52132c012843d0a7e162c33e86350cf618b433a85e51122139c2d48a570f0602a2053c7a70f5616d43d484cb1e9a029a014c02910020fd43d4810b0a62304412a87a10aa63c72085caef0f5500a6014879e820f150414d86ca80771e2c3ca40298f4e14c401d8028814f139c055889116d900a60148e0b087614c43d587a10f5208bc29f84cb0aa2162c33d85c71ebe095404040298a621e9c014803b8f4210f41fc85530f52132c29f858b09de19ea014c5b50f55007627980a6801304140cf8029001200742db846d0802020412a83f5015200ec452889d1b963ba201dc5b708da1004466803b0b6e11542358659056e041c21d852909da14ac2648418820f3c840408857115e21ec1738159083e090462d403b8b6e1154235843b083e11b420088cd00760a8429484ed020e0b6c41d84d10755041e1f8852a8077020435e884310ae22bc173803b059621ec120815903c2310a01dc8af09d603b4434854301c62eda00ec5b708da1004466808104aa007445388a5113a1a3c11581c31c7a1604150853f1072213443882a30562060c42f81eb01c63db200ec5b708aa11ac20f846d0802020457786bd0eb221640838659056e21f4120815918b50026085819f020a00a42ca801d00120d6a00ec5b708da10343ff8e0b083e0204152865904fe0a0415b803b021215a40a080dd01da085c1098a05036e1d5c29440098b6e020412a846d07ea05141658529001213b40588453003a22dc454858d10e9007600e85df10f505160e78869116e210c0a288ae82170414014810b033d051614a8efb1da1042e57788a708ae16dc70584211ec62bbc458841f118a22e4040846d081a14fc3ff8107054a196413f8281056e00ec084856910fa050407a855701ba38b4602410790b2231442284d103c20692014c105033e041c0858029115a228c460853f0406051477486750cf617946a5862d037e3d2c054887907fa0b9c5ea83b901c6219a101c8c1115a14fc15a8453114610f4420877909a219d433d867d1a9618b431a844d01523f5c2d440298216041c082819f00522294229889d040620e40a2884d1ee23ba2101c8a5113a10fc266829f075613b42798203076e213405e80cb0d4e0332014c10b020e04140cf8305028a00a426588571dee13cc345868d0b9217ac1ff81bf8b2a115420083030da2131c20f80b108360faa014c029037e110c285877508a60ad415086750756352c276844d01520e443ad450b888609b62798418837f165422a8857115e3bdc279868b0b9209b444c8401060606fc36883b70a86107c1ed886907d22f5433040298b2a00a41c783b701521a541c8850b0a4213cc427853f0a99148622184188a170e4442b88af09e60b9c66d43b7860637ac36843058216067c0838455060a02f406580cd005a1eec58580890d520e1a182c777060a110c15088370cea19ec33e8d4b0c5a18d477b8831109e114c15a80930a7e11342d480a8860b1ddc4218857053a024c22982d28217041c082819f02161a3c0a288a71186231445888590886132c29f82a1173e19ec33e862d0c6a06fc054875907fa16a409983b8837f0c0c3688deb1bfa0f6c014854703ca3282085c1bf1146230c46085b5021611b47eb83f50a7906fe27381bf114e20e445285b5099a34f20dfc1bf0572104405e88d301961eec5ea8b0b010e2b3a0dfc3050b6a171477681bf01010c163bb88c5108a21640f181a5888622c442288590a7e060c60c4107820a067c08381a5060a0d6e44f88a5197e2272182c14506b622d44608855056a154c296844305421a2436586110a82219c5ea887901ea1e220a2c2b91ce602f46f683050d460334285809d012e01546d98e1f00462f540a2823f01da3c421adc457076e0d6c265844309da106615083aa876f22dc7e686870d1219046c388af111e0a5443d8bd510d10d6e1ad859508a610642908bd50212) (q (ReplayFast.packedGroup 6 0x11441df84bb037d042e445839104c2276c22b81cf137e273c08583b50b3e1b7c1d943b584c2276c0e789bf139e1ac41d9c9c71f461bf2085c88b072209844ed84571c8a042a1c8c071139e255439782950c8219a41fa86f080e3276c22b807113aa119c1c8819d833a277a1c8c07113aa073c4df89db0892271c4e784f107220b9c1da8cd680e3073c4df89db08aa105c4e389cf05ce119c21083b307fa0ed44458f63123a01c4581872f09d6339a038c0711902061c04581e111c50ece4ed8455039e26fc20b89c7139e0b9c4ef839107fa0eca1e8c55f0a11073e44589cf00ea01c603880cc833b067444541bf8aae0fe47ab866f0af901c64ed80cf011e02ec05e891d00e206fc3568407083e003c4aa8267034a073c4ea4071937e02f448e89db08ae033c1e88435082e3aa4038443593b6100c275872f13aa06744ef81e519350f464df80bd123a276c06780b107a2100c4ea80f1033a26344ef826103ca2adc6448b0512ae0c6464343d18176021408289bf017a24744ed8457082e003c09289c71d520984173898d1f160ff437041bf93b6101c0078261131a0214082812501e60954356841f07a217a43088325037e154470689d487a3021405889db080e0414007812504c203cc4c681c7037e278426789d4876b276c2248ea7138e0c3c75486950372238c0498b628767335c2c485c302662eea0cec9db076627842a98451139e0e741fc83b5138e067403a840712161a1c34486411b0e0a5444783d112aa2634079826102550ed64ed89cf07f20e741d989e10aa611442248f8712161a1c34486411b0e0a5444783d1079a25544c680f305fa098433286b1017602dc29181050de6398a0cec9bf139e0fe41d989e10aa60d1421e890b0d0e1a246a586411b0e1e244478955131a09847d1819c87670efc4ed8e43175216c420384fd1b2639c42c58dea833b10f4173839d1072051c1df83b30bee0c3c4718c4f0126121c0ce891c87670e74173843d054e10d431f83b50766037c29c8737131a096c659443593b60e741df843d061e352c3238457090e10d44f0877508a2160c2a98651079a167419d82fd1c0520e61da8dc50765162666b8ea916b504fe2c38589027d20ce0f287f8906309d46c5482580ae0c32411ce531219207e32f880b86f60f4a0cfc9d112a2276c6b3819f0cf51f660c187d8846b03d42f2860d0469201e6df80bd1cce1a147ca80cd00d23992402c0a1136d1ffe03787318282033a373c0710151174e4688f17120915ce5fb8137171d15362a68d2f198a15cc69f454d9ba634c42ba8cc688333ccc29043218832272a038c54d00e20c8418f8ce28a4313ac290459b91c205244a843139a0e33b41898d2e8b1f2ca468389931a350eee3ed83bb1051151663b8575192513762a484dd1c4513c64df83f7139d08d63098c7904690abe157858e87773bf440b434d8aa6174a176c43f0a8a0d2c1a6859b05d90d2621f85450c8219dc39883bb06920bb2215c1831b550ffe1ce83f908550d962788364866b0a543f9428f817a116c3a9833d07fe032a0c5c0bd1c421b9c3a98e8682970a3c19a40b5854e098405a818b03da17c4566814a8feb17042e247d99ace3b4c33a4633904a187612b8632852f0a5c30e47c984ee31d23ddc5530aae263a243c501090e02f47e3458b8972162a3dbc5810a8a3a6238fc2b10e3d1d9e17380a88ad7121c05e850107123e5432f42f18ad60bc2321c0df0c8515ae00587668223061428080bd02220af42b5479f9d3606ea3b3c3a10ecd032604580c88c631bdc3ff8140877b10fc1de418b84c2062a14cc5950c61082614c82088bf30a7c2fc420f850e083a0e5c2ab039501c61fa80708ea702ec3a941f981b607e2045c09701151c9e22d8726801b391c00642dd85ba30b23ccc28f01511e3e3c78ddc8f2f052412e8c20801f003c096479580ea3e540678085015a00d401c812514b214f23c7c2790f1d1aee07186ba8f1f02f476d478b84ba3312114c0e304520a52159c4f305651e262a18f0a8c3b060c0f0861c8f0b0a5c0a48f788f070b642de477982ee2c723bbc25d0409190e2028124877b151477e864307791dd615a82b1123d18760f582570c391dc6077812f1cb107f60c181fc8edf3624447466b8cd63a3a3b5c53f0d9502e604686dd0172182627a86090045176e05886128977275407a898c841b083411043ef9c6e0fbc70f418b83da2b3408280b582621fd2015c15b0bb600aa046c18b016a0cfc04c808c87df12ec1f7476989ea0dc2373c0bd0e8518963738c38851f3eec312828f162d1d6618c8d008eaf327c3b48b2c8ea32cb43b58c9e8e8f017c70f4723992634b428a8d2a8e2733a41e58be68e1f03d45fc470b9b1e2fda1c6c58508be0e32377c2bb1ad91b7606680cb00d213d20c3c06f030d003e007812a828b03fc0a241cb830607840e546c381421bdc00b42f1880a0bc2360c957049d0776266829f03b91aa605081b8866302dc1c342f1860601d43a18331017602dc17846a781421bda178c2f100451986202890e8cb3098407f8563049e12f41f7453589e6060c3c741f98a6a07e2329c8691dd22182327c2eb184a2ada2bec25b0af9106e0ac841a8c63154c38545d38aae1fb200bc0a109be174c00b461b805a38121b6c0a109be0db400b455990ee22fc2ac88b283fb) (ReplayFast.packedGroup 6 0x994577848d14d22aa40d789af128e26c449989a8835f06bc51489731ca628aa0d7c3051e1203d40d7893d104624fa0d7c25502b20c945ec8615022a17ac2ff80cc829b0444072819f04c209540a6891b1312274415580f508a2155c19286150bd604ec0588f94829b0534074811101ca067c1308a69035e082c0cb81b115ae1244145420b835e0534074811101ca067c1308a69032e38a40d880a915fa2bfc18f8c5a835f033c0a6c0e9029a13f4072819f0192022c03a806900de061c32d81150d9e03741228095018a06ba0ddc91b02b226220d7c9c301522d440c4c2e71395053608880e901ca067c1308a69058616f4554856918e62b8c6558169187e082c0d7852a82230444074c0e5029a06240748e5d06f23f3c0e68f3f04d906267b085b9039a2744038895112662772074c14d01ca03241d4837903760a9403a806900de045409083f7018a1e7c0c480e908f213ac77983bf05ea0c34189836e87ef13ac77985968753061405e86a303ae0af413341bb829a0de40dd83a887c71b543ad85171a6d0ea61bb8155006e033a1bcc5c109f63bfa0ddc14d01ca03247e781cd13de16e4162845f0b5e06ec1bb8e49094202a41bc8b0519060c7c644437986f22bfc5928a550752079454043a99276132c497437982e2316c18f8c6086ef2b5c2488c09051705c457841bb81923e54318838100160ccc7248de7037509b62dc845f06ed053613285c104da1d4413682650b82022c0c3811518f6189464f83a3029a13bc27d426d84ca098407285c114d23d8455485691a85095e60081371729065e2928de50a55039607280fd022a03e4398418f8192101404a83a9015103960cb845b0192033c066818f017a02ec398843716060e8412b811f0fa604042758ef308960a2c072872706fa37c429281b10ebd095e0cb80cd0176063c39883a1086e03240928fc304ae0c2438e420f80921cfa0c7c1970192022c06780cd013a02f405d8023086e2c0c0c7878104ae1f4c12082770202083c57c8ef3077e2ca40b88c6884af0e8408f844b0e5109061d087d3095e09dc0db418f832e033405e80cf031e06cc0d8809d011602ec01183a11606032412086ff03773bcc3af419788b60324045807500d201bc0c3865b02422c0c1d087d3020212bc7e183ed04ee07dc1f783090eda09b40cb8e970dfe02a47798dc90bde0c74676419780ea022c0c38b0300d2196c080806f074212bc22d812107da1f4c13b81f71f860c2413680c90eda0fbc13f820f036e06ec0a380c50896075c0728379032e095c1dfcef3193509b6240865d0a4901e6045818700de1c6c1d0806900f209b43e98101095e09dc13f81f7059213747798e2b198909b6045818700de1c6c064844b00f20e840348437023a3f0c136878108720de4292426d8222058c74b82ea80f3022c0c3806f0e3601e408e87d3020213ac779827704fe33141648e2a80f3022c037871b030e0e847e180791c6e3f3c0edc783083101e6064808b00de1c6c0c383a11f86049c2258069086e0bac00081550872003423d837903b6058c03c82eb018a022c0c383a100de1c6c03484370192051c0008e971c9206b413687d3023a112c7e1843906f2065c12b8c8319260ece18e80a884af13ec7e7836f076628bc50e89ad032a095c10443b38e46146428b831d19e50dbe49381e513f5065e0cb875b127509b613f81f3059238ac27d8c7680f3022c0c383a100de1c6c03484370192032c074807900023a5c00687d3095e3b92006c3a1001901e60458187074201bc38d8069086e03240dc836f093e1f4c03c800d801a047422583e31f8503a60aa84d28193022c05080c90d4e005c7a3806900de061c074847d091607dc13683b30e361f4c00684f71b1e3bcc2dc8d4087670cf40458f47030e03a41d18587014236643538017019209b421c806903ee0abc2458485061a37ac0cf82a5091e0b22136c47d00de10741d940e98d4e03a47a3806f0d4e028423c826d07670be46cf436f84ee2a2a136cf4700de032423c815500d2028419e808b083e09b40cf82a5036a0a1c14082c9055f04542ef426d861212dc2598a8e81d3136405083b306e1032605080cf0116028406580bb017a03241538d99067a01d403781870d860efc3678b03099210d47a8836f083e10ec63d811701ee3574532821f035e14e407482bb04da0abc1fb84419a2234044948ce2886b022c05080cb017601d40c38b03061a1214064806f0d9e0a9c19e85d506de107c63d8d5d10b90abe50f89a3055e2882136ca2b145224dc1368a2687ef0fdc4fe89ff132a0abe15082ae81d313ec4e589bb13a20fdc64940c9811603a4073818701910ff603a8069030e2c0c73243bf81420dc437b83b387b21aa20b1c06902c508e605084df06e106564be896d047225d427581948473254c4338977077e08e20cac95312ee14fc150844107661b2c4bf84590d1e1b7c27381951a710efe4bb85b512fe114c4be845510ce100c787896d083e3ba433a8d4b1daa242c79c8948876b080c07743b392ee16d44be8cbf12fd0e466348c3502d633120e7c407025506fe5208177153d067604280c51d85042e3fd807193b601c408589d50806222a085c19d077e073c4ed851111160e440df81ed04c20ecc7c385bb02160afc32f8bfb04910ece0e789bf0766273a0dfc9cf131a))) (q (ReplayFast.packedGroup 6 0x1a1c33b8d67018d09be17180c7003e15441378931142909be0638dc709160ae43da86751a960b8c00f855104de242c483426f89161444063801f0aa22f5433d86070cea352c14d8541121609bc0a482710bf1122e1718bd50b510b8e171808104870b8c00f8f2117aa090c3a88c250c490b8e00f859f0916090c171448b803e167c3c7424b849623421cdc2551ce6031c00f855117aa0974468839b12f6242c3438677161225aa1cdc2b904aa0b2413c8081003e167c7bd42ed907e22fc1488654818f0bb45ea8979018e0a944828149003e0e6c121825d18350e6e063827905720e6a176c0c7054a2f5400f8aeb184a0bb42458ab685db091c12181231179031e0d588bc803f0bb4063801f0917098c45e4435992e144c64c401f803e2f54063826300123e1c27580ed1de6219477a88aa803f2f5406384eb04c603b412a82bd058e0bb47798d550cf6181c43288ab0412038c00f814914e629d40f48dc3107d0bb606382630012062e05e818b1bde199471082ed1aed0c760a7854f0062033a063c0c70f1d0b5616a85b70b6a28d216aca330b6628ba137c2d304de0b5448342d39e361dda135c5b51eee2422126c1751965092e4bc84cd0329031e1358435057a2f546ee827704f609f4152824b049a075418e808d0916031c16980cd019600b43998047107e052443240c781f6080c0c380c68917032c27a80d908f7112419e84c488d3330c6188175192d0c766ee82a5057a09dc12581d517aa0af412682d3019a11a4065802d001201d408b80a90a9a3d0418e446988d2011c0ba8db7022e0022234c0ff001110d615e8f3484d7074c13544298a46139a188cd091a3a0c4467744199bd6382a209c5bd1de6248a204c4db0e92050a1fbcef31aa90f0e2de85208253170c17a803302510c766598cc1063a32f20dac1b51d2e20c20b6cc5f02da30aa1e0cb2306920c8c18b8b1686470c8c3ac4349963a344418d8cfa866710b406a8fa0864b1b4417c431f87820f0c5ff4229866608a4054431986a60d3c59e8b3902d62d22189c3d31e550bb602b832b1cc9097e4ab833684531fbc114831f06222c5a114cb110632333a10ec4210851010e3968f0e800300244e28043032a000410e4043942227140218a17080611543768f0f1432107c6b38e53056a114c33a89a11a9603fc73485988087271450b8a0d126628643158a0904be268402182a511ea285c2a082291419097e506873d0c2a19344478a08843b284435c8a191342282450b82079dc23ba2000c1fb142209844e280010d72212c15b8a19142e282465f8a0d080603fc32c849902c604aa083c7a7104e1fe400082070a62114410e882d020e1124407881901c60e742f183490f7e183c1528f2100861f343f58e7f0e3d041e223821d040e14c422888270002041c417845908d20fd440c80e3073a06943db82ed1f0e203a10ec2070a621fe400088270b6a20bc499882c840f1e9c41387f900021154201882d040e11a42da882f1ca6359c3f58675056e098c07f86271a9604ac192890a840f209c3fc87a7105a100c00082070b6a359c41786751ca6352c3f5890b01fe0c4a103c001104e1fe43d3882d1032112440785e30f7e0a9407180430d7e1faa081c5b50b8900063fc841900021a1c33b83f710590006204882f032a0a8c15a852d1e96242c29887eb0aa207b412f876108fe081c6be821d01a6040c39980010262178420944198ff210244178195083210d448585510aaa1fac23f80ff0f4d10d634386770a72355441644198a72102441785311f9a20b434386771aa910260ca87f9104e1ae43d343f79dd220621dfc1e711c10ea62dc847086f32254096429985321eec4eb436f994a146469243398d2a1d12192c551005e080c6d843138aa21cb2007c0c5001d0c1622a85b70dbd0b9e2a0853f119d0a2e19e845705150a361e983a485171994282838a850b112438b89b684db3efc7328664841711e46ac41af88923d920cbc09100ce0a3413d8025099226620c7c3390dcd0626051882682830fe44554111830609ca064c1430ed101e624f852a801b003403c819f0192039404580cd019e02f405d8141020a048c07b8a69156d03f612d898881f332cc62d816f19050326064807500d2022c0068079033e130415380e500de1b3c10d8da5043e1024569830d1376270c0c4866d088101e600680e50116116c07c8217022201bc0c38b03074201e418484b70abe158c259880901f9044604580e501f2085c00680c90246170c2258111019a033c05d8141020a10dc1d08ef309d6063c6f985bd0e4e156c2af8481032d063e6948b2f004233da088c0e501f2085c06481230b8600342e081111de613ac67b814d937606244e1411181ca03e4095800d0b82063a07cc08b01f103f62e08e2b0a4100360458111001a03e607e871b01f21ffa006c111054a0394164827f011600343e9818702450036064811101ca112c15282c9050a0a0c6ee8fcf001a033406780bb02820e843938df1156d00360728111042e0a94164845b050a0a0c064808b00d2061c006811d098229ac184807882230a9407282c9057609fc6ee8fcf0192022c554856914d2044412d894118fa315449e892f127e24dc0b884450542394c58786cb121a01d403484c11e3d04464d789b1135232fc4d140e581ca03a4088814d1f9e) (q (ReplayFast.packedGroup 6 0xe2c1a18270872705242e9430f861e0e4a17fc30f05fd02a61fd80a886370c6c0544317862e02a21a6c451098d0c7e18f834c8087100c02143c188b6102219ccea906710eee062861a83ef07dc76b439b8226142a1b7c95113121be44e540a38146243218fc31f17ea0f2c698435b830a0a9415c8292869b2fb468083c51a110d261f184350eb50c962378324866f08a41c085288647202c1864311825a002210cc21907d50b9e4058f2a85c7205436442d590161032169c0d7059b0dfc11442af893e0d8a027c04f12790a7e4018e3b178d0a5e1a68530850b18dc20784eb01da3bcc1138bc484df0cdc13780a884e701e417c40b5949202d2136c2851cc609b46bb423b9a82350c2b78d32846f25ec0718a20844f219407188aa840b0f6475041dd89923bc2051c91b009f013c0518aef01c9028e429814901462322027c853123624fc6b386751a963d2c48a82b704c606ac13b89331216013c49b419384ba25e20c4c67707ed05260068110828f3cb44184111905206243f482ad0f4a1fdc2c082a1028e096c04082650fb6394c2a0882b0576064c3e58f210f7a028c0a481070222109c29841939ca620ac2c082971e9a1ef20a3c1890fd21fdc0a385b3105608dc7a54147854216040c487e9055a1e943fb85b90576064c12a8265058e1f6c0f585411ace389433a867b01be183430b86070b8e1cf40c082050de2090c298814707ea1544218845d0e4a16bc3578d350f0d064e3fb85b905760a840c487e9055a0b240728581054a0a8c3de87db077613340f582590a8219ec340861f0c0e064c11341898f4a1fdc13182b703ba39cc3de8bd501020b243ed827710520abc0c441dd8fee1e9413182730f7a07740838829053e09dc15187db0a8208ec157c2b704c616cc6b3882b0cea24cc6a585311216013e07f804e853f1fdc3d28263056e09cc0ee8107105216043e587bd03060a7415882cd0b6620ac40b8cbf1dd614c433a80ff1a96185c1ad890a83bb1f2c3de8263055e1f6c41481e303060a741588581088e077432a8541085620ac33a867b0266185c31681e90d6e0a7a157c829055e14fc40b42af8596078c28884470caa16e4215867b0df604cc316829f8a62358c40b42738f4a3f3c3fb423b83221f6c12e8ec50f2d08de34386771dd2205a11ac2a3104107d62db86ea831b06340ca41df80ba041477841d98806049201dc03b1385074e2ae81f50a6d055e14f88e081d3276c41489af117a0034482815712f203a451481d30e7a26ba074c8bd135e20a40ab80e503b21a240748f4b05a903a64d780e90aa2155451982bb03bd03a64bc89af001a241407481d38c1e18140e940e981d226ba0ecc8bd135e20a40ab8979001a241430381d39de61e12074c61d01d1055e006890510963ca46b6893d05aa09fc15484530aaa166434386890d1617746c3860103a628a458181570dba02c40e541d3911e287a0abca1304ca0a8c482829d0126111409a80df06f20ee410d866107c20f7c753831113f903a63f3893c81cb22ec41382af135a074c0ca81eb145e0a8407281570b0203a417382c1055a07640c086171d0503a6169893b01d20abc4d681d3032a28bc15085810fb1074e169826513b10396072850d05cd04460f582730f0a060411a860281cb039408881951bfa0f6c5188a2f055e26b42dc8a7d0a9215546a3411185a6039451882af135a09942dc8a7d09f62ab2072c93b09da0b4c15789ad01ca15442cf8111032a099427d841a822307ec16982af135a099c3198f4d120503960e982af135a24ec16985c1145e09940ca8541053607ac155858104aa03944818f1b0221074e22f85ab0576074a074c0e91205074e49d8157055e26b427d89e882af276415781d305ce055c4d68699144e03d411d41d3855e0b4c1738323135a0ab40ab825503a615441a48265032a07ac11b860f0cee0b8a1a4c5d905cd0b8e1718a2e83a711741e88db31c6e0b042d58db507e6170416381d304ca10c2191c157144e0c8c11dca2f05a6095415789ad0aae08ec4ec860f04ca19dc1714323855e03d44d642e7946228bc16982af135a27641328e5303290b4e4ec82e7055e26b415d8a2f054235bc6b6819503d6359c2a0867b0c0e0b4a171c2e303290b9e79289d885c73bf450e42af945e0abc4ec82b711760b8c0ca82c91e4a09dc35b8d67144e19ec316829514390b8e5ea89d8855f276413188ba84f30614063427180d20aba137c34906460f02135cd3b06de14542898c8e84130ae41678279018f007c15c80bd14e23882053c47d0d35007e0638209003e029c5ea8c1109d61e2c0c6c541031908261048270803f082413780a7018e09c4739808104d6029c13782711ce6007c2a8825d05c6242c34485c70d3a090a171c1e718ed09c6131800884df029c00f85510a82090c6b88668848709742bc4209818e007c05e84571c4237bc735854a831b150c511413f827e0632053c01f014e098c2a88bd5041221ac48586870cee194a104c243014f031c15c801f0aa22f5473982c90102304413c85b5014e235446b890b0d0e19dc1738d54814f06540f380a683af101c37b8075001e0332053c0bd03ae091c05340c78412031c5ea801f0aa20b8c4bd890b0d0e19dc774896a84132f54245826f06da0b8c1cd80c704e2241c0a48209144109c600f85511216) (ReplayFast.packedGroup 6 0xa842248135011e109a215c5191a79068e0d188488837115c224854b05160c9c7b2440f911a106c42c87ab117e115c00486df118a16dc223840f118510a60c181e30cad103e00488bf08ae105c22488b10a7e109c04780a1081d109e6cf862f06c6033a20dc009117e062c3d5440f8efe2112204c0c108f61ac41d1849287f72e345c2899b17050fbe1cf854c87c72b4c2a643c5805a29321d7cb1912522c7a1aace6b06a9013e027890c875b155c2a989b2874f37bc00443a19cae0df423e80ea86ab197c127434d9b720c3a09ec5ed02790d2e29685cd0d0d0c7e6bf8e62862b2c741a98ae4860f10fc3b543039d723a24174860a816b0af405a4201896a3f020e4c9d10a5a277201dc157082a134433e85fb123600ec1d641bb965a00844c98cf11a163ae471b8314834323844e1803b0341045629f810a802b06ec00a81210dda00540bf807504ca098c08a848d09d61f5c0cec2971a7d045600a817f00ea09943eb8015024204540dd817f04ca13ac131806d07de01cc021839f02aa0c1a0bfc01504ca046c0dd811504c6048418184550dda0b440bf819d0e2225c44a2896f1e960a843438677106e105c4b2419d978604cc5b18ec1005a0314526417f8376005418182650236048408a84eb0dda11541318255063e06740bf8b9b179215042298137134a3c643eb8b6f126a0314736417f8376005418182d104aa048408a826302361154376826509d60c7c0ce8065039215041008453134a3c642aa893512161a242fa817f03ce1f5c13c88fc839306ec00a830304ca048408a84eb0dda098c0998b69193600b41a58d3f0c420e7c0aa81c886971544021419d934e28942a084471e8a2ff4099813716d22e4c20b819c863f038c3888bc285a304840dd801504ca0b4418186ed08aa098c18f86af073e15b46f78c33031a0f1218fc1211e0e06ea183c1c919350c0e0dd81211bde04840dd801506061bb4246430383760054117830305a2046c08a826302420c1c18f834b1a3a30cc1d98cee86971c0c369822d069a0d2c3aa434d83ca079c37282790de90d2e0ce81fe863f2f0c0998ec1018a2d8a183c06901520c7c6498d310cbe39942ab855318ca34b440381c5122d0c0e00a81bb022a048429883030b6a1234054831f1926197c7c486e28607048423681ba836b0a040da42d1802a06ec0908800853f32fc3f941698d6636fa0a9c5b10dd502fe2eb8dbe802b0e8405f819d011e00540a98073022a048408d87f31b5a14c41fc81a50fa209843f0829f01ea1c3c5f38b9913de0ec4385413988aa0ca40b440bf874200540a9807303760454090811b017e0ca478388df0a6204e43e88261053f1f8429887f305f60fe44f7870e82731d8c3f983f901c61f1a05fc0150fe60e8400a87f1088a054c0dd81150242046c05f829f0216160416887e104c23e3c3e884eb01c63bf45998b9d178a19d41a58139074d0b46090810b0b02111408a82d1099e14c2168c3f901ea0d341a58b36853f00543fe829f04c21f842aa82cf88a60ad4390810a853f00543e880e30ffa02fc1d087f102a6048408d82670a860b3c29883f90aa60a7c5e242cf8fa2150c071812102360b440498355059e1eca168c7d10a86038c2758b32859f13ac0e98bcb179a0c1c2dd41699e0e0faa05fc11b02420b3c00a815300da04541fc8531017e038c09983af0fa22d4c13082d107de2ce459e8169168502fe00a811b02420b3c08a815307f214c4036830304c22c0c3f083ef0cf22e940ac80bf0f890c0e00a811b0fa2150c2758bb682a700541d081210236054c02b807b006600b43f887f30ece0c0c3888bb2860704cc3888b4e859f3afc5a74153874230cc090811503760e8400a8f0711be3e3c1f0853115a613ac1308da301521c3c3a782ce802b0e840dd81150242046c03a806902a600547838303030e0f443978c3309d60f861f083e319ba266c68a43e3862e24a467343e19a0633441d98cfc8663115c19843d19cca0f421e2cd1b19da0ecc697401582a606ec08a801504ce15840214015874201d40dd811b00de0bd40a9811502423c3c2368f07060613ac13385bb030e005405b808b1ce2309424484290951054e0dd81150242054c1e28b03030e11b4021859f07a302dc342415384c201a40378075074206ec08a8121078a0bd41f78b03030e022c021839f02a6095a1e2c06900ea06ec08a81211b7e3c1c63d8187016e147a1d0c1bb024237ba181cc7b1cf6099a167c71319990aae41987c4828f0a0413a8146837706ec131821900ea1fda138c3030dd108660dd826304c2095408589510a82359c33d85c7064215fa0ddc121022201d40dd8265043213ac7798d2f0e2202a450d4219822208640c382711c2d07260e48c3484e3044410c812100d204541f781bb04ca0524612807509ea3aa412bcdc90bde0ecc0f442198742086422d86ae8433044408d81150fa6048403483ef04fe06ec1328277059e1cd46f48149184a372403a825701ca16e410c85ef06920ecc24f81e884330e8422e8dc90e6a152410c81e91de60ecc68d42578e6a0e842d9856709723f0a0f4cc5b190605a461341bb8222003408881bb017a04543f385c104ad06ee088825500ca042c4c488e1123606ec0ab818303c205f42f985fd03961e3427680b11a960aac2c08f4b0c2e27740f4845f048a)))) (q (q (ReplayFast.packedGroup 6 0x24c5b685b5103a178c3ef8bd504ca1fb412d8b4a805f041c0fd8f0d0cfa172433d85c70bea132c12c8295103a14fc01787df17aa212c13287ed0f9e07bc0f2825b02b23f4c3d1857b02fa0fd4298806514b100be29f811101c60ffc29884030d7e1fb4017855104850a56347811084b30a840fd84450222096408385b700123044132846d080614c43eb86ca84b30a840fd844509960eac27681fb054220dc33a8d4b0bca242c12c85530a610966004890b0aa20444201825901e6231c0e342598222010c004402f856e098c07f82030c4e04ac0178db083f707ec3ea87f10222096440986b900110966229881104b21f9476a86870cee3ba4406425983f61f545ea87f083f71fc4004880d022209643f288110536098c775867b0c5a19d46a582b703f60a542988103080603fc31388130256242c0178551076909660f582591cde20421abc039019d0cce3f887670fe50c463d982a98f820bec29887b902220c443d881030f860ad4229843f066619d46a585990aa20aa423f80ff0f250aa608887b906221ec408187c3056a114c21f83330cea352c2cc855105521e4c20180ff04c6080c39c43338c462f543d743118622081c3e14311887e04443c986b90d761eba154c2a905760adc3e187b108a615542cc87c10d0e19dc77487b885f71ecc3dc82fb0f8632fc3e042fb85f61ebc08886b90f250bee3e08d670cf618b414a87b8814731fc1308efe807700ec79985bd014631fc3b98b80858313ac77984888437320c1d98c88843309dc18041c38802101c014853a833f00a4442406b80d6086a04dcaef013627444e5819f15de00ec774876f13110506779840b0282070a108c075043107862488bce8397011419b4141828222ca0d0c76706ad067e04d851101d2276c2c98f830051026e288809b14c603a204dc09b033e0c4404d853f0076262417d888716061fdc22388e10422246c77486750bfa23840c181e10396068405886dc84230c4404d853f05f6221c58187f70076111c22e84ff04220b042268551030e03f433583f50a4a033c022818e8623272c04dc2fb0576026a17dcaef14c638ac1b7421b89ea033a106c0c309ce34ea0f7c2a302223a9c17d820d03de0ccc10d420d86220a8c6e8820c8623101c7d142fb9d4e04445ea8311085a00f47ea82fb0b6a0fba188c2210ec60c420b3c95702cd02fe05f8f37076d0dc6062838106e214941a4800119d6168468b44b78a4a0d2407243bf877e039225acceb1a0a24a468b44a9820e12663f884cb0215124e38887f2827704ec670448f84ea3bba245c541120912265978cf711e2343a238cd0d125233d222fc76719c111465f8802117d1112e3b38cd8863f112418f89b70d4a082c003830d0d61108e39784eb0ebd0c6e3cc8c290635107620e892913262c5220ecb1b0042335218ac31519fa2c7c4788cdc88371cbc3af43f3857a197c5fd8e00875f345c0108b24875b115471b869311bd0c6e5928d2b063634121bdc3110697170c0c7434780ba02dc1bd81050ee10c5618a8cd113262c4a18ac021075d0c2e06989b486130eb43814129862a2c92064cea91866033a03cc0790892002403c8449083a107c2018261160603fc37d83eb02520324095818708da02dc1848ea50b750c26210841d1ec6255c167830916fe05bc5ba4309826e2f5c0b78be2859f2f7409b8b7916ee0ecc5bd40c980f2100c07f841f083a09841f5812b0c4e015c3f140b58fe60b3c3fe407982220b2c37d8ea50b7a02d4294834b016a0b2c37d8ea50b7a0d1c07f82610d820c2c1848b030aba122403c80c908950d2e1658ea50df616f407f8b03016a107420f83f30ac6157422581430a4e1d4c03c80c8868f0d1c05a42cb85962f5401d85bc85970b2c44340b5884602d45ea85c0816b0b2c0728c9f110e13ec05a83be85db246c0f088e08147028c49e419f8fee0034443403b8fee0bb401d8a63033d0bb601d87f5033d00ee01d8f6111c20bb407285c10f390bb601d88870df615aa159c9db1dd2272a01dc88700760034113403b910e270c4ed800d0076238214ec4e711e6328a113cddb044e006405b86dc844f041411380f701f6061c067422784c207b41dc82750601070e275822701da2f1209dcb2111e233fa04dc5b308e100a604d81c311661e9400480a1117a39b4150885305620a7420782bb1ade095401485e70cee26f2014c0cb0162114445e82ed027621946b385410cf6171c014429d917a24cc7e688650d1a17ac17641c3813620fc1598853038622f4459829d081e2bbc2188655085219d433d808f0bca18b4176845f10c90bb65ea80cb0bb621da14ec09b117a20fc14e88b3060e22aa159c09b038622f4004801f05b6156417687e701c9070e04d87a48317006400586cc813700247c38009089216dc2da840f091636fc206809b0316106a04dc0090b6a103c24584491b7e109c050808f056a114c2db84310162031405e809b0696070c266853510ad070e22981c308a60a841598cbf109d0d2e421834b1075122e3d4853105420c1c3d0445f852a22aa0e1c1c310ad026e41e88b70136214221ac449019a033c02c84f508ae0cf40978f04800b00144cb443180120394218840f0c922222218c7a701ca115c4568889086206545ea8879040e2302218c8ad01c6002407284171182359c33f85cb088e) (q (ReplayFast.packedGroup 6 0x1862049c00d00120b6c088406b801a221a00ec01d001a002401d811117aa0ea416d8877005200ec072879110a50076006803b01ca0ae415d82b710a6103c00e8876801b00ec0068fd1001a04440a4806b003e026c48288dd11a216041508393055a394c0f58675120e024c30b409b801a01ac15c8111003e052401d80e50136251c4bc824b0caa19f42e481e704b6147464b8c7709da082c7978211019a27dc0e882e081270604049409b829200ec4f180e480d7003404d804f029200ec07281e500d6237446881590916311c64d880302c101ae02781490076039408880e3042201ac4f189788137003402781490076039413181e50136038e0278149007603940f2811118ee064c266806b0c9e325c105816281373dd44684093817a143476d400d8222003401d85c1077e327a035c03b01ca044436b84288077026c288803b01d201ac049899f142a3d2c34386771dd2281a049c511007603a4049840f1156081c43b409381ce024c071811081cf00ec07e8093054614440748111155200a41328d6d04fe03b433a8d550a72087c073808c81db352c323890b136228844478a2a81c72c0c04640938a2200ec074809301c6052448388dd1ca62342071c11100120db441f40938a2200ec074809301da359c33a8d4b01c603cc4d140ed8a2200ec074897b128e3d2c0c486868127064428880e9088e0444049897b128e3d2c34385dd0cee13a44b0819b03320c7460940938a82225c6b3408d9bb61b7405b860880d70d140358511007603a4223808d0cfe172c33a8d4b012613a406f80ed01e6251c46e85e3134503ce7a582368127024c4838f4b11b903b601d80fd05460d14088800904ca35b413f83790772045c06680cf010a37fa046c345007614440748ee9082a23e4035c149001100ee0468bd501da01ac046803b0052074c1e040ed81da00ee03584c9011a044400f804f0136083c07989610cea352c01d80f712f500ee088801f009e0ac40a08d810a5a13b44b98009028a00ea079c905020225e2035c09b011a044400f804f0562083c079806b01ee050448281019426024c0048263020228a40d28a1e828300241318101028207f44998a0a828324cc47f410182ae044207bc2b11466241c0fe8a1480d701ac0a080ed811a0adc088801f04c6376c164827701da02dc30480f7060103b606580fb060101ae088875302be0a140768743020202dc035415f8222081401d4157839600ea079c97901e619d41fb40f3813625ec6a58d8109da12da046c8870136055c046810b088e277415a81110306023c06680b1056619d433f85e51a96172c0e381c909d203cc321803a811b277415a811100ea02340af41839cda04420afc2b31aea07220abc20f01362774085815702be274418389ca82bf044401d815f040a270a0afc20f11c2246c0c1810b0bf2057c2cd420f841e0524165420f829204441b68008839703fc10b41bb8a5603340e580ce82bf044401d80ff04c2085a0a6ce49031d03f6443815f041e16f4088800d029a03f41df8205192231fc10881ba82bf083c2de8111001a1f9c07e815f043231fc10885bd0ea1083e2de8111001a2aa42b48cab041e086608887e705d9083e55481110b7a15a4655800d077d08163a180b705e107ce019835683df0d3417f41ed88920cf422b87530da2083c27a41cf893e375a0becea7073206e2051c0a302fa07b40f785bb00f203fc0e7804314ee38c20f7c2630b7507b603c840504e105f60518079080a03fc0f685610dd205f436041ed8b72028e03c840503da11b47c180ff042e095427d80a283db01e4088840508d90356116810680f300ec06a80791e1d035601d8403011a03fc06a812b0d06189a0edc31103ce041a06ac03b080637bc07f801506960492046c03b080637bc064808d002a063a046c45b0076100c07f8f0f008615840ed80791e0e237c6ed812b0c4e01bc07780d50119076e10e801f1ec61c1a046cdef01920c044ab808d018a04ec16740f981f20ecc66041b589d605bc3978c68827713ac6fc80f9076631940b78cc0811b09d44ab81b50c9d013610d8c928077013409d87f7001a0b6401d85bd0d7a07b4046814c8077013409d803b002a1fdc03482d901fe0c0414081ed1d9a02640ed41ed830e2c0c10c41db809a04ec3fb82d9001a05342de806f00d20314294867303b6022405641db81fe013400a824f027600ec3fb806906020a0c02482d908b60e1c1f28079043100ee00a87f7001a0b6422d828703da07cc0c38343016e3b3404c8387029a3d8c4ab803a829b16fc1df829c8277013400a80ff056e07bc088404d822201340a482630486116c07f8ea512be06ac09184eb1de609f43e483dd07aa033c18a8e270ba101363fb800d05b216f409d826109d63bcc5978ca9077e1d440bb86bd009a30f209dc24305b216f402480ff0fee05343e481db03da01e474e820505060334405813a829b090c16c85bd01fe048c06f83f507ba053416082e512a2272c1de89da829b090c1ee82d90b7a1fdc07f8123009201e447089db029a0a3c113414d8b86270c20e8093029a0d62121c24301fe04ac2e2826104c60c84209424381fe05f40954219802a3ccc1e141ef80d2007c10c81aa82fb098c2e0809b0b7904ee20e813a80cb1d9c673402f820e07ec2658259022200bc18880ab09ce) (ReplayFast.packedGroup 6 0x1a5413c85050326074c0c780b5017603140c7828100fa025c018825681ff1a54032404d809a03fc3cd404d809a1a5405ac18f00ca010c02b875d0619013607f8695031202d403282fd0f36003c2988251009903fe05a80c70011013603681fb009a1fcc3b38ce8816b1a540c740a395ae1b1c2488af480cb0194220406d8aa61ff202ac073001e0bf40cc81a30502096c1f5805381fe068c0ac8281065e07441cf83e8809f0664076400f8332087402a8043052a00540d1800f00a6338c66c804f003a0a8c249405380aa013c0cc8053043a015402182950502068c00a800f00f201ec160803102ba1c641a781fa80a7015400a819900a63c8c02b806d07f604dc5f6405580660154253828480ab068c0cc800f010e30ac0d18199001e021c00a8cb9034606640078087006602d403d8055014502d60d18199001e021c09c828101fe1a4c051c16b18bd021e0198057065201ea032c065062e0ecc667406599b2266c67d4043840a021c01e8199031e043c0218e5500ca066414081a3010e043c1f580430972046c10281490546096c2738e7301460e7c6a4856680cb068c0cc818f001e08140a481fb0fe63e3c027849300c9013e0cc804e810f021c0cc815f02ce005431382050292068c007838f030206243fe80b50aaa1f82043c167002a066409382050292073c0da832f07c2021c2ba8440836b0f9c2a64167833208140a481551d8e1a520aac199031d00f601e8da8828f1bdc04280cc8283084c1308265002a06640a081459c6e09ba0a0c19903463df424982270192063a07cc53d05e9031e0c9800e810f0b2404383170281021e657899b1969013605487111391003e03a81450502003c04b80cb044e0324063801500d2021c05b804d030e2c0c2758df9036a03e209dc4b907c5021e1288086812f197c7368166810f0f8c186400f80ea01a40a281471cca01e40af828100de021c38d83ed1bee0ff471b8015001e089c064813b043615142b94087828a01d403481471cca01e471b8015044e032404b808703ce095c75d84a507dd021e1138147012e021c0a2807500d2399403c8e370192031c0aa86d904f905766958ceb0766345a0aac15f002a095c75d84a51bfa167c2a64147802a003c0e940c7828a089c00a807500de01a4151808102c20a04063875d09ce0c346b7827901161c6c282818718f6074c0628146818f087400a808102c20a8c0a2806f018e37646b78279001e025c247838b1bfa0ff40aa40c7844e01d400a82a3028a01bc034815d001e02b414e808700f2074c0408161018e0f6c6fe8a7d0a8e15320aec0c901960dc41c0834900020574388862883db07b44e64145828a089c03a80c908810b2665b8cbb125232c20f6c767000105161138075028a0c5c4cd80c919b100360f6800c835f06bc00641d983b20032160c3ad0019070e0e1800c827304e4006415382a600320b4c16900190aee181800c83eb07d4006418b8316003215ac40900190ace198800c85631bac00642ad886a0032151cc1100190a761e8800c85370c14006426d84da003214ace8900190a3e6de800c851711ec00641d783ae0032143c4190019010e021800c8207040c0064285864a0032141c80500190a06783800c843b0874006427d8e0e003213ac28b001909c6322800c84b71bb40064259899e003212ac6ad0019092e2d6800c8487104400642378d4a0032117c6b1001908ae332800c844f105c00642198456003210bc22f001908467c3800c841f1a3c006420d9aee0032103c46500190816787800c83fb390400641eb9f0200320f3cba9001907967aa800c83a71a1400641d188de00320e6cdbf0019072e1ae800c8393368400641c78c1600320d1c4550019067e230800c8333100c006419388ae00320c8c407001906262d8800c8307116400641818b6e00320b0c5b50019057e236800c82b711ac006415988ce00320abc46300190526224800c828b003420b8075028a0ecc67d41458192333a0a0c3b31959044606a843081e7327c2158d1e81cb23a469540d58012039406780cd01e603dc05e802901aa3222074c0fd00ae03a207bc00d067a07b407b40fd801a37bc0738da101d2031407e4101801a012422b8449017a0a3c23b40fd9cca35da07bc00d08921b44305837303e63d42079c00d0012039406781ed0052002407280cf0142033405880bd033e212406a80f7081e13cc07940f7801a002407280cd01ee08a41c08029019e02f406a805d09ea04bc1a480ed0142027c22483450a220e342068e191f6a0c3c64d863b1b1a320c0ad8bac81ef0034014800901ca03b406780a1019a02c4224836906c20d242768381017a02ec0cf884901aa13d409780f3071a141c281840d0746135a079c40f089e125c41a40ed9bde0032072c0e50012038c196832b01d300342248d9f018a1992072c00d0012112407180e503da109a072c00901ca038c073c00d0892175433280c5084d039600680090892039422b8d9f067a03141c583cf0a950396004800d089207b46cf40e3874e003206ac511001202840d140bf99de2cac0108d1c8137003419e844908ae0c7c1368fbf1afe082c51f4093936e0032035c2970419013e05f800c80772fa467783cb199d007606a81fa801b00ec035801d039a01ac01d85b9001a22f4072801d10ca1504049804f03ca))) (q (q (ReplayFast.packedGroup 6 0x32409080cd033208a402e8381032600d418684b9017e169c14c40f18322048401580e981920396066822903760e04057c0310a4902860c8802b019204840668263012e060419b4097832203240668199045201741c0830d03961d7425c80d5061202fa015c121019e03340c880a1013e00ac1328263029e025c1b4871505f2035423c89f3015e03460c6875e815f0604139409780560484067809f014209940a7819900020644114865f03d100ae09080cf013e02840c8802b07b221bc0d7402b8242033c0508149019a0644024802b099238a401280af0452082c04b40af8056132401281910242033c714804b83d604840a480cd032201240cc82290cbe01741bf88ed017e0a64130842280570484067808f019a06440d780f7005600fc292863d084500fe0cc89cd032a06944e9402b83220484067809f05f20334058819904c227bc01f829903d600aa01fcc9d165605dc61b402b939a262c07889d280030b9402581af015e06440cc804b007e24a41728049096a08a45618c87024201a408e811700de146465c80bd17da000406882a3005605d40b7825d016a30ac62f894d15a6129475740af83220664025803f12520d3c1a880e316ae045c0628bef026e2e1a01fc2e50cbe376c0d78e65061a14941a4848508f20004277803f069e1d9c63380af1a6d012e0c8802105ca01240cc84c9004a03941a2814901d2033c06681110cbe0174732830d06fe2c1457f84f5164e12ac25c81c501b2145c05f8aed072e08cc025813d0c71044607482e5045103a6072819105ca066407440f39cca14a2072c19100620084596819100620664072882509f21d72072c9291a15035607280d501e603de071851906922c144c98dbb190d03ce06a8349019a0e0411480e507b20d2406a80cd0c7a2bf206ac0f701aa0dd407284b50692015c73280f302ae01243a040d581aa03de07280e7986603dc07340d581ca0d2406a8519153e320c0798a9d1252055c0888c8681ab0d2464480d50242045c5f881370ef618f45c4411180ae1d0473240e58322070c08840e381c62c9468b89931a09038e1d78375164a2b5407280e3023f06bc19e814907a60382072cceb164a0374071c0e51a2d0386049828b00720be423e84790e1a0e9206ec00903321c2206dc32d1865035e02b80fc817b2ee44948bb4816f0f6411440898326022411380c88113063c06380e2809b08b422f403f869e325a01ac0350712033402b819f0716032c044802d0046091401880ad0012066408e8117061a037463d84af08f209dc2394035833e02dc05e804d006a00fc1c2842f0012035c0c38121022e39ec63d89e70c9d035e0648228807f055c024803f06fe038400481990cbe257201fc04d016e055c01880490866025c40f834908f2000406b800b05aa0bdc05680cf06e2048475d8319007d035e0ab8049086602ec17340358176067c0ab8049006a10bc21980d706260e1201ac157009200d408e8008806b170c05b80bb019e00d4011812f0599013605b80bb02ae00c40248437023e008c093804d0b860b4a026c0310176049c08f804d016e008c21b81570092036c09c8ea705aa08a209cc2410819036e0188127023e10dc0cf81570092066409182f50272123c1a482290cbe0dfc47680db017e16bc12983088273033c0d681a702ae00c402483490452000432f837f01b60a4c16289cd0ece2c4462d81711905049e06281b910623a9c1a480011d92048408e8d6f139a1d9c5a8411f8016146a026c0bb086e02dc0ab8049004603641bf8e13067208a2018c11b009a00c400481170d2a08a43ae8fac8237010c004410f80621034021c4c9004a06240c0804d0062055c0248043022e1a541148e0f0ce2370405f837f019a03fe0368530809b00c402681810a461a540048043011603fc090810f0242046c32f8f8905d5046e7c780b4821f13ac1f88ad30eca209425840ff809a00c4004804301161a5411480ff0cbe047c55b40ff808614c40c481810246043c13080fe821f15a43dd80be81ff1ff408589330fa1022e0188009009a010c2648025031206040cf8157009203fc32f84871bb60c3448c8ad30972022c08780cf019a1cc404e81b303620d1c7c9841a821f048408e806f049e0b0c0878e970e5e0e42087c2a705c503fe0188009009a010c34a85230312060402482290242047403780ff016a1cbc11084750e6e087c2b481f100de01a41108f9b08ea120442e8737097e09fc348844d13cd03fe034811d0242132401281890302127472a84eb07e22b4c2a386971d5a0a9c4f8824f0fce0b0a05acd1b00ff33b44948d06809b1a540268031033e0d0403f84e709c612840458229016a032c1c48c17005a00241148ddb0242047435a82ea816b0134018819f068201fc27184a104521d7405e80090242058c175407f80fe00740ff407f803a013411480510fc60f145ae404d8eba139c026807f003a1a540fd844b0fe5025e02e832280ff0bf40188157099201240128097019a20940078008809b00c40ab84c900920134012809700fe033204bc0bb064501fe17e8057104a003c03e880b1d09013617e804d104a003c03f404d806201340cc8008809b00740b08031033e197c186805d0d4614141c584c309c6128457e4031809a06040188695031e02d403f403181fe01340c084e702c2) (ReplayFast.packedGroup 6 0x19201dc1911d8e0644140815300e6003c17e80531f85005e17e800e8023029c13889ee800b06640c8803f000a197c01d8750800b00fc0c8800501ba0bf40cc80170a6201240c9803b07ea06040c48157021e01b407180bf097215941868533002207ec3f987fd11de0e7421e8583089e10e41e6833b0c95001601f8199002e14c40c88049007607ac108818100da0cf40a48193009606bc05f84d509b6137c00284948097197c0c9804387b21d2c003403f8332005c298803b032200fc0a481eb042208bc0c082290a46398c03680390126029c17c403f8076005c0c882290d2a170c7548b5d01c600fc09481fa807f264c0fd835316a900ee0cc8191009200fc0ab80430076209402b85d500ba367c016892a8077010c01f8157002e00ec157822b1cc608bc02885011be900ee00b803f0086012c0338189033204841518117032214c4036803a80cf055c0c481910092066473580a706c608ac19e8f65045e01440cb80ea809700fc0c48121054604740cc80170322019c73580a706c6012a033c03f002e066409082a30a6206240368d1c80bb015c73285d5023e367c10684df0775010e01f8189002e0484151804300ba036c0cc8531032201b41998cde80bb010c06d803f0312066400b8121054604740c88e6b014e012e6c7805d016a1fcc1d88cd88087036c01f818902420a8c0cc80170322010c73580a71b1e012a021c191033200fc00b810f031204841518531022e010c033853900da036c1fa806f1a7500ee6848929007501be0378cd3069e1fc2037c9290aee2fac55e86670cd20f241e387f303f6190439540678332064409081170086036c7c780ff08e1010e412835515a63e3c0ce403f824206440cc803f1cd61a84412403f807e005c09082a3008606440cc821101b614c403687f303f61d9c67c4043807e005c021404b9f1e01fa021c1910332029c6c7836302420a8c7c780a0807f00fc7358d92807f13f41434017802e00ae0008d1e802f064402580c9002e0484034819900560a8c02184eb0e5e02d2015c0170096064408d818901920484151806f00d204740008199013e08840338043007e14940158d1d0ef6029c259870480570234015409f822e0484000819915a638ec68e82990b9e058c127408d8ae202d2025c01700d206440cc80fc802f033c065809f0322005c0a480cd009203841c081930422023419e8525068e060409783690872036409182bb009503860c88001015f08a41ec80af1859032e0c880e8800f0524070823d1ea202f40058007062503164c9816c815f1de464440a199ee343c4948d2881072fc45f4892917d9017e117822b00b618f4124402f87f20024017881a80b7016c73080a107be017c1cd80af033201641ec8083046a1e6a057cae71772264c5de40a1881a0266050805b00be032c04c80591cc20464298820107b2031411a80ae818b08041ec806d0126091c7bf40a180b60284117840d0232016c05082d70189035e0c983848197044c20640a19296383c3848215041a37040a4869e8133017c0c182bf01320f7c33882010b5d026602f805901320664081879a8133017c0c1858500b2016c73083d9081a14c408c811301321c5416b84a309d6151c0f585f10a5e09ec153823d03b6038c60982fb03362d1a04cc2210141024e68e8b2b1326342202fc05f00b6026404940c580b2016c73083d9015e0e6c11040998132066411240bd86be1a52057c4eb01431f5c2c7409980be016c29e809385ea3d44049405f80b2016c73083d906ce00e4754871506c20be423c804900be042408c87471efd017e17c83d903320f5c144827b0e9a0dac111805f04d21b1202cc05b1cc2033c01c82f908fa370475480cd009201641b5828a80b7016c08b8009022e384401681c880bb02f45de405b84520f7c728822907be197c55b404788a22bb2015c02b197900fe6448c831252321a015ccb3125232e2000c03f00560644000806901e20f641b184791c3e0baa021c0d71cca02bc0794001805600040c8819900ba0644015803f019a028423c89f3156d00fe015803f000206640c8805b0142026408e811706aa320c6598043083e108473d82b3030d010e0c881990142026408b8355023a064c0378069014201240ad80470086149406580c501ca07dc60b892d1c96061a072c3831cae1f7412740cb82b6032c048837d0c7a10e4745824e808f08e475d8047038e10bc19f8e7b030d011e0628175008d02660c881bb033e055c04c40a183e60be204cc0cd019e01240728229013e03ec1a3812280b700fc0158199032211f423c805b019e03340dd81570312029c04c80e502863d9204cc0c9093e03ec7ae852480b700fc01580010322066408e811701ce320c659805b094a0934613405b88fa0a8c676805b094214942958e570f921cdc397405b82ea309a01fc02b000200fc0d582b7003e09dc02d80a100d2045c180405b810205840d58199032203240f982f9014e1f2408b80fb019d00fe015819101e20f6406481f31aa63d4408880cf019a03dc047809901f600fc0918fb700b60412088c19101cd03c601580010142047408b80f1018a2d42078cbe9026e2e0a050c19903220176114865f02e500ae0cc81910242033c066808f0056032405080f102220984114805d061a1d7406a803e822303c405081910056)) (q (ReplayFast.packedGroup 6 0x1c00281e502923a9c6f3800f0cc6106a007c00101121bdc06380cd04de063c1ca8147015a379c753804503bd0006000819100b500060098001001d004e0c8801303322c7400b865f18c205c4644400f8322003a00bc191015e004e08b8016801f0014083800f000a004c00280070b75005632f822b03aa08ba009c211003a347a007c007001e00140098229002a143406b822f017a12a40714015800e3e3c2c782d71aa63e5c1154013832600ac00a8049001e197c009804301b9004e00a8007001e3e3c010801304c23e72009c5310026011a010c4eb19da2ca4010803c8057005429880a9001e04ac092802b0cbe3df4109814c8057003c003814b0e7603b424c831a802b003c003819903b201e4095814104cd004e07a87e0801f005c0768015000e003c00b800502d214c43f98f8f09520fe4697838f1a55003e01582fd001e005400b80ed002614c40188007000a02a42548d2a8057004c00b80ed0062005461984b5000e00142544017802a06440cc801701b600cc2ea8052802f00540038191000a012400981570332005c041802b003a08ac6cf81af00a2065c0168df50776138415a402b8a622b2466c8cfb06660f2c11581af045e0e8468e401780ae06440cc865f002a0484002807b1f1200b40e4801d0e3100560098075018e066403480fd0116001400381110002336406a81ec80270054108815f0322004a00ac02b018d004e06d8005000e041c3f9804d03f5001e003802f002a064400280130306058437789b909d61f5c152815b0292007427380c31a41004e017804f0a62001c0098015032200fc00b8035013211fc12784eb0fae255c5fe83cb1a0d005e0178013002a0644027800500aa026c02a8015009e029c0c88005007e001c017801701860bcc071811706aa12d202acfcf007d00d601f82b7000e00bc00980150322013c002820315be2b7468e801d006a3e5c02a403f809e00542b4802f052e004c0c88005007e3cf47cb8adf15ba015400e8d1c80ab064c145833d06ca08da01fc04f0ad200bc14b8adf15ba347401ac02f002600540c88005003a08ac13a811e800f001c00a819104c60994017804f000a123424189ef03fa083c272815102920074055805c800f098c017804f042e0a5c00a8191009205fc02780bf0126037456e8193000d00be009801503220014000802f04ca098c0bf8097019a3d1c7c2823115f900be01780150002064402c877d0246004c4f38a7705bd00be0408013002a0644002811d019a2adc4ab863d045e00d2009c03f002a06440248013005e052415c804f000a08446b68055058e017c13681af030a0f640db405f8992009414581f906b6062c2c64055829239cc4af818b04da1634145403f835600540c8804f04c600bc15c827707e6017a01ec7d71a35004e0178015032202e40098100805f00540c8804f000a00bc000801f0412212c0b0803109d615a406a8309031a349a017c005002a064400e8243007a139c06180e3023a030c273802f02662efa01ec0150322013c1528e730b2206143b6817f091a0a5c05f402f89ce02ac0618b5e802b013c01e80c7000a14c402a801503560a94154810701da07ec27380ab018600bc01f8c9503c61eb200ac005007a031c0278015010214c40b08569052e34c4017c0ed005d015601e80c7002a39cc7d7800501da139c0618c2508d100fe0618b64807b063c01e826317aa04b4185812a807b00fc0a2803c807f03b40c7804f0ad227bc0b082b105e500f6137818f01da0154092842d0e7601941328e49042e013c00281cd0e1200f401f80ee80ab0194030818f04ca392410b80ed009e0014086853d01f207346d484eb007f00fc1c083490612015201fc2b101da063c02780051f2a074c765817d007d0196027812d0256034c030810c80bb0b74154405584d60342027c05d009e017400782fd03320154032404f809e0154619405d80ce09940aa8e4904c6066414084eb058201743eb875e80bb066402e808880cf0664076819906f601760cc80551d8d012e6ad81da807f060410b806a80771034044403781760a3a00bc91912b21592002c037000a005c29881d70076098401f403b800a005c0fa819103ce272429880710532275c1488ee8806f00140c881cd000a00ec37b81910292075c01f82610f2a027406380371bce063a01bc00503ea00ec0eb803f04c2005c0c881e7053201c406381470dee05242b5803708763e5404780b10f2a012c34385e71216184c4c7404b8542177433b813512c2037c0ee4037829210941308037015a0b0c36d403f800a064406381f5002e13ac01f81490e5e15ac12f875f1d4e063a01fc255000900ee00281f5021600140fa803b02a61ff201dc00503ea0a7a008c16d162d001600880050a2200ec168826e8077004428882d1002e00140c780ed0e1100460028011002e00ec0c7813b104900ee01d8011807e012c002801704de00cc17b84a300221532025c03f000a012c044803300a72934115404b800a09bc01fc00501da005c384403b800a019200bc1a30332089c00b803b05ae066401f818901120bd410c8f970476092c2d28206807f00ec00b82f305ae01e40cc839f047615340c0803f012a099a01fc01700760b5c0cc807905e60e7c11d818118661a54071808903f60c44268810a802f00ec0cc818f002e) (ReplayFast.packedGroup 5 0xc003800300120014000800b0b2a09f2005c003000e00343fe800d001600443f983f9001d0046006849280170034002810b020e000c0fd8f0d0cfa18d433d862d0022003400587d1001e0014006810b020e000c0fd8f0d0cf618b419a400b800a00343cd810b020e000c0fd8f0d0cf6171c002800d0002000c0fd81070216132c2c2802500261f840058c92802700347c78fd280231fcc08a8005001a000c0fd8443020e132c00e81a0801f0964298400580060014004400d801e000c004400b80960aaa001c193001600340a48003064e0562001c0130092002c0068003067a064c0a48159002210341ec874b07a5004602b802e801b002c0c981491b3e003402b802d00220cac0ac401180fa003c03d400d8006005c1bb400b80260054115801301da007c108800b045e148c00c8003067a2adc1bb8e49057606a42d1801a8017084411780ed0456004c00f801900060cf40a483451cc6002c0068283004e00ec15682bb0516010457e801115ae3a2c0f78491095a30da005c22b002603b400f8003004e08ac076800b045e084400c828b01da0524731803900420a14745853104560ad40428013003e000c19e80231c920aec0d3801b058a1e6a011c01115ae028c1e581c103c10086115801301da007c00182ef016e2bf4062850e803f052424d82af1cc500660c98149003200040ac4019845604bc01284c9035e05247318039018208bc108801902c200a414d8dfd050900660a480250992398c19e812f026206bc01c8023006e1e6a00ac22b0292367c24d82288017000400181491cc6126c55b40038056018c001812f012213d40cb40038292064c0ac802b00c6000c0178957067a0524193803107a60052001c02b097a008471b823f12ae0af40c98149035e13240128159000606f40ad800b03020d6c1638701027d002e0a4819302b600ac0318021097a06bc4ab81651c8a002c0a185ba801705240c9802b00c6367c0ac8001035e13240128003037a0a2c1d184f50f35000e0d784e109b611f40a48d9f005600844ab806302ca391471b823f00060af40198019001602cc052801f0b761d5a019c001035e132401281491b3e00ac031833d09ea2a64018828d051500c60df86aa8043000c0158063029200840178d9f005a00c403b825500f500c60a4802b00c600bc6cf802d001e308c076402f810e0ca4019800f00f9000e0158003002d0086010817b182605e458240218042306a015c22b0c7a08ba010cb0d02ee31da003c0070011005e0d782e90391004e00080ec801f000406380cd01121bdc137818f072a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25406 : (runProg 6 (evenMask 217) (s25406,get4 s25406 0) p25406).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h16 h20 h52 h60 h64 h78 h79 h80 h84 h88 h103 h104 h106 h116 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u16 (R u15 (R u14 Z778 14) 15) 16)
  have u8 := (R u16 (R u15 (R u14 Z779 14) 15) 16)
  have u32 := (R u16 (R u15 (R u14 Z780 14) 15) 16)
  have u48 := (R u16 (R u15 (R u14 Z781 14) 15) 16)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s25406 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4861 u8 8) u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1327,(R Z5784 u126 126),Z1327,Z1327⟩,⟨Z2273,(R (R (R Z7387 u52 52) u64 64) u116 116),Z2273,Z2273⟩,Z3540⟩,⟨⟨(R Z193 u84 84),(R (R Z5003 u12 12) u32 32),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u93 Z1490 93),(R (R Z6378 u52 52) u116 116),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2510 113),(R Z7645 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3879⟩,⟨⟨Z554,Z5498,Z554,Z554⟩,⟨Z1789,Z6815,Z1789,Z1789⟩,⟨(R u103 Z2823 103),(R (R Z7776 u52 52) u116 116),(R u103 Z2823 103),(R u103 Z2823 103)⟩,(R Z4450 u48 48)⟩,⟨⟨Z1042,(R Z5653 u32 32),Z1042,Z1042⟩,⟨(R u103 Z2022 103),(R Z7127 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u45 (R u29 Z3115 29) 45),(R (R Z4704 u48 48) u126 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4890 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1357,(R (R Z5846 u48 48) u106 106),Z1357,Z1357⟩,⟨(R u109 Z2315 109),(R Z7521 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3613⟩,⟨⟨Z289,(R (R Z5024 u12 12) u48 48),Z289,Z289⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z6474 u88 88),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2555 113),(R Z7679 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z4036 u8 8)⟩,⟨⟨Z611,Z5542,Z611,Z611⟩,⟨Z1833,(R (R Z6862 u64 64) u104 104),Z1833,Z1833⟩,⟨(R (R Z2866 u52 52) u64 64),(R Z7809 u104 104),(R (R Z2866 u52 52) u64 64),(R (R Z2866 u52 52) u64 64)⟩,(R Z4516 u32 32)⟩,⟨⟨Z1119,Z5676,Z1119,Z1119⟩,⟨(R u109 Z2122 109),(R (R Z7209 u52 52) u116 116),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3245,(R (R (R Z4744 u8 8) u12 12) u106 106)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4962 u12 12),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1394,(R (R Z6008 u52 52) u116 116),Z1394,Z1394⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z7567 u88 88),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3708⟩,⟨⟨(R u103 Z345 103),(R (R Z5052 u12 12) u126 126),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1594 93),Z6576,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2708 113),(R (R Z7712 u52 52) u116 116),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4099 u12 12)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5588,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6970 u64 64),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u60 Z2959 60),(R (R (R Z7841 u52 52) u64 64) u116 116),(R u60 Z2959 60),(R u60 Z2959 60)⟩,(R (R Z4547 u32 32) u126 126)⟩,⟨⟨Z1148,(R Z5716 u32 32),Z1148,Z1148⟩,⟨Z2197,(R Z7270 u104 104),Z2197,Z2197⟩,(R (R Z3316 u124 124) u126 126),(R (R Z4811 u8 8) u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4984 u12 12) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1442,Z6158,Z1442,Z1442⟩,⟨Z2467,(R (R (R Z7606 u52 52) u104 104) u116 116),Z2467,Z2467⟩,Z3829⟩,⟨⟨(R u14 Z466 14),(R (R Z5459 u32 32) u48 48),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6672 u52 52) u64 64) u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2779,(R (R Z7747 u64 64) u104 104),Z2779,Z2779⟩,Z4336⟩,⟨⟨(R Z984 u84 84),(R Z5615 u126 126),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1957,(R Z7013 u104 104),Z1957,Z1957⟩,Z3044,Z4608⟩,⟨⟨(R u20 Z1202 20),(R (R Z5752 u32 32) u126 126),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2225,(R Z7341 u88 88),Z2225,Z2225⟩,Z3456,(R (R Z4838 u8 8) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4866 u8 8) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1333,(R Z5798 u106 106),Z1333,Z1333⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z7495 u52 52) u116 116),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3569⟩,⟨⟨(R u65 Z227 65),(R (R Z5008 u12 12) u32 32),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1494 93),Z6416,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2514 113),(R (R (R (R Z7661 u52 52) u88 88) u104 104) u116 116),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3883⟩,⟨⟨(R Z561 u79 79),(R Z5508 u126 126),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u103 Z1808 103),(R (R Z6828 u64 64) u88 88),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2831,(R (R Z7785 u52 52) u116 116),Z2831,Z2831⟩,(R Z4462 u126 126)⟩,⟨⟨(R u93 Z1077 93),(R (R Z5658 u32 32) u48 48),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R (R Z7146 u52 52) u104 104) u116 116),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R u109 (R u93 Z3151 93) 109),(R Z4715 u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4896 u8 8) u48 48) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1362,(R (R Z5855 u48 48) u126 126),Z1362,Z1362⟩,⟨(R u109 Z2319 109),Z7532,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3635⟩,⟨⟨Z296,(R (R Z5036 u12 12) u106 106),Z296,Z296⟩,⟨Z1553,(R (R Z6510 u52 52) u116 116),Z1553,Z1553⟩,⟨(R Z2574 u116 116),(R (R Z7686 u64 64) u88 88),(R Z2574 u116 116),(R Z2574 u116 116)⟩,(R Z4062 u12 12)⟩,⟨⟨Z615,Z5547,Z615,Z615⟩,⟨Z1848,(R (R Z6871 u52 52) u116 116),Z1848,Z1848⟩,⟨(R (R (R Z2891 u88 88) u104 104) u116 116),(R (R Z7816 u64 64) u104 104),(R (R (R Z2891 u88 88) u104 104) u116 116),(R (R (R Z2891 u88 88) u104 104) u116 116)⟩,(R (R Z4527 u32 32) u106 106)⟩,⟨⟨Z1128,(R Z5693 u48 48),Z1128,Z1128⟩,⟨Z2145,(R (R Z7221 u52 52) u116 116),Z2145,Z2145⟩,Z3259,(R (R (R Z4749 u8 8) u12 12) u126 126)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4968 u12 12) u32 32),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1407,Z6062,Z1407,Z1407⟩,⟨(R u109 Z2357 109),(R Z7575 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3718⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z5426 u48 48),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R Z6606 u52 52) u104 104) u116 116),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2734,(R (R (R Z7722 u52 52) u64 64) u116 116),Z2734,Z2734⟩,(R Z4108 u12 12)⟩,⟨⟨(R u20 Z894 20),Z5594,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1930,Z6982,Z1930,Z1930⟩,(R (R Z2994 u124 124) u126 126),(R Z4552 u32 32)⟩,⟨⟨Z1167,(R (R Z5732 u32 32) u106 106),Z1167,Z1167⟩,⟨Z2207,(R (R Z7280 u52 52) u116 116),Z2207,Z2207⟩,Z3335,(R Z4820 u8 8)⟩⟩,⟨⟨⟨Z172,(R (R Z4989 u12 12) u126 126),Z172,Z172⟩,⟨(R (R Z1463 u84 84) u124 124),Z6198,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R Z2484 u80 80),(R (R Z7620 u52 52) u116 116),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3859⟩,⟨⟨Z499,Z5467,Z499,Z499⟩,⟨Z1734,Z6766,Z1734,Z1734⟩,⟨(R Z2785 u126 126),Z7752,(R Z2785 u126 126),(R Z2785 u126 126)⟩,(R Z4364 u126 126)⟩,⟨⟨(R u20 Z990 20),(R Z5623 u126 126),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1969,(R (R Z7024 u52 52) u116 116),Z1969,Z1969⟩,(R Z3048 u124 124),Z4620⟩,⟨⟨Z1254,Z5760,Z1254,Z1254⟩,⟨Z2236,(R (R Z7356 u52 52) u116 116),Z2236,Z2236⟩,Z3463,(R (R Z4844 u8 8) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4874 u8 8) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1344,(R Z5807 u48 48),Z1344,Z1344⟩,⟨(R u45 Z2297 45),(R Z7503 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3575⟩,⟨⟨(R u14 Z255 14),(R (R Z5014 u12 12) u106 106),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1498 93),(R (R Z6428 u52 52) u116 116),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2518 113),(R (R (R Z7666 u64 64) u88 88) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z3994 u8 8)⟩,⟨⟨Z594,Z5522,Z594,Z594⟩,⟨Z1819,(R (R Z6842 u52 52) u116 116),Z1819,Z1819⟩,⟨Z2840,(R (R (R Z7797 u52 52) u104 104) u116 116),Z2840,Z2840⟩,Z4480⟩,⟨⟨Z1095,(R Z5665 u106 106),Z1095,Z1095⟩,⟨Z2042,(R (R Z7158 u52 52) u116 116),Z2042,Z2042⟩,(R Z3182 u64 64),(R Z4731 u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4952 u12 12),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1374,(R Z5865 u48 48),Z1374,Z1374⟩,⟨(R u109 Z2323 109),(R (R Z7552 u52 52) u116 116),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3651⟩,⟨⟨Z300,(R (R Z5041 u12 12) u106 106),Z300,Z300⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z6538 u104 104),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2591 49),Z7690,(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R (R Z4078 u12 12) u32 32)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5555,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1866 u104 104),(R Z6909 u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2928 113),(R (R Z7821 u52 52) u116 116),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4532 u32 32)⟩,⟨⟨Z1140,(R Z5701 u48 48),Z1140,Z1140⟩,⟨Z2156,Z7245,Z2156,Z2156⟩,Z3298,(R Z4801 u8 8)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4973 u12 12),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1411,(R (R Z6078 u52 52) u116 116),Z1411,Z1411⟩,⟨(R u45 (R u15 Z2395 15) 45),(R (R Z7582 u52 52) u116 116),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,Z3733⟩,⟨⟨(R u1 Z408 1),(R Z5438 u48 48),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6632 u52 52) u116 116),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2754,Z7738,Z2754,Z2754⟩,(R Z4118 u12 12)⟩,⟨⟨(R Z931 u84 84),(R (R Z5603 u32 32) u48 48),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1937,(R (R Z6995 u52 52) u116 116),Z1937,Z1937⟩,Z2999,Z4567⟩,⟨⟨Z1186,(R (R Z5738 u32 32) u48 48),Z1186,Z1186⟩,⟨Z2212,Z7317,Z2212,Z2212⟩,Z3353,(R (R Z4827 u8 8) u32 32)⟩⟩,⟨⟨⟨Z180,(R Z4993 u12 12),Z180,Z180⟩,⟨(R u29 Z1477 29),Z6218,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2490 49),(R Z7631 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3866⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z5472,(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨Z1751,(R (R Z6800 u52 52) u116 116),Z1751,Z1751⟩,⟨Z2794,(R (R (R Z7758 u52 52) u64 64) u116 116),Z2794,Z2794⟩,(R Z4378 u32 32)⟩,⟨⟨(R u20 Z995 20),(R Z5637 u106 106),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1973 u104 104),(R (R Z7089 u52 52) u116 116),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u60 Z3056 60),(R Z4659 u106 106)⟩,⟨⟨(R u93 Z1287 93),(R (R Z5772 u106 106) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2240,(R (R (R Z7371 u52 52) u104 104) u116 116),Z2240,Z2240⟩,Z3506,(R (R Z4850 u8 8) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4885 u8 8) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1353,Z5813,Z1353,Z1353⟩,⟨(R u45 Z2306 45),(R (R Z7511 u64 64) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3591⟩,⟨⟨Z277,(R (R Z5019 u12 12) u126 126),Z277,Z277⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z6462 u88 88) u104 104),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2528 49),(R (R (R Z7674 u52 52) u88 88) u116 116),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R Z4016 u8 8)⟩,⟨⟨Z601,(R Z5532 u32 32),Z601,Z601⟩,⟨Z1825,Z6853,Z1825,Z1825⟩,⟨Z2856,(R (R (R Z7804 u52 52) u104 104) u116 116),Z2856,Z2856⟩,Z4511⟩,⟨⟨Z1111,(R Z5670 u126 126),Z1111,Z1111⟩,⟨(R (R (R Z2055 u8 8) u39 39) u48 48),Z7181,(R (R (R Z2055 u8 8) u39 39) u48 48),(R (R (R Z2055 u8 8) u39 39) u48 48)⟩,(R Z3234 u64 64),(R (R Z4739 u8 8) u12 12)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4957 u12 12),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1383,Z5996,Z1383,Z1383⟩,⟨(R u109 Z2328 109),(R (R (R Z7556 u52 52) u64 64) u116 116),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3689⟩,⟨⟨Z332,(R Z5046 u12 12),Z332,Z332⟩,⟨(R u93 Z1581 93),(R (R Z6548 u52 52) u116 116),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2615 113),(R (R Z7699 u52 52) u116 116),(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R Z4084 u12 12)⟩,⟨⟨(R u16 (R u15 Z731 15) 16),Z5576,(R u16 (R u15 Z731 15) 16),(R u16 (R u15 Z731 15) 16)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6949,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2946,(R (R Z7834 u52 52) u116 116),Z2946,Z2946⟩,(R Z4538 u32 32)⟩,⟨⟨(R Z1144 u88 88),(R Z5711 u32 32),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2160,(R (R Z7259 u52 52) u116 116),Z2160,Z2160⟩,(R (R Z3311 u124 124) u126 126),(R (R Z4806 u8 8) u106 106)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4978 u12 12),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u60 Z1417 60),Z6086,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2411 109),Z7590,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3763⟩,⟨⟨(R u65 Z447 65),Z5444,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6660 u52 52) u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2770,(R (R (R Z7742 u52 52) u104 104) u116 116),Z2770,Z2770⟩,Z4318⟩,⟨⟨(R u20 Z941 20),(R Z5610 u106 106),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1947,Z7007,Z1947,Z1947⟩,Z3018,Z4587⟩,⟨⟨(R Z1196 u88 88),(R (R Z5743 u32 32) u48 48),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2220,Z7330,Z2220,Z2220⟩,Z3385,(R Z4832 u8 8)⟩⟩,⟨⟨⟨Z189,(R Z4998 u12 12),Z189,Z189⟩,⟨(R u93 Z1486 93),(R (R Z6272 u52 52) u116 116),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2506 113),(R Z7638 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3875⟩,⟨⟨Z542,(R (R Z5489 u48 48) u106 106),Z542,Z542⟩,⟨(R Z1762 u106 106),Z6808,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u103 Z2819 103),(R Z7768 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z4422⟩,⟨⟨(R u20 Z1003 20),(R (R Z5645 u48 48) u126 126),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u103 Z2015 103),(R (R Z7110 u88 88) u104 104),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R (R u60 (R Z3074 u52 52) 60) u64 64),Z4679⟩,⟨⟨Z1304,(R Z5777 u126 126),Z1304,Z1304⟩,⟨(R u60 Z2245 60),Z7381,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3528,(R (R Z4855 u8 8) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4862 u8 8),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1328,Z5785,Z1328,Z1328⟩,⟨Z2275,Z7393,Z2275,Z2275⟩,Z3563⟩,⟨⟨(R u1 Z195 1),(R (R (R Z5005 u12 12) u32 32) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1491 93),(R (R Z6380 u52 52) u116 116),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z7646 u52 52) u88 88) u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3880⟩,⟨⟨Z558,(R Z5499 u48 48),Z558,Z558⟩,⟨(R u103 Z1796 103),(R Z6819 u88 88),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u103 Z2827 103),Z7779,(R u103 Z2827 103),(R u103 Z2827 103)⟩,(R Z4451 u48 48)⟩,⟨⟨(R u29 Z1044 29),(R Z5654 u32 32),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2023 103),(R (R Z7131 u52 52) u116 116),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u45 (R u29 Z3121 29) 45),(R Z4707 u48 48)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4892 u8 8) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1358,(R (R Z5848 u106 106) u126 126),Z1358,Z1358⟩,⟨(R u109 Z2316 109),Z7522,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3620⟩,⟨⟨Z292,(R Z5025 u12 12),Z292,Z292⟩,⟨(R u93 Z1527 93),(R Z6482 u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2556 113),(R (R Z7681 u64 64) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R (R Z4044 u8 8) u126 126)⟩,⟨⟨(R Z612 u80 80),(R Z5544 u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1836,(R (R Z6863 u52 52) u116 116),Z1836,Z1836⟩,⟨Z2868,(R (R Z7811 u64 64) u104 104),Z2868,Z2868⟩,(R Z4519 u32 32)⟩,⟨⟨Z1120,(R (R Z5688 u48 48) u106 106),Z1120,Z1120⟩,⟨(R u109 Z2128 109),Z7212,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3246,(R (R Z4745 u8 8) u12 12)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4964 u12 12) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1395,Z6010,Z1395,Z1395⟩,⟨(R u45 Z2337 45),(R Z7568 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3710⟩,⟨⟨(R Z347 u79 79),(R Z5053 u12 12),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R Z1604 u79 79),(R (R Z6578 u52 52) u116 116),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2713 113),(R (R Z7718 u52 52) u116 116),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R (R Z4101 u12 12) u48 48)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5589,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6972 u88 88),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u60 Z2962 60),(R (R (R Z7842 u52 52) u64 64) u116 116),(R u60 Z2962 60),(R u60 Z2962 60)⟩,(R (R Z4548 u32 32) u126 126)⟩,⟨⟨Z1154,(R (R Z5720 u32 32) u48 48),Z1154,Z1154⟩,⟨Z2198,(R (R Z7272 u52 52) u116 116),Z2198,Z2198⟩,Z3319,(R Z4812 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4985 u12 12),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1445,Z6178,Z1445,Z1445⟩,⟨Z2473,(R Z7608 u104 104),Z2473,Z2473⟩,Z3830⟩,⟨⟨(R u14 Z478 14),(R (R Z5462 u32 32) u126 126),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6710 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2781 u126 126),(R (R Z7748 u52 52) u116 116),(R Z2781 u126 126),(R Z2781 u126 126)⟩,(R Z4352 u48 48)⟩,⟨⟨(R Z985 u84 84),Z5616,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1960,(R (R Z7016 u52 52) u116 116),Z1960,Z1960⟩,Z3045,(R Z4615 u126 126)⟩,⟨⟨Z1205,(R Z5756 u48 48),Z1205,Z1205⟩,⟨Z2229,(R (R Z7347 u52 52) u116 116),Z2229,Z2229⟩,Z3458,(R Z4839 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4867 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1335,(R Z5802 u48 48),Z1335,Z1335⟩,⟨(R (R Z2291 u106 106) u124 124),Z7498,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3570⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5010 u12 12) u32 32) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1495 93),(R Z6418 u104 104),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2515 113),(R (R Z7662 u88 88) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3884⟩,⟨⟨(R Z563 u79 79),Z5511,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u103 Z1809 103),Z6829,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u103 Z2832 103),(R (R (R Z7786 u52 52) u64 64) u116 116),(R u103 Z2832 103),(R u103 Z2832 103)⟩,(R Z4463 u126 126)⟩,⟨⟨(R u93 Z1082 93),(R Z5659 u32 32),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z7148 u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R Z3179 u64 64),(R Z4716 u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4897 u8 8) u48 48),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1368,(R Z5856 u48 48),Z1368,Z1368⟩,⟨(R u109 Z2320 109),(R (R Z7533 u52 52) u116 116),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3637⟩,⟨⟨(R Z297 u78 78),(R (R (R Z5037 u12 12) u48 48) u106 106),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u29 Z1564 29),(R (R Z6512 u52 52) u116 116),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2575,(R (R Z7687 u64 64) u88 88),Z2575,Z2575⟩,(R Z4064 u12 12)⟩,⟨⟨(R Z616 u80 80),(R Z5549 u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1853,(R (R Z6872 u52 52) u116 116),Z1853,Z1853⟩,⟨(R (R (R Z2892 u88 88) u104 104) u116 116),(R (R Z7818 u52 52) u116 116),(R (R (R Z2892 u88 88) u104 104) u116 116),(R (R (R Z2892 u88 88) u104 104) u116 116)⟩,(R (R Z4528 u32 32) u106 106)⟩,⟨⟨Z1131,Z5694,Z1131,Z1131⟩,⟨Z2150,Z7224,Z2150,Z2150⟩,Z3260,(R (R Z4750 u8 8) u12 12)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4969 u12 12),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1408,Z6064,Z1408,Z1408⟩,⟨(R (R (R Z2381 u78 78) u106 106) u126 126),(R Z7576 u88 88),(R (R (R Z2381 u78 78) u106 106) u126 126),(R (R (R Z2381 u78 78) u106 106) u126 126)⟩,Z3719⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z5433,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R Z1654 u88 88),(R (R (R Z6608 u52 52) u104 104) u116 116),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2748,(R Z7731 u64 64),Z2748,Z2748⟩,(R (R Z4114 u12 12) u126 126)⟩,⟨⟨Z926,(R Z5598 u32 32),Z926,Z926⟩,⟨Z1931,Z6987,Z1931,Z1931⟩,(R (R (R Z2995 u106 106) u124 124) u126 126),Z4553⟩,⟨⟨Z1169,(R (R (R Z5733 u32 32) u48 48) u106 106),Z1169,Z1169⟩,⟨Z2209,Z7284,Z2209,Z2209⟩,Z3337,(R (R Z4821 u8 8) u48 48)⟩⟩,⟨⟨⟨Z174,(R Z4990 u12 12),Z174,Z174⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z6202 u104 104),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7621 u52 52) u116 116),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3860⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R Z5468 u48 48),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z1735,Z6770,Z1735,Z1735⟩,⟨(R Z2786 u126 126),(R (R Z7754 u52 52) u116 116),(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z4366⟩,⟨⟨(R u20 Z991 20),(R (R Z5633 u48 48) u106 106),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1970,Z7028,Z1970,Z1970⟩,(R Z3049 u124 124),(R Z4651 u106 106)⟩,⟨⟨(R u29 Z1255 29),(R Z5768 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2237,Z7360,Z2237,Z2237⟩,Z3465,(R Z4845 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4875 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1347,(R (R Z5809 u48 48) u126 126),Z1347,Z1347⟩,⟨(R u45 Z2298 45),(R (R (R Z7506 u52 52) u88 88) u116 116),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3577⟩,⟨⟨(R u14 Z267 14),(R Z5015 u12 12),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1499 93),Z6430,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2519 113),(R (R (R Z7667 u52 52) u88 88) u116 116),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R (R Z4006 u8 8) u32 32)⟩,⟨⟨Z595,Z5526,Z595,Z595⟩,⟨Z1820,Z6845,Z1820,Z1820⟩,⟨Z2843,(R Z7798 u104 104),Z2843,Z2843⟩,Z4492⟩,⟨⟨Z1096,Z5666,Z1096,Z1096⟩,⟨(R (R (R Z2052 u8 8) u39 39) u48 48),(R (R Z7160 u52 52) u116 116),(R (R (R Z2052 u8 8) u39 39) u48 48),(R (R (R Z2052 u8 8) u39 39) u48 48)⟩,Z3183,(R (R Z4736 u8 8) u12 12)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4953 u12 12),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1380,(R (R Z5868 u48 48) u126 126),Z1380,Z1380⟩,⟨(R u109 Z2324 109),(R (R Z7553 u52 52) u116 116),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3653⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z5042 u12 12) u48 48),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1568 29),(R Z6540 u104 104),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2612 113),(R (R Z7691 u52 52) u116 116),(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R (R Z4079 u12 12) u32 32)⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z5568 u106 106),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6914,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u113 Z2933 113),(R (R (R Z7822 u52 52) u64 64) u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R (R Z4534 u32 32) u48 48)⟩,⟨⟨Z1141,Z5704,Z1141,Z1141⟩,⟨Z2157,Z7250,Z2157,Z2157⟩,Z3299,(R (R Z4802 u8 8) u32 32)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4974 u12 12) u48 48),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1412,(R (R Z6080 u52 52) u116 116),Z1412,Z1412⟩,⟨(R u45 (R u15 Z2398 15) 45),Z7585,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,Z3735⟩,⟨⟨(R u65 Z434 65),Z5439,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6654 u52 52) u116 116),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2757,Z7739,Z2757,Z2757⟩,(R Z4119 u12 12)⟩,⟨⟨(R Z932 u84 84),(R Z5604 u32 32),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1940,Z6998,Z1940,Z1940⟩,(R u60 Z3005 60),(R Z4570 u48 48)⟩,⟨⟨Z1187,(R Z5739 u32 32),Z1187,Z1187⟩,⟨Z2217,(R Z7320 u88 88),Z2217,Z2217⟩,Z3373,(R Z4828 u8 8)⟩⟩,⟨⟨⟨Z182,(R (R Z4995 u12 12) u106 106),Z182,Z182⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6222,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2495 49),(R Z7632 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3868⟩,⟨⟨Z512,(R Z5476 u48 48),Z512,Z512⟩,⟨(R Z1759 u106 106),Z6803,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2796,Z7759,Z2796,Z2796⟩,(R Z4404 u48 48)⟩,⟨⟨(R u20 Z997 20),(R Z5638 u48 48),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1974 u104 104),(R Z7099 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u60 Z3062 60),(R (R Z4666 u106 106) u126 126)⟩,⟨⟨(R u93 Z1292 93),(R Z5773 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2241,(R Z7375 u104 104),Z2241,Z2241⟩,Z3508,(R (R (R Z4852 u8 8) u32 32) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4887 u8 8) u106 106) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1354,(R (R Z5838 u48 48) u106 106),Z1354,Z1354⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z7516 u52 52) u116 116),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3593⟩,⟨⟨Z283,(R Z5020 u12 12),Z283,Z283⟩,⟨(R u29 Z1507 29),(R (R Z6464 u88 88) u104 104),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2530 49),(R (R (R Z7675 u52 52) u88 88) u116 116),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R (R Z4024 u8 8) u106 106)⟩,⟨⟨Z605,(R (R Z5537 u32 32) u48 48),Z605,Z605⟩,⟨Z1827,(R Z6855 u64 64),Z1827,Z1827⟩,⟨(R (R Z2861 u52 52) u64 64),(R (R (R Z7805 u52 52) u104 104) u116 116),(R (R Z2861 u52 52) u64 64),(R (R Z2861 u52 52) u64 64)⟩,Z4512⟩,⟨⟨Z1114,Z5671,Z1114,Z1114⟩,⟨Z2083,(R (R Z7182 u52 52) u116 116),Z2083,Z2083⟩,(R Z3235 u64 64),(R (R (R Z4740 u8 8) u12 12) u32 32)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4959 u12 12) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1384,(R Z5998 u104 104),Z1384,Z1384⟩,⟨Z2329,Z7564,Z2329,Z2329⟩,Z3690⟩,⟨⟨(R u103 Z333 103),(R (R Z5047 u12 12) u48 48),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1583 93),Z6550,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2616 113),(R Z7705 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R Z4088 u12 12)⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R Z5577 u48 48),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨Z1871,(R (R Z6953 u52 52) u116 116),Z1871,Z1871⟩,⟨(R u60 Z2947 60),(R (R Z7835 u52 52) u116 116),(R u60 Z2947 60),(R u60 Z2947 60)⟩,(R Z4539 u32 32)⟩,⟨⟨(R Z1145 u88 88),(R (R Z5712 u32 32) u48 48),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2161,(R Z7265 u104 104),Z2161,Z2161⟩,(R (R Z3312 u124 124) u126 126),(R Z4807 u8 8)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4980 u12 12) u32 32),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u60 (R u20 Z1422 20) 60),(R (R Z6146 u52 52) u116 116),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7591 u52 52) u116 116),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3767⟩,⟨⟨(R u65 Z452 65),Z5448,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6664 u52 52) u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2772,(R Z7744 u104 104),Z2772,Z2772⟩,Z4322⟩,⟨⟨Z962,Z5611,Z962,Z962⟩,⟨Z1949,(R Z7009 u104 104),Z1949,Z1949⟩,Z3037,(R Z4595 u106 106)⟩,⟨⟨(R Z1197 u88 88),(R (R (R Z5745 u32 32) u48 48) u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2222,(R Z7332 u88 88),Z2222,Z2222⟩,Z3417,(R (R Z4833 u8 8) u48 48)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5000 u12 12) u126 126),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u93 Z1487 93),(R Z6354 u88 88),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2507 113),(R Z7640 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3876⟩,⟨⟨Z546,(R Z5490 u106 106),Z546,Z546⟩,⟨(R Z1763 u106 106),Z6809,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2820,(R (R (R Z7770 u52 52) u104 104) u116 116),Z2820,Z2820⟩,(R Z4426 u32 32)⟩,⟨⟨(R u20 Z1006 20),(R Z5646 u48 48),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u103 Z2016 103),(R Z7111 u88 88),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R (R u60 Z3075 60) u64 64),(R Z4687 u126 126)⟩,⟨⟨Z1307,(R Z5779 u48 48),Z1307,Z1307⟩,⟨(R u60 Z2250 60),(R (R Z7383 u52 52) u116 116),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3531,(R (R (R Z4857 u8 8) u32 32) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4863 u8 8) u48 48),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1329,(R Z5788 u126 126),Z1329,Z1329⟩,⟨Z2277,Z7395,Z2277,Z2277⟩,Z3564⟩,⟨⟨(R u65 Z221 65),(R (R Z5006 u12 12) u32 32),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1492 93),Z6382,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2512 113),(R Z7647 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3881⟩,⟨⟨(R Z559 u79 79),(R (R Z5501 u48 48) u126 126),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u103 Z1797 103),(R (R (R Z6823 u52 52) u88 88) u116 116),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u103 Z2829 103),(R (R Z7782 u52 52) u116 116),(R u103 Z2829 103),(R u103 Z2829 103)⟩,(R Z4452 u48 48)⟩,⟨⟨(R u93 Z1070 93),(R (R Z5656 u32 32) u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z7139 u52 52) u116 116),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u109 (R u93 Z3147 93) 109),(R Z4708 u48 48)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4893 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1359,(R (R Z5852 u106 106) u126 126),Z1359,Z1359⟩,⟨(R u109 Z2317 109),Z7524,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3632⟩,⟨⟨(R Z294 u78 78),(R (R Z5027 u12 12) u126 126),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1528 93),Z6500,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2557 113),(R Z7683 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z4047 u8 8)⟩,⟨⟨(R Z613 u80 80),Z5545,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1839 u52 52),(R (R Z6869 u52 52) u116 116),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R (R Z2889 u88 88) u104 104) u116 116),(R Z7813 u104 104),(R (R (R Z2889 u88 88) u104 104) u116 116),(R (R (R Z2889 u88 88) u104 104) u116 116)⟩,(R Z4520 u32 32)⟩,⟨⟨Z1121,(R (R Z5691 u106 106) u126 126),Z1121,Z1121⟩,⟨(R Z2133 u106 106),Z7217,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3255,(R (R (R Z4746 u8 8) u12 12) u48 48)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4965 u12 12),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1396,Z6046,Z1396,Z1396⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7570 u88 88) u104 104),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3715⟩,⟨⟨Z380,(R (R Z5056 u12 12) u126 126),Z380,Z380⟩,⟨Z1639,(R (R Z6580 u52 52) u116 116),Z1639,Z1639⟩,⟨(R u113 Z2714 113),(R (R Z7720 u52 52) u116 116),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R (R Z4103 u12 12) u48 48)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5591 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1924,(R (R Z6974 u88 88) u104 104),Z1924,Z1924⟩,⟨Z2965,(R Z7847 u64 64),Z2965,Z2965⟩,(R Z4550 u32 32)⟩,⟨⟨Z1155,(R Z5721 u32 32),Z1155,Z1155⟩,⟨Z2199,Z7275,Z2199,Z2199⟩,Z3320,(R (R Z4815 u8 8) u32 32)⟩⟩,⟨⟨⟨Z141,(R (R Z4986 u12 12) u48 48),Z141,Z141⟩,⟨Z1451,Z6182,Z1451,Z1451⟩,⟨(R Z2482 u104 104),(R (R Z7612 u52 52) u116 116),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3854⟩,⟨⟨(R Z483 u12 12),Z5464,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1712,(R (R Z6725 u52 52) u116 116),Z1712,Z1712⟩,⟨(R Z2782 u126 126),Z7749,(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z4356⟩,⟨⟨(R Z986 u84 84),(R Z5618 u106 106),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1967,Z7017,Z1967,Z1967⟩,(R Z3046 u124 124),(R Z4616 u126 126)⟩,⟨⟨(R u20 Z1208 20),Z5757,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2232,(R Z7352 u64 64),Z2232,Z2232⟩,Z3460,(R Z4840 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4869 u8 8) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1337,Z5803,Z1337,Z1337⟩,⟨(R (R Z2292 u106 106) u124 124),Z7499,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3572⟩,⟨⟨Z244,(R (R Z5011 u12 12) u32 32),Z244,Z244⟩,⟨(R u93 Z1496 93),(R Z6420 u104 104),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2516 113),(R (R Z7663 u88 88) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3885⟩,⟨⟨(R Z564 u79 79),(R Z5516 u48 48),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1815,(R (R Z6833 u52 52) u116 116),Z1815,Z1815⟩,⟨(R u103 Z2833 103),Z7794,(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z4466⟩,⟨⟨(R u93 Z1083 93),(R (R Z5661 u32 32) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z7152 u52 52) u116 116),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R Z3180 u64 64),Z4719⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4899 u8 8) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1369,Z5859,Z1369,Z1369⟩,⟨(R u109 Z2321 109),(R (R (R Z7540 u52 52) u104 104) u116 116),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3642⟩,⟨⟨(R Z298 u78 78),(R (R Z5038 u12 12) u106 106),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z6534,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2589 49),Z7688,(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R Z4066 u12 12)⟩,⟨⟨(R Z617 u80 80),Z5550,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1859,(R (R (R Z6873 u52 52) u64 64) u116 116),Z1859,Z1859⟩,⟨(R u113 Z2921 113),(R (R Z7819 u52 52) u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4530 u32 32)⟩,⟨⟨Z1138,(R Z5698 u48 48),Z1138,Z1138⟩,⟨Z2151,(R (R (R Z7232 u52 52) u88 88) u116 116),Z2151,Z2151⟩,Z3261,(R Z4799 u8 8)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4970 u12 12),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1409,Z6066,Z1409,Z1409⟩,⟨Z2382,(R (R Z7577 u64 64) u88 88),Z2382,Z2382⟩,Z3722⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z5434,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R Z1655 u80 80),(R Z6610 u104 104),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2749,Z7734,Z2749,Z2749⟩,(R (R Z4115 u12 12) u126 126)⟩,⟨⟨Z927,(R Z5599 u32 32),Z927,Z927⟩,⟨Z1934,(R Z6993 u104 104),Z1934,Z1934⟩,(R (R Z2996 u106 106) u124 124),Z4556⟩,⟨⟨Z1170,(R (R Z5734 u32 32) u106 106),Z1170,Z1170⟩,⟨Z2210,(R Z7291 u64 64),Z2210,Z2210⟩,Z3339,(R Z4822 u8 8)⟩⟩,⟨⟨⟨Z176,(R (R Z4991 u12 12) u32 32),Z176,Z176⟩,⟨(R u29 Z1469 29),(R (R Z6210 u52 52) u116 116),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R (R Z7622 u52 52) u64 64) u116 116),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3861⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z5469,(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨Z1737,(R (R Z6773 u52 52) u116 116),Z1737,Z1737⟩,⟨Z2787,(R (R Z7756 u52 52) u116 116),Z2787,Z2787⟩,Z4370⟩,⟨⟨(R u20 Z992 20),(R Z5634 u106 106),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1971 u104 104),(R Z7030 u64 64),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R Z3050 u124 124),(R (R Z4655 u48 48) u106 106)⟩,⟨⟨(R u93 Z1281 93),(R (R Z5769 u48 48) u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2238,(R (R Z7364 u52 52) u116 116),Z2238,Z2238⟩,Z3498,(R Z4848 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4883 u8 8) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1348,(R Z5810 u48 48),Z1348,Z1348⟩,⟨(R u45 Z2299 45),(R Z7509 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3578⟩,⟨⟨(R Z270 u8 8),(R (R Z5016 u12 12) u48 48),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1500,Z6438,Z1500,Z1500⟩,⟨(R u113 Z2521 113),(R Z7668 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R (R Z4008 u8 8) u32 32)⟩,⟨⟨Z599,(R Z5527 u48 48),Z599,Z599⟩,⟨Z1822,(R Z6847 u64 64),Z1822,Z1822⟩,⟨Z2844,(R Z7800 u104 104),Z2844,Z2844⟩,(R Z4496 u48 48)⟩,⟨⟨Z1107,(R Z5667 u48 48),Z1107,Z1107⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R (R Z7162 u52 52) u64 64) u116 116),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,Z3211,(R (R Z4737 u8 8) u12 12)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4955 u12 12) u32 32),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1381,(R Z5871 u126 126),Z1381,Z1381⟩,⟨(R u109 Z2325 109),(R (R Z7554 u52 52) u116 116),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3675⟩,⟨⟨Z329,(R Z5043 u12 12),Z329,Z329⟩,⟨(R u29 (R u15 Z1569 15) 29),Z6544,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2613 113),(R Z7697 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R (R Z4080 u12 12) u32 32)⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z5570 u106 106) u126 126),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R Z1868 u116 116),Z6923,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u113 Z2939 113),(R Z7831 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R (R Z4535 u32 32) u48 48)⟩,⟨⟨(R Z1142 u88 88),(R Z5708 u32 32),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2158,(R (R Z7251 u52 52) u116 116),Z2158,Z2158⟩,Z3300,(R Z4803 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4975 u12 12),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1413,Z6082,Z1413,Z1413⟩,⟨(R u109 Z2409 109),Z7586,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3737⟩,⟨⟨(R u65 Z440 65),(R Z5441 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6656 u52 52) u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2763,(R Z7740 u64 64),Z2763,Z2763⟩,Z4314⟩,⟨⟨(R Z933 u84 84),(R (R Z5606 u32 32) u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1943,(R (R Z7003 u52 52) u116 116),Z1943,Z1943⟩,(R u60 Z3006 60),(R Z4572 u48 48)⟩,⟨⟨Z1193,(R (R Z5741 u32 32) u126 126),Z1193,Z1193⟩,⟨Z2218,Z7323,Z2218,Z2218⟩,Z3382,(R Z4829 u8 8)⟩⟩,⟨⟨⟨Z185,(R Z4996 u12 12),Z185,Z185⟩,⟨(R u93 Z1484 93),Z6224,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2498 49),(R Z7633 u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3873⟩,⟨⟨(R u15 Z531 15),Z5477,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1760 u106 106),Z6804,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u103 Z2816 103),Z7766,(R u103 Z2816 103),(R u103 Z2816 103)⟩,(R Z4414 u126 126)⟩,⟨⟨(R u20 Z1000 20),Z5639,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1975,(R (R Z7101 u52 52) u116 116),Z1975,Z1975⟩,(R u60 Z3068 60),(R (R Z4667 u106 106) u126 126)⟩,⟨⟨(R u93 Z1293 93),(R Z5774 u48 48),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2242,(R (R Z7377 u52 52) u116 116),Z2242,Z2242⟩,Z3510,(R (R Z4853 u8 8) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4888 u8 8) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1355,(R (R Z5843 u48 48) u106 106),Z1355,Z1355⟩,⟨(R u109 Z2313 109),Z7519,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3594⟩,⟨⟨Z285,(R (R Z5022 u12 12) u106 106),Z285,Z285⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R (R Z6470 u52 52) u88 88) u116 116),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2553 113),(R (R (R Z7676 u52 52) u88 88) u116 116),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R Z4028 u8 8)⟩,⟨⟨Z606,(R (R Z5540 u32 32) u126 126),Z606,Z606⟩,⟨Z1829,(R (R (R Z6857 u52 52) u104 104) u116 116),Z1829,Z1829⟩,⟨(R (R Z2862 u52 52) u64 64),(R (R (R Z7806 u52 52) u104 104) u116 116),(R (R Z2862 u52 52) u64 64),(R (R Z2862 u52 52) u64 64)⟩,(R Z4514 u32 32)⟩,⟨⟨Z1116,Z5674,Z1116,Z1116⟩,⟨(R u45 Z2084 45),Z7185,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3237,(R (R Z4741 u8 8) u12 12)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4960 u12 12),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1385,(R Z6000 u104 104),Z1385,Z1385⟩,⟨(R u45 Z2334 45),(R Z7565 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3691⟩,⟨⟨(R u103 Z336 103),(R (R (R Z5049 u12 12) u48 48) u126 126),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1590 93),Z6563,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2617 113),(R (R (R Z7706 u52 52) u104 104) u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R (R Z4095 u12 12) u106 106)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5579 u48 48) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6961,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u60 Z2957 60),(R (R (R Z7836 u52 52) u64 64) u116 116),(R u60 Z2957 60),(R u60 Z2957 60)⟩,(R Z4540 u32 32)⟩,⟨⟨Z1146,(R Z5713 u32 32),Z1146,Z1146⟩,⟨Z2162,(R (R (R Z7266 u52 52) u104 104) u116 116),Z2162,Z2162⟩,(R (R Z3313 u124 124) u126 126),(R (R Z4808 u8 8) u48 48)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4981 u12 12),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R (R Z6148 u52 52) u116 116),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u109 Z2420 109),(R Z7596 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3811⟩,⟨⟨Z455,(R Z5449 u48 48),Z455,Z455⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6666 u52 52) u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2773,(R Z7745 u104 104),Z2773,Z2773⟩,(R Z4326 u32 32)⟩,⟨⟨Z979,(R Z5612 u48 48),Z979,Z979⟩,⟨Z1950,(R (R (R Z7010 u52 52) u104 104) u116 116),Z1950,Z1950⟩,Z3041,Z4599⟩,⟨⟨(R Z1198 u88 88),(R (R Z5746 u32 32) u48 48),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2223,(R (R (R Z7337 u52 52) u88 88) u116 116),Z2223,Z2223⟩,Z3452,(R (R Z4836 u8 8) u126 126)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z5001 u12 12),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u93 Z1488 93),(R Z6355 u88 88),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2508 113),(R Z7641 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3877⟩,⟨⟨Z547,(R (R Z5492 u106 106) u126 126),Z547,Z547⟩,⟨Z1765,(R Z6810 u104 104),Z1765,Z1765⟩,⟨(R u103 Z2821 103),(R Z7773 u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩,(R Z4442 u106 106)⟩,⟨⟨(R (R u20 Z1014 20) u52 52),(R Z5648 u126 126),(R (R u20 Z1014 20) u52 52),(R (R u20 Z1014 20) u52 52)⟩,⟨(R u103 Z2019 103),(R (R (R Z7112 u52 52) u88 88) u116 116),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R (R u60 (R Z3077 u52 52) 60) u64 64),Z4691⟩,⟨⟨Z1315,(R (R Z5781 u48 48) u126 126),Z1315,Z1315⟩,⟨(R u60 Z2256 60),(R (R Z7385 u52 52) u116 116),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3536,(R (R Z4858 u8 8) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4864 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1330,(R (R Z5797 u48 48) u106 106),Z1330,Z1330⟩,⟨Z2286,(R Z7489 u88 88),Z2286,Z2286⟩,Z3566⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5007 u12 12) u32 32) u48 48),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1493 93),Z6390,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2513 113),(R (R (R Z7654 u52 52) u88 88) u116 116),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3882⟩,⟨⟨(R Z560 u79 79),(R Z5502 u48 48),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1799,(R Z6826 u88 88),Z1799,Z1799⟩,⟨(R u103 Z2830 103),(R (R Z7784 u52 52) u116 116),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z4454⟩,⟨⟨(R u93 Z1076 93),(R Z5657 u32 32),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R u103 Z2025 103) u104 104),Z7140,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u109 (R u93 Z3150 93) 109),(R Z4714 u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4894 u8 8) u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1360,(R Z5853 u48 48),Z1360,Z1360⟩,⟨(R u109 Z2318 109),(R (R Z7525 u52 52) u116 116),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3633⟩,⟨⟨(R Z295 u78 78),(R Z5028 u12 12),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1531 93),(R Z6504 u104 104),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2558 113),(R (R Z7684 u64 64) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z4048 u8 8)⟩,⟨⟨(R Z614 u80 80),(R Z5546 u48 48),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1846,(R (R Z6870 u52 52) u116 116),Z1846,Z1846⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7815 u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩,(R (R Z4526 u32 32) u106 106)⟩,⟨⟨Z1127,(R Z5692 u106 106),Z1127,Z1127⟩,⟨Z2138,(R Z7219 u104 104),Z2138,Z2138⟩,Z3258,(R (R Z4747 u8 8) u12 12)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4966 u12 12),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1406,(R Z6054 u88 88),Z1406,Z1406⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R (R Z7572 u52 52) u88 88) u116 116),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3716⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z5421,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1645,(R Z6604 u104 104),Z1645,Z1645⟩,⟨(R u113 Z2719 113),(R (R Z7721 u52 52) u116 116),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R (R Z4104 u12 12) u48 48)⟩,⟨⟨Z883,(R Z5593 u48 48),Z883,Z883⟩,⟨Z1925,(R (R (R Z6976 u52 52) u88 88) u116 116),Z1925,Z1925⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z7852 u64 64),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,(R Z4551 u32 32)⟩,⟨⟨Z1158,(R (R Z5723 u32 32) u126 126),Z1158,Z1158⟩,⟨Z2204,Z7276,Z2204,Z2204⟩,Z3333,(R Z4817 u8 8)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4987 u12 12),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R (R Z1461 u84 84) u124 124),Z6196,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z7618 u52 52) u116 116),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3858⟩,⟨⟨Z488,(R Z5466 u106 106),Z488,Z488⟩,⟨Z1723,(R (R Z6758 u52 52) u116 116),Z1723,Z1723⟩,⟨(R Z2784 u126 126),Z7751,(R Z2784 u126 126),(R Z2784 u126 126)⟩,(R Z4362 u126 126)⟩,⟨⟨Z988,Z5621,Z988,Z988⟩,⟨Z1968,(R (R Z7022 u52 52) u116 116),Z1968,Z1968⟩,(R Z3047 u124 124),Z4619⟩,⟨⟨(R u20 Z1214 20),(R Z5759 u126 126),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2235,Z7355,Z2235,Z2235⟩,Z3462,(R Z4843 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4872 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1342,Z5806,Z1342,Z1342⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z7500 u64 64),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3574⟩,⟨⟨Z247,(R Z5012 u12 12),Z247,Z247⟩,⟨(R u93 Z1497 93),(R (R Z6426 u52 52) u116 116),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2517 113),(R (R Z7665 u88 88) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R (R Z3976 u8 8) u12 12)⟩,⟨⟨Z593,(R Z5521 u32 32),Z593,Z593⟩,⟨Z1818,Z6837,Z1818,Z1818⟩,⟨Z2835,(R Z7795 u64 64),Z2835,Z2835⟩,(R Z4470 u32 32)⟩,⟨⟨Z1091,(R Z5662 u32 32),Z1091,Z1091⟩,⟨(R u103 Z2029 103),Z7155,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R Z3181 u64 64),(R Z4730 u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4900 u8 8),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1370,(R (R Z5864 u48 48) u126 126),Z1370,Z1370⟩,⟨(R u109 Z2322 109),(R (R Z7546 u52 52) u116 116),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3645⟩,⟨⟨(R Z299 u78 78),(R (R (R Z5040 u12 12) u106 106) u126 126),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u29 Z1566 29),Z6536,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2590 49),(R Z7689 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R Z4070 u12 12)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5554 u48 48),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6882 u64 64),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2927 113),(R (R Z7820 u52 52) u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R Z4531 u32 32)⟩,⟨⟨Z1139,(R (R Z5700 u48 48) u126 126),Z1139,Z1139⟩,⟨Z2152,(R Z7235 u88 88),Z2152,Z2152⟩,Z3263,(R Z4800 u8 8)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4972 u12 12) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1410,(R Z6070 u104 104),Z1410,Z1410⟩,⟨(R u45 Z2394 45),Z7578,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3726⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z5436 u106 106),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6630 u52 52) u116 116),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2750,(R (R Z7735 u52 52) u116 116),Z2750,Z2750⟩,(R (R Z4116 u12 12) u126 126)⟩,⟨⟨(R Z930 u84 84),(R (R Z5601 u32 32) u106 106),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1936,Z6994,Z1936,Z1936⟩,(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z4563 u106 106)⟩,⟨⟨Z1172,(R (R (R Z5736 u32 32) u106 106) u126 126),Z1172,Z1172⟩,⟨Z2211,(R (R Z7314 u52 52) u116 116),Z2211,Z2211⟩,Z3352,(R Z4825 u8 8)⟩⟩,⟨⟨⟨Z178,(R Z4992 u12 12),Z178,Z178⟩,⟨(R u29 Z1473 29),(R (R Z6212 u52 52) u116 116),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z7630,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3863⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z5471 u126 126),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1750,Z6776,Z1750,Z1750⟩,⟨Z2791,(R (R Z7757 u52 52) u116 116),Z2791,Z2791⟩,Z4374⟩,⟨⟨(R u20 Z994 20),(R (R Z5636 u106 106) u126 126),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1972 u104 104),(R (R Z7047 u52 52) u116 116),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u60 Z3055 60),(R (R Z4656 u48 48) u106 106)⟩,⟨⟨(R u93 Z1286 93),(R Z5770 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2239,Z7365,Z2239,Z2239⟩,Z3501,(R (R Z4849 u8 8) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4884 u8 8) u48 48) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1349,(R Z5812 u126 126),Z1349,Z1349⟩,⟨(R u45 Z2302 45),(R Z7510 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3589⟩,⟨⟨Z276,(R Z5017 u12 12),Z276,Z276⟩,⟨(R u29 Z1505 29),(R Z6460 u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2522,(R (R (R Z7673 u52 52) u88 88) u116 116),Z2522,Z2522⟩,(R Z4012 u8 8)⟩,⟨⟨Z600,Z5531,Z600,Z600⟩,⟨Z1823,(R (R Z6850 u52 52) u116 116),Z1823,Z1823⟩,⟨Z2850,(R (R (R Z7803 u52 52) u104 104) u116 116),Z2850,Z2850⟩,(R Z4506 u126 126)⟩,⟨⟨Z1108,Z5668,Z1108,Z1108⟩,⟨(R (R (R Z2054 u8 8) u39 39) u48 48),(R Z7180 u104 104),(R (R (R Z2054 u8 8) u39 39) u48 48),(R (R (R Z2054 u8 8) u39 39) u48 48)⟩,(R Z3233 u64 64),(R (R Z4738 u8 8) u12 12)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4956 u12 12),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1382,Z5992,Z1382,Z1382⟩,⟨(R u109 Z2326 109),(R (R Z7555 u52 52) u116 116),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3677⟩,⟨⟨(R u103 Z330 103),(R (R Z5045 u12 12) u126 126),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1580 93),(R (R Z6546 u52 52) u116 116),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2614 113),Z7698,(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z4082 u12 12)⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R Z5572 u48 48),(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6925,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2942,(R (R Z7833 u52 52) u116 116),Z2942,Z2942⟩,(R (R Z4536 u32 32) u48 48)⟩,⟨⟨(R Z1143 u88 88),(R (R Z5710 u32 32) u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2159,Z7254,Z2159,Z2159⟩,Z3310,(R Z4804 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4977 u12 12) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1415 20),Z6084,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7587 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3739⟩,⟨⟨(R u65 Z441 65),Z5442,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6658 u52 52) u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2764,(R Z7741 u104 104),Z2764,Z2764⟩,Z4316⟩,⟨⟨Z936,Z5608,Z936,Z936⟩,⟨Z1945,Z7004,Z1945,Z1945⟩,(R u60 Z3009 60),(R Z4583 u126 126)⟩,⟨⟨(R Z1195 u88 88),(R Z5742 u32 32),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2219,(R (R Z7326 u52 52) u116 116),Z2219,Z2219⟩,Z3384,(R (R Z4831 u8 8) u106 106)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4997 u12 12) u48 48),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u93 Z1485 93),(R (R Z6270 u52 52) u116 116),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2505 49),(R (R (R Z7637 u52 52) u88 88) u116 116),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3874⟩,⟨⟨Z541,Z5480,Z541,Z541⟩,⟨Z1761,(R Z6805 u64 64),Z1761,Z1761⟩,⟨Z2817,(R Z7767 u64 64),Z2817,Z2817⟩,Z4418⟩,⟨⟨(R u20 Z1001 20),(R Z5643 u48 48),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1976 u104 104),(R Z7108 u88 88),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R (R u60 (R Z3073 u52 52) 60) u64 64),(R Z4671 u106 106)⟩,⟨⟨(R u93 Z1299 93),Z5775,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2244,Z7380,Z2244,Z2244⟩,Z3527,(R (R (R Z4854 u8 8) u32 32) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4889 u8 8) u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1356,(R (R (R Z5845 u48 48) u106 106) u126 126),Z1356,Z1356⟩,⟨(R u109 Z2314 109),Z7520,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3596⟩,⟨⟨Z286,(R Z5023 u12 12),Z286,Z286⟩,⟨(R u29 Z1509 29),(R (R (R Z6472 u52 52) u88 88) u116 116),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2554 113),(R (R (R (R Z7677 u52 52) u64 64) u88 88) u116 116),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z4035 u8 8)⟩,⟨⟨Z607,(R Z5541 u32 32),Z607,Z607⟩,⟨Z1831,(R Z6860 u104 104),Z1831,Z1831⟩,⟨(R (R Z2865 u52 52) u64 64),(R (R (R (R Z7807 u52 52) u64 64) u104 104) u116 116),(R (R Z2865 u52 52) u64 64),(R (R Z2865 u52 52) u64 64)⟩,(R Z4515 u32 32)⟩,⟨⟨Z1117,(R Z5675 u48 48),Z1117,Z1117⟩,⟨(R u109 Z2121 109),(R Z7203 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3242,(R (R Z4742 u8 8) u12 12)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4961 u12 12) u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1388,(R (R Z6006 u52 52) u116 116),Z1388,Z1388⟩,⟨(R u45 Z2335 45),(R Z7566 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3707⟩,⟨⟨(R u103 Z342 103),(R (R Z5050 u12 12) u48 48),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1592 93),(R Z6572 u104 104),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2626 u116 116),(R Z7709 u104 104),(R Z2626 u116 116),(R Z2626 u116 116)⟩,(R (R Z4096 u12 12) u106 106)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5580 u48 48),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1906 109),(R (R Z6965 u52 52) u116 116),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u60 Z2958 60),(R (R Z7840 u52 52) u116 116),(R u60 Z2958 60),(R u60 Z2958 60)⟩,(R (R Z4546 u32 32) u126 126)⟩,⟨⟨(R Z1147 u88 88),(R (R Z5715 u32 32) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2189,(R Z7267 u104 104),Z2189,Z2189⟩,(R Z3314 u126 126),(R Z4809 u8 8)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4982 u12 12),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1440,Z6150,Z1440,Z1440⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7599 u52 52) u116 116),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3823⟩,⟨⟨Z459,(R Z5454 u32 32),Z459,Z459⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6668 u52 52) u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2776,(R Z7746 u104 104),Z2776,Z2776⟩,Z4334⟩,⟨⟨(R Z983 u84 84),Z5613,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1956,(R Z7011 u104 104),Z1956,Z1956⟩,Z3042,Z4600⟩,⟨⟨(R Z1199 u88 88),(R (R Z5748 u32 32) u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2224,(R Z7340 u88 88),Z2224,Z2224⟩,Z3454,(R Z4837 u8 8)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z5002 u12 12) u32 32),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u93 Z1489 93),Z6362,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2509 113),(R (R Z7642 u64 64) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3878⟩,⟨⟨Z548,(R Z5494 u48 48),Z548,Z548⟩,⟨(R Z1788 u39 39),(R (R Z6812 u52 52) u116 116),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2822,(R (R Z7775 u64 64) u104 104),Z2822,Z2822⟩,Z4447⟩,⟨⟨(R (R u20 Z1015 20) u52 52),Z5649,(R (R u20 Z1015 20) u52 52),(R (R u20 Z1015 20) u52 52)⟩,⟨(R u103 Z2021 103),(R (R Z7122 u52 52) u116 116),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R Z4703 u48 48) u126 126)⟩,⟨⟨Z1323,(R Z5782 u48 48),Z1323,Z1323⟩,⟨(R (R Z2264 u12 12) u48 48),(R (R Z7386 u52 52) u116 116),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,Z3538,(R Z4859 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25406 ok25406)
