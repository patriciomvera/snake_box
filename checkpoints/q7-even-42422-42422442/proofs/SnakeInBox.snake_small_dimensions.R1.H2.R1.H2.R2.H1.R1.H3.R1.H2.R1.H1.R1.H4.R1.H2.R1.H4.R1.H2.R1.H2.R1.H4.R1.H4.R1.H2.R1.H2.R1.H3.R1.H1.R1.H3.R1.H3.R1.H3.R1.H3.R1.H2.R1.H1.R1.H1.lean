import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s38341 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1711436585663037532) (lf 114362363895876) (lf 155653)) (node (lf 57727112224777) (lf 89620801503262) (lf 1044953873959944260) (lf 57727112224777)) (node (lf 565315) (lf 138546787237916) (lf 565315) (lf 565315)) (node (lf 6375989279) (lf 864790089736650804) (lf 6375989279) (lf 6375989279))) (node (node (lf 598025) (lf 3195173) (lf 828759097586614280) (lf 598025)) (node (lf 105015240155303) (lf 864790095440904244) (lf 105015240155303) (lf 105015240155303)) (node (lf 119311039013001) (lf 8265096195010743402526) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449944167) (lf 7822320312737077985344) (lf 7449944167) (lf 7449944167))) (node (node (lf 1204243) (lf 3391829) (lf 972886380693209102) (lf 1204243)) (node (lf 134702322573461) (lf 1008918473160097859) (lf 134702322573461) (lf 134702322573461)) (node (lf 131956429430984) (lf 116553870327848) (lf 131956429430984) (lf 131956429430984)) (node (lf 139104127639757) (lf 9298122900026426048596) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10478164980977407000588) (lf 3359103) (lf 1108004266595762212) (lf 10478164980977407000588)) (node (lf 1564851) (lf 783720896249823260) (lf 1564851) (lf 1564851)) (node (lf 135804116066455) (lf 1080958476085739564) (lf 135804116066455) (lf 135804116066455)) (node (lf 16175145169) (lf 1130494775867523092) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 1597587) (lf 16980517089) (lf 14497218715) (lf 1597587)) (node (lf 1417261) (lf 112155286634531) (lf 1108015264664830060) (lf 1417261)) (node (lf 112713432342661) (lf 86866653413406) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101305041) (lf 9298077846437966217268) (lf 15101305041) (lf 15101305041))) (node (node (lf 13624270987) (lf 3457327) (lf 972886380290555912) (lf 13624270987)) (node (lf 62125695688749) (lf 107214598160438) (lf 62125695688749) (lf 62125695688749)) (node (lf 15772246155) (lf 1008900880973791272) (lf 15772246155) (lf 15772246155)) (node (lf 16040911015) (lf 8855392024062220468288) (lf 16040911015) (lf 16040911015))) (node (node (lf 3557007381) (lf 3440993) (lf 1098979474081218580) (lf 3557007381)) (node (lf 1499191) (lf 138549404860494) (lf 1499191) (lf 1499191)) (node (lf 51132995510293) (lf 7084333445201925619756) (lf 51132995510293) (lf 51132995510293)) (node (lf 9298226494919463764140) (lf 1130485978969063432) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1573022) (lf 95668450738204) (lf 9076861025044543668262) (lf 1573022)) (node (lf 4094074909) (lf 95662746484764) (lf 4094074909) (lf 4094074909)) (node (lf 778333) (lf 7896017207143898185774) (lf 778333) (lf 778333)) (node (lf 2007157) (lf 1130494776941264932) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 1130534364192292972) (lf 11074117765)) (node (lf 130304007577771) (lf 94568939372588) (lf 130304007577771) (lf 130304007577771)) (node (lf 118210990497927) (lf 8855220868584682405918) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925351) (lf 7527136373262611120182) (lf 1925351) (lf 1925351))) (node (node (lf 94567463469188) (lf 3408193) (lf 6494001588452941152268) (lf 94567463469188)) (node (lf 106114751783085) (lf 954870336271843392) (lf 106114751783085) (lf 106114751783085)) (node (lf 112713566560397) (lf 918833285130780712) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957033582820) (lf 7896161336625625464904) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 2080563207) (lf 3178861) (lf 1098979474215436310) (lf 2080563207)) (node (lf 135802102669463) (lf 1080987066810892384) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311307415701) (lf 8264952087519248678956) (lf 119311307415701) (lf 119311307415701)) (node (lf 110620845065368920025317422) (lf 1130534357481406472) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 88255274414894044026257412) (lf 10939383836) (lf 1071971072335527984) (lf 88255274414894044026257412)) (node (lf 532543) (lf 864791188308672540) (lf 532543) (lf 532543)) (node (lf 1728715) (lf 8855301942174068244526) (lf 1728715) (lf 1728715)) (node (lf 134705544077493) (lf 1044926383417786406) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 4765048839) (lf 3408153) (lf 828743704423596040) (lf 4765048839)) (node (lf 8707709976289488437388) (lf 878301994572759086) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912455614661) (lf 7896071241543333707806) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693637) (lf 954863182198456374) (lf 7315693637) (lf 7315693637))) (node (node (lf 96217938911367) (lf 3408201) (lf 1107999866938638348) (lf 96217938911367)) (node (lf 16308936883) (lf 963880277192015939) (lf 16308936883) (lf 16308936883)) (node (lf 8707854107422429315212) (lf 954868679756480552) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722712109) (lf 8265105227498765598796) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 963870386419851410) (lf 3391859) (lf 9002803831672416895012) (lf 963870386419851410)) (node (lf 12886417590) (lf 1008893184392282140) (lf 12886417590) (lf 12886417590)) (node (lf 12617996332616565440534) (lf 8265006130714777223212) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1657386792527921200) (lf 1130534357749841932) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 88859811120685952352403462) (lf 131954482479132) (lf 134154378739828) (lf 88859811120685952352403462)) (node (lf 175926223028284) (lf 109956397858844) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101305045) (lf 8855392014166615818286) (lf 15101305045) (lf 15101305045)) (node (lf 135805189939383) (lf 1130534360165761072) (lf 135805189939383) (lf 135805189939383))))) (node (node (node (node (lf 1138821) (lf 14020088509751603462204) (lf 1130533261996294212) (lf 1138821)) (node (lf 1400875) (lf 963857187447791646) (lf 1062963874557165638) (lf 1400875)) (node (lf 1614019) (lf 1135023662652096540) (lf 1614019) (lf 1614019)) (node (lf 14967038111) (lf 9298023803242437673012) (lf 14967038111) (lf 14967038111))) (node (node (lf 109960357789828) (lf 3211559) (lf 8781442887394336833544) (lf 109960357789828)) (node (lf 96218744414351) (lf 954862087988478004) (lf 96218744414351) (lf 96218744414351)) (node (lf 7969930299079227113608) (lf 9298122870339612098590) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7986864231) (lf 9298059838636526469184) (lf 7986864231) (lf 7986864231))) (node (node (lf 12013707411) (lf 3408215) (lf 1108004265119367182) (lf 12013707411)) (node (lf 101716973625493) (lf 1135019269370642508) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704933395) (lf 963886874261880872) (lf 5704933395) (lf 5704933395)) (node (lf 132507057823917) (lf 8855446079352376918102) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1302559) (lf 3473791) (lf 972874287675736102) (lf 1302559)) (node (lf 1466523) (lf 918828887084204060) (lf 1466523) (lf 1466523)) (node (lf 9076770979996205891734) (lf 8265105209906579554348) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8892402629997261095088) (lf 138002669142036) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1409359877) (lf 16913400032) (lf 138004682899566) (lf 1409359877)) (node (lf 59926672416805) (lf 116561319460904) (lf 1108016364713328750) (lf 59926672416805)) (node (lf 8412670172896167502018) (lf 1134993975837786142) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1843417) (lf 1080962874132250676) (lf 1843417) (lf 1843417))) (node (node (lf 1946263563) (lf 3391797) (lf 1071971069651173384) (lf 1946263563)) (node (lf 4362477615) (lf 1080971125167358006) (lf 4362477615) (lf 4362477615)) (node (lf 59929625468997) (lf 819750793317302312) (lf 59929625468997) (lf 59929625468997)) (node (lf 9076870068535266164902) (lf 8855446067257749012544) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46732801187861) (lf 3539297) (lf 118761215655956) (lf 46732801187861)) (node (lf 11437512784544503578662) (lf 1008922871206674499) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12544308438262509879316) (lf 7822203208151649861676) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 62129856929839) (lf 1130494775062216712) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 303139) (lf 98966985670684) (lf 118759605272624) (lf 303139)) (node (lf 8389107741) (lf 1080959575597105180) (lf 8389107741) (lf 8389107741)) (node (lf 778315) (lf 7379517380278345973806) (lf 778315) (lf 778315)) (node (lf 8389566565) (lf 138002669273124) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 1130538762238869612) (lf 13221798021)) (node (lf 97318390243469) (lf 963864884028997667) (lf 97318390243469) (lf 97318390243469)) (node (lf 963880284776317062) (lf 7896017198347805163550) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990891) (lf 8265006136212335362102) (lf 1990891) (lf 1990891))) (node (node (lf 112161729912964) (lf 3522881) (lf 972874285930905612) (lf 112161729912964)) (node (lf 105564995961004) (lf 1008911876090257472) (lf 105564995961004) (lf 105564995961004)) (node (lf 114912724033677) (lf 1008905279020367912) (lf 114912724033677) (lf 114912724033677)) (node (lf 131957033566408) (lf 8265105225299742343240) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 5838921751) (lf 3162479) (lf 1062968269382451222) (lf 5838921751)) (node (lf 135802505322663) (lf 1135030259721961539) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470204565) (lf 7379517379178834346028) (lf 134704470204565) (lf 134704470204565)) (node (lf 1080995317913796782) (lf 1130484879725854732) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 125906229436549) (lf 116559171977244) (lf 1108004267401068592) (lf 125906229436549)) (node (lf 4228243487) (lf 963870381587218460) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956932425629850) (lf 9298059828740921819182) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1103514964915290292) (lf 1130537658029604902) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13355786375) (lf 3375389) (lf 6493992579054663139336) (lf 13355786375)) (node (lf 61026184060967) (lf 95668451000366) (lf 61026184060967) (lf 61026184060967)) (node (lf 119311039013063) (lf 7822320294045380313118) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906709733) (lf 1135007169977630774) (lf 15906709733) (lf 15906709733))) (node (node (lf 95668115988618) (lf 3391821) (lf 9076861010750892507148) (lf 95668115988618)) (node (lf 8929043885775664726162) (lf 1080973869248479299) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028197523471) (lf 1135012667535654952) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129722662957) (lf 9298167931624653324364) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 153933104447496) (lf 3424633) (lf 1062950678135930916) (lf 153933104447496)) (node (lf 499755) (lf 95660598951964) (lf 499755) (lf 499755)) (node (lf 119311441748167) (lf 7822320301741961707564) (lf 119311441748167) (lf 119311441748167)) (node (lf 16175194345) (lf 792718756098211854) (lf 16175194345) (lf 16175194345))) (node (node (lf 1035927981531652258) (lf 138551552344092) (lf 135254427238518) (lf 1035927981531652258)) (node (lf 12953575609) (lf 1080973869248479260) (lf 12953575609) (lf 12953575609)) (node (lf 16980353237) (lf 9298122879135705120814) (lf 16980353237) (lf 16980353237)) (node (lf 1112522164304265398) (lf 138001998348358) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1138823) (lf 16980484317) (lf 138002669551686) (lf 1138823)) (node (lf 7181033515) (lf 1134996726899245086) (lf 127557846040680) (lf 7181033515)) (node (lf 1613893) (lf 1080987063388209180) (lf 1613893) (lf 1613893)) (node (lf 193520556818524) (lf 8265042163909842763828) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 13422895236) (lf 3424553) (lf 114361558433800) (lf 13422895236)) (node (lf 7010555477762724118670) (lf 1008905279020490804) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8560262142083443753096) (lf 783720896249823272) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7986798631) (lf 8855355995265201438784) (lf 7986798631) (lf 7986798631))) (node (node (lf 14161436819) (lf 3359067) (lf 828753600833699860) (lf 14161436819)) (node (lf 134702859460757) (lf 117653516173347) (lf 134702859460757) (lf 134702859460757)) (node (lf 16309199059) (lf 1008923970718318632) (lf 16309199059) (lf 16309199059)) (node (lf 139104127590605) (lf 137998641618964) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10551960982613777399822) (lf 116561319460899) (lf 114361558679590) (lf 10551960982613777399822)) (node (lf 2056347) (lf 1008900880973791260) (lf 2056347) (lf 2056347)) (node (lf 119311441764553) (lf 9298167914032467279916) (lf 119311441764553) (lf 119311441764553)) (node (lf 13651122103080490516530) (lf 1130534358286712852) (lf 13651122103080490516530) (lf 13651122103080490516530)))) (node (node (node (lf 4630618117) (lf 16107962560) (lf 138004548747372) (lf 4630618117)) (node (lf 90671650296583557193433100) (lf 131948912074792) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8412670172895966150788) (lf 7822194193255813709854) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 827459) (lf 9298113875234985246772) (lf 827459) (lf 827459))) (node (node (lf 1946263557) (lf 3359031) (lf 972855594232954892) (lf 1946263557)) (node (lf 4362477613) (lf 918839882200645667) (lf 4362477613) (lf 4362477613)) (node (lf 12249124496039062568972) (lf 95662746484776) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584161865) (lf 7822338331533634011208) (lf 7584161865) (lf 7584161865))) (node (node (lf 116558232961156) (lf 3260771) (lf 936838892513165334) (lf 116558232961156)) (node (lf 101717107957927) (lf 1080980471888609364) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311307530437) (lf 9297942734051098345516) (lf 119311307530437) (lf 119311307530437)) (node (lf 7584211023) (lf 1130511267736879112) (lf 7584211023) (lf 7584211023))) (node (node (lf 1351843) (lf 100060054863900) (lf 1098979475960266800) (lf 1351843)) (node (lf 12685058221) (lf 900818886352863260) (lf 12685058221) (lf 12685058221)) (node (lf 1827037) (lf 8264961095818015064110) (lf 1827037) (lf 1827037)) (node (lf 7852433461) (lf 1130537657895387172) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1543577607) (lf 3375377) (lf 7231754255613330292744) (lf 1543577607)) (node (lf 103915460010125) (lf 1008900880973979692) (lf 103915460010125) (lf 103915460010125)) (node (lf 1646665) (lf 7379517371482252951582) (lf 1646665) (lf 1646665)) (node (lf 1990819) (lf 8265042165009354391606) (lf 1990819) (lf 1990819))) (node (node (lf 5301723147) (lf 3227973) (lf 118759604977676) (lf 5301723147)) (node (lf 131954281685166) (lf 1135012670153392192) (lf 131954281685166) (lf 131954281685166)) (node (lf 130306960629957) (lf 918834384642424872) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 9298167929425630068808) (lf 15906726059) (lf 15906726059))) (node (node (lf 118208171532435) (lf 3309935) (lf 828753601907441700) (lf 118208171532435)) (node (lf 9076653869361651925142) (lf 774706000279355420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9002984002601856041108) (lf 8264961094718503436332) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 131407344877742) (lf 138001058463756) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1026919682161262724) (lf 117658683621404) (lf 118760410644548) (lf 1026919682161262724)) (node (lf 12953575599) (lf 900825483422728220) (lf 12953575599) (lf 12953575599)) (node (lf 8389402717) (lf 8855355985369596788782) (lf 8389402717) (lf 8389402717)) (node (lf 7986896983) (lf 1130511270421233712) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 11208417415) (lf 3490077) (lf 8560027915313891016712) (lf 11208417415)) (node (lf 91276186993368266130636814) (lf 1008901980485435427) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119310502125705) (lf 9298059819944828796958) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443613413) (lf 8265105215404137693238) (lf 16443613413) (lf 16443613413))) (node (node (lf 3288457229) (lf 3408207) (lf 9076473702282449567758) (lf 3288457229)) (node (lf 11363716799950764785700) (lf 1135017070347386952) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 12322920488879339913230) (lf 963880277192015912) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68726792429645) (lf 1080980466318344270) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 18790645768) (lf 3219847) (lf 118761215787044) (lf 18790645768)) (node (lf 516123) (lf 109955994943516) (lf 516123) (lf 516123)) (node (lf 135804653084887) (lf 7822338316140471222316) (lf 135804653084887) (lf 135804653084887)) (node (lf 16175194289) (lf 138002669092878) (lf 16175194289) (lf 16175194289))) (node (node (lf 26940786663461) (lf 878297595452440606) (lf 1108015263054217324) (lf 26940786663461)) (node (lf 12953559225) (lf 963882476215304220) (lf 12953559225) (lf 12953559225)) (node (lf 6510338135) (lf 7527091336166825705524) (lf 6510338135) (lf 6510338135)) (node (lf 206716105818216) (lf 16846094520) (lf 206716105818216) (lf 206716105818216))))) (node (node (node (node (lf 1204363) (lf 210014640652350) (lf 1130534361642156102) (lf 1204363)) (node (lf 15772000427) (lf 105564055535656) (lf 135254427435126) (lf 15772000427)) (node (lf 97926681115941660810297348) (lf 783713199668396062) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321433) (lf 7822338320538517733428) (lf 15101321433) (lf 15101321433))) (node (node (lf 9597722763) (lf 3391789) (lf 1107986672530669576) (lf 9597722763)) (node (lf 8781505959783715618958) (lf 1135014320561684532) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5302214667) (lf 900814488306286632) (lf 5302214667) (lf 5302214667)) (node (lf 15638257863) (lf 1080969471202017344) (lf 15638257863) (lf 15638257863))) (node (node (lf 3556941843) (lf 3539291) (lf 114361558532116) (lf 3556941843)) (node (lf 9002857885867424759956) (lf 123151745400899) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8929188018558074372242) (lf 1135030259721961512) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298240007368016167116) (lf 698134917183275016) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12819095695) (lf 2684641308) (lf 936857585284857894) (lf 12819095695)) (node (lf 4362575917) (lf 819750793317302300) (lf 4362575917) (lf 4362575917)) (node (lf 123159866687700) (lf 7379508373079091216430) (lf 123159866687700) (lf 123159866687700)) (node (lf 16577880275) (lf 1130531059885998102) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 10000343173) (lf 3195139) (lf 1130533264412213352) (lf 10000343173)) (node (lf 90673421238057828838834188) (lf 878300894926897196) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 47834057990151) (lf 7379481342685233922078) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925349) (lf 8855446060660679245876) (lf 1925349) (lf 1925349))) (node (node (lf 42334217805837) (lf 3391803) (lf 6493992581253686394892) (lf 42334217805837)) (node (lf 62126769446953) (lf 105564055650368) (lf 62126769446953) (lf 62126769446953)) (node (lf 114912724082885) (lf 1080959575597105192) (lf 114912724082885) (lf 114912724082885)) (node (lf 108807456308923179341512744) (lf 963880277192065096) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1237015) (lf 3211625) (lf 972874286601994262) (lf 1237015)) (node (lf 105015777091735) (lf 1008923970718318659) (lf 105015777091735) (lf 105015777091735)) (node (lf 117112149942421) (lf 7527082324569524437036) (lf 117112149942421) (lf 117112149942421)) (node (lf 7449960495) (lf 138003205914632) (lf 7449960495) (lf 7449960495))) (node (node (lf 1351717) (lf 109955995164700) (lf 972886382974910512) (lf 1351717)) (node (lf 1564735) (lf 963869282075574300) (lf 1564735) (lf 1564735)) (node (lf 1810587) (lf 864786791201767470) (lf 1810587) (lf 1810587)) (node (lf 134706483601589) (lf 1130511269750145062) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 2617368583) (lf 3522833) (lf 8707493781512778776584) (lf 2617368583)) (node (lf 8707709976289488486564) (lf 1135001675037114412) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729259970569) (lf 8855256897381701435422) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852597349) (lf 7896125297933001785398) (lf 7852597349) (lf 7852597349))) (node (node (lf 5301854223) (lf 3211591) (lf 118761215590412) (lf 5301854223)) (node (lf 3557187603) (lf 109956397858883) (lf 3557187603) (lf 3557187603)) (node (lf 8707854109071898132676) (lf 1135007169977434152) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023324234301610) (lf 1008918473160114252) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118209782210711) (lf 3457393) (lf 828759099465662500) (lf 118209782210711)) (node (lf 106115288719541) (lf 900806791724777500) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426781003847) (lf 7527136367765052981292) (lf 65426781003847) (lf 65426781003847)) (node (lf 62129856913457) (lf 118757658820620) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 56628540203047) (lf 123158389325852) (lf 1044943977549987910) (lf 56628540203047)) (node (lf 12819226783) (lf 963875879145439260) (lf 12819226783) (lf 12819226783)) (node (lf 6241820701) (lf 1008901980485697582) (lf 6241820701) (lf 6241820701)) (node (lf 7986667575) (lf 118759068229680) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1122313) (lf 3440927) (lf 936839991085285384) (lf 1122313)) (node (lf 91277957943850287122137102) (lf 1080959579020197934) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128107668906181) (lf 1008893184392675358) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547813) (lf 9298167919530025418806) (lf 16443547813) (lf 16443547813))) (node (node (lf 149534520999944) (lf 3539279) (lf 972874286065123342) (lf 149534520999944)) (node (lf 101716973740181) (lf 954875276826345507) (lf 101716973740181) (lf 101716973740181)) (node (lf 132506252353737) (lf 954875276826345512) (lf 132506252353737) (lf 132506252353737)) (node (lf 110016382146554406048989228) (lf 1080987063388209230) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1302683) (lf 3441021) (lf 1098992669294493732) (lf 1302683)) (node (lf 1548467) (lf 117653515862044) (lf 1548467) (lf 1548467)) (node (lf 135804250415255) (lf 9298077842039919706156) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507057856689) (lf 1130534357884059662) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 57727649128487) (lf 878307491057238046) (lf 1044949475913433156) (lf 57727649128487)) (node (lf 12953526449) (lf 116553870327836) (lf 12953526449) (lf 12953526449)) (node (lf 6376054863) (lf 8264961099116549947444) (lf 6376054863) (lf 6376054863)) (node (lf 2072827) (lf 138004682702958) (lf 2072827) (lf 2072827)))))) (node (node (node (node (node (lf 548871) (lf 1711436585663037500) (lf 138002669535300) (lf 548871)) (node (lf 57727649128457) (lf 86866653634590) (lf 9076861041537218084932) (lf 57727649128457)) (node (lf 581699) (lf 963886874261880860) (lf 581699) (lf 581699)) (node (lf 778271) (lf 7822284277342989189172) (lf 778271) (lf 778271))) (node (node (lf 4899282953) (lf 3309861) (lf 936845488643506184) (lf 4899282953)) (node (lf 97318524477583) (lf 918841538447507508) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107132035209) (lf 8855392005370522796062) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986815079) (lf 7896107289032050409536) (lf 7986815079) (lf 7986815079))) (node (node (lf 1543675923) (lf 3424597) (lf 118761215606798) (lf 1543675923)) (node (lf 103916265447589) (lf 1080976068271767619) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728595) (lf 117653516173352) (lf 1728595) (lf 1728595)) (node (lf 139104127639725) (lf 8855446078252865290324) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10478164998020038606868) (lf 3383707) (lf 9076861023945032040484) (lf 10478164998020038606868)) (node (lf 1564843) (lf 810742494416699420) (lf 1564843) (lf 1564843)) (node (lf 9076798002144061571270) (lf 1135001672419491884) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16175145137) (lf 1130500273425743892) (lf 16175145137) (lf 16175145137)))) (node (node (node (lf 7158066364012550996100) (lf 16980517057) (lf 16846094544) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 112163272884264) (lf 1062977069904658536) (lf 26941055131685)) (node (lf 117111478853765) (lf 954849988058611742) (lf 117111478853765) (lf 117111478853765)) (node (lf 1843421) (lf 954862082686828596) (lf 1843421) (lf 1843421))) (node (node (lf 13624500363) (lf 3522863) (lf 118761215557640) (lf 13624500363)) (node (lf 35737416622121) (lf 963877534855512118) (lf 35737416622121) (lf 35737416622121)) (node (lf 1053954476615417994) (lf 1080958476085461032) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577781959) (lf 9298113881832055013440) (lf 16577781959) (lf 16577781959))) (node (node (lf 5704491029) (lf 3473761) (lf 1107986673335975956) (lf 5704491029)) (node (lf 65424633258007) (lf 138546787237955) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327135043605) (lf 7379481350381815316524) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298240007367613317292) (lf 738675560167014408) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1835166) (lf 95662008287260) (lf 882806693846089776) (lf 1835166)) (node (lf 8389107765) (lf 954858784151683100) (lf 8389107765) (lf 8389107765)) (node (lf 761939) (lf 8264952088618760306734) (lf 761939) (lf 761939)) (node (lf 8389566579) (lf 1130500274499485732) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 1130537662727225452) (lf 13221601413)) (node (lf 95119232770189) (lf 107213927071788) (lf 95119232770189) (lf 95119232770189)) (node (lf 127007083520135) (lf 9297942726354516951070) (lf 127007083520135) (lf 127007083520135)) (node (lf 1990887) (lf 864791189248278582) (lf 1990887) (lf 1990887))) (node (node (lf 112159649513604) (lf 3440961) (lf 972868788372684812) (lf 112159649513604)) (node (lf 132503030849709) (lf 963875879145439267) (lf 132503030849709) (lf 132503030849709)) (node (lf 130305886871693) (lf 98961281417256) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080992019110461640) (lf 8265096218100487585864) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3691241495) (lf 3244397) (lf 936856484699471894) (lf 3691241495)) (node (lf 100617327796375) (lf 1080987063388209219) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704738771093) (lf 8855247897879028072492) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192090799) (lf 1130537656016338952) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99517413499013) (lf 5235040284) (lf 1062968271127281712) (lf 99517413499013)) (node (lf 4228309039) (lf 900819985864507420) (lf 4228309039) (lf 4228309039)) (node (lf 2056403) (lf 9298023799943902789678) (lf 2056403) (lf 2056403)) (node (lf 1135041812513980628) (lf 1130531060959739942) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 9597689991) (lf 3424537) (lf 9002677715489687502856) (lf 9597689991)) (node (lf 1433647) (lf 864786796906020910) (lf 1433647) (lf 1433647)) (node (lf 119310502125765) (lf 8855301933377975222302) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852564549) (lf 963870381587415094) (lf 7852564549) (lf 7852564549))) (node (node (lf 783713206178758790) (lf 3457353) (lf 1044953870201847820) (lf 783713206178758790)) (node (lf 12282388627) (lf 963880284506996808) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898083468) (lf 963875879145439272) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792478797) (lf 8855401037858544992332) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 963870385950048390) (lf 3252619) (lf 114361558663204) (lf 963870385950048390)) (node (lf 12886417588) (lf 1080950779503951900) (lf 12886417588) (lf 12886417588)) (node (lf 12618104422856248672278) (lf 8855301941074556616748) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 132507192107241) (lf 1130537656284774412) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 100617059360903) (lf 138546786885660) (lf 135253890367606) (lf 100617059360903)) (node (lf 1441187619047702576) (lf 954873077803057180) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101305037) (lf 9298113871936450363438) (lf 15101305037) (lf 15101305037)) (node (lf 135805928259798) (lf 1130537658700693552) (lf 135805928259798) (lf 135805928259798))))) (node (node (node (node (lf 1204357) (lf 16980549869) (lf 1130534361507938372) (lf 1204357)) (node (lf 3154485291) (lf 1008895937332641822) (lf 1071971073811923014) (lf 3154485291)) (node (lf 1630403) (lf 1008923970718318620) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 900818886755680308) (lf 1843297) (lf 1843297))) (node (node (lf 109960357789828) (lf 3309863) (lf 9002803816279254106120) (lf 109960357789828)) (node (lf 131403384971407) (lf 963869287243235380) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560226109437932765320) (lf 8855446048566051340318) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449927751) (lf 918839882334961728) (lf 7449927751) (lf 7449927751))) (node (node (lf 14161191059) (lf 3424599) (lf 9076861011850404134926) (lf 14161191059)) (node (lf 134702591025317) (lf 116559171977294) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839151123) (lf 1008922871206674472) (lf 5839151123) (lf 5839151123)) (node (lf 139104396091597) (lf 9298167937122211463254) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10551816850382935736334) (lf 3506559) (lf 8560081975002093977638) (lf 10551816850382935736334)) (node (lf 2056371) (lf 94563234840604) (lf 2056371) (lf 2056371)) (node (lf 9076798002144061472918) (lf 8855401020266358947884) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1990771) (lf 138003206012948) (lf 1990771) (lf 1990771)))) (node (node (node (lf 2483101701) (lf 16913400000) (lf 138005085552756) (lf 2483101701)) (node (lf 59926672416781) (lf 123151745089571) (lf 9076861061328427384936) (lf 59926672416781)) (node (lf 7822338331541218279556) (lf 6641602572536254922782) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1843409) (lf 1135006070466002996) (lf 1843409) (lf 1843409))) (node (node (lf 3020005387) (lf 3424565) (lf 1044953869933412360) (lf 3020005387)) (node (lf 62126769446959) (lf 1135007172595253302) (lf 62126769446959) (lf 62126769446959)) (node (lf 59928551661581) (lf 864786790262095912) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908841) (lf 9298167925027583557696) (lf 1908841) (lf 1908841))) (node (node (lf 117110136283283) (lf 3162467) (lf 1071971070456479764) (lf 117110136283283)) (node (lf 11437512784544503578646) (lf 1008922877850550356) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12544308434414017740820) (lf 7895990184446622285868) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7584211047) (lf 1130500272620437512) (lf 7584211047) (lf 7584211047))) (node (node (lf 319523) (lf 98960543219740) (lf 1044936280431722544) (lf 319523)) (node (lf 12953559221) (lf 1135002771930857500) (lf 12953559221) (lf 12953559221)) (node (lf 778267) (lf 7527091332868290822190) (lf 778267) (lf 778267)) (node (lf 8389566549) (lf 1044925283906158628) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 7231862348606289805445) (lf 3383707) (lf 1130537662861443182) (lf 7231862348606289805445)) (node (lf 130304007577765) (lf 963864889196724268) (lf 130304007577765) (lf 130304007577765)) (node (lf 1035937878814244998) (lf 8264952079822667284510) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925315) (lf 8855301946572114755638) (lf 1925315) (lf 1925315))) (node (node (lf 1171471) (lf 3547567) (lf 8707655913298387664908) (lf 1171471)) (node (lf 1080969475564880044) (lf 1080969471201902627) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 130306960662733) (lf 1080962874132037672) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449976939) (lf 8855401035659521736776) (lf 7449976939) (lf 7449976939))) (node (node (lf 47832447049751) (lf 3211631) (lf 1108004265656238102) (lf 47832447049751)) (node (lf 135801968320663) (lf 1135030264486920288) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002018649834406084) (lf 7527091331768779194412) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1080995317913796782) (lf 1130493675819008012) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 810742502000967812) (lf 116553870237724) (lf 9076861030542101807152) (lf 810742502000967812)) (node (lf 516143) (lf 1008906378532012060) (lf 516143) (lf 516143)) (node (lf 1810525) (lf 918829986730311726) (lf 1810525) (lf 1810525)) (node (lf 1135041811574325428) (lf 1130538757541249062) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 10134610055) (lf 3391773) (lf 828752500516749320) (lf 10134610055)) (node (lf 61026184060943) (lf 107214061289518) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107132035271) (lf 7896107270340352737310) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443580645) (lf 8265096208204882935862) (lf 16443580645) (lf 16443580645))) (node (node (lf 95668115988614) (lf 3457357) (lf 9002677718788222386190) (lf 95668115988614)) (node (lf 1482805) (lf 1080973874818842696) (lf 1482805) (lf 1482805)) (node (lf 12322920488879339946054) (lf 918844280247222312) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 68727060930637) (lf 9298239989218691383372) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 153933104447496) (lf 3449251) (lf 936856485638996004) (lf 153933104447496)) (node (lf 499739) (lf 98959536488476) (lf 499739) (lf 499739)) (node (lf 135804250415315) (lf 8855337969871575646252) (lf 135804250415315) (lf 135804250415315)) (node (lf 132507192074449) (lf 1130500273023090702) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1035923583015338118) (lf 89620801191966) (lf 1071984267011932264) (lf 1035923583015338118)) (node (lf 12953575609) (lf 1135017065582231580) (lf 12953575609) (lf 12953575609)) (node (lf 16980353229) (lf 8855446057362144362542) (lf 16980353229) (lf 16980353229)) (node (lf 135805122822326) (lf 13960151195) (lf 135805122822326) (lf 135805122822326))))) (node (node (node (node (lf 1204359) (lf 16980484285) (lf 138003206422598) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 1134993975838007326) (lf 129756869296236) (lf 90068884478223274941366282)) (node (lf 97926681115943860034904130) (lf 1135030259721961500) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 193520556818524) (lf 8855337974269622157364) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 1138699) (lf 3457321) (lf 118759604944904) (lf 1138699)) (node (lf 8781505959783715651750) (lf 1008913530995081268) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1663051) (lf 810742494416699432) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 9298077853035035983936) (lf 6912794663) (lf 6912794663))) (node (node (lf 7748434236364146507923) (lf 3391835) (lf 828759098391920660) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 117658683621454) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916691) (lf 1080981565829988392) (lf 14295916691) (lf 14295916691)) (node (lf 139104127590573) (lf 137999849668635) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671546511) (lf 89620801110044) (lf 118759605190694) (lf 10671546511)) (node (lf 9224227824150015983770) (lf 1080958476085461020) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123709622509769) (lf 9298239971626505338924) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577896691) (lf 1130537656821645332) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4630683653) (lf 138554573062336) (lf 138004682965102) (lf 4630683653)) (node (lf 90673421238059478307651620) (lf 138549404860456) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1630279) (lf 7895981169550786134046) (lf 1630279) (lf 1630279)) (node (lf 827427) (lf 8265105214304626065460) (lf 827427) (lf 827427))) (node (node (lf 3020136461) (lf 3424567) (lf 6493920523659648335884) (lf 3020136461)) (node (lf 62126769446957) (lf 918839882200670272) (lf 62126769446957) (lf 62126769446957)) (node (lf 12249124504285601153036) (lf 954858784151683112) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584161833) (lf 8265060189303468556360) (lf 7584161833) (lf 7584161833))) (node (node (lf 116560313360530) (lf 3309923) (lf 972867689532129302) (lf 116560313360530)) (node (lf 101717107957911) (lf 1135023665269669972) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704738771155) (lf 6715425585324827770924) (lf 134704738771155) (lf 134704738771155)) (node (lf 7584210991) (lf 1130512367248523272) (lf 7584210991) (lf 7584210991))) (node (node (lf 1368227) (lf 107214597963804) (lf 1107986675215024176) (lf 1368227)) (node (lf 16980091061) (lf 918833285130780700) (lf 16980091061) (lf 16980091061)) (node (lf 1810643) (lf 9297978763947629002798) (lf 1810643) (lf 1810643)) (node (lf 68727329169461) (lf 1130500274633703462) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 2617319431) (lf 3408145) (lf 936825697433911304) (lf 2617319431)) (node (lf 130304812884133) (lf 1008913530458210348) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259987013) (lf 7822239229252087496734) (lf 57729259987013) (lf 57729259987013)) (node (lf 8929278100447367282850) (lf 8855337975369133785142) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2080497671) (lf 3293509) (lf 1062950676525318156) (lf 2080497671)) (node (lf 131954281685164) (lf 1135012667535679552) (lf 131954281685164) (lf 131954281685164)) (node (lf 121509793800333) (lf 954863182198259752) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943819) (lf 9298239987019668127816) (lf 16040943819) (lf 16040943819))) (node (node (lf 118209782145171) (lf 3342703) (lf 936839992964333604) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 810734797835190300) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002017000365523092) (lf 8855256905078282829868) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1974385) (lf 1130512367516958732) (lf 1974385) (lf 1974385))) (node (node (lf 8412526040113556504708) (lf 117653516083228) (lf 1044942878038360132) (lf 8412526040113556504708)) (node (lf 12953575583) (lf 918839882200645660) (lf 12953575583) (lf 12953575583)) (node (lf 6510321693) (lf 9298077843139431333934) (lf 6510321693) (lf 6510321693)) (node (lf 974951) (lf 1130512369932877872) (lf 974951) (lf 974951)))) (node (node (node (lf 13355901063) (lf 3522845) (lf 9002749773083725561864) (lf 13355901063)) (node (lf 91277957943850287122169894) (lf 1008901984982138926) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128106595147913) (lf 7896125284738862252062) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676933) (lf 8855401025763917086774) (lf 15906676933) (lf 15906676933))) (node (node (lf 3288457225) (lf 3440975) (lf 936838891976294414) (lf 3288457225)) (node (lf 11363716799950764785684) (lf 112161125417036) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 123709085556937) (lf 1008916274136809512) (lf 123709085556937) (lf 123709085556937)) (node (lf 68726792429613) (lf 1135023662652096590) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 237595) (lf 3375485) (lf 1044949473765949476) (lf 237595)) (node (lf 417835) (lf 112155286634524) (lf 417835) (lf 417835)) (node (lf 122610110881943) (lf 7896125292435443646508) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507191877809) (lf 118757658837006) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 22542605918217) (lf 810734798842003486) (lf 936857587298123844) (lf 22542605918217)) (node (lf 12953559225) (lf 1008918473160097820) (lf 12953559225) (lf 12953559225)) (node (lf 6510338127) (lf 819754093462863924) (lf 6510338127) (lf 6510338127)) (node (lf 25233899636) (lf 127555698122856) (lf 25233899636) (lf 25233899636))))) (node (node (node (node (lf 1335435) (lf 210014640521278) (lf 1130537660177088582) (lf 1335435)) (node (lf 11745452171) (lf 105557613084712) (lf 1062977069367787624) (lf 11745452171)) (node (lf 97926681115943859833552900) (lf 864777994169024542) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101321425) (lf 7896125296833490157620) (lf 15101321425) (lf 15101321425))) (node (node (lf 11476770955) (lf 3457325) (lf 936856483759947784) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 864791188510081078) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 99740291179273090748661770) (lf 918828887084204072) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257831) (lf 1135012667535769664) (lf 15638257831) (lf 15638257831))) (node (node (lf 5704425491) (lf 3318163) (lf 118759605043220) (lf 5704425491)) (node (lf 9002839869819446395028) (lf 131952334995534) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1744981) (lf 1135039055815114792) (lf 1744981) (lf 1744981)) (node (lf 9298240007368016167084) (lf 1130480481410842632) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14966579343) (lf 10939072540) (lf 1044949473900167206) (lf 14966579343)) (node (lf 4362575901) (lf 864786790262095900) (lf 4362575901) (lf 4362575901)) (node (lf 119311374647496) (lf 7527082325669036064814) (lf 119311374647496) (lf 119311374647496)) (node (lf 16577880243) (lf 1130534358420930582) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 1130534363923857512) (lf 11074084997)) (node (lf 90673421238059478307602444) (lf 864785697394393132) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 98531217785703672605851654) (lf 7822203200455068467230) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990885) (lf 9298167918430513791028) (lf 1990885) (lf 1990885))) (node (node (lf 81000834017453136196747268) (lf 3522875) (lf 828752500785184780) (lf 81000834017453136196747268)) (node (lf 7583703081) (lf 105558351306816) (lf 7583703081) (lf 7583703081)) (node (lf 130306155323595) (lf 1135002771930857512) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789404873) (lf 1008916274136858696) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2080563219) (lf 3228009) (lf 114361558548502) (lf 2080563219)) (node (lf 135802505339063) (lf 1080981565829988419) (lf 135802505339063) (lf 135802505339063)) (node (lf 134705007239381) (lf 810742496161595436) (lf 134705007239381) (lf 134705007239381)) (node (lf 7449927759) (lf 1044920334828765192) (lf 7449927759) (lf 7449927759))) (node (node (lf 29140078370853) (lf 109964249595932) (lf 118761215885360) (lf 29140078370853)) (node (lf 4362592311) (lf 1008905279020367900) (lf 4362592311) (lf 4362592311)) (node (lf 1827027) (lf 7822284274044454305838) (lf 1827027) (lf 1827027)) (node (lf 139104664461525) (lf 1130512369261789222) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 4764852231) (lf 3162391) (lf 828740405888663560) (lf 4764852231)) (node (lf 8707655931444491223180) (lf 1135014320024813612) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1477220814650114056) (lf 7379562407478526738462) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7047258181) (lf 8265060179407863906358) (lf 7047258181) (lf 7047258181))) (node (node (lf 5301985295) (lf 3260743) (lf 1044949472155336716) (lf 5301985295)) (node (lf 7717953587) (lf 109964249645128) (lf 7717953587) (lf 7717953587)) (node (lf 8117504253868195217548) (lf 900825483422728232) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 1135019264605536332) (lf 1941613) (lf 1941613))) (node (node (lf 118209782145159) (lf 3482023) (lf 936845490522554404) (lf 118209782145159)) (node (lf 105565532897460) (lf 86866653331484) (lf 105565532897460) (lf 105565532897460)) (node (lf 65427317907527) (lf 864785691690139692) (lf 65427317907527) (lf 65427317907527)) (node (lf 62129722695729) (lf 138003205947404) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 88858040197222780681601030) (lf 131948911812636) (lf 14497218744) (lf 88858040197222780681601030)) (node (lf 1581121) (lf 1080969471201902620) (lf 1581121) (lf 1581121)) (node (lf 8389369933) (lf 1080959575597367342) (lf 8389369933) (lf 8389369933)) (node (lf 7986896983) (lf 138003206242352) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 73735) (lf 3473695) (lf 972868788104249352) (lf 73735)) (node (lf 97318524510375) (lf 1080971124630487086) (lf 97318524510375) (lf 97318524510375)) (node (lf 119310502109321) (lf 1080950779504345118) (lf 119310502109321) (lf 119310502109321)) (node (lf 15369543845) (lf 9298239977124063477814) (lf 15369543845) (lf 15369543845))) (node (node (lf 149536802717708) (lf 3162451) (lf 8781442890692871716878) (lf 149536802717708)) (node (lf 134702591025331) (lf 954875284275494988) (lf 134702591025331) (lf 134702591025331)) (node (lf 123159329734856) (lf 963882476215304232) (lf 123159329734856) (lf 123159329734856)) (node (lf 110016824868412175078228012) (lf 1135030259721961550) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1269907) (lf 3473789) (lf 1107999868549251108) (lf 1269907)) (node (lf 1548459) (lf 123151745089564) (lf 1548459) (lf 1548459)) (node (lf 135804116164807) (lf 954857684640317484) (lf 135804116164807) (lf 135804116164807)) (node (lf 16175177937) (lf 1130537656418992142) (lf 16175177937) (lf 16175177937))) (node (node (lf 57727112241161) (lf 900806791725080606) (lf 1062963874422947908) (lf 57727112241161)) (node (lf 1581241) (lf 117653516173340) (lf 1581241) (lf 1581241)) (node (lf 778327) (lf 9297978767246163886132) (lf 778327) (lf 778327)) (node (lf 2056435) (lf 138005085356148) (lf 2056435) (lf 2056435)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1711436585662906428) (lf 138003206406212) (lf 77978150488493595035746308)) (node (lf 10920940892388331929608) (lf 107212987547678) (lf 118761216065606) (lf 10920940892388331929608)) (node (lf 614467) (lf 1008922871206674460) (lf 614467) (lf 614467)) (node (lf 15101321431) (lf 7896071253637961613364) (lf 15101321431) (lf 15101321431))) (node (node (lf 4899282953) (lf 3326245) (lf 972874285662470152) (lf 4899282953)) (node (lf 131403519221927) (lf 98961281417251) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107668906121) (lf 9298113863140357341214) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047274567) (lf 8265042170506912530496) (lf 7047274567) (lf 7047274567))) (node (node (lf 5570224147) (lf 3539285) (lf 1062963870799069198) (lf 5570224147)) (node (lf 103916265447573) (lf 1135019267223158860) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839167571) (lf 123151745400872) (lf 5839167571) (lf 5839167571)) (node (lf 130307900154029) (lf 9298167936022699835476) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10478164998020038606860) (lf 3408255) (lf 828759099599880230) (lf 10478164998020038606860)) (node (lf 2056383) (lf 819749693805658140) (lf 2056383) (lf 2056383)) (node (lf 8191327264458147414166) (lf 8265096202707324796972) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 132506789224625) (lf 138001058529300) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1089541) (lf 16980385985) (lf 138004280246376) (lf 1089541)) (node (lf 59926403964965) (lf 5234819107) (lf 1108013066178445416) (lf 59926403964965)) (node (lf 125908377247941) (lf 1008893184392364062) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101272273) (lf 963869282075787316) (lf 15101272273) (lf 15101272273))) (node (node (lf 7453250302387237781643) (lf 3244337) (lf 1044949471886901256) (lf 7453250302387237781643)) (node (lf 3288719401) (lf 1008913531129298998) (lf 3288719401) (lf 3288719401)) (node (lf 1679437) (lf 1135001672419213352) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 8855401031261475225664) (lf 16577781927) (lf 16577781927))) (node (node (lf 3556941829) (lf 3490145) (lf 936856484565254164) (lf 3556941829)) (node (lf 65424633159703) (lf 138551552344142) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262509879364) (lf 7527055302971760164908) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1957999) (lf 1130493675550572552) (lf 1957999) (lf 1957999))) (node (node (lf 15033958558) (lf 107214061027356) (lf 891813893100847152) (lf 15033958558)) (node (lf 4094009373) (lf 963865983540641820) (lf 4094009373) (lf 4094009373)) (node (lf 761931) (lf 8855247898978539700270) (lf 761931) (lf 761931)) (node (lf 7852679221) (lf 138001058660388) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 11074183301) (lf 3482023) (lf 1108015258624950299) (lf 11074183301)) (node (lf 130303739125925) (lf 954857689941966892) (lf 130303739125925) (lf 130303739125925)) (node (lf 127008023044231) (lf 7379508364282998194206) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892547) (lf 7822284278442500816950) (lf 1892547) (lf 1892547))) (node (node (lf 918828891447050372) (lf 3473729) (lf 828759097855049740) (lf 918828891447050372)) (node (lf 132504104607919) (lf 963875879145463872) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510062301381) (lf 954862082686615592) (lf 121510062301381) (lf 121510062301381)) (node (lf 128108541542600) (lf 8855392028460266979400) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5838725143) (lf 3309933) (lf 118761215672342) (lf 5838725143)) (node (lf 135801968418983) (lf 1080987068958376032) (lf 135801968418983) (lf 135801968418983)) (node (lf 134705007206597) (lf 9297969755648862617644) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192058031) (lf 1130538755527983112) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 125906229502117) (lf 13086867484) (lf 1071975470382039088) (lf 125906229502117)) (node (lf 4228309023) (lf 918834384642424860) (lf 4228309023) (lf 4228309023)) (node (lf 2056395) (lf 900815588220796974) (lf 2056395) (lf 2056395)) (node (lf 1135041812513980596) (lf 1130533259983028262) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 10134560903) (lf 3490073) (lf 9076473698983914684424) (lf 10134560903)) (node (lf 26941189349415) (lf 918829992434565166) (lf 26941189349415) (lf 26941189349415)) (node (lf 128106595147973) (lf 7527172388865490616350) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852564517) (lf 1008906378532208694) (lf 7852564517) (lf 7852564517))) (node (node (lf 86871016292486) (lf 3162443) (lf 1062968268711362572) (lf 86871016292486)) (node (lf 16308953267) (lf 1008916274136809539) (lf 16308953267) (lf 16308953267)) (node (lf 61028197556295) (lf 1008911876090232872) (lf 61028197556295) (lf 61028197556295)) (node (lf 68726792478765) (lf 9298122895628379537484) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 963870386419851398) (lf 3375481) (lf 118759605174308) (lf 963870386419851398)) (node (lf 516157) (lf 1134993975837704220) (lf 516157) (lf 516157)) (node (lf 12618104419007622332438) (lf 9298023798844391161900) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16175194349) (lf 1130538755796418572) (lf 16175194349) (lf 16175194349))) (node (node (lf 127005875364007) (lf 138549404860444) (lf 127557845844072) (lf 127005875364007)) (node (lf 175926223028272) (lf 963880277192015900) (lf 175926223028272) (lf 175926223028272)) (node (lf 16980386013) (lf 8265105211006091182126) (lf 16980386013) (lf 16980386013)) (node (lf 135805928259766) (lf 1130538758212337712) (lf 135805928259766) (lf 135805928259766))))) (node (node (node (node (lf 1335429) (lf 16980549853) (lf 1130537660042870852) (lf 1335429)) (node (lf 3020251147) (lf 1008913529518686238) (lf 1044953874094161990) (lf 3020251147)) (node (lf 1663171) (lf 1080981565829988380) (lf 1663171) (lf 1663171)) (node (lf 193520556818524) (lf 7822320306140008218676) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 109960357789828) (lf 3326247) (lf 882806691161735176) (lf 109960357789828)) (node (lf 105015105872015) (lf 1008905279020367907) (lf 105015105872015) (lf 105015105872015)) (node (lf 8560262138234951729288) (lf 9298167906335885885470) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449927719) (lf 7822338327135587500096) (lf 7449927719) (lf 7449927719))) (node (node (lf 12013723795) (lf 3473751) (lf 828752501322055700) (lf 12013723795)) (node (lf 134702591025301) (lf 116553870327875) (lf 134702591025301) (lf 134702591025301)) (node (lf 102158438002440724053245970) (lf 1080980466318344232) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104396091565) (lf 9298239994716249522262) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10551960965571011592206) (lf 3539327) (lf 9002803832771928522790) (lf 10551960965571011592206)) (node (lf 1400987) (lf 954857684640038940) (lf 1400987) (lf 1400987)) (node (lf 9076798001593970114710) (lf 9298122878036193493036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986913395) (lf 1130531059751780372) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 4630585349) (lf 16913268928) (lf 138005219770486) (lf 4630585349)) (node (lf 59927477723173) (lf 123156241842216) (lf 9076870070726705397868) (lf 59927477723173)) (node (lf 8412634141899923931268) (lf 7084324430306089467934) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843877) (lf 8265096207105371308084) (lf 843877) (lf 843877))) (node (node (lf 5167489035) (lf 3506485) (lf 9076861008551869251592) (lf 5167489035)) (node (lf 7583703087) (lf 1135014320695902262) (lf 7583703087) (lf 7583703087)) (node (lf 12249124504285601153092) (lf 900815587817930792) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7584161895) (lf 9298239982621621616704) (lf 7584161895) (lf 7584161895))) (node (node (lf 117110136283269) (lf 3195235) (lf 1107999867475509268) (lf 117110136283269)) (node (lf 11437512780695877238806) (lf 1080980466318344227) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 102762974726246480931749908) (lf 8264925065921484406828) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856897103) (lf 101165472743432) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 352291) (lf 107214463729692) (lf 1062950678941237296) (lf 352291)) (node (lf 12953559213) (lf 819754091852234780) (lf 12953559213) (lf 12953559213)) (node (lf 680011) (lf 819750794927980590) (lf 680011) (lf 680011)) (node (lf 8389566517) (lf 1130531060825522212) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1105927) (lf 3358987) (lf 1130538762373087342) (lf 1105927)) (node (lf 103915728511117) (lf 1008900880973791267) (lf 103915728511117) (lf 103915728511117)) (node (lf 8486466154191170060422) (lf 8855247890182446678046) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925283) (lf 900819986267308086) (lf 1925283) (lf 1925283))) (node (node (lf 2080497675) (lf 3178821) (lf 8781442889593360089100) (lf 2080497675)) (node (lf 131953275027628) (lf 1080969474624847936) (lf 131953275027628) (lf 131953275027628)) (node (lf 121510062301325) (lf 1135006070465789992) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040960235) (lf 9298122893429356281928) (lf 16040960235) (lf 16040960235))) (node (node (lf 84023517546408279781031942) (lf 3244399) (lf 9076861016248450646038) (lf 84023517546408279781031942)) (node (lf 7010591510958326464662) (lf 1135039058432458864) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8117540287063797563540) (lf 819749695416352812) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 131957436268718) (lf 1130494775330652172) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1026919682631049378) (lf 116561319460892) (lf 891820490707484740) (lf 1026919682631049378)) (node (lf 516127) (lf 1080963973643681820) (lf 516127) (lf 516127)) (node (lf 6510321749) (lf 7896125293534955274286) (lf 6510321749) (lf 6510321749)) (node (lf 2023543) (lf 101166881308699) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11208351879) (lf 3440925) (lf 936838891573641224) (lf 11208351879)) (node (lf 61026049810471) (lf 954870335063883822) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912455614601) (lf 8265042151815214858270) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241477) (lf 8855392018564662329398) (lf 15638241477) (lf 15638241477))) (node (node (lf 783713206178758790) (lf 3490125) (lf 828744804337893390) (lf 783713206178758790)) (node (lf 64324987297813) (lf 1135017068199903304) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322848423038629232654) (lf 109956397858856) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 68727060930605) (lf 963886874261880910) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 18790662164) (lf 3539321) (lf 936857585150640164) (lf 18790662164)) (node (lf 516147) (lf 100059182333980) (lf 516147) (lf 516147)) (node (lf 119311441748119) (lf 9298059827641410191404) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507192074417) (lf 1130512367651176462) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1035927981061849222) (lf 774706001822973982) (lf 1099005864776204392) (lf 1035927981061849222)) (node (lf 12953575601) (lf 112155421147164) (lf 12953575601) (lf 12953575601)) (node (lf 1135030266232471756) (lf 9298167915131978907694) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 1112522164304265398) (lf 16846028984) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1335431) (lf 9335178535360133824700) (lf 1130531063107223622) (lf 1335431)) (node (lf 11745468587) (lf 94568939094056) (lf 130856380924014) (lf 11745468587)) (node (lf 97926090784102505085681668) (lf 1135039055815114780) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 23623114846) (lf 9298059832039456702516) (lf 23623114846) (lf 23623114846))) (node (node (lf 1006739467) (lf 3309867) (lf 1044936277747367944) (lf 1006739467)) (node (lf 8781442908838841073806) (lf 1080971125033140276) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5302231115) (lf 819749693805658152) (lf 5302231115) (lf 5302231115)) (node (lf 16040927463) (lf 954868679756595264) (lf 16040927463) (lf 16040927463))) (node (node (lf 1220629) (lf 3440987) (lf 972874286467776532) (lf 1220629)) (node (lf 6936804533563976614036) (lf 117653516173379) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309215443) (lf 1135024762163740712) (lf 16309215443) (lf 16309215443)) (node (lf 130307497500845) (lf 16845832219) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12819095703) (lf 86865915133980) (lf 1044936279760633894) (lf 12819095703)) (node (lf 1548349) (lf 1135001672419213340) (lf 1548349) (lf 1548349)) (node (lf 123709622493385) (lf 6715425586424339398702) (lf 123709622493385) (lf 123709622493385)) (node (lf 16443662547) (lf 138001058545686) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 4630814725) (lf 3162371) (lf 138005085618292) (lf 4630814725)) (node (lf 90673421184014633310388236) (lf 138551552344104) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 47834058006599) (lf 8264916051025648255006) (lf 47834058006599) (lf 47834058006599)) (node (lf 106994141370981130044981282) (lf 8855401024664405458996) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5167620109) (lf 3522871) (lf 972858892767887372) (lf 5167620109)) (node (lf 7583703085) (lf 918841539252813888) (lf 7583703085) (lf 7583703085)) (node (lf 100344827939107644646129676) (lf 963865983540641832) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129453998121) (lf 9298077857433082495048) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 954862087049461892) (lf 3342691) (lf 828753600967917590) (lf 954862087049461892)) (node (lf 135802102669491) (lf 1135023662652096579) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311307530389) (lf 7084360466799689891884) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856700463) (lf 114359612276744) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1400995) (lf 105564055535644) (lf 972885283463266352) (lf 1400995)) (node (lf 16980091053) (lf 98961281417244) (lf 16980091053) (lf 16980091053)) (node (lf 1810635) (lf 7379562416274619760686) (lf 1810635) (lf 1810635)) (node (lf 139104664576213) (lf 101166211096614) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4764803079) (lf 3457297) (lf 972854494452875272) (lf 4764803079)) (node (lf 130303739076749) (lf 1080958479508570156) (lf 130303739076749) (lf 130303739076749)) (node (lf 40136939708425) (lf 7896026205547059920926) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 9298059833138968330294) (lf 1876069) (lf 1876069))) (node (node (lf 5301723143) (lf 3342661) (lf 1107986672799105036) (lf 5301723143)) (node (lf 1466419) (lf 918844288233209928) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 1008906378532012072) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943787) (lf 954875276826361932) (lf 16040943787) (lf 16040943787))) (node (node (lf 100615985488007) (lf 3375473) (lf 972868789983297572) (lf 100615985488007)) (node (lf 9076653869361651826838) (lf 819741997224149020) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834291348) (lf 9297978762848117375020) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 62129856946281) (lf 114359612309516) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1368103) (lf 123156241842204) (lf 114362498351174) (lf 1368103)) (node (lf 12819292335) (lf 105558351282204) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 954858784151945262) (lf 6241820749) (lf 6241820749)) (node (lf 974935) (lf 114361021718576) (lf 974935) (lf 974935)))) (node (node (node (lf 13356032135) (lf 3359007) (lf 6494001586253917896712) (lf 13356032135)) (node (lf 91277957880799342247591950) (lf 1008901980485607470) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 119311039013061) (lf 8855355976573503766558) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906676901) (lf 9298122883533751631926) (lf 15906676901) (lf 15906676901))) (node (node (lf 3288440841) (lf 3457359) (lf 828759097989267470) (lf 3288440841)) (node (lf 11363716799950764670996) (lf 112155421147203) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 132505178579145) (lf 1080973869248479272) (lf 132505178579145) (lf 132505178579145)) (node (lf 68726792233005) (lf 1080981565829988430) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 253979) (lf 3391869) (lf 1062963872275464228) (lf 253979)) (node (lf 11584834534455200006170) (lf 5234819100) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 135804250415303) (lf 8265060173910305767468) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175177961) (lf 138003205963790) (lf 16175177961) (lf 16175177961))) (node (node (lf 57727112241189) (lf 864780749256523806) (lf 972886384317087812) (lf 57727112241189)) (node (lf 1581245) (lf 1080976068271767580) (lf 1581245) (lf 1581245)) (node (lf 794719) (lf 7822239241346715402292) (lf 794719) (lf 794719)) (node (lf 25233899624) (lf 138004280049768) (lf 25233899624) (lf 25233899624))))) (node (node (node (node (lf 1597579) (lf 210014103650366) (lf 1130538759688732742) (lf 1597579)) (node (lf 15772016811) (lf 109955994943523) (lf 1071984268622545000) (lf 15772016811)) (node (lf 117111747322053) (lf 900806791724859422) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843423) (lf 8265060178308352278580) (lf 1843423) (lf 1843423))) (node (node (lf 13624254603) (lf 3359023) (lf 972885280778911752) (lf 13624254603)) (node (lf 1450033) (lf 878307492667850806) (lf 1450033) (lf 1450033)) (node (lf 15772262603) (lf 954857684640038952) (lf 15772262603) (lf 15772262603)) (node (lf 16577847527) (lf 7896161332227578953792) (lf 16577847527) (lf 16577847527))) (node (node (lf 46732801122323) (lf 3375457) (lf 1044936278552674324) (lf 46732801122323)) (node (lf 9002857884217955877012) (lf 131948912164931) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135158341) (lf 6641611587432091074604) (lf 64327135158341) (lf 64327135158341)) (node (lf 8855504637150434525356) (lf 1130481580922486792) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 8191210140077751713934) (lf 13086556188) (lf 1044953871946678310) (lf 8191210140077751713934)) (node (lf 8389140541) (lf 900815587817930780) (lf 8389140541) (lf 8389140541)) (node (lf 123159866687688) (lf 810743595673223214) (lf 123159866687688) (lf 123159866687688)) (node (lf 16309182643) (lf 1130537656955863062) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 13221568645) (lf 3293443) (lf 1130537662458789992) (lf 13221568645)) (node (lf 97318390292645) (lf 900827139401121836) (lf 97318390292645) (lf 97318390292645)) (node (lf 98531217821732469624815622) (lf 7895990176750040891422) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876163) (lf 9298239976024551850036) (lf 1876163) (lf 1876163))) (node (node (lf 112711552835723) (lf 3350935) (lf 936838891842076684) (lf 112711552835723)) (node (lf 7583834161) (lf 107215269249088) (lf 7583834161) (lf 7583834161)) (node (lf 114912724082829) (lf 864790088797028392) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789388489) (lf 1080973869248528456) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3691175955) (lf 3309929) (lf 118759605059606) (lf 3691175955)) (node (lf 101717107859607) (lf 1135024764781297750) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510599237781) (lf 7822230229749414133804) (lf 121510599237781) (lf 121510599237781)) (node (lf 7449927727) (lf 1130531058946473992) (lf 7449927727) (lf 7449927727))) (node (node (lf 88255274378863047984037892) (lf 112155286855708) (lf 1044949474571255856) (lf 88255274378863047984037892)) (node (lf 4362592303) (lf 1080962874132037660) (lf 4362592303) (lf 4362592303)) (node (lf 1827019) (lf 7896071250339426730030) (lf 1827019) (lf 1827019)) (node (lf 139104664461493) (lf 138002669289510) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 2617434119) (lf 3277079) (lf 936826796945555464) (lf 2617434119)) (node (lf 8707709976289488486540) (lf 810743593928343587) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1477237857281687560) (lf 7527136360068471586846) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7047258149) (lf 8855355989767643299894) (lf 7047258149) (lf 7047258149))) (node (node (lf 43433863667727) (lf 3293511) (lf 1062963870664851468) (lf 43433863667727)) (node (lf 12282405043) (lf 954873077803057219) (lf 12282405043) (lf 12282405043)) (node (lf 8707800064226900869260) (lf 918839882200645672) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727060930667) (lf 8855392030659290234956) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 819742003734659206) (lf 3506545) (lf 972874287541518372) (lf 819742003734659206)) (node (lf 105565532897460) (lf 954849988058529820) (lf 105565532897460) (lf 105565532897460)) (node (lf 65426780905495) (lf 7822284272944942678060) (lf 65426780905495) (lf 65426780905495)) (node (lf 1657386792662171696) (lf 1130531059214909452) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 88859811084653856798556166) (lf 131952334995484) (lf 127557308973160) (lf 88859811084653856798556166)) (node (lf 1441187619047702576) (lf 1135012667535654940) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6241755165) (lf 1135002771931119662) (lf 6241755165) (lf 6241755165)) (node (lf 7986667575) (lf 1130531061630828592) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 73733) (lf 3490079) (lf 8560036922513145774088) (lf 73733)) (node (lf 97318524510351) (lf 1135002774548742190) (lf 97318524510351) (lf 97318524510351)) (node (lf 128106595131529) (lf 1134993975838097438) (lf 128106595131529) (lf 128106595131529)) (node (lf 9003074085041038983332) (lf 7527172407557188288576) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 149536802717704) (lf 3277139) (lf 114361558482958) (lf 149536802717704)) (node (lf 99517816152213) (lf 963882476215304259) (lf 99517816152213) (lf 99517816152213)) (node (lf 131955422757064) (lf 1008918473160097832) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507057873101) (lf 1135039055815114830) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1269899) (lf 3506557) (lf 1044953871812460580) (lf 1269899)) (node (lf 1548443) (lf 131948911853596) (lf 1548443) (lf 1548443)) (node (lf 118211661586583) (lf 963864884029276204) (lf 118211661586583) (lf 118211661586583)) (node (lf 16175177905) (lf 1130538755930636302) (lf 16175177905) (lf 16175177905))) (node (node (lf 26940786647049) (lf 918821190502998046) (lf 1098992671441977412) (lf 26940786647049)) (node (lf 1581233) (lf 123151745400860) (lf 1581233) (lf 1581233)) (node (lf 6376054815) (lf 7379562419573154644020) (lf 6376054815) (lf 6376054815)) (node (lf 2056427) (lf 138005219573878) (lf 2056427) (lf 2056427)))))) (node (node (node (node (node (lf 1106053) (lf 1711436585126035516) (lf 1130531062973005892) (lf 1106053)) (node (lf 10920940892388331913224) (lf 954849988058832926) (lf 1044949476047650886) (lf 10920940892388331913224)) (node (lf 680003) (lf 1080980466318344220) (lf 680003) (lf 680003)) (node (lf 15101321375) (lf 8855301945472603127860) (lf 15101321375) (lf 15101321375))) (node (node (lf 9195012228) (lf 3162407) (lf 8560081958509419560968) (lf 9195012228)) (node (lf 131403519221903) (lf 107214463942708) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560262142083443769540) (lf 8855401012569777553438) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047274535) (lf 8855337980866691924032) (lf 7047274535) (lf 7047274535))) (node (node (lf 10134659219) (lf 3359063) (lf 1071971070053826574) (lf 10134659219)) (node (lf 134702859493557) (lf 1135019264605519939) (lf 134702859493557) (lf 134702859493557)) (node (lf 7718215763) (lf 138546787237928) (lf 7718215763) (lf 7718215763)) (node (lf 132507057823949) (lf 9298239993616737894484) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 85837127663780156267462668) (lf 3441023) (lf 936845490656772134) (lf 85837127663780156267462668)) (node (lf 1466539) (lf 864785690750451740) (lf 1466539) (lf 1466539)) (node (lf 9076798002144061571222) (lf 8855392013067104190508) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16174948529) (lf 1130512368053829652) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 872488965) (lf 16175079617) (lf 138004548681836) (lf 872488965)) (node (lf 26941055082509) (lf 10939383848) (lf 1108015265201700972) (lf 26941055082509)) (node (lf 117111747289221) (lf 1080950779504033822) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101272273) (lf 1008905279020580916) (lf 15101272273) (lf 15101272273))) (node (node (lf 1155085) (lf 3375413) (lf 1062963870396416008) (lf 1155085)) (node (lf 62125695688745) (lf 1080963977066709046) (lf 62125695688745) (lf 62125695688745)) (node (lf 59928551710789) (lf 810743593928343592) (lf 59928551710789) (lf 59928551710789)) (node (lf 15503777959) (lf 9298122889031309770816) (lf 15503777959) (lf 15503777959))) (node (node (lf 5704687637) (lf 3514795) (lf 9002893894868871446548) (lf 5704687637)) (node (lf 11437260579116744491030) (lf 963886874261880899) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12544200348022960848916) (lf 783720898397323308) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7584211051) (lf 747682759421771784) (lf 7584211051) (lf 7584211051))) (node (node (lf 1835200) (lf 98959536447516) (lf 114361558761520) (lf 1835200)) (node (lf 8389107757) (lf 1008901980485435420) (lf 8389107757) (lf 8389107757)) (node (lf 778323) (lf 9297969756748374245422) (lf 778323) (lf 778323)) (node (lf 68727329415253) (lf 114360216412196) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 1108015261108060268) (lf 13221666949)) (node (lf 103915728511141) (lf 954870334929666092) (lf 103915728511141) (lf 103915728511141)) (node (lf 1035945575462789314) (lf 7822230222052832739358) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892515) (lf 7896071254737473241142) (lf 1892515) (lf 1892515))) (node (node (lf 112161729912970) (lf 3506497) (lf 936845488911941644) (lf 112161729912970)) (node (lf 132504104607917) (lf 963877535526600768) (lf 132504104607917) (lf 132504104607917)) (node (lf 130306155323589) (lf 963869282075574312) (lf 130306155323589) (lf 130306155323589)) (node (lf 131957033582792) (lf 9298113886230101524552) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 5838659591) (lf 3342701) (lf 1044953870872936470) (lf 5838659591)) (node (lf 135801968418967) (lf 1135030262339436640) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510330671253) (lf 7084369473998944649260) (lf 121510330671253) (lf 121510330671253)) (node (lf 131957436268774) (lf 1130481581190922252) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 125905692565637) (lf 116553869975580) (lf 1098997068146311216) (lf 125905692565637)) (node (lf 516151) (lf 100060793061404) (lf 516151) (lf 516151)) (node (lf 1663131) (lf 8265042160611307880494) (lf 1663131) (lf 1663131)) (node (lf 1135041812513849524) (lf 1130534359494672422) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 11208302727) (lf 3522841) (lf 6125057697579801018376) (lf 11208302727)) (node (lf 26941189316623) (lf 918841538044854318) (lf 26941189316623) (lf 26941189316623)) (node (lf 110514274869385) (lf 900806792127774750) (lf 110514274869385) (lf 110514274869385)) (node (lf 6778560549) (lf 1080963973643878454) (lf 6778560549) (lf 6778560549))) (node (node (lf 95667109314694) (lf 3375437) (lf 1108004264985149452) (lf 95667109314694)) (node (lf 16308920467) (lf 1008916280780783688) (lf 16308920467) (lf 16308920467)) (node (lf 43435743043599) (lf 1080969471201902632) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930661) (lf 8855446073854818779212) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1543675913) (lf 3408249) (lf 1044936279626416164) (lf 1543675913)) (node (lf 499763) (lf 94560953106460) (lf 499763) (lf 499763)) (node (lf 12618104422856248573974) (lf 900814488709169196) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 132507192107217) (lf 1130494775464869902) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 819750800901554310) (lf 138546787147804) (lf 134154915610740) (lf 819750800901554310)) (node (lf 175926223011888) (lf 1008916274136809500) (lf 175926223011888) (lf 175926223011888)) (node (lf 14832804045) (lf 8855401021365870575662) (lf 14832804045) (lf 14832804045)) (node (lf 135805928128694) (lf 138001864130628) (lf 135805928128694) (lf 135805928128694))))) (node (node (node (node (lf 1597573) (lf 16980549821) (lf 1130538759554515012) (lf 1597573)) (node (lf 3154468875) (lf 1080950779504255006) (lf 9076861042636729712710) (lf 3154468875)) (node (lf 1728707) (lf 1135024762163740700) (lf 1728707) (lf 1728707)) (node (lf 193520556818524) (lf 7896107282434980642868) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 13422895238) (lf 3408169) (lf 891813890416492552) (lf 13422895238)) (node (lf 131403384938639) (lf 1008905283517022260) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262142083443769480) (lf 9298239963929923944478) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7986798663) (lf 7896125303430559924288) (lf 7986798663) (lf 7986798663))) (node (node (lf 14161207443) (lf 3490135) (lf 936838892378947604) (lf 14161207443)) (node (lf 103915996881045) (lf 116561319460942) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430150867) (lf 1135023662652096552) (lf 14430150867) (lf 14430150867)) (node (lf 132507057627309) (lf 9298240000213807661152) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10551960982613777399830) (lf 112163272884259) (lf 882806693175001126) (lf 10551960982613777399830)) (node (lf 2056363) (lf 963864884028997660) (lf 2056363) (lf 2056363)) (node (lf 123709622509781) (lf 8855446056262632734764) (lf 123709622509781) (lf 123709622509781)) (node (lf 7852679251) (lf 1130533258775068692) (lf 7852679251) (lf 7852679251)))) (node (node (node (lf 1409392645) (lf 138554573062336) (lf 138004280311912) (lf 1409392645)) (node (lf 59926403915789) (lf 123158389325864) (lf 9076897092324469669996) (lf 59926403915789)) (node (lf 8412670170696942895236) (lf 7379472335485979164702) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 876645) (lf 8855392017465150701620) (lf 876645) (lf 876645))) (node (node (lf 24740957888523) (lf 3522869) (lf 936826797213990924) (lf 24740957888523)) (node (lf 3288703017) (lf 900825483422752832) (lf 3288703017) (lf 3288703017)) (node (lf 12249052438445024641036) (lf 918829986595848232) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7047258185) (lf 918844280381472840) (lf 7047258185) (lf 7047258185))) (node (node (lf 98966046916740) (lf 3228003) (lf 9076861015148939018260) (lf 98966046916740)) (node (lf 11437512784544503480342) (lf 1080980466318344259) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12544308438262509764628) (lf 8855220876281263800364) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 62129856897071) (lf 138001058430984) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 417827) (lf 100066497314844) (lf 1071957878195994672) (lf 417827)) (node (lf 16980123837) (lf 864790088797028380) (lf 16980123837) (lf 16980123837)) (node (lf 12765570287955020955674) (lf 7896026214343152943150) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 7852564533) (lf 1130533259848810532) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1006706695) (lf 3178765) (lf 6493884492663606050824) (lf 1006706695)) (node (lf 130304007577741) (lf 1008900885470511148) (lf 130304007577741) (lf 130304007577741)) (node (lf 1035945575395639430) (lf 9297969747952281223198) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990851) (lf 7822320307239519846454) (lf 1990851) (lf 1990851))) (node (node (lf 3154239499) (lf 3195205) (lf 114361558466572) (lf 3154239499)) (node (lf 1080969475564880044) (lf 1080969471201927232) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 130306155323533) (lf 900819985864507432) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726091) (lf 8855446071655795523656) (lf 15906726091) (lf 15906726091))) (node (node (lf 100615985488019) (lf 3285391) (lf 6494001601647080685604) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 1135039055815114819) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406036) (lf 7896026213243641315372) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 131957436235950) (lf 1130500272888872972) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1026915284114751620) (lf 117653515821084) (lf 114362364133444) (lf 1026915284114751620)) (node (lf 12953575607) (lf 1135007169977434140) (lf 12953575607) (lf 12953575607)) (node (lf 6510321741) (lf 8265060175009817395246) (lf 6510321741) (lf 6510321741)) (node (lf 974963) (lf 138001058758704) (lf 974963) (lf 974963)))) (node (node (node (lf 13355835527) (lf 3473693) (lf 972867688592605192) (lf 13355835527)) (node (lf 61026049777679) (lf 963865983540641827) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906183) (lf 8855337962174994251806) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241445) (lf 9298113876334496874550) (lf 15638241445) (lf 15638241445))) (node (node (lf 1006739465) (lf 3359055) (lf 972859992413749262) (lf 1006739465)) (node (lf 11363464594523139899412) (lf 1135017065582231619) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 12322920488879339945998) (lf 954873077803057192) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 62129722466349) (lf 1008922871206674510) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 18790662152) (lf 3187075) (lf 972886382169604132) (lf 18790662152)) (node (lf 516139) (lf 105557411561500) (lf 516139) (lf 516139)) (node (lf 122610110881991) (lf 918828887218683948) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175194321) (lf 114359612325902) (lf 16175194321) (lf 16175194321))) (node (node (lf 8486322024707295297670) (lf 783713201077731358) (lf 1108013064030961768) (lf 8486322024707295297670)) (node (lf 1581247) (lf 954875276826345500) (lf 1581247) (lf 1581247)) (node (lf 1826911) (lf 9298239972726016966702) (lf 1826911) (lf 1826911)) (node (lf 7986913385) (lf 14497022107) (lf 7986913385) (lf 7986913385))))) (node (node (node (node (lf 1597575) (lf 210014640652382) (lf 1130533262130511942) (lf 1597575)) (node (lf 11611234443) (lf 107213926793256) (lf 134154915807348) (lf 11611234443)) (node (lf 97926681079912863791333380) (lf 774706000279437342) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 23623114844) (lf 918833285265195060) (lf 23623114844) (lf 23623114844))) (node (node (lf 80396297311661228071944203) (lf 3375405) (lf 1098979473275912200) (lf 80396297311661228071944203)) (node (lf 8781505959783715651726) (lf 1135006073083625524) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5167996939) (lf 864785690750451752) (lf 5167996939) (lf 5167996939)) (node (lf 16577798375) (lf 963875879145553984) (lf 16577798375) (lf 16577798375))) (node (node (lf 1946329107) (lf 3473755) (lf 9002803822876323872788) (lf 1946329107)) (node (lf 9002857885867424759972) (lf 123156241842254) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 1080987063388209192) (lf 14430134419) (lf 14430134419)) (node (lf 139104127393965) (lf 138005084799003) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14966579351) (lf 107212987154460) (lf 1107986674543935526) (lf 14966579351)) (node (lf 4362575925) (lf 810743593928343580) (lf 4362575925) (lf 4362575925)) (node (lf 1008925627905638600) (lf 7084360467899201519662) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 16443662515) (lf 138003206029334) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 138005219836022) (lf 9463472261)) (node (lf 90673421238059478307651596) (lf 810742501865848876) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 56630687948871) (lf 7084333437505344225310) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892581) (lf 9298122882434240004148) (lf 1892581) (lf 1892581))) (node (node (lf 5167751181) (lf 3359035) (lf 972859992279531532) (lf 5167751181)) (node (lf 4362477609) (lf 105558351282211) (lf 4362477609) (lf 4362477609)) (node (lf 12249124504285601103884) (lf 1008901980485435432) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7047028777) (lf 954873077803106376) (lf 7047028777) (lf 7047028777))) (node (node (lf 116560313360516) (lf 3178857) (lf 828759098526138390) (lf 116560313360516)) (node (lf 105015777091751) (lf 1135023667417153620) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704470319301) (lf 7379508371979579588652) (lf 134704470319301) (lf 134704470319301)) (node (lf 7449960527) (lf 138002669043720) (lf 7449960527) (lf 7449960527))) (node (node (lf 1466531) (lf 105557613084700) (lf 936857585955946544) (lf 1466531)) (node (lf 1135012671898681516) (lf 954862082686615580) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 2056413) (lf 7527136368864564609070) (lf 2056413) (lf 2056413)) (node (lf 139104664576181) (lf 138001058676774) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1543626759) (lf 3490065) (lf 8559919828922833928200) (lf 1543626759)) (node (lf 6936768500368374268044) (lf 1080971124496269356) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259986953) (lf 8264961087021922041886) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315726437) (lf 918834384776822838) (lf 7315726437) (lf 7315726437))) (node (node (lf 3154370575) (lf 3162439) (lf 972885281047347212) (lf 3154370575)) (node (lf 3691421747) (lf 109962102161480) (lf 3691421747) (lf 3691421747)) (node (lf 130306960629901) (lf 1080963973643681832) (lf 130306960629901) (lf 130306960629901)) (node (lf 15772246187) (lf 963882476215320652) (lf 15772246187) (lf 15772246187))) (node (node (lf 118208171532423) (lf 3408241) (lf 9002758795676143108132) (lf 118208171532423)) (node (lf 9076653868811560468630) (lf 864777994168942620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 7379562415175108132908) (lf 1761367) (lf 1761367)) (node (lf 62129856946225) (lf 138002669076492) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 30239724216359) (lf 123151745310748) (lf 118760544862278) (lf 30239724216359)) (node (lf 12819292319) (lf 954868679756480540) (lf 12819292319) (lf 12819292319)) (node (lf 8389369941) (lf 963865983540903982) (lf 8389369941) (lf 8389369941)) (node (lf 974903) (lf 138002669371440) (lf 974903) (lf 974903)))) (node (node (node (lf 7305658333200028598407) (lf 3408159) (lf 828753600028393480) (lf 7305658333200028598407)) (node (lf 91277957943850287122169870) (lf 1008913530592428078) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107132035269) (lf 963857187447881758) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547845) (lf 8855446061760190873654) (lf 16443547845) (lf 16443547845))) (node (node (lf 1225005487863463944) (lf 3490127) (lf 936845489046159374) (lf 1225005487863463944)) (node (lf 101716973740197) (lf 112163272900684) (lf 101716973740197) (lf 101716973740197)) (node (lf 132506252353741) (lf 1135017065582231592) (lf 132506252353741) (lf 132506252353741)) (node (lf 110016824881924623630630988) (lf 1135024762163740750) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 221195) (lf 3416479) (lf 1071971071530221604) (lf 221195)) (node (lf 1564861) (lf 116553870016540) (lf 1564861) (lf 1564861)) (node (lf 119311441649815) (lf 8855355984270085161004) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507057856721) (lf 1071941932995690510) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 26940786663433) (lf 864777994370547742) (lf 118761216049220) (lf 26940786663433)) (node (lf 12953526449) (lf 1135019264605519900) (lf 12953526449) (lf 12953526449)) (node (lf 6510338079) (lf 7896026217641687826484) (lf 6510338079) (lf 6510338079)) (node (lf 25233883240) (lf 138004548485228) (lf 25233883240) (lf 25233883240))))) (node (node (node (node (lf 1335443) (lf 1720439936224313406) (lf 14497218587) (lf 1335443)) (node (lf 8633859947400709554314) (lf 109964249595944) (lf 1071986467645800556) (lf 8633859947400709554314)) (node (lf 125907840344261) (lf 918821190502776862) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305049) (lf 8855355988668131672116) (lf 15101305049) (lf 15101305049))) (node (node (lf 11476787339) (lf 3408175) (lf 936857583271591944) (lf 11476787339)) (node (lf 3288719405) (lf 100066497511478) (lf 3288719405) (lf 3288719405)) (node (lf 13758980235) (lf 963864884028997672) (lf 13758980235) (lf 13758980235)) (node (lf 16040911047) (lf 8265096213702441074752) (lf 16040911047) (lf 16040911047))) (node (node (lf 1946329093) (lf 3408225) (lf 1071957876316946452) (lf 1946329093)) (node (lf 9002857885867424645268) (lf 131954482479182) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 46734814781461) (lf 6715398563727063498796) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298240007368015970476) (lf 1130484879457419272) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 15101075615) (lf 107213926793244) (lf 1071975469710950438) (lf 15101075615)) (node (lf 4094074925) (lf 918829986595848220) (lf 4094074925) (lf 4094074925)) (node (lf 123159866671304) (lf 7822230230848925761582) (lf 123159866671304) (lf 123159866671304)) (node (lf 9224480056519836713138) (lf 747687708499165220) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 10000375941) (lf 3326211) (lf 1130538761970434152) (lf 10000375941)) (node (lf 97318390292621) (lf 918841537910636588) (lf 97318390292621) (lf 97318390292621)) (node (lf 127008023060679) (lf 8264925058224903012382) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876131) (lf 7379562420672666271798) (lf 1876131) (lf 1876131))) (node (node (lf 112711552835717) (lf 3375425) (lf 972867688861040652) (lf 112711552835717)) (node (lf 91882494649641645491191848) (lf 954868679756505152) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 130305886871749) (lf 900818886352863272) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080992019110461640) (lf 1135017065582280776) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5838659603) (lf 3342697) (lf 1044936278686892054) (lf 5838659603)) (node (lf 135802102669479) (lf 1135024762163740739) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771141) (lf 7896017206044386557996) (lf 134704738771141) (lf 134704738771141)) (node (lf 7449731119) (lf 1130533257969762312) (lf 7449731119) (lf 7449731119))) (node (node (lf 88255274414891845003001860) (lf 112163272884252) (lf 1062963873080770608) (lf 88255274414891845003001860)) (node (lf 4362592287) (lf 1135006070465789980) (lf 4362592287) (lf 4362592287)) (node (lf 2056415) (lf 8265006131814288850990) (lf 2056415) (lf 2056415)) (node (lf 139104664330421) (lf 138003206160422) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 4764917767) (lf 3375385) (lf 972855593964519432) (lf 4764917767)) (node (lf 8707709974640019669132) (lf 878300895061114926) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1477237857281671176) (lf 864777995108745246) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7852630117) (lf 9298077847537477845046) (lf 7852630117) (lf 7852630117))) (node (node (lf 96217938911371) (lf 3342663) (lf 1071971069919608844) (lf 96217938911371)) (node (lf 12148170899) (lf 954873085252239432) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132620) (lf 105558351282216) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722712141) (lf 9298113888429124780108) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 963857191810515078) (lf 3539313) (lf 8560081973902582349860) (lf 963857191810515078)) (node (lf 12416630964) (lf 963857187447488540) (lf 12416630964) (lf 12416630964)) (node (lf 12618104422856248672326) (lf 7896071249239915102252) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1657386792662138928) (lf 1130533258238197772) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 88859811120682653817520134) (lf 131948912074780) (lf 129756332228716) (lf 88859811120682653817520134)) (node (lf 1441187619047702576) (lf 918844280247222300) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8389369885) (lf 8265096203806836424750) (lf 8389369885) (lf 8389369885)) (node (lf 135805995245751) (lf 1130533260654116912) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 335881) (lf 3178789) (lf 9002758780282980319240) (lf 335881)) (node (lf 131403519221931) (lf 1135014320159031342) (lf 131403519221931) (lf 131403519221931)) (node (lf 128107668971721) (lf 7896161313535881281566) (lf 128107668971721) (lf 128107668971721)) (node (lf 1892455) (lf 900825483825446976) (lf 1892455) (lf 1892455))) (node (node (lf 149536802701320) (lf 3375445) (lf 1071957875914293262) (lf 149536802701320)) (node (lf 134702322573477) (lf 963882483530252364) (lf 134702322573477) (lf 134702322573477)) (node (lf 131956429430988) (lf 1135019264605519912) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507057873069) (lf 8855401042256591503444) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10478020865789331144716) (lf 3539325) (lf 1062968270321975332) (lf 10478020865789331144716)) (node (lf 2056381) (lf 138546786926620) (lf 2056381) (lf 2056381)) (node (lf 135804653068487) (lf 1008900880974069804) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507057660081) (lf 1130485979774369812) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 57727649128485) (lf 918841536971112478) (lf 1107999870696734788) (lf 57727649128485)) (node (lf 1597507) (lf 131948912164892) (lf 1597507) (lf 1597507)) (node (lf 778319) (lf 7527136372163099492404) (lf 778319) (lf 778319)) (node (lf 2072701) (lf 1130512371275055172) (lf 2072701) (lf 2072701)))))))
set_option maxRecDepth 524288 in
private def p38341 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4eee2ba844682cb00dc0438011018905860b2801302c14ee60d8804103951f2e06c80db18311f1e083812e8e471f2c31d87c68e3f1c8c31c871ea76f13cc2f184e2a76b176c05b934f0dea08dc4bd889b92b6226a751c7ad0f623a8a9d9c93712de4ec644388d703ba036c9c253af841609da0e9c67b03a514e629c85c8a75b026406053ab8f261f129d4c7930cee1f129d3c31d06b9437605b90dca74b0f541a653a381b61cd48835257a4ae09da9d0c0b717e54666342868723314e7e3c992b2a73b0264071539b813203123f5c7f910591f9e3f386430fd546fe8df91c10eaa46f20f7c6a503dd12de1e884b6917726341ba88cb11754e661959397930e22ce4b588b2a72b1f943f1834b0b094e4e1a08584a7230264061538f82fa030a9c6c5110f3d4e2e04c80e4a71306d410b8022a70f098c3a553858d264e0e201843aa703100c030843ca6ff0b741c9537d808e04c29bdc1b30d42194a452c96311494de635c81dd26ef493449b49819302260c47f53758fde40b29b9c21505214dc62928979120725ac481536f881211ec01e842e8f33194c3fd87990b914db620181ab110e235c0ef87d908794dae34a86c0a6d30ef41ef536792f225a63f98843908625a29b2c39d10054d8e2008416a6c325bc46b41bd835206f29afc06501114d763fd87950b914d6e10a809f01c54d660838130818f031c00480c8a6af179c20e84daa6ab05d41e28143031d03760ba83c901ba0642992c3bd26494d4e3dd87b50ca54d463ea8816a69f0e9c37a8806a69b184c1f1934b924a249c46344b7842a0b0414b44b18962169425b53498bb61bac92941338266002c09b4091836200ec33c830b03a1023e0488007011d4d1e023842aa68b0064009860901c920ee002883b1071113e039844ea687184c40e9341a4922472431c96b10c54cb631385772659113e20585810d46113a99fc66d08514cf632e81bc8a8b06cc2a2525b8816496a2a2c33d03d911362ba844c8a6f14dc2a285c8a6771a6c0f6533983661a6c0f5533786961fa299ac09f0512038a999c66b0d814cc60c9932f82be0064072532d88d21672995c2e507254ca62f384dea64f0b741a75325873a0f8a991c10702c54c861fe862b03494c7e20481b10092008a98ec50f0b91188631084c509f54c6e10a8256929325bc4a44f779ef23ddc2e453198cf6012421653179236234a98ac1932627057400c80e2910325c44405311832603a23f4c7930fd14c3e235930d8d324c2292dc57708d21132442c109072521060c9925a8503210444240a582fa029213dc28104f60e4a985c0a101c911262058448a613102c22553078d3e1a9c14952ff88164bfa97cc5df0ba6364243ad2f910e94c163928296a607211443d525b81ca00640ae48f5a4b623d2980c6cd0e8d4bfe353844aa5fb04340ae52fb820e0572477c8ef25f3260c48e52f7842a0a5a97ac5e70a994bce35192f18816113a977d2d30c254bb620586a7089d4bae0d986a703dd4b5e38792d6a5d3178c27984daa5cf143c2a952e5930623ba4a1c96312854b8e0cf8c74a5c31e4c3e152dfa5be3c3c3878d90a5bf1c2c38b8d8e915f178c26d4849909222ba96ec971119d4b6e35381eca5b3250c4b188d0920f260c48352d789ea137296ac86b123d211642288f4913325dc44c52d392ea247a487c927121d4b46421890aa59f234c48d8882a59b17ac27052cb875a4a5a964c8ab12d621b2963c8cf12e224e2962c17902fa0392961c3c1079636d2921c63524862502960c7ad0746201295ec7d725794ab6956875ca57f1a743a346c9842a0a4a363c6c70c6e1b2295ec6b325614aee32186490e8d4ae631b86390e8d4ade438897ca56b029c36d9296a5671a743f252b18e624a8c957c75f255b26044c18954a5570f3462852a9825a109c2aa52a7a4da1bb44bd875d12b321144ac526d874a49b2952d24912e54a8e2ff92a18e62205a945c3a125154a7e1ab929d870e0a6a94dc1b5036e0e4a94cc5ff07821cc494ad29507c14a5e10a825ca52b48f440e52418e624902949c2bd056235aa948c49f0b914a3e3fc83b50e2e2052946c6b30ebd4a2e2ef87ad10094a2693183e0a50f211442a80faa50b2304435c97710d54a0e93183de90af231c07d8847908e215a940c3b104ad49fe1ce83991ad922a64bb88a8a4fb103420785c8a4f712f42e452798a0a14a293bc0bf0386097a93ac2f724cd49ce15e83e2a4e304543d0854ea4df01cc225526d8bbe1bb4403526b85ba499a934c39d07362faa933c21507620e4a932c1730bbe060a931c9751181212e42589070ac549862ef8804a4bf19dc217524d92de221a3a7d23d07c91d363a686410e9d03ae06c924c81d303a400880eaa4bb0f7c464c8491191228e42488a2925717fc40e4837906e24ac31a5257a4ae207292dc95b1311496613b9257931222864ad88a0913b260c44e52558a1e153a929c75d100e255c4bac97712e9494645f924f930621d2926c60102ea1cc41e6881d0322492e4c5887d924e21f2924c9831301491e1d88258a48b18d449b924392de24aa920c3c10bfe207491fc3e3247b26044c188bea4770dbc11b4871908e21c291cc1730166061491bc0fb246b21ac4bb885287cf17cc30943e587ce0d941f24617893a136230ac6170b421852919c3bb07c948c636c838d0b91) (ReplayFast.packedGroup 6 0x43cc44682630ea61db445e917712a613a43a054278a82150ca13916a92a345c407a90bd01e643cc03f80291f523e9c8b1861922f625448a981b30d3615140f581ed22620a34144833102ce0e4c88783f1060a0d8a30cc6551f523e9c30c916b0cc645e43c9942d221e059c89881930af20d040b0542d861a150c3e4540f87ee08fc0d0836306c20f5c17cc30505f20e4aa06c0f5217a03cc46990f2a8071b2c37c53f98f060b42014c07f0051187e30f853d0b3d4ec60c980e4819303d4077915b019243ca014c02922da04de34c840b281e45c2064c283267100a609b8029004a00b49e6943522d6456c26a824f019111363228647004500a6226917b00aa4ec409b8669089a45ec34d8779005104de03e9175089a45ec02a81372763454c9f3913103561a3c9d890bd01de43cc0c9932f11ba246c445940903ba0c841319314a65f100c21e8557265d4f9e201832506aa50249f388dca76311348bd895122b61a3c02a858b21e64ec44b788cd22e245ec34780550806458c1fb83610642502444688bd11be10f42ab86292805162e0d5868f0b1525460d5868f00aa03cc07a90f3217a162ea1888dd1236222ca0481dd06420c941319315226104de226917b0d1e015421980790d3600a499c93f904c65034a16917711ba1b2c48d89510e821d4c36086c707fa19b44188629091100a60d980551f523e9c8ad80f301ea43cc85e8099286223644b888cf026e0094016802922d6443c204942b0046134c260810b0b92066c2c54137880645c434d81b31f523e9c8b18545226207ac0f6816707aa0a24198910f072600fca028305026d50c620183552262234e0c9938a889b1a5c46986690ef211348ad541d89aa10b2226c44d283a50c2a1ac0f5217a00b4014916b221e1354a155431a2a650c48b8543389a613042e453e58af61722469c8d3089b45b4226917091a7234c8b85345a68a1722469d41d22a645d4a18915b0d2e458c46993e4a863458c07a90bd01e643cc04c869300a606ac34b8fa91f4e500430c916b27a61fa40ee919984c6039a3f4c0f5217a100c444888d12e222f446788df082e106421e84a50aae50ac3f49198a85f148c8bc53d38806014c1908341281244c44448971119e4f4c0b3803f221d1866204866d08f2010c216842f09a6130429885c90ae218642ce444d88161a5c237844ca83b06cc34b941ca85b4fe4a0691770d164e0aa15c03f01e64e448795429807e030aa13c66322f10d26405882a868b0d141a483928ef31de4360542592e224b431a54178cd2505aa11c1b303d9508634c8465283f19b4362540b8f061b1a9e3c09901cd234e19094010d2606ac02a84031f523e9c1a08335067644c40b3910f07ee0d8c1828393047e42f4a05866d22d612ac20b88d3119a246c4b7888b106a235c0f0843d04c604fc00293c70126039c879423f807e026c11f80c0a83b458ca0dc33f03d95066200802d08314ffe20493fea82f1dd436054158af24c8aa09c86b10ed504610e8392a81f11bc22554038b32167428d8479280550369fc828322ee13a487953ff808e4ffaa05c7830d8150260d5869303bd501e34d8544a80b146c2a09403883245aaa00c025005a00a4887916b0a82102433693ff88f210ba9fdc8dd27ce07729fcc28526711b7e36f93f927f641b29fec451011d4e9e1eb93a6a7f745c423d808ea76306ac9d853f98dbe458c8b8878b221e059c898806b21e603cc8ad83f727ee45ec3f791790a7e18a42cc815703494fde1fb93f586820d829f9c3fb27db18a4416478b800e004c2a081308dbf1e2c8b1906d0dbe01bc9f653ef8c52166236fc78b22c641b47d48fa70dbe080c0fd915b22a60fdc03690f301de0d8485e81e3066e0cc4164824d849a08fc1c946dfa2da1a14355878b091645ac8368459005a100402686df00e2454c8b893bf22f64db44b788cd0c52106428d859ea77f15e4443c6290b391b7e8b686850f1645d48b1916b20da11640168401009a44c49f7915303561b7c49b896f110e235c9df93f1829210f29f7c06d27db43cc079915b07ee4ecc8b853eba5ba23628ccd1790a46443a3c5d16b0f1600cc018910f233242f29f4c543061a04d28ccc06722a606ac034916d08a6018c87991990802013400380130022030c09884a50a36104c46988cd123625bc44588d72706036c0ee81e103f20c848b1915b27cb0fdc1b0478ba2d601a48b6806321e6019c8a98065226246648ba804d0f1607e48b193e522b54f9e48d888aa7cb1aac1fb8069011e121c9d9c629034d1e2e0d5845327661b7e0d5845308021ae43a9875522ee4f8c444888d12e222f449688cf11be105c21e83550dbe155c8bd86350d3a1e2c3f153e38356077c9e281dd064245ec13193e18d3a4acc9efc6490e9115ce2b9856d0b914f7613481dca7b71c6c2ddc6490f85162e8ad80f3271643ca2c4c5890b76162a97fc07525fd4f662878586a7af1e4c33b8652a7ab19dc29f936ea4bf102492f53d3805a105c25280f301ea43cc9c890bca7a300fc9c853c5864a4f129e7c3f703414f36015802721790d56347855d08790d4e1a9838106a94f2e01b939aa79319ac36253c780ae025400253c583564efa9e1c00b000e05729e0c00702bd4efe343805d03bd111e2058446a77b1214047431f80de112a18dc31f06f20c6a96dc07525b5)) (q (ReplayFast.packedGroup 6 0x237e01e847b26bd235e146852182c6002c043443b8066100c444888d12e222f446788df0875147e0198403127224dc4b8896f119e235c21dc417083210f421d85210a3e17e424a85af1216158a998c065266149be93786b8a80b06cc19f86a503d14fee04f80e6a7eb06cc0f681eb066209ea99ac1b326694fbe2bb8886a7cb247c480c97712014f7e94283dc851b0a348b853dd87fa069a2a3d3df0fc514e62a38538851b458c14693b3a2b60fe49d953cd880210629e4c3050265077e0d581dea77f0ecc1c953bb867a0d829b7c3410fcd0d2e0d5943104de4fea0f7c07103660d2c0f753458f261f9296dc03f025d41b60d992da8fd306ac9ee428da0da0a343f4910f02ce44c4039940ca687157c2d7890b921625ac48a47e9851a45c48b187e90aea4cbe8bd80290fde45e418692ed87f60d8a3f4d17122c60a34836802925da190c31b86a3285a1fa48bd52ed81e610bc87952db867a4b6a348c09d0b9110be03792f08597196c34087590d710a368b8906d22da015401484570d0a100c101828d22a6458c2178557087a237448d888b05965022217d16300521aac9769131110e122c217917b0fde45e429f93ee885f0fec9fa428da0da458c146802922da41b402a932f0d5604e40b3910f085e1a4424553358d4a506a997d16320da4bb4146c28d22614bb683680290d56059c8878887091615049f7526f80521d4c3ad875922ea4c048bb43f18d9e1722146c33d00e23ea47d380f321e6064c98a92fd266a0a341c983f1034145ce9df917a925b01d497647e98fde45e2348c047081206cc7d48fa701e603d487990bd00da0264a15802309a613040859344885f00a48b684570d0a100c101861f110e155c21e88dd123624f434887e9004a00b49e6916b081215049a3842f09aa19540ed91748fd300a48b686850806115c2ab843d11b225c446781b31f523e9ca02859f01e603d430290f3217a49f42c6806d013200fc28b80228d23221c30f8fa91f4e15c42b5927d0b921a4401693cd22d6150426093468d2300a4342840308ae221c2ab843d11b225c44679405116d112e33886cd265d076e3ad86b8805345cc3f48699081600a422881db089641b20edd34322e600a422881db03ee4dba0edd1730fd21a64205802908a249bc0ed9343064a50e48bd457f8afe4f920edd34300a645cc3f48699005211449e494210d8e1b148bc916b0caa19a4200917522e21a440ed915a8d234d0c0d591730fd21a64205802908a21db48bb93bb0d1a1b2c8bd81df0f1a18664468635117a24d20edc7e9283a01bc879802922e650848b5917108a21a6436284010caa1b1c9e491792686014c0d5942f04ce45ec0ed86910f1a22244b8892d0c3114d629a85c8a4df49bc8985439a2e250be8b987e90d32102ca178028a68745cc3f48699081600a4228934322a5252e3a08635129625c449654378bce153a225c069089550be22893baa83b1fa40148451261a45ca9a1c07508954cee2fa93428fd345cc3f4933b20d94ef60c4896387b6068230cc6350ed21dd430c47e9a2da00a422a916b22e24ef48b993f1221e258c8ad81670fd244c29ded16d22e24ef44b1d17300521144a05494d92c625329ded173277a5072a13c22b0cc212aca01541da0da456ca06941ca62706aca0481dd0642098c989541da2e600a422a916b27e2443c0b39130a7e319b49f8540180124ec29ffc03d01114fc62a093fe916f18a42cf4077930622dc1ba4029a2e600a403b806f21e601a49f8906ca7f30fdc16953f1a2e211bc079936fa816456a03bd173267601da3a5c4a501850b2e19083fb06c109fea13936f22d501de8b8917320da50040149163283a454c8b6869300ee1fa48ad806b21e606ac0268fa91f4e0fdc1b1836105ba0c8419c82cb060a0e4c3a581e1111a22f446f943122ee1db413f82d08e97456c8b9826304de45dc34a876d0daa1d2a165c6930356100c88782cb03c222244468971117a233c46f943122ee1a543b686c10caa19b48b5942f08310b2e131826f22ee1a543b686c1059619ac9e9c3b106391fa603580f321e518668bb86cb22e901dea0e916300ee18648ad83f727f11866a0e9153009a44c48b6906d00fe4f9c8bd869722e250040b3910f00ee1a4c8b18403000e004c07a90bd0c321e2c098916b280a4f4c46687e912de502446b93f0a7f34fe407081a0a86b1e4c3f1542f8cda19aca17916aa83b41b48b8806d21e601c4898916322da013400380132802059c887943506c20fdca0e543588060cfc8bd835511b225c44678131280b509ca0254318d1613a49c1541d81e6456aa07c039011100a6014906d22e64cee9de9170a65f202c38c495388161a64239844a92a306cc96d485b8a86167a2aac1b3267515462a885b30aa918ce1d682568c631024217462f8072021a316c66b0b171a5c360424d806e021a09bc037011103264b7885a805345cc09b802881271024021941c805345b48b1895122b601fc03e8055005218cc318862d0c5e0fdc1b083630642093485e80ef019243cc8a99409111a22f446f843d012644c40c9932e81270c8402a9409111225c441c82dd1f523e9c9f38167027e45ec887800506760c14049839304fa039a126c3f706c60d8416e832100aa3ea47d3940f221e059c89893f5067a0ce48bd9153049a162ca0482c905a6) (q (ReplayFast.packedGroup 6 0x14f61eb83508a6b14f429a53378d4a4cda99fc611109a247a99ec2dd06294cbe243803d116d4c6635281eaa62b087432952eb8226008a954c54908614a7e04d821ea51f4ae49b547638d2a19a43b186c0a4c319a4360525b86c250ec1b152398eda4daa918c60b034546061fe82d2a2f719cc21851798d3e4bc28bbc5e10a9945d61fd81a6a2e7178c26c51718256044a8b6c663279945ae1bb8356a2c71a5c362515b807a01a404451538aba4602898c09d0185443e8b3915103f24562879c5e7217b15342e084da9f53152492f4fa780d211224c1c49f014925de1ea929e92e320f4445496f92c2196c019893925ba4f324b5c6852705016602c82670d0e07724b0c65b0d71256e339842c929f1da4363493fa57649ba49ac6a103d524ce352939492630e9491c41ed807e07b20edc68703b5151e34e854686971a2c1a5492f874e4ed2493c06b262921060358840924b1ff4918427f881209fa48dc063010d24663ab94268ef319a43bc491788124f5a1aac40306a924563f791e4922706a499e49118bf64d42465c5e72551060e0b98182831705d40c5419182ea06420e0c1a9038106fe0d481be830b05cc0c2418782e6061a0bfc17302fd06060b981808827100420944158802105220dc4010835063e0ba818e831b05d40c641e18356078221ec403087907760d581dc916b232c45a4873919621ca433c8cb10cd2166465885891ef249c49248ed924e23da45ec92711d921964938864907f22f441f483d923620f246ec91b11b923ae4ad88ea91c7256c471489392b6224a42ac95b10a922ae4b588aa912325ac448479192ee1e42426c97710990dd64bb837491d325dc47448959306225204bc983012d22c64c188b0906b253c41a450d92de143224dc96f093500164b780048f2325843c84635926a18d247ec9330c6923ee498863491cb24bc31a45af923216ba46fc9150b5d22e648b85ae912b24442d7484d922616ba286c8fb0a1920d647e850c8937239424d437591720dd2109c8950425025e4268096800b20d4002483d907a001241fc83f0009236e405867127b5016e02d943091af019412648cf80c2502218fc40b063d074e0d881d2911b1fec9c6485d80c24e1206ec60101b920562049346901b102499f454580e215123cfc07324b5044e0bd81128dbf1fec3cf421f836a087a0f5c1b303d507a60d981e88947103425141d1836207420e6c1b10399073e0d881ce83cf06cc0f3442b881210aa218c40908611b663fe86d885d306dc1744519881e14620e5c1b1039506760bc819c8ae31fe440a444b87524982216c409085910a62048428883301c4a03441780ea4baa1f9c40926310a362f5928e84ff13242164261804619140f5402984c245b4014828d04fe019402d90f32802021a1a0c50f0b050986146827f22e211c49f7425b84b60dec130427f851a09fc033917107e60d0401443f3851a45c413f80672262017c8b683418d4e11c4984427fa262454c13f9170861b1a8c984427f851a01740148471011e0a320f6c12f003203020edc1f926ed046e34f930880530a34014916d04fe046c228845322e245ac9ea91790fde45ca08dd17122c600a413f81db22b64fdc8bd87ef22f20a341fc8363060e0d84199833903da454c0d58341221e237c8b5942b00ca45b42018fa91f4e021ca1f86df006e1dc487990bd22ee50c404a88d912e2046a0edc27f22c60d04887942b005245b43428403051a0c348bd87ef22f24f548b5803303da454c0fc937726da45dc4b788cd126e105c0ed86b9094a45d43a9844a83db09fc8b18341221e0a3401487ef22f24f548b58033285601948b684031f523e9c0d9942d067a23641b0835f03ce07b44b883eb07e60bec32186450c6e190446783930832105c10d88d70a3612943e184a3101a15ca186d16304fe15e49b7427f805245b41468fa704fe458c8b8830d08a2114c8b5803d27aa45e43f7917b0c520fec2ce857101120694031819d07020ddc9d3430da2c645c418693b28dbf0a340318fa91f4e0e4c13e93fa861b44c413f910f22e250ac8b1810322da0a344469153285a4cd446d917b129e157442e862907f60d84190814d0312069213fd16d051a00a413f9171061a114c8b593d522f21fbc36f430d84fe44c48b6932f22a6458c18686dfa2f6456c1469163285600e40148fa91f4e0fdc043836106c60b7419d943f0efa1b7a45bc067010d09fe8b6802904fe114422988b722e109fe898932f22a6223413f9170911b45b401481f927ce45ec342840326ee45dc34e893f117a2234a048149087a237448d893d27c54cbe8b1828d266a4cba41cc087007a121a049c6730125046e01988cf1072106408d8004a87f0b4493382d2a87b0194043543b85a20b4ca1cc3d524d550be01e8086a85b0a3499a917b00ce00a48b68685080610f41aa855722620cf446b542b851a00a432c865b22f24f548b548b7a2d6150445b533580ce4cd29f1c0290d0a07e49bb86b922ee1d4c34e93e3127e505645e888c83b707e40ed430d80521fbc9f3917903f20c348ad93e987f20d8a1a0c28d007200a4032810727d245e43f7917b06825052a0ec49f09bd506e198839284ff0a3401486550cb609faa06c06301114de6043800901cd49be34e87e2927f00a4342893f24dd4dde0d582690eb24de2485d3770d71) (ReplayFast.packedGroup 6 0x13a3b5c04f102a220c8d0869324424d44166c3ed230619742629377215a00ac02788151106468402994470ea61dcc35c91cb127224dc440924d037a0a7c2714287856a472c14382cc898b20540279377215a11443a5920f08ae1314915474b80de046a262c04f0d2a1d2c26243ed809e4ddc856888b07da114408d920f08ae48ac91086950cde1b0e3b586c287db222c02783ed241e046c489d22708d248821f6c3ed245619bc02786950e961b0221dc52322d90fb68f8804f102a220c8d0869311164ddc8568053288e4bb4a00830906164534897922f07da1964489931326ee42b4027881511064684349888b00a6411421d92030092073c074938b050e50aa489c65926ee42b43498053288e013c82286370c7219ec9018523087625bc0ee8753270d222e40a806b229a47c4a0092ec911319ec23a827e910701b449a4815a44218ac9bb90ad221603cc8e59395034d1e7e02081ce8f2f22fc1f141a98cf606a23a5c76b24411b56022945a8c931e5c17446218cf601249ed459783d650e4a114313808a19e418981d08adf19ec02484308ad31b5410f44c5a6ee42b4228845528921b0a13dc6490c721f22028c107061204d2027c051229a4ddc856804f21d203bc07a92212216472c0c9932080a34ddc856804f21d201448c1940101ea47c49f491ca847f0c2c0e841a9809218c2028c27b245648b4a2384c50cba1a049bb90ad009e43a4910823f241e014435c875923961d4c913862707fa20c2028c403035201440138939126e22049b08913087a04fc055883a847f489c13d922b0cba13149bb90ad009e43a4013922d0d02511c234823f2406189c28084fb0ea61294a2144c58ad213148a6456984f648ac9bb90ad2442115c441920e898b114413d922b26ee42b49108457241e489c22c92032092411c0b3912f0a82189c40a859709721314128c56f0ad2172211fd377215a412482380ef221601bc31384490c4213ec2b7856909721722027c27b24564ddc856804f08a2115c22c9221241e489c901804309920d2c21586370a821e7ca22404f847e4ddc856804d00a2013c8a688d3221508fe13d922b047e460c32e8251241e48b49bb90ad0e96472c07981db221648848d0806f0d4e4c2423492268e971d2c9104883a65a489a3a5d22723e2147e31384cd87ee069a11fc251241e4ddc8568041047e44bc266910b02ce489c079914d2442472c3cf82492859133611f912f04a2483c037938b07db4ddc8568167289508fe128920f047e442c020840b036201bc04c802302164124823922127160264061819b099a49ea11fc3ed047e472a1f6d37701e642b211fd049208e092411f81ed061e0bf4a008393229a0fb40ca81a0882b09bc271434b88c209fa128d377215a0154916827b24561a04a23904504a200940218041007e480c8c1912f0cb60d2c35c81670a3d0d2e13d922b0cb648843a9834b262e4d8c91384a50c4e13fa1a5c27b245648b43ac91cb0ea6511c441891326de47c2128d377215a0154916827b24561a04a23841522160d2c02d91a111b22374440893d0e9603cc8e582512306197448986b904421d4c9fc91f084a34124823825123e11d2e9109377215a00ac0169183240619ec13f8475244d105604c9377215a1054016874a882b026420a874ba406488426480c2882b48b413d922b0d02511c32d9227082a4b7449c86b90eb248848e5862727b9105604c827b2456196c3a5936284f74884a29827a850301ac9d8427ba6ee42b4a2a91cb244203d48749463240600b4a2f846b241e09eca2384150082460c333828126c6489c252862709f50a060209183000e026446688d523320a04a0391a0882b4ddc85694552396488407a90e928c6480c016945f08d6483c13d922d0d16015404c944727c6468413481dd1112222c96e88dd087a155c06184a5082a146c91394658c4e165a9f1d377215a518c901802d08d6483c13d9049208e01b49f191830cce501c441931726c612949c854078cce4ddc856802d037e06f4175822103da44bc0b394072299518e336847704fd3ea60238fa884ff010c13f546189661fa647588b88d1b1a343f4545fa8aa472c9bb90ad01e6442aa2ec03f0181516e337945986120742a2bc073261911ae34c846aa8ab502c910945388fe489aa28c49d0db1513e16e8350a89b11449f3427ba6ee42b413d84550086480aa25c193229951263369202a88b51148a6446b88d60c7aa23d37700fe42b2a00d377215a059c8f88309225d4fd635381ea84f74ddc856845108aa5002128c2510492073c9dc86370c720bdc9fa827b002207a410f8337072551160b3912e84a30c0c1285377a6ee489aa21d363258e1ae2a20c7810d8d50fe3128500a87719e40e854318c6e4c22a16c637039d50ae1d89296a84f19bc0e7540991aa0a040df5407883247c2128c2510395500691092030cda09fa9fbc03b01114fbe01d825aa7cf199c0de92cf27994f8e34d866f27b7508c0f581d12872073a9ebc67b03a14f56240808ea76b019c12653b38cf6073a9d3c249039d254e0348952a72b0fe48f8538d8076072a9c2c06926194dde047848124414dbe1fc822105a54db601b891aa6a318ac28053478076021a271c68703f6077226ec4dd0b6a138a8ccc69300c249348cc81dca2a71c3c3c44935851e24d2899d1532265)))) (q (q (ReplayFast.packedGroup 6 0xec49138316aaa30e74907554f8bbe0612aa6cbd1016a39f2aa5c0b5030955262ac884caa8f12fc26885c8865f19c4a86432d865e0db4196464982121922271c05309c555162368136a553011c954538588fa4e12aa1c0350cce4f32991c0652645540e0bd817d2a0555062ba87e6aa7f1a7c3a3553d901654ee3128828aa73001c984490b883a12420eec90b03b94b3e3338035259d06f601a8667037954de38780c2aa6b01b49c552cfa6c64b3c0de55238e3202fc38d5503836201040114fc18d3a3f027f9c4a51fdf196c9b14fc18d9a1d943a44fb588c23e7a7d5d2ef100d3e7e26383f29e7701047f74f2d809254ba793cf271e593c8e7cf8f231e753e7e7cf8fc103e63eaa7cfc1fb04023e7a793cff303f63ed2791cf2703ea3c8a7f7c67504aa073a3bcc69b0ef13faea918fef2a063faaa99c5231ba954c60bc93ceaa5f092ca50552d807204c211fc679047d54ae22a9382aa5305ec0be81b300ea008aa93c5c70b7205f406380c100861362a92c6030321540632b81fb0d7103b603680eca58b018c96254ff8bbe0ea4403545fa4a20f829fac07527e93f562ef88069ee705e40d04f6f90e625fc4034f358c06517c92593549e333dbc7ea8f351e3253fc0bc95011eb13cd67b78fd502f203d47ec8f349edf3f54a8e80631ede540c7b94f6f9ede03c47aa4f739faa54740318f72aa4705e4a904f739ee63d62a8ed51d02f23f62a90c3fb0341547e05a8c9aaa3b3d547ea80f1258a3dbaa8dc69b0d81546612b871eaa2f1a5ca73551582f2068aa89c6950e8d3dce0788f7283b701840ed55118eca1a74980550f80aa10f2a86c6cd26f53f6631581a29fab3f54a818fd8aa1719cc23a84c7085954263ba871c889b05ec0be844caa0f1f5c0ef55058aae1662a81c1792a03189c0d154ff81ea3d52a7ec4ab08b24d8a4a2c945262e4d8aa7dc3bf07c153e60f88a14831b05140c646218d4e01d431041cd86160732a7bc0b9030953d637e87070ca553ce33986710a9553c69448806a9df1ff436985c8a9db174c91654eb89ea108424854e982a2055c01154e78b121634287859ea9cb143c2c8854ca9c7086c14b54e18812103426c54df8b9e5222a6ec7b70f7a194aa6dc5f5215a4d0430854d9855e01fc07f54d38416036ca6954d78c8618dc3e454d58922122434c92f0a9a70a7c1e5873f24ad53462e994bea15b0f1c85654cf8be653362e994bf29974b5430954c981b2064443a8614a98f185407d94c590b224a2a61c6bb087e121aa60c5c10b7a161a11dc8750c2108d611d8369046952fe1d280b3030947e68fc90a508aa481a14cc6cf09450a5614c838305294d3e2e792ef269d52f638584d8a9771f341a754b9930e206aa5bc7d71c7d52d639f8276a96748f440d504780ee0ca41049046a96346c449a915883d31a940f454af8ba24b02a56c20b053e24baa55c517022552a603681e6a94f0f34301881ca94b46b440591b0a9470e7c0dd82f4a94319d40e748a384ee228c27753db822a4f6aa4fc5db100d088e11182eea93b1f54a4dd367089552663f9918310354c160659304a91f19d40e64187a91e4adc0c3549786e60bc2a4ac7331031524e2e6860ca923073433c86750ae142b62fa90ac92d31f544b48920a91f1bd42ed8808a91b176c9a7548b86da0bcaa44c4950965521e2828562a90b1cc42ff92aca907169c294548183c64e92a3fc83d11f951f638486ff0ca551ee1e094438bf6510aa3cc3c11035511e2ff9446a8ef25fc8f8547587461ecc4025473921e158a9a8d2ad0eba16a49a88956a8e314143ea85291302206aa37c601079a511aa36c4110a9551ae399881ca8d30b7418c54678b7a137a941c6b323552416941880490932124482545f8c0643a24bdc5d70fe625ec402545b87be51569318806a8a7170426f44ad917a12b2a25c6770859462e0f9918aa89321cc482496d919225b2a23c731103951164ba8804a8871f5440d540784ae19d40e847618d660aec3b054018752177c36d8806a7f3202c12c53e98a1e16129cbd39706514f8e9608bb0a7b71e8418c53bf83ae0ca29d8c49509dd4e5608a831aa70f01b401153778e664ab29b7c7ab0f5a3832956d2ad10394d4647484b2a6430f2c1e68c38a6270f3440d92a5a496064293dc73f103948be924881aa45b04840c1522b903a23d42775227870e0962910c38304b1483e2eb87ab1009480e2ff90e8a3e31eac22551cb8dea30528d0d2a5100946663f991839086261a8b6c503109945364818524a25f0f4414b45338a661722885c7dd103543a61e390ad8fae206a824c93d095d411e0ea8292a08b1a6c0f448a3914623e24bdc84312f1253e4458168927b23ac437490f921e262a45ec8bd12f924d633c81cc922725e442187f691ff25ec47584b2911721ac4304287808a0a1a440c0450395205633781cc8ed701cc224465d90aa21ea296c03b039d131634981dc87db1f243e182dd277d0b3644a88ff0a590a1e085812e809f013c40a828712261d2a143d221241e19749bb90ad07da460c0159447110221fc0de8221126e489c3b5804f102a220c8d08693098a11fc91582cd050e1ae2440c4c5241e013c40a888323424d843499377215a014ca23924d03ba098c467843d262205248a6465d87da460c32e922b009e195434a87690d811dae3b5922b129e) (q (ReplayFast.packedGroup 6 0x56f443d88a104e208247e7839281db05f40768f68ad2b59f47559689079e5a2c16e963f191a0d3cb4b96951bd95a5e3e682150522032c9895695ad120b74b3e8eab079e0d3c3e6963f191a035c989569380d64d6ab40c21505221b2406587252d025492b44d63f2d11554e0e29552ad1f0194031819c8a430194290563facfa3aac1e9817916962d1c1d8963f05ba5894b45968f042a50e43fd88292af61d0c32981e505255a3e68c8eab07a601fc5a58ded054a5a3616e90811f9e5a341a6835100ce4c62b46c2dd02f205540a7968cad1759f4b47563facfa3aac1e98d192d1e01fcb45963ead23019ca11568b9cf20f1c10a817916962d1c41487d71df617fc40d898711661d0caec82930d4a07547fe832905aa499a3a1d57b0e861d14b459568ac7f34646f682a52c7e4202b47c3fd1d555a36317961ead133234b448e78ad171fecaf156898fae4c4c06c8efaad0f432484280ef21f15a1600880c2ad071cccade9681a496529ab3fc4ff234d59f61ed882cac7f58fcad59184acf701fc68256798bf651aab3bc3d924cd55ee384957aaceb04e40ce567382b20d42b38c08102e159be8558783210959b63019354acd7001c0f3566983d2105c0f380710b11599e1dd83e0abbf0454aef566580720c52b1fd63f1cf1598e1ce88048b5716ac40d56618fae36c2b2fd54b297e35d2b2ec5ff1afd596e61a9561190159665c89657a7ce2ff2b2ac1e5274952563eb949484db09b440c56538bfe3762b28c5ff1035593eab08f04ac9b1a743f6564ba7be552aa09d4132a955926a0995a4ac8f1b6c405823303720c5a781cd8f2ac23c0a394c2110e5209dab22c80b0635590e1c1825eac830e6caa5563f9a32075c6f6527b8bfe49eab1ed2031bb158ee66a92031a0958e61df95a4ac6f565c4c6563588821622b19d24b031d588643582b12c4158c60dc831aac5f06dcaf25305a94e4c14a92562d8956473ab15c807256e5512b14c97510d6177caa28807014e1b6ca1554678b62519ab13c70f27a158963fe8219072531e663c9524ab7b180cade56238e4a1e22423c84701f9588646083e2ac3f0ec41c9831503864e22943d28710f558766969589174d586e22b91dc86e7029c994426d86e609b4194419187920642b0cc17b05be499ab0bc5df075258440c155ef81c257ba4bdc7ab12f522f6a4688bd2b35585687a94a92309584e46b819cac234adc225560f913621bab06c7a32849582e27a9152ac13070c9c85607883a5392b02c07103d5580e3e18318a5b34b6437c56018bce569aaffc3bf28be556aafec41d09b957ee9288190ab37176c37a959aabf30ec41c382fd04ad57de0a4816cabeb075c8c255f3883e56b2af8c38706f60e3498a55ef81be008aaf6c2e10dbd57ae18b8319008a073a5a2c865118d2d065a08b450ca557a6270847509bd579e2ed85df17e5579616f8022abc70ec4933929b05c2194aaf0c5e7083a56342a54f6f874e177c7b79588abbf1e8418e55dd90c605baaedc2b705623282423c847118d576614995c7052d575e24e849f043d575610d829aaa4f16e42e3952709bd574e0218490a62b4a6c98a8392aba30104a1355cf80824eb2ae6ce6501b636c2ae5c8c112ea5542ae4c1d50409571e0369422ab8b4a141f255c387ca231442a95c180fe03f2497c2b1125d56fe1708392ab7b035c0c855bbab060c72ad1c3b12b4531e663c8dd901b230fa63cc0d701b631e2adcd27d27111f2e3e58d04ab6f49441ee55b5808610c2ad9c01902c556c615b82a9196d56be26784feab5b1244243806925e156ae03381e6a4eb08541d88feb24ea095aad4c37304e5569e20e84d8ab4b03643008190ab470964ad0c2f70725567e1549324ab3b036c07e559b816e5222288c5110a95560637a9580ab330864a28559791920f82acac44b022a1e842a85593877e0642ac8c86b2a9524be1ce948d125e25fc1b7925cab1f0f5c1c953a780824e9aac6c5c109b1527e375949eab170adc1f255898bbe52faac3c215248d561693685df256e52faac1c38704bd08d60dc8234ab0302dc11b557f89024202abec1d7232514f616e853caaf70ec416181c52af3085412c5577816e5362ab4c7430e8a194aa80c6872a0153262f994c8aa571734294546b879651aaa69c0552a554f9e2ff94d2831b17f40c653138c064c4a916c3a1245910560298414906b00d49f3450d880e14320bbc4071069025e0bb8096842706b4109449b880a126aa7bc3a529ed553e3019568a2170f1c88555458752553aa3ac0692a89131603084c4839b19e40e653378bae51d221dc033087515e62bc9336aaeb19bc0e8405983f201621aac05f06a955ce8f487ef23cd19261808648a55319dc9545529881654a29d9c0492765074e02481d2aae30f3492792490c0655a40c787cd0272161aa4bd497046153de2ee94f6aadf17741f0928529ed55b62e9956b8742184496a94ecaad30f3440d53db8752177c435897503064f6c22555678bae048c1d48182a21717ec88555658bf60f043ea94b307c9558e1cc82b107b955862ec94beaa971774aa5555f8bea1842aaec5f10ba618427accf5b1eb2172232ec1910cba03f2aadc5fd028a063aaacc5f70c264cec48e8725249e12dc0658190a5570f1c95555578c224d0440d5555892a17542d7538785260a5c04c9386aaa7) (ReplayFast.packedGroup 6 0xa946df50758bb205c4445818081db0fec076506987865252612c3b105ee5a52505d06903ea41d23a1cddf174e37942a3c12324f103b607687f90762151c1e882150582208ca8a9267253650e417087431a2e33543eb96b521e2422495991ef23661d6c8f1804f0e2e13fa3a1c0ed0762151c1e882c1104608543fc8c25036e0b843a181a321e20a3c3509423002e01c4505819d2a1a16c487d8258a1e30ec41e882c10ff2586410a84b72bb2191487850fb85c20ec40e282ff2a1a15c23a1c0ed0ff230940db9619042a0ec436482910e864334878d5ef0386095c12c80bf27a25912866c6450c961d1a3a1c2150d924224b40874292bf0ec40e1895ea1130ec49b58763038a0962612c215076229de7f583928e93003c01081308a8f03b453b8cb70796208c68b9683184a0f4c1fe8cb70796345cb418c2502f21cccb558a2f01da1fe41d893e105ba589487885470e9246ba2a3c3b102f20b741c9834f2d72064c0a7815902aa587c2a39389211243ec01f80ef219943c616e90f126f25ae29f0ccb71a2e1ccc66a87d723664f848d74a7787fa29dab0ac62f0072004c0984a7781da068c1e988232c6629dc878913e8e931a843a44a77ac66585453b82dd069e5ae40c9815921ea151c8c2826f235d29de53b968cac2b58ccb5496c103ae57d4b0a95ab2d115b06b1996a91cee1cccb5ec74d235d5aa66d887d700fe46cc84087e72d525af4b5fc60902ae0672b5dcc110e662e9ab5bc0b5030158ce15282bb1bd5589e1d4954aa58b080c0fb9194a5071f54989513b87524992076c82d07de03b441650658fba05248325119879a180cb1994a6a1db120c04740ed87f603b40d14aa58faa39c23a1d283191507a689d909102ce4462076c1e902f20ec41608743036643c4414957b01da0b740f294392c4a1fec3298a2f00fe3cba076c1e905821d0c41490f102f2085407690ed154a0a5a876d6bb12a243c40d9806d2b8e1914352869b0326066c06f8215076201fc79796192bde070c12c82572c4e1b6c3bd870f014e010c87695e709161e84a73880112e625f492488712a8a2f2c8858c0a941b114c84f474387f607a416096b70e85282e00380110762071412c82570e2a030a3a1c21505221b24b4088291416283461287690e864b147935681879a5a02b5ec0632d515ade1fd96b6ad7758ec5bd89852c530ea4b1456b783d20854160829103265adcb5cc2dd06995ade0f482c1042a0a4407096a902f22a94364528385764a0a552c215076220a43b2825903621d0c3278aa5145e4acc3eb807f21315ad66128f3519a95ace040816e83d320b41fd81e8ac7f029cb1f562b8752177cb15562784b2589c12b56b1ac225512b4ac245072554dea9b82568f9725cc924910a84cb036c5fe41e9834609949fa83b127ba03b40f482dd21e21f2c53b8cb7174e01fc9ed89851e5e423cb4a83510f9a1a940f5806d033a416c2f78dd909d2205ab4ac2dd02f204e4038814f2d2a0454b0f47cba7ba09941d880ed03d20b74b5883510d4a07ac00b806d033a18243e582a52d1b01fcb4656b1a7ba099407683b103d20b740bc8071029e05640f586430c8a18dc3e582a51f9e587c1c99389038604b4b56c7c3062d5aae15682a51a2d43c603396a883d307540f495ab03ce52a4038819d0c1243c465b8db11bca01fc3ee9098a1e343c4b0a968981b644fc682513580ca0572132c0ed04ca0b741a69135196e04e416e83b1174e01fc9ed886102dd44d613293dd01da068c16e834d02f2064c0ac9379226a0a9416e83b121023f3c8c290f503e603bc1c991590486431289ac3b105ba1f2e5bd8d1127b62614b4c4265a7ba03b43e58265226a5ac465b8db1187e0aec6f587d7262603cc84890770f0207e484a5135a26a5a2413296ad2bea30940a190f5124e44daae6c97508954d6e9ad939d04b944d689f8cb684cb099465b807f20ee42040fc82bb212a37ac3c0909084cb0ec489a82a519aa2dec1e187d704ca41dc07a954510d24924b1d4265875205cc1328269103226149ed82d506e944d689a95cc92bb21c44ae5135832644d4b44ccd5227f01fc8405135abea2dec840913702ce02040a49477235233ccb448d10a1db0ec418d8319038657923e5d3dd01da5aac04796a900ca018c3e58cb71b6230fc0a19137226a07e489d8483227d1f2eb5982a519aa1f2c612814321d95aceb5690f4ad630a9466a87cb184a5abe3eb9312ad5b1f2c06b95f518ad5aaeb54806500c6067430496ab1b6237945d38149221643b489b898501e221acaa256aba1e2573687a95cd01b657d468250f1854a33546828d1102921f7406d87e721e15aa61d8862f049a021c0e18315070e095ab53c9430df15a962ef956702465a6ab51c6a500da07aaa3bc3a924ca21cca3b56a189061b1ab4fc5190b915a76aa2923501ed052e2fe83cd2216052cb1943c987925a0ab4dd44924f15a661e59442ad2f1cfc77c56958752253c932568b85fa0e4ab44c5911a1559964be88712acd4de61d8806526f2021ab1fc8712a894de60e196649ed3018c9bc4eab83ae41da646c8b30659257e01b825690f703f442cc75f10b2257a076d67d1d560fecb1f8d1916962d1cb3e8eab07625a2416e968b2d2a03b40f2887b0ff61ff4329957b105121ee7f5943881db0f3c6468ded01ae0a9407683c903aa))) (q (ReplayFast.packedGroup 6 0xf441d580ed2d6b068cb5a80ed05ba36445c893db10c258c4a4d87a124c60c62a4dcb9129363642b5ac7cd0faa0d440ac8d88a72f4e5c41451edaae647b2b1dd5ef052d0c8e1e386032a9e0c8c0c74c798fce4acc304864f05c256fc18c831704360114328828b18f14e5e9cb82af1a320abc5bd963b2d865622b55c7ab1a154e5e1d580ed1b2235445c883c70fae4e5c392876f103226149ed82e12566478a9cbc0ed075600ac1e88d911aa21f5c1e38b9107524be4b55965d10d2060c08a831905aa0e1c6bf82930bfe07549cb90e8acbb59746a856ab8f425aac1579482ad5703b46c88d511722112c4b9965da49259748745661ad0a594aadfc7fb2b7d30d661a8d7f01b25982b42c03f00820c6ab3ad6732c221f5c73c56738fae2f2aa41d4831a315986b578d50acaf595c65082b51a2d595e15782bb1b1d4e869d08296aca74eb406080110436538c9d0c2910d42508a98ec5e7263915a69d08b91016a35d204fc09f0ad1593e03f8b7aac7b093401b8011018158c603f8ca0ac3b01fc66a560fa10643dc07790c6a74302cc9d0558f819659d2a5ac7a3106d00ae8ba802aa90758445bd52ad921e157a932c5170b91498e08a8170a4b30e641f1524390c605b27e0c5fb0fba442c282814928e51e7e6ef879f0629377e18a8679063134b61e580db0e7e17fc24a88a299170b74ac74c79a9d2067261fc3170cea57aa538c3a7241d08c6b558878843f01fc68c4211abae0e4a015c02b187d07662f581d8805700ac0d341d98e1615c2015c17303b20ecc01580ed18f2322cb5a821f074a02cc1058231042229c210fc1d901da31e464596b507661fe40158d8f079230d46ef85710db634b46ba870107fa1b6c1e981790e660f2c7e08d5105ba0e4c10f809f2d1236242fd92ac9f831f5c8d98fc1235d34b62ee8d2c9bbf17ac0638d75016a0ff48624d2d816a4d42645c1d901da34b463c8deb00560ecc05983fd1a5a0ad46458ddf2486431426791a6a48734b415a80c72189432e4c5887d2ab53c0e924954e9bbf15c42f580c71b9f0ff48654c8b8db61bbc2b885eb1b9d31e641181d983b230fe0768c3f1721315e0ac96b8987f595c5d3489f87b6069a44bc3c107c507660d381d910511d0e035815c83b31d0c1d58173005603b40ec8d912d520e9414f820b14e20b5411896c11b22082c1e1807684630e94434889702fe227c1184a71874a0c5c18c81b9022a29c20ecc743075605cc01583a903b202cc14f820b2b1221a4437889b046206e418b821185aa0f2c03b41d98e860eac01581d905ba084418c4a4d80fe05c2108c3a9022a4994434924901da0f2c62b41d981da1d4c3a183ab005635441e180ed149a29442ef83a902e61f5c61f92652c4e045418c82d504da25cc22588070f521e8c62b8985130e0dd4459821106521be40ec924284db0f0c92488b104da01da61fc3c318f221a2538d60f02fd227e08a96308e870eac01580ed1bda34b4b0e83a7016621a443792491136068c1e9963d1b620b7418b81b9113e08c41b796530e85227e07696848e87510c40d8de50f9a59ca1f6c043275909ce304819c805700ac0d34265ab12593a0dfd263089503de1e580db296900ae64580ed04e60f4c0158b91174e0a7c10583cb01ee208cb5d8c1104ee22844c490692cf220645e58c0b0f9a0b74b3940f784ca2e9a015cc8b0f7e1e84076802b037e03dc14f820b10460fb4a5f8f030b421ba639983cb24b251aa1f6c0b3053e48da07bcd850796176409188232d6a363c39980f722be0da413b889f114224044c485290b4e51aa0dfc0ed01b630fc4118ef91dde1ccc1e585d90246558407bc86910da49244819483103900ae645827307a605e43de87b70f7e1fe43d080ed05d629c453a8d2d1bbe1764091956110d221b4924886312061d0c29486090b4e5a0c0ce80cb104637ac15a802b04120dbc1f696611035025e2f384d8805702cc1d285d902465584437886d10aa226c48180f7046e08c4294802b00fe01ec37481bf0b5a142443f809700095b0616e8e78ad57218c0b55659824651da645d6ab19165962b2dd65b179559660769658ad1318240ac819c99175aac64587a12c224f9c77d565b8fae46cca5dc6a30fc9322e0768d91079603b43d0844b12e631e69248c57a4f635fa61fc0db1afd09ceb638c3f04160a7c3df80ed0796208c62b82dd079e31e45b0965b191621a43999249113a09cc40c81d52975315e1e58c7916c2596c6458c5710d249248344c79ad825a2443483c91e0530feb6387bf1bbe2e9cab08869249e30fc1e68c78ad8f03b461a8d2d10460f246c756c58d4a1f92b61c871131509c60ea8270ad830f2460856b5855a0a7c6c75611ac225622b07d60f04615aae3d080ed2d555a76059969cad5737b45d396112c395aa66c880b318255a562e185b70a995a3643483cb2d13493cade5685ad0a0a7c1528ca0ad0b32dc1578d2cad0704e40b656338b4e240429455b981b603eaa4ad28507c14d4615683cb0e664d428c5d23501fd222e4458170a2bf1764a4a514f849a00dcb424a0b9416457c8c590869417282c0fd8201229d065e0cb8155029e56e2b0fc6bb0f1148ae2ff922aab6317641cd94958246060a9f0c06300ce0a429bcc38705fe096287dc0ef210103b607681a6a1e31f5c3f9508983f646aa6dfd5b119ca) (q (ReplayFast.packedGroup 6 0x16ac136574b8a2a17223ccc6a30f315d263e687f2ae8f241c2b05279824e49e2ba2c5db25815d0e39f93b090130e8c4045741822a0bca865c3cd2196510ab9fd5c52459504ea0995a4ae7b0ed41c957338bce1384b9984deae7719dc3e457398cea1c62b27c3a12c9e5b62397c72f0d5a1d7ab9bc0a109455cd600c801301cd251ea0a8946ae67107428057318f6249e2782c7b11e095cbe36d825aa5934b24916566187420484b30922cada30ea4b68572d82ce4202b95c79d0a2e0ba2b94c3b50e2e5874146427985820f441d68278a4a30f34928529587824a52b93cee1016a302ab92c19b0b915c8e323864d0e8d5c8600c800b01855c7e00c80c2a60b493c9249304ae3b002c9c8571b872e5c42132c5fb04c95c66154964b8736592ab8bc12718095c56b6c92b7266d0536a4a922c819321fc064814ca35f0fec8d7564f8252593ab5ec2ad2d795a5eb4b8deb0e623762b4bc7332d2d588e3559622a73305249cc571385c60d42b77d6ef117d5c461e083e0ae1f22fcb86d24928850c9e2018326ae17493c9249525294e032cb83485790ae0f92b84d28502fd063606c818cae0f1c9414d57058db61e842b856e187f65b82862c3fb218952262ee9488ae071e943d78634ae0304a4b7fc7b105e55bf634c8652adf714142935689800e039a4b8c0cb098b0f5cb44432780c225c4262418b878a22c49278327031607540658290a487490c43656f985620f9204fc28b013d5b8609083fd2dc15bdeb7196dc82d702040b55399878e1f749cc910a86870d0c14856f58e4a2442b79c215252e0964b78c0412ae95bbe9279524addb08048d54279842a4ad44c28877260909d613c836f04e95bae33586c10c861f12b74c6db09b95b9e27a95fcadcb59742e09356adc721cc4bf928aadc34314b6fc1ed2225595eb2b9112adbb177c91656db8d36571ab6cc3a10bb204a40c156d58a1e5b5295ac3a90bbe21ac4ba92b4adaf1b6c3b05305879a4c12b6ac7cd0b0d5b4e01c812eada3589c95b949ead9318dc3e256c792e64b0295ad545256a201ab3dc3c7288d59d602493d6acc321b445582eeacaf18bc01c8013025d595633587c4aca7029c26e564fa5920bcab18c00b0026021ab0ec25d04b25296020943aa8bb07fc0fe9094a6b3010401f8314954b1f5c55253158e6217fc3ea9249102d3c0e78188be81df433c84880ef21f943ee1e094468ad3431487d90f4844b226411b402b834e0fec015421fa71601bc031848a81db0d9440d402b844a087c076802b2d9215a295ec3b3187e15c22b4c3fd0ad11ef688190d901de428a3a4d359272d15a616e81a307660f44a8a8a530ff24a6c3a485690766003ca6e879f8632011418b474985ba0794b5c834f03261a7414a456987660b743fc839304361e7cb2b93970e9230fc2b885eb0ad23f323a4c2dd07661fe43df87b70f7a1d249ac965526291e7ea2e879e9f9b13fc86348bb878e5212116c0f502e1089607696c92cae0ff401583d1044a598495e90c4844b0ff407696c92cae087c7e6802b07a20ecc3d087bf10165294b1882d505fe4564b63822d044a520cb1e90812c3a59d4b3d83c71176511ab18d6d1210258c4b2780b3218a594c01f879ea57b5b1c0598bcb18222dec95e8bfcada35854b3656cf803a003c06056cd8c060f340c756cb87661efc2f48570aa4b0f34a9256c99046087ab63d6571b1e35fc6a892bd19415b0e213812d25e95b062f384e10b82154ab5dc03d09b959b69cb803b0629244e3598913241d49461f092512cd95ad6322869d2baa008a489c7ab1225087e10f882cad5710fc24753958f424e5210fc3fd043d5aa60658272aceb01fc68b44b5882212d210fc21f105948ce1dd92330fae17fca595535878217fc1f0923d21d13586a9a8d60843f0fec10f567390c621e2b2fc5910a1e597620e92f4a9030554a405535855e33920e4c1c90635419603f9064a93706d40d98292a90746b48ac822f21894a96a5383cd0c064a92a08c2972a6a0a4a9cfc20121014e5e18a8ddf039d207e33a871a843f087c0d342658fba207a10fc26501da4e5c10f4a538ffa5042132c82914a60994b55939701da01fc840963d011e43142b484f5234d31e614493a4843f5aa4862821f2c7a4202132c1a302f2294c9cb80ed18f239e4b548c130fae0f1c7e790c52366031c3f386091df617fc40d898510d6099428785e70b9212f48d34c79875600ac1e881a314a64e5ca41802b02f203b49cf966118f2526cb3991b2a73f1e849cf96752365520e52983a700560f440d1939701da520cb30949b2c9e59cc4bd908123664314602808f0fce15a4b2dc50f0b2258ee2f3841d0a95520e1d387a12cea5844a41807f12f642048d98c05011e1f9c3c987e50a1e1644304965b0d4a16140c98294a93702cc86252f982aa053c0114a5380560f441d580ed14a60b74b5a4c35a74201c41484a5381da35446c88b9107524be45278a5300560f441d593970fae30d40bc949b12f646cc3d08d850fce31e4287965d10d2060cb2f81150bce0c6c18c8553070e0b7c024963a986b03b461a5397834e4e5cb5d82af1a325aae1d5802b07a20b740d196c106320c5c02281b129065b0c39282dd145e2decb5593db02562614af789112d123442b61ca2f2d5604acaf7829529c6078c01156c18f42520ab5dc2dd0056) (ReplayFast.packedGroup 6 0x3ffac1bd02f08ae3ce2c1ac7d51b5d2a8e3ea8aa2b0671fe43148828b0633ce4809845520091a367db8ff9305a1a32c17d01108a6400ac16cfe900c23edac15c7fd0ff606c4204867b0ca560a63fe8fb71fce1a1c16589611ff21d4ca9f5827a0820b2c8044f798c5620a202cc0591eda3d9c0ed8f7880b34d8492680591f8e016c7dd5825a02a401c22a8f3cb047196c32c900cb04306a4279856eb03f08a485f581d80ce4fdac0dc3092771077634381dc86870e1c1a158198246490c8af545587821744a2a58178e664ceac0ac3a70dda5f8ac09c3ad2569604601686612799603e2408136a94b0c2ca525381893a137a4a2c24927651a4e3499380923312ac0188945123152ce1e085fb2966225ac06c5e709c1602e2f0854a8b6b17042da854ab013179c2a55807a996060292ac5e10b1e4952c02c5df0c1a4b4c22556e9923e21ac4ba954529fe029cb7443f1a9e61c643fe83f0addf0b5c9cc5597adde0f92a2ac39d2abe565c4945367a6ce598a1b5c7ab0bb614142f89493123a247c48089750a4a2014400836b094e2252159c39d05661bb4a2a9258b0071cc41f398018eba256449157ff87c25ff6bb188c6aff70f6cbb857a1af425c42a28c70128a11eee38887bb0ae15fe61e69442afef0e5c1f057f58be21842bf9c3a103054ce60369338afe30f2caab56b78bba5adaa9ec77b2a795eee1cd97baabcf1744af3527b879649eaa76c3a129d955661e69558a70f526c9c35497873e525aa38c5fb28e15f8e2e88faaaf53108c8b88022a3370e6cbf1515d83fe07c48cd506fa0de4572aa9c66b2aa55db61e083cb1955462620581b32f51099e133976d23115fbea6d8bceafdb0e9c40257eb803204c2bf4c5d10ba627a2bf3c3a503095eee1d297ba84c306cc13057e5a9ee351abf1d49503095f8684181f3230d5f7e48e9249215918c63368630afbb27343d589e8a31f463c0fb908cafb7150404b57d990d6559abebc53f06315f5695b948cafa721acaa280a7076209741c393da8323035c0c857d1ac1e03cc0789052af9f004400380c0af5f1a9c3294d219a4246eab43c3cd267542c6b43905faf9e417c07a90b0ab6b1354ada51d9840207cc8cd508fa11a114c84751d3a3a611548ec57a5af4a46a2690cd21220530b6616909d2f5e42aabe7c0f101e64152be6c5c10b6a153abe5c3b30ae15f262fa83c126995f1e9a583e4af8b042c09857c383e207f483c57b183625ec2b04c3b104b2582412e57c183f63ecabdfc3c126754b169628fceaf4f01b4bd357bd870e0b74aec57bb87523592bdcc00b05be04ac9cb51638d8a458c34c94e6a44f030c0e1922726b145c62899170911b0b8444657b788b247da645c179191555be1d2956eaf6b1c34b6552c59e5e080c7fa5089a58a4222318c0430c615ece1cd8184985b30b4900845524195ec60da8258af5f114c8504c2d88ae11648fa4c17985a0adc60b4897873a225abd6c6750e415eae4b092c71fdd5ea635394f4af4f52a498c944eaf4b424c10191e48b7719c42dd8720af4719ac3378316af4348f4a3c579fa5a62012bcec5d30b9e17345f755bb809256eabcdc7d717915e662e985cd16ed4de61d89378af2f28541588a18af2b0ecca6e8570aaaf17d4aab515da2ba46240f99084a58b4b14bca81f920ed5e569629094a2ab17ac26c507b85be0e2c170969ea0df455483d81f120dd45560fe81f722a907be0f78582a2e30b7c8b857938ba2174c5bf57918c7e1934390452d8cea14b2bc7d35901855e363e08316af1717442e985cf17ed22363dc888caf1304b4043453ba9e61c82071c009000e038a299c53b0a655e1e2e885d30b9a3022b16d62d23bd5e164358184af0721aca7b5781a40a484422b90a2ab6b19ccada577f87360e641ce8b94aefb01a49fb577b8bee08ec0c755fb877e57eabbcc03b2819568618195a0aeef5ddcbbc81f5040241dabbcd06b03f64542bbbd167232a07cc84a519da33a5ddc0fa820120f55dde83781fb22a946768be90ab03e64672bbac6770f8556ee1d88043008e56eabb9c38706f60c72844d18521124202bb8c60b034d5dbe035806d2d71305e1588c16aec302d45c355e587320e7452c426baec209aa8cfd29b2bca0e4a690c0f3214509ae13582a5053e325a135cd21055e32aa133c26b04ce467abb6c26f23895dae32186370f855ab60d881b72d5924161ce8904ad5b194431f96acaed355441ce9288aecf4324117915c985b306c1578c2cac0717442e785cd1dbd1e4e18c87931bbf377cb015765a27242140b39114aec723dc30a576185620aa415b8c90aebf1aac3c4575d8102116a423c84707c95d6e14f94c6ab670044ad9572f878248fca214fd5875221ac4ba95451faa029cb97564f8f62593abacc5dd24595d462879570ae831e84ba0574387260cc414856898cf21f12782d6891e0a38eab44c7ad2ea11e6e1a3879aab530024b4451118012001c072510da22244740fa910c8f3704343cd82e8a77f17fc06d9742a307075cad493be92af460c3fa4225844a255a0c5c14303155d5e9f08086aeab07d48524265878e0992adec3cb2b795c5e0909716a6074c0c9d8575385aa0bca49ac60927b1074e49a948f2772074c44096c0aea31eac716574f802604d2118c231031d5d361cb82f2841b083405582368b570f6c0d2426da492))))) (q (q (q (ReplayFast.packedGroup 6 0x16fc3e685c3086616344434f158fde1e1c7f14cf18fb61e143e683270866000c2df85c3205e160ca208f391e2a3e5c2ae8cf1040643b63c38fda9e2b40143c28753064e40bc3ed94411e72000c78a81fb1f7e151431b90ec9e2b16fc21987cd0b86160c347896119e224dc3ee924d119e333c19e8fbe8fb73fc43ed83271fe91f6ea2c8785064e1f6c515c65b00061e1c3b78fcf258a3fe40ed8481303a3eda3edc65b0ea61a3c201800312c224e449b92dd26c20d5478a8f9527e63cbc016950f29a622247f7855b0ab2175424a8895123a183c3ed877b0ede18947fb8ff914561b2ca125459864e401e78e9006905f1fe41fd862b105d4f763f7903f27b9510604887ef20694fde79f877f1e554fce01d848126bd4fc60229458a7bb5a2481a50ed8fde033c81a503f8ff254ea193d44108fe0c9c3378003207e033c802903521da3e2c36a8ff0a1db1a3c02a843b119a4d843ea843ca07f19bc81f86971f6940fea20847f206d3ed63c086c0928b52d446647858ff23de2067c7fb0ff20c4c0674327a1da1e04363847f1e71033eb4a87c28007114400193fd019e0c9c1f998310f0a147c79b845520051e169fe8451064e0fcc00180cf3062147c80846c38d2a1b0a193c0cf27fa000c2288327035260c428f853f8b8a16dc3c243278b8a16dc193853f0f0b136c79d84d88a7f4ff400183273062033c28fc7f90c4e1e044144327864e033c022866f039e11441c7837f27e2408c7cf84c904ba18ac9ee4327819e11441bf85b70ff20e2c2e186c7064e5bc428f94630a7e153c9f983188a7f14fc811451f819e114436383271e7617142db878109b10c9e2e285b7064e4ecc26d877709c10c9e1c785c506fe16dc38784df0f0a0972067c32727fa000c228837f0716609480a9675035260dc81280cf0a7e150428f8318864f000c9fe827f064e25143138f38928b115c3139012869760e479984531e610c9e00193fd04fe11441bf838b06963ccc2298f39064e3cc21a5c00327fa09fc228837f0716116422b8fff20260c9eb3a81a9019e14fc2a081a707ee0c6213fcf3708ae4042067c0cf276501360d5832680071144026977d00050136026943f08a240fc80383f3069609fc4a2434ba87e0d2a4a2c5c50b6e3cb44a284de84ff40fca1f902f207e50fc02690070cf6114413f8fb527660e3c1bf825d1e431fe4790503f809a1fe42ba93b330564fdc3f798452d1240ac81f9034a7ef16fc20581b10b6e1ff42e283910cf61e649d987f9206e40b481fc0cf1e4318943c388288aeb1fec8028f1d0aea403a78ec7ef1fce5a2480646af8fde412a192c6cb0eaa1be211fd005304654f48044003a87e3cf43578f37047e0134798982b0b7e102c0d885b70ffa17141c8867b0f323d14bd78f2908a219fca1f8f3d064a250492686b70006541a11fc1b1009a3cc433d97af1e5206acc15869f1e8216fc20585b70ffa17141c887991e8a19fc22880491e6e3ed41928f3f12861b2c472878d1e8608fc79746198fde3d0a192d82b0d3e3d041f984a52766088433d943f1e7a0e3c1bf8fb504fe097479f983d2805013620587fd071e17143fd83910b7e0e142db838b0362100481f865b08b25bf4bd787990ca619fc34f93f7009a01cc0378069088a3c841ab829b1e3a3ca47a28f41064a09bc0d58daf1b5a078439b87db0c314fde81f845903625bf4bd7845127ee3ca43fd87fd0816194c34f8f410b7e16dc2e283910f323d1479b8f39070a0e2c9968f2106ae0c94c2c983d0d6e1e1c66b58599e823ca41c7838505263cac0fc985aadfb40fc22c845128625df479b54318cf219d431b865b08020c7ca18804d00e601d40348f211e523ce479f8f431e3a1a1ca858f410d9609bca0a94bb1e8950560d5878d064a18d4a0a81e0a07f50fc81f8f3d08a25df2a1fc1b10cde5bf281fc451071e0e14812902f297640fc9968f9930b225447e183252a1640eca1f8fdd052607dcc2dc269195150fe3c3943eaa171ff434f950b0ee71dcc3a35859a9760e141c592ff06ad234e7b188d31ef55ebe3fe87fb08165ebac2bc76f0e8d207e3fe87f9103e1c6412a84a51e3600c47f757d783521504beb5555a58e2222433c4570d0a01549b093832a1e17e42ab98551e2a3ff4aaa835510ce05b2c2ac7fb30a9610e34289610ea6610ac2ac6a50fc5014602280509f973efcb448fc929761fbc7e554bb8ff615d27e8c7fb29753dae229843a8aeb1a8c2ba87e29113196c22c94188203406c3f7901c819f01241c7837f111102b6343805309c606ac7e896891fc6615432d802d080224e496e8fef283210ec252851b1f0601141848135020220ec06780ad1ed64f447a756898ff61fe4b4458558ff2196435c8fdb0ea620a43128fd6b0a701bc07358518ff61fe480e87ef20365a261859688b09f0fec3f5550b8ffa0e3c1c2869f0e960a443a848899112542c12e434b8cf6613c7ae834b2049613e07a8fdcb09b067c0b0584b8ff260cc41498498c56408ab7ec7fd0ff6102cb7e583b894a4e6e020824927351dfe3bf983ab08f1ff42e283910b7e16dc8078fff08161e62c22c7f90fde3fc47fd853f2ed5610ec198ff0a9fb1fe4a9d8ff0804f009c32b94fcb08312ac9b1583f8a7e1f0ac1dc7fd0ff260eaa9fc7fd2a7d60f63fe87f90ea61d5479f983b8496207ac1cc45708b2) (ReplayFast.packedGroup 6 0x24436a8f7120563e242a984e92a6518660d586610806076c4669361106e1f443494579804e409c2ad90290d96092c330866f0a7e000c0079427044215e49d38f570956076c57b88d10e625a9a2bcc00f284e009c813855b20521b2c345824b0cc2100c001838f06fe16dc3fc85c304ba3fb436a94a51f12154c815852308762cdc4c889448ab71da43fe951289cb0a14350875087f31ff43fc97388497009c801423f8ffa1fe433a824b0e41059601d891a80a3009c80181650cde08fc02880270a7e000c0d883f9087b5a247f643f9822a1ff43fd85b70ff2170c2a9902b0d1a148c2728d0f14521bac32986bb1a19059611f8051022a009c29f80030b6e1fe42e181650cf2154c81286852056148c6878cf90dd625ba0b2c027204a1a1411f8661004e14fc20180030ffa1fec3fc81b102ca4e9c1fc8f570eaa12ac0ed902919fe288c51088cd0dba194c41b869d0f9e40b20b2c685047e014401380030ff61fe47eb875b02c90fe633086850d7224e496e81db1ead08fe02880270a7e000c3fe87fb0ff2409c33a87190ea61dd4812868502cb25bc28d85230f8640aa02ac3fd1055014611f802700a2409436a8fec80a308fc18980270b8616dc028854b0a3614fc0018055204e10f47eb83f91eae05942bc43f9895633ac2ca87eb07f23fb221ec51b00aa409c34283132056198c02280030eb61ae449c92dd2832076c21e8f3680ab000c33a805527e23cdcaaa984280a308fc18980270a7e10cc00187f92056014430c8f570ab6122c32c455b862640ac3fc87850ab6409a3c2c66f064f1ff43fc83268c330c4c013902b0cc614fc00187fd071e1fec1c287f903623cec81385791fae1864337868d0f0a28d4329869b0d2a3ef4149902904d232ea3c2c7fd0ff6612c35d86530f5628a2346c7f90cb333bc32ac7ab19ed186621984030ff2409424586850eb633bc50e8cf719d61ae43d386e3248915e6013853f0866000c3fc93a7049219bc2458cf719d61bd464c405180a208fa0b2c24902c9156e25584e599fe1eac67c4051808a01440138fec887b3d5c04380112851076e018984080ab0c4c8158663008a1ff43fc86752a5e1c647eb8775204a01543b2902880ab000c0ed80551f790c9e3ba8718847f009c7c441359e7e080c7ef405580ce4d1a013c055004e3fc2067c4e51129009e0138481019e04d402a83270006189432c868508661fe441487530f0e1dec3b792c50d7224e449b92dd249a3f9c7e78f2f1fee3dac346802d30224d8c28e8866804f1fe40018403004e033c09a86850c4a08fc02a8327105228ac7f3423f8cb2287467b8cf30ba217d4306891d123e49244ba881b102e0d9440387550d961ae4b068938826b0c9c02a8ff4819f01541938ff5019e196c32b823e819f015421e893925ba033c7fd80551fce0c4c33c80030ff61fe43e1851b279a22240198134887b10f4067d0350cf2033a21ec68500aa000c7fd855b062619e43428055004e000c3fd87f91ffa3f9c7c280330f86146c9e688cd26c218642bc98551f2a155c02f843c8c331a142198003070a0e2cc168fb7087a07ec2ab8f2f0fce4fcc1a6455b8d721d4c81f405580aa1894c2741e18ff61a9419f87e4826b4f5478f4055804e0c9c21980030ff616fc2e1902f200a40dc3429689206a015409a8f8b27e218dc3f193930fc904d621987fb0b8616fc4998fbf00c210ec466924d26c221743498557127e1f9c81983210e7e078202ad689206a4014817800300aa04d42ad8f8b0c323ce209ac7fb0b7e170c09a89331f7d186600185b70ff2170c18983091102152c81a85d503f6080c7df8fdb058650122eaccf719de1ecc65f455ba00a000c2db85c30076024499a854b206a3efc09a8f8b281e0c24ba741358ea604d202ac753200a40bc00185b70b86123404893350a9640d47df80551f1604d6291896f03f243b202ac03b00a30c24b188134804f0c9c21987db00a2009c81794410919009e02887db064e5a2424080270c323cf2013c7850fb65164b44868f064e000c01393f10612195402a8f150ab624e202ad3f10caa0c2400180551f320d5446c855ba5ba506428d813280ab5a2481e93f10c6e0c2444085451f2e3f0c466836306be493416383211fba07dc46740278f0a1f6c02894592d1213e43478327000616dc2e18553004e40f47c6843b119a4d84a82950e804f00b402a96890d1e000c32d8f15127224dc96e936128324d8c1aa950f12d6175424a855b0ab2009c6788f6b1e22225442f816c99e33c5c7c98895024e2474443c60f00563322013c00303f6080c443843b1f3a3f247f18545067a01c4350877f0c6e079c82580272085221e10181fb00063dfc7c08f830a8a0cf403886a10efe18dc0f38f911f1e009e9d3828300b6009c7a340518fb61e141938cf1200e5a243478003110e4fcc028865b28c6146c3f78f431e2a24dc9b094649e2b1d4c00186b904063c52a32c68f2a1e155ca32546380a21d4c44393f32d12000c2db85c3296a4fc42a994630c3152d632d80030c6e19d42a287ef1e86410c7e49419258e5402028c327110e4fccb44868f0806000c2db85c3207a3cf4331878d1f2e233402894630aa64fc431b86750a8a40e47e181ab106e1b2c3b7903aa8c701fc67740518a36148c0288f8c9f2f198c001843b28323e3428d8050910f)) (q (ReplayFast.packedGroup 6 0xb47a6983b1fdd09be32b8fc904de098c271426fa01a3dec0ed806f278e3d8a0f0c2630d021d543658fd125ba195c0f0878d284a1e1c51841e1a01e3df40ed806f278e3d92056c0031e5602447d981fb01590406018800302023cac04895011f650406205803100061ff42e283910b7e16dc0d882bf04de1e64a5d81e11f7e54040808574857f1e1c9ee426f9e4240da11fc1cb00621d5432b802700063ffc7e98f331fd208fc96e89392a023eec0f09850847f000c0ed8f53049252949dc901b061210ec7c341cd894a092406341cb804e059402d84812025016e01d872500060e3c2df8385303a50340458fbb1eda0a6c032826f1b8a067406c8c3880b3014402c816500a2016434080310eaa195c001805b1e62080c35c8937249a072c7dc80911fcd072e13484e2812316fc2e186a712a201d4836833f26124bc4234858680b7014402c80310cae000c48c805b01223c6ca528f43039a4b7449c82cb03961fbc0f08f44839b000c21d8f1f27e2040679c84692861024600186571232102c14e86db0716170c0d8802d04060b2c49c92dd30223fbc28d84a501220104a5280f302023dec037809927a2234c9754101800600b47f784a5087604047c5862708d213ea080c0030ff20c242ea846927a23dd2048c003071e0dfc12e81cd1ec610ec7a483091101016e02d8003053a1aac96282cb1276229449b894912724b7402880590d0200c43aa86cb0cae0e3c1c285b70ff2170c209981112de040478f8741062608fc04884690a9508fe6878cef1a1a1bd427c967d057d016e001829d0d564b1416589371292014402c868100621d54365838f070a016c0808741012211a479c410184c609a49fa8f2880b7000c02880310eaa0b2c49c92dd005a3fbc02c80f30952129c252893708021a043658657004e040402d862b09fd040614e838f070a33b4048c7250e7e4bfc1498cac80b71fe427c80910bfe13b402d88451a32248c3094091929228943a08d05106e098c13485f50c26141c9fa891f1e26213202dc5ff09da23c4422897512464cdc443405980621c9432b802700063ffc48c8f5300b60b2c49c893725ba016479998111fd2146c00194a5203610ec7c383090265016601380310cae000c02c980f20250166031806700b1016e01380310006195c7ff89191ea607e41018fbb276a3cca018c02700b63ffc80b877f1fa60c9c80a843d1e6600c40fc8fe91f764cd4048810080633cec7a98031064e40543bf8fd307f2406400182cb12724b7411f43f9887a3ccc79d8f530efe3f4c3fc876707f203c47b6977909e620a221ecf3b1ea61dfc07a8fd2864f1dfc7e98f3b1ea61ddcb5080f51e65016ea1f805b20723cec3bf8f5d1fba03d4192c1651e79016e3fe805b04971a7cc2b4135a5fe542a02dc05b0efe3c84818405b8362016c12597af0cea4bfc23681348497072c7d981fb02ca4fda0e5c1f904063ca40b2c46d2ef9016e192816503963f7c12592c700b5072e0e590411e7614b47b080f51e81072e00182cb12724b7402d81cb005a00c479f94751ebd072e02d865b00064f3419381cf039619e4821843b1f1e0c247fb4327800601148188f8f08d2048c5b8405b8006528402d80251fe50c9601381b1201219d478e984682cb102c00187fd0b8a0e442df85b7036205941259827059619d4bd7879930524134b4486ae8497102c00187fd0b8a0e442df85b703623f847ef86810cea25843cc87531fca4f74a7e4165800624e496e81651fbe3cec7a78031047f3fbc252877b07f1059649b924d08161ff42e283910b7e16dc0d88165208219d4bd787991f8e41349e28f9b265a40ca0b2c93925ba196c001875902ca33d4234846d206219d41fc881f094a00b49b1416592724b7432d840b00061ff41c785c50ff60e441bf85bf0b6e1fe40d881650d461e64a3e8679038a097482194751e7e5064818851b08d217520b2c937249a0594205838f0ff60dfc2df83850b8606c49fa86a712a201d4bd7947d038e4bfc978825d270e11a40a9858682cb0e3c1bf877b04ba3f14a3a826909c63cfa028c027202250fc812843d00a1016e3fe87f92f59014681587ef205a52ec8114027804e14fc028824b064e4094192902b047e05942ad8f5700824ee40e78fed06123e247b588cd26c2016c7eb820303f2139479b405b80064e6c7b8805b20521dc495c455b804e14fc028824b064e4094192902b047e059481386850806000c2ad888106123fb22adc65b03b64c5c255902b0b6e1fe42e18f890aa6148c6b88af91dbe1b943d188fc847f08fc2ad41658442092c0138327204a196c001902702ca40a436587550af23d5c25592d903b515e60138327204a014402082491fae080c0fc8f37116e3ef20b2c0270a7e01441258327204a0c9481581651eae09242adcfd7040607e479b8fed09cb3ef499a937482cb009c193902500a21ff41c7837f0b7e0e14053825d09ca3ef40fd8f371fda00ec0b2943d033a4f3a192c65b00061ff433c85791fae08fc9d390271eae12ac0ed88d1128618641108325205213947de81fb0ab518660e68fec8af3080c2adcf3701223fb2193c0270a7e19bc193866f0496014401380030ffa0e3c3fd83850b6e170c0d890270ab640a434586cb0af2194c34b869b205a3ef430c8f572ba209247eb829304d207dc79b8fed02ca) (q (ReplayFast.packedGroup 6 0x44ec08a840908961e84b6080af08a2005c0078083011602bc22886450c7a1b1435b859f2155139615e83e4895b02bc22884fa8907005c0078088883706b40d7837486130c241fcc2a30c290c9e161942a86170aac99241cd8bbe12b4a7f40af839a02bc193841a86135c5420a40af8c52188c007801d06160c2406180af09060fe443b84e50a7e61242b7927d0c0e2bdc4ff857581b254922b7c62b204114fe05784ab2cca53fa241c00f003a0c2c18480c3064e2bec24180b509f23d547ab861d24f91396206840f1eb2186c86c4483ada22cc2193c30b090616541934483839a11f6b7b841487ff0eac192c2dd06b24f6a0e6c61508fa0c94057830b0812247c491886b12ea0fe44ac913b2a8a112ca7f8115014e07343d086630db62334b6084dd09ea2cc436e8b312b0a2c3c4c883ff0f4614fc41b8ac10e5a1ab415e875e88fb02bc30a891f08eb21ac4ba9545095653fa192c615015e0c2c204891f124221ac4ba83f910c644ecaa294ff15f600cc0e68325119a164457f913b022e55144c783ff0152001403d814702dd11a605a904885475f6448f40af88fa11d427280a709060c2c3ff863d081a193c20480b5015e2bdc9ab87c308d22c3a057c47d08ea120c05380b5081610248f9830b0752177c1ff85f30c26247c494886b12ea232489d844b29fe483c960802f0cbe1e8c36d84dd131e2bec54183250b222bfc08b843708720a8c51f80af0dca51fa151c40909ba40048018a23239e0fec1b08ab528720f941518a668ab70fecbe94483890611f423a84e589c65512241c0a708fa139405a80b3090513963ff877b1051120e23e847506161ffc24184e50bce13d4419853f8c2a0ea448f892312ea25649078a4716622c3c0ed8a6d14521cd4293c2ad2519139623e847509060c2c3ff84090bda185448f83250902288c03f91752119120e206840909c2120c08a913b09c721ac266c91f0c29120e24184a9aec625f2241c3a90812103c225920f0f42154c57d447d8c5610248019001066d11d623a85df0ffe18f43278409082a00acb8a92c10f8a2cac4be855110e2045489d44758ffe18f43278629082a00ac3d687c50042003c2048121025e449a234c7ab23f90c262798308887b21b448185268837596459543098bc60c2220ac02b15250cde30e862324f90c9643589752b2a44ea185c33715ce185419283a90812247c43589752276112c08a87a10aa20c2a209d2b729fd0fe643589752276148c22543278812103c2f083270722153219bc33715aa178c315830887231e8408a9616866f0c941d4954b10e625fc22587a1064e483c56f43278812103cc05432587520c9456a83272a9621ac48f955d0c522b9a193c32515aa0c9c1d485df15c60cdc57386112b22247a193c39115c60cdc19343918bf22b6a19bc58f2cb22b7a192c325066e189c19343378612178c193cae70be62b6a192c3250bbe102418485e315ce5ba43084325864a189457343258752102430a9805123e1e84435897522765514a7f8115014e1b6cb60830ba2be2b7a184c40d0812538426d82cb8db60afe053962a84df148c20d4269806e574a125d1c90aba44e2124c337283508fe093812116ed0786662812316d507761d386ed0ba2201a0edc2c13025073633081da83971534a25854e835707fc8d3416583fe479209ac1351a2e1ac467941358d661adc76741018d46245a048c049000654a431040038122408c0808091000659d41858ff08203000c9d98091020219ec9f885b70b86153cc10856f0992131c1c7837f099a0972080c0911fe102b63c38f788123000cb3a837f0716015404884752fad024602a8fec80b710fc2c1405987524a24a7f40558c52613a029c60b1051014623e808e80631fe402a402d8ff220a2013c069268d000e0138051005a000c0188325202900c6337943f1e66120c361805b2031000e01680510062009c00180531ffe405420086610cde02b436a96891f0e406c21d88cd1f6a19fc34a86970d36406480e8fbb0d961e340d5883680a700b4a1f8ff500a601443c3882e80a750fc0168ff500a200b402c943f1fba014c81d8003071e0e140488fc3052609a46568469205d0166a1f8fdd00f24b140fb80911f85014e02c8050805b0144013802d00a63ffc80580598ede54fa029c02d00a2014c3fe805902ca092c7a04059804e3ccc9ea901280a700b4028802700a6406402c9012815b009c7f440598ede40fa029c02d00a200c432b800300b25a24029904b015a1d4c41740ad8ff202b47e381fb2a0224e481992dd08d21954c0840ad92a20cfc3f7904c80a71ff434f87510e8e02b413187530122014c10197c080a7000c7e5805303b90166016805100b211a409a8ff8815b1ff434f877280b300b402887fd049640ca016c05100b202b47e7805100b202b411f81cb00623cbc08092dd0062195c0018fe7005a076c7f781cd1ea104063aa8003127254047db92ff08d23fc2056c23f039600c43aa86570006040449c893725ba49340569689012207847988f4303b610ec78d82491e3d0786b4492dd0062195c00181e1082a3ee47e481db08763d347c082498492606a0f0c0310e4a4b7415f96890d02195c001826f059606ac0fd805309c6077c19081e085973ee47b381db00de4f1c7a642bf8cae000c1c7838504c60a6c2718fb903b6) (ReplayFast.packedGroup 6 0x192c19b84150116103c4cf89e1056a0314b67840d081213fc4e285eb09c21b6cc01440f866e10542e98621123e21ac48e9249018a15bca5f94ed1472174c4438a43148e511c2078365022a060a062c337082a5b3c2fa847d133e27a42e883a70c26247c4ba80c5291a201436d89bf14465f7248cc365288d221e8af8365074a295ca238a42905f0d64a274755879a556a390c5d12fd9197603f82af0cb91b561fe86bf87f646aa325c337082a174c2e8840d08125b3c417899f13d2278496682b50db628a439889c48adf295ca5f89e08907443c44381ff03e2465223ec5d308ea532c499440b8ba626944f083c9132d03164358975018a24cc4f4408da15a2aa2045c08d01160cdc20a840d08125b3c26d84dd26ae102c2e585eb0db617d436a8611123e21ac4ba80c508fa27a2046c08b011a102c0538483147a15bc310c3370c2a10522b7c92310aa536450f448389060234322863d0d7e2512241c08b011a102c00b81368817103420484db13221372062c80729fe0e9c4cf408d811a022c0078409003a030426e84830eea2512046c8230c41022e2b7840b002e003c204808d0c9648248fd808b214e1154062464b8e42192c31e95088e43192c31e87550e42208c38e4755811a15bc2058409241247ec90d8453018b2b5451e800f003a031486e408d8ade2464046882315061d52046c9190ade005c007808d154524662b786450c7a1b123aaca3d15aa1bbc575456f8c7a003c2b781cf005115be5638919015e2b6c2b7921d0eaa295c3988a428eab003c00e822f018a436a2b7cadb123202bc2b7875507fa47023aac2290eb6295a2b7cadb08161024563848b12321d5452b822f04520ff486391b7279615bc87b4adb8c9618f448c871d07f6477a563c63d123219143604a178bea533248cc337082a1144057864b0c7a102c0078409003a208c39080c5158e122c0e78029142e1e0c56d90a92106414c84d90a70cc3198448c4adb83fa0fec8d34ac7801e005c0434ac18512092250bc5f5142d2af624a8ab587961cfc06d922a95472b5451e86f515e12a76001802904523f5a506c38f14192a4e01497c32fc129fe0fe81f103fe41f2536c00304ad27e68a8915903ee41aa443d18503ea46aa396c3c1233502be0578685866e1052057c0af0d0a1cb42e78a9315691cb634280af0e4a17d4bdf933b0c2627e455a8a7f123a29b426292e501964ec455e40af8bea1a1486687250ee21d9441188872676184c1b283cb123e25d44b088870c16003c00e80c325961cb40578807137e1bd44cf4a938e4a17d41e0881d2ec6262a4fcd7bf2d0e27e2541c48312890236046894494ff0f041e38a9c94db1c9448e891f24924b9440e881706e20f0455a8ac7157a1254aa484ea94cf17d440b4a5f878e4cea52dc4e329d928fe15790b291a70abc0dd90b88e5b221c58489e914b617d44694685a19a1cb43b786848e5b1c9420684090bea28fc52f85d32676184c1b2891f10d606140c180a709b6179c3964a5f947e17d4392840d081227a42e8933b0c260d9448f8975100a201c36d80972fb928fe3b790cc945f207491e88969323192c31e89910e39234e469860c94471034204980c942f285c511934f146928ae4ce8475146928a6c008614944b0ad43ae4a21af0a247a50ec7d715452836001825893ff048cb5b434b869660924ecc3a5045606124e6c003071e0dfc160825893770b0430c49918bd61c6a4c7c3bf073649ca4b7c39d269925ae1cb966692c3269423a8a7e928b102c204894523f2114c4a4c45721352516205840923e60c24903493ba2be048c4454937828a5dea499d4d114b5234ebc1891e91a3183c96a915e919f271423a8b24835706ac8ee48a5934a53b452f48898e4a13ba443c5d10b9e2c22433c5f30bee281242ec149303120ce090816c905f174c2e789be903f1764b9846858bd61a12294d6d9289214a23edc17110c6230c1f047cf8f9e474c84a441593b210540d3464f8d6647aa2eac70d2af1105620a85d50c96191431e8021001e193c51783fb08ea2d2c4118b410d821acc097911c882b0bac20a45d5822a17523d3c96d0fed1d9e1e087a68bab27643b381210baa2a4a3e8c39d2bfd175620785d48eef0eac3bb431987660c623e7d08f08ae11648e6440f8812103c3df85e90aa51e9e1cb8799ae1e5c420ebc1d7232d1e168b0915703ee41ca3bfd28503051dde16e835906311dce16e8359079e0d323b3c12316551cb623a8123166d1b5659b847513991b0e1e095568d5f4ec497288688d5b247c4ba93368d1b048cc034685881a1024a5e46798736490232cc2c12595195630285828c432bc423a89ba8497092c8dc461b8c0a161230cc3d126e5175623a8b4a8af3439c2ae90b68adf13a458f453f844e439223ec123081a10248af8181074a029c96b8a5a88eb02bc19bc629309215bc19b430988b22832057c0af08a2005c007808d061202bc23a84510c8a18f420584092136427c229847c88eb0c2429f84cd015e1024435897508ea5514a7f80a70db613740428a228a7f02bc0428a2e88eb02bc22886450c7a102c204847523e6115c23ec6c523f10c26184847c8827104c89d44adafaa53da184c309081212b430a891f10d625d489d9545089653fc08a80a70f421b6cb608a29095a185448f886b2a8a029c4ba94ff0db6)))) (q (q (ReplayFast.packedGroup 6 0x15d443a83e69553531407e4aa38be2524a550c51702a2161a54ec3c11533510c91e80ae952b17dc0c84a87873a516a541c39b01665884bf34a7b842a0a4494b863d04ad11762ae845c8eff0e6c3bf80ae94d70f04530c3970bbe053252bc86b12ea44ec9388804948f0e6ca4a915e8a531764094852884a7091412983928a5b4ecc29684dc94870ac4ae294be947b0484ae2817e947301bc2244a358d9a1a7c09b43418c0a0d02218c0432b6a10c433b8570813b1b3c04e84a2801f003cbd44a2b801e5e52514c00f2c5d288e007919e943f003c97c4a1d801e57ba502c00f2bc5271600795f0937f003c9c3499d801e540a4c8c00f2a190cbe007832e928b003ca3e48a5801e55a23f5c00f29d1194e00794f48c4b003ca6e4541801e4e221a8c00f26f508060079352826f003c3294023801e008a049d3090c82128a02ac03b03a100c602a8fed138a01540188201026e1fac28f809306a113862e885f52aae18441b2979e86a33f9c22c808f1e5d04de02a82010062147c4e2835100aa0804018851f0ff233dc1c2838b0ba204dc3e6834f29b6333a09bc055040200c428f85f50ff233dc2e88611123a492409b838f070a5fc440b9707195904de02a82010062147c3fc8cf7026e0a742708cf3066e0ff466d44e18c52271209bc055040200c428f80030ff233dc4e2838f06fe04dc12b8c99119e0e9c36d834b06a318a4679434b8ba217d47d54137826e015410080310a3e000c3fc8cf7138a18a413f8cf316e23f542e880c484ff00fc9d64137840200c402a80030196147c4e2838f0ff60dfc1c287f907160c5465f89bf0f8a60cc33882591932233c05381370c4a1dbc67982932eb632b209bc055040200c4001851f07160dfc18a8cbf137e1fe43fd87c50ce20e3c12c8945193100c61a5803104021aac02a808f140a09fc09b92c5032622921a5c03104021aac02a808f140a09fcb0286a1026e4b1465685c50b7e16dc2e18fcf19da1cfc7a080f31eed09fe01882010d56015404792c5026e28142df838507160d44036819d114904de10092ff0ff204dc04780ad04fd04de10089c50b8a16dc1a5806730662644312877b026e022401e84e109f50d2e02a820125fe1aac962827f0696024e04989c50c4a0154001837f0ff20e2cc19899d0ef60c5c2a089bf199a324c66488cf0bea13249a78cc0940b015410089c525fe1aac001837f07161facc19808f258a281413f834b0c4a1dec4ce8093062e28744df85418a82167a50ecc93119e13240634a05801e015410089c50fd61aac001808f258a06cc3fe87fb06fe1fe41c58cf70c5233cc2e885f529b61844667891f03ca25d432992c1197e5e342cf499180ce4bfc35593ff13211fae31483fd0fd527c601e842a86a34c641a881e693d3492493d49c580aa3fc2018c05500621e1c7f6451f80063e940fa8fb68403080402a89c50a3e3fb24f0cf2f000607f47d249c58d8e1e0481149bf80063e947fd82ed1f0926b633489ac919f000c4678fa31e9e08bc7ef49b38d365a424d6c7750e3508067fa8055840201524d2c5f32ad9267e00181ff03f23e82100c3fb0c561faa0fdc00303f608047d0499d8ff61fe433b983e932f01a4a174991b05e40924b7c5df233525860ff81f11f85251654e9026919f000c4a288cf1f5d251611482271ebd024e001838f06fe095c0498a0c9267000c1c785c506fe16dc3fc84db2a31233e1158f4a914b307465680dd19d9015602a9022910f07c40fe8f2890cf000c7d98fa303e63caa417c82f0e7e1cc46f3482f9bae1ccc77a468587f620aa325c50f0b1e152a0c3c123030102e61d480b9030d19161c3837b062908fe02493b328564f5a0f0c23f03c118f600786752a1915be00795032a39105600593c0881f484c86c84ab23ed037693d924b01b910361cd966688171f54a3c40cf8bf614142e6860d123a4924483881b102e157c1b880ce801f003c34244098c1620c219bc3c10bea17444b742618ba6557c9a580ae801f182c00781a6818b247caaf40af87365c42046d3151239022e15683cb26ed008615d95c0801f0cdc0d18179066e1054204800f011600843fc80af011a27842b785d32fe2536c53d9439155102be19b84150bea022c4e285d32ad65fc4a6d8a8714d650e4550408d866e10542fa861526824a82010c337081220a2007c0af001e0cdc20a840910ce102c206401d879e20ba007c337082a02bc00784090f9a0f4c0bc863d002e287406286090ff249f42e5840f0c2a247492486210119005e1ac9326801f008400b800f003a098231ec337082a15bc30a891d123e492443588a50c4317d4a35456f866e105420489e114b62a52057c7cd0812022c19b8415015e191400b83d1058212dc10a84750ade508c31089e10326296c4178a948c43032c19b841501160eb4322863d002e003ca118193105e074412c8257014e4e44a638717057628aa2b7c337034511f61e5981688eb0f4416086c8881f536c5304409866e10540458017001e208ca8a8409018a17d4308891d123e49244ba88cf24f62584043847513d228d452d807f081e2a6223ac08b08ea4b044ce89ad00fe103e1ac8f2f28711036309891d249e492404580af002e007407284b7081a2814ade8a6a881b15d493d89f088130cdcbf48414818b5fa4a6d89b308ea2ab2045c0c51046) (q (ReplayFast.packedGroup 6 0x150c2a480310c7e19443fc87c50b8a1934006801b0182279446780b30e365e447b184f526ae2be22a4c1b10a8618fc3288a370ff21f142a48fb11fc606cca7c8fc8933f1f5c5554543946e0dfc3fc81b703620fec18b83152d5a150c7f84961836606c44b08fdd1f4607d47d94961836606c44cf89611f5928de1fa8a3695f706cc0d890c1209e07cc85c4a37836a06dc51b839295f329ec54b87b1166529ee3d687ab151128160fc90708f0b1e14502918d03e6422a53bc7ad13c9089e8b491ad044e434a52fc9f914ab42040f99184946f003400a801b0182547251ac1b5036e0eb453b4a218e2e0ed4bd84a1587a60ebc94d4a0583fa07c483f49bf875a00340da81b100360b1ca9b97b0932304844e447ed85620af452a478bab4a2c8238cc189034117561e085d5266d1b36091812713511ad615c92408ce744cc8b7461994220f6453e414d874205322eac97f11925fda2dcc2c30ba9152651b87ad14b114ce27b84dc86a357ec1f2432f87aa0a6a10fc699085d0716b0797d120ba03d485740839fd60cbc1e89619042a0eac94d95bf24ce50e42a480a70106087c9239379038a01044df8725114a0d4405e828d144616e430c85f50a6619cc2e88c0101d62d92339ca5f2ab22d5230cc5d30bea1862320c365144116e61e8821527c21c9450e82910d4201c40ce85ef0c121fb429985b90ba61866309891f10d606141b2933a8b7316e4309892310aa297c5b6807f057603fa2dcc5d12f26303c8328bce8a6714cc2e985d1182914ce309891f10d64cec1b283c7030a2f321a8c215065e50e42a483d1043e491c0208350843f020c305854907a20cbc10a83ab2b7e087cb0c82550636202c33884d90b7226fc05f87c30c321deca08809d033614cc8ed4619843e152412a831b1016014c04145b984aa0c6c338880b2536586436687652a461ad226cc29713220a42041c549043e020c26c82552c8913661e880830a920cbca1c9267042a491c9bc8041051a0d42041ca15042a186492381c50f161864041802b0a920854923804107a20cbca1c83ab0c5218ac1a880bd14464f842dc848e86a34e440edcaf12741020e10a8619248e152419783d12c3201044df872507562854a1c835107e606a405e8a2327c200ac0cf86290106076c6478c29057646a20edd4a7249615d479a8e6881070cbca1c83d1042a0eacadf85492c32491c02089bf2566499c9bc821f24aa18a439280a705aa067c0418a35294e262c43e85751e6a2f1a041c16104f2076caa2898510e625fc225808318b2321c8328c268107020c48a92a286a30f441d582152b7e0cbca1c85490c32491c0e29619008226fc015821507a2067c31186290c56136414893a106a2185c57844d9811e0a3c3a584d88c3315241e88215075656fc197929b043e586412a831b0ce2190405e80bf09aa133c3828a23137e28149f085b913221a5424586190906287401586730c525e02320c21f0a92095418d8671142a0f4419792670e32190436697bc946b2d7c9cc8b54942b209c01546b5943a068a31ec7171051020e6338c2101061ad415d90868a930f441d5821504ae15240e1832f28724e8494d863d2c32287457d499d81fa5314309463d865e0f441d5929b042a095c0e19619287215249d08a1d1fb2476a2a4c3ab042a095c0e183d1065e50ac33a95bf253658649f085b9133a29ec366863d143a281434a90891fb22bec2478548933b12dc03684748f17546c9b5847489b3422450a421f842a0cbc1d583d1043e57e453b421f87a2085410f924707560cbc17e839302f23f6426c45b980de01d414844d9842a087c92383ab07a20cbc17e8393133a16e451a85c709b21e2c8104a3587a2085410f924707560cbc17e839302fa489a339ca351839087e01f832f07a2586410a89bf07561b347f595bf043e135433993d115f1087e1e8832f042a00fcb0c89bf0eca087c31595ae843f087c1e88215007e0cbcb0c89bf0eca4ae236acaff0daa4e7c8ac4affa8ba459c101906a946b33dc13c8b70843f0f441978feb042a0eacadf929b007e58644df82550d9a28141a88a350d2a18642418a1d043e503450a8afb8c52068a50ac3d10a935a04bc08c1c865f0eac1c587f90ff6000c18b832f141a19c43e183ab0716000c18a83d1071e0cbc12b9359062e283433881150f4200c43fe87fb0ff2150c2a4812b137e2bdc1a88829033e18ac50a8afb2c2e5a045084afbad02264a50ac137146a1a54243432f865e18ac7f6432f87560e2c0018315062e1ff41c785c50ff616dc3fc83d1142a09fc063829705220d44197867709b21dbc4144a158ff220a41d5838b00060c5408a83170ff61fe450a8039025a1f0cbd18671258a2bfa50ac3ab0716000c18a8115062e1fec3fc8a15002604ac3e197a30ce2233c3fc8087258a2bea50ac3d1071e2c240d18b0f0eca233c50a4b0f852e526c50e4b0987560e2c0018315062e1f040984aff919e2bee6528c9d28ee2d9a50ac0030ffa1fec1a888a50ed2120c50a4af986a20a4257bc003071e283412b8765137d2bc6008800701852bae921913a95cf517c0c74ae38bc2107497485950b82153256fc5dd016a466a56dc5d7109906461df82a92b6e0642357c6af2a952b562fc843509e12b1e10e9450955b125442a88eb108a03e425784ed00f21044219848c90eb) (ReplayFast.packedGroup 6 0x8c10d8541285a07aa550c2e329552a5e33d93f0951f176c24a85ae94f70b0c94b4a7989e6025a539c00b000e058a21dc19b03450d561aa93eb08750c4618894ec94cb096cb3a84dc835706ac0144a4fa236059c8494a4b87aa0e1c17284d893cb0a744f245498bce1522129c00304a5061e2ec81868173177405c440b8bea102a40fc129103d09be0bc9676806700cc137434387020d0a522c9e11f9d290601c943c8683163c1a04a358c122a8200bc3cf002d192e2f0864a8f7717ac3dd4a218cd64eaa326c3830c990276261809c80ab19bc02a4a0d86fe283250ac1b32f5d277638295989393000c7d049c580063c924dfc0031f5926860018fa2933f0f54ba143c38786460a136c3c304d90e3635296b4832f0e340cb4389871241ea4c9c003184923e61d39580914719a4aa946df80065682326c38f138906960c4860b034a5e4c2e9882316fa03ac5ba45b985ca1b7a22bc3bd0b42169427788a311f20da492e4305933e06d40db8457060a3fac2dc83ef142116e62dc8a7d137e0ab45a645b9853a06d40d883ad04ae029cbd886db2c5626844df82ad13b90c1622b899f036a06c414e85b92f62096c92383b5014e0c144c98ad10c9a26d24c9c305014e0aa44c98a7d0c9b177caa2887312fe4b022dcc457133e16e432682a9139229e2508c7f92e79193636d870d0e1e19341548a6493a302d4b15464d87820aa453e839d0bb653c22dcc45714c60a9450c44578b72267c0da81b1053a193422b89d115a22844439897f29fe1b6c92396f7150128462ef81b50362551491680a725022a024e8c1b308ea26fcb9144578ff2274422b464d933e193432381b3142211d44df8746942326d42dcc5b9133d115e0d884568b730f6c0d88a1108af0ed42dc845694230f6c12f81a6933f0a742a1899e8c7f191c31f86c093cb06cc0d881f193f207c40fe907693ab28d42a149d187a228d24e4c2bd055a298a38dca4f162e4f9c539401f803e1c6a4e0c5d902521dfa00fc01f06fa068a4d4c3c115bd267ebcb82b7055e28ea38dc01f034d1b361d98c8a88af003400d829d08ae1c6c51080c283330f541ab401f8c56209441087f9001a06d40db801b034205e4b91801f0182030c1da8a2107260a741dc83d907ae0664366899f16362ae45348a9f07360f8c91e9068933f267c1cd83e3117e49244f2499f959a4e8c531401f90425c8c314862b104a007c5668ab90e62485200fc82108ae2094366839b07820f8c45f92492e4606840d981b5036e007c2ff90fb13ca206c1ec829b0f9a1f5c0c98357154d007e4108457104a1b341cd83c107c622fc9249443118221ac315899f034205e4314861d0bca1fe45798b132b622c2c28785c9003e2c7c56b401f801a007c571841d025e1efc2da499f816a233cb918ab9159a1cc486f48cfab8a5902366c9b513ba27043a790fa8ca30e6c51e432f836606d41974457836a06c414e84570e360ed412b4457836a06c41d782570a850df60bc87f914290d3e12f8b46860b0c14540431190d6247caae430584be2a3ca2a8a9684bf18a44c9830504be0c440d889d0862b0f5c62b431184be27244c9863f001a007c3288a7a84bf0c144e48993036e06c41e0837d06220c5408a834f073606d40d883e1118221ac525817f014e097c12b870f053a2c849208b4c869f0f041cd8a5913520f82188c99313920c141be83c1073606cc0db83770762296418883e1155622fcb5c834f249205643e6954f14210df631f800d003e19443e2812f152e49540908af922410c461bf837d13920f04182860513260e6c32380152cce55bc52388c3160a2ccc43185e30a1e1724188930915da4fa42c181390f9a233c0b7845723ad0c164e489930c7e003400f86510d9a258c4c989c914820f040578a47118221ac18287cd133e2ccc183c15912690c164ea958907620c14183925514892cc62ff9478946f1e8451b4a7b8f8a04bc92a8a7a964b0f6c4154a4193262cc4520830713aa02bc45f924928f217fc5904a419392264c5209255022a0f04057877f117e16849174a419662264c006801f02622a6459288bf24920f04a3c85a10bfe2a0c5204b319392264c31f800d003e1944366c7c5025e495453d86cd16662cae2ec877e964b02bc4c94afb8bb22a0a53dca7b0d9a585a54cc1b703624f4a545c0b315f5292eb208b0493cb43ec93d8a7893a30f041cd85df13a127561e0839b036e06c42ef81bf2bbe1dfa4e8c1bf272a1dfa4e4c9930782272454c8b3c93930f041cd81b70362177c54e81bf0efe1e843d6811515160c741d88a43149526be2ef8a42932727941ce83c113261e644e84993878227544f2839d0c0a27242c7850f07c222fc9249571132626bc0ac89350f9a206c2ff89c0935f27941ce83c107c222fc92489af240627024e4c3c113910c46006801f083a59742da8311025d2c7e006801508a2020404490a293ab2794a2a89d4961307d47944affa5a65fd2544d751117d06fe0df83e094ef1f643f94a37822a49524e4c9c92ed227924d4c0b32e112646059817e8d9b1b344c88a8887cf17441f3496d8bfe4a52467c3e112da1fd23f6cf03015d1c6e3f68acd056a28ea2a1c3ef0a85152627a95a68a872bfc51b85430a9218fc32887f90f8a1934006801b0062030446786db0e365e447b784f5135229dc8154aff946e))) (q (ReplayFast.packedGroup 6 0x29f452a8ab294fb177c203840502e6225443484a50752177caa28183014e04540918a8094c717fc20184050e6213aa0e6c401080a073245cc82511722aea52ac0b5095d28ee3df925491730b3441289f70c0e101c20184050bfe2084567873109d621144c492a32cf6511c3e68a9b06e21f5445c8ac5136e17642c9815914f928c6166898f833e2652234c401080a59042ee84688fd3185c01142cd859a208441283cd080a1fa406c8917159e569492788bf2b1628c248bc73124551fa61668821163a209455d86290c3a270c30183cd02ea101c202898f117e493c9248895031e553ca2185d902721f3458a93d9161917f63f484ae859b0b3448b85fd167d245e1668b23059a245c569882701d62d3a48bc605059a18a44f383cd148e02bc5448b34859b180c38c88271476298c0ba82cd122e272a2fec403144e17f248bc9df0c522954865813913a618149ec87cd122e553a51dca6314762a2c4db839d15330efc5734a8b9476298c41389df14ab446439889c29477298c314816714760fec3148145027204540ba8a55158a2a2c46f8abe9517181492a850f27b21e84ab887cd12ca1fca52ac62902ea101c202839d29f622fc4609249112a2b6c2e585db15162954b0389d29517493c2ba8b0c94ab2bf452a947895032afc5718ab294fb4f6455f4a7b873a53ea531c62902ea101c20285df075222544268869117e25cc43b913b22be201408a87a114c65b340a294fb157e49545624a63ad9a059c1fd8a3b8802100c8eb91d108ce424a2fec175080e10142fe884d1212287a0dbc2bd036d0b362008407080a175c3d582cc922f05d44c28989122e21142ef8a3b138529664de963b139528ee201840501b213b2519c6eb29fd073637581cc945b100420387ab0bae4dc4aa84a2b8f42596a513c8c7121e5fe246fc5d70802101c20287ab229a237a50fc407080605142b04a1d8c124fa2297c3ab26fd14ae29585a30a5d286650c80db01ae31ea50ccddb01b23102500c4ef0b4a183a4fac69b004527ae182819c93cb1854a6294d893ab0ae41f249b5842a0de4171825914f6010400f499b867a0cfca60431985ba0c624bec6330b4a2ad24b0c62525aa5d624a2c5db2abd245e20284071099231e2d185a1114b1f542af47eb872e04843c5d49502fd1c6e1d497e28ccf179cb0b844b022a25f4b1f90bc8ccb1c0401146538bca15c2323c03f2e3e04c200ac0350029015e359807f05761d843af816f01fa081c10287f70fea1b2c39580570cca505231fc2b512b2224c42a86b300fe53643b0822f040d18ce1e5873f267518962e7955e8c3329cc9af459b805638422a1c215053514c61c0929c87d7492487d41b78dd606da080d2af288d00360068100801f0034007438d801a28aa1bec00d143d0d3e006838c860b003450e425f801a2512100c00d114906d600687ea8367003432941b1801a189209bc00d122d039600682008047003409b401f801a008a00dc253039d0056aa186672811003600f81b1060a06cc072800d002a021c505863f07d620841f58647003e0df40d88305036603940068015010e282ca0b81b5069e0d8c923825f00350fae1be834f034d0df60068015003e039404389e48037003400d80c1003e039451d89b5055e2a2a1a7c01f01ca191c2a183ad069e5ec4a0b8960869f03941f589d4866f1814978432f8796495a00fc32f14320c1400f825f145a28cc1f288c711ee0f9c513432f836203942a183ad036a096436d834f06fa28cc19780a7066d0d3e00f8a3313d60d3c50c83bf073a0c141f188bf249e5694513434f946603940da81b10a860cbc1d680a704b21b6c19bd62b13350cbe07281b5036218cc2a142cf8a62166a0dbc5db150d039630c834f003e0a74072825f065e003400a82cf14c6021c00f825f07b20d3c162829d036606d40db8897078217fc45f88c7249223dca3c881d07ce1f343928a2d00560a6c0c9871b06ae0d6a197c337162d03961a78619073a0b3c14e81b3036a005400d83c101ca0f8c45f832f14025c2c1ea8b0b153d0cbe1a7839d053a0f041f188bf2492493c1678a63058a003400a85ff2b4a20744f58725065e021c1b0871a8c330b3c53182c515720b0c51d8a19069e0a740d981b5136a5624434924f0aea27d41ec807f2d3a032c3b8829a869f0b3c53182c5003e2b441a782cf14c60b1400f8ad107820a741618a5924b222fc9248a33036606d42fa881d0e4a186414d80cb2b8518661678a63058a007c56883c1053a0b0c52c9259117e493c131878b0c3129a608a854e94c70ff400f882a859f0ff400f882b059e0b1c5348a63058e007c56889b50bbe29f44c2886b12ea44ec22581150f422a649608a8094fb49ec55c4a69803e097c16782c7034d1c6e0d981b10f065dda167c2cf07fa28ec53193e715710b3e167801f04be1c6a167c3fd059e1e1c3be801f053a00540d8801b01ce2c6c5348a7d14b22c8406d90af220a08bc0144a69853a2c7c53497fd26492c7e14e97c707cd2c6eaf280a707820f8c462885516361744be44b1b94fa56e45904b138f5a2412585d25114012c168d097f895f31bac2ed83c1150d2bce1ce95cb07c52bb6287858f0b0d295630296d493f30f6450849e5836606c44fc89e514a92b5eaa594d11af12b362f5857095571f544ab9442954f070c51441eb8362) (q (ReplayFast.packedGroup 6 0x97c4da42ab87820aac91f946a821b043447749b986c60d4a4cad2ef258123ce90792d329250d0e08682c113760d0c477c07102c5199e1d582dd27b6100a2fec39d21d248f4b3344078bbe21a44b989d929fd10160c481a2880721dc4c2954f2d9a1f3409c801c88031084a6a41cd839a17d420085d3080e10140b9933e839b073420189bd1651100e0e68403159210040b98407080a17f45a485df14d62a444dc89948bfb07342018ac9080202bc0e686671602100c5648401078222fc461924910c623bc54881210fd6029c2fe8b430e165b9cb388ae48bfb073420185fd159123be0e686671602100c56496cb0e1623ba333c4010bba07340b98407080a199c4dc88be8ccf07342008403015e2b222afc3590105100e0e689c31652100420185df0bba2d245808823168600ac54883a102422c6453186670e6223c4479884506da22a4431898905e659c448887a115ca596c59c4403880a101c2008173080622544348401039a157a201c1cd0805270e0e689bd880205cc20384050bb200ac54896d910d226e62018894936f1454af649b185ae593a4cac4010752177c0e68869117e25ccbd983e107ca201c05383bd053a08ac36d899514e926ae1de9718932b50ac528455fa45a157a4c7c609036a067247ac5b509b523be5a185fda1f62c62201c5ff163110064e181cd13ae10042e889e7080626dc41189df0bfa298a201c1cd13ae10042e889e70b9a272c2e789bd11ea18544ef89290e162324b65971b135510060e689d70bea10042038405267e184448e924925ca274c0ba8995138607344eb85f50806032c26290e9136117f647786148807100c20285f309d9100620085fc91bf174457f92c08803100c20088df118d24363ea87f291bf4b4449086148bfb07344eb455f95220734015452b824e14aa200c8df06e227b20e6c1cd137226dc0e6898f079a157c0e68401028a063c43c92d1143d157e0e685fd13a510062fe85fb13a507360b989b9080e100c20085fb0faa07344fb85df0abe2b4c968898710422b3c9518aba839b10040e6819f0faa17ec20384030abe24344718a09145a27ea504c40302e6289c46f44018bfa26e45628401033e2822470c1150eed10062fe89b9158a07345708603010210044128b3e880305cc2008407080610142ef884d11c2116a4fbc5fd13722b1446fc407080610142fd87d5268517f63148a591372237c55989b7137217f42ff8aba8bfb17742fe48df9372296455d85ff0c0a27dc567882115a613dc46f8abf0a1e26e40e68acf006213dc5578401080640848fb920528662ae490886b71435237e80f88de93ef26e452c8abb14b226e42ff8a630e6228dc33380eb11e2211454d836513ee21ac4c48159102e26dc3e6915f126a2afa2fec401080e10140b980b50bf92a2e24e802294b32a2c41381cd15d218ac52c4a8b833e2a2c0e689fb01d62b6252cc08114b128de1e386668a571ec429549b993722a7c0e688f515b1280e4ba886b227628dc22549b9839a2a7c5748a9f039a0f045018ae110422bbcbb48add13fa26e255cc783261a4e148dd806f20bd2a7e3148a8b810207343158a58950318145764a7d8f7e0a3252cc401080629624fec5df13f92966851920522b647da224c447089218dc003842c94ab17740a64a3b8d460c7a396c0b50e5928c604090a2945b1004201975c94272324272446987ca2d14b5942cd822a28ea0e6c2cd09f2284c0e684f3160611a44ef4a13859a13cc0e68a1315ea11a44e14a13839a23d61e08666859b0b3447a89e7039a20844ef83c10cce270a507c41d2c0e596c08a880b2ca605fa501c3c113d923d60e683c1059a27b405788bf249223d459f8821167643ec58a48f5839a02bc45f924907822b7c1668a0311ea0f6c20081a1141e2c1c20e91f6941f05e428786050bc207343fc88210b92283c58190fb15e9283e2008403083a596c24e91f5087e039247ac1cd141e0e6c59a882111e9280e0e685930b2a280c1e089ed141e2c9a294c7b10a51283e20084070bb2048c21e95b0940707341e0859313a627b620384030bf61f549569442859b0b342ca89ed039a28b44e549ed8b2a164c0e68a0313da2c9a47acb2f057a49045864667a88e23d453142bf883a199c3d095e10b6a1b6c15f93569407177c5014a0785524da2501c3c102e6101c20285fb134721344c29442859b0b340e6879987820e743cc42cd839a0f0416689d315be5da402c85df0e5a2bf459386db014e57f2166c1cd07820b344d18a032cb205cc2038405015e22fc44a85ff1619280e0e697691395268e2ef85d713950b3630281cd07820e744d185a10bbe0f8445f924921d251e43e693d914aa0b344ca49a3839a0f041ce82cd13fa0f8445f88c124924b944ba88050f424b044ca864b08464954287851b14b226ac09589a3098a26c490189c293470c144e193bf134527f61e0839d0efe28dc0df49f3ab6221cc4bf955093df1e8440386db2bc1239ea24915e917321acb1341cd859a22e447381cd033e284a0e6ca31033e07324f6c5df0802101c8f887ab26e1073616684011406281c2ca83fb07fa209c50796f7039a56144f989fd13da107404189ef055a46d2501c2cd0bbe05cc20384052ace21a444a85ff140529560ac89b091cf22e45698abb136e17fc2008407080a05cc2ef889511ce) (ReplayFast.packedGroup 6 0x303236ec00107b60684165800501760f6410a868709ee0b0c8a986c92db60a5a343cb250001115e87d8bfa87d71fec99543e796be56945fd40bb800202ec4b143dd857a0adc689430b9dea569464340bb800a000405d817906160adc5bc8cfb077b177c396430b85860ef42ef973f07820c2a1decbf117f6176c1e0923316262a1c5e48bb90db62834a1c430b873a592c1f18e1b2c52230205dc001061602ec1e088972c9622fc77183eb1dad0c2e15e81cd9dc626a460640bb97e22be460640058002001405d8d2b135e2e9205dd59f117e2304924886b07ce56241854005839a000416580bb0ea60884252839d000a29bc6eb8ba5078217fc94a81bf00b21cdc39d87a90f46081637c81c192862392002c2a9077a567c45f88c1118a4924435897511260c2c2ef814d2f6656c489d844b29fe02a405881170cbe0f7451b927b04422c4475c84690102340c35b8207040a070402e800510fd0f7693d8eec861749ec5fd40fd810203f205dc1cd000202ec1654277ace23ae205dc39d0176379c94c8dd6841f490477640bb844202ec154959f1182231443589592b62083c51b88b91dfe1cd49468d08841f088405d959f118221ac89d81150bbe5ecc05395b105520ef448287a1150e1b6c2f1862b09be083c31497cc841f22e477f8ec101b61cd443d40bb85520ef4252839d17f6273c60680db0e6a0c2c22b9253117e231448286dd0dce227442a895904ea09dc07e80fb0ebe083c03e86870176213c3d18836839b0f740004057839a015a47ec1cd2e0520fe0e6883e800b073400248e5839a239247dc1cd11f923e60e694248c6b073431a4837839a20da41ec1cd107920ee0e6883a8f1f2fc44978b8e87bb1e3c1ce88f91b9a0f7476b48f9ac8221ac46089ab2b1632d23c7cba517e22af45fd432580fe344a000c2cb0002209c192455f8aea35f21f3d27b1af90c96165878f064a0f9a1ffc6b10fe90c960cf83ff190e287c1d58f351ce60c9420143ff833e56142af83ff1865157e13c83ad05824ad44c28c7711f2480c2af48f9adee312245cd6591dd90ffe07583fe87cf0f9c3c782cb033e03a43a6882f11f228dc47d88b891f320bc3a688f911f727b41fd90fe91f330f46438c6b18ee0ab406d887a9173596463f43e78596209c1f3455f8abe31521f3c78f059622e40cf88f904f20f341f3964907fd22e63c782cb11f622e40cf88f8917356f41e4887711723b8a47dcde72da2373247ccc872da231ca404c5d70f6620223c7c2cb104e30343718b5f01d62fea371c19f059500061658001105514761ec819c8a1b48d407c416b853e082c47c400183422f6400085e309ee143474b816b1b7a05dc6af9589016621bc42a94d919c505de1ec81790e1e0ec410a82c32af60c9cadf8a0d017e0804b0c8b0e82d749ec9f389851abe21ac3879545014e137c082c493156900065ec8e8f1d2e0734b13887312fe112c05a962b0dc61bc4436886310de23ac43492e52492177c0b98ac30bfe12545478633095e1e3c47d88370a3a23340bb8001022e04140b593cc94b31fbc3af4a51810203fa51bc4f3146d21ee04086b110f528de2ca82be945b48dcaa249ed81ae03646eb49e7a50e54924efcc6101d63a5a292c4110a4923861ce83dd877a0aa41ee89e9117d1c8638796e68dbf0b8c182468f80060c72319c73b102e1a3c27542cb8596069a0b1d6192872058a286d6f71c090b2e1658f0b181600acb7b8e3289375b8c91643ff93be2fea165c49b13ce068c28683ff05820b2a1ffc9ed0ba22e3c30a96f729b6247c69f83ff1a9d143624d89e703460b1416543e7ab12589c6b942cb87a605e431982cb07ce0eb495a84cc87cf1434a6796f71a7d0b2e1d583e7042a020c36f82590596095a1f3c5d10a1a17cca6783e7123e536cc02886b1a9e1e84470913a8c6717445fd85f507ce18cca6d891f07562f244ba82dd06b252040418b8f074e1c8447987a118061ddc3cf83170256000c00f821b1915289e208845f81021ac422f4a1fadee38d24fdc41d0b3a5f324efcef52b0a35f224dc9e7093620a2192cc0d064a39ca319c5d125de277a286c5f5143d126e2fa85d10c26247c43589750936277ca768da10c66389224dc5d10bea184c48f897510d627ec24d8ba52276112ca6d81150f421ddc6d7449b844217442fa8613123e25d4435891d24921d4c1e586332676206c39c8bfb02e6589caa295672276112ca7f80a9022e197c3c686f91282126c286889493f717d44fd8ba5299a34aa4fdc5d10bea18cc4fd8a1fa99a35f24fdc5d113f528262fa8613123e21ac50d847d1411286e71a94ed181928265d294ed1b4127b62fa89ec93f718cc5fd49e783460f4c0bc89fb1e1a28246f48f0d0bea279c60783ad042a0b042e98613123e248c435895929da38dc04186df04b25b5c68a4a098796605c2e98c0e93f727ec60785f50ba62824ab58e369413174c16285f529b6533473a855f1b1927ee6f48c0f0ba618cc77b49ef93de20124a5c1cd074e0f342e886132676247448f924f249225d42ba954f2fda201c3c686890cbe1b944a54797856e1e5a4fbc0d91ded27b6c0a94cd1819279e60794cd1b19277e9608bb893b34ad448f49d785ba4f6a333c3590ccd274e98296c6939732246f480dd1ded270e0758ef6937b32246f483c91e1926d62e8899491df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc2c3f383fb064a0f9c86a432587fa4312185d727125e02ec05a82779dc611f46e642358c2a4d04310420f897613fa0e6d0d923760666078910281ff00140d3882101fd058e0f2819881ff073410780ff190e0efc185924f117e30341cd8c87077e0f741f140ff841e07340b18005078208d43738d8b181a02cc92c88c510aa0c9407f42359dea17fc0bc87f9076a0a343d08c0d073608d43df8e352e364a54460882f11520f6410a839305aa0484ba642359dfe0f7443d420f839a0af40b181a7000a083c22b839b04ee21c4059839b057a0f0492083e3150622fc46085a1249221ac44c947902fe1f5c08a8e63147a08d4712427787360af414687170f7e0f0492083e31c4a230c431839b024228f413b80a708d1083e15e84570736083c43dd5c52b6121c69208d7c90b313cc3a7c41d0b2a122211ac3b32d960b7411a46798f621fda11ac6db101608d20e6c163034e00147528bd913be3a9474b83dd0e62181c0bc81cd1b7a0f6433c8d5f01660e943a78e9d10b23a0c20e859510e23814090817f10d221bc436924912b222aca2392a30ebe0db43f782f290e31efcb6585510db604543ae895d02fd2166358885914a11d3e05981230bb2061c498886d0196218cb41819c8cf31fe41da828d0e2e25b410a83930f4250e416a8e0507420484179964f115a3a74438886502fe59c40538e8308d310749db41cd8e6217fc06d8ab524f6022c43d832f0926261436d8e8306d221ac279915f08d1058e0b181cd02c60af43a78bf10cf23b5a3a7c2bd119e115e3a7845686a303641a841639d4a3a3c0b18c611d2e1b8e06c86010aea1cc498141639d4a3a3c5ec8e970e62058c3738d5f0dde53dc4ae875c82c73a943718e9707ba058a4d5c50328c1058e0d380051d1e0f645ec85ff0e62181c0bc87f912da50e470283a10d5e032c0b1819c92db391c3f387d70c560d848f1410d821a0a420b1c1a71d1e2f6405a862b0c52058c06390d882c73a3c1ec8bd9016a05e40b18e052eb221bc42a80ff00fe338a0b1ce8f17b202d400287f92872058c72387e715e21f5c87046e39b7a1b8c7478ea50e663a5c2ff80db1a5a0da43578bd8929b2e944be8bfa928b42b46fb40c590d603123f8c6b30ec25c143f849438f62049ca954237816e1bbc11b47358e6a4eba497c5d30b9e2fc2495c07f02dd1c0e3898703004523962cc91da91731cd49d8440d9e06103237cc7d71c8d1b9e37c86e687cf0f9c15687d71ce50f761ee8ce305763a9243fc87f193e0ad4689487f85760abc6c5484f981a0aec5bc478f8f1e32d415d8de68f1f0ab41528d128383197c0e047418e761cdc0e0472dac4e4b544a246f985620ad475246e79abe0af46c546e38dc636f415e8de68dc70aa41568ea48dbb32344c346b584d24e420e0c1c12805074610a876f0ef6576412c863703a11a3e41e88fa8abf1f5c6a74469ac023a7205dc0bb1819091e11e824707250f9e3eb9834877b5a34b1340bb981611f45d240058596001405d83bd0abe3a9a05dc0050dba3a9c1f3800505961a3c36e8ea70dc60f6430383c107c6231442a80bb08d23b3205dc0050dba3a9c165868f0dce3c341e080bb0dc60f8c27b8ef7246639d46078a471e02231442a86070b2a107437c80e129aa01e407f80a701661ad426e46f9883a0f640ce815529aa093431796e48dcf001436e8ea71dee4904371c39b181d1b761658827000a0b2c786819f13863222347c68f000a37a477b80db0e7e17fc197836925291a3e002868f1d4d1ad63878d8c8d1f001416586e3104e26f22afc2b71a290f9e644800513ee565a05dc00501763a9c77289a9181d02ee00282cb01760ef61de82bb1a2902ee00282cb01760ef64138f0c8177001477286e31912272c60785dd016a1d4c05d8d8d018e1c7c3778dce8177279c06583d1042a0b0425b93050e4a2144434911901fe059c0c040058176000400283c1077a0ac492c88bf1182493c435958907cd08d611a831c877b1a3c45f924f0abd05a627985952bc1001616583bd0bc602ec0028001073a181c1ec86b505625be445f88c1118a230c924886b12ea215443195890dce13dc9078c0302d216545f2846981fa563c2344169873a483c60181690196038407e8be5083a535403c80ff014e5b9c26d86db0b6a1e849b2416987b2067409c8b792d6601fc5f280ff02d21074053811521791ad62528a4907822e3c05788bf118249244ba94ff089635f432f85ff288e2074a3c87370e76500c3c681c0877b02ec1de80008d1f225c15882b7193d157e2af8c328d0f1d044a688e4877b0f043c785df15060ef46b940bb8596000400280bb07b61a1c0d0839d0d6a1c9436e868f056e25b4681468f8bbe05e4b9f868f02ee38941e085ff145d1b761ce872c8d6b05e41ea839d07b61ad436e84f7058605dc1b191a7056e29ac66346dd87ba1a3e1e085df2e7e0e741f1890511821e8443595b12276045436e8e35076250e416e868e8dbb0e741078a37006250e49208e248d6b2fec5bc82b700fe1ad4ac58c0d118a13dc161915311261b2435595c88d0f00041ed81a10dba1c94000800501760f041ce8687057a1be40bb872d0bbe05344b68e248e5b25b45fd4687800a02ec36e872500020f041ce83e3117e492434381770e5a177c0a6892b1c491cb64958bfa8df325b477a46e788ae) (ReplayFast.packedGroup 6 0x290401d803d2cbe132c12b864503c1069657397710c16069446b8a04834b08640d2823b15d117b63179347063506962e781a5183d0866305951515ce5dc41f783fd01c60eb4304819d287a14d4004803b007a095c499821909461f3c2c885ed0ae51f3e1fe81cc8ea3123c244866d26d5187e1c7825683f306ac9a38067234e47740fc91908a6b235c9f7943c80d7064c03542178a2a551a071c0e30c1614043c097711046085c07484fb0c1205e4ad49735011e032c01883ad07f64c4457c896d0a6a020457180a70c3e02b428785e70a82172403784b90f9d187e2cf90928a6b33b44be8cac81c7182c10b80e90c125dc498883fb02f2023c01883ad01c6476c0f4859f0c3e216c29a8571051a1a76050829881c75dc410b80e9153e023c305860926220fecad49735006220a40f4812f01c6228c8b140e3ab525dc407497350262143c305860907a605e41d680e322a6179c22b874b0ea21a74a7340e3ab525cd4098812f01d205e49c895f923b658941c98abf0a6901ae07183ad124e5a4c035852f26b64e74a034af9a7ea5a8ca734aefaf262ba210bc08f042d0956a6d8dac842f5dc43058ae70a02208c27d870f07de0fec54f83ad0c1e097412d821704aa25b457781a295eb218c5264aef898a59ac4c742558c16068c30a891f12ea263c0e1825515db52bc52d8b7e95d332c443a8c1895cf2a7cbb883fb15cb43f48d380f321212b8e30a94c501f12b863f0835295bb14543f245ed902217b256dc703105102262878acf1592022256cc63d28cd2b4e351934495a3286487e495b92b63ea42b84acf807a00e42a64ac980ca01a49f44ac597564b045cb4abb8fbe008a2dcc5150b71273e55d886b139d2aee4ba886b2a8a4f8a50fd6030c2a247448f924910d625d455d94af143e5b64bf74abbaf3a536c6f88df3157a3652307c0bf0c1d2a860a98aa08c1f02f430745b98fbe16e2348d3c315e22aea061c5ed01864e3c34849df8cb2277c12c4ac38032002cb9a898e957f085c2514abbae3e0572291c523238d2ae63fd870514192ace01491dd03ea464254ac2c1042a0eb4a038658899700a496791248483095c12d838f0482132a53fc19303451d668df8a7f24361d6490f4a7f8eae1d6c90e4a0583460fbc139488582f62212307c1a307de263a2fbc07f140908ee2fa860f123a4b9411d8c21277e307a11dc5f704762a52502ca0b14fe28148334aafa252428c0b391449553420c83c81f921492a7e1fe977095374f841264a9187d61c122e1c5c32e560e4a547d625004529d61d183a117b929be16b812105e523462e988d085470a8ca4949ed94de27b462f4a6f81b2036c61b4a6b890e00f42474a65876249da531c5b32b1929460ad8153078529263518697091d046e3b2877102362bc412e43e78f820f9a51ec2bd05520adc65c4a2fa15a398250fd0ad1cdd286e15e97c894130aa45d449f98bd60e321c8d65b0722597a4fbc5d30b9a2f5a4f6c0d71b7127ae21380bf09b9148e88a85232369279e10a89f893bf01049c849cf9d6a2facbac8e14939702fc53249c3884612324dec17b24c9132e26585c887870f0c05e801e930742448c881f7234d25b63c387812111257617394aa8da71b4cb9b494d82b6054c00f49499bba036462149459d4638243d58e02926316342c494e70b8257a2467c2e90c86508a462c06d0a8121c616e83568e0b1c54382802287870f0c00f484faaea59d4246482f8b2228723c7cddf0f2614542c646e795521852324c0032d1502b6056877b04b9138e2a08a10861347e4184894923e512861ec89ea88d359d4a1d854a81cb1fe4304850f126a28743da85c90d461f9407284c50942614a049c0930b91090625d82410389115ea7789dc87cf1094c0443dd82ae064c0da83c38a82260a185c2e3069909de464958a84db0b8c5084255994e25f466141818fae0f0a084c06f003d02ee07f8005104a208c0848f090176362415a8c0b016600acb708e32821303fc0028823017604242e98a171b1611f430a892312422154449895910c6210c02b8c9e82132e3c6068615124618fc5bc40c589c652fa05dc0ff07fa0fec05d8083042a0fbc0028823104a0ebc3fc9515072603147848e331816048408482e31a220aec03f91132da64202084ce33181604843f38e710fae448c3248109051a04bc770803f016a4352062c263018a185448f8923124221ac42a889312b2218c4218a5b1436015c66340c5909e2de48d491a700fe55fc2ce40bb81fe0fec1fe80051046209405d80c503023c246f287332d79060612a894c817703fc002882507f60ff441180bb03023c246f282ad2cfd06064978a08817703fc002882510460c2c05d951507f60ff41f783af0ff20b7429782172f1e1e3c7e640bb81fe0014412882301760a343d081811e12379473887d7233241a20c0c0ff000a208c1fe83fb0302209405d80c504ab174c50441818fce30345d2979b055a46ca062c7172d9616643c7882f0e9a471205dc00501fe208c41280c504da24bc05d82770c2a247448f924910d65d644a240c5800a03fc1ee882510460c2c1fd83fd075e00ac49780bb018a0f9c12a96cb0f1e16648d440c581fe0014412802b125e0454062818087cf19149fc831a87bb208c41283dc84db38cc6f28e711dc2302c1d0975905ae1f5c136886887bb)) (q (ReplayFast.packedGroup 6 0x5ac00582411a5e34c43758615124625643b08c908f9f09040b5800b0b9e17d423e87cf295a533460a47cf9b261cb45c9416b848205ac00585cf0bea184c48f886b0f9e1fbc45e94cd17551fbe5c0872d1a61099e1338b9512c23512133c97510d6589ca578b8283df173c0f7872d29b635520f7d4db170905ae41792310016031c1209771001618540b580cb10b620f20b5c6150c120f4c00584c504e625f40b582670a1e07ba133c83d0fde43641fe876f04cd20be30a923100160904bb8882f0b22216c0b589711079216e4f4891c907b248c42a891f10d61fbc07d829f1b06589c5c5416b923e2264435891d249228bc3f78187171605ac600482f818e182c27d8615123a492493d87ef07f6433a36bc6d7094507263e0812d03912046095812d003d1fbe05a80b7171509063059771104613fc3a6800b018e17d40058615123a247c972886b0fde20443e7873107fa0902408cba9299a34ba120d1c121be03c412080b517411fbe48f886b123a49242e7927b08fa2ffca7b8d808f9f2e84a7b8d268daf1b5c1c9478f87320e746bc477b808e256a11bc2b5046d006e33a801a8c7b0fec31e443b887659a2324c3a114dd0c3e18786488deb17ccc0a40018ffe0002297c3cf0a5d1b5620e8a788d1b0e5c53a4663801602ea041c2c1010500ce3318032870b0e1457b41bf873606fa31ec3fd0da9065e1c781968c5b2834ad1460f863a1b6cac145a9a69e523437a85a911fd170e30a891d123e492443585c30bdb536c72045c3a15a5f945e0458d8246380a2b7d7df0c2915b63998e988a6b5eec0c2406b842a01aa265c59127b111aeb4785ec88774fd4a02833d0b1107460e8802887bb2b24567808683df105c0f7438b8842122a198d3a929c902b63ef87e101590c4e56e858884bb174ca6d42418be64ec20e8d15d03a108ee2c8858283a3461c0fa91bc834b0f3c1f540d381a6033441e406b83c606942b7839280175dc4035860b0016071c32c89cd03a202fc1e88215075a545430781a30dbe0e4a0e8c00b2ee201ac30581c70cb202fc1608215075a09641e883fb0c1e020c11d8241051e55d40e891528483002cbb8806b0582085430581c707a20eb412c8659017e0fec3078083034603840c989cd060a221411d84750ede4d1c0f4423b842a5ca4414411b896e26ec198811a8017182cbb8806b00163fac10a83ad07a20fac0d183fb098a05640f5821904be2b6a10cc1e515c1079e25b941122222a52061d2ab288d002e30581a32ee20eb403582c11fd608541e883fb0106170c3058609018612dc23a80e10326079c10c800b272108660708a950017002c46741eb858208541d689de83cf0f4410a83ad14220e4c41487fb139a1c24b628a150b19030ebb88609075a01ac1608feb042a0f441fd80830b86182c06186d302360e2c2e481e70eca277a0f3c829257620440f3411b87a2085450881eb0e8a20a2061d7710c120eb403582c11fd608541e883fb0106170c30589bb033a1a840a881eb07160ba431d92bb10461d943b7865904b2010406187cf2ee201ac4dd86a105820eb410a876504b25a4432c8041014e208cbc587690ede046c2168309139e13320f5c3d1042a0eb452983930e8e1d944e641e785d25c7432c41c78e1e18f20d2c2e503ca23ba072c1e31375038e06d8c20815b0cd4547406b81ca5dc41f783fb07fa0694071860b00d613d405681c7034502b641183fb075a5cd4ad48f69272225b446280ac838f1dec30484c5033a055c29a81e712d901ae30595152ee20ff40d280e309fe01ac287965f2cb6179c18981c710521fe426585c90876183a0e3c4ff041e12f412d406b834a182c072977101c620a40d184ff051a1c5c3fc83ef07f60ff4561806b098a0564ad48f69038e4ce403697a70daa07acb9441c786a618b4844406b87de2b0c27f951507f60ff40e3806b1ed252a4844847f08d618b42c441c787f60ff4502860f02ae0f7429a825b03ce071c84481c329ae1b02098c07f212a42643f7909681cb5dc41f783fb07fa069407183ad043203a4b9a95a92622182407288230ef613d49c8825d070e1504036806f069a20bc098878f143d0396bb8821901d205e498895a92e6a0ff40d280e3075a182c27f88290e2e0a342f5823b0b22039211dc0cb0c16185448f892110d6210c11d80a71146531c1568cb116d232cc2f985d30d1908ee3d0860904ba15040379749126108660d280e32ee2090441184f52f2608eca6d821884835dc41f783fb07fa0694071860b09fe183c0d1860b2a2a5dc41d686091586067409c815707ba090452093472cbe095c322885a848315b4287965f008a09022b6c139216215b412081c310b5249ea6d8cd291472df40c38d0c90b71854490886303c205b20d2c1a52ee24c441fd8f692b525cd407181e902621f3e2c891da83f310fc34b8588834b5dc41fe83fb034a038c57291db090a07e20d2d771034a208c1f783fb07fa038c30587cf0e1e183c26e81c508f607323e7c6151242218c11d8609033a04e48d390fd01e605ba11dd79304762bba10cc4c519a233643968b6c834b5dc457381a507fa0fec1f7821915a20aec8d342198c12067446b91a721fa03c486741a595ce5dc41f783fb07fa038c30581a50c1e2b6410c81a289971c5c146831304b50866252963108a20eb4110819d07ba) (q (ReplayFast.packedGroup 6 0x15412d41efa216052411b416b823e03ec0f782610ba624bcbc5979d0782099cbda816b2c6e102a133c767176509860f7811f01f609841338bf084c309840f7c11f03de174cbc5882317a50c3e2d6886883df047c91885cf03de0c3c3fc97f5123a247c924886b10462f4c2f6969905ba36dc13794bf1ab10c3e0f797f5123a247c924886b12ea0c3c5e98e932d325514a7f8db7014e1b6c19395891ab10c3ebfa891d249205e41e983ab0c1a2fdc88587d52d3213845e28b9f0f421eac16e83590eee2fbc18b94810f3e04ac18786258436007a306d7f5123e2474924897510d6442ca21969906ca060c0c28115014e183472f8dd310b62b5a306c34b08961b6c3d087771b560c9cac48d4a83df1834bfa891f10d6208c0f78bd28c1b5fd448e891f249221ac4ba8625245a3884b4c83a90c1a37fa312cbf711be2eca306d22d030a38846cd80a729fe1b6c32c95890c49173e08f80fb1d1e03ec08f8bf10bea536cab686111cb2386c48f82dd06b20eac9ed88231dc916b648394868b530484921456182921f74a4345598f421922259c37d094112c615b8cb2892f0ec4645447d86b24cf21b8c3652a950dae11e864486870ec410a8a6d04dd099e3ea86c2823f047cbb842378fba51ca08fc26713be047c50f85cf0bea1844491885510460d0cabb891f11322474924944306de0d9411b8b7c8687173c2fa8611123a4b94924836b123d099e4ef85cf0bea184448e92492216247c972811f018e287c49b82670e3e0d0c9a7836b97260dc45c543438b522e52133d23113be047c1a182c507a6099c1d5835906d62e5405b89e516fd0dae16e94810b9e17d4308891d24924d3c3ea836b122213845c687250f4251a43cf812b060a538c00f42678bea173c308891f12ea099c9a780b713ca2bb45df43438686173c2fa8611123a492493d8c01295a2e2a1a1c5f50fde4d3c5d5411f93be17d42e7860d123a492488592e5123e24c41a1923107a605e423e82151422047c24b85591799125e10a83ad034a5bd425b847503d60794381411f8bea173c306892310aa247c474886b123a241c924860b016a552cb5b8961030e0d9408b811f103a206c3928689096e13fc06580df01c207ac07c86db00fe020403d816729be12cc25885ad092e00542b0802927062a9c46c8a85107511f64ef83430bea173c306891d25ca492448f8a1f140a11f41b88ba0940b17d4306891d24925a645d44319822a1efc18c493180a60d0e41189df0bea173c306891d2492442c163923107a603ec1a18931140a2f3c10a944312220d94392834b052e1b6c0f549318bea173c306891d2492173c502893086870eb4918817901f629bc10a81a5068629d6384825f0402079423a434390b6085416383ad07a605e432c89cd03d609645789721072612dc4cf8041049a0d0c097876f03d129be4ef85cf143e17d4306891f123a4924490886312ea0eb41fd87d52d322b145d584e1148b1e84a348115149a2da250fc5f50b9e1834502c91f123a492443589d72a95277e07d80ba93af0d94a2149cf8faa033a2accbc706e3125439892a3288e13ac2ac8371109926760a4914a92b737a493d8ef6926f2f3c9a78b8492670f3449b4931a9b62e64b4c8bc891df1f54bf846e787825ffa1ccc07f055e1b9a07dc0fb2ee107be9168dfe82d70e641cd8b8881f748c40b580fb11de002c0f785d317121854491863f16e507be477800b018a17d4309892312b2247c435891d2492002c39892a30f9a07bc15a94cd0ebe1acc5b941ef83de1f3c31248ef8bea002c41ecbf5299a35da3abcbed14b6385a312c83d171105ae411978b0bea48c400580fb02d607bca6694db178907bea6d8d4a82d717d4bc58613123e13141fa83fb019605aca668b7300fe0abc4ce416b92ea35e45c494af13ae34e207dd7fb03de05ac91880b70b9e17d431294cd123e248c47488552aee2df437782b529be03ec06584c50b87536c5e3416b8b8607bc30581a700161fe40b592310b9e189448f8923124223a442a889312b2218c42188ef126202d44b0875729be23fc46e8d3a9263098c02b8b668eaf18944918855123e21ac48e92490016173c05a954b06ca4ceca23875701f6032c26288ffa9b63532477cb9314b6536c6a18d5311bb05e42628159119f14bc14487728b5302dc2d48c15056a373a2e1c05303df07bc00588cf0b9e208c2e148a3a9b62db20f7c8cf001617d42e78613123e21ac0f7934f29ee5fba369c6d31146128a467c60b034e208c918860b034e05ac26280e102b20f640bc85cf0bea184c48f892310d6233c42a934f29ee55dc5bf48cf858a002c467826707560b741ac801d2d720a241a28b67117a2912467c00b04ce0eac16e8359003a5ae4529821927b61f7c1448345004622f4652800300621af431e48c587aa4dfa45ec62f2cd9228e10e829280d7000c0354885a5ca4ec242dc35901051bae4de801e8b531bbc8e544a9907e23520b5c16b001612a46928b9f299e372a254c6eb02d612a42e9823517e912a6bb8816b0dd617444be85a883bb12a40ee483da45a34e2417c7cd0f9f056400e40c59ade03145f6476191ba23ea375c16b079617d4005933b0e7e35bca668bec8b53208c76d4241a9b6395a0b5c24102d61f3c37580b70b5237bc3778615123e23a4a6f8ddc8b53173c2d446eb8f9e) (ReplayFast.packedGroup 6 0x4c74095812d093e0844107801f0c2a263c1fe82dd05fa018c036891d152649248568ca881db002c16585f50ba6533430887351a5224743e788d124921f3407642cb82f209543fc83d317461734a6d8b9906b214bc39e84c484ab002c2f98615123e248c435897511c60774a6883f92a8a44eca7f844b1a5e34a405381150db61e841c896c1144e348a0eecba903ba2e02105c409022f070430597710416297406285f51046369c2e88b9707520a8c6cf82551b425fd41a5891d123e248c36d924910d625d447195452276112c47780a7005e02a408a81170f42197c3d1891109ea5b043658d9d1b32104411b975c84ab07040058a851a39082e06281790c16208c12a82cb0be2082c0b58db306b22eac2e9955d299a29bc48f89211a620d9443588630e1e0b1c8af8185030628346f180a7022a14bcb738a790b3a023c527892a84171744305882304aa0b2cbfa891f04161c3c163855b0ba25fd44908863075605ac3ea8b9909c20d64522420b8ba25fd448f897510d617c4105913b089604543d08777299a1cd2105c5d12fea2484431891f12ea0eac1e981791702082c1d397ed02d60d2c3d08b990db60b743bb8211022a1524b388b9c84ab208c1e981790c12002c12a85f39756285c698420b97022e8c1d3820a84ab174400583ab0f3a17cc1c88031263a575c2978735299e095239ad4db1a3d17ce39a85f3299e0a8c694479d8ba217d45c083a729b623cc1a58b9917461b6c16e85e70a1e08442e4854900611cd65d083f91ba903f607e822b15c50a8615087348e73190cb6442e98926182498e42358f3a0ba20e0c1c12ff62aac3318739079608d45618bbc8e731ce43314ac5886a5d7239cc3cb158a25f41e5882315861ce2562cbaf1587174c5374aab838217d44be8aaa957f2efca668d4495572ed4a668d3a94035fb42258b8293f7120c9c6908891ef1af4af948ef8bce21ac4ba913b2a8a112ca7f8115014e1e8436d84df105f1704417430f861e457a476cbcd0fb305243ec8562913b04b499e482f8bce27ec2a9473daede4fea37cc7c12d0a03022b6c73f0ad918863ea86f88a4b1e84292429f91ee23b45004271a4f61882105c5f511e507060e097fb0e7a082c411897d046a2ffa105c73d0c1603140ec820b01fe0f2c4be8e950faa1734aab420b8c1603140ec800b12fa0f2c2fa8d5b1d2a082c14f85cd29265fc4a6d891d0f9a390c44e83d705ba13140ac80cb04e20d5a39ec73d12fa2f5239ec82f0e7a0012417c97d18021744a6d97f1105e2f1a3c6d0e9178d1cf64be873987961ce4bfa85d118011ce6b86891c8c4318845ff42118b8a08420e0c97d018a174cbfd8aab0bea070441194cd2fe2356c3ea8662838312941e587530ba64cecbf887390e7a23bc33185f50ba6184448f897510d6533452b83a9100a1e340e048ef8ba623ba0e0c5f50ba6184448f8975267605cc1d4834b100a106c0e04aab879617d42e9933b0c22285c399891d1b024924b4c8662840b197c1024a9f823e38820ecc3b303b12a568b8812b021e50da00dc01b06392a3e2f587bf2d96143caa392e69517053c8b84a85a99e36720ecc7bf03b220c253cc38707624f6c65d4a758ba2174c5df4a6f8faa555a536c0372759295e6c194d1180123e639b873b11f10ace2ef82b286e71b6c1b94a1f89ba4ca42128a8a93ab0de48b5490f808e10b22b0c07302bd0d5684b912102ce4502132c561121e0992153d1b1234644dc88991a506aa46ca0c0d069054e0602344c5e90d1116a62d489d4940b048c2ec969a8a4b17ec28294430e3e261424989010a4a45522b0c5fb0ac10dd61d9964684470e7c454822306e90976090825d02d927e666482d719a9005e1ac82dd2f461b04a8d8697002d22162ff888493cb1acc555425d84c2097442f49b787f6444a424c7bf2cb5207e10e92be8a53207c42485289347137426f8427093e007a4c0c7b7136d258638889f8926f1f548cc969892630e1c17084d8925f202c61f46c387361b0a294c3a12e0106be2828528835b06b40d7807691d30ab419741818e660602425c58f27d120f624a89168fdf510c4c096fa823708541d681790236069453a81ea830326244508987116606021efc2b707bd1e9e2f0854e8eaf0ea452b45ada2225032223c5ad088d1c7e28289a28d874f7cb6c408b811616849a8440d8fae1032344c3b50ae25b2cb0e460da6f258722f6c3b50e2619ac2b845cf86c623141b045ad947216b2136c21507aa09b22d6c69f25fe0a522d4c6b30f4d10e62488699091110de21f848c88171eb48d8432782722a02130c5a9245909762d1884a848309045d9812717dd090609081231c3108de21b84390d1d05ae2fa83c70fba07bc2d19556818b03140b58408818b03ec08f816b018a08dc2fa825d0482168c2e981ef1789090608f97f5123a49243ea92a30481097672e825d17e908de72c892f29b5031611b816b023e098406285d30faa185448e924925462fb2062c11f04c25fd448e89231242492442a889312b2218c4218621064e102c3ea92a30189102e08f885b00ae32ba193d7f5123a49243ea92a30ead099e2f487bf257909865fa85d32aba247c435922d1c3e2fd4aae891d249217d441e885b2d32374211bc0fb02d6047c7718bf1125e17d4ab686111c36247492486211b9a216ca668d7280ab)))) (q (q (ReplayFast.packedGroup 6 0x1f9c30588290b320bac076801d01c20a041d585f107b2020c0cd8615123a247c25392e510d60fe4027892d2b8e1a6c12597a5268e0594339404f8bd6032c2ab91db0a02013c1c383890526124c444404f88a2476c06588bd125e42248d4906f08ee573c966918f092613bc27685790cc2013c2ae91488503064c00e410d8be20ad4a6688ec803b0fec00e83ab05d603b41ec860b010620a41fe82672d961eec49840fb96fe2df45ba86f516cd016e4358312803b0fec029855705d603b41ec860b0106016c0ce88290b62007417580ed07b2016c0ce85bf0b7a0ff407d80530aae182c2cc87e724324514086855d088e481202dc2eb01da020c07d83ab00b60b740a7874926b21e7c46d84dd26fa4ecc99e405b85d603b4029855707fa020c1d583d900b503ee1fd80530aae0bac07683d90c16020c07d819d0a0220a42d885bd0b7e043400ec2dd274a007495e81e5286904361fe860b10520bac076808307560f640868281010e58549f08387272d0a061fe860b05d603b404180530aae16641ec8281070e4e84be790b085030ff404183ab07b205e41c9821b018242c2086c00708424e841c3892f26b24b3207dc05305d603b41fe80830aae182c2cc83ab01e70f6402d82dd290203ca02dca730e920e1c0864053aee2014c12a80fb05020bac076805b01be038410e9771011e0d3c0c9917107f60c1409681e8869f03ec17580ed00b6037c14080e1043a5dc404781790c1200c498e88dd0bce014c411800b07560f6425c84bd032645c41fd8305025a4b9c02582ff07260a244b683190999016e07d82810bce5dc4029882305d603b400583ab0c120b141ec817904e613141fd805b027200c498e849f131e04b421392e70f821ee4100912f070e18544908863123e24ac18cc86b2f26228c189d4d127b63292180c3fb211218f44a893b309150a0617580ed2ee2014c07d800b06020c4c18c88230c1603c4140859f03990a0618c81cd01c20b1414087750d7611e424284dd2846573c549428181c20b140d8c3fb03564d1c9d981b105010c6641183ab05ba0d643e7815911ba08643ef87930b6e17140d9827f09bd0c4e17580ed2ee2002c02980fb10460b1430584f50f02167c047803111ba03c41fd97a486030bac076977100160eac0298823058a0f6413984c507f6055c9d083870e924d643cf88bd2ed6508c14a876f0389014e4ef805301750a061fd83fd130508762c8965f05fa0872105c3fd2111016e28783d904e605440ab860902f21644105965b05fa0f9c52987b900460d3c02d40f18c2a247c43597870601014e078805281e722f43a49359216103c6bb880f101e607361fd91da81e705e430482eb01da5dc433180f101e6037c07082810c1607342cf42818ff22044547421d8256007a0e6c2eb01da5dc433180f101e603843fc88dd1092185448f886b07f60ff41fc81cd090a5b6c4c141cd87f206ac9a393b3081206c64a8848a81e71fe417580ed07b209cc0ab88dd0756182c1fd83fd01e606c417580ed27420e1c133874926b207320d8c2730bd61fe430481790ae6167c24f8a8f025a263a079c3fd07f60bac07683d904e6055c3fc88dd075608740d880f2843b0f6413981570bd61fe40bc85770ae6127c4c78421274206c41c388bd091503c6305850105025dc41fe82eb01da0f6413981570ff2237407881b1a51e155414a40f18cc65dc41d582eb01da1fe446e828107fa0fec07883d904e6055c079c8490bd64e841c3821d257a22f43a481b1084210da078c2eb01da0f64140827302725dc43fc88dd0bd6129433181790c1615cc24f849d097212ec25e8501131e5b2cbe5838d08a211fc24080250f420fec1fe86151242218c189892b0cfe15a407880f320b2415c828875b2f550c4e30a891f10d60fe487a86151242210c3fb820320b50a06305850110925dc43fc866306320eac17580ed11ba0fec1fe860905d603b4070860b0a02037c14083130c2a247c43583f92f4a22f4236934705c21624b628482862707e498783130b090c661d582eb01da1fe446e860b0a02212430a891f10d6120423f85eb07b205e41fd83fd08120a2418c83932f960bfc31e83f8894f247c435891d249228bc2e685c32ac223fa204d08907f35e64180c30111450c661fd860b0a02120423f85eb0ff218240bc880b097617242b583190ba617340988b7686330c6430a891f10d604c418043758e62193a180c3010246249a18cc13111450c064518183074a536c64a42fd8a1e5b0a165d2492d3109564118004823f129408f421181ba2ffa107d13b1949082eb2f83012cb5081e2e985cd180d0776253884c8383124c1c441178d66081a076c06d2461033e122824309b901b60e0806d022e369430a891d249217d45cb94cd1a3a198c48887311b3901b610581170382031403686150cc6182c0678a7d1051033e490884310c6248c4ac889310aa247c435891d2492033c3ea944306ca457c6f092a31ba9033e5d4805716d101b603683ab0c2a247448f924910d6226406780ed0ba6534439a8d2b05ba0d64a2193db06ca34c418c818281db2ea45c081dd174a42b415a8bab28862e64b65836f06ca0b741ac8374819f247448f924910d6033ca688d291a56275c8af40cf97462e943ea80cf174101b60bc83ab04aa1fe4005860907a6182c07696cb151e) (q (ReplayFast.packedGroup 6 0x226406284a500f9047602f811d11be3022072c17907aa08541d68659072602fc05e82e3060a039400f411daf0e17d4308892110c6049c526846a80bf17d4305956d113e017c10389f71046185448f89231242226448088551126256443188430239081e02f85f50c22247c49189211132240442a889312b2218c42197711046047606284a500da098c08e8c0700ae2dda08ec66300fb049c52686790f62250c295811d2ce205c43f986830cb6141c03d807d2f563fbc4cc8b67119a235441f839f056a20dc370820c80bf0c442fa9771104614042e68207138e185448e89231242492448388e310c6210c2d1890d12221f54463845d0f4a1ebc39587270e62158c02f87612705140606288230bd617d430889211086248c4ac83af0a02301c3ea87f116ed11ae5bb846b16fd16de2238081086a023c850435787b20df40f289770dbe0d5a2a4c5492dce07b441745b3acbe5d04b2d40fd810203f22bcd671149a1ae2138caa10609023610a83d507d60804035c2c3042a0f541f5852f03ca01ac12f825880db17d40468271246201b4ab6858d175502360468663246201b413885b3104617d42db874d2ada2ea45c08731056a15e2046d23100da09c42d988230bea16dc1888ba9011a18522dbd56d17410a7e14f898b122116ce918806d0b6609c4918806d1b7226945cd45b3872e1b9a2d8c9690c29167e6e087311b7109c62cf8271104648c44be806d0bea55b42c68c0084e348c40368615123a247c924886b29da09c22cfd23100da185448e891f1252492443588c924f653b4b8d8bd48b1b17442fa89948af30ff48d74577802a38a45de94cf1a8503ee46f83110c2a248c2bb8b950c7e03ea11dc4330475105620a943c8aef237c60a456b842a0eb432c8feb1521079e10a82c103cd15a61fd912088bb0204b5986b108ba0ffa2adc94901b6035c63e418d828a38a4665818d2ce624aa2aac1b309ea137a2a9d7611ab1152e05988d28a8f5d1c42f453f95ea21b20afc06502bd14be16186c88a531634284c121024e2f5a130c14904c114062f894930b9a1ec49f2927889db17a42a7877b0a9513863fb86db2ebd13363868688854f1f7415344bb8bce268a00bc3ab002d129e1c3860c83df17ec0f7438585860e12136c5d90a8d091e001824682f705ec136423582f2279a076c0ed1b45044608882348903180c4a5447f8bd2283a056c33b015911e62ff863282031cc4080438586fe0e12069d24f02ea0f34a9280d300ed11de23b97670456607a23bd17f0a7e470a08ec7b10a120474a95446d83760abca4b446b8d5a2a8a21bd58b19e910265d894d11a6d0fe62f3854f0aa2144c21384a087134d5c26e880b0b690d3e2e9839b14350c66351842e862f1ccc47443138c6e23da180c2d70a510bae7438e7f2cf638fa170c64d0db10a9e36e910a85030f1c41e4213a9923002069c0d30425099e4a894230d36123a0ecc76d0535013e0278ea08393079443841b192a25a44352858882cb18dc31c89608263185c3a340158c1600540d1410d85ba2314001831681e716cca2940f1a6da5aea02dc2b11945014e14a82910d2a1932027c7311d29012e31293a0802b0054062401da28a157490240158c16013c00e82eb01da005416280f0802b182c0d3804f002a2a2c16e801d05d603b40bb80530aae0f640bc860b07560fec5299481117a016c2ce80f3083a064c18288cf025a4d64001804a80b7208c1d582dd05d603b402d80310a5e086c00f812d084e04349ac90f281e70b742ce84f501e64e5c00f849f29c61d94bed40f385ba07243cf87b90046079407940f183b220b202dc4f5083a5354b1e978921e5005630581a7009e179c28d801d05d603b40bb80530aae0f641d5882307f61f9cbdc888d01e203840c98305084e072408691db0aae182c2ce80150eea04c200ac5570c16167417580ed04021f9c41187890db606cc02d892d09164d1c22881b1005200548f991ff0aba450a02dc5570fce0fec1d585f10d520a4c2388387060257acbc987a10c22247c4ba880100b65fba086c42705d603b430584f50f021674223808f2f4a18544658c2d123e1e8467b95cd16e103c63f3888d07f60bac076860b01e204342ce91da821b179c20e80f3125a043424587750d7a04c635d87e8821b019c9a393a10c5e1912079c29505221d94100821b0df25b9a078c82307560bac076860b09ea1e043b7859d011e44bc30a97a5070e0c6448f404f803a0bac076860b021a013c0c982eb01da014c2ab81790c16069c1fd80f105ba233c9d298550a7903c617580ed00a600740bb860b034e208c1fd85570c16166407984f50f0203c2027c60b003a0bac076804f021b0b140d3404f80a6013c2ab860b034e0fec47240f38aae182c472404f85d603b4027860b034e0fec00e88230756014c2ab859902ee13d43c0876f225e0a541c380f10a7a07943f194350c7657aa078c0f1011e5e92027c01d0c16069c1fd82eb01da05dc02985570c16069c1d5859905d603cc076401d818a182c41883fd07f6007417580ed0336020c0bc860b005a0a04467804f22e20c14213812d0bce0eac029855707b220a43f382670f7e5b2c3dd838705c211ac465882f2d0a154c38080230b3a136c281930708a211fc30a891d120e04c42ab87e70be20a9c08687d91929013e1fd80530aae) (ReplayFast.packedGroup 6 0x4636463380022d82312c001189518560008e848c270004754461180022a32306c0011a81182e0008e1c8beb000471645f3800238ca2f8c0011c71174e0008e3a8ba300046a845cd800236422e1c0011afd16fe0008d748b7b00046c745b7800236122d8c0011991167e0008cb68b3b0004650458d800233922bcc0011a3115de0008b908adf00045f3456d80022fca2a4c0011775149e0008c048a0f0004685450180022dea274c00119f912060008d1688f30004679446b80023bea22fc0011df111760008bfc88b700047774409800239921ccc0011a090d460008ba6869f00046f5434b80023762193c0011dcd0c460008c10861b000473b42ed8002389a151c0011da10a860008eba853f000475942718002371a0c6cbbd031a09c400088251c7106360c68e3484eb0e944c84271800238f471c82632cb238ba131c3cd0c06280c4c288772a9e063c3e683268473381c11c82b7199508e63018e0706a238a211bc001179620840008bcb104a2f041e08bcd057a0f9445f9249288e2f1a114c22922c908ce2ca8550845756b42208486845347940fa9192844f0f044b742138e123fac046420d8b0a0c342c342078c9a0a5a0efc7fb0ffa008a0b5c16b16ce02dc5b9416b8166547a092c29d044e08a411590ba823f47b43d089152ae647ba08cc0012bb503f685197b7242103ee0008d6081cb039468787ad198903963d587b11999031600087d719a902ae73f8db5157a39f203ec7c50e125872036c7cb100900ae000802a80c30004552405f854222e43ae82750a4e1d7c39484f10e5e195c37d8061128e077a019c56d0b3d0056486896512ce4924454948b1035000600a8000801708541d88343154e095a000c5f500fa5334055977107b6002c000807d0bea0a8c06283a90ba6017c019806d1a7a18541a5891f300a1b6c43587a10306551469d8115014e21d4a6d96c1185634cc21380e4801701f42fa80ab054603141d485d300be002c019955d299a0d2c48f89231a7a1b6c435897511c634ec0c195451402045405387a12d825b9c2088ac51a6d039613884c4815717d402f9771001600cc4118abe80fb17d402f800b00da5dc43a9803304c6269c5c1882314ea2efc03e8bb90902184c5a9891f124625d442a8a010f420e9c40380c5006629c4a6d8bb7175a596c2628bb1019603f203ec0332ee2002c4118bbf00be29d4bfa891f12ea28043d080c500da2ed45c183a706961b6c2ab82c50c1629c45db8549176216742db405faee2017c05580332ee2002c036882314ea198c54f893302d61c3c62780211bf5017e0199771001601b44118a750cc60314499816b0e1e2d4c5d68021939a0392005c0330bea017c03e800b299a350a005c07d00be008439685f50ba2002c01995850c261c6c69c891f12461b6c435897511c644ecaa2844b022a029c3d096c10822107422f840880fb017c01080ab2ee10086019806d0c16017c2e997710bea03ec71e8a9f299a184c6a289230cc6556442a816b189e37ec0bc807d1376032c0108ccc81f7017c07d85f50ba600cc0368263299a18446a1892312422154449895910c6210c02b8c9281f75dc41d785f500be174c03686630582031438b87d5252e1844aab80a70c81017e0198bbd00da098c30a892312422154449895910c6210c02b8b6a8017002c02f85f5006603ec05594cd054634f207dc00b00be17d401982a31c060d3c717405f8016174c2fa803300da182c308891d123e49244358901018a5dc408c80fb0cc605ac02f40fb8ba617d4308891f10d624749248033299a15dc69e80fb1a7504667188e3d1c5603ee48c915e80bf0a3408e87a104da37d2005c5f500662edc2e68bbd0c26248c02f800b170618fc5b5405f80662edc5dc89cf176900ce2fa956d00be00cc2c6856f179d00ce52d8032815701b433182c1075a2764aae40338b1a017cbb8860b01562e54019800503461314065839916fd00ce08f80fb0faa2e544f18753006630042d286150b62247449087a50f5e492497289071086244423c88c70fea23e421a84e912720e6435c40338faa0e7c2fa861114de247448f892312420dbc924886b1132238c4318843122224343fa86810f4a1ebc52b873711f220dc49c8941119a15e437b8032815703142fa806d0c16198c055817900fa26ec23a80cb0e4a0a7c600407d842a0eb40d281e50e0a273403e40ab96ca0f34109405f8bea017cbb8956d0156208c2b78bcd170a1854491863f16d902ae33188230faa185448e92492216299c5e68731178d017e2fa956d2ee2208c02f97710bd21fe410680ab246204645c98c0d098a032c1cc8b7c823301b413186151246248442a889312b2218c42180570c2a247497281790bea02ec2878609098a17240658493040e2dd2055c0c5094a0ebc2f4831113b62e4c1cf87d50c2a2ffc48e891f124624842d892491132238c43188430f421e943d7944312221fd42b888f906de1cdc39d86db127223ec2bc93170067049408c82ed006608cc11c82af01ea02ac35c823708b50c4630a89211086218c49189591126215448e924900da098c3ea805725462dd2106c06d0c16047406242078e6213ba08ec7f90e2e01f607281a280bf017cbc385f50c22247c43594ed0bea017c03e89b5181101f602f811d0cc65e1c2fa86111242210c431891f1202))) (q (ReplayFast.packedGroup 6 0xb401586110fae0f1c0bc93990be6182417685ff0e6259ec4c28987131221ac4598843108a0ca419583ff00ba04e409e827301960a0448b84f10c16124c24c8693263a23642fa883b0162061a026c1a301ee0134b7780ba809b26c416b83a10fae0f1c0b983d302425bdc188830d075e013422d811120d2206440d834b07fa1c942d0818310d222c4823411182420e844c2898710d622a443197592ce21ae42d982a0809b048416b83a10fae0f1cb3d85ff0e6226144c3898910d622cc421884512b248b40bf8329065616942e580b1015204f455a84eb0fe2013207bc3d3005615241e283c705ae03dc088845d0bfe206c4c2898d249246643d688a9116a2594188832b073e04e4b54439f88ba0b5c1e3839f107a0ffc8cc856d0ade1ec42d9852682235bbc32040f7805615241b483a306220e7c4c38989116622840888351055a03dc22e439facf61172088c02b0a920e7c18383a30dba08d408883110ff20b5c1e383c502f20ca40ea89bb0196117414089170ada124c2f5972488fb0eac23e411d823a1312240c06f22f1117e28082a506a10f163eb868286eb0a8430a95350cf10d3e87a8193226d0c4618881a6845701843f391e282331244115824c8147028c1c940fb823203ea05bc711016e16fa188c2231046198c186c6dd0fae0f1c01585d302420e8416b96ef0c7e11ac2ff881b130a261c8cc886b1152218c18696b70dbd0c362e986fb2ce216cc151418ba592192203bc3c502ea01dc104818a84470d3c1a6830d08be17fc1e3883106220e8409082230f9a206c4c2886b11525b74bac817f0c921b8419380b30f420ebc37b8acc844720c41a7834d061a0ff422f85ff078e0c44090817305ae1f5c414881b07f626148cc91b310d6088c3d097590b7a0a34193434f805606321a6c34d09010c2e1be830b003d0d36188802b031a048403f81a306ea00ac0c68311113e184c1fe83f5069a001c27f862f049a4d1c889854b054a0d3a27fd08120c20a941578045007e0d3e1a7931b0b790d361eb817906ea13fc3e3812f0032004c17196310e5a0d3484089e126320d1415782150b7913fe1eb837520c2444c45b891b287a0a941a987f7069d0dd61fd8830823b0ebc4118feb07fa0f5453f83fb070e0fac1ba811d03d61c0c10c81e510220a4a1bac3d50ff20ebc7f58a7f07f60e1c1c982d5118a208c2db882314fe0fec1d78feb0ff20e1c46284ff07fa0dd4147835313f6544428085b1090216743f98121056a5b7a1c3c38718f10dd61d787f907fa0f5446283eb07260a4c16a81e506e913fe1d7938d292222042f584ff03d10dd641183fb06ea0ebc1fe85c3158e199401187f30f7658f431e88158a0216c4b2785068b87031c27f8375016e433a1bac5c30b7a0dd42ce45b787fa0f54947881505260794a8d93330cd22b342b880c70bd21fcc183860d2c9e16da408c28f100f24fc1a9480585864bda257c495095d11d6a8d84748abf1f542af47fda60e4c223fbc291103e0a520fbc9c9134207dc4e247f3824a520a3f4c5790b3a140425684e88fbb15e4b0b85008fb3093489f40b7816e02cc2b647cf8fae2f02294c7110aa602cc5e945098a5214245d74127831a048409347cba39e475422a90908f37163c1a0879b27d1026e04d801e8f8b1f5c33c45698e4615a23e0c1230be91c4605a80b7060d199638886648f73140405a84e8844b0894a42460f8762241454387a10c1d1e9636084390d8d1c5638a841f276d1e7e01491d92eaa41e23cec87113711e4e18e82dd06c11e061bb96428ef717942f6477799ba2dcc43d8cf883870ec40e1889c864f1db4748832725c61ddc79a8e5c8eef0c9c3b68e91033e31d43bd8eeb0eee199c5fa477b864e1db44128e908eef1db4748818d064e209477596f717e91db65fa82cd8ef63bac19387770c0a0f040578a47117e3b74924858f0eda31d43c094790b4205343bf82cd03191e0619387cd0fae2a040ac8e5c8ef71ddc193965913fa3b723bbca9d1dc51db654e80af15123b8a3b0d20f0f5625e4481826c824f06340938c068ebf1f54bd0475dab621d6e43588c1015d1cb61be9713003d15dea218e968a7f3a2473e8a3317a10dbe090853f22750c1e1b78b510aee1cb45c383c1171617fc3ad8b952efe18a42fe8b8507c25da445f8b8d249251eca3c8b8f0f9a0c1a3adc57710422e4c5c5872d170e0f043a4d4471426263239ec7ab0bae4d9a39ac7cd0e5f163c183472d86de2d440cf857686df0dbc5c980eb17150dbe0c481a1104e15da112c75d06de0892394d6f7005603b238dc1df0b9104c698081308be333a465e8ce12e2a2dba11cc7ad126d07261ea87e1039106362f8818d189a1c6c2f8818d189a2ef41cd82391c7a1794303862b0c520f040578a9d148e230471a8adf1c5e21ac70f847f1c260224518471b833e381a11cc7ff031a31342f8819f105506360c6823880030004b8b470d80025a5a380c00113f11bee0008f048b3700042cd4135800204d237cc0011b7d1bde00092de8deb000473846e7800237b2370c0011e1d1b7e0008ee88dbb000460946b980023b62356c0011b611a0e0008bca8d0300046fc467f8002396a33cc0011ca119ce0008e488cc7000473c466180023b0a32dc0011901195e0008e6a8c9f000474f464d80023b22320c001181518fe0008f0a8c77) (q (ReplayFast.packedGroup 6 0x22fc924944310361cd407f4103829603341e080d31ad62bec76240d3904209c2066c3d305720f0415080cd01a6052c1cd83e3118221ac45f9249253206241cf828d0f4216a2069d26902960f4c15c83c107c622fc92488c125323afc066817900620f6c2ef82b301a603fc8859679026e3714a1c973f1c15034e43582711406559c75b40cd82960f4c15c83c102e60e6c94c83e3117e23049279249035a21ac0a4860307920aacac9818f294e033439383ff1d6e55842ec86c3067a5ecc0c182a70162040c11d832301a50ffe13883db061905261cd814885430f4c15c83c102960e6c1f1875b054222fa1e9cced25320f161cd814a873f0e6c01883c104e20f6c6338d672ac252fc0598eb70b4205fc40d81150f9a0d9c1bac7d501fd0d9e3038179263a143c2c78a81093e4bd41a5c42703690ace1e08ebf0566359a155c60305560af49208dc4867b1d4c94992411acd0cb60758ebe85430f04b258277028109c61e083db0b360e5cbfb88bf249216ac3b3832d0c9a1824150837524f617fc0ac84c504e2206c10c831f0f9a539a196c3db00560d8a195c7d721e252644b385a12c650ca679a8136861b180c1e6924f24925b3440d97f902721f3454080fe85af1bbc51242a787360adc1f188bf249e58e4705429f9d963b145018ed2847704dc0188215092e258a0a0c3c107365904bd9829f054e20840a0823b07c50a9eb2080af118223244c68eb5054e559c75842a79d6a0a7c1e083db14060a06a2180fe84ef0a7c924814b07b616842ec8eb128f21f343ea87d701fe04dc302850f0b1e2a04ab8815918c908ee460886b02965904bd988210eda05041cd92411d5d050615e80b5059904ee091894f22bd02561ed823b01fd00be1ce83c107c222fc92494a70c06493cac98a99118225d4435913b29fe112caa2865f0f4600bc3f68141027602543e986cb0d1d08ee1e0944304ee26320eac71117de02cc6b8400180021f042a4414b8ade052c5f281d516b2067c5e8823b2ac907560a590cb17c9052e0a58beb0ade20941408b5903aa2fa41538bd107ca22fc924946f17c10a9e0a58beb0ade08ec4128bd08503052c5f5856f033e2f4414082bd10422fa2140c14b17d60a041d9856f033e2f441e081790ff20f9445f924917c217fc919927b103604dc5ce87cd07ae0564262853d158221c2140c56f033e2f441e08bb12fee22fc92481d517d243ec5f041d58ade052c4108bea829707540a58b5917d203ac5f0414b8ade052c4138bd083ab15bc0a5819f17a1052e0a587ff24d25e842ff8be08297052c3eb813682971ffc9348be116e217fcac597a111821f344ba856f03aa2d640a58159150255445f141d583aa08ee15b8b7083ab225c45f924f03a9052e3ff926917ca0f042fd823b05022fa41538b590322052c5ce813707aa085416193050f2e2dc2153c2a717be08ec0188be50bf62f8455e8b9d042a1d9c2fe8bb1092e04da153c28117d208ec5f28be111c22e740bb876717610a063ff926925322f8211dcbe5060e0ac43ea94b2845b17ec3af41d5ac722f820a4d29918cd04de09b8e3f0cf205244128e5482932f0c0a48c510bbe04dc71f92ab1c9a569406e88771b5221ac13c94bf1a91052609b8e3f033e19e209bc3c1178604dc72a839d07b60f844618863118221ac33c85df03060454667808f06c224ac3148a4e826f19e44108e53057a0f041f288bf2492511c7264071867a01c4a118149026e106419e807103aa5aac35386a50d425e0411686090b06140c28783fb0476064c1408e3f1d0239fc5e883c70bb205cc1538e871042596474442a78bfe1cc4a2389852416441c273884c85030f041408bc317c20a9c3a48be8854f2084934953485030f041cd8a471c9e54d475b423b85421854330859b0baa0e5c94c8310845b04e40ae810f0b0617bc302863b0cf24d5443c88b30f8a0cb20a4c08f20da1064997413d807e071209bc92d08320cf40ea8139026e04f424781490c9a0a9c33c4149867a61349dd413d867a148209bc419067a114430c97808223021c0478069090d041692f8677026e14dc24e842c81ef5bdc1a8406187fa088c2d880ed05761acc35f804d85820eb4b7987630cd211d2016c1a3005600b434186812dee048418886630ff201341b6964f0cae17a407b898510c223c4b38810500c24a8c204410582f2182428784090b9217fc3988493254613ac3e6823b0f8903de0158681074221ac454975902fe0bcc33f80b30f420a342e8404d80561a04b7b8663062204841d0804d0812511c4c2898710d622a443197592db248b40bf96710cfe195c2d280b30cf216cc55a85d105aa08d4356404d80561a04090804d07421bd43f3806128860fec1fe8985130e46cc4358863045a05fa026c02b0d0220c4339875307822984188402d834e068c07b804d0059017630485910996596c5698a1c805b05e4015802d04460c441d496590bea0174304850f05da480c4c2886b12ea552cac4954529fe182c30680a70db6179c1638659141a1724082872880bb00acb2c85f50752177c1e385f3288605240368985130e2bac0f787a110d625d443181150a06552caa294ff2d66182c05386db0b36179ca1b882f2bd100b61e9875310520ebc01683670fae00ac176967b130a261c4c4886b108625648af85f50bd21fc42d8402d8ea6) (ReplayFast.packedGroup 6 0x13042da4135812a01dc0668dfd022e01b43d0808b11962a5409486150296208474485df0bc2519ca0e80f31cfe1d5c2ff898521d2068493d8137096636d2094c077012a18544108e8902961b6c7b789d11aae1c3c73e40cd812a01dc30a862900da1e840458077012a18540a58173019a3a240948e7f0bfe05047438731028a355c1da828d0ca613b473e954d0db604d20a2c2b504ea21a4437924912b2296440b4141812a01dc4108614826b177424a89aa825304840a540cd8f5a01b2061c5ff0296177c03687a1012a01dc30a808b0bc205cc73e954d2c4e125443788730b5e23ac281946d095d01b603b809500da3a243fc86150116178406181790c0e03342c7850f0b92034c09a94b7025237f209ac50f0b1e1efc1d996cb0c9612fc27641298116030c066809500ee18542c780d3026e052c0c585a1078e5262069c159098a287451d8934802b1f542fd8014819b01dc04a8e830faa17ec0a580cd1bfa0e840908014819b01dc04a806d1d12022c3df8615022e18ac90b40c3812a01dc0368e8918b6185441080c280db034c066809500ee185404585e1029600c4225897300da3a0c302850f2c22585c1868d57022a316c1b392550a9a05e4213853708ae127c00681b527d101b60a58077089625cc92480310bbe0ea404a806d160a5a6409b8c5b1b6a05e4b0896f70282355a069c08b00ee025430a814b0b1e527474140cd812a01dcaa696b10295022e0a58077012a022c74480d31d063a043d596a4811701dc04a80d31d063a040a5808b026e03346ab83a510b9033603b8095019a316c0948db5046a18540458137078e17940698e830bf6181c0a58e810bb205cc1808dfd03821c7a094c077012a18544108e8701a63a0c04581371d021ccc132408b8ff201dc04a8e8101a63a0c28285fb019a316c0bc814b0bb218540b98123035e37f40948d57104250e47438db5258604d4a3587ef1cfa55344c281dd011504d614687170c561492094c077012a052c74081230bb252fc4368863149a336a069c09500ee185431480d300ee02540668c5b0ff218544108e8702520ecc09a8137098a322c3158e7f0e624854145874c826b034c03b80950c2a208474381290766052c74083c70c56048c19587a10ca61b6c09a87171aae0ad445d8e7e826b052c03b80951d02048caa690d90c8e44a2094c077012a3a046fe8117029604a430a81330c5644a208bc09500ee18a430a40d380ee02547448077012a3a04b2c814a819b01dc38c40c3819a3a1a03bc135033e04d4412811701a6030c09a814b03220e84b6e922d2db204842ee8ec702fe3ad405382751ada0eb40c08dc907a20b0410a86591e32095c0dc825305aa0bbc45388ad00ee219409b81450ad61814983879a8303030c0a581912dba034c0c081348323052c06181171c2a55140698135016634dc4138e13079209e46cc4181904e0f24769411781a6045c0a58667026a2094413832d1da5045e19480d3826a034c4138c6e81a7064463880c302965b7462283ab2a8a029c0698c3907a2561461782c10106085432c8feb1326095a069c2ad01a604dc0c08c1c81a70644638814b01865b7462283ab2276045416e835908fa4f6c60e81b9111e01fc08b40c3826a209411d887312fe21a4924813504e209dc14f80d30296209c6228c6f24da30bc63380c3288e216c99040d3847621a4927886b026a052c3aa826301a6383a14fc271047621ac0a582772cb231a40698e0c84ef09c411d886b1c2a034c6384271833e04d20c8c8250269051609a814b1d9a20cc0a28190847708ec439897f10d2492409a814b104a4a2c769819f18e251bc75f423b904e04d20c8c19f18e1063e05a9488829b5c8496d4135826a052c41182a32dee166a069cf3501a504d623c808f026a1b1c03f83fb21290506a1c8dfc81a7100c09b40cd81d639fa04ac14101a6033493f83c104e205340a58c9907be23045238d69140602520a6c1410782558c460886b2b12052a0a0c0d3019a49fc1e0827107b635b415883e3117e2304927924910d6510c07f8ebf0bfe58e4919947918e204dc3e6815915023b1cab0814a819b053406981411c2a03346388603029649a40c88dc9081a08ea066c14b01a605040668eb50782592c15b8cf6819b053406981411c2a0334769817724d2372450388bf249249ec75f41418296050409b85df073a0f0413883db0bfa06fc3bf97692a6a17ec3d0811501fe495475b41418bbe0f0413883db031e09dc1d882dd015e22fc460924910d625d4a219545227653fc22580ff014e045436d87a114060c740a081a90a6509de1ce814d078232fc15b83e3078209c41ed88bf118249244ba9443089603fc501936e831f033467a839d01a603341e08271056e562c579972f053e23020a6c3db0342063c0a583c12fee22fc06980cd1da609c41cb83db029a1fac52a8a470b96168413b80a71d8e5e8427b870f0f9a50744f5822d01fe06d4540418f878229840a54103845a03fa069c3c5019a040c0698c6f1d7a0334b1c924f117e10da081c10304e2052c06683c11042052656f82cc8207052c06683c104e2040c4108ebd0292291c76241498bfe09c41ed8821019a29f470987672a6a5e8407f8735026d040e1388103104205220c1ca9d01fd052606683c104e20f6c6b592931d7a17fc9199563026e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec0d140c981ee1b9a020c1a31046015c090802b008204cc37d85688083010441180572dee1b9c38783a1024211ac0c0806d2dce029c0bf886d02a203220c0c057024259c44f4885e82a3015c090807f1046052c3ee40c990c605c203dc05702420324bf9886d10c601ec0b840c98bbe177441186de80f7020403f807b0312088419080570742048427485dd016a5d64437886d11d622ac481814b05e60bd416c80c9106a12bc1cc40c987420484b98852b303203240de414b8f5a01864118578808305e416383ad079e015c090802b042a208c0d2802100be273412c8041072606e403f82d52cc2177c2bc405f842a1c2410980df09b1010610a83ad0cb2273412c81eb229e5c84020899f025e418202bc02b034e015c1dc805f029601840a880ed0b6201fc1e68625030200863878020830300ac41185d30c16046c4e886db0cb207ac8a788050ede42420a8c3cb00ad018602f8057034e0f2c01580608297015c01583c70d01017e01585b1034e00ac1fe860d01660abc19283fb2f9e1f6202bc02b034e052c2e988230056052c111802d06420bb42ff94470e622624450884512b2015c15680db00bd015e111802b05da511c4c4895910aa261c421889110c6015c2d8414b80560544076814b0056088cb68860b0e660ab4176944701b65214516922b130a1b6c053849310d65ccc000913a829700ac0a5860d02a203b41d484050c4a05e40d382c705da17fc06d873f0d5e182c3878a0d030226144c4886b108a551489d80a700025b9c0368ad509de0ba42f94181a4f603b20a5c02b0295054601581a707fa05441d68181256a2614111944705d906060a881a70056101431282ed0bfe08541d683fd02f24ad44c2881d0e4a44bc06f806b00590546015860d029756244378855016653642d840c5860e1674306836f0b9901ce1ec93070ffa111c18f96be80bb1c8c0f080e52241012e3a981810096181c0c5404b80ba012c26a870f018a01b427a83d900e65f3c10b94d514da0672039c18100961c2c9f6405d8302012c26a84c309ae1c2c062806d09ea05e4304805d2986164c416405d8e0e08940d9404b818a01b427a804b00ba24b403982c502a201bc4dd97ce80e7012c02e892d018a01b427a83d90322181c039819d01c2120429793ad0c5229b4200407387b2085c039884122f2201202ec0c500da012c22084f5049a01740a5802d087e18240bc85e30b2628d413484910942107c260857d0e35052e02e80c500da012c4a8860909ea11bc2328a630b0e1e0c420814a80bb0314036804b088209344a8843f0c1213d41ec81791fa215ecaa08581268a50cc139805d09221e0c0ec819f10420d843b486c9052609fcae7977323c203944a282b714bd07663a9831100561ffc37d96f10f0a1c0440a4151a2f2587c978404b83b20b140258151018a01b427a836107b258f410b81a70c0e067413f81e883b3012c0a880c500da13d41ec81d90c0e067c1b0963d042e0674065827f04561f9c8f186210562157a115c34f2e5a444a0ecc04b018a01b427a802b06be08aa0a8c02d058608540a880c500da13d41ec8607033a03849b682c30c5204d413387690d9105461ec88411869012e11f80c500da08ec27a87530096108401f84892cbe164c188802b0ffe0d7c39186fb00024482025c06d0d761d4c1ec82511082055c0a881b52846012c10d81d884a301b411d86090942145c2c285930b220c4401587ff06be04cc39186fb06a908fe062806d0476182427a875302f204d408b838b0b26164426084d306221ffc015835f0e461bec7fd8573137a128211dc60907b200dca1e936d033908960ef974a842f56cc53980c083bb085c0d940c5805a03140cf8360838348b40cdc12111150516015835c818b4ff40a281dd018904de07a90ce818b0514115813701c208940a2819b018a1144015875306221ffc11d81c1032619b4a8b86c4847703841ec81790e964c34223831f0ffa1e243518739071e12fc2688251023d031622887cb261a4bfc18f90890d4603148f142258f0e0b141b087530316077631491da83834244b0d91d483231d4c0c5c3110ffe20b20c2c23f04b504de2288137011e0b141b0802d09ee02048484181833e00b20a5c769052904de09b836106be067c0154137826e051627b802c82831dd426e413788a2023c5724085810a01b209ac48f2f0201b2094c1790b9202840ce411789160c240364109985a01b2066c3632125030e2b385a70ac902ae0508108812f17ec3ea9498812b0fbc1fa8392811706ec2bc40778bce177c1d4886b12ea1d5c0c294ff0b820dca036c09500ee39fc03b8095012e03346fe808b0186355c03680ab14fa20aa061c077012a025c7438731019a37f4045814b074a02cc15a92a71d125b2c36d822480db01dc04a80971d0e052c0758c5b02f217fc0188117019a37f403687a1011605cc1d8943905d626144ba80c31cfa14fc27685dd092a45b2061c97510d6025403b80cd1bfa045c30a808b0bc2052c53e8e890bbe53fc36d87572a8a18ac05380f2812f01dc04a86150c56025403b861510423a2408b8097018639fa04bc129012a01dc30a803101162084744811700da1e842f0814b026a029caa288692492241c1868c5b02f2181c09b931d0b92025c29c8e830a0617ec3ea94430ac64b0c09c83f8826f) (ReplayFast.packedGroup 6 0x3840ac86090b1a33842f0858f27d22a045b787e12dee0c7c65e81530253003c182812d29c903d6036817900161e642c68ce101ea016c1b88ce72dee5b4465e8293287228dc01840f596de0a74005806d01ea325c2c687d50ffe02cc7b785df0a6a12b420386db10da084c924884309ee0de448840f587ae05e410a8b6f2dee32f4076d439076256fc04cc05f141901b603682a9056e2da41cd810300da0adc37c826b01da20841548cbb00162da414e809913e60a8a036c6f9001609ac1a780ed104204ec674829d00da03fc04c965919c102660ac84c50c0e0f5c2f0858f27d22a04287806f0d461f7c12f8a0d025101b637c80ed104204ec6748cab069e01b407a9545059621a2036c6f900160d3c0768821027633a41d4860707ae01b40ce813901323374b1395dd10d901b637c80ed104204ec674834f01960e7c66e80b500d90e7e37c834f01da208409d8ce9075232ac27b86290ec20a8cb4c8077130904ee37c800b069e03b4410860707ae0a9403f8dc3027636dc05a962710de21b442a886301f2032c0ce838d827224aa1bcd6230fe904ee37c800b069e03b441082a51b860ea403f84f7027603fc1bc893b05450de62c782bf01a504ee13580ed0e1e1be427b834f10420a946e1807f06f20a8c4f5813a86f30ea449d413b8df2181c00583d704d60d3c03f80ed10420a946e183a90132067448d829d0e1e283427b97351b720dbc6cb84970a8201bc3a78181213d026613580ed0e1e1be427b800b027205540a7813b054627ac25d837d01320f0a046c3b12af60232005c00b0c56069a1b9c8eb031d0dc65b782bb17b5002e00581a6803b007490c42cfa21243bc2ae91008017002c167859306cf0d848ed42cf86c203fc3f382a78faa478a0a2c26f034101b61d4850d2a95002e005814500da020404790908017023c036837900160a741b08137013250a43148361108207a2036c62b00d90a4e19382bb19b901b627d800b834e023c14e85e3071a016c07682150d8e00c41b0800b06f204dc05f81a102f2181c0398305026a045c2609433137a0b3a005c627071a00c436380ed00b6178c047829d001601b405f84bd099e099c0d0821502f2181c11a826f052617243918513060901b602d80ed042a0a740d0807300da0d9c1b8400b86c20e3401886c700b603b410a85e3011e0a740d0860700e60a4c06f80e1054e002c036967506e10a9e1ec8179051a02fc25e830523ce1724b0c8513054d0a4e1ec8c35033901b61b9806d05250e5e67087ab19d10e3604784f706c20204848432b86560af415b8c2687170f64303961286f30a741bc41db818e08540ed437986c22b92149c373213a0a4c850406d81ea01b486b4373a1c603d48554371853a016c27e84c704b50d9e14e93b307e659d47cf84f7285603b2195c32b18c50d7e66f82bb1d310d6618382af0a010d5602184c927210d3e5b782a517350cf665e82bd1042063219bc82106450a9e07282b71289086e10d821501810a8e15182a9096102ae2f0850f27d202ac2e440ed947a0a9a064c0c901d9016e02d82b705760abc6b1405b80b60ad415e8c9680b7016c673432d99ce1cc466f432b8576306a194ce03056e3312191c323057a0adc68643239d420aec6704313862600a2190c06904990c4e3158312863b067c074431380564bb48ac430b86720be2180c30b06020c9c15e83e5117e0c2c1808327249243ec6b7430b9ae20c261e08a47060d0c062df88210f1e35e42df83c1045a0f846b988c114060c1a179c73126910bb689e91d70aba47a2175c39b0f15011e07e804703d1044608880fc85d307a495480fc85b3596418341298252039a16ac121060d0b3602b854885230a44b3742538342196c16a865b04a6209c641425384a60b3461842538cb6094c16ac8251909094e5ae8c2305aa320c35982bb2dee311c1fe83fb0d7e094c041904518a657d461d42d5904e196a166d58516b90b1e14887f4858b0ea41d3830685732d5c05a8c5c836f2fb45ff81b718010ace5fc976918010aae05a80d901f22144429924f10d60dc4ad241cb8bc2072a082c605020a4fa2153c2a704220ab465542a78422339a151cdbb054a3382150c451279901b622c806c853f1154036429388a601b2148c6b700d90a2e358806c84a30944906418ba60e062a143c3d7061509fe1eb872c84ef0f442b5427389ea0c4a0c8c191257909c6302879a84cf0de425341d98bd20762132c191071909660c897ca814302843694045808a0a1c23441058bc21814540850f24aa1a8c2a69309000e0412129c359002e46aa128d1470aba489211fca0917b508ee36b85c881c718ac09a40d781ae038c60c40d781ae03646584081810201b2080c6b3057604020a9c15322e108ae2dc87df26ba530424f894c844b03cca3384df0b0e127455d42178d4e01d419b4137a34e04dc8484211856e0842109c21319360ac466e4213855e0adc6ac421185760a946e040338e9a00cc310922883d72ea41088b6283d3293c89e41d98f6a14420dec7a501fb03f4248806c8373202c32541918bca00aa0c5c92d085e0a420c0c43500d902e615a82bb0b39018603080570742048405b817f10e625fc43688ab29464a2c41185cc80c3015c090859d09d202e4030414b8296015a0a8c0c7016e208c19287e901ef0abc2e640418082)) (q (ReplayFast.packedGroup 6 0x1ae03584fa80e71d4c18886dd0af2010407b405f89d20e642d88501025a5d6202ad5e70ffe3fac0158073005a0f3c02a83ad0082152422f87ad042a06944e9807d0c66046c8f040558056017c05b83592a8a21bc43988eb12fe0154ba285be80e700ac3ff8073011a0322035c4f909ea01ac03d83fd013300ac04680990ffe01cc064c0c9005a579c01580410a92140422e83a30f5a01fcace944510a50236046809990461d4c188807300821b72046c02b1fd61ffc03983ad042a00b402081a50a9201f41fd840a80e700ac06380b7059a0234274850100e624f4bac408d859a01fc82796312da64e3485988d305a901ee27c81a680e7167427483992b3615e2035c0730ede13d427c81a703463fac035807b00560b34b7b815080d70d6422f83ad096e037c035407389f200b202fc5b1055e183202ac2af0732566c2744045821e44d2012c045004a002c60b805b01f60a7402a82af00be357403984f70bae1eac6ad80d90aea4a9443b88790e4a25d442184e1100101ce02a82af008a002c60b82131ab601fc039405f8016305c07d804500aa0abc02f407385560c1a02fcd5b079a15d443e898b050215d443c886301b24c4c3e6838d150101560058c17008a009407d90cb01fe0154670826316dd01560058c17008a00941e68c97074e483c4b9924f2b4a337a022c0250016305c07d82b1056e0efc53d9769117e0c3464e402580b603ec01282b1056e0522012c05b01f601cc02d80fb055e03d2005c025034e011415b82af0016016c16c80f48017011403f82b7034e009428d806d00160f5c0bc829d00aa0dc4410809917ba50e40998baf0a121ecc02f86db10122bd44bc405f9042146c391821520c64f84043803b1536096a02ac04500fe0aec15b81a7004a01b40bc800b053a015402f8a0d2872034475685e5046a0ed404640d1904238241d0893a80bf01540d3806d008a0adc0bc800b053a017c41080991d3650e410c868d1c11017e36d8055008a0aec15b806d02f2002c75687f90e2e50e4193818d2eb221bc1b9835e80ab59640124045834e009428d806d00160a74022805516de017c674956710e625fc06880d5076217c206ac21507ae05e41c994011419034616e97151979017e5b781790ff2179411a83b5287232f4b6c886f11d6017c046c2670ae1017e10a81790ff250e4b94805e80ab01140d3805b00aa01ce4108ce880bf337436d818f19bd015601280452cb22dba022c02505620c2415e806d02f2002c14e804505ba50e41a182350132029c68d822716f901160d382bd004a146c0f0804516562df2022c8210eba2dfc2ea8b6a804b069c04682b700da002c0bc829d01da0a4c012832317ae02642ef943909360ca2012c06d052608540768607011a002c14e802500e601140ac884a808b0a74005806d008a023c03f82b701fe066c5ea836f1c0101160bc803128710096046807f0bc201b407687ff0c0e002c14e8595004a13140ac93e9150204a4070813b06c618bc022815322ca192c0ff8a212129009614e800b00da03b41498595011a01fc2f082150c0e0aec15b83d702f203fc0c5810d0bf20154565837102e6177c012805f057e0c9c05a9627092a2744434886f10e6225436d88eb12fe140c50684af0896172420887a10b69017e2ef81730b2a17843ff860707ae05e42798327016a589c24a886910de225442a88eb0a0603e425783f101961044506819d22ee50e43e340258bbe05cc2fc87ff004a017c2798327016a589c24a886910de225442a88eb0a1603e40c784af01aa034437884a90541017e21180070b2a1784535848912be18bc56782330f2a595202ac595042a0f5c27c805f03860aa4165842313d629ac244914f00a90b2ebab874f026e4e4457242a98eea1d9409a8a6b116e14ba04cc3d706fe1fec04c41c382f22a2ca1c81c30709017e10a83d702f20d8c31683b12b7e017a086c29d001601b42ca8215056e0f5c0bc835f17aa13e415f8e8b2dee52744e88e010f421b6c1d8862d02190a4e076808d055e0adc036800b053a016c6ae807f060e5bdc69a81290526165427c82bf018e154c86c429381fe023c6ad819b8302111c84f8627214103b604682af056e03b402d80f590423592076c08d05760adc036800b07ae05e414e821501ea3ab40768e9b00fe2f74704868d024208640cd954b02fe3a4c05384f704e3061426e419b97ba066c70442198db61c3c749954b025b24f40c740f580da085400583d702f20a743fc8337104208d41da868928720b942e787130e06292c0f2930703261b241388806811b01b40058179053a03d4096808d19c233a43fc8b6f04320854410823528721a24b94833d0e2633741d08a4b2a96032c434835f065a221210cc82100b505264108ca4811b03d4096814910422dfc1cd808d0205052615e80f500da0a7402d83231a3608543448b7d0e2e0f040a4412d81ea01b4005829d01f6141c2c68579042a0af4266834c81eb1ffc036800b01ea03fc09681a7011b0ac4036800b098a03840ac8609053a02341b1821900ba163c9f48a81063e1f7c09d862f02a6192cb2a81c98c5603f20a9c461084610749c8813682771784198925480bb04cc02e408d80da002c26280df02f204a4191808d193904a60ac81c9098a037c07086090bc2163c9f4815302520c7a096c4c501be) (q (ReplayFast.packedGroup 6 0x254067864502365bac06b4343a4c207da1a0c19b0d22071219ec33d0e2202cc5fb433d8e2235e219bc51505410abe0e482ae800f03f4003813484af1b1c12b4331829a067c2f682d2865b096c3f980988653156c4f687d10e7a094a17cc2f902650c960d281a0863b06cc1504055a16a015482a420d83a60832188c1df02f90c36b9b935c86130f944618863118225d445f924907821ffc15981c90a1e0c242d0878d10360c2e3e68000861324144f787a10102498c13143058bbe177476d42ff87b20854161942b2c122bc426293a085f703fc2bb910b2d320ee4721926b1b7108163df811504090bd60c482f3833e0682178c1a503390b962828123030e176421e4257839204ea0f0c49d093e008c222801e81cb03a407283ad07a23fac1608215282207843b196f283c3085416083d101061d8c31640e5875a03a416082152222095caba83ad0582085412b800307a249d404140d78266035c0f080e521d50b86169854305a10b7e24b81a0813303b404c42d9883e07da16ac14324310b361ea87f685970d8c4388360858f143cbe240938ee659d2008c143029202048514007858e1124018850f03a606ec81085c9002210b4487800701250b1e406842913e210ac31b953902690abe0e981bb01110aa60c092048543008c10082e080c3096c03041cb9ac602cc5ed407380e645f2049c1bb03964084004809282fb052c0be929084d719c497040d584d603520fcc1f92d55047e351976b023d00063978000801b0034000416982d20002094c12900010a7e3bd800085270e2c00041cb83960002142d17700010a0618e8000837306e40004217842e0002082c105000109ee457800084cf45cc00042638f4e000211dc715000108ce11980008473098c000423594060002117c6530001089e540800084471b54000421986820002109c64b0001081692a800083ef4edc00041f1a5d200020e9c605000107262c78000838f165400041c38b2600020ddc5e10001069e4108000834b181c00041a3904e00020cfc8250001066e0cf800082cf13cc00041538c4600020a8c61d000105362f280008297178c00041318002178c34a8130820f1954000409b820e0c2c01f809a80bf017c00041498c520002084c48d0211050e3158000827707240004035806a5132096c9c516123cf2071c0010c52038c000411d90b20002055c0010c0a163c055411b83e2297a06ac0fd2766282a064d045082e56ac09a402da6da095a000c1a3000200b2062c24d15c902e6037930a809f193c4108ea11d2a03240278e8d01722f5a027c64f0c0e2084027828d0e2e03140b280d50e9a085411a8a6505be0bec17f9379060a12841e1828524720194bbb8ce081ab193c410804f0c5618a490a40c58266142413d94d70e8e18ac89540b98c9e181c74a85ff1042013c7508abd0bba36ec1ec80b91c0648b41d088690d5e4924065967b1222067472281591d3902e674a864f157a36ec10a88211d420ed43fc8c8b1c8a0f1c0808ce0805700ac40d40b7a3165512045c50f0366097ca79853b03be1b3c2bf4073a402438c08d922280c311dc207809880bf189c08b400d89be03cc26e94c1093a003430d40578e2235bc0598bec80ab059c85b4041828605ba015c98710860b1a010c0df2ba9000602a802b034e0084000804110520ebc2f485710f420b3402b83a1025a069c1118829023a0ff41fd80d50e1a5af2020c1a700420104015805f034e0ff401082cd00ae0e84411808b062601ccb6e886d11561eb417a405f834e0ff40108001277222040e9882300c202dc0628057147e052a02ac02b034e008436d805f291e015441183fd01160c4c03980570825022e16696f70116173202ac05f044602e401581a70042000409d80b30b3a01fc1fd805700a904ee01588290bd2202c11180b90db60c9406384d503da4b9c166805701760e840bf886910de21b4924889b10c629342ce923b2885017e36d802b034e008402b80410446071c09d814900be0c940a689b680bf0aec02f4149853a093c192413b8446069c02b802b0f7201fc15d83fb00ab0ff402a40d580ae167c15d807f00ab595c8404001800201544184001804200ac16683a1000204ec06a812d802a02ea06ac0550266000409680d48277015401586fb02660004096859907f6446a096c11d0e1a1d341fd911e80ab04b402a802b00021ffc37d9616825b069c41181a707fa00ac09980010e461bec03991168147028c11d405780ae0152094c5e32839046e255822f013104361bb922081f747dc851829f240902661808d58802318dc04c8011261103e63c9836281ef3404ad88b748147028c2e440f5ae5e256a076d62d219d026631c8425094501ae14587f480af048402b4055834e00b40d1802188ba140401080551046088c08086b307964ac41a887d5023a190202ac5010576208c111402187fa140436e80990576117c1ac8223004201ac02a40998dba20a404c850107fa00ac2a487ad01da190426280f500423da41fd913e81eb0c1c0dd83fb296103b601585490f5a0e8c2808239121a025c1a8896706da008444c88a912ea0bc4183846d045e200a04cc3fd005615241d1845d0ada0264179822281ab0fec391800102661bec89040d183ee221c43340c981d6094a046c44b29fe5624102407d9016298a03dc5e711e9) (ReplayFast.packedGroup 6 0x64a33941d00261a8c0d083d706fa0b2a00cc049034600dc4cb80032eee0d841b182dd01223c8c20e841f004e069c3e18421097e06cc35184430136006428c9547034a15841658163070603a4052409baeee0244791801f00e20c94aa3407186c2043c08589d501f100de0248027000607dc8c481f702ce1df40e840278642012401b80b900e2009c001816701aa0b240a480fd083a107c26084d504020c74a9386a30d4e110c0d3977701221f0c1b0836307aa0b2c04d977307da0a6a06ac149006e02e403880270092059c07e841f09aa1e2410093f501a900de0248003004e01c405c803705a604b40e1892d0bed04b6024816700e2000c01380b9006e03f4260841f04d20b4c04a814b020a085c49686a727ea28542a289bd09420682082c2d3004a282a01bc16708ce11c401b811081730c8405c40ef87ee17da05cc071000618f2038c04902ce254c34c846500e201d4334826703360fec1fe80b915c901d60a5807480e301242328699004e000c0b3814b00e201d601186170dfa1b02038c46f08ca254c0b380712f9e5352038c16708de19ac33486bd02d21194133807112a60b4c08d849f088201d41b0801f154220ac0b2813280eb00fc02d82d302365d940d0815906c101c624f8953125a01d44a8899b01de00fc02d82d300e103be00f8aa105c620ac0c88132804f000c02481670296009c07786990e0a099c30b85c70b8a008c35e829f020a01d49fa8597009a20aa082c953020a044e1fd83fd0235041614f86bd105503be19080270092059c07d4091825a07ec4df81f31f85009e0a5804902ce02fc05e899708c6107c23284c1004e000c496919c804f074cb55844103be1baa001c0490296000c08284212766044c26080bd004e074c22086ea804f04149d981130486012407780272cea0c0c210841f0122000c0a28085085e04f40d189bb0e99051605e8443089a288c1f4813d85be0d82089c1052766012420f8167023210fc22181128233052c01187052701044e082804901de009c2108463132e4bc42268a97276659d417b842102ce052c08c80f3283a007c1fd8113034206540c98247038904669d98a972cea0bdc210841d00063cb425f8993048a1c3c08c80190a3204ee0a8817c8233007c08c83cf05bd04660a58119021e05840d285c882330fa40d0826f04225d92082c04901de059c082844302924d1c07e41058092059c07780e7004619d40fb81490231039e0a580e681df059c0a5869908ca19bc01180e7893a185c79d827a804f009c0a48105000601240b3814b01fa024420f84212cea4ecc7939089274e54bc079941d28ce115c01184431452039c0a282d081cf059c16180e701dd04160248149004e059c07e80910415021601189dd039d01260a480850092023c09d40858d321b1433781432816254c97f8a92809350840a18085132e052c0828031027a19ec0249675039e06a49d3823d0292287c26f86a307fa057451c83fd0342125c0dfc36101dd05760f08a35034104f64cb92ff0f3d04164cb92ff1e5a1e7a042c99725fe050c0428aa881f7052407e40d78a3e40ba061c1df083e00c204ac09520d60c4c1019166812b025484a81ff210102560fe96ec80ef122407d4071aeca01c48d440138296077c978802300261274b4f4059828646ea017c1a70346050c3a9814902a200bc02c81790176035c55b8e9b17aa02543ea96f71c02041403b82bf130a242401889112d32442c17d8db91c86356c5458f6f2c221b9437987a10f461a1c465868b094204e406141059d16589c256902310d2356c92482fa81af00bc0d380bb045a2a741ce8c0080b303fc02c90cb18bd0166865822d073a31f2017c1a303420164017814902a6035c02c8151034e068c1e081790a1e00c406982af027a30040408adf07361f6c8498edb022a0d740be810505fa06d209ec3c10a1e0e741f088c1118608d44218bc721e202043d08a690fb5035e02c80cf005e068c0d3814907820acc5238ef32dee177c0408a8315be388c6bd8ed502ee023c15182911a01033e0d181a080b3069c0d180950346069c74d81510292143c02c817917aa5bdc11a8e0110c2033c1c882fd006202040be81b524c60412067c1a317aa069c74d8e8b095a02d44e88d5b0db60bfc0368cdf00fe02da02cc1a318be068c0d38e9b04722f52017c1a7005e0f0402c8ef3148e0aca02cc1a7005e0f040a4850f180202bc460886b15be3b6cb2e811505d609d405387211b0500be1ce815302920f041f088c1118625d443180590a1e08d40178bed0bb6598c3d0854f16ea0454526402f828600bc1ce83c107c2230402c82350346002c1844059828605240178153073a0f041f088c110d65da40a881a703460accac48adf2dee177cbd9913b037e01646bd8ed51c46029c08a87a10db605dc11d941d03ee56ec26f80f3036a0a8c24e85850c1e110421f931f12ba008a017c39d07820f8445f976902a2052406781752ae206b4287802f17f1033e1e09769073a0f844608253046a2d6a04ace951d3659645ea404583a6070c04a84730b0616240cd8044812b070c0e980950b06162428b819b0e862b9204ac2810386074c04a858703d204f4163409583361104232809503764beca724095833611047f581a3082e1a64232819f06824bec9e1815d25fa00641a180c11572)))) (q (q (ReplayFast.packedGroup 6 0xf5c011806d07ca22fc92481492aca03fc0ac80170f9a162404b93f50595025e1a993f50b1100ae0a480928047033c0a481a502862dbc5cd807f00462f5c015836101921f3c5e08eab03ae026c3f3402b819e008c5eb8b6f00fe0524015963115160332015c02317ae2e6c1e58b6f00fe052405280ff012e510c2fd87d50f42261c0158863149a0454119841d17a62af401740a5819e06940bc809b02b2131479c95a90155008e0678b9b07962dbc03f8149034e2f74036851b0f5624dc07f80a507ae056405c8363087621c43e68023293102e68d48ff12126479c16496312a5a1c8c1b58496814b2e6c5b7814306c20324abe8bc0812b048cb2c8a4d10be49240d380951b85026e0dd850f07b9025693d802e8127050c1b34085834a05f41a540758292428a038c4fd000d00de06397cf0386074c01b81ed0a1e047410e83e7087e0c42033c1c901020a2c15786c72155016e0e3890a80a3052ca0e84df129a08943f094c080930dfc30f4045873601d201fc02f1d3100de01f97eb018100b62bf92f2804f239c13640238bfe00ba00bcb31005d004e0e9822a8007000c01381490026005c022816700ee04d433684210d82546c01680371492008c0688049276641ba024c361029606841eb8497032e0b2a022c143004e05240018135002e1b1a011c3632aea046a00bc0030292050c0138077026a005c01186970eea011410c81070c6203ca022c149002e000c013802f0176060485080170101008e0a18135283e01da00bc0270292000c0a181350d7601dc336801909820c74210811d0026069c3b487832eea021400b836302364ce45724017804606cc0a5876902a21b6404289252f8a5dca009c19b0346004c02880270292000c0b380770842012403b866d0b16005c1fd8070802f01dc336951b02c2005c42781128027014401381490006059c03b8421009219b4009819b07f60ff42c587512a36046c9d980e5096e294402240518092068c3634049804e000c0714037805a0d841b18f7305a20b4c10a83d505ba2844415402d804e01fc0b39090805305248ed4027829200a40138f69034a00b40ce83d72b560ddc1c0819b2c62023c01b80030092069c0288361090e10749be8ddf2cea2aca024c027034a00a47b4802d033a0f5c0cd82d104220d848d4402d806e023c01380291ed250f421088d703ee29040329347032a066c0018149090e0124033821110560d2440980f9234d009e0a4802d004e024cb18815f006e000c02d926f0039024e12a80fe80b7023c0018037004e014453588b7090e00a40d1805b27660b240e8405b804e069c016808f00a2068c001803714d622dc13980291ed2277401186a90f9a03fc243841d0652440a028c03700a20122013c02d011e00a401b8003004e05242438a6b083a016cb1888b70a3206843a6815107fa0fec3ac80d71fd6551a03ac3a91d59016e016963102be00a450c8027011e000c01b814914d622dc7b48487083a104402d90f905a20fdc0cf8005059e08a404987e680b70a946f38de103320b945d44027811e00a4016805b090a10542c5800300ea0fec1688027017501d6016805b090a10542c5800300e30bb405d405b890a00b431b866905b2093403280bb0fc6000ca9082ec80931aec35e8074805b00b40e1808e805b00dc0e681a0805300a40478037000600b40d283d900b6066c149819d287a1084024806789ba05043b1877905c1016e014808f006e4db448d842101e2016c0a080b880b700dc047891b0842000c024402d83420ff4014c02900b600f40018037011e22dc043891b08f6107c14a8065040200b414a841f0402000c2c487f707aa4aca016c29501fe0074166964c8053016c01e8003005a00dc1e88067011e22dc043891b08f6107c0d189bb00ca073c3fb8589005207fc128887e80cf0f4402d803d0006023c45b8087123611ec0d180650fee162412580ba80b700dc0478003005a01260a48486805b00dc028802c806f059c047402d805a016c0248037052a26cc34d83d5040d00de9b684dd04f6170424e80230d2e023c24286bb020e26b405d9331033e00da02dc66909ba4db41268067052a023c35e8130806f016c125402d806e085401686692b0e272c0869756805b00dc02489dd13ea00b2024c201026100b610a86c9052a0ddc0164037807619bc07380230d2a1a6c48d8294804f084412540138b161622001c0490136107c0138013006e000c0b3814b00e2008c08c849d09be1b444cb841d08c618f4169809502ce3fac20f81df014a2544124854527922aba052c997020901c6024809b132e009c009803700061a9cbbb80ef0092026c0138013006e265c00186a72eee02442218421089a10fc351869f014a03540a8841d2a8e202c038851881ab059c0a5941d003e0414bbb809104b61e0416881a106ae58641ad40a5802620aa04dc049004e004c01b800303ee026c35384430292029424180b987fa460438b882a814b059c07e83fb03ee20ac409880b0c5e03e204dc049004e07dc009803700061994382809b23021a14241409b925a25440b381f10386266c41583fd035500de34c84650685004e013804902ce004c23281408027009c0248037083e006421f86a7002500660a58023093a1552009c049034600dc4cb80032eee0d84791841d083e009c21081670296) (q (ReplayFast.packedGroup 6 0x50e410a83eb29ae5cec3e4829f2b59034e0a182a881a3050c0a49210819f070c0ad96348187071c06140cd8ff21b32064c1510a3901961eb82f080c7018c03282f0801b052c00640c382ce0afa060c00703790136003804c8173070c0fc40b7800e0c8a055c007065502960e480d28143071c4e14099829a10c2049c1c72cb90246003858a811f06eca79408b8296185a043c0070d8102160038cd680e7001c68d406f800e2df2036c00719cd01a60038d0c805f00bc7784061805e360202ec02f1ccd01560178dda80a300bc5ff404b805e3bf2024c00705a5011e00386c680671f9c019403b82ce11fa016c1510bfe1cc43718abd27622d5c5cd80cb07b2067409c802d078e2f0426280ff1222261c431892b16dd00b60808b6e80032f54478884512ea2624398944700020d94a4f8bdc80031fe4972895505ae0c1c422898911e222a4951944728de2af448887cd0f9e0d941b68b57173603fc000817917ae50e45d785092dfd0096398912a80471f5490c40219f4e428a00cc7170445005e393872b11fa18d416d8790801f050c9084009aa62496a003c1a3034206940bc806f000e005c0a18149001e0b0c004960b0e1e09c40bb89cb0e8a283402580bd02220df420f943300da008a004c017001e0854161815302920f640d3806f000e050c004813501fa062c983844100320bfc0c283630d6a011c0ed4019802e085416183d9034a05e43b2825f0dfe0a5caec830d0b71002600b821505860f640d28179229e4f840169347010e062c983825b0092002414c974b04bd003e0a4814306ce0064017800f01fe17e40a98149002e0f640038143004604e40c98155029e00b4219844f125a45e49788021004a190c1ab85030a32108c21c80790a8e05ba011c01707b200ea00cc00f0292005c1ec8019004600ee17880e1005a24b4979879c804705240378007002e064c0aa802d125a008a016c06f000e050c41c8134804705541ec8143089e45e4978829500420d5c3be82692d7653aa00cc7e706c203fc0a182a6801f052400b83d9034a069c03780070286003cb18963d013654b400c8361004614b401682f1094206c453580f1087e1d943be95d90906191402e402d829201bc00380170286064ca1e8a6b007a25440fb87650efa0a52011c00700320d84007963d02a6052403780170286008c0c98157287a4d1c535803d12a215f401287650ee20cb2012c3d9034a05e414d853106f60e3c051402386c258c40d2809b2c7a005c0378143094206c401e803b004a0264076812515661dda00cc00f2c6206940a4809b2a5a58f40a98179034e01bc0038017028613140ac80e112364d1c535803d087e008c00c8387004a00b4391831505060a3c3c4402d80de005c0a185b90cfa0c6c0ef82a1076e530402e80ed068a090488640258efa002c8d44023923600f40a184db01e201a4a60826b0b7100660078017098a03849a3891b034a052404d963d034e0064011800b03aa4322011c03d2c6254b4b1e814300c216ec00585228033003c262891b007a005c070934702b206940a4809b2c7a069c0378143053a0a0c3be80230f9a02142078073217e430c0fa8776801f054c0a4801707b205e40d3806f000e050cb55813501fa110400c80c700a213140ac80df008e0d8c007802500461f342bd802d04fa0154042c33d058a25ec0ea405580aa3d6c17c402d80de050c0638135002e0f640d28179014200b4048816b1eb10096003814300de04d422080fd02b2005c26280df06c6003c141833f146a4df40129764808f131406f8159028603f409a817905d2011c2dc827f050e0a0c1478789011645ea028c0c700de050c07e93b3026a0d844a8977702d6434200cc06f0286052407e93b3000e04d422096ab02a606940bc81a7002e107c0618421083a0774036817d286606d400f8051001a0064173895d06c2254408a81332eee57ac1ca8137053a021446083e516de0e5c6749611192d02164358975010a2dfc9078b76810b09d4107406f83421e0c0a480538286002c8dd4007802e050c047814903420f64003806f00ee19b4a0f86430d361e0c02980170292001c0d083d900de023c0a180770326038404280ff0d2e1a6c01182ec810b19b43ba820d0b121a5c036406fa8ae4c3403782f0800f05240a181a1002e0f64047813525fe001c18f81930d461e7404940078342005c1ec8143011e052409a80a5000e00c407e81a705e213140ab857d010a0d8408f9308814b1dac51c82f080d3023c4cb8069087e09340d981f680db170419b402386c20f5c1654017819e066c04b8023002e033c0a18149034e01b4bb6802f014a32ac65d887b2c9632cc15f8cae814b17fc55e927b01b61cfc4c2898d065e21ac464836922be02bc6748ce1057e337204bc1490102023c04ac1432145008e0a480cf00da01fc011808f0521008e01180172b16230443596411186218c45f92490736033c036887b034e293408a8095005e03d493d8de32cbe374a04ac0170046562c460886b2c8225d445f839b02e61d4cac4844b29fe1ea43d1802f005749241e085ff103a06b43a04023802e025403f8017019e05240d3806d0056262442a8143005e5674011408d92ea21ac22587a3011900ae03f8017019e050c0a481a700da00bc93d80239b8636ec15f8db7016a02da00bc0cf0056) (ReplayFast.packedGroup 6 0x2bc086401180120064009810d0bb20044430886b13fe48b407280f1051a1edc00d40118026002408681230021004e00c8009006a03c44e08005024e03c40a6825302f22a7405783c10efe03e445f88c315be1fac2d0924910c60394053947902a20a3438b823b0fae070c0fb87c9020e10840094035803200243ae83c115be039414687b7007d0066004803507360064078875d0216290c2d085dd153a5e8407280f90f9a260401fc00300d1006600c89c1021500d6004810d029e048c03a81868013002406f401981660ac4328400980da03c4090803f00120e6c28d801900f603942ee80b52c822b7cb9f8a4310de21b41b682b711d622ac1778061006a12ba03dc03b014e0f043f5403b883a059c0e38388803301b40d0803b07ae00fc0e3807b01ca059c20e871713d60064531849f050a0df409782f102f65cd203dc1a100da03c400485dd00165cfa036c03b034200fc00480df019a050c03680718f7e096436881c7083a29f4465807b04364a7a01dc00900da00fc004839b083a01c4b3388c1118621ac4318843010a02ec01d80de810b57dc53b81150f4208ca038c03f018601c400481111092060a038c03f038e002407896f700e2059c20e8087022207640018084810f0eec4b587eb1182029c454855900f501c6004806d9352039201fc009073602040d0810300630abc0e480a506c2424a004c149001202040188021007d00c6002803101ea05e40dd82af0392143c077806d02a612e4851406d839201c2004c1c70012030c20e80e103b2006e001806c801300140e380f501ca177405a8009017617ec3ea801b01e25d64130825d10de21b40878139108601943fa80cb0d562ab401f401b810e038400480bb01ca5b2c3df83b30db6006c08a96b710de23ac0c7803e803700140e380f502f2154413184230a0607bc08783d705ba006a043c0e5016a17740e3962710de21cc475897f08961e8404381150aa21044257803e810f589c03ac86d10c60046526806c8013037c00280e5001203d40bc81bb0a1e03bc249801110da22ac43788eb10d2492405a85dd00ea5b2c07883a1024200fc257927b082203cc10983d90f42203cba980a280eb1b6c25a81b88023589cbac96b701c2081407840058312068403a8011033e021c0608005011a0394155807f00e60014043808d01ca03041d483cd2825023604380c1000a03640ba84a5079a15d4952873b0e6e21dc06283a908360232062c00501b24a0c05d83fd07f64c4c3e696af02ce01d40cf808703120444067813727162b9203ac0c5000a03640c485ad00e9031604380c1000a01e40cf80d90c020f342ba9283262621dc05d87cd10d6031407881212dee5b641188105027204f2062c00501b2030403c82ab250602ec0e1819f01a2026c06240d1800a03042ba887710d60364b5780dd033e021cb2c95610222038c42d80ec818b0014060857510ee036495287370e76021c08d808d0209030604380c5018203a2062c005010e15d492788bf2b1601ba060c0050312021c0a080d92d5e044c1ea92a50e4a0f34300806f0cba0c1c42d81e6810f03ac00240758292050c881405d883a1eec04d80c0809b050c03a404b85160342020c155010d00160208051009a012c02082c5000a2fe44898b74800b012c020804d060e1bb416287ff21960174002897300ce52344018a2b17d90176924924f21965b34aa7800502721f34113404d831206840208051009a0f245d0404d858201040288f35178e216c5ba804d0d660aec35f404b85ea012a007c28b0292003a02ac6cf0231012e06f8041033e3002020c0c50096071c02a82f50082360c05990cb000a143c0928d0710a25362025c2f50082012c0ab80c48083031438c80552dee056c03080f12b1212b443680e510c6030c04080410cce01720adc05505ea0314ac296d11ade030c0abc067219600120a8c08102e1031602a82f5018a0544ab0886d10e6218c4bf91f1024629346834151acb2360a062c02f1af6561477940838292050c86c4055a77a0bd40418305018a01541e88215058209e479a93051cd221a442d922d1c55015602a8157009501560ab80e5077a0152062c03f1d165b4474d40838e32067c041804b219659640a880ba810705240cf815b02ce0fec1fe83ef02ae020c0cf81891e6a09e4b408e6903c6079413b81e7110603120abc3c902ad056e145800f808e003a0abcddd219659646eb82391ba9054611c802e828b0d3c15e814480e3011c038413b8afa04ec0da40d3809e3572010c0ff028602042ab802101a500263fc80de800f001c004409b82a2026a038c00700e1019e003806682ab001c1984153800e095a022c0070089053e00381ca8297001c0db4145800e08fa051c1510145050600381ea8067001c0194127800e049a09ec151099502260a8808882630544a19412d82a214da092c1512ae1047e003893e8237001c5964119800e1c72089c007179904460038e7a821f001c725410d800e3a82085c0071b0d041e0038e6c820b001c7834101800e301a07cc0071dfd03d60038c6281e7001c6e040f1800e0632077c1510b9103b60038d9281d3001c5ed40e7800e3052072c007064d038e0038dee81c3001c75640df800e20aa06dc007064e0ab46db4037806e597a06bc0bf017a007c0da963481ab1fe40b3828d076a))) (q (ReplayFast.packedGroup 6 0x3fc000800b80165592004c007038e026c0028003000e068400087f902f206ec28780ef038e003418382b107ca22fc92480112d960024388805721f60392004c005060e0ac40d08857019613140a180088023023c02a400d8286001c0dd80030342143c1da87f902f203bc0e3800d0022476a006c003000e0024b65809d0d3a06fa004c35d23b5000e0d08179000e006406f80030036003400940038006006400380df001204540e381a1083a059c00280ff002e05c40b695f700f204e411b811d087210bc0324003800e006420e81c701be0764001800516dd006600381a10102006401880ff000a559415e80510292008200cc007000a03a403380ff0faa01ac4b2924925462f52008c50f0376004411383390666028a008c33b066a028a003c0df000a001c008800197a603a45ea80010059001e00281a1000e0054005836100de559403f80ff12e2211a00ac143005100460a4800b00b2004414680488023001400880150f6e000c5b7401580220524284813306c6446a008c0970022005428a80030032139445f88c107824924435944701ed0066002806e802b3dcc3fc814d000a03bc00a958b09ca01ba00ac0110292068400288bf2492001c02883c1002a5942003c14302920af400340158f9a1f5ca608159046d001e3fc8006802303fc0088015117d001e014800700b1004607f81491ee6068400284e507ca04040088fc1046d005e42f8015a49251ea008c3d7028a0ac406a8306800b0074002400982ce071c20e809300fa1542002c005003201e4008802b01fe037c0048015074204840d7817110c221ac0bf8275014e00ec06940098032005cb1e80090105005e06f802b01fe004400c80050342005c004828d009e1e845028186802f059c0e3841d00e229f43df803b019a29b41199323019200ca004c0df00220014053803b0166029c06f8011000a059c00c802b01fe00240d080171aba048c01f8fc10272351c1eb8065019a018c04f862f004a356a00bc005005603fc06f828d003e013a00ac005002200ac07f80df0012005c7018015014e02cc69a828d003f1e840208026802f059c07f81c71c021f543989219023e485200ac01900f2380c2849074800b007c01580ff153a005406f801900f2013c0918005111627fa002c005005603fc06f8015009e06bc3fc800918ba37fc0bc85fb007e3f0409c8e4100ca0334a1c80cb041236dc06d86e8802b006400a914f0105005600280b1015202d400c8079005603fc004801d15620ae42fd87d5004637fc090825d038205c40a3813f0b46217c430883f249224441d080150f5e005a011c02b01fe1f5406f801d0022071c00c802f007204ac01187e726462674720402382f2008a017c0df0f7e05e400e8011038e006401580ff04c608cc2818513007a07bc720802387ae0b7403184e2803b00ac0c14019805603fc01a822d006a0074008802b01fe037c00c8023051a00dc3d08027009d008e00c8035034205e4008802b01fe037c3fc802f016a010c01580ff005e00740a180a7026a1ef418c8022805f037c0d08179003a004401580830292050c35a802e8087071c02781af22be3f046ff88691c8250e492496991b6d006600c801f818e007c0414019806a0074008802b01fe059c00c85d9024614148af886910da241c48196fb0822045c21985fb11490066008801d003200de0b3805a8033002400c804919c201fc0a49084806b0e6c00e8011006a059c01b8041014e03ec008802b01fe037c208841d05ca013a020c0df051a1e84008839b06ca00ac07f803b009e17640919470806f0e941cd8365005603fc00489e5192d00d61cd804d00fe337401581a102f2007400880df016a020c0638af12e4200d40e3837505aa1f9c97983d70212028409a835509c60d1c1784035805603fc05a808307360e5400e80df006e1f5401a403795e20264979805f021100d606f8035018e191c0278123028644b201ac14921cd00760a180110056037c00e8035038e047434c821f0082348201ac1a1003a1aac01580ff01be002454e8035005603fc0d786ab01be00242fd8fc1006e3804721816507ae0334104803f0272019406583171b720a240488870807f1f542fd9487061e4b441b294b8806f1f544ab92a2806b013c74a80190faa4ac200ec1a1002200ac06f8179003a00be3fc81491a421ef40178af1049e0ed4a6a822f00860264898812c803b00ac10f80ff0326052403b801d0cda0242017c0c7003e4362015c0090056012c01580468017001400580aa8057068401581c300a500ae06f81430ff2001c0e191da803f02d405983010a51006e0e1809a80330af415a8d5c802700dc01d4011801e0022006c3b50022059c17981c30e2e0a343fc80130842003409897c50031003600681290369006620f842102ce070c05e8131036a145c28a80b903d2035c05687e48027059c17981c30e2e0a343fc81f7011601dc21c80fd017a02fc220813b04ca0a7c00f813312ba1f22008c16703860172004c00900220064009801b020a26bc085401b8bb256c4439897f2aa2290c076401980220024086965901c1004e11080130022011400481730032041405b85df07ca22fc460886b12ea552ca7f96630f461ea4015802e803356c40918873149a25fcaa8807280270044022800910c2218c43588c322be) (q (ReplayFast.packedGroup 1 0x2c074800f0003000c0d08007000a0024000800d09ca22fc92483c121f6052a006c0e700a20e742ff9535045a5e84089830b01fd002600180050012) (ReplayFast.packedGroup 0 0x83fb0029000600381bb0002020400180ff0392022404a4003800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38341 : (runProg 6 (evenMask 217) (s38341,get4 s38341 0) p38341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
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
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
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
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h28 h40 h44 h60 h63 h64 h72 h76 h78 h80 h84 h103 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s38341 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3179 u61 61) u64 64),(R Z6538 u40 40),(R u1 Z5 1)⟩,⟨Z1005,(R Z4222 u103 103),(R Z7748 u44 44),Z1005⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5170 u78 78) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2397 45),(R Z5600 u103 103),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u12 (R u8 Z159 8) 12),Z3489,(R Z6818 u28 28),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1179,Z4426,Z1179,Z1179⟩,⟨Z1862,Z5293,Z1862,Z1862⟩,⟨(R u49 Z2576 49),Z5710,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z406,Z3708,(R Z7138 u44 44),Z406⟩,⟨Z1343,Z4603,Z1343,Z1343⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z5390 u84 84) u103 103),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2768,Z5841,Z2768,Z2768⟩⟩,⟨⟨(R Z693 u16 16),Z3880,(R Z7550 u44 44),(R Z693 u16 16)⟩,⟨(R u93 Z1489 93),(R Z5088 u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2235,(R Z5484 u103 103),Z2235,Z2235⟩,⟨(R u128 Z2883 128),Z6184,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 Z3304 128),(R (R Z6602 u40 40) u44 44),(R u65 Z32 65)⟩,⟨Z1095,(R Z4277 u84 84),(R Z7810 u40 40),Z1095⟩,⟨Z1751,(R (R Z5200 u84 84) u103 103),Z1751,Z1751⟩,⟨(R u80 Z2476 80),Z5623,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R u65 Z233 65),Z3540,(R Z6849 u44 44),(R u65 Z233 65)⟩,⟨Z1205,(R Z4484 u103 103),Z1205,Z1205⟩,⟨(R u109 Z1917 109),(R Z5322 u84 84),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2614 113),Z5734,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u12 Z471 12),Z3760,(R Z7245 u28 28),(R u12 Z471 12)⟩,⟨Z1360,(R Z4642 u103 103),Z1360,Z1360⟩,⟨Z2154,Z5420,Z2154,Z2154⟩,⟨Z2785,Z5968,Z2785,Z2785⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R Z4134 u78 78),Z7625,(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1506 29),(R (R Z5107 u78 78) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2297 45),Z5515,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2946,Z6352,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3328,Z6676,(R u65 Z67 65)⟩,⟨Z1125,(R Z4338 u103 103),Z1125,Z1125⟩,⟨Z1800,Z5231,Z1800,Z1800⟩,⟨(R u113 Z2511 113),Z5654,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3615,Z6959,(R (R Z294 u72 72) u78 78)⟩,⟨Z1229,Z4528,Z1229,Z1229⟩,⟨Z1957,(R Z5343 u84 84),Z1957,Z1957⟩,⟨(R (R Z2676 u84 84) u124 124),Z5768,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u12 Z517 12),Z3810,(R Z7350 u28 28),(R u12 Z517 12)⟩,⟨Z1396,Z4694,Z1396,Z1396⟩,⟨Z2177,Z5438,Z2177,Z2177⟩,⟨Z2810,Z6016,Z2810,Z2810⟩⟩,⟨⟨Z908,(R (R Z4158 u78 78) u103 103),(R Z7663 u40 40),Z908⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5127 u78 78),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2322 109),Z5538,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2992,Z6426,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3433,(R Z6753 u28 28),(R u1 Z104 1)⟩,⟨Z1147,Z4376,Z1147,Z1147⟩,⟨Z1845,Z5262,Z1845,Z1845⟩,⟨(R u49 Z2528 49),(R Z5680 u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z343,Z3653,(R Z7014 u40 40),Z343⟩,⟨(R u93 Z1287 93),Z4567,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1975,(R Z5366 u84 84),Z1975,Z1975⟩,⟨Z2738,Z5802,Z2738,Z2738⟩⟩,⟨⟨(R Z561 u76 76),Z3835,Z7509,(R Z561 u76 76)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5068 u78 78),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R Z2211 u44 44),Z5459,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R Z2866 u40 40) u64 64),Z6088,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z962,(R Z4176 u78 78),(R (R Z7709 u28 28) u40 40),Z962⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z5149 u78 78) u103 103),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2356 109),Z5568,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3045,Z6480,Z3045,Z3045⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3183 u61 61),Z6552,(R u65 Z20 65)⟩,⟨Z1042,Z4231,(R Z7771 u40 40),Z1042⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5176 u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2421 109),Z5606,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3500,Z6825,(R (R Z189 u72 72) u76 76)⟩,⟨Z1186,Z4442,Z1186,Z1186⟩,⟨Z1866,Z5301,Z1866,Z1866⟩,⟨(R u49 Z2586 49),Z5715,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3718,(R Z7156 u44 44),(R u65 Z440 65)⟩,⟨Z1347,Z4616,Z1347,Z1347⟩,⟨(R u45 Z2090 45),(R Z5397 u84 84),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2773,Z5853,Z2773,Z2773⟩⟩,⟨⟨Z724,Z3884,(R Z7571 u44 44),Z724⟩,⟨(R u93 Z1494 93),(R Z5093 u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2239,Z5494,Z2239,Z2239⟩,⟨Z2889,(R Z6204 u40 40),Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u128 (R (R Z3311 u124 124) u127 127) 128),(R Z6616 u40 40),(R u1 Z37 1)⟩,⟨Z1108,(R Z4288 u84 84),(R Z7828 u44 44),Z1108⟩,⟨Z1759,(R Z5206 u84 84),Z1759,Z1759⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z5628 u103 103),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨(R u8 Z249 8),Z3564,(R Z6859 u40 40),(R u8 Z249 8)⟩,⟨(R u8 Z1209 8),Z4500,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1941,(R Z5328 u84 84),Z1941,Z1941⟩,⟨Z2626,Z5743,Z2626,Z2626⟩⟩,⟨⟨Z478,Z3764,(R (R Z7265 u40 40) u44 44),Z478⟩,⟨(R Z1382 u28 28),Z4655,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R Z2159 u44 44),Z5424,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2791,Z5980,Z2791,Z2791⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4138 u78 78),(R (R Z7636 u28 28) u44 44),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1510 29),(R Z5111 u78 78),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2303 45),Z5522,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z2957 60),(R Z6372 u40 40),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3339,Z6684,(R u65 Z71 65)⟩,⟨Z1133,Z4345,Z1133,Z1133⟩,⟨(R Z1813 u103 103),Z5241,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2515 113),Z5658,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3619,(R Z6975 u44 44),(R (R Z299 u72 72) u78 78)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4535,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1963,(R Z5347 u84 84),Z1963,Z1963⟩,⟨(R (R Z2680 u84 84) u124 124),Z5774,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u12 Z522 12),Z3818,(R Z7378 u44 44),(R u12 Z522 12)⟩,⟨Z1404,Z4703,Z1404,Z1404⟩,⟨Z2182,Z5444,Z2182,Z2182⟩,⟨(R Z2835 u127 127),Z6036,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z929,(R Z4162 u78 78),(R Z7671 u44 44),Z929⟩,⟨(R u29 Z1567 29),(R Z5132 u78 78),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2328 109),Z5549,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z2996 u124 124),Z6440,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3451,Z6794,(R u65 Z118 65)⟩,⟨Z1155,(R Z4390 u103 103),Z1155,Z1155⟩,⟨Z1849,Z5270,Z1849,Z1849⟩,⟨(R u113 Z2549 113),(R Z5685 u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3672,Z7029,(R (R Z350 u72 72) u103 103)⟩,⟨Z1304,Z4575,Z1304,Z1304⟩,⟨Z1996,(R Z5371 u84 84),Z1996,Z1996⟩,⟨Z2747,Z5809,Z2747,Z2747⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z3860,(R Z7517 u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1470 29),(R (R Z5074 u78 78) u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2217,Z5466,Z2217,Z2217⟩,⟨(R u128 Z2871 128),Z6122,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R Z984 u84 84),(R Z4184 u78 78),(R (R Z7716 u28 28) u44 44),(R Z984 u84 84)⟩,⟨(R u80 Z1638 80),(R Z5153 u78 78),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2361 109),Z5575,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3049 u124 124),(R Z6500 u28 28),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 Z3198 128),(R Z6572 u40 40),(R u65 Z24 65)⟩,⟨(R u29 Z1057 29),Z4246,(R (R Z7797 u40 40) u44 44),(R u29 Z1057 29)⟩,⟨Z1712,(R Z5183 u78 78),Z1712,Z1712⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5612,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3510,(R (R Z6831 u28 28) u40 40),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1195,Z4451,Z1195,Z1195⟩,⟨Z1870,(R Z5313 u84 84),Z1870,Z1870⟩,⟨(R u49 Z2590 49),Z5721,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3733,(R Z7216 u28 28),(R u65 Z452 65)⟩,⟨Z1352,(R Z4625 u103 103),Z1352,Z1352⟩,⟨(R u109 Z2115 109),(R Z5403 u84 84),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2777,Z5886,Z2777,Z2777⟩⟩,⟨⟨(R Z748 u16 16),Z3946,(R (R Z7580 u28 28) u40 40),(R Z748 u16 16)⟩,⟨(R u93 Z1498 93),(R Z5097 u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2270,Z5501,Z2270,Z2270⟩,⟨(R Z2916 u61 61),Z6220,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u128 (R (R Z3315 u124 124) u127 127) 128),(R Z6636 u44 44),(R u1 Z42 1)⟩,⟨Z1116,(R Z4299 u84 84),Z1116,Z1116⟩,⟨Z1763,Z5215,Z1763,Z1763⟩,⟨(R u49 Z2493 49),Z5636,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u8 Z258 8),Z3572,(R Z6894 u44 44),(R u8 Z258 8)⟩,⟨(R u8 Z1215 8),Z4517,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z1947 u40 40),(R (R Z5332 u84 84) u103 103),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u60 Z2645 60),Z5754,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3771,(R Z7312 u40 40),(R (R Z507 u76 76) u78 78)⟩,⟨Z1388,Z4660,Z1388,Z1388⟩,⟨Z2164,Z5429,Z2164,Z2164⟩,⟨(R u63 Z2795 63),Z5992,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4143 u78 78),(R Z7640 u28 28),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),(R Z5117 u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2313 109),Z5527,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z2962 60),Z6392,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3392,Z6721,(R u1 Z90 1)⟩,⟨Z1138,Z4351,Z1138,Z1138⟩,⟨Z1818,Z5248,Z1818,Z1818⟩,⟨(R u113 Z2519 113),Z5667,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z304 8),Z3635,(R (R Z6985 u28 28) u44 44),(R u8 Z304 8)⟩,⟨(R (R Z1252 u72 72) u84 84),Z4546,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z1967,(R Z5354 u84 84),Z1967,Z1967⟩,⟨(R u113 Z2714 113),Z5781,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z551,Z3824,(R Z7490 u28 28),Z551⟩,⟨Z1409,(R Z5058 u78 78),Z1409,Z1409⟩,⟨Z2186,Z5449,Z2186,Z2186⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6060 u28 28),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z933 u84 84),(R Z4166 u78 78),(R (R Z7690 u28 28) u44 44),(R Z933 u84 84)⟩,⟨(R u93 Z1581 93),(R Z5138 u78 78),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2332 45),Z5555,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u60 Z3002 60),Z6456,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3456,Z6800,(R u65 Z128 65)⟩,⟨Z1169,Z4401,Z1169,Z1169⟩,⟨Z1853,Z5275,Z1853,Z1853⟩,⟨(R u113 Z2553 113),Z5693,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3682,Z7066,(R u8 Z356 8)⟩,⟨(R Z1329 u28 28),Z4584,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R Z2002 u40 40),(R Z5376 u84 84),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2751,(R Z5819 u103 103),Z2751,Z2751⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z3868,(R (R Z7539 u40 40) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1475 29),(R (R Z5078 u78 78) u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2221,Z5474,Z2221,Z2221⟩,⟨(R u128 Z2875 128),(R Z6140 u40 40),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z990,Z4200,(R Z7725 u28 28),Z990⟩,⟨(R u80 Z1644 80),(R Z5159 u78 78),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 Z2383 45),Z5589,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R Z6508 u28 28) u44 44),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6588,(R u65 Z28 65)⟩,⟨(R u93 Z1077 93),(R Z4270 u84 84),(R (R Z7801 u40 40) u44 44),(R u93 Z1077 93)⟩,⟨Z1736,(R Z5194 u84 84),Z1736,Z1736⟩,⟨(R u80 Z2468 80),Z5618,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨(R u65 Z221 65),Z3528,(R Z6837 u28 28),(R u65 Z221 65)⟩,⟨Z1199,Z4464,Z1199,Z1199⟩,⟨(R u45 Z1886 45),(R Z5317 u84 84),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2604 113),(R Z5728 u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u12 Z462 12),Z3741,(R (R Z7240 u28 28) u40 40),(R u12 Z462 12)⟩,⟨Z1356,(R Z4631 u103 103),Z1356,Z1356⟩,⟨Z2133,(R Z5410 u84 84),Z2133,Z2133⟩,⟨Z2781,Z5954,Z2781,Z2781⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4125 u78 78) u84 84),(R Z7597 u40 40),(R u80 Z758 80)⟩,⟨(R u29 Z1502 29),(R Z5103 u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2291 u76 76) u124 124),Z5511,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u113 Z2933 113),Z6272,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3319,Z6656,(R u65 Z63 65)⟩,⟨Z1120,Z4320,Z1120,Z1120⟩,⟨Z1783,Z5225,Z1783,Z1783⟩,⟨(R u113 Z2507 113),Z5643,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z267,Z3591,Z6947,Z267⟩,⟨Z1219,(R Z4522 u103 103),Z1219,Z1219⟩,⟨Z1951,(R Z5336 u84 84),Z1951,Z1951⟩,⟨Z2651,(R Z5762 u103 103),Z2651,Z2651⟩⟩,⟨⟨Z512,Z3794,(R Z7336 u44 44),Z512⟩,⟨Z1392,Z4675,Z1392,Z1392⟩,⟨Z2171,Z5434,Z2171,Z2171⟩,⟨(R u63 Z2802 63),(R Z6004 u44 44),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z883,(R Z4151 u78 78),(R Z7653 u44 44),Z883⟩,⟨Z1553,(R Z5121 u78 78),Z1553,Z1553⟩,⟨(R u109 Z2317 109),(R Z5534 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2982,Z6412,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3399,Z6726,(R u1 Z100 1)⟩,⟨Z1143,Z4362,Z1143,Z1143⟩,⟨Z1834,Z5254,Z1834,Z1834⟩,⟨(R u49 Z2524 49),Z5674,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 Z309 8),Z3644,(R (R Z7009 u40 40) u44 44),(R u8 Z309 8)⟩,⟨(R u29 Z1260 29),(R Z4559 u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1971,(R Z5361 u84 84),Z1971,Z1971⟩,⟨Z2731,(R Z5791 u103 103),Z2731,Z2731⟩⟩,⟨⟨Z557,Z3829,(R Z7501 u28 28),Z557⟩,⟨Z1440,(R Z5063 u78 78),Z1440,Z1440⟩,⟨Z2203,Z5455,Z2203,Z2203⟩,⟨Z2847,(R Z6074 u44 44),Z2847,Z2847⟩⟩,⟨⟨Z954,(R Z4172 u78 78),(R Z7699 u28 28),Z954⟩,⟨(R u93 Z1593 93),(R Z5142 u78 78),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2336 45),(R Z5561 u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u60 Z3009 60),(R Z6466 u44 44),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨Z141,Z3463,(R Z6810 u40 40),Z141⟩,⟨Z1173,Z4406,Z1173,Z1173⟩,⟨Z1858,(R Z5287 u103 103),Z1858,Z1858⟩,⟨(R u113 Z2557 113),Z5700,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3688,(R Z7111 u44 44),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1336,Z4593,Z1336,Z1336⟩,⟨Z2073,(R Z5383 u84 84),Z2073,Z2073⟩,⟨Z2757,(R Z5828 u103 103),Z2757,Z2757⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3876,(R Z7543 u40 40),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1485 93),(R (R Z5082 u78 78) u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2225,Z5479,Z2225,Z2225⟩,⟨Z2879,Z6156,Z2879,Z2879⟩⟩,⟨⟨Z996,Z4212,(R Z7742 u40 40),Z996⟩,⟨(R u128 Z1650 128),(R (R Z5165 u78 78) u103 103),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u45 Z2393 45),Z5593,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6520 u28 28),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3180 u61 61) u64 64),(R Z6540 u40 40),(R u1 Z11 1)⟩,⟨Z1008,(R Z4223 u103 103),Z7761,Z1008⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5172 u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z5601,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨(R u8 Z160 8),Z3495,(R Z6821 u40 40),(R u8 Z160 8)⟩,⟨Z1180,Z4436,Z1180,Z1180⟩,⟨Z1863,Z5294,Z1863,Z1863⟩,⟨(R u49 Z2577 49),Z5711,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3710,(R (R Z7145 u40 40) u44 44),(R u1 Z408 1)⟩,⟨Z1344,Z4607,Z1344,Z1344⟩,⟨Z2083,(R (R Z5391 u84 84) u103 103),Z2083,Z2083⟩,⟨Z2769,Z5843,Z2769,Z2769⟩⟩,⟨⟨(R Z694 u16 16),Z3881,Z7559,(R Z694 u16 16)⟩,⟨(R u93 Z1490 93),(R Z5089 u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2236,(R Z5486 u103 103),Z2236,Z2236⟩,⟨(R u128 Z2884 128),Z6188,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 Z3305 128),(R (R Z6604 u40 40) u44 44),(R u65 Z34 65)⟩,⟨Z1096,(R Z4280 u84 84),(R Z7818 u44 44),Z1096⟩,⟨Z1753,(R Z5201 u84 84),Z1753,Z1753⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z5625 u103 103),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨(R u65 Z239 65),Z3543,(R (R Z6856 u40 40) u44 44),(R u65 Z239 65)⟩,⟨Z1206,Z4492,Z1206,Z1206⟩,⟨(R Z1920 u103 103),(R Z5323 u84 84),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2615 113),Z5736,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u12 Z472 12),Z3761,(R Z7246 u28 28),(R u12 Z472 12)⟩,⟨Z1376,(R Z4643 u103 103),Z1376,Z1376⟩,⟨Z2156,Z5421,Z2156,Z2156⟩,⟨Z2786,Z5974,Z2786,Z2786⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R Z4135 u78 78),(R Z7633 u28 28),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1507 29),(R Z5108 u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2298 45),Z5516,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z2947 60),Z6356,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3333,Z6680,(R u65 Z68 65)⟩,⟨Z1127,(R Z4340 u103 103),Z1127,Z1127⟩,⟨Z1801,Z5233,Z1801,Z1801⟩,⟨(R u113 Z2512 113),(R Z5655 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3616,(R Z6964 u44 44),(R (R Z295 u72 72) u78 78)⟩,⟨Z1231,Z4529,Z1231,Z1231⟩,⟨Z1960,(R (R Z5344 u84 84) u103 103),Z1960,Z1960⟩,⟨(R Z2677 u84 84),Z5769,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u12 Z518 12),Z3813,(R Z7354 u40 40),(R u12 Z518 12)⟩,⟨Z1400,Z4695,Z1400,Z1400⟩,⟨Z2178,Z5439,Z2178,Z2178⟩,⟨Z2817,Z6020,Z2817,Z2817⟩⟩,⟨⟨Z926,(R (R Z4159 u78 78) u103 103),(R Z7668 u44 44),Z926⟩,⟨(R u29 Z1564 29),(R Z5128 u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2323 109),Z5540,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z2993 u124 124),Z6428,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3434,Z6761,(R u65 Z115 65)⟩,⟨Z1148,Z4378,Z1148,Z1148⟩,⟨Z1846,Z5264,Z1846,Z1846⟩,⟨(R u49 Z2530 49),(R Z5681 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3656,(R Z7016 u44 44),(R Z347 u72 72)⟩,⟨(R u93 Z1292 93),Z4568,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1976,(R Z5367 u84 84),Z1976,Z1976⟩,⟨Z2742,Z5803,Z2742,Z2742⟩⟩,⟨⟨(R Z562 u76 76),Z3854,(R (R Z7514 u28 28) u40 40),(R Z562 u76 76)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5069 u78 78),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R Z2212 u44 44),Z5460,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2867,Z6092,Z2867,Z2867⟩⟩,⟨⟨Z979,(R Z4181 u78 78),(R (R Z7710 u28 28) u40 40),Z979⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5150 u78 78),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2357 109),Z5570,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6484,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3195 128),Z6556,(R u65 Z21 65)⟩,⟨(R u29 Z1044 29),Z4234,(R Z7772 u40 40),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5178 u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2435,(R Z5609 u103 103),Z2435,Z2435⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3505,Z6826,(R (R Z190 u72 72) u84 84)⟩,⟨Z1190,Z4446,Z1190,Z1190⟩,⟨Z1867,Z5303,Z1867,Z1867⟩,⟨(R u49 Z2587 49),(R Z5717 u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3719,Z7165,(R u65 Z441 65)⟩,⟨Z1348,(R Z4622 u103 103),Z1348,Z1348⟩,⟨(R u45 Z2096 45),(R Z5398 u84 84),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2774,Z5855,Z2774,Z2774⟩⟩,⟨⟨(R Z745 u16 16),Z3885,Z7572,(R Z745 u16 16)⟩,⟨(R u93 Z1495 93),(R (R Z5094 u78 78) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2240,Z5495,Z2240,Z2240⟩,⟨Z2893,(R Z6208 u44 44),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u128 (R (R Z3312 u124 124) u127 127) 128),(R Z6620 u40 40),(R u1 Z38 1)⟩,⟨Z1111,(R Z4293 u84 84),Z7835,Z1111⟩,⟨Z1760,Z5209,Z1760,Z1760⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z5630 u103 103),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨(R u8 Z250 8),Z3566,(R Z6863 u44 44),(R u8 Z250 8)⟩,⟨Z1210,Z4506,Z1210,Z1210⟩,⟨Z1943,(R Z5329 u84 84),Z1943,Z1943⟩,⟨Z2628,Z5745,Z2628,Z2628⟩⟩,⟨⟨Z495,Z3765,(R Z7268 u40 40),Z495⟩,⟨(R Z1383 u28 28),Z4656,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R Z2160 u44 44),Z5425,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u63 Z2792 63),Z5984,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4139 u78 78),(R Z7637 u28 28),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1527 93),(R Z5113 u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2305 45),Z5523,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u60 Z2958 60),Z6378,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨Z87,Z3341,Z6692,Z87⟩,⟨Z1134,Z4346,Z1134,Z1134⟩,⟨(R Z1814 u103 103),Z5242,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2516 113),Z5659,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z300,Z3620,Z6977,Z300⟩,⟨(R Z1249 u84 84),Z4537,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z1964,(R Z5348 u84 84),Z1964,Z1964⟩,⟨(R u49 Z2682 49),Z5775,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z531,Z3820,(R Z7381 u44 44),Z531⟩,⟨Z1406,Z4704,Z1406,Z1406⟩,⟨Z2183,Z5445,Z2183,Z2183⟩,⟨(R Z2836 u103 103),Z6048,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z930 u84 84),(R Z4163 u78 78),Z7680,(R Z930 u84 84)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5133 u78 78),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2329,(R Z5551 u103 103),Z2329,Z2329⟩,⟨(R Z2998 u124 124),Z6444,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3452,(R Z6795 u28 28),(R u65 Z125 65)⟩,⟨Z1158,(R Z4392 u103 103),Z1158,Z1158⟩,⟨Z1850,Z5271,Z1850,Z1850⟩,⟨(R u113 Z2550 113),Z5688,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3675,Z7050,(R (R Z351 u72 72) u103 103)⟩,⟨Z1307,Z4576,Z1307,Z1307⟩,⟨(R Z1998 u40 40),(R Z5373 u84 84),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2748,Z5812,Z2748,Z2748⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z3861,(R Z7523 u40 40),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 Z1471 29),(R (R Z5075 u78 78) u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2218,Z5469,Z2218,Z2218⟩,⟨Z2872,Z6124,Z2872,Z2872⟩⟩,⟨⟨(R Z985 u84 84),(R Z4190 u84 84),(R Z7719 u28 28),(R Z985 u84 84)⟩,⟨(R u128 Z1639 128),(R Z5155 u78 78),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u109 Z2363 109),Z5577,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z6502 u28 28) u40 40),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z3199 128),(R Z6576 u44 44),(R u65 Z25 65)⟩,⟨Z1065,Z4247,(R (R Z7798 u40 40) u44 44),Z1065⟩,⟨Z1733,(R Z5185 u78 78),Z1733,Z1733⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z5613,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z194,Z3512,(R (R Z6832 u28 28) u44 44),Z194⟩,⟨Z1196,Z4452,Z1196,Z1196⟩,⟨Z1871,(R Z5314 u84 84),Z1871,Z1871⟩,⟨(R u49 Z2591 49),Z5723,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z455,Z3735,(R Z7227 u28 28),Z455⟩,⟨Z1353,(R Z4626 u103 103),Z1353,Z1353⟩,⟨(R u109 Z2116 109),(R Z5404 u84 84),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2778,Z5902,Z2778,Z2778⟩⟩,⟨⟨(R u80 Z755 80),(R Z4122 u78 78),(R (R Z7581 u28 28) u44 44),(R u80 Z755 80)⟩,⟨(R u93 Z1499 93),(R Z5098 u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2273,Z5504,Z2273,Z2273⟩,⟨(R u113 Z2921 113),Z6224,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u128 (R Z3316 u124 124) 128),(R Z6640 u44 44),(R u1 Z44 1)⟩,⟨Z1117,(R Z4306 u84 84),Z1117,Z1117⟩,⟨Z1765,Z5216,Z1765,Z1765⟩,⟨(R u49 Z2494 49),Z5638,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3575,Z6905,(R u8 Z261 8)⟩,⟨Z1216,Z4519,Z1216,Z1216⟩,⟨(R Z1948 u40 40),(R Z5333 u84 84),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u60 Z2646 60),Z5756,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3773,(R Z7313 u44 44),(R (R Z508 u76 76) u78 78)⟩,⟨Z1389,Z4666,Z1389,Z1389⟩,⟨Z2165,Z5431,Z2165,Z2165⟩,⟨(R u63 Z2796 63),Z5996,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4144 u78 78),(R Z7641 u28 28),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1533 93),(R Z5118 u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2314 109),Z5530,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2965,Z6404,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3393,(R Z6723 u40 40),(R u1 Z91 1)⟩,⟨Z1139,Z4352,Z1139,Z1139⟩,⟨Z1821,Z5251,Z1821,Z1821⟩,⟨(R u113 Z2521 113),Z5668,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z305 8),Z3639,(R Z6987 u28 28),(R u8 Z305 8)⟩,⟨(R (R Z1253 u72 72) u84 84),Z4547,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1968,(R Z5356 u84 84),Z1968,Z1968⟩,⟨(R u113 Z2719 113),Z5784,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z554,Z3825,(R Z7493 u40 40),Z554⟩,⟨Z1410,(R Z5060 u78 78),Z1410,Z1410⟩,⟨Z2187,Z5450,Z2187,Z2187⟩,⟨Z2840,Z6068,Z2840,Z2840⟩⟩,⟨⟨Z934,(R Z4167 u78 78),(R Z7691 u28 28),Z934⟩,⟨(R u93 Z1582 93),(R Z5139 u78 78),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2333 45),Z5557,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6460,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3458,Z6803,(R u65 Z129 65)⟩,⟨Z1170,Z4402,Z1170,Z1170⟩,⟨Z1854,Z5279,Z1854,Z1854⟩,⟨(R u113 Z2554 113),Z5694,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3683,(R Z7087 u40 40),(R u8 Z359 8)⟩,⟨(R Z1330 u28 28),(R Z4590 u103 103),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2067,(R Z5377 u84 84),Z2067,Z2067⟩,⟨Z2752,(R Z5821 u103 103),Z2752,Z2752⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3873,(R Z7540 u40 40),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1477 29),(R (R Z5079 u78 78) u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2222,Z5475,Z2222,Z2222⟩,⟨Z2876,(R Z6142 u44 44),Z2876,Z2876⟩⟩,⟨⟨Z992,Z4203,(R Z7733 u40 40),Z992⟩,⟨(R u128 Z1645 128),(R Z5160 u78 78),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u45 Z2384 45),(R Z5590 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64),(R Z6510 u28 28),(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6592,(R u65 Z29 65)⟩,⟨(R u93 Z1082 93),(R Z4271 u84 84),(R Z7803 u40 40),(R u93 Z1082 93)⟩,⟨Z1737,(R Z5197 u84 84),Z1737,Z1737⟩,⟨(R u128 Z2469 128),Z5619,(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨(R u65 Z226 65),Z3531,(R Z6840 u40 40),(R u65 Z226 65)⟩,⟨Z1200,Z4471,Z1200,Z1200⟩,⟨Z1894,(R Z5318 u84 84),Z1894,Z1894⟩,⟨(R u113 Z2605 113),(R Z5730 u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u12 Z463 12),Z3756,(R (R Z7241 u28 28) u44 44),(R u12 Z463 12)⟩,⟨Z1357,(R Z4634 u103 103),Z1357,Z1357⟩,⟨Z2136,(R Z5413 u84 84),Z2136,Z2136⟩,⟨Z2782,Z5956,Z2782,Z2782⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4126 u78 78) u84 84),(R Z7606 u40 40),(R u80 Z759 80)⟩,⟨(R u29 Z1503 29),(R Z5104 u78 78),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2292 u76 76) u124 124),Z5512,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R u113 Z2934 113),Z6280,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3320,Z6660,(R u65 Z64 65)⟩,⟨Z1121,Z4326,Z1121,Z1121⟩,⟨Z1788,Z5228,Z1788,Z1788⟩,⟨(R u113 Z2508 113),Z5645,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z272,Z3596,(R Z6948 u28 28),Z272⟩,⟨(R u8 Z1220 8),(R Z4523 u103 103),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z1953,(R Z5338 u84 84),Z1953,Z1953⟩,⟨Z2660,(R Z5763 u103 103),Z2660,Z2660⟩⟩,⟨⟨(R u12 Z513 12),Z3795,(R (R Z7345 u28 28) u40 40),(R u12 Z513 12)⟩,⟨Z1393,Z4679,Z1393,Z1393⟩,⟨Z2174,(R Z5435 u103 103),Z2174,Z2174⟩,⟨(R u63 Z2804 63),Z6006,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z894,(R Z4152 u78 78),(R (R Z7660 u40 40) u44 44),Z894⟩,⟨(R u29 Z1554 29),(R Z5122 u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2318 109),Z5535,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2989,Z6416,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3422,(R Z6737 u28 28),(R u1 Z101 1)⟩,⟨Z1144,Z4364,Z1144,Z1144⟩,⟨(R (R Z1840 u40 40) u44 44),Z5258,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u49 Z2525 49),Z5675,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u8 Z310 8),Z3647,(R Z7010 u40 40),(R u8 Z310 8)⟩,⟨(R u29 Z1261 29),(R Z4560 u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1972,(R Z5363 u84 84),Z1972,Z1972⟩,⟨Z2734,(R Z5794 u103 103),Z2734,Z2734⟩⟩,⟨⟨Z558,Z3830,(R Z7504 u40 40),Z558⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z5065 u78 78) u103 103),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2206,(R Z5456 u103 103),Z2206,Z2206⟩,⟨Z2853,(R Z6076 u44 44),Z2853,Z2853⟩⟩,⟨⟨Z957,(R Z4173 u78 78),(R (R (R Z7705 u28 28) u40 40) u44 44),Z957⟩,⟨Z1606,(R Z5144 u78 78),Z1606,Z1606⟩,⟨(R u45 Z2337 45),(R Z5562 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u63 Z3011 63),(R Z6468 u44 44),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3464,(R Z6811 u44 44),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1175,Z4408,Z1175,Z1175⟩,⟨Z1859,(R Z5288 u103 103),Z1859,Z1859⟩,⟨(R u113 Z2558 113),Z5703,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z3697,Z7114,(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1337,Z4596,Z1337,Z1337⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5384 u84 84),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2759,(R Z5830 u103 103),Z2759,Z2759⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3877,(R Z7544 u40 40),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1486 93),(R (R Z5083 u78 78) u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2229,(R Z5481 u103 103),Z2229,Z2229⟩,⟨(R u128 Z2880 128),Z6160,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z999,Z4215,(R Z7743 u40 40),Z999⟩,⟨(R u128 (R u80 Z1651 80) 128),(R (R Z5166 u78 78) u103 103),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z5596,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6524 u28 28),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3181 u61 61) u64 64),(R Z6544 u44 44),(R u1 Z18 1)⟩,⟨(R Z1014 u28 28),(R Z4224 u103 103),(R (R Z7769 u40 40) u44 44),(R Z1014 u28 28)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5173 u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2409 109),Z5602,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u12 Z161 12),Z3496,(R Z6822 u44 44),(R u12 Z161 12)⟩,⟨Z1181,(R Z4437 u103 103),Z1181,Z1181⟩,⟨Z1864,Z5296,Z1864,Z1864⟩,⟨(R u49 Z2578 49),Z5712,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3715,(R Z7147 u40 40),(R u1 Z421 1)⟩,⟨Z1345,Z4614,Z1345,Z1345⟩,⟨(R u45 Z2084 45),(R (R Z5392 u84 84) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2770,Z5845,Z2770,Z2770⟩⟩,⟨⟨(R Z695 u16 16),Z3882,(R Z7567 u28 28),(R Z695 u16 16)⟩,⟨(R u93 Z1492 93),(R Z5090 u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2237,Z5489,Z2237,Z2237⟩,⟨Z2885,(R Z6192 u28 28),Z2885,Z2885⟩⟩⟩,⟨⟨⟨Z35,(R u128 Z3306 128),(R Z6608 u40 40),Z35⟩,⟨Z1102,(R (R Z4281 u84 84) u103 103),(R Z7821 u44 44),Z1102⟩,⟨Z1755,(R Z5203 u84 84),Z1755,Z1755⟩,⟨(R u128 Z2478 128),(R Z5626 u103 103),(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z244,Z3547,(R Z6857 u40 40),Z244⟩,⟨(R u8 Z1207 8),Z4496,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1924,(R Z5325 u84 84),Z1924,Z1924⟩,⟨(R u113 Z2616 113),Z5739,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u12 Z473 12),Z3762,(R Z7249 u40 40),(R u12 Z473 12)⟩,⟨Z1380,(R Z4644 u103 103),Z1380,Z1380⟩,⟨(R Z2157 u44 44),Z5422,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2787,Z5976,Z2787,Z2787⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4136 u78 78),(R Z7634 u28 28),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1508 29),(R Z5109 u78 78),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2299 45),Z5517,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z2950 60),(R Z6360 u28 28),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3335,Z6681,(R u65 Z69 65)⟩,⟨Z1128,Z4342,Z1128,Z1128⟩,⟨Z1811,Z5237,Z1811,Z1811⟩,⟨(R u113 Z2513 113),Z5656,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3617,(R Z6971 u28 28),(R Z296 u72 72)⟩,⟨Z1236,Z4531,Z1236,Z1236⟩,⟨Z1961,(R Z5345 u84 84),Z1961,Z1961⟩,⟨(R (R Z2678 u84 84) u124 124),Z5770,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u12 Z519 12),Z3816,(R (R Z7370 u40 40) u44 44),(R u12 Z519 12)⟩,⟨Z1401,Z4696,Z1401,Z1401⟩,⟨Z2179,Z5441,Z2179,Z2179⟩,⟨Z2820,Z6024,Z2820,Z2820⟩⟩,⟨⟨Z927,(R (R Z4160 u78 78) u103 103),(R Z7669 u44 44),Z927⟩,⟨(R u29 Z1565 29),(R Z5129 u78 78),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2325 109),(R Z5543 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z2994 u124 124),Z6432,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3437,Z6777,(R u65 Z116 65)⟩,⟨Z1149,Z4386,Z1149,Z1149⟩,⟨Z1847,Z5268,Z1847,Z1847⟩,⟨(R u49 Z2531 49),(R Z5682 u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3661,(R Z7017 u44 44),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1293 93),Z4571,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1989,(R Z5368 u84 84),Z1989,Z1989⟩,⟨Z2743,Z5805,Z2743,Z2743⟩⟩,⟨⟨(R Z563 u76 76),Z3858,(R (R Z7515 u28 28) u44 44),(R Z563 u76 76)⟩,⟨(R u29 Z1468 29),(R Z5071 u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2213 u44 44),Z5462,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u128 Z2868 128),Z6096,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z980,(R Z4182 u78 78),(R (R Z7712 u28 28) u44 44),Z980⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5151 u78 78),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2358 109),Z5572,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6488,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z3196 128),Z6560,(R u65 Z22 65)⟩,⟨(R u29 Z1050 29),Z4236,(R Z7776 u44 44),(R u29 Z1050 29)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5179 u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),Z5610,(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3506,(R Z6829 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨Z1191,Z4449,Z1191,Z1191⟩,⟨Z1868,Z5305,Z1868,Z1868⟩,⟨(R u49 Z2588 49),Z5718,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3721,(R Z7204 u28 28),(R u65 Z446 65)⟩,⟨Z1349,(R Z4623 u103 103),Z1349,Z1349⟩,⟨Z2107,(R Z5399 u84 84),Z2107,Z2107⟩,⟨Z2775,Z5858,Z2775,Z2775⟩⟩,⟨⟨(R Z746 u16 16),Z3886,Z7575,(R Z746 u16 16)⟩,⟨(R u93 Z1496 93),(R Z5095 u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2241,Z5497,Z2241,Z2241⟩,⟨(R u49 Z2895 49),Z6212,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 (R (R Z3313 u124 124) u127 127) 128),(R Z6624 u40 40),(R u1 Z39 1)⟩,⟨Z1113,(R Z4294 u84 84),Z7844,Z1113⟩,⟨Z1761,Z5211,Z1761,Z1761⟩,⟨(R u49 Z2490 49),Z5633,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u8 Z251 8),Z3569,Z6876,(R u8 Z251 8)⟩,⟨(R u8 Z1211 8),Z4508,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R Z1945 u40 40),(R Z5330 u84 84),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u60 Z2633 60),Z5748,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z505,Z3767,(R Z7270 u40 40),Z505⟩,⟨(R Z1384 u28 28),Z4657,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2161,Z5426,Z2161,Z2161⟩,⟨Z2793,(R Z5986 u28 28),Z2793,Z2793⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4140 u78 78),(R Z7638 u28 28),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1528 93),(R Z5115 u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2306 45),(R Z5524 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z2959 60),Z6380,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨Z88,Z3361,Z6696,Z88⟩,⟨Z1135,Z4349,Z1135,Z1135⟩,⟨Z1815,Z5243,Z1815,Z1815⟩,⟨(R u113 Z2517 113),(R Z5664 u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3632,Z6978,(R u8 Z302 8)⟩,⟨(R (R Z1250 u72 72) u84 84),Z4538,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1965,(R Z5350 u84 84),Z1965,Z1965⟩,⟨(R u113 Z2708 113),Z5777,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z538,Z3821,Z7390,Z538⟩,⟨Z1407,Z4714,Z1407,Z1407⟩,⟨Z2184,(R Z5446 u103 103),Z2184,Z2184⟩,⟨(R (R Z2837 u103 103) u127 127),Z6052,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4164 u78 78),(R Z7688 u28 28),(R Z931 u84 84)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5134 u78 78),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u45 Z2330 45),Z5553,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2999,(R Z6449 u28 28),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3454,(R Z6798 u40 40),(R u65 Z126 65)⟩,⟨Z1161,Z4396,Z1161,Z1161⟩,⟨Z1851,Z5272,Z1851,Z1851⟩,⟨(R u113 Z2551 113),Z5689,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3677,(R Z7057 u28 28),(R Z352 u103 103)⟩,⟨Z1327,Z4582,Z1327,Z1327⟩,⟨(R Z1999 u40 40),(R (R Z5374 u84 84) u103 103),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2749,(R Z5817 u103 103),Z2749,Z2749⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z3864,(R Z7531 u40 40),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1473 29),(R (R Z5076 u78 78) u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2219,Z5471,Z2219,Z2219⟩,⟨Z2873,Z6136,Z2873,Z2873⟩⟩,⟨⟨(R Z986 u84 84),Z4195,(R Z7720 u28 28),(R Z986 u84 84)⟩,⟨(R u80 Z1640 80),(R (R Z5157 u78 78) u103 103),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2381 u78 78),Z5579,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R Z3051 u127 127),(R (R Z6504 u28 28) u40 40),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3209,Z6580,(R u65 Z26 65)⟩,⟨(R u93 Z1070 93),(R Z4254 u84 84),(R (R Z7799 u40 40) u44 44),(R u93 Z1070 93)⟩,⟨Z1734,(R Z5188 u78 78),Z1734,Z1734⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),Z5615,(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3524,(R Z6833 u28 28),(R u1 Z195 1)⟩,⟨Z1197,Z4456,Z1197,Z1197⟩,⟨(R u45 Z1873 45),(R Z5315 u84 84),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2602 113),(R Z5725 u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z459,Z3737,(R Z7231 u44 44),Z459⟩,⟨Z1354,(R Z4627 u103 103),Z1354,Z1354⟩,⟨(R u109 Z2121 109),(R Z5406 u84 84),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2779,(R Z5910 u28 28),Z2779,Z2779⟩⟩,⟨⟨(R u80 Z756 80),(R Z4123 u78 78),(R Z7582 u28 28),(R u80 Z756 80)⟩,⟨Z1500,(R Z5100 u78 78),Z1500,Z1500⟩,⟨Z2279,Z5509,Z2279,Z2279⟩,⟨(R u113 Z2927 113),(R Z6252 u28 28),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3317,(R Z6644 u44 44),(R u1 Z45 1)⟩,⟨Z1118,(R Z4308 u84 84),Z1118,Z1118⟩,⟨Z1770,Z5217,Z1770,Z1770⟩,⟨(R u49 Z2505 49),Z5639,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3579,(R Z6910 u44 44),(R u8 Z262 8)⟩,⟨(R u8 Z1217 8),Z4520,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1949,(R Z5334 u84 84),Z1949,Z1949⟩,⟨Z2647,Z5759,Z2647,Z2647⟩⟩,⟨⟨(R Z509 u76 76),Z3774,(R Z7321 u28 28),(R Z509 u76 76)⟩,⟨Z1390,Z4667,Z1390,Z1390⟩,⟨Z2166,Z5432,Z2166,Z2166⟩,⟨Z2797,(R Z5998 u40 40),Z2797,Z2797⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4146 u78 78),(R Z7645 u44 44),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1535 93),(R (R Z5119 u78 78) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2315 109),Z5532,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2978,(R Z6406 u28 28),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3395,(R Z6724 u44 44),(R u1 Z92 1)⟩,⟨Z1140,Z4354,Z1140,Z1140⟩,⟨Z1822,Z5252,Z1822,Z1822⟩,⟨Z2522,Z5670,Z2522,Z2522⟩⟩,⟨⟨(R u8 Z307 8),Z3641,(R Z6990 u28 28),(R u8 Z307 8)⟩,⟨Z1254,Z4556,Z1254,Z1254⟩,⟨Z1969,(R Z5358 u84 84),Z1969,Z1969⟩,⟨(R u113 Z2720 113),(R Z5789 u103 103),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z555,Z3826,(R Z7494 u44 44),Z555⟩,⟨Z1411,(R Z5061 u78 78),Z1411,Z1411⟩,⟨Z2188,Z5452,Z2188,Z2188⟩,⟨Z2841,(R Z6070 u40 40),Z2841,Z2841⟩⟩,⟨⟨Z936,(R Z4170 u78 78),(R (R Z7697 u28 28) u40 40),Z936⟩,⟨(R u93 Z1590 93),(R (R Z5140 u78 78) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2334 45),(R Z5559 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z6462 u40 40),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3460,Z6806,(R u65 Z130 65)⟩,⟨Z1171,Z4403,Z1171,Z1171⟩,⟨Z1855,Z5281,Z1855,Z1855⟩,⟨(R u113 Z2555 113),Z5696,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3684,(R Z7107 u28 28),(R u8 Z365 8)⟩,⟨(R Z1333 u28 28),(R Z4591 u103 103),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2068,(R Z5378 u84 84),Z2068,Z2068⟩,⟨Z2754,(R Z5824 u103 103),Z2754,Z2754⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3874,(R Z7541 u40 40),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R Z5080 u78 78) u84 84) u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2223,Z5476,Z2223,Z2223⟩,⟨(R u128 Z2877 128),(R Z6144 u44 44),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z993,Z4210,(R Z7734 u44 44),Z993⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5161 u78 78),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z5591,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64),(R Z6512 u28 28),(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64),(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6596,(R u65 Z30 65)⟩,⟨(R u93 Z1083 93),(R Z4273 u84 84),(R Z7804 u40 40),(R u93 Z1083 93)⟩,⟨Z1749,(R Z5198 u84 84),Z1749,Z1749⟩,⟨(R u128 (R u80 Z2471 80) 128),Z5620,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩⟩,⟨⟨(R u65 Z227 65),Z3536,(R Z6841 u44 44),(R u65 Z227 65)⟩,⟨Z1201,Z4472,Z1201,Z1201⟩,⟨(R u109 Z1905 109),(R Z5320 u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2612 113),Z5732,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z469,Z3758,(R Z7242 u28 28),Z469⟩,⟨Z1358,(R Z4635 u103 103),Z1358,Z1358⟩,⟨Z2144,Z5418,Z2144,Z2144⟩,⟨Z2783,Z5960,Z2783,Z2783⟩⟩,⟨⟨Z776,(R (R Z4128 u78 78) u84 84),(R Z7612 u44 44),Z776⟩,⟨(R u29 Z1504 29),(R Z5105 u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5513 u103 103),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u113 Z2939 113),Z6284,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3325,Z6664,(R u65 Z65 65)⟩,⟨Z1122,Z4332,Z1122,Z1122⟩,⟨Z1789,Z5229,Z1789,Z1789⟩,⟨(R u113 Z2509 113),Z5648,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z283,Z3613,(R Z6951 u40 40),Z283⟩,⟨(R u8 Z1221 8),(R Z4524 u103 103),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1954,(R Z5341 u84 84),Z1954,Z1954⟩,⟨Z2666,(R Z5764 u103 103),Z2666,Z2666⟩⟩,⟨⟨(R u12 Z515 12),Z3799,(R (R Z7346 u28 28) u44 44),(R u12 Z515 12)⟩,⟨Z1394,Z4686,Z1394,Z1394⟩,⟨Z2175,Z5436,Z2175,Z2175⟩,⟨(R u63 Z2805 63),Z6008,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z906,(R Z4155 u78 78),(R Z7661 u40 40),Z906⟩,⟨(R u29 Z1555 29),(R Z5123 u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2319 109),Z5536,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2990,(R Z6420 u40 40),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3427,(R Z6740 u40 40),(R u1 Z102 1)⟩,⟨Z1145,Z4369,Z1145,Z1145⟩,⟨(R (R Z1843 u40 40) u44 44),Z5259,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u49 Z2526 49),Z5676,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z320,Z3649,(R Z7011 u40 40),Z320⟩,⟨(R u93 Z1281 93),Z4563,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1973,(R Z5364 u84 84),Z1973,Z1973⟩,⟨Z2736,Z5798,Z2736,Z2736⟩⟩,⟨⟨(R Z559 u76 76),Z3831,(R Z7505 u44 44),(R Z559 u76 76)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5066 u78 78),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2209,Z5457,Z2209,Z2209⟩,⟨(R (R Z2864 u40 40) u64 64),Z6080,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z959,(R Z4174 u78 78),(R (R Z7706 u28 28) u40 40),Z959⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5146 u78 78),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u45 Z2338 45),(R Z5564 u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u63 Z3018 63),Z6472,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3465,Z6812,(R u12 (R u8 Z152 8) 12)⟩,⟨Z1177,Z4414,Z1177,Z1177⟩,⟨Z1860,(R Z5290 u103 103),Z1860,Z1860⟩,⟨Z2574,Z5708,Z2574,Z2574⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3703,(R (R Z7120 u28 28) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1341,Z4599,Z1341,Z1341⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5385 u84 84),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2763,(R Z5833 u103 103),Z2763,Z2763⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3878,(R Z7546 u44 44),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1487 93),(R (R Z5084 u78 78) u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2230,(R Z5482 u103 103),Z2230,Z2230⟩,⟨(R u128 Z2881 128),Z6164,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z1001,Z4219,(R Z7745 u40 40),Z1001⟩,⟨(R u128 (R u80 Z1652 80) 128),(R (R Z5167 u78 78) u103 103),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u45 Z2395 45),Z5598,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6528 u28 28),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3182 u61 61) u64 64),Z6548,(R u65 Z19 65)⟩,⟨(R Z1015 u28 28),Z4227,(R Z7770 u40 40),(R Z1015 u28 28)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5174 u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2412 109),Z5604,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3498,Z6823,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1184,(R Z4440 u103 103),Z1184,Z1184⟩,⟨Z1865,Z5299,Z1865,Z1865⟩,⟨(R u49 Z2579 49),Z5713,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3716,(R Z7148 u40 40),(R u65 Z434 65)⟩,⟨Z1346,Z4615,Z1346,Z1346⟩,⟨(R u45 Z2089 45),(R (R Z5395 u84 84) u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2772,Z5848,Z2772,Z2772⟩⟩,⟨⟨Z696,Z3883,(R Z7570 u40 40),Z696⟩,⟨(R u93 Z1493 93),(R Z5091 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2238,Z5490,Z2238,Z2238⟩,⟨(R u128 Z2886 128),Z6200,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u128 Z3310 128),(R Z6612 u40 40),(R u1 Z36 1)⟩,⟨Z1107,(R (R Z4282 u84 84) u103 103),(R Z7825 u44 44),Z1107⟩,⟨Z1756,(R Z5204 u84 84),Z1756,Z1756⟩,⟨(R u80 Z2479 80),(R Z5627 u103 103),(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨Z247,Z3563,(R Z6858 u40 40),Z247⟩,⟨Z1208,Z4498,Z1208,Z1208⟩,⟨Z1930,(R Z5327 u84 84),Z1930,Z1930⟩,⟨(R u113 Z2617 113),Z5741,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u12 Z475 12),Z3763,Z7254,(R u12 Z475 12)⟩,⟨(R Z1381 u28 28),Z4651,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R Z2158 u44 44),(R Z5423 u103 103),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u63 Z2789 63),Z5978,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R Z4137 u78 78),(R (R Z7635 u28 28) u40 40),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1509 29),(R Z5110 u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2302 45),Z5519,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2952,(R Z6370 u40 40),Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3337,Z6682,(R u65 Z70 65)⟩,⟨Z1132,Z4344,Z1132,Z1132⟩,⟨(R Z1812 u103 103),Z5240,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2514 113),Z5657,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3618,(R Z6974 u40 40),(R (R Z297 u72 72) u78 78)⟩,⟨Z1242,Z4532,Z1242,Z1242⟩,⟨Z1962,(R Z5346 u84 84),Z1962,Z1962⟩,⟨(R (R Z2679 u84 84) u124 124),Z5772,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u12 Z521 12),Z3817,(R Z7377 u44 44),(R u12 Z521 12)⟩,⟨Z1402,Z4702,Z1402,Z1402⟩,⟨Z2180,Z5443,Z2180,Z2180⟩,⟨(R (R Z2834 u103 103) u127 127),Z6032,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z928,(R Z4161 u78 78),(R Z7670 u44 44),Z928⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5130 u78 78) u103 103),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2326 109),Z5546,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z2995 u124 124),Z6436,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3439,Z6793,(R u65 Z117 65)⟩,⟨Z1154,Z4388,Z1154,Z1154⟩,⟨Z1848,(R Z5269 u103 103),Z1848,Z1848⟩,⟨(R u49 Z2532 49),(R Z5683 u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3671,(R Z7020 u44 44),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1299 93),Z4572,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1990,(R Z5369 u84 84),Z1990,Z1990⟩,⟨Z2745,Z5807,Z2745,Z2745⟩⟩,⟨⟨(R u12 Z567 12),Z3859,(R Z7516 u28 28),(R u12 Z567 12)⟩,⟨(R u29 Z1469 29),(R (R Z5073 u78 78) u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2214 u44 44),(R Z5465 u103 103),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2869,Z6120,Z2869,Z2869⟩⟩,⟨⟨(R Z983 u84 84),(R Z4183 u78 78),(R (R Z7715 u28 28) u44 44),(R Z983 u84 84)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5152 u78 78),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2360 109),Z5573,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6496 u28 28),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z3197 128),Z6564,(R u65 Z23 65)⟩,⟨(R u29 Z1056 29),Z4239,Z7789,(R u29 Z1056 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5181 u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),Z5611,(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3509,(R Z6830 u28 28),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1193,Z4450,Z1193,Z1193⟩,⟨Z1869,Z5308,Z1869,Z1869⟩,⟨(R u49 Z2589 49),Z5719,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3722,(R Z7207 u40 40),(R u65 Z447 65)⟩,⟨Z1350,(R Z4624 u103 103),Z1350,Z1350⟩,⟨(R u109 Z2110 109),(R Z5401 u84 84),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2776,Z5864,Z2776,Z2776⟩⟩,⟨⟨(R Z747 u16 16),Z3938,(R Z7578 u28 28),(R Z747 u16 16)⟩,⟨(R u93 Z1497 93),(R Z5096 u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2269,Z5499,Z2269,Z2269⟩,⟨(R u49 Z2901 49),Z6216,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u128 (R Z3314 u127 127) 128),(R Z6632 u44 44),(R u1 Z40 1)⟩,⟨Z1114,(R Z4296 u84 84),Z7846,Z1114⟩,⟨Z1762,Z5212,Z1762,Z1762⟩,⟨(R u49 Z2491 49),Z5634,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z255,Z3570,(R Z6893 u40 40),Z255⟩,⟨(R u8 Z1213 8),Z4515,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R Z1946 u40 40),(R Z5331 u84 84),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u60 Z2642 60),(R Z5753 u103 103),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3769,Z7285,(R (R Z506 u76 76) u78 78)⟩,⟨(R Z1385 u28 28),Z4659,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R Z2162 u44 44),Z5427,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2794,(R Z5988 u28 28),Z2794,Z2794⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4142 u78 78),(R Z7639 u28 28),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1530 93),(R Z5116 u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5526,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u60 Z2961 60),Z6384,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3372,Z6719,(R u1 Z89 1)⟩,⟨Z1137,Z4350,Z1137,Z1137⟩,⟨(R Z1817 u103 103),Z5245,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2518 113),Z5665,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z303 8),Z3633,(R (R Z6984 u28 28) u40 40),(R u8 Z303 8)⟩,⟨(R Z1251 u72 72),Z4539,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1966,(R Z5353 u84 84),Z1966,Z1966⟩,⟨(R u113 Z2713 113),Z5779,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z550,Z3823,Z7489,Z550⟩,⟨Z1408,Z4715,Z1408,Z1408⟩,⟨Z2185,Z5448,Z2185,Z2185⟩,⟨(R (R Z2838 u103 103) u127 127),Z6056,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4165 u78 78),(R (R Z7689 u28 28) u40 40),(R Z932 u84 84)⟩,⟨(R u93 Z1580 93),(R Z5136 u78 78),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2331 45),Z5554,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6452 u28 28),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3455,(R Z6799 u44 44),(R u65 Z127 65)⟩,⟨Z1167,Z4397,Z1167,Z1167⟩,⟨Z1852,Z5273,Z1852,Z1852⟩,⟨(R u113 Z2552 113),Z5691,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3680,(R Z7061 u44 44),(R u8 Z354 8)⟩,⟨(R Z1328 u28 28),Z4583,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R Z2001 u40 40),(R Z5375 u84 84),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2750,(R Z5818 u103 103),Z2750,Z2750⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z3866,(R Z7532 u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1474 29),(R (R Z5077 u78 78) u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2220,(R Z5473 u103 103),Z2220,Z2220⟩,⟨(R u128 Z2874 128),(R Z6138 u40 40),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z988,Z4199,(R Z7721 u28 28),Z988⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5158 u78 78),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨Z2382,Z5582,Z2382,Z2382⟩,⟨(R u60 Z3054 60),(R (R Z6506 u28 28) u44 44),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6584,(R u65 Z27 65)⟩,⟨(R u93 Z1076 93),(R Z4256 u84 84),(R (R Z7800 u40 40) u44 44),(R u93 Z1076 93)⟩,⟨Z1735,(R Z5193 u84 84),Z1735,Z1735⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R Z5617 u103 103),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩⟩,⟨⟨Z218,Z3527,(R Z6836 u28 28),Z218⟩,⟨Z1198,Z4462,Z1198,Z1198⟩,⟨(R u45 Z1880 45),(R Z5316 u84 84),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2603 113),(R Z5726 u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u12 Z460 12),Z3738,Z7235,(R u12 Z460 12)⟩,⟨Z1355,(R Z4630 u103 103),Z1355,Z1355⟩,⟨(R u109 Z2122 109),(R Z5408 u84 84),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2780,Z5942,Z2780,Z2780⟩⟩,⟨⟨(R u80 Z757 80),(R Z4124 u78 78),(R Z7586 u28 28),(R u80 Z757 80)⟩,⟨(R u29 Z1501 29),(R Z5102 u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2290 u76 76),Z5510,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u113 Z2928 113),(R Z6268 u44 44),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3318,(R Z6648 u44 44),(R u65 Z62 65)⟩,⟨Z1119,Z4318,Z1119,Z1119⟩,⟨Z1782,Z5224,Z1782,Z1782⟩,⟨(R u113 Z2506 113),Z5641,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3589,(R Z6925 u44 44),(R u8 Z263 8)⟩,⟨(R u8 Z1218 8),(R Z4521 u103 103),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z1950 u40 40),(R Z5335 u84 84),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u60 Z2648 60),(R Z5761 u103 103),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3793,(R Z7332 u28 28),(R (R Z511 u76 76) u78 78)⟩,⟨Z1391,Z4668,Z1391,Z1391⟩,⟨Z2170,Z5433,Z2170,Z2170⟩,⟨(R u63 Z2801 63),(R Z6000 u40 40),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4147 u78 78),(R Z7652 u40 40),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1552 u78 78),(R Z5120 u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2316 109),Z5533,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2979,(R Z6408 u28 28),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3397,Z6725,(R u1 Z99 1)⟩,⟨Z1142,Z4356,Z1142,Z1142⟩,⟨Z1828,Z5253,Z1828,Z1828⟩,⟨(R u49 Z2523 49),(R Z5672 u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3642,(R Z6994 u44 44),(R u8 Z308 8)⟩,⟨(R u29 Z1255 29),(R Z4558 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1970,(R Z5359 u84 84),Z1970,Z1970⟩,⟨(R u113 Z2726 113),(R Z5790 u103 103),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z556,Z3827,Z7498,Z556⟩,⟨Z1412,(R Z5062 u78 78),Z1412,Z1412⟩,⟨Z2189,Z5454,Z2189,Z2189⟩,⟨Z2844,(R Z6072 u40 40),Z2844,Z2844⟩⟩,⟨⟨Z941,(R Z4171 u78 78),(R (R Z7698 u28 28) u44 44),Z941⟩,⟨(R u93 Z1591 93),(R Z5141 u78 78),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2335 45),(R Z5560 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z6464 u40 40),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩⟩,⟨⟨⟨Z139,Z3462,(R Z6807 u28 28),Z139⟩,⟨Z1172,Z4404,Z1172,Z1172⟩,⟨Z1856,(R Z5286 u103 103),Z1856,Z1856⟩,⟨(R u113 Z2556 113),Z5698,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3686,(R Z7110 u40 40),(R (R u8 Z374 8) u16 16)⟩,⟨Z1335,(R Z4592 u103 103),Z1335,Z1335⟩,⟨Z2070,(R Z5380 u84 84),Z2070,Z2070⟩,⟨Z2755,(R Z5826 u103 103),Z2755,Z2755⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3875,(R Z7542 u40 40),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1484 93),(R (R Z5081 u78 78) u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2224,Z5477,Z2224,Z2224⟩,⟨Z2878,Z6154,Z2878,Z2878⟩⟩,⟨⟨Z995,Z4211,(R (R Z7741 u40 40) u44 44),Z995⟩,⟨(R u80 Z1649 80),(R Z5163 u78 78),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u45 Z2386 45),Z5592,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64),(R Z6516 u28 28),(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64),(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u63 (R Z3237 u61 61) 63),(R (R Z6601 u40 40) u44 44),(R u65 Z31 65)⟩,⟨Z1091,(R Z4276 u84 84),(R Z7808 u40 40),Z1091⟩,⟨Z1750,(R Z5199 u84 84),Z1750,Z1750⟩,⟨(R u80 Z2474 80),Z5621,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R u65 Z232 65),Z3538,(R Z6848 u40 40),(R u65 Z232 65)⟩,⟨(R u8 Z1204 8),(R Z4482 u103 103),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u109 Z1906 109),(R Z5321 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2613 113),Z5733,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u12 Z470 12),Z3759,(R Z7244 u28 28),(R u12 Z470 12)⟩,⟨Z1359,(R Z4636 u103 103),Z1359,Z1359⟩,⟨Z2145,Z5419,Z2145,Z2145⟩,⟨Z2784,Z5964,Z2784,Z2784⟩⟩,⟨⟨(R u80 Z813 80),(R Z4132 u78 78),(R Z7614 u44 44),(R u80 Z813 80)⟩,⟨(R u29 Z1505 29),(R Z5106 u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2294 u76 76) u124 124),Z5514,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z2942,Z6350,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3327,Z6668,(R u65 Z66 65)⟩,⟨Z1124,Z4336,Z1124,Z1124⟩,⟨Z1799,Z5230,Z1799,Z1799⟩,⟨(R u113 Z2510 113),Z5653,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z292,Z3614,(R Z6952 u44 44),Z292⟩,⟨Z1223,Z4527,Z1223,Z1223⟩,⟨Z1956,(R Z5342 u84 84),Z1956,Z1956⟩,⟨(R Z2675 u124 124),(R Z5766 u103 103),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u12 Z516 12),Z3800,(R Z7347 u28 28),(R u12 Z516 12)⟩,⟨Z1395,Z4687,Z1395,Z1395⟩,⟨Z2176,Z5437,Z2176,Z2176⟩,⟨(R u63 Z2807 63),Z6012,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z907,(R Z4156 u78 78),(R Z7662 u40 40),Z907⟩,⟨(R u29 Z1556 29),(R Z5125 u78 78),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2320 109),Z5537,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2991,(R Z6424 u44 44),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3432,(R Z6741 u44 44),(R u1 Z103 1)⟩,⟨Z1146,Z4372,Z1146,Z1146⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5260 u103 103),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u49 Z2527 49),Z5678,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z340,Z3651,(R Z7012 u40 40),Z340⟩,⟨(R u93 Z1286 93),Z4564,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1974,(R (R Z5365 u84 84) u103 103),Z1974,Z1974⟩,⟨Z2737,Z5800,Z2737,Z2737⟩⟩,⟨⟨(R Z560 u76 76),Z3832,Z7506,(R Z560 u76 76)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5067 u78 78),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R Z2210 u44 44),Z5458,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R Z2865 u40 40) u64 64),Z6084,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z960,(R Z4175 u78 78),(R (R Z7707 u28 28) u40 40),Z960⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5148 u78 78),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u45 Z2339 45),Z5567,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3041,Z6476,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3488,Z6815,(R u12 (R u8 Z158 8) 12)⟩,⟨Z1178,Z4416,Z1178,Z1178⟩,⟨Z1861,Z5292,Z1861,Z1861⟩,⟨Z2575,(R Z5709 u103 103),Z2575,Z2575⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z3707,(R Z7124 u28 28),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1342,Z4600,Z1342,Z1342⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5388 u84 84),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2764,Z5839,Z2764,Z2764⟩⟩,⟨⟨(R Z692 u16 16),Z3879,(R Z7547 u44 44),(R Z692 u16 16)⟩,⟨(R u93 Z1488 93),(R (R Z5086 u78 78) u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2232,(R Z5483 u103 103),Z2232,Z2232⟩,⟨Z2882,Z6172,Z2882,Z2882⟩⟩,⟨⟨Z1002,Z4220,(R Z7746 u40 40),Z1002⟩,⟨Z1659,(R (R Z5168 u78 78) u103 103),Z1659,Z1659⟩,⟨(R u63 (R u45 Z2396 45) 63),Z5599,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3158,Z6536,Z3158,Z3158⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38341 ok38341)
