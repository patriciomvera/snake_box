import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s30138 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138550679928886) (lf 57349) (lf 57349)) (node (lf 130304812884133) (lf 140748495478820) (lf 130304812884133) (lf 130304812884133)) (node (lf 1089988771796639890) (lf 675621310113693716) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 974903)) (node (node (lf 7453250302387237781643) (lf 116561118134336) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915996881045) (lf 1130531064315183192) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056415) (lf 1153012774138593302) (lf 2056415) (lf 2056415)) (lf 3195149)) (node (node (lf 1543675923) (lf 1130512367248523272) (lf 1543675923) (lf 1543675923)) (node (lf 1400987) (lf 1044909887320227848) (lf 1400987) (lf 1400987)) (node (lf 15369543845) (lf 140750642249760) (lf 15369543845) (lf 15369543845)) (lf 3318163)) (node (node (lf 1302683) (lf 698140415546802196) (lf 1302683) (lf 1302683)) (node (lf 126458200121478) (lf 1153030365653811212) (lf 126458200121478) (lf 126458200121478)) (node (lf 9298240007367613317292) (lf 9076689898154307928120) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 138548129792016))) (node (node (node (lf 4630618117) (lf 138552827412566) (lf 4630618117) (lf 4630618117)) (node (lf 131403384971407) (lf 1107976778201088038) (lf 131403384971407) (lf 131403384971407)) (node (lf 9003002017000365523092) (lf 1062930883167911956) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7986815033)) (node (node (lf 918828891648401546) (lf 138554572243056) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 101717107957927) (lf 140754334580840) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305037) (lf 8560262110191096102934) (lf 15101305037) (lf 15101305037)) (lf 3162407)) (node (node (lf 954862087049461892) (lf 1130484879725854732) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16980091053) (lf 8707745983091911983112) (lf 16980091053) (lf 16980091053)) (node (lf 16577847527) (lf 1099005860212703264) (lf 16577847527) (lf 16577847527)) (lf 3244397)) (node (node (lf 2214846481) (lf 1062934734143586324) (lf 2214846481) (lf 2214846481)) (node (lf 127557845942408) (lf 8707538820807587446798) (lf 127557845942408) (lf 127557845942408)) (node (lf 62129856946281) (lf 8707836088069808390212) (lf 62129856946281) (lf 62129856946281)) (lf 105563719991326))) (node (node (node (lf 1006706695) (lf 7084333437505344225310) (lf 1006706695) (lf 1006706695)) (node (lf 7583834157) (lf 1130537659237564472) (lf 7583834157) (lf 7583834157)) (node (lf 122609976533143) (lf 1153030366190682132) (lf 122609976533143) (lf 122609976533143)) (lf 141304224719085)) (node (node (lf 783705509597364358) (lf 8855401021365870575662) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9076653869361651826838) (lf 140754334695542) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1153045214564942040) (lf 882795691481792544) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3350935)) (node (node (lf 118209782210711) (lf 1062934733606715404) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292319) (lf 1152999579327774732) (lf 12819292319) (lf 12819292319)) (node (lf 16040943819) (lf 9002839860469435924516) (lf 16040943819) (lf 16040943819)) (lf 3383707)) (node (node (lf 125355869642884) (lf 1071941933532561430) (lf 125355869642884) (lf 125355869642884)) (node (lf 130306960629957) (lf 6125057700878335901710) (lf 130306960629957) (lf 130306960629957)) (node (lf 140753663541484) (lf 9003083073541012045894) (lf 140753663541484) (lf 140753663541484)) (lf 1966192))) (node (node (node (lf 11208417415) (lf 123156845821996) (lf 11208417415) (lf 11208417415)) (node (lf 64324987412501) (lf 1130538759554515012) (lf 64324987412501) (lf 64324987412501)) (node (lf 794713) (lf 747680004065984534) (lf 794713) (lf 794713)) (lf 141304157438144)) (node (node (lf 1140957193) (lf 9298239993616737894484) (lf 1140957193) (lf 1140957193)) (node (lf 12886417588) (lf 675614713043927048) (lf 12886417588) (lf 12886417588)) (node (lf 7047258181) (lf 140748628738080) (lf 7047258181) (lf 7047258181)) (lf 3178833)) (node (node (lf 5972877321) (lf 1130494775464869902) (lf 5972877321) (lf 5972877321)) (node (lf 1459212463857246212) (lf 6789140486433576091660) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 139104127639725) (lf 8781713118765142343716) (lf 139104127639725) (lf 139104127639725)) (lf 123154966773776)) (node (node (lf 3154485291) (lf 135247849324571) (lf 3154485291) (lf 3154485291)) (node (lf 794701) (lf 1153022669206519822) (lf 794701) (lf 794701)) (node (lf 7852433461) (lf 9003083092232709718120) (lf 7852433461) (lf 7852433461)) (lf 131953073193006)))) (node (node (node (node (lf 1138821) (lf 123158187999296) (lf 1138821) (lf 1138821)) (node (lf 1062952877763674276) (lf 891803996086911014) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 48933972254741) (lf 8707538824106122330132) (lf 48933972254741) (lf 48933972254741)) (lf 135805995245751)) (node (node (lf 9887797105876965343236) (lf 138551351017536) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 9002857885867424759972) (lf 1130534362850115672) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728667) (lf 8560117995003019984918) (lf 1728667) (lf 1728667)) (lf 3162391)) (node (node (lf 12013723795) (lf 1130531058946473992) (lf 12013723795) (lf 12013723795)) (node (lf 1548349) (lf 1107960283042938888) (lf 1548349) (lf 1548349)) (node (lf 7047274567) (lf 1071965570347876384) (lf 7047274567) (lf 7047274567)) (lf 3490145)) (node (node (lf 18144022421519) (lf 747682760227078164) (lf 18144022421519) (lf 18144022421519)) (node (lf 15638143175) (lf 8781713105571002810380) (lf 15638143175) (lf 15638143175)) (node (lf 909419) (lf 8781623057767711047736) (lf 909419) (lf 909419)) (lf 9297942718657935556624))) (node (node (node (lf 9463472261) (lf 94568603549726) (lf 9463472261) (lf 9463472261)) (node (lf 131404458745999) (lf 1130511270958104632) (lf 131404458745999) (lf 131404458745999)) (node (lf 48934106488855) (lf 140747420729364) (lf 48934106488855) (lf 48934106488855)) (lf 7852466233)) (node (node (lf 2080514063) (lf 9297969755648862617644) (lf 2080514063) (lf 2080514063)) (node (lf 105015777091735) (lf 1130537662727225452) (lf 105015777091735) (lf 105015777091735)) (node (lf 16980353229) (lf 1153040261929697302) (lf 16980353229) (lf 16980353229)) (lf 3178801)) (node (node (lf 2080563219) (lf 1130493675819008012) (lf 2080563219) (lf 2080563219)) (node (lf 4362592287) (lf 8707836055084459556872) (lf 4362592287) (lf 4362592287)) (node (lf 16577781927) (lf 1099008059235991584) (lf 16577781927) (lf 16577781927)) (lf 3375481)) (node (node (lf 4362346513) (lf 1130537656821645332) (lf 4362346513) (lf 4362346513)) (node (lf 128656552321162) (lf 738668406630514702) (lf 128656552321162) (lf 128656552321162)) (node (lf 7584211049) (lf 9003074065242245660740) (lf 7584211049) (lf 7584211049)) (lf 123155906297886))) (node (node (node (lf 2617368583) (lf 7527091324072197799966) (lf 2617368583) (lf 2617368583)) (node (lf 1369155863667114000) (lf 1130512371275055172) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 9076798002144061571222) (lf 9003056024455457079316) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9445872513899808129212)) (node (node (lf 1187857) (lf 8855355988668131672116) (lf 1187857) (lf 1187857)) (node (lf 3825655861) (lf 639585916024897544) (lf 3825655861) (lf 3825655861)) (node (lf 843877) (lf 1062939679260966944) (lf 843877) (lf 843877)) (lf 3522881)) (node (node (lf 963870386419851410) (lf 1098963530625744908) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362543137) (lf 1153003977374351372) (lf 4362543137) (lf 4362543137)) (node (lf 68727060930667) (lf 7969885242734605287460) (lf 68727060930667) (lf 68727060930667)) (lf 3506559)) (node (node (lf 1324087980348203014) (lf 107762541953056) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 990904631520952460) (lf 7969732108252646506510) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577896691) (lf 8781695132953935151192) (lf 16577896691) (lf 16577896691)) (lf 100067101294636))) (node (node (node (lf 1188959098322862084) (lf 112161863598126) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 101716973740197) (lf 1130522267014070342) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101272277) (lf 972859988789952534) (lf 15101272277) (lf 15101272277)) (lf 3195139)) (node (node (lf 2214731785) (lf 1130480481410842632) (lf 2214731785) (lf 2214731785)) (node (lf 1564861) (lf 7969669054559328321544) (lf 1564861) (lf 1564861)) (node (lf 7852564549) (lf 1044936275599491104) (lf 7852564549) (lf 7852564549)) (lf 3293523)) (node (node (lf 5972959253) (lf 1130512367651176462) (lf 5972959253) (lf 5972959253)) (node (lf 14295867589) (lf 1153011673955860492) (lf 14295867589) (lf 14295867589)) (node (lf 132507057823917) (lf 9076861025044543668262) (lf 132507057823917) (lf 132507057823917)) (lf 6420178585559972954128)) (node (node (lf 11745452171) (lf 747687708499165220) (lf 11745452171) (lf 11745452171)) (node (lf 794641) (lf 8707836058382994440206) (lf 794641) (lf 794641)) (node (lf 134706483601589) (lf 9076870070726705397868) (lf 134706483601589) (lf 134706483601589)) (lf 112162266251316)))) (node (node (node (node (lf 1204363) (lf 123158993305676) (lf 1204363) (lf 1204363)) (node (lf 1062952877763625100) (lf 1044926383417786406) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119311307530437) (lf 1153003977911222292) (lf 119311307530437) (lf 119311307530437)) (lf 135805928128694)) (node (node (lf 112711552835723) (lf 131955086458956) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002857885867424645268) (lf 1062977065811017832) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810525) (lf 1153022669743390742) (lf 1810525) (lf 1810525)) (lf 3440927)) (node (node (lf 1220629) (lf 1130534357481406472) (lf 1220629) (lf 1220629)) (node (lf 4094074925) (lf 8707610875103090622472) (lf 4094074925) (lf 4094074925)) (node (lf 7449927719) (lf 1044953867785797664) (lf 7449927719) (lf 7449927719)) (lf 3260771)) (node (node (lf 10551816850382935736334) (lf 882790749048438804) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 14564237449) (lf 1153052355886694412) (lf 14564237449) (lf 14564237449)) (node (lf 132507192058031) (lf 8781695115361749106744) (lf 132507192058031) (lf 132507192058031)) (lf 7822338300747308433424))) (node (node (node (lf 10000375941) (lf 117658348077086) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664260750) (lf 1130522266074546232) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12618104419557713788998) (lf 7231952420594004721684) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 2072827)) (node (node (lf 96216999387275) (lf 7896026214343152943150) (lf 96216999387275) (lf 96216999387275)) (node (lf 135802102669463) (lf 140754334613612) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843297) (lf 8781713111068560949270) (lf 1843297) (lf 1843297)) (lf 3277107)) (node (node (lf 30238650327059) (lf 1130504670935449612) (lf 30238650327059) (lf 30238650327059)) (node (lf 516151) (lf 8707908112678497615880) (lf 516151) (lf 516151)) (node (lf 1621357445551800420) (lf 140753461166112) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3187075)) (node (node (lf 1315079681447600132) (lf 747682760361295894) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 7315497029) (lf 891790796242812942) (lf 7315497029) (lf 7315497029)) (node (lf 925805) (lf 8560262136579375169606) (lf 925805) (lf 925805)) (lf 1425454))) (node (node (node (lf 4765048839) (lf 7822284265248361283614) (lf 4765048839) (lf 4765048839)) (node (lf 12282405043) (lf 1130531062973005892) (lf 12282405043) (lf 12282405043)) (node (lf 1777753) (lf 9076861015148939018260) (lf 1777753) (lf 1777753)) (lf 25636487230)) (node (node (lf 18143082831881) (lf 7896125297933001785398) (lf 18143082831881) (lf 18143082831881)) (node (lf 4362543157) (lf 6051198663690790535176) (lf 4362543157) (lf 4362543157)) (node (lf 1990885) (lf 828753594659684384) (lf 1990885) (lf 1990885)) (lf 3227973)) (node (node (lf 2214780949) (lf 140747891376140) (lf 2214780949) (lf 2214780949)) (node (lf 106115624304824) (lf 891789696731185164) (lf 106115624304824) (lf 106115624304824)) (node (lf 62129722466349) (lf 9002902910864219226148) (lf 62129722466349) (lf 62129722466349)) (lf 94567664025616)) (node (node (lf 100617059360903) (lf 138003205521440) (lf 100617059360903) (lf 100617059360903)) (node (lf 1062970472097415308) (lf 9002749776382260445198) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16577880243) (lf 9076861052532334362712) (lf 16577880243) (lf 16577880243)) (lf 117659287601196))) (node (node (node (lf 1138699) (lf 112162266251316) (lf 1138699) (lf 1138699)) (node (lf 134702322573477) (lf 1130533262130511942) (lf 134702322573477) (lf 134702322573477)) (node (lf 1558296054108602394) (lf 1107967979624333334) (lf 1558296054108602394) (lf 1558296054108602394)) (lf 3449251)) (node (node (lf 79724190736521) (lf 85221278220296) (lf 79724190736521) (lf 79724190736521)) (node (lf 2056381) (lf 9076473698983914684424) (lf 2056381) (lf 2056381)) (node (lf 16443580645) (lf 1107986671322202144) (lf 16443580645) (lf 16443580645)) (lf 3359063)) (node (node (lf 3825475593) (lf 1130531059349127182) (lf 3825475593) (lf 3825475593)) (node (lf 14295801989) (lf 8707691942095406694412) (lf 14295801989) (lf 14295801989)) (node (lf 139104127590605) (lf 7969876246530466807864) (lf 139104127590605) (lf 139104127590605)) (lf 98965710602256)) (node (node (lf 3020201997) (lf 1130512369127571492) (lf 3020201997) (lf 3020201997)) (node (lf 5839167571) (lf 9003056021156922195982) (lf 5839167571) (lf 5839167571)) (lf 1135041812513980628) (lf 131953475846196)))) (node (node (node (node (lf 1409359877) (lf 131955623329876) (lf 1409359877) (lf 1409359877)) (node (lf 7449468943) (lf 1071947981182058534) (lf 7449468943) (lf 7449468943)) (node (lf 134704470204565) (lf 882786895388737556) (lf 134704470204565) (lf 134704470204565)) (lf 7986913385)) (node (node (lf 112711552835717) (lf 138552693194836) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424633159703) (lf 1099005862830047336) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241820749) (lf 8707754997987748134934) (lf 6241820749) (lf 6241820749)) (lf 3195173)) (node (node (lf 117110136283269) (lf 1130538755527983112) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953559213) (lf 8707691939896383438856) (lf 12953559213) (lf 12953559213)) (node (lf 16040927463) (lf 1108004263508508704) (lf 16040927463) (lf 16040927463)) (lf 3228009)) (node (node (lf 999886538786652302) (lf 972862741596012564) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 118760544960648) (lf 1153002877996924942) (lf 118760544960648) (lf 118760544960648)) (node (lf 131957436268718) (lf 9076861034940148318264) (lf 131957436268718) (lf 131957436268718)) (lf 94568603549726))) (node (node (node (lf 13221666949) (lf 6420241643651337650206) (lf 13221666949) (lf 13221666949)) (node (lf 7583686701) (lf 1130533261190987832) (lf 7583686701) (lf 7583686701)) (node (lf 122610110881943) (lf 9076626827968315326484) (lf 122610110881943) (lf 122610110881943)) (lf 1711436585663037532)) (node (node (lf 96217938911371) (lf 8855355985369596788782) (lf 96217938911371) (lf 96217938911371)) (node (lf 7010591510958326464662) (lf 1108016360619688046) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 141302345490649) (lf 9076870023447705403414) (lf 141302345490649) (lf 141302345490649)) (lf 3359035)) (node (node (lf 118208171532435) (lf 1130512367516958732) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953575607) (lf 1153051256106614792) (lf 12953575607) (lf 12953575607)) (node (lf 7449976939) (lf 7305658340891777351716) (lf 7449976939) (lf 7449976939)) (lf 3416479)) (node (node (lf 99517413499013) (lf 1130512368188047382) (lf 99517413499013) (lf 99517413499013)) (node (lf 59928551661581) (lf 1071934784021987342) (lf 59928551661581) (lf 59928551661581)) (node (lf 141303419363561) (lf 9076843028238220197958) (lf 141303419363561) (lf 141303419363561)) (lf 1671244))) (node (node (node (lf 13355786375) (lf 9298113863140357341214) (lf 13355786375) (lf 13355786375)) (node (lf 16308953267) (lf 1130534361507938372) (lf 16308953267) (lf 16308953267)) (node (lf 6510288983) (lf 9076897043945958047764) (lf 6510288983) (lf 6510288983)) (lf 141304224555201)) (node (node (lf 2214731791) (lf 7896161338824648720460) (lf 2214731791) (lf 2214731791)) (node (lf 105565532897460) (lf 8781316786604770230280) (lf 105565532897460) (lf 105565532897460)) (node (lf 133056612319460) (lf 1044926379994693664) (lf 133056612319460) (lf 133056612319460)) (lf 3211591)) (node (node (lf 2214780937) (lf 137998239006734) (lf 2214780937) (lf 2214780937)) (node (lf 140750441922744) (lf 1071933684510359564) (lf 140750441922744) (lf 140750441922744)) (node (lf 139104396091627) (lf 8707836070477622345764) (lf 139104396091627) (lf 139104396091627)) (lf 105562780467216)) (node (node (lf 126455515504774) (lf 138004547862560) (lf 126455515504774) (lf 126455515504774)) (node (lf 909327) (lf 7305739393590442262542) (lf 909327) (lf 909327)) (node (lf 8389566565) (lf 8781713156148537688168) (lf 8389566565) (lf 8389566565)) (lf 100067235512366))) (node (node (node (lf 13624254603) (lf 112162400469046) (lf 13624254603) (lf 13624254603)) (node (lf 134702859493557) (lf 1130538759688732742) (lf 134702859493557) (lf 134702859493557)) (node (lf 2056413) (lf 1153011674626949142) (lf 2056413) (lf 2056413)) (lf 3211529)) (node (node (lf 9731948684) (lf 1130504670667014152) (lf 9731948684) (lf 9731948684)) (node (lf 2056383) (lf 828737101985218568) (lf 2056383) (lf 2056383)) (node (lf 15906676933) (lf 1044942872669356064) (lf 15906676933) (lf 15906676933)) (lf 3359067)) (node (node (lf 10330573028833030750228) (lf 1130534357884059662) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 1630279) (lf 8560172032700990390284) (lf 1630279) (lf 1630279)) (node (lf 9298240007368016167084) (lf 7969885253729721565240) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 116557896908816)) (node (node (lf 95119232770189) (lf 1130533259848810532) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 1153051256509267982) (lf 14295916691) (lf 14295916691)) (lf 1135041811574325428) (lf 116560447045686))))) (node (node (node (node (node (lf 90119) (lf 112163071557696) (lf 90119) (lf 90119)) (node (lf 130303739076749) (lf 1130504672680280102) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 6789077440436839301140) (lf 1744981) (lf 1744981)) (lf 7986667575)) (node (node (lf 1155085) (lf 117660629778496) (lf 1155085) (lf 1155085)) (node (lf 134702859460757) (lf 1062968269717995608) (lf 134702859460757) (lf 134702859460757)) (node (lf 1826971) (lf 7231952421693516349462) (lf 1826971) (lf 1826971)) (lf 3244301)) (node (node (lf 10134659219) (lf 972862740790706184) (lf 10134659219) (lf 10134659219)) (node (lf 2056363) (lf 1062924286098145288) (lf 2056363) (lf 2056363)) (node (lf 1892455) (lf 972886377069330464) (lf 1892455) (lf 1892455)) (lf 3375457)) (node (node (lf 1269907) (lf 85222083526676) (lf 1269907) (lf 1269907)) (node (lf 14564253893) (lf 8707836057283482812428) (lf 14564253893) (lf 14564253893)) (node (lf 1957999) (lf 1153030368606601272) (lf 1957999) (lf 1957999)) (lf 7527046280379342618640))) (node (node (node (lf 2483200005) (lf 131956428636256) (lf 2483200005) (lf 2483200005)) (node (lf 105015105872015) (lf 1130538757541249062) (lf 105015105872015) (lf 105015105872015)) (node (lf 1761367) (lf 1071938082556870676) (lf 1761367) (lf 1761367)) (lf 7986683961)) (node (node (lf 918828891447050372) (lf 7527055302971760164908) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101717107957911) (lf 1071986464089030764) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980386013) (lf 8707836062781040951318) (lf 16980386013) (lf 16980386013)) (lf 3211559)) (node (node (lf 954862087049461892) (lf 698140415009931276) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564735) (lf 9002893888271801679880) (lf 1564735) (lf 1564735)) (node (lf 16040911047) (lf 1108013059601661984) (lf 16040911047) (lf 16040911047)) (lf 3285391)) (node (node (lf 4362346527) (lf 1130533258775068692) (lf 4362346527) (lf 4362346527)) (node (lf 630859) (lf 8781325797102559870990) (lf 630859) (lf 630859)) (node (lf 7584211053) (lf 8707908145663846449220) (lf 7584211053) (lf 7584211053)) (lf 112160789856286))) (node (node (node (lf 1543577607) (lf 8855220868584682405918) (lf 1543577607) (lf 1543577607)) (node (lf 7583834129) (lf 1130538758749208632) (lf 7583834129) (lf 7583834129)) (node (lf 135804116066455) (lf 8707836061681529323540) (lf 135804116066455) (lf 135804116066455)) (lf 141304224719037)) (node (node (lf 783713206245908618) (lf 7084369478396991160372) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9076653868811560468630) (lf 630578716770140168) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140752589668572) (lf 891802890870751264) (lf 140752589668572) (lf 140752589668572)) (lf 3375425)) (node (node (lf 118209782145159) (lf 1130533258238197772) (lf 118209782145159) (lf 118209782145159)) (node (lf 12819226783) (lf 1153002877862707212) (lf 12819226783) (lf 12819226783)) (node (lf 15772246187) (lf 7305793448880598712356) (lf 15772246187) (lf 15772246187)) (lf 3408255)) (node (node (lf 125356406513796) (lf 90170355646496) (lf 125356406513796) (lf 125356406513796)) (node (lf 121509793800333) (lf 6789140487533087719438) (lf 121509793800333) (lf 121509793800333)) (node (lf 140753663541480) (lf 1153052359779008582) (lf 140753663541480) (lf 140753663541480)) (lf 2064508))) (node (node (node (lf 13355901063) (lf 138550008840236) (lf 13355901063) (lf 13355901063)) (node (lf 31339638464533) (lf 140750642249755) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709622509781) (lf 828744798566613014) (lf 123709622509781) (lf 123709622509781)) (lf 141303352131776)) (node (node (lf 2214731789) (lf 9298239994716249522262) (lf 2214731789) (lf 2214731789)) (node (lf 516157) (lf 6124994647185017716744) (lf 516157) (lf 516157)) (node (lf 7047258149) (lf 882806686598234144) (lf 7047258149) (lf 7047258149)) (lf 3211601)) (node (node (lf 5973155863) (lf 882790748645785614) (lf 5973155863) (lf 5973155863)) (node (lf 1459221259950268420) (lf 7305649320498383061004) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 130307900154029) (lf 9076861023945032040484) (lf 130307900154029) (lf 130307900154029)) (lf 131951059927056)) (node (node (lf 11745468587) (lf 135250333057056) (lf 11745468587) (lf 11745468587)) (node (lf 925773) (lf 1153029266276384782) (lf 925773) (lf 925773)) (node (lf 68727329169461) (lf 9076870068527682142312) (lf 68727329169461) (lf 68727329169461)) (lf 138550143057966)))) (node (node (node (node (lf 1204357) (lf 131954281152576) (lf 1204357) (lf 1204357)) (node (lf 1062944631225090188) (lf 1130512369261789222) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327403610133) (lf 8781325800401094754324) (lf 64327403610133) (lf 64327403610133)) (lf 135805189939383)) (node (node (lf 81000834017446539126980612) (lf 116561923440716) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9002857885867424759956) (lf 1130537661385048152) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056395) (lf 8707691947592964833302) (lf 2056395) (lf 2056395)) (lf 3424537)) (node (node (lf 14161207443) (lf 1062934733338279944) (lf 14161207443) (lf 14161207443)) (node (lf 4362575925) (lf 140746615422984) (lf 4362575925) (lf 4362575925)) (node (lf 7047274535) (lf 1098987168514752544) (lf 7047274535) (lf 7047274535)) (lf 3514795)) (node (node (lf 10551681742394114621454) (lf 1130494775867523092) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 14564253833) (lf 9003074034455920082956) (lf 14564253833) (lf 14564253833)) (node (lf 909415) (lf 9002983986652628320312) (lf 909415) (lf 909415)) (lf 7822230214356251344912))) (node (node (node (lf 10000343173) (lf 95668115193886) (lf 10000343173) (lf 10000343173)) (node (lf 855780147877691534) (lf 891813891691561016) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426915254295) (lf 7305649324896429572116) (lf 65426915254295) (lf 65426915254295)) (lf 7047159865)) (node (node (lf 3154370575) (lf 7822338316140471222316) (lf 3154370575) (lf 3154370575)) (node (lf 135802505339063) (lf 1108015258624950299) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101321431) (lf 8781695096670051434518) (lf 15101321431) (lf 15101321431)) (lf 3211569)) (node (node (lf 3691241495) (lf 747682759690207244) (lf 3691241495) (lf 3691241495)) (node (lf 532543) (lf 8781623031379431981064) (lf 532543) (lf 532543)) (node (lf 15503777959) (lf 1108015258624950304) (lf 15503777959) (lf 15503777959)) (lf 3408249)) (node (node (lf 6509830161) (lf 1130538756333289492) (lf 6509830161) (lf 6509830161)) (node (lf 1679437) (lf 747675606019473422) (lf 1679437) (lf 1679437)) (node (lf 925807) (lf 9076861041537218084932) (lf 925807) (lf 925807)) (lf 131951999451166))) (node (node (node (lf 4764852231) (lf 7822239229252087496734) (lf 4764852231) (lf 4764852231)) (node (lf 1466419) (lf 972885282054144068) (lf 1466419) (lf 1466419)) (node (lf 9076770979996205891734) (lf 1153049057888632852) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9335178535360133824700)) (node (node (lf 9346855575561) (lf 9298077846437966217268) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362543159) (lf 7969633025762309292040) (lf 4362543159) (lf 4362543159)) (node (lf 1594336947366314084) (lf 1071946878649925664) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3547567)) (node (node (lf 963870385950048390) (lf 1130537656284774412) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11806208975238779568160) (lf 738667307118886924) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 68726792478765) (lf 8560181053094384680996) (lf 68726792478765) (lf 68726792478765)) (lf 3539327)) (node (node (lf 1324114369164197927) (lf 138001863180320) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1062962225558880396) (lf 8560027918612425900046) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16443662547) (lf 9003056061838852423768) (lf 16443662547) (lf 16443662547)) (lf 105564659515436))) (node (node (node (lf 9731907719) (lf 117659421818926) (lf 9731907719) (lf 9731907719)) (node (lf 101716973740181) (lf 1044943975603830854) (lf 101716973740181) (lf 101716973740181)) (node (lf 123159866687700) (lf 1044917583901622294) (lf 123159866687700) (lf 123159866687700)) (lf 3219847)) (node (node (lf 2214731785) (lf 698136016694919176) (lf 2214731785) (lf 2214731785)) (node (lf 1548467) (lf 8707538817509052563464) (lf 1548467) (lf 1548467)) (node (lf 7852564517) (lf 1062950674377408544) (lf 7852564517) (lf 7852564517)) (lf 3375445)) (node (node (lf 3825377289) (lf 972862741193359374) (lf 3825377289) (lf 3825377289)) (node (lf 15369609413) (lf 1153012773467504652) (lf 15369609413) (lf 15369609413)) (node (lf 139104396091597) (lf 9003083055948826001446) (lf 139104396091597) (lf 139104396091597)) (lf 8264852992934283558928)) (node (node (lf 15772016811) (lf 828752501791981604) (lf 15772016811) (lf 15772016811)) (node (lf 925713) (lf 8781623034677966864398) (lf 925713) (lf 925713)) (node (lf 139104664461525) (lf 9076897092324469669996) (lf 139104664461525) (lf 139104664461525)) (lf 116560312827956)))) (node (node (node (node (lf 80273610948740) (lf 131955086458956) (lf 80273610948740) (lf 80273610948740)) (node (lf 1433647) (lf 1130531060959739942) (lf 1433647) (lf 1433647)) (node (lf 134704738771141) (lf 738671705165398036) (lf 134704738771141) (lf 134704738771141)) (lf 1112522164304265398)) (node (node (lf 95117487743109) (lf 138552156323916) (lf 95117487743109) (lf 95117487743109)) (node (lf 1499191) (lf 1130533264412213352) (lf 1499191) (lf 1499191)) (node (lf 6510321749) (lf 9076680872263355498518) (lf 6510321749) (lf 6510321749)) (lf 3490079)) (node (node (lf 5704425477) (lf 1098963530357309448) (lf 5704425477) (lf 5704425477)) (node (lf 8389107765) (lf 7231952413996934955016) (lf 8389107765) (lf 8389107765)) (node (lf 7986798663) (lf 1062968266563715104) (lf 7986798663) (lf 7986798663)) (lf 3309923)) (node (node (lf 105014031999119) (lf 1130511268542185492) (lf 105014031999119) (lf 105014031999119)) (node (lf 15637979273) (lf 666610812324053006) (lf 15637979273) (lf 15637979273)) (node (lf 131957436268774) (lf 9003056044246666379320) (lf 131957436268774) (lf 131957436268774)) (lf 9298113855443775946768))) (node (node (node (lf 11074117765) (lf 123155906297886) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176664227982) (lf 1044936279022436408) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104419557713788950) (lf 7969822183543728963604) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2056435)) (node (node (lf 87420906365063) (lf 7896071250339426730030) (lf 87420906365063) (lf 87420906365063)) (node (lf 100617327796375) (lf 1099009161364930670) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321697) (lf 9003074039953478221846) (lf 6510321697) (lf 6510321697)) (lf 3391797)) (node (node (lf 47832447049751) (lf 882790748511567884) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243487) (lf 8781713103371979554824) (lf 4228243487) (lf 4228243487)) (node (lf 16175145191) (lf 1108019656671526944) (lf 16175145191) (lf 16175145191)) (lf 3219847)) (node (node (lf 1315106070263595045) (lf 1130494776001740822) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 5167947789) (lf 972855590743441422) (lf 5167947789) (lf 5167947789)) (node (lf 925801) (lf 8707836089169320017990) (lf 925801) (lf 925801)) (lf 1474612))) (node (node (node (lf 9597689991) (lf 8855301933377975222302) (lf 9597689991) (lf 9597689991)) (node (lf 12148170899) (lf 1062957274601717828) (lf 12148170899) (lf 12148170899)) (node (lf 5973401685) (lf 1153051256911921172) (lf 5973401685) (lf 5973401685)) (lf 210014640652350)) (node (node (lf 1140973577) (lf 8855401025763917086774) (lf 1140973577) (lf 1140973577)) (node (lf 466997) (lf 6789068426640514777096) (lf 466997) (lf 466997)) (node (lf 1925351) (lf 882796790993436704) (lf 1925351) (lf 1925351)) (lf 3293509)) (node (node (lf 1543675913) (lf 698139315632504846) (lf 1543675913) (lf 1543675913)) (node (lf 1153027620231151800) (lf 972854491231813644) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 68726792429613) (lf 9076689887159191650340) (lf 68726792429613) (lf 68726792429613)) (lf 95667175669776)) (node (node (lf 127005875364007) (lf 127553751547936) (lf 127005875364007) (lf 127005875364007)) (node (lf 614471) (lf 9076536752677232869390) (lf 614471) (lf 614471)) (node (lf 16309182643) (lf 9076870059731589120088) (lf 16309182643) (lf 16309182643)) (lf 131952938975276))) (node (node (node (lf 1006739467) (lf 116560312827956) (lf 1006739467) (lf 1006739467)) (node (lf 134702322573461) (lf 1071965573368102982) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827037) (lf 140747554947094) (lf 1827037) (lf 1827037)) (lf 3482023)) (node (node (lf 79724123619464) (lf 738675560167014408) (lf 79724123619464) (lf 79724123619464)) (node (lf 1564851) (lf 1153003977105915912) (lf 1564851) (lf 1564851)) (node (lf 15638241477) (lf 140749836845088) (lf 15638241477) (lf 15638241477)) (lf 3424599)) (node (node (lf 5972959241) (lf 1062934733740933134) (lf 5972959241) (lf 5972959241)) (node (lf 15369543813) (lf 9002839847275296391180) (lf 15369543813) (lf 15369543813)) (node (lf 139104127590573) (lf 8707746009480191049784) (lf 139104127590573) (lf 139104127590573)) (lf 100065222246416)) (node (node (lf 7315234853) (lf 972867689868099620) (lf 7315234853) (lf 7315234853)) (node (lf 12470512451469814947858) (lf 1153049057485979662) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 1135041812513980596) (lf 138550545711156)))) (node (node (node (node (lf 2483101701) (lf 138552693194836) (lf 2483101701) (lf 2483101701)) (node (lf 91277957943849737030778894) (lf 1130534359494672422) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9003002018649834406084) (lf 891794094777696276) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7986913369)) (node (node (lf 774698310208405636) (lf 123159664394326) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93696104730989123407855638) (lf 1130537662458789992) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369941) (lf 8781541974282720559126) (lf 8389369941) (lf 8389369941)) (lf 3227941)) (node (node (lf 98966046916740) (lf 140747891343368) (lf 98966046916740) (lf 98966046916740)) (node (lf 16980123837) (lf 8781478916191355863048) (lf 16980123837) (lf 16980123837)) (node (lf 16577798375) (lf 140751984590880) (lf 16577798375) (lf 16577798375)) (lf 3309929)) (node (node (lf 999903581552459926) (lf 1130522263658627092) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 127556637982856) (lf 6051207674188580175886) (lf 127556637982856) (lf 127556637982856)) (node (lf 131957436235950) (lf 9076870042139403075640) (lf 131957436235950) (lf 131957436235950)) (lf 95668115193886))) (node (node (node (lf 13221798021) (lf 7084324430306089467934) (lf 13221798021) (lf 13221798021)) (node (lf 4362461201) (lf 1071957876786708536) (lf 4362461201) (lf 4362461201)) (node (lf 135804250415303) (lf 9002893894868871446548) (lf 135804250415303) (lf 135804250415303)) (lf 1711436585663037500)) (node (node (lf 96217938911367) (lf 7896161322331974303790) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076653869361651925158) (lf 1130538762373087342) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 141302345474265) (lf 1153052356557783062) (lf 141302345474265) (lf 141302345474265)) (lf 3391803)) (node (node (lf 118209782145171) (lf 972862741059141644) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953575599) (lf 9076870015751124008968) (lf 12953575599) (lf 12953575599)) (node (lf 16040960235) (lf 8781397866791225835556) (lf 16040960235) (lf 16040960235)) (lf 3441021)) (node (node (lf 125906229502117) (lf 1044920335768289302) (lf 125906229502117) (lf 125906229502117)) (node (lf 130305886871749) (lf 1098956382188863502) (lf 130305886871749) (lf 130305886871749)) (node (lf 141303419347177) (lf 1153049061244076102) (lf 141303419347177) (lf 141303419347177)) (lf 1736788))) (node (node (node (lf 10134610055) (lf 8855401012569777553438) (lf 10134610055) (lf 10134610055)) (node (lf 16308920467) (lf 1098986071620747332) (lf 16308920467) (lf 16308920467)) (node (lf 729175) (lf 1153055654958497812) (lf 729175) (lf 729175)) (lf 141303419248833)) (node (node (lf 139279) (lf 8265096220299510841420) (lf 139279) (lf 139279)) (node (lf 105565532897460) (lf 9002677715489687502856) (lf 105565532897460) (lf 105565532897460)) (node (lf 1876069) (lf 1062940778772611104) (lf 1876069) (lf 1876069)) (lf 3293511)) (node (node (lf 3825475607) (lf 738675560569667598) (lf 3825475607) (lf 3825475607)) (node (lf 140750441906360) (lf 1098955282677235724) (lf 140750441906360) (lf 140750441906360)) (node (lf 132507057873101) (lf 8781623046772594769956) (lf 132507057873101) (lf 132507057873101)) (lf 112159850332176)) (node (node (lf 126456052375686) (lf 130852286480416) (lf 126456052375686) (lf 126456052375686)) (node (lf 7449698319) (lf 8707691943194918322190) (lf 7449698319) (lf 7449698319)) (node (lf 8389566549) (lf 9003074085033454960744) (lf 8389566549) (lf 8389566549)) (lf 105564793733166))) (node (node (node (lf 11476787339) (lf 117659958689846) (lf 11476787339) (lf 11476787339)) (node (lf 101716973625493) (lf 140750777180230) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810587) (lf 6789149499130388987926) (lf 1810587) (lf 1810587)) (lf 3227913)) (node (node (lf 9731948680) (lf 882790748243132424) (lf 9731948680) (lf 9731948680)) (node (lf 1466539) (lf 882780298318970888) (lf 1466539) (lf 1466539)) (node (lf 15906676901) (lf 1062957271447273504) (lf 15906676901) (lf 15906676901)) (lf 3391835)) (node (node (lf 10330573028833030750216) (lf 1098963530759962638) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 5839052807) (lf 9076680866765797359628) (lf 5839052807) (lf 5839052807)) (node (lf 8855504637150434525356) (lf 8707755016679445807160) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 117657408552976)) (node (node (lf 130303739125925) (lf 1071946881670430756) (lf 130303739125925) (lf 130303739125925)) (node (lf 16309215443) (lf 9003083042754686468110) (lf 16309215443) (lf 16309215443)) (lf 2023543) (lf 117659958689846))))) (node (node (node (node (node (lf 1161938600137375748) (lf 116561118134336) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 130304812884109) (lf 882796796832153638) (lf 130304812884109) (lf 130304812884109)) (node (lf 64327135158341) (lf 7305586274501646270484) (lf 64327135158341) (lf 64327135158341)) (lf 7986896951)) (node (node (lf 42334217707533) (lf 123158187999296) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702322458773) (lf 1130533263338471512) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728715) (lf 7305739397988488773654) (lf 1728715) (lf 1728715)) (lf 3162383)) (node (node (lf 12013707411) (lf 1130522262853320712) (lf 12013707411) (lf 12013707411)) (node (lf 2056347) (lf 1071931485487104008) (lf 2056347) (lf 2056347)) (node (lf 7449944167) (lf 1044943972181000224) (lf 7449944167) (lf 7449944167)) (lf 3408225)) (node (node (lf 1269899) (lf 137998641659924) (lf 1269899) (lf 1269899)) (node (lf 15637995717) (lf 8707908114877520871436) (lf 15637995717) (lf 15637995717)) (node (lf 925807) (lf 8560262128882793775160) (lf 925807) (lf 925807)) (lf 7084333429808762830864))) (node (node (node (lf 4630683653) (lf 138553498501216) (lf 4630683653) (lf 4630683653)) (node (lf 131404458746023) (lf 140748629696550) (lf 131404458746023) (lf 131404458746023)) (node (lf 48934106587207) (lf 1098959680723746836) (lf 48934106587207) (lf 48934106587207)) (lf 7852597337)) (node (node (lf 918828891648401540) (lf 7527082324569524437036) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 135802102669491) (lf 1130534364192292972) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832804045) (lf 8781623039076013375510) (lf 14832804045) (lf 14832804045)) (lf 3309863)) (node (node (lf 116560313360516) (lf 85221546655756) (lf 116560313360516) (lf 116560313360516)) (node (lf 4362592311) (lf 8707754990291166740488) (lf 4362592311) (lf 4362592311)) (node (lf 16040911015) (lf 140753058463776) (lf 16040911015) (lf 16040911015)) (lf 3482023)) (node (node (lf 6509830175) (lf 1071941933398343700) (lf 6509830175) (lf 6509830175)) (node (lf 15772262603) (lf 9076473702282449567758) (lf 15772262603) (lf 15772262603)) (node (lf 7584211053) (lf 1153049061109858372) (lf 7584211053) (lf 7584211053)) (lf 116558836432926))) (node (node (node (lf 2617319431) (lf 7822230222052832739358) (lf 2617319431) (lf 2617319431)) (node (lf 1369155862459154448) (lf 140749837656120) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 9076798002144061571270) (lf 9002983966861419020308) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 141304224653533)) (node (node (lf 783713206245908614) (lf 7822284277342989189172) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1515577) (lf 7969624018563054534664) (lf 1515577) (lf 1515577)) (node (lf 140752589668568) (lf 972867685371379744) (lf 140752589668568) (lf 140752589668568)) (lf 3408193)) (node (node (lf 819742003734659206) (lf 1071941932861472780) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 864796144030826654) (lf 6789077436038792790028) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9224444023324234301610) (lf 7969876235535350530084) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3441023)) (node (node (lf 1026919682631049348) (lf 91269867290656) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 130305886822541) (lf 7231862345302922264590) (lf 130305886822541) (lf 130305886822541)) (node (lf 140753663525096) (lf 1153056757825585222) (lf 140753663525096) (lf 140753663525096)) (lf 95669054717996))) (node (node (node (lf 13356032135) (lf 100067235512366) (lf 13356032135) (lf 13356032135)) (node (lf 64324987297813) (lf 140750642962500) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384981) (lf 882787994900365334) (lf 14564384981) (lf 14564384981)) (lf 3162371)) (node (node (lf 2214731789) (lf 138005084799003) (lf 2214731789) (lf 2214731789)) (node (lf 516147) (lf 6789077433839769534472) (lf 516147) (lf 516147)) (node (lf 7315693637) (lf 891813885987192864) (lf 7315693637) (lf 7315693637)) (lf 3244369)) (node (node (lf 2214764553) (lf 1130511268139532302) (lf 2214764553) (lf 2214764553)) (node (lf 1459221260487139332) (lf 7969732107153134878732) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 139104396091621) (lf 9076870031144286797860) (lf 139104396091621) (lf 139104396091621)) (lf 138548129792016)) (node (node (lf 11611234443) (lf 138005219033120) (lf 11611234443) (lf 11611234443)) (node (lf 630801) (lf 7969885230639977381902) (lf 630801) (lf 630801)) (node (lf 139104664576213) (lf 9076897090125446414440) (lf 139104664576213) (lf 139104664576213)) (lf 100067638165556)))) (node (node (node (node (lf 1138823) (lf 138551351017536) (lf 1138823) (lf 1138823)) (node (lf 1062952877763674252) (lf 972868789379727398) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327135043605) (lf 9002686729286012026900) (lf 64327135043605) (lf 64327135043605)) (lf 135805928259798)) (node (node (lf 95117487743115) (lf 117661435084876) (lf 95117487743115) (lf 95117487743115)) (node (lf 9002839869819446395028) (lf 1130538760896692312) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1663131) (lf 8781478923887937257494) (lf 1663131) (lf 1663131)) (lf 3359007)) (node (node (lf 14161436819) (lf 1130533257969762312) (lf 14161436819) (lf 14161436819)) (node (lf 4362575917) (lf 8707601867903835865096) (lf 4362575917) (lf 4362575917)) (node (lf 7986864231) (lf 1107994367903711264) (lf 7986864231) (lf 7986864231)) (lf 3539297)) (node (node (lf 10551816850933027127318) (lf 828747553519894548) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 15637995657) (lf 9076861010750892507148) (lf 15637995657) (lf 15637995657)) (node (lf 909359) (lf 9076770962947600744504) (lf 909359) (lf 909359)) (lf 9297969740255699828752))) (node (node (node (lf 11074084997) (lf 98966650126366) (lf 11074084997) (lf 11074084997)) (node (lf 1071961176664260774) (lf 1130512370469748792) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 47834326425623) (lf 9002749779680795328532) (lf 47834326425623) (lf 47834326425623)) (lf 1693418338862694456)) (node (node (lf 81604190059559036492267526) (lf 8855355984270085161004) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 101717107859607) (lf 1108015261108060268) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101321375) (lf 9076843001849941131286) (lf 15101321375) (lf 15101321375)) (lf 3244337)) (node (node (lf 5838725143) (lf 1130494775330652172) (lf 5838725143) (lf 5838725143)) (node (lf 4228309039) (lf 9076770936559321677832) (lf 4228309039) (lf 4228309039)) (node (lf 9076870068535266164902) (lf 140753326932000) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424633)) (node (node (lf 6510092321) (lf 85222217744406) (lf 6510092321) (lf 6510092321)) (node (lf 5167996997) (lf 828740400520101902) (lf 5167996997) (lf 5167996997)) (node (lf 7584194665) (lf 1153051260133146692) (lf 7584194665) (lf 7584194665)) (lf 138549069316126))) (node (node (node (lf 2617434119) (lf 8855256897381701435422) (lf 2617434119) (lf 2617434119)) (node (lf 3691421747) (lf 1130522266879852612) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061472918) (lf 8781713109969049321492) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 25636552814)) (node (node (lf 1140973581) (lf 9298239976024551850036) (lf 1140973581) (lf 1140973581)) (node (lf 466999) (lf 5534689829625983565832) (lf 466999) (lf 466999)) (node (lf 1892581) (lf 1107975676205760544) (lf 1892581) (lf 1892581)) (lf 3178821)) (node (node (lf 963870386419851398) (lf 1107970729880502284) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 141300197744825) (lf 828739301008474124) (lf 141300197744825) (lf 141300197744825)) (node (lf 68727060930637) (lf 8707755005684329529380) (lf 68727060930637) (lf 68727060930637)) (lf 86871082516496)) (node (node (lf 1324114368627269638) (lf 108862053597216) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1062970472097464460) (lf 8707601871202370748430) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16443662515) (lf 9076843038133824847960) (lf 16443662515) (lf 16443662515)) (lf 112161729380396))) (node (node (node (lf 9731907717) (lf 131953073193006) (lf 9731907717) (lf 9731907717)) (node (lf 134702591025331) (lf 1130531063107223622) (lf 134702591025331) (lf 134702591025331)) (node (lf 761939) (lf 1062931982679539734) (lf 761939) (lf 761939)) (lf 3350935)) (node (node (lf 139273) (lf 698139315229851656) (lf 139273) (lf 139273)) (node (lf 1548459) (lf 8781325793804024987656) (lf 1548459) (lf 1548459)) (node (lf 6778560549) (lf 1071957873766367264) (lf 6778560549) (lf 6778560549)) (lf 3391829)) (node (node (lf 5972860937) (lf 1130522263255973902) (lf 5972860937) (lf 5972860937)) (node (lf 13758931077) (lf 7231952416195958210572) (lf 13758931077) (lf 13758931077)) (node (lf 139104396091565) (lf 1153052357631524902) (lf 139104396091565) (lf 139104396091565)) (lf 94567664025616)) (node (node (lf 1053937981860438154) (lf 882795697320525860) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 7583932433) (lf 9076770939857856561166) (lf 7583932433) (lf 7583932433)) (node (lf 139104664461493) (lf 1153056760375722092) (lf 139104664461493) (lf 139104664461493)) (lf 117659824472116)))) (node (node (node (node (lf 1089541) (lf 138552156323916) (lf 1089541) (lf 1089541)) (node (lf 3154436111) (lf 1062940781927301158) (lf 3154436111) (lf 3154436111)) (node (lf 119311307415701) (lf 747678904554356756) (lf 119311307415701) (lf 119311307415701)) (lf 135805122822326)) (node (node (lf 112709673787525) (lf 123159530176596) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339772698647) (lf 1071984265065775208) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321741) (lf 1153029266813255702) (lf 6510321741) (lf 6510321741)) (lf 3522847)) (node (node (lf 5704687637) (lf 1130537656016338952) (lf 5704687637) (lf 5704687637)) (node (lf 8389107757) (lf 7305739390291907379208) (lf 8389107757) (lf 8389107757)) (node (lf 7986798631) (lf 1071975465952673824) (lf 7986798631) (lf 7986798631)) (lf 3178857)) (node (node (lf 122606218043535) (lf 891797948303196180) (lf 122606218043535) (lf 122606218043535)) (node (lf 15638143113) (lf 6051198666989325418510) (lf 15638143113) (lf 15638143113)) (node (lf 1080995317913796782) (lf 9076843020541638803512) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 8855446040869469945872))) (node (node (node (lf 13221601413) (lf 131951999451166) (lf 13221601413) (lf 13221601413)) (node (lf 8781505959233624260750) (lf 1130531062167699512) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104419557713690646) (lf 8707691946493453205524) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 2056427)) (node (node (lf 96216999387271) (lf 8855301942174068244526) (lf 96216999387271) (lf 96216999387271)) (node (lf 135801968418967) (lf 1130537662861443182) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510288929) (lf 9076861016248450646038) (lf 6510288929) (lf 6510288929)) (lf 3424565)) (node (node (lf 84023517546408279781031942) (lf 1130511268005314572) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 516143) (lf 9003074032256896827400) (lf 516143) (lf 516143)) (node (lf 16175145189) (lf 140753863868448) (lf 16175145189) (lf 16175145189)) (lf 3375485)) (node (node (lf 1315106069726666756) (lf 882790749182656534) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 6241755149) (lf 1044913185855111182) (lf 6241755149) (lf 6241755149)) (node (lf 132507192107241) (lf 8781623065464292442182) (lf 132507192107241) (lf 132507192107241)) (lf 1490998))) (node (node (node (lf 10134560903) (lf 9298023791147809767454) (lf 10134560903) (lf 10134560903)) (node (lf 16308936883) (lf 1130533261996294212) (lf 16308936883) (lf 16308936883)) (node (lf 5973401685) (lf 9003083046053221351444) (lf 5973401685) (lf 5973401685)) (lf 141304224686305)) (node (node (lf 1140973577) (lf 9298113881832055013440) (lf 1140973577) (lf 1140973577)) (node (lf 532537) (lf 7969660047360073564168) (lf 532537) (lf 532537)) (node (lf 1990887) (lf 891803990382395424) (lf 1990887) (lf 1990887)) (lf 3342661)) (node (node (lf 3825393685) (lf 698140415144149006) (lf 3825393685) (lf 3825393685)) (node (lf 1153027620231151800) (lf 1044912086343483404) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 68726792233005) (lf 1153030367264423972) (lf 68726792233005) (lf 68726792233005)) (lf 98965710602256)) (node (node (lf 100067236438150) (lf 138004279394336) (lf 100067236438150) (lf 100067236438150)) (node (lf 909383) (lf 1153011674090078222) (lf 909383) (lf 909383)) (node (lf 9224480056519836713138) (lf 9076897081329353392216) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 138550008840236))) (node (node (node (lf 9597722763) (lf 138550545711156) (lf 9597722763) (lf 9597722763)) (node (lf 103916265447589) (lf 1130534361642156102) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810643) (lf 7305649325995941199894) (lf 1810643) (lf 1810643)) (lf 3547567)) (node (node (lf 79724123619464) (lf 747682759421771784) (lf 79724123619464) (lf 79724123619464)) (node (lf 1564843) (lf 738665108095631368) (lf 1564843) (lf 1564843)) (node (lf 15638241445) (lf 891820483057057824) (lf 15638241445) (lf 15638241445)) (lf 3490135)) (node (node (lf 5973155873) (lf 1130533258372415502) (lf 5973155873) (lf 5973155873)) (node (lf 117111747289221) (lf 1153022669072302092) (lf 117111747289221) (lf 117111747289221)) (node (lf 139104127393965) (lf 9002893914660080746552) (lf 139104127393965) (lf 139104127393965)) (lf 105562780467216)) (node (node (lf 7315234829) (lf 1044925283906158628) (lf 7315234829) (lf 7315234829)) (node (lf 14430150867) (lf 9003074035555431710734) (lf 14430150867) (lf 14430150867)) (lf 1135041812513849524) (lf 105565330604086)))) (node (node (node (node (lf 4630585349) (lf 123159664394326) (lf 4630585349) (lf 4630585349)) (node (lf 96218744414351) (lf 1098969578946330662) (lf 96218744414351) (lf 96218744414351)) (node (lf 8117540287063797563540) (lf 972858889278324756) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 7986913337)) (node (node (lf 918813498284261508) (lf 131955757547606) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93696104703966975552176150) (lf 1108013062084804712) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8389369933) (lf 9076689879462610255894) (lf 8389369933) (lf 8389369933)) (lf 3309861)) (node (node (lf 116558232961156) (lf 698136016963354636) (lf 116558232961156) (lf 116558232961156)) (node (lf 12685058221) (lf 9002839845076273135624) (lf 12685058221) (lf 12685058221)) (node (lf 15638257863) (lf 1062977062656868384) (lf 15638257863) (lf 15638257863)) (lf 3342697)) (node (node (lf 999903581552459918) (lf 1044920335634071572) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1044953874094915720) (lf 6124994650483552600078) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 131407344877742) (lf 9076897063737167347768) (lf 131407344877742) (lf 131407344877742)) (lf 98966650126366))) (node (node (node (lf 7231862348606289805445) (lf 8855211861385427648542) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7583834159) (lf 1130534360702631992) (lf 7583834159) (lf 7583834159)) (node (lf 119311441649815) (lf 1153029266679037972) (lf 119311441649815) (lf 119311441649815)) (lf 1711436585662906428)) (node (node (lf 6420178585566483398790) (lf 8855392014166615818286) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9076653869361651925142) (lf 140753461534830) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1153045214564942040) (lf 1153056754604359702) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3440955)) (node (node (lf 100615985488007) (lf 1044920335097200652) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953575583) (lf 1153052355618258952) (lf 12953575583) (lf 12953575583)) (node (lf 15906726091) (lf 7305739405685070168100) (lf 15906726091) (lf 15906726091)) (lf 3506557)) (node (node (lf 98967590576260) (lf 1130531059885998102) (lf 98967590576260) (lf 98967590576260)) (node (lf 112713566560397) (lf 1107963581577822222) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153054011731837160) (lf 9003074066341757288518) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 1753174))) (node (node (node (lf 11208351879) (lf 95669054717996) (lf 11208351879) (lf 11208351879)) (node (lf 1089971177462849682) (lf 1130537660042870852) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 6510288981) (lf 1153056754470141972) (lf 6510288981) (lf 6510288981)) (lf 141304157569248)) (node (node (lf 18143082815497) (lf 8855392030659290234956) (lf 18143082815497) (lf 18143082815497)) (node (lf 12416630964) (lf 9076464691784659927048) (lf 12416630964) (lf 12416630964)) (node (lf 7315726437) (lf 1071947978161569824) (lf 7315726437) (lf 7315726437)) (lf 3342663)) (node (node (lf 5972959255) (lf 1130493675953225742) (lf 5972959255) (lf 5972959255)) (node (lf 1613893) (lf 1107962482066194444) (lf 1613893) (lf 1613893)) (node (lf 132507057873069) (lf 8781695104366632828964) (lf 132507057873069) (lf 132507057873069)) (lf 116557896908816)) (node (node (lf 1035927981531652230) (lf 138004682096672) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449665551) (lf 8781478919489890746382) (lf 7449665551) (lf 7449665551)) (node (lf 8389566517) (lf 9076861061328427384936) (lf 8389566517) (lf 8389566517)) (lf 116559910174766))) (node (node (node (lf 13624270987) (lf 131953610063926) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025317) (lf 140754334302278) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827027) (lf 7305658333195195957270) (lf 1827027) (lf 1827027)) (lf 3293449)) (node (node (lf 9731932296) (lf 1130511267736879112) (lf 9731932296) (lf 9731932296)) (node (lf 1466523) (lf 891787497707929608) (lf 1466523) (lf 1466523)) (node (lf 16443547845) (lf 1071964470836232224) (lf 16443547845) (lf 16443547845)) (lf 3440987)) (node (node (lf 10330573028833030733832) (lf 1107970730014720014) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 1468229559387742214) (lf 1153029266142167052) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 9298240007368015970476) (lf 8781541992974418231352) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 123154966773776)) (node (node (lf 130303739125901) (lf 1098968479434702884) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430134419) (lf 1153052356020912142) (lf 14430134419) (lf 14430134419)) (lf 974963) (lf 123157516910646))))) (node (node (node (node (node (lf 1106053) (lf 117660629778496) (lf 1106053) (lf 1106053)) (node (lf 846771849111306380) (lf 1130511269750145062) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327403610181) (lf 7969669061156398088212) (lf 64327403610181) (lf 64327403610181)) (lf 7986667575)) (node (node (lf 9887652990688889487364) (lf 131954281152576) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 6936804533563976614036) (lf 1071975468972752984) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056403) (lf 7969822184643240591382) (lf 2056403) (lf 2056403)) (lf 3211535)) (node (node (lf 14161191059) (lf 1044920334828765192) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150015983770) (lf 1098953083653980168) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7986815079) (lf 1062958370958917664) (lf 7986815079) (lf 7986815079)) (lf 3440993)) (node (node (lf 1302559) (lf 738675560972320788) (lf 1302559) (lf 1302559)) (node (lf 13356277897) (lf 1153049057351761932) (lf 13356277897) (lf 13356277897)) (node (lf 7584210991) (lf 8707836081472738623544) (lf 7584210991) (lf 7584210991)) (lf 7822203192758487072784))) (node (node (node (lf 4630814725) (lf 138554572243056) (lf 4630814725) (lf 4630814725)) (node (lf 131403384938639) (lf 882806692436803640) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426915254343) (lf 1107966880112705556) (lf 65426915254343) (lf 65426915254343)) (lf 7852597305)) (node (node (lf 1171471) (lf 8855247897879028072492) (lf 1171471) (lf 1171471)) (node (lf 105015777091751) (lf 1099008061853302892) (lf 105015777091751) (lf 105015777091751)) (node (lf 16980353237) (lf 9076770944255903072278) (lf 16980353237) (lf 16980353237)) (lf 3457327)) (node (node (lf 1237015) (lf 738675560435449868) (lf 1237015) (lf 1237015)) (node (lf 4362592303) (lf 1153030365385375752) (lf 4362592303) (lf 4362592303)) (node (lf 16577781959) (lf 1071986461069115424) (lf 16577781959) (lf 16577781959)) (lf 3252619)) (node (node (lf 53330676293663) (lf 1130534358286712852) (lf 53330676293663) (lf 53330676293663)) (node (lf 13758980235) (lf 1153003977508569102) (lf 13758980235) (lf 13758980235)) (node (lf 7584211049) (lf 8781713136357328388164) (lf 7584211049) (lf 7584211049)) (lf 117658348077086))) (node (node (node (lf 4764803079) (lf 9297969747952281223198) (lf 4764803079) (lf 4764803079)) (node (lf 1369155863667130384) (lf 891820488761327684) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 8191327264458147414166) (lf 8781695095570539806740) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9445872513900345000124)) (node (node (lf 783713206178758790) (lf 9298023803242437673012) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3825655861) (lf 1152998479547695112) (lf 3825655861) (lf 3825655861)) (node (lf 140752589652184) (lf 1044925280483049504) (lf 140752589652184) (lf 140752589652184)) (lf 3506497)) (node (node (lf 963857191810515078) (lf 1130534357749841932) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1581121) (lf 9076473701182937939980) (lf 1581121) (lf 1581121)) (node (lf 1941613) (lf 1153029267752779812) (lf 1941613) (lf 1941613)) (lf 3473791)) (node (node (lf 1368103) (lf 137999849668640) (lf 1368103) (lf 1368103)) (node (lf 1062970472097464516) (lf 7305649321597894688782) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7986913395) (lf 8707908156658962727000) (lf 7986913395) (lf 7986913395)) (lf 98967589650476))) (node (node (node (lf 1122313) (lf 105564793733166) (lf 1122313) (lf 1122313)) (node (lf 93091568025198314593337364) (lf 140754334285892) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101272279) (lf 891795194289324054) (lf 15101272279) (lf 15101272279)) (lf 3187075)) (node (node (lf 139277) (lf 698134917183275016) (lf 139277) (lf 139277)) (node (lf 11584834534455200006170) (lf 7305586267904576503816) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 7315693605) (lf 972878680487821344) (lf 7315693605) (lf 7315693605)) (lf 3293521)) (node (node (lf 3825475605) (lf 891797947900542990) (lf 3825475605) (lf 3825475605)) (node (lf 11953940565911115702276) (lf 8781388846397831544844) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 132507057823949) (lf 1153030367398641702) (lf 132507057823949) (lf 132507057823949)) (lf 86871082516496)) (node (node (lf 15772000427) (lf 17181925408) (lf 15772000427) (lf 15772000427)) (node (lf 925793) (lf 1153030365788028942) (lf 925793) (lf 925793)) (node (lf 139104664576181) (lf 9003083094431732973676) (lf 139104664576181) (lf 139104664576181)) (lf 105565196386356)))) (node (node (node (node (lf 1204359) (lf 116561923440716) (lf 1204359) (lf 1204359)) (node (lf 8707709974640019669132) (lf 1130522264866586662) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762974726248130400632852) (lf 9076473705580984451092) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 135805928259766)) (node (node (lf 112709673787531) (lf 123158993305676) (lf 112709673787531) (lf 112709673787531)) (node (lf 9002857884217955877012) (lf 140751985139800) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956932425629850) (lf 9076626829067826954262) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3408159)) (node (node (lf 7748434236364146507923) (lf 1071941932593037320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389140541) (lf 7305658325498614562824) (lf 8389140541) (lf 8389140541)) (node (lf 7449927751) (lf 140750776483872) (lf 7449927751) (lf 7449927751)) (lf 3162467)) (node (node (lf 10551816850933027127310) (lf 1130504671472320532) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 15638143173) (lf 1153051256375050252) (lf 15638143173) (lf 15638143173)) (node (lf 132507192090799) (lf 8707908139066776682552) (lf 132507192090799) (lf 132507192090799)) (lf 7822284257551779889168))) (node (node (node (lf 13221568645) (lf 105563719991326) (lf 13221568645) (lf 13221568645)) (node (lf 1071952929991475342) (lf 972878684984377400) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 65426780905495) (lf 9002758786880050085908) (lf 65426780905495) (lf 65426780905495)) (lf 1693418338057388088)) (node (node (lf 87420906365067) (lf 8855401020266358947884) (lf 87420906365067) (lf 87420906365067)) (node (lf 135802102669479) (lf 1130538762238869612) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967038111) (lf 1153049058022850582) (lf 14967038111) (lf 14967038111)) (lf 3309873)) (node (node (lf 5838921751) (lf 828747552983023628) (lf 5838921751) (lf 5838921751)) (node (lf 4228309023) (lf 1153040260990173192) (lf 4228309023) (lf 4228309023)) (node (lf 1908841) (lf 1108016358136594464) (lf 1908841) (lf 1908841)) (lf 3449251)) (node (node (lf 1351717) (lf 738675561106538518) (lf 1351717) (lf 1351717)) (node (lf 6241755205) (lf 882783596853854222) (lf 6241755205) (lf 6241755205)) (node (lf 7584194665) (lf 9003083072441500418116) (lf 7584194665) (lf 7584194665)) (lf 1409068))) (node (node (node (lf 4764917767) (lf 9297978755151535980574) (lf 4764917767) (lf 4764917767)) (node (lf 11289920813158069854226) (lf 1044942876092203076) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 9076798001593970114710) (lf 9003074038853966594068) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 25636552766)) (node (node (lf 1140973581) (lf 7896071254737473241142) (lf 1140973581) (lf 1140973581)) (node (lf 4362543157) (lf 666607513789169672) (lf 4362543157) (lf 4362543157)) (node (lf 1925349) (lf 140748494503968) (lf 1925349) (lf 1925349)) (lf 3195205)) (node (node (lf 7896026205551422750854) (lf 1130538755796418572) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 141300197728441) (lf 882782497342226444) (lf 141300197728441) (lf 141300197728441)) (node (lf 68727060930605) (lf 8781541981979301953572) (lf 68727060930605) (lf 68727060930605)) (lf 1179664)) (node (node (lf 1324114369164140550) (lf 138001997414432) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 8707854107422429315212) (lf 8781388847497343172622) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880275) (lf 8781713147352444665944) (lf 16577880275) (lf 16577880275)) (lf 116559775957036))) (node (node (node (lf 79174032212100) (lf 105565196386356) (lf 79174032212100) (lf 79174032212100)) (node (lf 99517816152213) (lf 1062958374113345606) (lf 99517816152213) (lf 99517816152213)) (node (lf 761883) (lf 1071939182068498454) (lf 761883) (lf 761883)) (lf 3416479)) (node (node (lf 270353) (lf 698140414741495816) (lf 270353) (lf 270353)) (node (lf 1548443) (lf 9002686722688942260232) (lf 1548443) (lf 1548443)) (node (lf 15906709733) (lf 1098979471933243424) (lf 15906709733) (lf 15906709733)) (lf 3424597)) (node (node (lf 5973155861) (lf 1044920335231418382) (lf 5973155861) (lf 5973155861)) (node (lf 15369674949) (lf 7969822179145682452492) (lf 15369674949) (lf 15369674949)) (node (lf 132507057627309) (lf 7305793459875714990136) (lf 132507057627309) (lf 132507057627309)) (lf 95667175669776)) (node (node (lf 1417261) (lf 891802896575283236) (lf 1417261) (lf 1417261)) (node (lf 1513271053890715664) (lf 8781695092272004923406) (lf 1513271053890715664) (lf 1513271053890715664)) (lf 139104664330421) (lf 123157382692916)))) (node (node (node (node (lf 872488965) (lf 117661971955796) (lf 872488965) (lf 872488965)) (node (lf 7449468967) (lf 1130533259983028262) (lf 7449468967) (lf 7449468967)) (node (lf 134704738771093) (lf 828743699054985236) (lf 134704738771093) (lf 134704738771093)) (lf 1112522164304265398)) (node (node (lf 112711552868493) (lf 131955623329876) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424767508519) (lf 1130534363923857512) (lf 65424767508519) (lf 65424767508519)) (node (lf 8389402717) (lf 8560181045397803286550) (lf 8389402717) (lf 8389402717)) (lf 3178789)) (node (node (lf 117110136283283) (lf 1107970729612066824) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953559221) (lf 7969822176946659196936) (lf 12953559221) (lf 12953559221)) (node (lf 6912794663) (lf 1098997064119549984) (lf 6912794663) (lf 6912794663)) (lf 3211625)) (node (node (lf 855771350710796430) (lf 1130512368053829652) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 127557845958852) (lf 9002677718788222386190) (lf 127557845958852) (lf 127557845958852)) (node (lf 1080995317913796782) (lf 1153049060304551992) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 1294366))) (node (node (node (lf 11074183301) (lf 138549069316126) (lf 11074183301) (lf 11074183301)) (node (lf 4362461229) (lf 1062950677531951160) (lf 4362461229) (lf 4362461229)) (node (lf 119311441748119) (lf 9002839851673342902292) (lf 119311441748119) (lf 119311441748119)) (lf 2072701)) (node (node (lf 96217938927759) (lf 7822338317239982850094) (lf 96217938927759) (lf 96217938927759)) (node (lf 135801968320663) (lf 1108016358136594459) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585320401323098144) (lf 1153051257046138902) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3424567)) (node (node (lf 100615985488019) (lf 891797947766325260) (lf 100615985488019) (lf 100615985488019)) (node (lf 516127) (lf 9076861008551869251592) (lf 516127) (lf 516127)) (node (lf 131957033582820) (lf 140753998102560) (lf 131957033582820) (lf 131957033582820)) (lf 3391869)) (node (node (lf 1315106070263537668) (lf 891797948437413910) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 7315496973) (lf 1062927584633028622) (lf 7315496973) (lf 7315496973)) (node (lf 141303419363565) (lf 8781695123058330501190) (lf 141303419363565) (lf 141303419363565)) (lf 1572928))) (node (node (node (lf 11208302727) (lf 7896125284738862252062) (lf 11208302727) (lf 11208302727)) (node (lf 12282388627) (lf 1071964473856475204) (lf 12282388627) (lf 12282388627)) (node (lf 6510288983) (lf 9076870022348193775636) (lf 6510288983) (lf 6510288983)) (lf 141304224686273)) (node (node (lf 2214731791) (lf 8855401031261475225664) (lf 2214731791) (lf 2214731791)) (node (lf 106115288719541) (lf 8707529810309797806088) (lf 106115288719541) (lf 106115288719541)) (node (lf 1990891) (lf 972868784883023904) (lf 1990891) (lf 1990891)) (lf 3162439)) (node (node (lf 5972877333) (lf 85221680873486) (lf 5972877333) (lf 5972877333)) (node (lf 140750441922748) (lf 1062926485121400844) (lf 140750441922748) (lf 140750441922748)) (node (lf 110016382146554406048989228) (lf 8560262117887677497380) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 100065222246416)) (node (node (lf 126456052433063) (lf 129752774836256) (lf 126456052433063) (lf 126456052433063)) (node (lf 581647) (lf 1153012773601722382) (lf 581647) (lf 581647)) (node (lf 2007157) (lf 1153056759033544792) (lf 2007157) (lf 2007157)) (lf 98967723868206))) (node (node (node (lf 11476770955) (lf 105565330604086) (lf 11476770955) (lf 11476770955)) (node (lf 103916265447573) (lf 1130537660177088582) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810635) (lf 9076536757075279380502) (lf 1810635) (lf 1810635)) (lf 3178761)) (node (node (lf 79724123619464) (lf 1130494775062216712) (lf 79724123619464) (lf 79724123619464)) (node (lf 1564827) (lf 747672307484590088) (lf 1564827) (lf 1564827)) (node (lf 16443613413) (lf 972885277557686304) (lf 16443613413) (lf 16443613413)) (lf 3539287)) (node (node (lf 5973155849) (lf 1071941932995690510) (lf 5973155849) (lf 5973155849)) (node (lf 1026937276964839556) (lf 7969876222341210996748) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 9298240007368016167116) (lf 1153029269094957112) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 112159850332176)) (node (node (lf 59926403915789) (lf 1062939682415673380) (lf 59926403915789) (lf 59926403915789)) (node (lf 16309199059) (lf 9076861011850404134926) (lf 16309199059) (lf 16309199059)) (lf 1103514964915290292) (lf 112162400469046)))) (node (node (node (node (lf 2483134469) (lf 131955757547606) (lf 2483134469) (lf 2483134469)) (node (lf 131403384971431) (lf 1130537658029604902) (lf 131403384971431) (lf 131403384971431)) (node (lf 9003002018649834406036) (lf 1044916484389994516) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7986815065)) (node (node (lf 7527046280383705464964) (lf 131956428636256) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93696104730989123407757334) (lf 1130538761970434152) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101305045) (lf 1153030366324899862) (lf 15101305045) (lf 15101305045)) (lf 3326245)) (node (node (lf 116560313360530) (lf 698139315498287116) (lf 116560313360530) (lf 116560313360530)) (node (lf 16980091061) (lf 9076626821371245559816) (lf 16980091061) (lf 16980091061)) (node (lf 15638257831) (lf 1071984262045827104) (lf 15638257831) (lf 15638257831)) (lf 3195245)) (node (node (lf 8191210140077751713934) (lf 1130531059751780372) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 127557845958792) (lf 6789077437138304417806) (lf 127557845958792) (lf 127557845958792)) (node (lf 1974385) (lf 1153030369411907652) (lf 1974385) (lf 1974385)) (lf 100066161770526))) (node (node (node (lf 1105927) (lf 9297933719155262193694) (lf 1105927) (lf 1105927)) (node (lf 4362444817) (lf 1098979474550980664) (lf 4362444817) (lf 4362444817)) (node (lf 135804250415255) (lf 9002902902068126203924) (lf 135804250415255) (lf 135804250415255)) (lf 1711436585126035516)) (node (node (lf 711647915559436422) (lf 8265105211006091182126) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9076626847213796245654) (lf 1130538762775740532) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709958095064) (lf 747687700647411744) (lf 123709958095064) (lf 123709958095064)) (lf 3506491)) (node (node (lf 118208171532423) (lf 1130531059214909452) (lf 118208171532423) (lf 118208171532423)) (node (lf 12819292335) (lf 639588115048153100) (lf 12819292335) (lf 12819292335)) (node (lf 15906726059) (lf 8707691955289546227748) (lf 15906726059) (lf 15906726059)) (lf 3359103)) (node (node (lf 125356406571173) (lf 1062934734277804054) (lf 125356406571173) (lf 125356406571173)) (node (lf 130305886871693) (lf 140747018076174) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507124990184) (lf 9076861042636729712710) (lf 132507124990184) (lf 132507124990184)) (lf 1835104))) (node (node (node (lf 13355835527) (lf 112161729380396) (lf 13355835527) (lf 13355835527)) (node (lf 1482805) (lf 1107993270875504708) (lf 1482805) (lf 1482805)) (node (lf 729173) (lf 738672804677025814) (lf 729173) (lf 729173)) (lf 141304157569216)) (node (node (lf 1140957193) (lf 8265105227498765598796) (lf 1140957193) (lf 1140957193)) (node (lf 12886417590) (lf 1153002877594271752) (lf 12886417590) (lf 12886417590)) (node (lf 7852597349) (lf 1107976775717404704) (lf 7852597349) (lf 7852597349)) (lf 3457359)) (node (node (lf 3825393673) (lf 747682759824424974) (lf 3825393673) (lf 3825393673)) (node (lf 1459221260487196741) (lf 140746883858444) (lf 1459221260487196741) (lf 1459221260487196741)) (node (lf 139104127639757) (lf 1153049058962374692) (lf 139104127639757) (lf 139104127639757)) (lf 117657408552976)) (node (node (lf 1400875) (lf 138005084799008) (lf 1400875) (lf 1400875)) (node (lf 1504262753647902734) (lf 9002839848374808018958) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 7852564533) (lf 1153051262549065832) (lf 7852564533) (lf 7852564533)) (lf 117659421818926))) (node (node (node (lf 13624500363) (lf 112163071557696) (lf 13624500363) (lf 13624500363)) (node (lf 134702591025301) (lf 1044953871208480856) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827019) (lf 8781397859094644441110) (lf 1827019) (lf 1827019)) (lf 3326217)) (node (node (lf 1204243) (lf 891797947497889800) (lf 1204243) (lf 1204243)) (node (lf 2056371) (lf 972852292208558088) (lf 2056371) (lf 2056371)) (node (lf 16443547813) (lf 1107993268392067104) (lf 16443547813) (lf 16443547813)) (lf 3490139)) (node (node (lf 253979) (lf 1130538755930636302) (lf 253979) (lf 253979)) (node (lf 15503909063) (lf 8707754992490189996044) (lf 15503909063) (lf 15503909063)) (node (lf 9298226494919463764140) (lf 9002902921859335503928) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 131951059927056)) (node (node (lf 103915460010125) (lf 1107975678689460260) (lf 103915460010125) (lf 103915460010125)) (node (lf 16309182611) (lf 1153056754067488782) (lf 16309182611) (lf 16309182611)) (lf 974935) (lf 131953610063926))))))
set_option maxRecDepth 524288 in
private def p30138 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3027b3c2991e4e3d2c79bcf370db50f0e1e183bd091d3d9602385129ec716d47874f6180ee004a7afc01101453d760228edd8a2a3b727adc2af03b53d6600e83649eaf16d428c85969eab16d47324f539e5a15da760c5c90c8217c2367cec10d9d113600e844c9ea3145414c81ce9e9f17243064f4d8b3e14da7a5c517039d3d2628f8e809e8f10fc3084f458a3216727a1c21503993d0610980c69e7f00c405245138a26109c1be4f3d8846184279dc41502393ce672286d89e6f1c043524f3588fe0f1a30bc5210c2e3cce26b859c887310e421b848e9e63085c0e64f2f8af23cb626b85f0889b13a420383648897112c23e844c9e57172427e84d89e5310241b2429185320a42793c513085e0df2160c7010cf90afe15f82f305813c9601480f11df53c8e005800702893c8600381468523142c02681ce851b0a44175828c9e3f127c78ec4ab097d390e0328e429e37053460b816d19cd05360b58177183905260a6800f02913c6601981bc9e2f3c5c60e8ce702aa31a278bcf17182e058c6004f1782de055c63145f98206046a2fac49f08d212fa2c0c5f909a217d22bec581099e15f278ac4a30caa130a46ac5dd0bc22352789c65f09893c4628081c49e1f14ec2ca4f0d80ea026a785c5c90be5067617782e9095a0672784c4a30cbd3c1e1a0834303b93c1619f82b89e07040c0a34f0189f20f142c0471d8d821c7277fc4f91c6107de00f81f703693bf608181209df701d404f46158c621982308c61109aa185277cc5750cb9382e0c08e0b091d3bde29481dc9deb0cec72c4ef1893e12841bb44c783563bc2262c4c708e61312779c29b0e8a1ade39786b69de306843d44eef8562111a745c1ab1d153bb625684be9dd706a40d087a09dd301d404e4ee7830a0272772c3f70ba93b8e03a80be9dc309ac08d4edf83ca004a76ec297039d3b6e19d83509bab375431386251b1937566ce862b1ba93b1e00d8ec69db3148c2c94ed780a20df276ac251060d3b4e30e861b1b093b461778301040d3b3e29284d89d9b166433b4ecb821610dc2004ec98a4a1e4e02b81d88f1b084c062478b8f261e342ed878a8f2717742f087929d8f0114762c1b51d8701a434cc6991d831ccc33c46ad8e4e1ab275fc531039a3af62cc87148dcf1c043734eb58e621aa25adc0e716b51cfe75a873f00d11b5e03486d70e7f1cc433b46eb8e7e1d043754ebb801e004405f4eb983c608aa75bc5db13511bbe39786ee8b9f136431985cf091d3ad635086d7039e180c1be4eb38a3214da39bc3e70f7d19be39b866f0e0a12da396c73b0c5a19c6338872c9d631cc436b4eaf88f612341e44ead85aa1dd2755c16502b205c46014ea99d5223bc0a888ec9d5305940ac89809d4f0c4c31d4ea19d4216dc27b86410cba389475345cb8c66172a753c4690be13a862db84f70c8215e42bb865f0cba0c642508ea1097e07f42408483018a38947028e1b0be609b41834ea589c20d8a751c6830d353a8632f8319018a38947028e1b03c617cc13e82068b97172c2474e9f84c6138c01181b69d3b039c06d8b3e9d3717bc32340a582060472050c0a10012029274cc4a506d20f2274bc17f065e04ac0c64e9582fe0ccc055818e9d2717ac2f284d89d230c542aa863e8d8f1c2438586c6833706040cd4e8f886638f43484e8d83421eaa745c1a9101119262548648824b18c432386490b9213dc26c411f823e002c092466b805a13fc1adc27d03850d661ad82e906b119a6002866b0cd13a262a083a89d07018c7414e878ca23a166fb87028d171cbc3454e8388863952740c2ad03b539fe27181b49cfb13c429b4e7b84b20c1a73cc011028d39de081814a9ceb00ec00943c189f20f041bb4e7383c6081a4bbc97912ee123a369c7010da539c639986989cdf17243094e6d84be0b6a735c105060d39a601b828502411a7e21d86128cdb19b434f4081830a020272ec5230a5608b21cec1db0a3e14ac1ce468d9cba1a32733c5830461399629d85929cc714a40ed4e618212051272fc103028939763a087029cb7135c2f94e5983c608c272bc4a50839395629383809ca714ac1c04e518da21a0e39386829c9f0c6c1ab47218e4e1c82726c5c90be1392e25083c89c93128c18f8e478c621922722c7330d9d390e29581da9c83000427285570de30d8c39087270da11b7e3a086f08ce719cc36f4e3f8de21d0439a46f58e161bd271ec6710de538ee36987010d3938e618c8e169c6f1b3c39987169c6b06040c280be9c671774189863c9c6314ec2bc4e2f8a42164a716c1e3045938ae266860e9c5338a4312862719cd38a667486291a21389e6778d170c563482712c4d509ae164a711c4cd099e164a710c5210c1d387e6fb87349c3b16143264e1b86320d4270cc2c3046b0bec11a4e159c2a0d2a70bc1e3041938566f886509c2718c419085750c95384630d86191a21383e387834a9c1b02ec0ce4e0b8216066a359c7390d653826128872583c60c74183470f9bfe1b12364c31d0419166e34b85998e621a82062c59909a6166a061c0c3001a031233ac6750d91199e333870f09951a9e39286a69c0f16143284e058676197a701c103002538060c0819c9bff1ce439b4dfd8d8637ee3a0868c9bf31d24349c70b0d2537de3a0873e9beb0c5c1a84df3863a08226f8c73f0e821b0a6f7c3a5078d) (ReplayFast.packedGroup 6 0xe545e58d3d0a4a076c1568621178534f639986170e7e2f1a69dcba900ae1cfc29281db055a05d45e14d3983fa14fc5e04c7586720d4a615c251050d2f1629481d8972b07ac26c473387ae1cca4f8c41906ed237e26985768e670a4446f8733172a27bc4f88bc51f6a354c30c8d511aaa353c7648bcf84f20d3c1704bc59a7a18843138d531f1a35425e0c07703d92e5614880570716356a46fc291172a185c6a588df178234f246fccc31e92237a5e0c6290c4635447ee8d52972b0a4429786171f9a187c7da8d528e671ccc6a583951a911cce1c5838d1aad185e14880571ca50a4639990030e662f041488bc71f822e545e48291178e0e545e585b307222f1428b8f370e2a3ac42cc81cd0426073c149837d09c21c9c5e786030c2e2f4a5e6c33d06ad2e563998bc105222f1c5ca85171f822ea425a873f18562f2c1c98bc51ff22f341d884e507de1b8c3708e451d620d7c229837c9857187c3128d42972b16cc2d885ab17962f347fc8bce85230e2c1c68059070e2f245e58bc50a1616cc79b87170e2a39142cc8fa1172a0e04293852317a62f3c148821717363fdc0e5473387ae1cca45fc4e500e600840fa808b1ca20d8a399c7331a72016469d47338e660e541c68cc31a9222fc46fc15d18e922fe3998395071a357410a8d4919863f2c1c9805508b605a4615802b11be38a47818103117e0d0c7b0822a9abb352466181751a7935167118eb28e6735746a290131a961ccc7f08ffb1e6d404e1c580591ab535766ae90129ff314647aa4d439ff22f4a46fcd4316c60ecc7818e291cee0aa41588e011aa611cc23f83c90bfe237a6aec0591ab93f367e68d4a9fff0ec47524d459a8a0e2c7ff4d459a920e1c6a24d5d87b235741c0861f0a4e148c6b250139a96187c3128d531aa23fb46a7501188120d82807c4ef0a6d403627c8376a017015478142a38546052a6adc3d90702148c6ad500986760d52803c5230701401614c842b10f5400e0778ba8a003127c20e4fff8722350a7fec4e10b6614c47fdc7150b323e0a7fccfed17a13fde1498e769feb12841e34d3b87b20e042918d3a9fe714ec7954d5d87b20e042918d5c9fe30a4c0a54fef822e043a343c0210d0d3fb62e48fac9fd713a41b24fe99c6e0d7a7f3c12f06f93f9617482c29fc711fc2614fe18a16145c6a54fdf867a065a7e7cfcf19853f7628d8f4e9fb713241b14fd9894a107424283c89faf12841e48fd588fe12fa7e9c6e50da13f4625681989f9f33142148c5e9f9b18ac69e4fcb9a9212d46614d4f87b20f5c6a74fc9874e02027e3c9ef13e2123a70cc33f1c313ea61d983629f2b38dc79b4e8980f20ef47444f859e6e138401287171c8a0d927c1c0491f293d9e28581cc8dcf1b9c38d4f3789c214c2770c5b30b563572769cf371e951a1e1d98ea485070a0c20d408981121a043434ea19c4a3eb274dc65b06b138a60818f030296389e1a08e0d895a38023a0c5191cc91cfe1eb83d5179d1ce629281d88e6716cc6a5473185260522397c5150e7d1c9e2858fa88e4713747c247138a763a82388ce291c4d1c2e0208f948e1316947c14701808a3d0a37fc0511ecd0a5602882948dfb041477046fb8c323b4a0a6c17102991be63188e9a831f05fc0c7419182fe06420c6c17f0319062e0bf818a8d970d0c70646958d961a5235ec70b0d791b0638587088cff1b0433f43f38e020fca36dc7010db51ad639786b48d771ce435d46658e72199235fc7410d7d093e391824e8dcb1c9c37246818e661a02002c7310009132e38984ca8dd31c4426544718dfa11c235fc6f908e11af637f84708d771bec23843f38dd20fca173c6bf05cd1ac635e82e68ccb1aec173424f8d62093a002c66500093cbe32084f71e5d3f1626b85789e3f118c78f4f4b80a23d2a772c6331dc907de27381f68c9318c43244fc38676386a087c183021d175631985d48a8b18d42a246478c62191a0ccc1810331067e0c0819e832f06040cb464b8c62192a731c0611cc53d260308f489c2712a47094fc1809601445e04fbf85f60bd415d4211815e004a105c20b05da08427dec05907013e860128fa09f77004404d4fb98a7615da7d9c06f005e0e5a704c33f1c113b2602b8ec90a4a087c1128fb29f6f097c0904fb580ae3d6a7d9c1db1f630a841834faf8a423ccc7104fad8a4218327d5c2931e793ea610b85a91d7d3e9e75e85309f4b01bc00480c09cc70adc7314fa3855e0b7a0ebc2af0a52075a376c7050e721bb27d0c4e11e5139be29482af1cdd3e7e0318e529f3b172c247810b08013e6e0328e528197032c0344ec189ee3b027ccc42906f91bce23886f30e5e1bf27cbc2ad1c853e562858f429f27017c1c04f9189c214147c7c5a90a613d1e1588f469eb714a47ad4f8d8b923e2e294860c9f1300e4052471d8cfe1c742984f878e3a19fa7c2c5af0a6119f633e82450e021aba38fc7330e3d1a1639886849f0707d427283b90aad1a8635082449f03031c7bfc21304893df600880c69ef707a411546b98e821ae41734f79863a0a3a7bbc4ef0a7616d42bd4295852a3d2a7bac02b00dd3b760288edc9ee713c42dc8eb29ee3146c29b4eb5839a091c350ceb50d411a2639886889edf0ac40a4427784fe0b82135c27704d60c1a76ec5131e6e3b722abc5390aad3db627983989ed70a8c1834f698426)) (q (ReplayFast.packedGroup 6 0xa9c1508cb5206a084c10f8307208e00548268d63006600dc5c68c5100e6040403486690cf1413600a8777209a2cda823cd990eee2cdc0698041208e358c00d904d89c601a433c867b209739c435681b7048e097c824c34705c1411e3bb8b3701a607fc13a8b8d037a032c0f7867ca08b1ab412250238a12408a81ac0dd0a4a07640328ff6a047006c6f4c4e30e390f4626b84cf0bed03766f490231bba03fc5c680dd1ac60d6e27185050b523ff480940cb802e010406540dd86b6374406e82c10e3637a48118ddd0a0a0f541e88dbe86b7412c06e82c10e3637a48118ddd0a0a3cdc2988dab09b6137c315803b1bd60d6c6cc40dd81fe2e346f490231bba14143bb8b3701ba011c6df85a70e6636ac1c1903481bb1ddc59b80ff171a005c06e8068a053005c28280e10b4e1c7638e80689f1f0eac1b140ffa046377407f8d6309c637a4282904520520b0438d8f8ea08b41146df8777166e010c0228cb51ad234ac0b98dd1087a3e7a814d0470eee2cdc827806881ff03fc344c777166e04d68148c5081ff00cc82390451b7e37a48118ddd0a0a1ddc59b905117ee01d402f8013020632d4021904f00d20b0438d80ff0b4e3cdc2988dab09be41346f540ff8eee2cdc01990451b7e41445fb805f00ea004c0818cb50086411c82780690cee1a242cc80ff2046377477180c12092061c10984231ece04d46b482931c85412602f80c10702084c2959048a0a300cc8238777166e01046f490231bba14142d4821901a601a433d82c10d5a1c6c1228f370a6207bc6d584df1e220a146f5504f8eee40bc59b50479bd241146df8777166e00746d5801b1ac6006462883d917ee01d402f8d2b1cea0564823504d8a0210641428377012e0712825d0231bba16a46f450499ece35a2822c3d51bd1408e3bb8b37205e408a77dc4ed06c606d41d581ef1df5409601d8d5ca04737a481183d51b7d408e3bb8b37204a010c0228cb5204635a281fc1f104894096812902718a140963bb8b37204a00741c28daaa04b37a481f805f0eee2cdc03486790cee19ec72285990d5a1b947988d69208a40945c65047820632d2822d045006e00e46b18fa91b5541165578aad070a36ac7d48d5d1ac540966f48f311ad240fc02f851d204a0762798c5111e6140960188de9207e16ac109824503de01d405183ab07de34ac25a9024a07f40fc5fb504389ea410613d81c2a07f0f646f4503d875640ee27683629f5313b47d45039874a151281bc251057940d66e8903382e634aa818c1711a5540be0758d2aa05b01a4815cecd039940a60b28d2a81bb037469550278eee2cdc0b6902587123742811c777166e3d241c48d9902ee3742810c52b03b103460688d2aa03f1ddc59b901d82b234aa0ffc27503fd406e2d985308eef406c3bb4fc186c638dc29847779bba1ddc1c88dab203a16cc79b87330e2a2e341c58dbf1f8235a45e78bf71787014c0788075178540763bb901b1bba14241c58dbea0370e543bb5013803e07c40da4fcb804a098c0db4fc180ae0f541eb8de90e7e2fda69dc6ef08e12f4e27f81c29797094419f82bc8eef2abc5568dd10eee358c0168fc100b2404c6ee8bd31ad2390c5e5852b03b238247e54bcba02637743bb8d63005a37445e581c297a73f041c390131bba34ec5e9501988e6112280bc5230b7d405618e8e16a0270e347e05011812e0f2a801c02d00ae35727fdc4f503813f2e0e08bcb89fe2f2a7e0cfcb0eee358c0168dd1072e13d40e18fc11b3205d46954fc18eee358c6e8827b1f813f2e1c98ddd0eee358c6e886251bd618ac3358d988eef1ddc7e58ffb01e22e3400f81f1070e36fc1c98ddd09c616cc73f85091ffb39c438b85309ff72fdc7e583871fef0f5c6df4fcb9f9632d46e8815d1a553f3623e84be9f9736ac3bb8dd11f962e340788bf71a563f340ba8d989fe31b5433681b69f9b36ac7e68d691fc33e5c7a483969f9b2f3c1eb8ddd071a36fa7e5cfcb004e13b46e881f1036a1a743698f2906ca314420180a49f9737440158fc198a205a469547779ba23f046b18777002a00bc01580291b5631445c6840903e239427e0c02d0eef35443bb4f95809208542858eb483ff07fc0de47779f2a36fc02c8777171a3ede014806e9f2b3e541eb8bf69f2b1ddc5c680291f1b014c0374d3b80a60e1c1c68dab1a7637727b0c02d0415394627681b51c760d923bbc0831ca23d846df83871b560f2c1d987769ec3374465a8e5106f210a4225877a9ca3038c6954e2983121d326aec51f09ea356e0ed81d9038638240e04d578a02070a6aac2f50419354e28081c09aa301540374d4f805a06f26a5ce71036d34f601384e30a621c5c7228e7106c606d41d581ef1e4934ee2858d3d1a763526078806e9a8716cc79b4d3d805234ee5c68bd58b661cca5e9cdab179e2fda5e8c02706ca06dc2018fb6979f142c7fe4bcb8c4a37aa1e8c3831b56169c79b43cb879611dc1e84bc98b322f0c7a580111fe12f1e01290109787145c02885991ed207325d4c56f0b7d2e6e113852503b9257608182111e051cfe11387388e673e543434617809e3e62148c7331a762e6c1488bc902ba2ea2148c2910e66185c5e3895d12b60e545e58d3d17863ed45e9861917a22f545e78ec90e7d34f63998d3b1736056c5d44d3b8e66185c5e3829100ae398c5e98d3b1792) (ReplayFast.packedGroup 6 0x40a628f81d8914711ec2468185030639d41e790fd005a0bbc180820d220a07d481483b90b1a228a814c1f511f6442c50281d90a56147c5238a4f008e1374814510b842e2172884c1f5220f0ee43e65105830a060406383d9123943e688290f9128144160f881f513ed440e0c28181018d44060c28181018e38d410980c9205943fe194834aa1fb060c0c28012a1f70edc1d88932a1f307cc49350f7819238d20c5c12d03151be6253831f0df143d6295806520a9159e2ad856709b143ce09c813f002543c62b584a907ea11941b490df083637bc74950ef87ea119420e4233850a08ca876c1e9046115662b2855909b143ae2f385ed09b143a66df8e85096d439e1a084af0282066a872c4d5099a17da871c3a1073214741c050e1868204f40cb50df8a6643761bf8396a1b7063c346c68d096d436626684d321af15fc2df50d58a7a0ea2869c3f108aa103a857c337215d08ce27f81c4845f08cc17a822ea1a30fc435f4fbf9f7e08b2867c5ff214d43362508f1ca177128c85d50cb867608b2864c4ff0381431e24b8e32a18b0ff408750c38636391a860c31b0cb20d5a851c05d03a91cee851873aa17f0cdc32850bd89f6070285dc6591c8d42e624e863ea16f09fc2f950b5855a018472f50b3862e37aa858c62d1bda193a857cdf90321399e0538e66a15b13ec0df4463893e118a2cac5210b2942ae0df84ff09f6192a748c49d1d2142a61728266a14f0fc42298432a14b12ac26150a38dde103a850c1d11e09427e2b4855d09b142762ff909b8656193a84cc4f70aed425e37a8432a12b37dc6df50938c0218b2375c3f108a617fc20786eb0c9d424619b9078a0cf0c84833508f894212fa844c0932111423619b8e06a117161c3285089811a004a843c0970aea41aa842c47f079935a624d862d1ad218f2841c09701f91ad618986b4a0cf128c833508180ba08c283fc3f9021d41f60e880b50455419e32a9066a0f7195426250798bfe193a83bc7351c6541d60558190a0e713ec0e146b584ce1ad4838c73b0c7941be18c8deaa0db0fd4223506b9faa0f32834c05d002531f62688c7ca0cf15b472350658c02380c6df5063859a18046df85db08be380a830c56f20a3025c106504f893638ca818c0631cbd40be18d8dea89830d0c260501f866e193c80ecdf9031d404e2c686509fef1d0c7f5cdff1c653df614782fb04113b1e24d85db0c793b0e2c687e09cd3387c31e4e038c5a37b633887449bd70cec1ab4ddd867608c26e8c6070c9d0a6e300812f053536fe19886010c9d36ae23e841a88c712ac23144c1816e3832231c4630981366605b82309ad319c439d4d638aaa209a37ac6f50e9134ae1d4848e996b081c0f3857698fb135c2bb4c5186722fde16b8df4971b00dc0de4b37824e17ec15e4ae789ea06fa571c0ab10d92aae3be8aab00a2013c5714aab8efa2c3c0268ae68efb010c022804718f91dde27690128d7b13d4358c02d0381109602d8e02882f145c0e643afa026037c761432d80ba2e6a0a7c4171cd104d602d8f7d029d040600d80df1d86411a06ec4af0335027e3bb8b3701ba027c0688d69008a04d46b1801b209e01a4160871b0cf239c4722810105ce37741c28dab09da0d940db8ded1bd50b9e28584e3203504063bb8b37205e10946df810101ba027c0688d690a2e1ddc59b81351ac6006c0228aab00d219e433b8e451ce2166475881b5036e3d2c0e6837d0622093419681e105ce08e48118ddd071e36ac1e9836306ca0ebc1f886bc884b36fc08080dd013e03446b485170eee2cdc09a8d63003601145558dd1084a032403486790cee39c42cc8eb1036a06dc7a581cd0c2e0c44126832d03c21ac435b82c9053510966e88dbf0202037404f80d11ad2145c3bb8b37026a358c00d80451556413c0348ec707a619e433b8e710b323ac40db8f4b039a0df46958311049a084c19681e1084a12d417380c30efa1af42488eec820304d46b184e31bba037426d81008e7f09ec08f4689881a3faa09ac777166e04d48188d98826b1ddc59b868904f604d2344d01f196a1a2439f809f006e040c82881bd00263b7c03a820c8e7f1ddc59b809f00b6407465a466985821c6c80d41019bda3aca068c05d0e7d027e3bb8b3717ee01047fb8dab003a034403486770b3204046b48f430cd21ddc59b8bf700823fdc6d5801d01a201a433c8e711c8a31440808d690992142c1b18ddd0756410c6b181b503de404c5c6803117a2004407d809e8cd319a46cc50338cee16643854ff7a06637445fb83831fed40ce3bb9033166d409e00c8f2898a3314481390611bb903460688bf6a0c304046b48777166e00645fb905f8082034c82e8f8281a31ddc0688b36a04f1ddc59b8019020235a45fb804101a6409c6df85170e02417682e86a4a08700dc821505d858201a2080c1011bba19a46cc8f49203e32d25e8c4ed17a1416e2578e00a0b33d7c091425d8b9a09726f5c0dd0bc23acc2788dea82032fdc0808777166e034c07d90578b661dfa82ac5010076356a829c1d91c12076a740c0611d01414601b82810bf1413601b84ff050a070a220c4410701411e2719012a06b140401d837682032fdc06e81011bba37b62dc8dec820319a40804aaf9c8a1a1a334c77720622cda080c1011c863fda080cd990eee2cdc2cf80d301ba01045578aad055a))) (q (q (ReplayFast.packedGroup 6 0x37c022869b149e39d410389f503e21db407b83af0992440234dc04501be005c1d980690cf219dc722859906c6132438081cd0d3625ba88cc04501be005c887d05d1e61257e1ee895ea16f08b48814f65802e00744994ea38a3e14da72dce5b0af1022e751808a9737006c00b8926846700dc1194a018b321c044b746d7808e1b5c7b24951950e3e4452549238dae446234dc21322050d6e5cd80ed0b660d6c07e877e86b72e6c4a881b1030a06042cf80ed1246005c34d8a0106b61424023902307aa0f5c4fd895b2202031c11389e886b71234241847b09123f1c080835b008a01045398a0901a2259a512ca47204627b2500c52f030606144b5ce7507351a6e5cd81b112a2248c2978183030a1a6c4b589f31cea0e824b5c10106b601140208a87141a22fc4b5469b836225445cd892301da167c34d8a01144a27ec2828733070627b2512c1b1173625444918a010b3e060c0c28e75002600dc5128991155f44440a989b494cb135c2bf4a25944a2abc38b4a259f223cdc2818507216e2ae2500c59f01da1a6c0c181850b6e289433c8e45140239d43438a64944b005c0658069008a010c88889b1117e255234dc1f1208e040434d804100861ab412282132222440c4aa492381da167c49d910f223a249c271801b124619e41608e451ce21c6c0db8a25070624ca512c59f04be249c00d84e305de11ec1b28f911e6e100c2f089450a06141c4a4853b0b6e28940928580924701a40218922a23b443c0c18185002600dc48f815312474444491510f8306061449b911d0a12011c73a8933003a443c79b511d924e24dc811c04720452e6e5cd88fb12a2240c47385b3223a1cca890c5b70a42399288ec5030a0e142448b88ff216f10ec1c04b9b91ce06c4180818305de061473a820711e60d6c487853b17363b062db891a9cdf10ec7374b9b89f2060c0c2857b147f0db4009495183620c040c182ef030a44744a888e711f613e473a820711e60d6c487853b0c4a244c48d86410b6e15e24bdc5231cc9254622881b10306061431586250c3e42dc73a8a2512a2252451f89fd02020d6c0228041156628744bd82af173528964a689ff02020d6c02280411572288445f897c92a306140c18e7522423b044a88a0102020d6c0228a24a243106489191211489448e20c85c9030a060c73a84f905de0bf432085f3050e44860c1818102c205b44c082b1028942de23d8489144e296c5328a5f09ee3b042e48641216e107288fd11f0a4a1484510511f957214a450c511d86ba14bc88dc45107414466023837c944b13dc2e48ec1157a289488bc53b1d9d44460c18181087a051a883c1b9040d4416269857ea1f310745534aad879215ea553c409101d1e0e03680e707661e0a1e7c185030201b405f41f78a0a1cca0d8c1f721fa06c44a0847b091a0f3c52986d387661ee21b9c7770d3a1b4c7d441b1928200ec87c802f1216037c01d89f70072268400a837306e2441433c86771ce23ac40da81b1208e13ac12f8a91154e0e141c78a6f15063d942fb85c915594416034816d008e2a0c1c18a6e915701cc066808a83ef0bbc180820d21fa07dc45590fb83ea1eba455c015091a11ec473802f005a00ac1e7893321f2249c882893d21f60e5448f893308f6122449d841d081222aa882ce7f0d3a1b4c7ff41f783ee43f48829111126e445c49e91070b5e148c00a8183030a39d401b891f126613747ff8e450e2e14c40b68507070224ec21d894ca22f07dc8829111126e148c87e848d030611ec0c283cd0b62441c73a8037126643ec48f8381071243bc49d840912a216e446e5107a20a03b42d8806721fa00541778301041a43e449384e7220e445a888d10503ee43f488c891d002a034c02380690cf239147389111124e139c88b5111802a060c0c28e752221446600a9112a22f43e40da8926a227011c0c28181018e089c495910b8a2e4402882c3b72209441e34d86ad048a084c881910aa20b123423d83cd01be07d403382ef0602083487bc0fd0f0539061b189eb8d9e01a245fc1850302089c06348a3877222fa0fbc30105ee228c118821321fa0bbc1068185030227ac88280151c8216940fb88e7005e00b449990f9124e139412281b50e3f39c435541f78b4a07d412286ab0e3e39c438481f721ee00ec01788f2a1ef23ec01689ec9c83123423d8945121e07d488349eb86020bdc451822d042643f400a8e4121f227ac27381b50d361ab487b85b1048943de18082f721ee08c2720c30105ee228c116823121fa0bbc106848d030611ec0c281811cea0f3c7209105819202fa720c037030a060c73a8213002a39048899104a22b0ab479151138b4a06140c18e7500d219e433d8e450d5a09140fa91119266139487d83629c83010c0238185030639d40c091111c82051c0a29113055a26540b58a2aa227010c7208f97222610f40b58177133139062d28539124639044da51138b4a14e44978a271c8307d41dc8e40a223010c02389a514e627040b58f97147527ae87c892713f6037c2d282450d561c7c38489ed0072261c4d7c183030205ac0a989eb135e0ab40a2510f9f0e01a2885c0f30ea1228e1778301041a228c885510d84320334122510ba1f21eba883c02f079e441c52b5109818e25da451c2ef06020834246818308f6061473a83cf1146441652b91091289) (ReplayFast.packedGroup 6 0x26fc00b80cb0cee08540024131942a04c406783d91546019c0538083090611ec0c083d7015629bc0318523070210f454180f513ae12fc25a876a826301041eb8a6f1d06027c28a902b019500163428599039202b40988004951f014c0d84a3f80be440a4b5c007018d25367e98362928b1374298493d80ba031a499ce951bfa0d2a493c18101fa030a492c77107b224761eb8a7291cf060c0c2896a8f0701948104771891a120c23d848912ee0f544b346ff83063cea350c0d70e9d1a6e6df8df91d2d0f3e823835b8e3e091217ec2ef06020bf410680d71216239c0fa80fd0ed90bf61e7800306b623ac02f805d00b613bc47a830105ee3fe4487822d042e0bf428d903e8d03085c3508f30879f000c1ad88eb00be23fc02e88f50a2e016c47788e701ae00fc48383cf042e243c2d986ff0e66245c47d85210d0214ec795891309be406c38a85991d623d2c7d5837c8d03239c06b848d06020bbc23d820d12160f340fa83b721ed0f3e1e788ea85fb23bc47a88ff09060bdc17e8489122e0b0c227842f053222c21e7c7b1016a1d3a1adc00306b6018447780a701ae06040798e2911e10d6e053830105ee23d4115821501ae03cc3a940d786b6000c07480e301ae239c029891c86b7000c49280cd01be255c02988f084c70ecc01081f109da06be0da8e3b06c5021e82384e31ff9000e001869b035e06c40438ff91279021e34081af01a214940ec82130006060c0c280870b66247406d8183030a004c493835b1266009c27082631eb625342838f370e2e412c38c42638056247c49382ef05fa24bc143826300da1dc20d7c0030306061404380030d020f3c0d7848d08f60d6c1e4830105de081c87e802b147e4084109894501ce1e0c52789ed14ae2f1c38f9046928b25144994a3f891a11ec1e48a8f0f0624ae7c08a46835f06bc01690fc835f0d6c0d78183030a28fc4958013005625140f889f51dc207dc4fd4945927a251448f85b30a0a3e14204838b127528fe1bc8a8f03e20f544fd41af835e24ca1e7c30105ee1a0428f800303b20f3c118496b80da004a49bc5bb0a6d1a063408003079f060c0c283cf002524ae246848308f6122449b81f11f8d1abe29d8f568d031abc0738681000519f633e80128d5f0bdc180822b000624ac48e80db042a060c0c2801300da1dba1adc183030a0d6a355c3d712c51a6e0738681a1fa19f6036874e86e70c0417b90b686b700bc00941af83e227b2043c02d0025000e7579109035e0d6c34d896b0362000c04383b3126e28fc5474087948e011c1ea83d714ae258c29d85b50a32165c113910b1409000e0d78eaf22120f8c07683ab06b61a6c4b581b1091a0c040c182ef090611ec24481851cea081c7bb8a8f0cfa3f1c53981f106e61aac3578681058201a400180868cfb1234241847b091206140c0804707aa0f5c4fd897703e2031c03482130cf92a3e5478936a213060c0c28b9b1cea3d92757c1af07560d6c34d896b03620c040c182ef030a239c47f83b311f639d41038f771d5d06be0d8835b0d3625ac0d78ff91e8323fc757c3d5121d0dce0c281810b5644341228f4112cd06be076835b0d3625ac1b981af126d2a3e1ea8944835f060c0c281af124e39d47b283d5128a28fe1eb9113123906be02381b106020bbc0d7801b040e01a433c8e45207624cc1ea8945147e3dda1b9c35b0d3625ac0d8848d06020bbc23d8017151e06bc1b982071d5e0f245238f771f030f5452b4eaf9f022a3c1778301035e081c51f87cc951f0d6c34d896b0362123418082ef090611ec2448a8f040e3f1c1ea8eae9e9b3d3412250f9891a0c0424182f708f612240c28181045a44227c0c1f103de06c41ad869b12d63e041ea8a8f1d5f27ec7bb8eaf147f060c0c28a3e951f12340c1847b030a2a3a7c0c1f1091a060c23d818513de2a3e73a83c90f7129fe00b8a4581da01a24b5c183030a24f452281f112d5291649e890714d603b40c18185148a25ae4b589f4948b29140238017030a06041ea8069075e2a5433c84c90d0222ac4b79101018e089c5084a45808e005c0c1818503020ecc5278e7513ea07c4034867b0d5a0f5c1f18f8112dd1a6e1ad8183030a004c52289070d3600e44ce838302da29fa34dc35b148a241c49e818503061a6c0098015149e0dcc4fa8037133a2a3c0a989ba951f06140c18013002a24f41b989f5006e26747cb816b1465291634d848309120e145228f9707123d6c22490e2948b06c41c490f9223a16ec5228177151d447634d852b201e06c287cc1b109de1a6c295903f8eee14da556c2070af9246e4cc817713191dde2dd891a8d371ddc473869b091a060c23d8489030a2ab473a8013079223ec01b83b311da0e2487c8902955b06c434d903f0b6a14ec277848d06020bbc23d8207070a2ab281fc77711ea1a6c18082f7045a243c10b838511ce123423d83c911f60ecc434477781da1a6c0d887771256011488e8f6500d219dc2cc8f311ff225125e3c9ed0b5640fa3bbc0ed0d3606c488e8ff9002e060c0c28777002600dc892804500d219e433b8e450b323cc452b89a507662f1c1c48a86a24b1ddc0c28183002600dc891c98902da0e245064777802e1ddc502837313d11dde00b804500d219e433b8e710b323cc44fd877714ad44761c2869b86b60c040c182ef030a24f44838a11002e)) (q (ReplayFast.packedGroup 6 0x246e00381810e2e1c6c7228e7105820d9403480431256260488a9111123524ae54189ae8e1706044f6899109c6295c28285310e2e39c474f8153144e44544da469d8b6600d407680330062001438589ed1322258c271804100d219e41608e710e3606dc29882650a0e141452d8a5f0d3a295a385c5b301da00cc0188067000a24ac75283ab01f602840f789530cf20b04738871b1cfe3e4479b89870a0e1a24385495380d201044a9816512ad24ae0c086d51c8a19fc38b80691e6e0104021850712aa25f415b8f228e1727ec4ff89fd0d3b14ec2e484f71d9d1a16076892705ce00c400386d90cd21a140348045008626244d8911102da2832342c92705ce00cc01880350db219a4160871b0d3a1a14160871b0cf239140028a0513ee26242d9853b0a461a2479b8a1d0a0e13dc51085c909b11a1616086848d3b27b44f484e10b66142c29842e78db219a4493800503060614485869d07560f1407682e7125601a433c86771c8a16647528a050e16004c02f895a85cf249c36c869d01da19a448582e7125601a2173c005078a0eac33c82c11c8a1c6c75282e7140924ae0c1818513411a7633486d9124e060c0c280a31dce07bc064892b1cfe1a741608069134300fc009492b9dce032400281850146080c48589e90b66011428580690cee0b042cc871b0e163d9c79b892a8db319a44938005030a005400e801b00321b6427c83c506ee028c1c1820313e626844c3492b92b6084c51f46d992e627b2334c92700ce00144958669002a007400d8019146e0614051820313da261c27c8377082a0e7a334c6d901da19a433c8069008e0114020804312ce28244db832d139a0ab40b88a2a8cd339c44ca80ed00ce0014246848308f612240c284f9078a0ddc051839f082607bc1018e7f1f8e27f4023850909be19a4034499580ce0e6a36cc0050a76001c01a8031006628944ca83ab012a1b647228ea5148e27b407685b3204528960198031006a001c246848308f612240f780930db239c473f8fc713da29bc07489c28db328940c181810cf21b6403480d301d22734284837d084638d40a3895302a62552512c1850302011c02280411412259c11380bc932b00cc0188035030202840648a250cf201a402380450086265450489b702d644545154a25800a39c45478991144a27b42cf84e3036e15ec13284f714b52a3e7388e4509c20d94537899513de2a0e08a81b694df011c03482c10e362a8a495c0ed124e060c0c0892b151e2a0c53985050b5229bc7c884e10e2e1c6c72282c106ca01a4201803f008626dc0a282ad145605ac79f899494df00140c18185148e00d40098a6f007e37a2541c005030a011c0348679058239c438d83d515222a8c52b8a83078a39fc5e3c1ef01452a8e2848d429523142401a8d4314ad2a3e0028183030a005400e801b150629bc1ee906912b529be246848308f612240c28fc714de291a541c18514ae29bc4fd495b830a258c4ad8a6f878a294e10180a293af01140038015220124ae4eb8045124e24ac5298007002a01a481990f894a724ac5398067000a06142d9902313f6080c0518a37878a0e6a495c045000a06142d48f310e4e1a0435284e103de0b04034801501460f1449549d7924e00145048a190b52408c4b989e8924f000c4eb8927016a1a82493c9d700ce249a50acff31531275e03389d68edb1db411c877e93ef284450c8f911409275e07b86a092e700cc4b9493789de24da4dfc30105ee075c8408f5a9343106431289fc8dff00e437f40f5806203d24b9c4fb040607024a0c0f100051dae0038029000506c6177847b0afa15ec27b864681ff0c041778185013a02840198208819700c404d400581fe25cc065876b070e03fc0d8800512820c04177820901f619f2485c183030a0194009476b836211ec24683c701fe00144a0876b01f60c04177818500520824051476b88f612341e38a5301fe25cc0d889f7000a250433e8ee703de00a448580d5008204d627680271d8903fe0c1818501fe017c09a80128d0b1c6c1734135836200144a0830105de082433e80f11216275c0188165134103fe0d889f7000a250418082ef041219f4078890b003603240c1818514de04d40238069142a19dc02e8eb1002600d4018839b134205ac51b8f49137e03447ad8f2701fd04d60028941060206c417782090cfa03c448589f700360324246847b030a014428b910100d2001c33b82c101461664758871b078e04d41738a908cfb123423d81850142026c01a83c6836300144a08183030a00cc00981b10d0a26fa0d8c1b114de19f4029890b02b2275a342c1b114de016c33ec3d712e506c601f81b1142a00144a08033091a11ec0c2805900be242c4b980d50cfa294c1e3801d014607bc10a8bcf00d22a4433d84f50a3a1ab47a6467d80c626fc02c890b0706058454141b18362017403280cb12e507260198012836300144a08131830a00cc0c18012800b020c0028973039204c448580e1000a25cc04181b1002e011403486771d6216640c0805f00b629bc4df85171e960df409987968393285402e8002826b06041c2838f14de2a0c28b8f4b1f320df40e68293137e108c1098134826300144b98083151d00160c18185019e001448583d714de016433e400581060014001806501970f5c537400580e6033c0208a150262) (ReplayFast.packedGroup 6 0x976082825c8edb01147b3476b89f608040e0470b9c8a39c45e846d9807227c2355c02709da0d92342c0551ced165627b8f5285cf06943b0426584ca06da0d8c05b018d035e0d882e701ae240c241847b11e212fc25a87be8ac7014c4a040d791ce1dac87e876b03620014241848900b2015c0298055088e165406b8ee70d0a0f142b182908b2b0bdc180822b03021dbc3b3877b025a26c410a89548ac7061404d81ef1dce0eac35581af89da06ba283c4ed004e23fa0d8c1b10716158a1b9c0970aed0bf609589ac8363158c173800505fa0e241c1890711f616cc270837312160054018803311da23cc47f891309ee06c42ca87171f2214c448785070a763b3c2e489168b2b39147388ea50ee20eac0f780a0836300141738563070623ec1c4890709c20dcc485801505fa00c4476803311e623fc48984f700ca16cc0c19089012a165448785051f223e1438b84031ce206dc12f85810bee190426b85c303611656173856306e601943854373870623ec1c489070b6623d42858bcf1e6e23ac38a805f0b320dcc2918a3f0702084c21e81cd009a23ba1b9c05f06e5158e3bb8183030a1b6448f83910ed6158c535801300a60f5c4b745638ac624942ca4685830a1a122cac005030a1654342c2030135165606b90568ac70c0417b85630006035c768806b00ae014c3b6822b0edd158e002830109060bdc2448185124a026c04e81ef0756158c87e805700a60154342822b0b2a113c14884e3035e1aae3558a46835f009c0d7492580d643f248fc6d90eee0b9c483891d8b661f0247fc68904ca3fc236cc2e70db223fc00283d51d82243a36cc6d9000601ac35046d9800a00a436c88e780d6239a3bbc2e7000a0e543bb82e7072a3d0428c8950917f13bc751468586020bdc11686848ee3009c27681b48db3061404d856f01391a160c080c312490b9e45f8685000a060c0c28927123e03b4173897313de006c3b88a730b56247452389a10db124760028183030a0f1400980a3007e01740f7806912ce19ec10c904485cf249c0028973123e22fc504804501da001417389ef003601a433b859912391b6600d80690cf239140c281350db240ea48fc68503060614009892705ce00141c2868512160c0417b803f00be08ac4978973123d24be28e8f62923f03b448f818513f6295c00d813500d207bc33c80a31c8a40f248fc1850b56247c0f780a3075624bc79886a5058201a41ec801d12c524be4f48a05003627ac81d491f8d0227a409a8a04923b3cc47fc8a72917f1a141738183117e005c00c891d1eca2e6c48f838f208624ec497895302460a144a4495385ce247445f80170032247c7b2838f12762e6c821892f083225263148948923b0b9c45f801b003a24744f6838f13e605cc4e1491d92e6001245fc77106f21a1445f89250306061483448bf808e0c0417b8181045a24741b980c300b6032403486770b3222fc1ea815913811dc617385190ee125467328004923b1234241847b09120f541eb8976917f276c79889c48db30eac5e34685800a0b9c34286d9117e24742dd8a7b07aa2af248ec51f201e001245fc2e70db2147c3b8cf5500091b6636c8685000a0b9c7fc8007141228641b9895e8db31a1400282e71ff2071c00a800706e61dc402280d300d219dc2cc8f3112391a16003800305ce1b641c480450a3a00cc0188035002a001c0028685117e261c0768069026a19e433b81ef1c8a166481d8f3107563ddc4d248bf808a00cc00a8005148a19e433b8e450b323cc407688bf204e0d8c4f98a87075604d40f78f76917f00cc00284c909da07344fd870184263d8a342c68513211b6617386d9071222fc380816d02d628ba495c4ed1f95246e08a87548e031224003800509061c0245fc2e7000e000c36c800500620e242418489133205dc4c687019e923fe44df84491ca51b661738007000600c4891468582da2abc52542e7924e0b9c3428a4f003a1c0450888bf14d61b640768517008a01a44eb8a010ced1b6617387011422011449380050db225cc4fa48bf85ce1c045088045124e1a14527801d000a061445f800700be03b436c896f00d227d433c8677040639142cc80a31e860eac7ed48bf85ce249c0c18185117e07244fa48bf924e1c041738a11008a1a14527801d123601a433c8e711c8a13b436c8365036e00c408a899c8e030b9c49381810e02242c0328031133a246c0b588bf1466010c88a89ba923703240698e3512dd22fe17389270d0a293c380890b006627d42768031133a00740028069026a19e40f78e451ce20d8c1b28689036e0eac2018a9904be028427b85f70b02135c320857b00ca019c2e1870b917e03ea380c68513291b663428a4f09da00740c280ed00d204d433c81ef0d3b39147c780a28d0b00140c1818509f200d41e2837701463b9c0f78203019227d400d86851422242c0098a6b007e0174030806912de26ec33c86771ce23ac40da83dd1e4e13ac54a8a9d223e2852342c01b0192019c02280690cf219dc7388599036a13242758701039a2a644b78213082628fc1cf466d81a601a2334c0450e4d0b9e33489270db20b9c0038035006200cc34280ed0b661a7445f870b09c2246c7c88f3713f62694283816b157228ec1578ef7042624ac36886d50d5a19b412381b7068e39b2495cf910d123e845598e6f12a1)))) (q (q (q (ReplayFast.packedGroup 6 0x3a2e25881ad1d161d628a6c4fd0be1452e2828530a293039c0768ac2a28f0bec176828ea28b016c02e8a9c905308fc414514393da0c1a8a0c219042a337289fc4d5099a17c289ec767105e08ec4154e0f8ef60c3c707513b8652436a504ce6d141118be230862e934b00344d24133826606427b1cf631c6542b648790ad1e320f2a89cce1f0c7d099e2eb82669c7709343324aa3860e0a84115418b8316116c0968aa2925738ec495513789fe17ca483c05b028d071648381c509f60f1a05ec0bd1be93a7e0298e9f017d3abe0048eaea26b002400380bea26740ac52d5095805a01ba05ec011001e02f283bd09520ed37b66f6862e93ff12bc4ff4f2b86623caa825c33f209544b62a7912ca2630c3c31f45cf8a4e173a897c11521a519960f083110cc944b62ee863a9e67135479942678222099a714c3371c5241e270cc0a71c311dde1908776a2570c84183512989f615da893c4cf0be50ef6252848f077a1082892c5cd0be5448e12c82baa23f0cfc7164e158656385288ec3ff0ba944560738b4c958f039c0768ac6a2270044005809ca223004404e4a1d9bf637dc50e46b58bc6126c08a86b4a2170c4c4b1510980520272845c12f2115440e19e910186320d5a87cc32b216d43de6fb9078944f0b6c5134e19824e17ec2c18e18a177147426c4d538682354a85cc33d11e542de168834aa1170cc43038ef3124d396e27b8e5aa10f0744115508584ae0c1a840c1e31c2e41a610490598066247a82bc02d0385412e6fd8df714420bec50e504589e214dc26a85f2a07f13d410549bf8a3e26fa192c3250695287619b8a1ca07b00ac08d503b899a17ca819c03b1aad40ae005800f00dd409e1068209204300cc5e9501d9c8e198a7fec03300620a1a7f9c34306a13f6e19d88f29f973b8c7e3c05f00a60e6a7dec00702393eae18f8e670c953ea60528f3e9f4b08c4116805d1dc53e8619b818c9f330c7c2f784a70c953e3e19b818e9f033cfc01682869ecf13c42f884d50a6d3d9618b8eda9ec711b42194f5786fe0e7a7aac4f70afd184e26b84d30c253d4e1b484209e9b11941fa8e5786d2395a7a1c4f70af13d0685f833720393cfe1438e6d03813cee0298ee29e57181c3294f2987ea1194788c4a506d2106a77bc4ef0a6e3b9e2698578978f2f1c117413d827a04dc0094ee19d8a018411549bb8c6626ea768c03100660a32762c23104563b0629281da9d5f001c0604e9f801201ba747cfb70052003404d4e858b9238ac2f84e6f8d2205e6345817894430cdc6fd8df7144139b614384ff051525de12889769ccf0a2427d89ee9ca70c547634e5183da0c1a727c02b0239391e254856b0c9538a63a4869311e937d602d81449bd300d47864dd5895e067a6e8c3b11249362e19e8e009ad312941e34d53895e05040cf4d43867a37d25e3c5290c1d2e6e243847908392cde3318e46948f3edc0148a46957b14cc2df4ab980a6015c115427185f609c41044ab386ee40d401a8206955f0cf41aa4a6b8a3629ac3074aa382f61a42512c337144a42fa54ec251057105ee345817a9533066c02d8e00952b085c6974a9180aa0512547c2fb040d2a1e7918d5094e710042474a6f866a41e2535c4d10a6d297e0298fa494b701540a5429d8d6e0a7252bc0571789293e118822b0a4a292e02b81da948f003404e4a4580560a3251fc3430e49255e2b48956947704bc303829c833304fc0cc4a3784a6040c1434a33861e18f2517c5fb203d083e18e820f050d28ae2b7820a944f198c67946498ad619224bec97d0e9528966fc818c9443240c59b818c943b42fc733818e943311cc8424a158c6a079c1834a118306094c39249f7817627da506c5db08be35a24d8ce0100ea26c2504c5f1051526562528994940b0da41e54a01881a3e124ffd0f3033527f629d820893f70bec176828893ef02e400949f58336382c0a549f384aa17524f8ccf31a4a188469b49ef85120a2c01b81c09023127440849ed84a6004a4f4c72504aa13624edc4a506d2259c20d49d79342001c0178381073d218611f8860874b08b44df823083db0e941d381ec939b00d41d049c5972a0c1a4e1c0331ff527060198f0c937f01740ed49bb84aa0c1a4dbcbb5177a187c5d94987863a261a4dac1bb041526c60cd8e0100b603024d7c03506ed2696008814a93430e847de83969333015c0ea499586d20f1a4c6c1b90415261e104898184d20c1a4bec675069525de1a0830692df079c2a24967890a0f1a4b1c54d2171257e0f18df292b7243c0e0802d0741083e17d820e92af0c740dd895583c608222c7c58f0b2213624a2c50b1289254e251908692a3009c72849498a12406a451c33521150b9e0d082e684cb13ac13240cd819a228a4a0c01f1f5124ee0128f2885470424151492f80923d0a493c3311ba12496013903a882f014420b4689804a1a22220c5230881247e27a81c283ff00cc0ff4917809e3c9a489c33d1c191b2e6ea86190c42187c6c542e583021b2a139c4fb05c90976139825c8db313f436c490f8076354a485c31b2175241e01d8f1092070cdc32748ff9d1e063247dc2f505d2082247ac12d031923ce32b8e4e91df12b432d84c291d712dc742864e91cf08b4118807520d11dee1878ec68eef15d432442e58066080c0e2429f89ee445a14ec29f05ca0a723b7c03120b1) (ReplayFast.packedGroup 6 0x13fc4d38723133d24861d883b3134625cc49049a788ca22347ee85ff13551c8e31a86310a121c8c49087330b3e16b42bb89a28e4713844b989a307623fa439148718ec221c431986310be20de431a863305e20bfc14581c3005a13641cd83d50a32269a438c2f108f218c417f848709f613fc73689a3135210841d8888b1126178c43851f78c4a18ac52051f5a05604828f7c4ff23dd47ce8f58a50a3e318c432e5041806e41028f7c6330c6241345cd85f08ec3122c23c83c912e60f1a263c4c705ce1d820dec30305e206f40e184fb041947b610b886ca39f42ec28091871426473c48751eb8c421864514913714b947a655d8619156946fe30c891490cb244447b830305f208b443250bb89ea42ea432c21710c91a7e31985270d3d28062948a2d237e29b24c7ca35145229044c785ad1401479e00e8ffea30f18d43199186a3cb46d451c51e3945229443138a5c916716344594273850a09ca8f0c6331f1526ce4d98a0f226e287c8ee86191445477631991dc936718d42458305090211e430f8a230b9e13fc4d951df8902140423c863509160c142e78a23226e186450f49b38c4a287a4c5d137143e137c02391b900760f544a480ed14361c5438d85211d620b04511891700d226cc00c898b04f6105477e51dd8a4e10ec30651db8a0218d42458305090211e480d84df14ee2a2c2e7861f157d293652e86251499476630c809ea3af29dc30c8a78a37b18d48de51378c6618c489b4f878a623e1c76b4f3d8cee3ac479e8708a3ab142c31986310cee0b04758871b0e1203142cf85310c06137c55f913784fa44da8e9c63506060be411589710b3a0f5c2918a6ca39f07bc8dc80450a462a5c8e7893f04062a4c8e8c5a501da1a028e7d1b90a462a5c0f7804501be46928e6c6330c1a183c211829323973b4c38450bb8c6a18cc85d51c98c6a122c182848108f229842e78a48a38f005c00c8920a38b18ac308843f14d116868dc85010c6a122c182848108f2173c29186211576168404f43b987720d8a458c4130be120262ff88b08f5345443d481a310113e0e7c18a30a38713fc2f851c18c0e1c228dfc62114f1185625f8614a37b148c2ce51bb899a18328dcc6350c66140426c51b78426167276cc635236e280c514850b1f223cdc51e859f1db146de31a848b0c660c142408479236e173c26c85232372188453051b99f22188455d51b789f613fc8db850b0c4e287a8dbc723236b189c55451b38a12142c50551b18c42288a8d7c62b0c3e290a7c1c621151925b64e38f8312b125365078f8312d924be27084df14b91dc61d884e5129a0fba2cdc517125e166c3b85039863640e28d6c1f30369012602482151d7d2d960f98b649d7f142c75f40f5805603d230ec32b092e18728d5c56f0b810c961658324a35312b419e819a9d2f04ac74b82c71cdd469e00e84e506c9408613e9020a34b16ac340517985263d2a8b9c2930b323d2a8b6c01b00d13b5e02280688e13145c76b46f1877200843788708a2c7057457250f988fa12f27dec00f1f79218e2a88862a117128479a84bc865f04ac197868ca07319643234e93849a422a30ec30f096e23ac382870d1bfe19d4519861d069519263968a328b7b0c6c32b86488197124c3ae917922e612442de83e70ec615ac1b49163079637bc24283a71d26108470980ca8b7b45e48b985bd0ad6190e1f387628b7b16f425984930eba45e48b98f990eaa0f9c3b190f106d214cc3af916307360f2c1d3802901361ddc32b87590bd717fc185916d21f116f6249875d22f245cc24883e70ec615ac8788369079637bc2de85231d260e0470991888b7b15ac8b18485079601e46f785eb0642462404d83810062147421086430b7917ae2b58e471d2614742df455f8abe40e22b8c5710bd6192a8d1c457096d1cee82785e30e75468602e902883230cdc0c8519f8bfe10d28c5c33511d53a760778e9ca23b068c8c54133865e04ca408c4971021404e19a901284cb008c132425b84b64472220c0630881467618080d70a8e0bbc1064bc980b62f2277dc0271df5257602d895c8e5f0144397519b86e23fbc0095199834a1e5a743ce87096d465e17c848ea327464c0515195862a18f28c9c0110239464617482bca31f003400380a2a31b13f41bb518b865223d28c4c00d000e026a8c3c52b09b126be1e289aea30b398c2224ac981b603b45644acb81b603b45655183863e192a8c0c2f305d20a228bfc0ed11e145f6083811c9da33b44774517b80f60c1a8bcc4970ec945de17d8251074945d60058253022e3cfa173c4b105cd3fbe1fc8feea2e712543ad4ee584aa3b924bbc18112ed20a62b68f988ecf20bc4148766a2e313ec2bf516f9e6e38dc75249ef8be227ba796c4f71e5a15fa8b6cdf1213545ae81a828885cf0b9c25884c70e9945a630087fa84e30c741385167863e43ac325516585ea066a8a4c0ef2291458e25483c694cb13445325161812a004a7f7c2531fdd457e27d86b0a20b1334882515d8292043a772c5e91dc9456e08c806ea2b313e42df5157851a0a2c18e81c0a2ab125c249881aa2a7335c6888bb3179e33da7bec31d1ef945460d281ad0f41453e68885091a0526be27c89ae967f094c1474ac380560a3a070c30d061e1f52067c0e1019e035456140e1967e0384564468d8d1a06324c0c2751301)) (q (ReplayFast.packedGroup 6 0x1c5c4558969080e03447c88a74880f46cc39941f78ec2101c25a85c7121a23f44b9854910fe23a42cf81f690ff1d8431a863312e613ec2a484d90b3e140c2918733128d21a631a863314aa296427d86678a4613622e3c38b0ec218cc8f785c70c4a187c5548abf0a9224bc293909e8b8f18d42458305090211e45428a8b09f618642e78a8c896b101c3b08635060618cc17c8a9314a225cc27d893f230e13641d98a130a462a5c116840d842e21a2203c7610c6a18cc23c84870b8e23742068a51152e0ec429184d909fe2a6c1c58a810836101c540848108f2275425f84b511b510362068a59071618cc31a852309b213fc526440d8716199c1d8840d230e13fc5458761090211e425f89df096a223a206c667230e13fc243847908360ec43b0888b081a101c4cd873f13a20bc417c8a3106930d441a4887e8ccf0ec42d685470ec218d431986670a46136427f8905143e0e2c3128a0e920b142c29185ad09ba18d429887171c8a3ffc00091b71d7d23762e386350c662424488852309b213fc48a88b98c32189448c91dd1209171e2e388fd0762168c2c185470ec2199e2df88908b8f168c2c185470ec200b42e385bf0cce22b61d888908ccf13742d1858306060be43338723046225943c18049140d199e2a3830305e2083449a83b703ea22b22e3c5a30a8e29441d88a510b061d8423c84870b7e0e2c54085c709fe2a6c20d840711b9171e3b0858305f2461c4ad8a131c5a085c45c45398a06146428d8a7514f214e42e3866694cf011475f4a61842e1db2514cfb50cd6475a4e5c6cf1dad269e06f80452059264e554861923ba027a4c7d1eb239124be31a863122e1248631a830305f2164c0628525045521c6016872381e23ba2302c0f11f6d152631a8631225106f631a86331cd9020e3b086350a921c8c4c9904d0c0a2944284892f010624d44b98a550b5a14c438c86ad139603bc0de904104f613345c681ef048a084c1ea859d14b106f64e582f105f218c45148351134d020e04186050a921c8c4c9904d006e06f413d91e28e4715243b086350c6221c452a84fb0aee1c8c2db8a6690e315243028a510a120de41cd8871099a13fc4908a61131e4734503498f94ba29440888fb50c4e263a490c5490c0a47ca438c6050a922944438889ba3d6298243cceb10b3247047a548718a9218d431984d90a421c8e1ea8a588c0b152431a863309ea1814530851b09b118162a484f50c0a3a8c30085ff2396281a302c6350c6614cc26c45498ec218d431986310e46009443884e50c0a13d41d8889306c6136436685030a32146c29988910b46152455d85fd0ccd18164388723004a04443b08479090e181427f842110f23ffc71b8f3690f32a6c1d8840d1115181643884e50e4600943b086350c6618c443c889b0762224c1b188910a92136436685a30a06166454b86671d9e14845098a9f0c0a3d2a44dc87910e21d841d885ad112121e643884e50e4600942cf88790a1214c438b8e451ffd21e62cf887109ca151c391802506f218d4181863305e20ec41b1839b0d9a1b440168721038207bc2ab8a971d9e08348e98bc3142521c643891ef10e20de443c852f072d21e6391811110e22e6c3b0837910f20e5c4a58eb690e31c8c3b088711136248443c894b1d6e2a4a4a5c6350c6618c44b984fb127e1364299857690f30ecc445840d155221e47fc8a9a924314245ea872310e2226c284894b081a16cc7c2489b8c6618c48e148718e4604443b08479090e108427f913710e211944908aa10bfe11a41f0889a954317fc446492192422a8454f8ff907aa2aea550c6331fba183429089eb87aa2a5a490ca931fba027a438c4030c6a18c42848f850b3e169c2bb8ab114722a9432e86211e3e3fb404f47238ec211e42438723209a21c4201841b124200841d9836108ca11a43668e45111a223c2cc87170bfe2a8456089eb0a120f9c3994ac18c6a18cc31884f509b2146c2998577013d2a8679b8ac113d72a7c8f0861122f2284a490c723209a121c23c88710836100c3b086330c6227ac69d89210a8e0ec41af846508d2391444687170bfe3cdc5508a9f0cba3eb42df4f378a1216b479b4921a09a27ac69d84030c6a2484820827b099a13ec5c68a9303de16cc4a487170e323914356835f07aa2a941f28f7f0b392486826894b13d63fa44b989209fd328e43138a9292972aa44b9894a9a7713842748a9a93d7100c8268ac1072a34ec4f5897309d22aa24f5cd3b12e62434023801d1eb203b44f54ac189ea18d431986310762119423484d9111a146c29985ff0cba2b024d3c349111221fc2aa8248877300841dc48718e461d8443883b107663fa44d34eb789ea18d43198eb6a1a70f545524fe989ea18d43198d3b12e63ade1ea8aa51cdb146426c4d3b89ea18d431889430aee16d4520c3d5128d269e1d983b1209a1cfc490904d12e628e48da8a92924324c44a58627127d21c6391876111161cfc3b086311126176c39187610c62224c24d904d0c6a23944388a9b0a122484554897309f615dc4a5859f0e65248627085090b5a14c438b87151c8a3ac47ff800107a60df41f88d3b21a521e61ea8ab490e3290431a863305f20bfc27a84d90a3e146c15d8a1f157e0a5c43c47238ec224843918871111618c444991371d6d1c8e490876108f2121c20184211736) (ReplayFast.packedGroup 6 0x10ec2d985ab12121464488443b8492167c0488083237203b42d985ab08762a5c5528557143510ee04191b90a0614645498a1312e624fc00b878d134d092604191b9049210ec0768091089e14642908a9314262a7c4b984b50e5d113e22780ed0122020c8dc83d5154a2a5c2abc9730a36290455d80170e5d10ee484851908750926124843b0a5e0de404191b90a5a0244023844f0aae03b40348017148225cc86945578cee45cc79e444f87aa286a124c52f0122020c8dc8521089e092450b8a2312e603b425a86d7141e262c3108a028493020c8dc852101220b2c07682491dad0b2e29780830a02006425a8973013e268c31090411471092604191b90a42243c0f786770cf6166475886ad1e96105c384824904260b2c30191d5148512d60418501002e471c820843e889f020c8dc85212066246431088f904fa46fa048c083237214042a380910aae12d448485ad0b8e113c48045c786060be48c3852311ee16fc488822d23d9113e04191b90122155c25a89090b5a137428183790b8e23dc22785210a62246443c87148b8f024425a80830a0218d431985139d9e10ea25ac5570106243c2a3830305e208348dc8669096a14942e389210b3e144c4b48a6d141613740244513896a020c487854706060bc410685c71242167c8dc85210a4a155c28183d712c225fc4b8805109ba14c438a85991d620e44289894c896b020c487854706060bc41068615096a171e041803b0b8d1856334861514e919a61c380828c2b151c041890f06060bc41068083070e00ec1ec89690b8f014c6a44557810602448dc90bb0a320e4c22744b587ae0f544bc444f920210ee1ea8910837b120423c86148123151c048843b037910fe49f894f0c4224c221dc083237210ec85d90168877020c8dc853300ce0e7a0dec09100ce020c48781ef237206f48e785b1073e146428d851f087610fc02291d0887f0f54505443b8902121c2228a7515762a240fbc427113906f6048848108f212fc2d68083121e06f444f83e107d2224404b877e837b020c2a3843b121d02fe820841e8123020c487854706060bc410681bd010646e40fb8525071e151c281890f0916120417c84790b3e164404884b108d240d41d583cd012e26c406191d309ba14c438a87190b321b944b680eb07dd02460418091017e0da423540bf8b3e020c8dc81f70a4214941c1838f0a8e243c0f7903305e218c417f90350826105414585c50cc20d1c05f80eb087e29b45098a9f049221e4354443f810610fc4c58a0a887f020c48781ef128a1c64356824888770c0c178820c83ef020c1c78547121e0c0c178820d0b7e06f607685b10106243c3bf8097206a224423483e1113d02fe4ea89c7130a137400c840c8123020c48781bd091611e42a383cd0122025c8dc803b0902121c1c181f7087610fc294805d089e43cc05f443f8606120417c822d01822a64061443b8a42113c879805b1dc507de04181bd08ce0e0c1c7890f091611e42a383cd0122025c8dc803b0902121c0fb843b0a42113c87984c7139e0f5c4ac443b89020be4296843f0efa067c26389d513ba271c26e872683ef020c8dc85010c6a0c0c319848105f2121c76785290462113c0308e75027607520dec4652069020e0de843b00ca14ac85d81f700ce020c1c083a1087a26f40ac89d4810706f421d87830426020c0fb87610c6212d48f386d10d5a0ec400e85ad01da091c44987710a7311840d6861c896b06f421d918709fe42ec8f181bd0876390c157889a8877020c0de90bb03ee10ec2d684dd096a281c0228a670e4e084c8de8a58896b020c0fb81bd217610ec2d691e71c8a1c5c4a289b31db110ee5288a13003a13941d880ed0693272c1b14083837a42ec0fb808314aa2a4c00e84e10692285c206c50b01da16cc7c34349810618cc31a81bd06922a9429184d909fe2aa40fb8a55003a42ec549878301a2084c4ba80ed0b660104034867b0d5a091c30c8347013e3e8c8f24349810606f485d8a930692285c8c384ff1552189454280650a560e0421d91d88693020c52a81bd21762a4c270866903ed020e1a481bd217607dc3b0863312e613ec2a4892f213e461c2918083076624fc4a3892d09c219a2041c1bd09f642ec041898f14a10d260de876106060be41a48a5510d213ec2c19187045a10345034349837a42ec0fb87610c6600741a48a9309f61524497909f1296461c281852314262a5c203c217134d0d260fb801d00ce06f485d83a10ec2138475286cd1c8a166438b83490a9221fc2cf914a869306f40fb8349142e142c02281cf0526180434f809e869306f48c384ff132506f60fb8067073607dc0418a49003a13d41a48a7109ca0ec41b186d10e42101c0f784b5037a29d225ac5a30aad101e0418a49069229c41d881f7003a13941b186cd0b3213d431a863315ce136428d851f0a7229e45058a771eba09f451641f78ec2020c18182f103ee13d485d89010d7a0d2410681bd14ea21c42e34349810642ec3b085490b7629f20fbc08303ee24040418a4914da12d4538802d0ec2101c49c834914162f3c39189688b8f0f644b443498106292453684b514e20ec43b082f105f2171c5168349139d171e0418a28880f16b427086f1019a101c53a80d112d112d60418a490ec225cc2a4892f1272167c0f7802107661a1c3688e450d06))) (q (q (ReplayFast.packedGroup 6 0x248a1a4c01d0691253e03a80310849179614f853b0bca15fa333c53b0ccd25365de80d51611252e24984b69257068c49549478942130a4a2c035135e0ddc27e864a928714f403c83a89283142c0228941059a073a4a0c4e300361a8c73882d3036d24fe49f8beb07ae36d249fc3d507b22f9249ccd030c563412466c0371ab919be24b866e9197024438b8e71208d23264e789dd07ba2562454cbc5057a0752453c10300561c2a452c8a9119222942a688a6919315542a788c89153232c4548551119924d627785bb0af11b3e4a086cf14fd24c6022916c916318cc31884fd116124a600b8931125227e2498c1f303e2250a497c0170606122c17884790c620f24556492d80361032494c1f5125123062c68585118124ae167876092430cfc0f182511c1228440c2919d1ffa004c8a2908692330bec1768286807700ec48790151aad0f3e0f883ce922b023c8b049119222318c57c8153182d24467558ad302a22b9207ac0f5023521be16982d510dd24261dc87b2920b13ec88b41318262000a480c00b1e4123fe2e4912291fb23f41db83b116ed23f65c183b31b4123e68098df91d2923de2178d0291d337dc84e48dd8bb6126c37548db816e0d0c72c48bd861642da45cc3431b3122ae25785c691370ce444d489f867638b244dc2d7206d22462ff8dd28cdf19bc31f478d86061e32447c0970791222e70f8e908e77126c1f881150e751bce37990a690ff005c103487987662e12438c0b71aa51b4618b86d0835f07cc0d745c7816e171a436d139217d21a61d983b116ad219606b85af13a51e3600b82088eff005c18182f104111df60b58c068ec344746fe90fe8d8f1b1c1a5472f9fd61c12393c1151d2d1c8e25284208e430ac41ac435585ae0d52378c0171ab51b9632b856d21851b5e19e865d06ad1b4616b8c748d3f0c5c34f46a98bfe23fa34fc25105ae0a2a15cc25105ae0ce415c468389561112340c1f718d119ee25584468cdb0cf482d466986763ae230ac4e72359166e0f9859a8b9f07c45c145c7868638022d0c3d51e81155e1a1819a8a930c5c1ab451386560d2a25ac3b719f5121e2428d68889f00a44e6443f8b521a021b3c02509da24ac1b3443b854e3ec2205c53b0a7e08c2203c4cd09a615ea1dcc1150f750e76020866c860b16647588fe7039d0b2e2718530852f0e7419f9028849313941dc41f783ee319c2158d0c83ef10a42138c70837b127c25f40bf86b20d4418d865c8123138c4a44083894640e200bc083002e0e4414b80bf0c22020c0fb8369010646e414b85210a4e0924297809120660b2c2a485c318a206f2165d0d314e102fe04191b9052e148429380bf0492120424384470c160b2c51683d514790b2e31591c507aa2a2214bc249017e46bc1248f83017f07dc00b80830a0211e4243866b017d07de124852f002e020c48791b90a0218d43198481090e0e1c81a839103ee3b3c29485b31752111444b889d052e0f542298a68852f29d455d8427151107de04190350a02005c1c88387049214bc8dc890f06060be40fb85b3045a14b45d4863110da16345448e4d0c4a2ad20fbc083206a005c1c88387049202448dc890f0902121c290844503ee2a14546856f0b6617fc44e41f78902020c2808017070e0e4424391b90a42111481a82490122243c14b82cb03ee413482091f6852f020c28090350492024448786330c6217c414b42cb8902020c2808017070e0e442438445206a0924048890f0c6618c420585f1059507de4cb89a303ee26aa165ca7715522afc0fbc56f0b6607da14bc625155215bc2d988968493005c048808323721404487848108f2121c334839307222a4c5368a81049219ac8208a9b083e267c81a840b0ade0a5c1658521153e111421388168597284c18182f9045a2a5c2d5821711790a5e53686350c663b3c4f54249802e020c1c98391150219a453691b9146a092450985290c462a7a124cedd07aa2a7c2908a96802f024404185010492005c82082970596473c04191b90a0629c4536899712e6146428f8019127229d42038a0a85970a5c0418501002e4104819827d049202448dc8503121e07bc31a8633059629c453b899712e6137c00c893901da16cc206901b14161c6476786ad14ea09148868153042625a44dc82ad21450b2e0418501230e005c8ef8083237240cc14b850101da120423c863509160c142e7801704fa09240488503008a0b2c03482c10e360e0c8ed4297810640cc00b827d0492240448a90bb1172242200bc249010646e4280863509160c1424082f908f20bfc00b890111f2461c2e7852311ee0aec48c829710c9005e12480832372005c28f852b1401005e07682490106243c0f791b9002e473c5368a0b0a3201148d28a74802f03b41248091010646e4281843b12e610fc49c8a2d1416005c4d38621042e29e42908a74887f14bc07680832372140c48781ef0a0218d42458305090211e42e785230b6610fc25a844f147a101c501444fa36201143108681157510ee041890f03de46e45388a39142e148c2d080450d022a92124c0832372092429486350c661404767851f087627ac1ea8abb0c4228f221dc0830a024104819827d087609248dc851f089e267c0b289d4889f020c8dc82490a5218d431985011d9e0f548f4443b8c6a020c31985010a26092604191b90492) (ReplayFast.packedGroup 6 0x2d72011c0231a4604041c98b08810f09fc16e4023877633340808b09072234641ad8d0d0a12008c20a87151d62185c1eb8c71177a253c0438b5c882b0eec666835b15110eee0118a7702022c241c885e486b704041c38b08846705dc68c410180460404691838f1a3208cc666904302ee33c2119c2650202348c1c78d1902ee33c47a4816118e10406119810119bd08ce1198349836a3332119c233004609ec1a48369023d0d2601186d9206a10546994233804608cc080c1dd00ca0402119ccf119be2504666904d0691077668683d51a5e0344498410182020e0c68c852b004600e40bb816119e231c408190b5055a004c78381dd13ee43b2080c3831a32008c080841909bd04061c18d1909be008c01c89e309fa1b641ad809f222e0f141e083bb0b962d742208c71008604044bd8ccd0ade08ca1adc0ed209a1e0c666821300360d6a20ac4150bcb189468c4265836a337a011c2650722008a271c0c1032645ea011c7011a46099468c8023199a138c33584de89c718ac69144df8c4a34ca132c701184e2c2400c826509be34345848cdf008a348c20680ed09ba01a404f86770b3229843b68d2f0426148c54544df9612099466f87011a46309c00c83d5081a34bc26f84dd1a66027c3898d3684cb29fc5de82650d2d0b2e69b87131a6509960118ccd13c60f54520402394fe2ef43808d23184e008c0da84e319be2a1458482cb013e13e454087171ce2411c73f826516ba07bc69983c5135e179438e8d2e9503348c54481b519be348c540852b044e2a2e29d859c859706d466f8d23004616bc30a8e710e2e0b2c2828696950b348c5428e710e2e0e1c544c0911a192a168238e7f0c2a2d740f7809f078a3c92540cd2f0a0a16a4165435b8b5e18540f9835a94ff309c540801914fd2a065408a7f96120e1c53f4a818e02348c613816b02a633c46388a8120be337a540c2ad1f2e01840ed8d0d0a4a0f746974a4194823432315c62b1a3129fe1eb8d0c92630f5c5de47018e020e4c584892d82da309a380c38f1a311a5e0688d2e8693189c69941b5836a2c2434b8d0d06920e1c67f434986922ef40da8b090d2e34341c682631a462d7428585b31a790d260da8b090d2e34345e7838d1a4506d63808d23036a33fc276804501da29fc1a481351a5e0eac1d881ef1eee027a380c1b519fe13b449641b580361c040da8d228e031a5c1c28d0c8d2f1c0434b8b088e03006c540851700a20f540768d2f1262146433c86771ce2166430a81cd0e02027a540cd2309c61a5c4968b088d2f145c1eb8bbd0d2e348c2718949010e1c545e18b5c8d2f0f5c5de8a8516ba00a45e180f10d2e1b3477d8a80950b098c540c39319fd021e2d9808694ff03b44988ecd14711c762d4850501da0f5438e8d0d008631c44a78c2702da3e7c21e8d1894f3189c6784a77a09a34ca315c62b19e129d6367816b16ba253c6134a71871e0e5467f8b090762139400e804701da3902536c4970bba1cb47194a69882a26ba52ac00b000e052a150c2ad0542043a528c183211246724b4c20b0ca340cc1e5409d81f20cfc72c81e3045607444b48a552112060c1838319012e02742c18a510f861edc3dc87b3065612747fb865094b31e5c0d187b694ab0cfc0f1822b1cb218cc31a877f1d9e15a47114969867e0bac12b8259211225a2528c33f03c608ac0e88631064229448448183210929461908631067e078c8ce8e7b12d1027618e809c949b30cc0a98b168403005c100492b861624aa466c017119928fe0c08a3e9493011453f4a43858e3a4a520c01721e928f600b9024947301147984a3580563542519c319201115c62548570946313c47854943802e400a1dfc3bf128528b627a905693eb2a644fa4a2b867e2a8a514c2f322ed288e0d3913a875f0c44896429b859a0a6a00fc01f075d287e8dc90549303005c4c04a1b8e6e1f0243ec5a910f9285e826820a9427412c3614a0f892e1f0a505c3f908391b1e36384b6940f0c842ba90509407196c8814a01812e28aa4fcc631225527ae24e9130836b138c206408b803e022c0da49df99fa0ec469349dda2822eac10b8bb893ab0cfc16149d3863a0a1a4e7c4ad0335273624d85db08a619224e5c467098906f60de849f1b55263e4c78b5703ea07cc5a546b5849a1ad24a8c1f112a1271e24b8a32937b118487449b988c226ce24b84b6929711744a549b188c218724d5c4972329269e69f81f116e1268e0b38acc829b05340b4817302ea2b4a0a6c14d162e059c56a414d829a0594619499f933e268c0ac8165180d268e4cf8ad502a22ba24cfc16902e60574566499b82e205646434997894241aa387c32b209e1c3c45e418d825a06324c9c62b1a29263e0fa81f11991248628e8f928f2b08c488b822a8f1b0f843ca429f93ee08c2144c01706061e3410385b711cd027612889210c66005c3c6829f0511003600680070139262e19e90c0930b0944850497f99e2339c30f8ce892f312b44a34975868638322afc1eb0abd25c609684590d1925961a180b7032d19361a1896487a70f4c1ea86bb0e8619324b6d1a9129e244a482c1e3120925a60f18e59120b08ac70b8905040d0b9625682e492cb12b47068425033506360d183291cde06324b0c2d5061e1d860d1876092b70c7c3234959855a2662100c1fb04020c1a491c01b01da)) (q (ReplayFast.packedGroup 6 0x23ba159c2b30de30424378470185c20afa379c2d50d8d10362068ec68de301840a546dd8d861c0c39a834b136618a44e343259b7e37c419241ff8c2207fa36ac5350b891b3e16b8f648d5b084470046ab8c3618f234ec4af21e6067a34bc72f096d084605982108d130d0c4fb81968cff02cc870462b8aea384c20c90108c2f17fc169862c8bcb42fc1ec8f8e8a1f195437c44e98bde384a271c4a11dd909b6149826c89bf119c0d78f09098909b6308826c8993175c31f854713b512d632d910089330c3c87f447185aa383a226c3171da911060fc89808393078c17582570412072470b443188da17fc2184415a09e103639e86c112950926251864a848f091c12444058062444408e43bb895a0e7609e819a84e7125c83b4027804e09ca1adc32b061e187424b834b0c4618a4734909a869315bc71c432f8856109c642423585e608d2165cd09084e3452160c0b7045d0a0e6428c8f084e321a140c2b105b909fe0d2832e840308040e042738d5613b47f8426f809a3d42136c603000109961eb8bfc849321a45a7424790d212d2119c49f08d212f20ffc601000107762ff8000839b1dec47487348373058c0af8afe836f390c8c241b58b8614ec2e241af88ce3c72090c5ff20f2116c6f64023837227b200fc3b3124a3ce448b40018242337c0008b09004633fc00e81af0e360b041ce8bbd00ba007c1cd83a101da14ac0db41af803e348c2d981cd013e06bc68c812119be007c691802319fe3e44697852500022c2400e84e10a621424686806501da06d403486791c8a1a1c5ae81dd01f6007c691802319fe0004584801d036a01a433c8e451d4a0e04233878d0b6e34da0eec0650a4a089c19680750702439c06341cd835e34640908cdf003e348c0118cff1f2234bc29280011612007427085af0a621424686806523ce03b436a867f036f01a40dac043070210f463841af803e008c000911a82430004584802319fe007400f8d2302031384206404984da4492000c001013e040466f81b5199a00b400f8d230a16008c67f85b30e662f3c5ae8bbd01e2080c7864001803e348c0808cdf0a16008c67f84e10b5e14c40248717177a3914029824916ba03c403a8fff00023da475f4101803e348c0118cff13c6015c09085030a1234341c58d19020206dc04f83b1035e333437884ff09bd06de00f8d2302421424686838b1a321414697801f1a4618941654121803e348c2d981cd004633fc00f8d2309c23f041d583b10e66027c5ae8121071634341eb8bbd1a7a3c941018ccc8243008c67f801f1a46073427085310e662d7438b8e450e321ab47388d19072e189449d8d33184e048466681b7114e34f412f8bbd01b600a45e881051c861e0c19f8213057a412412341cd803e348c0118cff004200940138b5d184e33348268d3314f219ac699801f1a46278c4f281ff1d9234bc1ea8d0d071617920a7c03314a504d632085948203008c67f8029005600b45ae8c27199a10244a840f584ae431205ec4d70af5007e00f8cdf0692040428c8d2f017a03d45844101817a2c241c68d0d09ea14dc69b85b9020102f60a780bd19e204d466690431259053e68c801f19be0e24686814f147234bc7fc8a71013d053e00f8cdf06921a9416086a31c8a007c66f80bd19e2008c67f9043184e1a24699902114922d7205ec01f19be008c67f801d13c204d466680bd0d461a9472286db02ee34640b5815f184e31c40818389029e3434699870909d20d8c7ac83a30932101437940bd803e337c022802319fe007405e86cd0daa3ac433f817700d234640af80c904ca31c41c48d0d0e12108c5e440bd826a333400f8cdf008a008c67f801d017a34341c48d19089a34cc09084c909ca0734119809e8243008c67f836312760ec41d98c27013e09cc5ae40bd826a333400f8cdf008a008c67f801d13c6279414a84171e9631c4109829303ba1b7433f817702d601a468c8c27019200dc081814f1a6613a47ac8403024209bc14080bd04cb034c5de40bd80b6138c05e41dd803e337c20b8213052a1c2413281dd013d09960118cff003a278427291a706c60fc424c83a308e238f40bb84328467084c0eec01f19be1abc54a413584ca007e09a8b09003e309c0b5815319e23d2463840f587aa0e34686401f8a3e008c4f189e5003e108c0ee8b09072a015c525802b071a3464814833f03ee040c51a900b0566004c4ae8e0103d211f4239830701ea0a0c05241dd83ba31c41198ccd2086057c6784233803e07746388043084608cc5de80d11a5e0f547cd8d0c8467008c67f801d0a3e035403486791c8a374404f89371a6d077600f84230a3e01840ee83811a1907764f18061119a33347a48cf10206008c67f801d00ce011c3678a7516ba253401880690e1619e200fc01f161204d61c681dc82030f54697401f804633fc0809043199a13b40138f4918e2010c1198bbd003e03b4034813516ba19e40f7807500621a72119c02319fe3d24638804309da009c06a839d026a19e40f781f31c8a027c1b183ab07b23ddc697410182022c24678827f1a1a0e24119427f82022c2402389e31262017406888cd1a5e333428789228203015c01590290202040c51a838d002602c44988d0c8203015c814851f14960cfc4f18943199a00ac0118cff057a095c009838d1a1a0f5c5de807504c6) (ReplayFast.packedGroup 6 0x1b7c6ff8f629dd30ccc83a439d86820e7276ec19b084a380276cc2eb1fc930d658c8ceb02ca30d276bcd13160605b46104ed580b639e40d84ecf983a30040b08ace9d9b018c0a3496b801225aa764c06d00d6004a75cc0970aea082c81990109d6f0c8404b85751c2e4184758c1e51d4703f407c806b018d374e6e986f51e553a5e0c089f9033e0794879419f821e08440cf4e95a09a02948b28208931b024c4c64e3f827a067a45ec32b1c7e22f2749c4cd1c460e92544c4a715113a4604a80fc9cff129c2b58e03922a380a73ac3410cfe39d40cb4e7b9a8a3d241604b1b963605c40ad8aec96372c6c0ac8c8c9ceb04dc48a80f89cdf0fc46e84e6d88b6284a735c5ef1e5139a61b4839a9c5f07ac7174b37863e2cda701c3cb079a0dd41d38012942717fc7018a6e8697284c1a54e3f9a461b0a216c5ff214e38fc76343df885a0f7a720c4a30cb2130a71dc335111521b624e886c9c6f01d4063440f87e2103a445c88b20f128ae868873493c742247b080fc938f12b42fa4923a11234ac009459181fe078c19d8319138e2f144918fa5145616444f14e11893e107a2acc5e70ab125f64be909a9a4309441474d178cb240ba5e3c0011c22345c30f8d2087f7111c22583fb1c422f1a544c321151115ce2d58d1e89e30c842b984f10c9538ae1708d9905bd2a267cc8a889483078c19f8a40909304bc09688489c3f1fa408a880e9bfb116419886071ba211b44754df9894e17bc7d54dd1924e04bc6e84df18e8a38f4853471988b21c621aac31706a937b601891929ba704bc30390a686a70bb41a948399086090441c4c2b85ae30aa385c4b10e1528fe1bc843490ff1fb408a88168dd30c740f1887f147d093e12786e89ba3181c84b47198bfe1c624b8c0b71dc2259236eca430f3d077630881dc8d8b17fc8c546ab866625c21adc30f065618741ad86dd0d8a37dc6ff86ab213536ae19b8daa9b9722ac6034dab990a0f6486d4da18ce218ba226c44d043a0ae26ccc33f1da92a7e2c88a9e9ad302c405a80128393005c0e44d63861a1e626aec2e110de33ca22ec1a508b9356e1f387fe9aaf43b4554c0f901f600a405149c783c639cc8ce8aa9002e271a6a8c3e10f7135260d2879a9a7b0d3c18347279a461cd22a8c5511ac5117622e87269a770cd471d4d3788ca3452699c3351a5f16346424d2b80da03f24dac5691369348e6fb90129a1b34341d44d19a31e03ca686c543060d275619889d4840313ec1004abb809e33fa0a6c14d1575113619c844c87770d041dd426d884609b20dcc15b03711cee22a873a937306944dc4a61835a2982551c30b154518160298604977b3f0c0f1833b233a0c645de428985f20a2267fc5170609261e3bf898692e306944b84cf1812603f265ac4971969337e19586f2999b0c3c40a4cb5861e1bce23086f2990b11847434c7587ce202a638c1e503ce0ea2619d08901f1309e2f784208393078c0e440ff81ae03fc8ce49fd93fa1672603c3e90e9d2f963658dca954b16045524bd5805e0dda5e9c11f18492d3e5a78b5d00dd2a9648d811f0f163092305c51f07351826304860b15492dde5bb844a97a32e6c29b4bc99dbe081a4fec1e713f92f1619c88688e5f036c39741c983a2072409883068c8b19142b08d2a84b315bc77c40ff8a8e03fa0e4c25903a607225e1c5e110b12ef64c08206954b0a945524bab89de40fa5cdc37f0a36112a5c6c4731e69015e02b806e942f15d450b8e12970b0b741a84b8389a238aa5bbc3fb0c1d2d76017802b08392d3e02a805920d903d609d80f49697112c1fd8e209683117440c4b09a0d20832560c397073e2afe017918c95773c6c5678af902de2bfa46fc4cd11bd2ad60c18e6a956332d41054aad88ea29d481884449553083427d8206954b285426c4aa386262032550c397005e0e7a54fc5330b85259e23a89669537045c72b4a9587ce209a549d0e70fb12a3625491668d8f0b4419586c695170fa43aa4a89a04e192a542c49710192a062498804847708ec3d84a7fa1ce1fd24b4c09912d1246e48d875c841f427c26c81bb041d29e61cf839909e60dda53bc20d041600dc76f48d58a82231e03e83a891870b5416688c28287050c09d801291870b4c46148c591aa231c2ed88c490ef0b3443b4a7588ea4062538c5831d0d29b612882c294c30cac45e440f8bb6103a529d03317a6106a2eac3fb0ba9292600883fd1a55290612b89f894730bd454c8ede944312bc1a18e01033604e44fb49e584e61d5a4f1d09f0efd27862ed89db859a4192300cdbf0c020b2470146b5858e1ad24eac6011de636fa05ec4d10179271e21d88690b1e08b24d9c02b23e925ee2c785c092a309444a6c1d313a9250e1708a2092830da423483988de31bc4115470b88c21c2a49dc257058524de1f3881e919f180446749318c02234a14ec29d0e8924b62688fc492470034771436d86da0f2a48bc2730ff523a670f904e919b18448b48000807b0db401e48a7862a1032404c601101121a63198e7a8f1b3eec0a3473d86760c640f18f6b1f850a7e1a181810ade0c740f18957202a26ec3bf80990b1e284414f473382c231ca397c0e716811c761cb852713411c6e5088e0902951c4e389881c8e330b4c536471387d21d7a264c4c90c791a5e23084970d2d072684f81c88e1711ac68d47098942))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fc211825f034e0d0c2588041107a314432e8a550de2012c2f78f99217a0a3c34280fa8097097c0d38343027e108c62886f114aa25c47b28e7b0efa12c42358461014a340c8a78bb30096022410f83dd1a29022668880c9062e0d1c10982c119ae388c75a81c10b5e0a3c7978d1280e7097c0d380410176065409f8423068612c46288e772266052c039865d094a18c42f786d71c1501ce09f842318a2295412f81a7017602e418b8343030212c4235846115fe27448a1871b044208747868d1519ae44645a94041862e04fc211825f034e0d0c258804111ae0b1416b8d8b1fbe11f432e8611024e29544d291330bde3e642748571013642f44f986c50f2a033c17d80cb051e12dc08881790e0d010609f842308c212c423583ab04be069c1a181870302084c46b82d71fbe2ecc32e913315fe2b2c02081e30aea261a020c0410846269452a80a5013630745a9801900e6022405648d784be069c18b8ff2914f29547d486f185f61bc209fc8d7114e04fa46bc25f1b96069a466c3e90ea1229e62888cc90b30c5c1a1835690a3260466246ab96ee111a09fcd5104be069c60386ab016e04fc24a869d91c621644034495863e15ac72385ed0bce163c2af822f0b7e147c875413f816e0d0c6ea8d53027e04e448a849501ee1a74016802b05be2464762477d816e0d0c7cd82c104563894711852317291aae60386a90efa1aaa41ec0b7068606040f1831d11b6025c4dd89048817102c7a1477d84be22ac0d346f983c60c7488346ab87ce235c195883c8d53301c12f81a711561be21e4c02f079112560f48fc887c3391c2f685e70b1e157c55e90ea8667083c8cc81a6864f1df457441a7834e0c9c1078e2918a237f43cf4327892a069c3d8820f06660c9c50786aa864f0ccc4538327196a1eb2199c4591aa20c7c72385ef06660c9c1f0812d0d5611b435443e186660c9c4ff86de86670f8419988f50d261d2453743e190a2124c1f048a7950a1aac3d046f98962198c37c41a7841e069c453898d834a1e9a453c1a7041e1ec447c87a68df31be438547518eca1d744538750834f069c3d881a511f1069e0d3820f10a611846a885bd0f5a31446a8898d0f3e26d44ed498d8f4a27843cf48a998a2213a42cc35b1041069e6a8820f22a2069a3bdc0750025069e0d3827191f21ec20d3c1a70f62083c25887a904e21dea41fc4970f5909c63d0898d180e09c41938237196a20fa3bdc98d0f421dec18e8c0720c2025c758477b88c222a4193877b196a21623bdc4b70e0a37fc3bd8237107d26364d8898c93ff124c3d249b1980e3adc11b8798931b15ac7cc885109260cd42c691511909238e24b88209153125c2498858834f083c24a8c75034e214a24ac7b1092a31d411e89b1104d125645487b118ea0f9c23088e30156204c24a8a2291c702ac5118493046e206427487d29153083c429c3e70f5520f665a88e2907720ec11e8237107920ee4298239107518fe2de8d508c7b22a415c420f841e1ec2125c4d52075083e1258457131a092c10786511aa1083e4c6820f21720cf412587c70fe6404c6a88497062a1d0c6ff863f0c7a3b1c2a385d70fd62654502847f074e1b5c04a8edc841f092c10787e6931b092c3da83e9119f032c69947b583561d5236bc485094a3d4a362c4511e210ef651f839a86db17fc467424b841e301c6a8836d04960a6e2de84b11435092e18b84b10dae354418b8c5120261d1471e829b04961f0a14dc33d04e2025c2b789ff1432066c09387bd219e1eea125cd51077a1ebc19a90130f7a125c3a18dff062a18fc2a389ab0e8a1adc19e818110121ed414d899504961b12404c5db0f750ef619e84af0cda066c54c80af027243cc48a8d2a86db3544258836d063e3bcc402846118ea124c19a8e470bae16348098c850e8a38f433888090fea439c4038e6d02b6433a1b6cd51096220343308c75092e060453887cb062a26344038a6f0e8637fc76389ab0c7e20142eb8547140a0da44ca808f171a121424583bd022e0db476480fa931b263440290130e8637fc4d589b58bae3ca24c6c46113c229fa414c3e90c85202616690928faf1d0c6ff83e90eca1d4418a89ab1d8e175c794875c8d8b122c7284271812e15bc502420f841e1f5c138820f08af0f9c3f84271841e301c1388651046e1f1a1f0c4570d8909c61f087e8841f301c138820f1aa11f1630888090001083e41481ad068e12c41958ef30fba124c66f830d0f8a083c59b4829835a3c1a138c271180d1f3e1f388188eef184429c800084e309c46a845398bfe24c2138c539068e12c413886630df21ddc3e742719aa23c2c29c856d131a20a418f80970952384c8308a19079a26d42f38e9504e20bd40f381e5090a13640cf8e970a6604f45d485830f7a1eec6e987b49e17354429c856b1f321f3a697c4930de51f3e6978493046e1f3a697c1ad064e34ba29cc539064e06b465a8a948a730d1c25886610a723544538c31d0ade46ac83085c503ce3d1229cc2370a721f521b6c0b3042224541b64a17826e3fba107c31f012e384c5009061142e179c13e81e7041e14cc2308a71175127fe18e856f20c2263417a81e513fd3c1e4d887e29df7125c3f94b37895215d459b4ef980523c32779c31f0bde407437c46dfa34643dc3814651812e15bc3288a008c5b177431687290e56) (ReplayFast.packedGroup 6 0x33c77280cc8233009c04781ad18e9033e30880cf035a0db2047c25f0666023c13c88ab18a2259419d80b714aa18444b889a5024e0c5c76d82c50b8e11fc239847d1bd603240c083470232167c85c80fb0d0a2aa4230829d0bfe06544ca81790b6e451c11785d7038e0a641608800832b17fc258846b17da0adc40081950583093c3e442b7924e0a643a28f951b410a763e8882122d21fec4f0824f102e175c7a94299853a249a08cc25f0666023c628833b04f222ac4b28611016e0c5c6f58edb030212c473d865d0532118415b85ff02321f0215bc611103e45a408c42998de229544d2846b0bde3e64100828f022e1a1473b82b71a3104662d98dcc811f009c12f833304f212c414c8fdb1eca023c16282c10e2606ac22c8d5102321d943ab89e11b7e180c198812f0eba1d140908e3d0a5e0da41de42c18962009c12f833305323f6c0478d5103561d5c3eb8dbe8533009c0d5864284ff020415b4279a332009a127c72d2329023e19d82d7011e0d520efca291ccd069e24b87d4832b176c3fc40e1847e1eba047cf650cc1009e6a88027063a097c0d381e3011e418460340ad9d0e23ac86d8e190d19009e6a88461004e02b40ca861d0d36097c0d387f5067e1f2c12f81df034d02b6013869b049e009c7148195011e097c0d384b101c209b477980ad0d3a119468d426d89261eea070c69b066e436c74386f3014e160c070830d0abe15ac3e4822f03a62a32127c1950962093c779880c849f009c19b8195011e097c0d3880d150215ac3468e8711d6049c2c185fb0abe1fd44a88a8c804f093c0ca80270c3a1e82127c195004e09b42588ef310aa20fc127426d93fe1e84127c32b1ac61bca0efc497096e1c0c6fb89030bfa1c146ff827f062a465433785d90a96077a0cac46118a2097c0d3833b032a09b424b84b70e0637dc48190bf0e0a37fc13f85fd0f92162418a89ab0bb2077e6fb8dfb02fe0cdc50e8fa1217e240c0ef81290a1a093c35c426d98a2065424b8027137a1e7a0cacc51032a023c2de869b1001065604785bd004e20fc23090e91151023e6a8882904be069c04082b7011e114414c83f9153503de1eb8bbe811f023c68d891d1a4a0e246a28d0f07aa34c201ec0811d9203dc05a803d0025023e258827904da097c0d388290102009c0ca81491fde0ada040c1e901620e9c0478080856f3b2407d80fd016a24520cac4b1032a09b6136829987ce2d0213ccc510cc509d60008ea11a2909b6258866318a209b424987ce84db0f9c87487fe839737bc2c941979d76241a0cace6b0cb905e6864817880e701cc3de417b86d20e5a0bcc4a504d209ec100890f090e108209fce5d1f2504661a1902b1d1e44cc0cd868908e611fc1e4402d805a2b0a020c06f212a2912013c027027e108c12f81a700821c2c6a88073142e0da42528343019a17a41fb8ee50842046434489f7027a0adc7bd40d3985205ac58540cf896211ac2308dd6819b2a7c2b386d512f501060208d5080e7108c0ee4041808212c40398c51015901ce02084b100e602b6779866080e70104013825f034e0a7c09f842306860c5c1a88657058a02b405b80bb00e60da48718e8f22b63f62039c041027e009c228825f034e195c1a1831706a20b1405680b700e502b609f842304be069c013829f068638040cb847d08fe049c05680fb00ce1a1472b8451019a12dc24b826d100103360bd8706815b108c4d28a5501363a62044c0b7092a1982039ca0f096e1c0c6fb83e901110106020825f034e12c40138661063e15ac1f0404184be069c02080b7004e0a7c32b88cc808304fc2118461096211ac12f81a7068601040cb80fb17660f641eb80551a2a401c681404184be069c013829f027e108c1a184b1032e0104330831f1c8e17b42f3858f046208bc5ca81d301590106258846108d6314432b913315961d42013c041027e108c12f81a70686033405c80bb0e16100c039819b18e6466c7f7847d08e634044fb811918521084013815519e5009e12f827d004e333a039c041027e108c039825f034e033405b870b0806279c05d80b90686060438d8d5107560da468080cf01a604f408c8c2902f233cc13c82751a6a141c667417986ce333c4e0802d16be2c2c06f8eac81a70b7c8998a5519e62c2c212816b1851033e0c089e701760d0c38d84030172084c067829312ee04f4110821d002a34c467083610a221b342cc81ca819f0b7c8ba814a819b097c0d38343032e03340398041027e108c12f81a70e1635442e3847f06860da474c8e75171a03ec4b982df12e21a1448c40cd819e01cc020813f0846097c0d383430302279c5df8e010e16065c23e847301a638240ca82ed03d204f408c83710842340420581791a5a02840668b5e832b08ac1188e63055a35144f8417986d206044f38e0906863804239847d032e36640f4813d023210842058b8c81a70b7c8998cf31616034c75640cf80e61aa2056c2df114d01ce020825f10b2069a020cd5109620104331404b809616942d48dc68097373c2d78dc88083097c0d38181096247c4020804b089a0d0c03984a51fde27dc08c8375033611f4613865c8113249c3b94073827e108c23084b108d6097c0d3804b017601043088c69000210bc6818f9b200e248466b8d151a220a6443e404b9fbe010612f81a7008202dc0394041862e)) (q (ReplayFast.packedGroup 6 0x1e7c01381a508c218042eb85e11e521e920eec027066610cc01381a50db9061e0be90e7043624da0bed199004d04a60d2885281970794199403d83c60c743748023040d009e013817d019600f40f0813d0fda04a4455879c825300f406581e102fa354409e81dd0fe63bec0c387e703fe1f1c18a833702fe11844dc8c85081a23ac34690db0cde1c0c2c585890bfa04a41ed855309960fcc35f41ff812e0d220c3c03d03ba061a0f0c03d08ad077601e817d1aa2032c0e287c707ce1fc409e85bd0fda1f9c16a830d0a260c94361829d0fca21c43ce41879df60d6c3f9417d807a2a2a07ac54704d900f6230803c815b099c3a1403d815a00f460380cb030e05f46fe81dd115603d20eec6971041061e6a880cb030e16f40ee88ab10a507760ff879f115607743fd41878196061c1268dfd058e07841388343016e375409389d484e3032c6a881c50f321e84188832483c309c44034187830e124c6a887f50ff20cac53086c31bee381c3ff813d21e21fea0c3c4b70e1a19d453089bd0fe902b601e80ad0d3605f634b8800815b354401e80ad0b7a1a6c6ad40ad830e00f46a888c302fa10d414e86c30e0629842b3837a807b301c01e80ad03c109b604b8e3883c33544065817901eb1a5c3d640ad807a283c6d5403d9aa20a6c056803d180e354406581c5067e020407a80b710e21f444038311059e38542c2881f0ad6143207ac0ad007a354406580f503c20c2c167826d21e21e9a136c32b05c20d2a0f0c55f1aa103d625886631ab902b6603813d0bd631d201ec0cb180e12c408f81e1007a1e5c455887f08d6307201ec3e90196301c6a8831b03c2047c25481c521561ef413680f5066e354406580ad03a2245401e43e983c2301c06583e910e2201c195845c87d3047c31883e913fe10543d043e985a60fa4530829d0d850fa619b80cb100a2a0416683e9015a260c60b82eb05f610ea22ec81708ba201a0f0cc071aa2032c714817903c110d62588a26882b0c2c36342678d663d341338f2887d3032c19f80271296250c381427186160c920e4c1e3067e21a42c781e3067e21a471681d30392427c10440cb81961ec20d3c5851169032e1f48d5104e2083c12f846d09d618fc065813d0ca213dc20a84a50a22404c3a18dff034e12dc228846f01ba0fd43368139086911be3e88821062213220d3c46f092e069c4718d3b21ce200221ac211122a2d7407e44158c7e455469940cb9aa2032c20a8511096e114480987431bfe10d43b244eb88da09c410784eb117a152c2888d51027a11842b3c4b7150a157e87888068a9714444a588bd10091446691870289d709c410790130e9619d4530875888db0314467846d043611841f3881f0b1a34da236d0130e921b044a587ce882b1d9420a875c84e309c43cd827106661e7434b827106661e74138846d117a1e82236c27110a618fc3d6445d861634ba22cc6930e9241e221ac313099107860f087a4886706943ce443185ba0d62201c055028d037619e80dc86f71e843fa845d10090de61759190859b0454402421b87ce086a130c5752021086e09e87c083cb354441e8088838b025c2ba83211c2d05e605b8e74827b04f40bc81c5004e38a43ce41c59aa206940e28497011f354425887a90f3a023c19941c58962067c2de87a882f3354409e820f0806022405b821308b2167c21185c712ca39d407d817908e611fc0938a550fca1d140e286070d6e38f43388291086a0b344ed8a3b09d60dec75f862e827b1c6409e419f834a1eb209ec13d0a2235440cf863f1c5237f42af87ac833f04f42888d5102fa07942b5819e83c3252c24981e083cb354405b8343010237f42f587f50a1a2014540894b03c31784376912e827b144412f84591aa204f431f87e305a617fc5378335142604848c587450e8e177c2368e3d0d4e10c4219865107ae0f543ea81e11292086c55d8714827b144409e819f8bd6203209ec13d02fb38a42f587a0827b097c6a88dfd0f6205f40cf813d0bd61fd20bec3350dbe124c237833508b235441698e6d0bd629bc09088050e861d1429786650d1638f4130843102fa0de40338e68833f17ac3e5413d868212a42b5809712d2281c50c83cd05f60794242813d033e18ac08f45119aa20694288854b0b7a1eb4521855f816e39d4400454b835a35448a880b7148639d43fa45119aa214442de87c28a2306b440681ad1aa215ac8a887db05a639b452185e108ca1fd440282e90cfe39fc09b819b08fe2652286ca0506d202545c68e3e811f023c283c097177913de0598fdf00aa03ea259c58d0b0a210a253c5b31a4912562ff9168890f15b454444038ade28042018097202911962eb85e10c96129c402444d894a380a210c99f1d9d103e19f8fbe8817126c20744038ca242b21fcc0930df10fde0c18a408667097c19943e18c6219121eec2ab0c110f262398aac877b060c524428985e20a221bac1c70f910d9e78c8d4f01f90d861768ddc86ab0d540fa8b6486ab173c6ac43319bf60642164c4f70be50b067b882c2846308c40e98b94856f20ec41c429d9bf637dc2f242998a4e3e4a13cc127038f0b2412689d4832b07743af4179924e1f9208cd0e70f79033e4f28764819b1ec411b87ae8113009c259808f01123a2c01340899aa2097c199808f004e12c43d488ab016e046473a86110112) (ReplayFast.packedGroup 6 0x1e0c8d0839e88d708447e8446588ee3f8a230c4771fa911761db83b116f11166405837b103d0e8e1d1907887b70cac83c87451c7a433c22985ff0dd60554858437b87b60dec3d544558fe2045440c43db835a0f6c4e3881887b711542ff83db1cde049c3ff834108af273c167443b865625f221ac4a312b510ce2628f09097d10c62a4843086670fcc1cd423986660fa411c87ae882b438c1f9c03501f90cce2cf8913015e02cc8d4833d07d212b40c0831906a20b1419981af097e0a8c2288415012e03f41f98ec900da0e44245813702060f2c18382dd0402451c2eb8335142645a4858441583020cf418c91a9122602cc1a881af0546285425684bf2206271c05783a907e642244b681371c160b7400b877f026a0a3a1f9c0fd1d920e44705892f0efd0cce88184c10b3e031448980af23520fa425084bb07e63b2409c81370c220f8c2c3833311190fce88184bb094211e419e831906a2271c48980b3235213040c080fd2112024c4b68109027204dc18390e305ba34e40fc918d1ef90fa64e384c107d210541f9906307c622da20ac41508650fce3ec83f321ce1f7a219c4a109820fcc0d788ba882b0fa426083f320c62a4c3ef43e987d2262c26087e287e70fcc26087dc881b0e4407e43e989820fa44e387dc87d30fcc1f4859f09bd0fce256840d07e6066a206c4c1068216146e987d887e7049c1f7c5ff219e1bd470e43e989821f7a1f3c5ff08b618b21efc5db093619221edcdf121350f1e096909107471bd4867437b8652116488e432788d21312180c99508fe17d217ec4cd1dcd0bbe48882ef13462b82177c16b1d5630020e5c1cb064e05dc0b78acc83972b94643816d1805071e73281ca83771f342a7881482631f4c2a88812813304b4097884c802b060c1778181067602640648d69016a158c00a800306a200c401a811b028e04c46fa82d7121211ec877413181ae26442d8802682373aa44c188f102a626b204cc2ef06760d4406b85470602060c177833b05fa03fc8ce820901321814810813111ce016c02e805f02361b3c0dd827b2042035c2a3837b07460f1c2e2865b038d0f1e75488650f810e8e24184891d660e3c2c784470c2227ca1bdc0d70a8e123423d83c68237467404c80d70a8e0c0417782090306122410990812066070c08d872309b6242406b8989133a23b42d78a6685fb38d48c486a0838f0604263830b05fa071a1bac00302620c0417780d70a8e082433e435b85fe005c143434b8c222c7a1a4cb1b19d90cce22d8890862b30d418a8b0302ce2b5a18ac16b02e23082011c31d060e450c011809306290c962d885ab0b66376218ac2eb151d0766318831f12ee0d0425681810946135c269853f0a8618348c18f99091e3e742008a6d001e0762099d0a5101620644c587ab103e0cdc09685ff219e1bdc71e86d10d2a1d143ff813307b2194a013c0270ee10c4601383ee861b009c40e430b804e20ca173c02711290b3e01387be858f0b84437890914b2305a14dc39f04e20e6a069c0d319e509ce3c5827284f3202c0d187aa84e7246c62d427188d240d2136cb0b02a630a2133cb0b0e66346a12cc07501e24422126c80d03461eb210dc5470ad2035c0e440078012001c1fc80c6841f1a4471e919e83ff119c86641e589de3ee20f0c6330c6a13620eec2e91aa9071e01387fc838b009c41241ad804e208a0d5c9a703e607d45b0417f99ce2be40b08c62820300740804179893a05fc1d190130e861d1c3a486bb0ce61a4c0bc41a780be401a0d2c1f711ee00020cfc4a1111d05f601387ee82f33ba42c680ab07bd04f6194893281bb037442285db108d03762ee8bc2819f033c5f286cb1b26188c6f240cf8bae1bec3658dcd0c523652065c49b049d02fe0138860817b009c44240b7816e22642ee8872816f176c2f08874815b23a4481408f8bfe0cdc8584089817a1002013c027035a009c06e80ad011e032c05b8089086622ac3f6813d08ad02266a88507011102de04780cb02fa02dc4558d51017e04f473a8916817f02dc4b2833b0c6e12c432e80bf1bd60bb445c822b0a4a3a02065c08f0676009c25882e70302032c3da808903c63f0c837898704b23542065c02705ce097c065408f892e009c0d280cf02f2083c0474179833e1c640bc87df21ce09cc3ec419f804e35240bcc727218d033e01383330f6a0b9c065c027035618dc06790e702f102b606e802709623a2c3d480cb0fce02b43ed88ab0e32201a056c0dd0c6e009c25887a91d16032c3f38aa31aa2067c09e880721ce1fd4163824d0d6a20140569012833f037401384b10f523a2c06587e7092e202c7fb88a282f31c643de40cf819e1d5206ec02703560372094c58d034d03760138129038a1d94406813d033e208406590e701ba05e43f941c5825218fc094802709621d646a8813d08c21ea42b588070196439c25787e70fea18040e38465024e0ba40cd41878c2e1ca43958df70d6642a4327412982522a520bcc279100104a663a8643030e190c6a881c501120c6c76d82dd025205e46a841298252009a0c3c18703ba083c10d81e10ffe079440f41e1830e077410d80c5041e0ccc0f087d90fbe079613c80dc83c3228c3a1858703c207943fd861122d21f4455b8d3a83cb0374093823906e9078675c8d5083bb061c1998d51004e10cc0ee898d034a))) (q (q (ReplayFast.packedGroup 6 0xce431e424f862e30aa0ddc24f0fe1008e528802280ff01fc18340bf817e02f20ccc4af016606620bec34112ee066c09b8a38819f012419d90c1066205f42c0825d0cb603f426080f500da03e416e811f1ad20d4417582ed037614340878149095606dc1168d451c4a3884067417d84ba0cc432d833b218203d40be81bb8afa119c0dd437392521eba0bec31704ba0cec86083310cb603f402484c101ea03e40be80b1016a01b41b984ab0afa06ea1b9c50d0afa12fc23c914304420dcc20c8447037706ec3e044199cbe05242228b831d0a1ac48a34373871a15f41b8c3250f8109767e181e30662196c19d90c101ea3a4c16e825d177a18d41b9877e84bb0cec07a81e30662196c7498fc30092430416e8a1107f22ef408e8d69012e239c5278ee11f72046c4c3404988323f0c0f183190676430407a849f08d217d4286848109060c1c024841d04ba06f2024c36f06e21bf4024841e883311a420c81e9089a03ec07e80b51e3e438c1b883690145113678f80f509820cec20c82ed06a207a40a482dd1fde3b2220ccf1f08320cec26080f5029211bc7f7844c88df11bc07e80f901623b22237cf1f01ea13040a4846f067610648c78ec501e211a4210446f81ea3c7c260846f02923fbc13f446f84fe3c7c07a84c10292106419d844da0fe0bac5c24419893e0cc432d833b218203d420c8081089a00ac55c8013022e041c1808e5b08de11a420d446f85fa3bfc1d2444d88d21132231c5b1013d113620c80fb016a03f448a8107022e0cec24f83310cb643041808f011cb6106a20cc44d06764304198865b093e03d407c8f1f01fa04fc308802b1ad2045c083846905ba118c20c8393019d118e20d9045072d113619d80f50062463c05180b11d890f9e4c787ae87bb0f740ac815318350f76633816518090ebe237884911a10cc607a830d867610c20ddc59f0c2212543d7809f0aa206ea184cc0d02b22b6a15ec15915ad0abe26891ba81eb0b3c07a8e9b06621f02152c24b1e9d02b641a8897015a2282127c5dd0bc2238207ac2cf01ea0cec157824f063212d471686691d42388c00a83dc849f1ebc16783e709820c3412784a1054a196c26290a505790a9607a82a5055e0b1416783310982314419d84a3002a153411682ed06120d5a127c3e7061a177416282cf0662130407a85fb18a20ebc409849d049e114418484c4875f0f9c18685dd058a0b3c07a85fb0cb61314228824f093a1ee2198c331061b0cec18682ce8663167c167833b218203d41d784a108c60abc15284a3002a153444f8331089a146c17e8324889b167c226433186760b3c07a83e70bba0ebc23182af0b3e128415284a3002a153444f82c50bf631442558f1f211e11443d7872d0661153619d85211d42388c71290a503c20d3c4e244a3845638bc117446386760b3c1a882ed1f86167c86080f503fe3a8411681d3089b1834268892d0a6e0c920ffc1ff059d0ebe2cf80f506760ebc18c81e31f86173c1578a51045a113471183dc875f03d42fd83e71c3a0c4c3a18dff12c60ebc42f444d867608b45e28fac87cf31443d940f5859e03d419d830da1821f0a185c4a3059d05f60c28015155103d60be82c518a20b3c260830d0cb60c2418580f5211a1e5a07ac7431bfe0cc43d787b30bba442c8278ea701ea203a198c3af1ca61faa185cc510f660b3c78f817d058a130418543098fe21eac1988f1f0612207a198c7f10bba18dc08f85811032115422f873b188a207c25d81ae861b0b3c260817d058a31443d986370bba0c2c231811f0b02242462d430b8f2e1ef4184c12d07cd0af63cb85dd08a20b1419b90b10bfe1ef20becc51067e153420781d106b23b6c7e182eb06120bb418d82bd1172377409380a70f5e1754198817d061606442ee868f0d2637fc3a48e33209e18ec848881105ce151c186813b08990cc632d85d90662153c3ce4331875e1cd419887968bb31fc43d581910d1e1a4c6ff8749209e424440c8f1f103d17560e2865b104e20dc2a7d0af211915362a6835884b7175412d81468a9b0cfc6288edb05d60c6c15d81d3044e1534167865b094203ec7128e231a8a071c2f98391019d153676d831906360c242c182cf0cb61764098c1310a9a218c449454d8a9e153442f45d98982176440988a110da20d22ecc4c10f2e42fc3a18dff0f86258c3dc45cf867e41f22e3c3b30d0e16be7e983108b3b14ec882859c8b53147486c45a582ca0564608458b95be054457942cd859a1f9a2c4c16f19c909ce2c0811f04e5161e3c58c5a8aeb160408f891b0f1630da042c0850f5d15c60968a248adb2b8c41a4567861e1f0a2b1c585102511de13c83e303ef11dc3d1418d83ee06322afcd15160a0584637455398de34540b18cec8a9714942a1c4b3034604a2292c52502ea056c65245259b12057464645138db204147f7916a8a23107c80682488a1b11d47e6450785c21322275c82f11f2219a265c2d510ed13264378910898f29b438044b7863a3482258c28f04a20b7a197c32f1b0112a6213842919590b1e08f82c6892f31b424b8b02894b104c8c6449782a63082249cc6f02a6308a244c495000111fe23f83b707622db223fcd7307662dc223bc1a3100511be424812b10ad0a1e16f82868843267c210417782ee31a2210c42108de054c0b68c6888df2bfc0ab8ae088db) (ReplayFast.packedGroup 6 0x574578458b8eca1ebc3ad8e3b0ea5048e09186d9074115ce71487bc879b24048c4878c83db07b45e083cc8ac3175c05b83170da2052c73b8b3e8abf06843d1440d881a4042229c1dd1cb1109624c87c2883b109420e42e388a60b8a1a2c34522690bae16b82ea8a9716942c541d983b20b3a295c1330abd009e00e802687470cac1d1451d81e23be20f2c5b503c9144678a82ce8a1f0c2c8b344f1a0f60b3a274c50f059d0d6e178835a847308e439b4435886a0b3a1f4c3e90e6d12ae68b82ce89530c2c8c1449381ea164223ec1e113d111a64b583bb02390ade41d82b7108110f6120823d10b910962548ca1085e37320d2c1a50d01107664b8db1085636e2205cd0d091d0b8e46e840b0bb6126c17186ef20e1104e77881ae882314ac03284ab07010fde4a7814c86f73bac20e87588643015452d8e27028d0bbe6b4822e8247048c30b82ee81e70efc1d4807d01e509860c685a5167906362498b04826704cc0b9815d15d904ce65281591655021e844821101f1001e003830b059e0c84099898b0cb2020c720851321824294335847d05e60bd419c8207029201ac8448087021d04ce099817d859e0c2c77684bf09560632099c32104c20b3c3189067000e04cc036806b072a29441bd83f70b66031423b84ad08261044265817d10dd104e170817d05bd10462d58d9087ef106423b437b84fa03140f18e2b0b6633a4145c4cb1c1221ba13ec5b30ae504ce167906705160dec13e830b059e0d1c32c8513218204cc1f0c33905b90dee1679067061612fc26284ab06f50ef68448bc886f7196422c4261800e0b3c4a9839104c10c9e03e80f885170b3c83382870cb2181c1674287864e0b3a13ec46708b1072e5cd90dc831b0b3c26286590f2e1ef452c8e288247072c526815702c22b4a003c007061606341d084f1059e419c091851d0a6d048e0c68399000f001c07d40b18a56182a003ccf1000e048c05a80b1059e097420c801307ee09f416d854b08ce052213ec123016a02c400983f7000e0dec52882cf064209740f18419031a09841858631228627b411483e1077a052416f828704fa0a2a1f0c12307ee080c05881e30832063413082cf20ce0c8426784d30ac20924104896f09d2052429b843c800f0dec1018123016a294405881e30832063413082cf06160c84318811f000e27b4009842522fa123c1d4853d049213a4104437b824602d4167825d083212ac07e908907ee0c8e52c8072840711a41674123859e11a409141fd896604b44604123831a0984167830b064218c410183bb06460f84091864b0c8e151c2b084b901ae0ea407e848f03fa27e42e981af0801048e185818d04060c8c1f080c700be0e6c278893d03620b3c83383bb12d60984860837b024617dc2e485cd058617ba1bdc39b08ce11dc7ee800114da0dec1b6823d0f890c8e19183e1811a03f2191c3230406063413082cf20ce0c2c063805f07c2144c19c8659068e0e6c29790a5058a0b74099812107c622321f0c2cf031a098423387b907c618621ddc011001e031a101c18d04c20b3c18583210c6206044c584ad015e02cc07e84c32112024c1dd841108260bcc0c985110c96080c1f08107051e17be16d854b91862442288c30b064218c4320820909fe13a424785cb020e17dc13ec27d09962442274c4850752043c14283d08827060416789f90212273a208c2f518e2382a0c6c18d0822104c288418d831a144c27480fa8a270b3c32c835889d313a4288c0fd06160c8404b894489d30b3c1858eed0a22001c2888f99059e063427485ef06163bb483383210c6203f42a380d7011a25cc0fe814d2302253c2899143228a35a426580c50a9605fa288c2cf031a0c2c7769067064240cc1a280fd012e3c7c0a6886f12ba11dc0bf434581260d120c6c18d01f90d16739896a831b0c2c3168e13064225140498411059e020c07d850d0a2206346b483f7022e0b6a0c6c0fb0c5a0c842088e1301260c2c167850d0a22253c32581af03fa0234776854701ae020c063805f059e419c0628111058a1bf44fc8345055629642af812911820634259441186160c84325854701ae191c70982cf097203f4046894508220f82316c30b064218b42099083128a03f2316c30b064203f404b89450bde0b84315c2cf0cb21312314c5850ad9187622d88d88c330b3c833845886f70db41bd89308c2f05540b1815f15a9180e12388130c0618262d98d1c8c0716b430146079e3e1162301ccf90c0316c445645fd99ca0f5c5d6443d887a0e6a2f9c5ab0b66364210dc1e30ad2086c05c87948bdb30dc6778165163917ae32d83308bd316e4803839e8bcb160448480b7186d178625682ce8bbf1c2416745d9a00e2af41c045d58bfe15422e7c7af0b9e2d8c0f98b7e8b9f07c40fa8d4c8aa303bc00041ab83561eba2a7c7790f0207343ba454d80c6401a260c5ff08b642c20c3c2d308b617fc0c344af8ade1712251cc5b18ba1864625443b88ea43e2042c755010a1fa20edc12d025621ea040c5ff05aa10ea030c2ad00c202040ed441d83461d320dbc5b31bbd0206040841d1e923d5a040c41d055a02040db846f89560b3a040c2ad00c2042c0a2841d07ea3a0426689591f2e3d245508fe121e6015c0408376889b117c3c8441d9f363d241cf82ad14b625640a4902b0833130416742eb84a2)) (q (ReplayFast.packedGroup 6 0x158238ccb2502ca341a389c713184230240ae820318851c4e101871302d20544651471398da055c689470f98ba054465e470d861e2082385c1491fde0b6a097c12f0ff51c2632d84c4886f06944604321886e042c190412586160492383c24d0bb60e9a382c00b0022001c051412f825e04ac3d34703825e04b43cf47018016278a21cc48f0872042c37ec3210422100a356c341026e1ab20dbc755036e1d92194c7690f0a1e243c3832908e11bee0b2815115dd0c9e1df832721a90d161a283bc8d3b19641a78ab10af912fe68884271a09111623784bf0a1a0e5c34e8b83088918e65a5867a8937126c31c46ab88de1aaa37cc3111fa624921f3c20b07cd16562798412897b04d42ca830b09791bde5cd8f56887f013421f408b8766022a329c46f08650d861b08eda8b1b16343cd431f800e0c7c79f45cf8416173a167c653059d193e32782ce8493092416746f59c920b3a2b5c56b059d19ee33d82ce8de740041674217842e0b3a208c411059d17ae2f582ce86430c8416746f19fea0b3a377ce11059d10ee21d82ce84bb097416740cf819e0b3a024c049059d1bb64c582ce84e309c416746eba14a0b3a180c301059d11ae23582ce8dd33f5c167441388260b3a373c9cb059d119623282ce8a1b1434167446188c20b3a36fc9c7059d10ce21982ce85370a6c16744e389c60b3a0cfc19f059d1b7672082ce8db3280c16744b5896a0b3a26fc4df059d1b5e84782ce835f06bc167423384660b3a36ac997059d06f60de82ce8c9b193416746cf92da0b3a172c2e5059d1b2e4bc82ce8d8f251c16746c592ea0b3a360d08b059d1afe8d482ce8107020c16746bb92260b3a35cc8ef059d1ade48582ce8d67383416746b19e260b3a354cfd1059d1a9e74d82ce8d433c7c167469d9de20b3a0cec19d059d1a6e77682ce8beb17d416746979c960b3a25cc4b9059d119e23382ce893f127c16746558caa0b3a32dc65b059d196632c82ce898b131416744c389860b3a25fc4bf059d12f625e82ce897712ec16744a189420b3a203c407000e237a079c53d01e51a561c58693834e03ea1fec5b318d5050e167814307f91a467c98f9b045d165e20c8596848309043d7468d859e128428c86af1bde165a345c8bf045d071e16784a10a32071a344c2cf01fa0e541c98fd68d0f0b3c24f8a528d071a0c1674685993a0f5c5d246818ba21d3a33ec2d7123519d61678031129e040c1908f1f0149180e1e586028ac33b5c0b48165165112b6167833d095a2a648d4890b0ac2313a31ac6350c623d520b9cca102e631aa339cce718c610a4672467180b2401a141c7bd02921844141466f92820b3a336cf9b073519ae18b828e8a7f14fc116466981fa025c4e1466793322a7c52543b787620edc5bd466581fa26bc33243f3805e0fca332c5c30cce0e6a331c605040d1986097812d109e0b8c425431388b631a20c3c82d106e0c4c2ee81868cbb116c3de417782ee05cc4cd417780ce05fc0af81768caf13e45ea43fd87fa19ea329c7212351169e2d385050ca30c4437385308c9f0e542624493892628ca325ce050b7623ea2b5c65509e215ac2328ff5071e17122d4c1a70b523e4a324c0fb135e185a323c0fd135e0e822c8c39322b22f522a9c28d157e0532292c5910001102e292855280ff01fc2054645862a2c644a781591915190e8118d928c7f2c4c0b28c308c7b0e6c534839e8c772fa45db815d174118de6838c9902ba36ca317c8791b4518b6022910e8c470b4c3f3424992260674124865e8c4311540dd8c4e8c3303c45ef46178b86069c1cd460b87b20f545d84607900e068c3d344b189620b822fbc3b71b59162660d85891a0517be64d8ca5084e32e22d2ce831f360aea0e6c7a5105e20c40e688368aab1ebc2aa880280ff01fc2474497859a047c4628c36890f0e847c4814c88eb269452a80a287b71edc3e187bb0f7a202424d83da88e72cec0ac81651972315c7de8e76857b125c15e816502a22baa15ec2bd18110fde590816519f50e9e3d281a310090b9e07883f68487059c0b48151190d08fe23984751dde111210dc3bb1dbd07161d38ea2836f177473641ad9daa03ea08cc5b1036d03be19d81e306323bd47d28015226a385c103898120e503861ea83d717b902fe07685b1004d02f63db823f0f5e090c11d818101de02f470480bf0f8102f61678243017a06a43e090670f861c3c3d940bf86820bc4319821a817b1edc0708119017a169483387c2817b046411d80bf05ce02f40e281e30486121c0d6411981de17bc08c45e5823e17922f7c7b7061e06a4040421b84361dfa11dc23b0f6d06a60d487b683930c744ab81c881df132c16f85ef01da03bc2658af88bdf036c07785ef01de44522f7c6051759174e44085db11110d261a4882e815b02b43f845d181c21eda2e6c00112fe188c3108d108ab3440418c82f5161110d62ac84348b4b090c3e0409b83d2078c04d40e98ba21832071c0ef16b5037e0718aff01be2d4a071c0e901c62b121a4c2430f550cbe769837c843301d47718a210181085e06180c100b646a2107cb1b06922c140af8c6e83230f641ea820f0321085610b8219042a31fa10bcb9d042e2e8a141c283065e35e42178d8c865f10a419743f984a20c748ce81e307f2405419f8201040d16462c88ca702b22cb22c8c00102e6) (ReplayFast.packedGroup 6 0x3ec03a805b129e08444f6806302160f0c05184a51ef907e60a4825118a224041018377014a018c0fc84b9035a09fc0c1810b078507e62e2811908b1018e17884c88047080c07e8901004613cc14d4023802e0524128890100c63b34781801109e6028c00381f900460aa48ab913f070113ce04b81c0899322c414744b58cb61b9c2e2864901f912b6170886f0bc9125e1ec8bd8886b2d3467485c719c50fa605b8909172e0f5c61f43e58c46125a135c26b023d0ede1059015123d0ebe32d85c286af10d437a4261861606ba10ac2150eb60fac409421587c60f943b1412f9d7a09ba095c703025d026604c88d30256216a106c3b7013d08261a086ad0335079e19e81488287127c08b8a0a811f005418c80fb01f200a4046808f002e13d482c81f90c9e31441c6865b1ee235141ca806b21fa1434341914302920d340a1840a811f005407d80f9012e0e4c046802904ba001c18c820d03ce193c32d8261072a01ac764820920520bec04781110cea085482281bd023d085607d838d0a1a19ec1c98c511fde29ac0a18357075e08543ef43af875e277c0ae893e86af19842f741438b561f02047c3950a1a0e4c379808f1ece19aa047c3950726143437982c5071a411416e8143052202dc1ab88c10966116c047435797f637046d78d6b0b36379a130c4ef0cb60fda0f3c3190d4e0d4447d84ef07ed01f657681651815005603e8075002a031c02f803f018603c449e81b112d6079c628835704c2403c384865b08ce080c234861107d112360a88ad884c30d5c00a80c300fa25ac03a81b1127a03c4063803f00be079c628809707761dfc13087090cb60f841018faf08d2119c1f4c54b091109866288d450a6e29ac13084d1099e13cc1d483e907310d5e00a80c300fa25ac03a81b1127a03c4063803f00be079c62880970776135426684d30a3614641d483570efe0f8413083e917a211d624a852487d3080c25c84bb08ce3ef408d8a7284c30f8462884c5050e1b9c1c78fbd057a09842b181fd0b460ec429c8c9287c3196c2e04357812e14cc20341e7812e0c6448f81e707d22c2420386a70cb60f841ab43e983ce146c18c820d01920bec17a8d39058612d404986f707d211d42318ec31aca0c5459d44758b6214e21f4c495013d079e04b81e705ea34e425a853701263db20f3c1e7000e0c64584854709de035c2bb84d90d4e2f1416e41e78632079c584855d201d083628c89fc802b01f418c825d067600540f18fa5041a3fe4840420d83c60cec7b28ff9130d01f618c807d04ba078c89a8207177a247a03ec31901863a8c5d580fd00fa01ec10683e907ee0e5438443f7880e14da1f4c393033d0d9e2de86e501410d2e2f086bf03360d0416f84cb06950b4e2aa880c84b717842614241848211620f6c53d0afd025621786068127024c2d8802707220e541c58203012a171432a865b0b020b8443780b7019235d46c98d7f0b8e0f5c30c8b72812b1fc4169820308ce009c22c86b7037616041c8806b0126025416e81ed1026047c22a83b1187507b607a833909420f2c80886f11bde2e3448a86c703da123424582571a7902560648d75047a0ec46a0881320220d9a013c0270f8216c40494027840603242cf8095004e0e0c1c785c50caa196c12d43158036185434c916c84b7160481982e110de02dc6bf86431a81009e07d80fd012a167c049846704060324013825b0d4e21bc67181590c7e320c018895c84b703f417082dd0d6e196c19c8465096a1bc43b789090b0202dc61d40958b3e024c10180c901fa025435b865b0b0217142329059071e1564378876f016e2c8c1d886f91c3e2b4211ec3b10df10256101811f05c203f40498203047a00d404a886f15f22b4c31f83b11c3d08f617084c905c203f407d80750406016c009825b0b0202dc11e425b8ad61c1211ecb070bda059c56d401981920e2400c40938c4211d407e809304b608f42cb84750cbe2ce462981651a59096e11e847504b508f623a823d0cb611942e280fb071e156403a86f1014508f623a83148127080c2cb858108ea00cc049823d062b0b8418a423d88ce080c064865b0b82171407d82bd034e240400284ac8127024c23a8467040608f41fb8644847b080c2cb858108ea119c1668c4f0376231411e83e90c8b240415e46218406047a166c2cd048211522cbc6b708ea0b84437856181fa03ec3228cea88eb03241c58395072211d435b800705c221bc6a78d7b1ae6363c69f85b307ae1be45ed80f108fd11d61018395072215841c58581016e11d22b0c0f10b0202dc0648ddb1b522e2c2d985c688eb36f41eb8bf484b71adc101858101fa096c05b8d2902ca05646278cb300623bf21fbc6b70b021b3c11c862084b71adc2c08b35037616cc2d58b311a8a2cca002c0190e320fdc2b081111672119c101890d000a12e425d80fb057a0c5402d82a307aa2ccc28c85b911aa3d1c2478f9d1d96135c2cb825a87ef006438c856107562c341c78b21124a1be4366859f0b561664599868d01f6084c11384171621006638c8475075600641fb866908e90fde33c8e4502ca15841c783f7124a332200cc047003201a223ac719008e0064034856108ce059408886770b3203f407d82bd062a27647a483d519b6349c20b88d51e96084c1498ed50bc2064c4fa84bb08ea440c16f45618222)))) (q (q (q (ReplayFast.packedGroup 6 0x7cc122871f0365013602681f12349039643780d081c3196c3e040d58cb60a1a068c0e1092e35f2060c53d18a21842048c45d0c5d013e2218f6e8007131406a8391000603c402783d717c5013e06a8395009e000c07886750182032404883d7173216cc01281a681230e5410180d5009e000c078867508ce030427083b107ae2e645fc802512e6024414840c187ae2fca001c06b0006013c06a83910406119c1ca806d08ca1bf434b80c101a236943698b8681a30424232869701a21b4c53187b90f761ef41da83f10bfe0f4a068c0f912ba2df45af8b4309c200940b38b7501222da410081930501024604887170772352a027c0d507220e5401c804f01ca03c4080850901d62df427083d5172203445b58949060a1c52075c10108ca1a5c06082d11a0205440ad80f71aee03ac4658d468203119434b80c11b4a34945c3815102b6312c6cb80eb04c6357a060c0c90b8a04644098101076603046d2410196fa0ec45c740f7987a312c1688b4281d713ec82040e5807203541c8839501d603941eb8bf317ae2ffc5f185090b661384097853081cb0f5c5f98bd717c616cc1ea84e101ca2ff2075c39508ce035401c80f700d63ed407540f787ae2f840ad8bbe81d71aa401c80eb085e0f5c5ff40eb81d6207c2538607066207f4062826481d7170c39c85eb0c0e03da06ac38b0722080c233839500d629ec53e8d9f1b760b442d98b8101e2343c5f38bcf1ace035401c86a902a2056c0c48c411b063ed46e280eb0b86199c39c82a7043e09aa075c5ff10b503561c583951b760e446cf82d1170203c45f38bcf1ace343c2d9846700da19d419086fd1cc631046e281671b060a84333853881830f2c40985c70bed014e01c854b04d900e60298c9500721312029c0d515e603040298389193e0f5465d80bf1ff232da029c0d500a605fc060835d07321b044908ff9174e0f6465d40d580a603041ae8395071a1b0464f8ff904e1014e07580c102020354029839508760e3433d8ca906ba3dd47db8c110de62d2420483b30c3903565d3838d07ae327a060c2e301aa0302171ccaf05a22d2206ac5b3195d030606a830f05c603541878caf09c20d741d583110dc639141b18025182203045d383d7193e0e2c26240c1805203c402980751f961934060430f995e2bcc075801d0756069e2d78ea481ab32bc1ae830f075605fc1958af30736007406a8ba7034e32ec282916e86570c3c0bf8caf06ba0cac654871d0c3e32f2195c38b193e0f5c3028ba6861f03ac171c4c50716327c1eb8259174d0b462d983c28203131407580c907160e5464f8caf07ae16cc5d385c701e22d22075caf301d602fc65b84c508ce0b8c579835d195e0e6c08082d085c70e2464f83d51976085626481e481d72bcc0758af3003a0d743ad83b1196e131423382150b3e0b8c657839b09c23e6c640850b1f0d0b8e1c485b5193e09c61ea8cba81d703ac6394039872231cc1c78caf0706327c1018af301d6152c0b88039192209c425083d709862e9c2f082e30c7a03f475d811c85c732dc2d690230e7e31e2138c27106ee31e427c90230b5a32da168cf9b1901089e113893c82ab0c3c0aa87a6810313c404041558bfe10b417181551419020638487a10f5a1c2404087a514b20cac238408185a20c3c3848369010215621b4c2d5093e0cac28681af0c0e427426081210e86175c2978dff083e106c08b83690f46222c4f587af0a8e0c742ad80fd00d629da2adc08d21123b2407d805f073d0b463ce82d10bba0cac26085598d421e9a104c5e1041113ce231809909e515567028e2c8aa71bf423544fd89fa13d20bdc20302f514f6049832518a214e404c81490d0907160e2869686d714cc29a836a8a4b16ac2d98caa846308bc19f82308a33005c8198a11121d145613c809918c513f6303832b1c1e208227ac807078e1e8225ac1e31c5a08bc174866281971e3c40685db0bfe032a1b5c4a109b237bc2ad853685030aa40a441e78552079c16f41cf8b520e7a00dc11f016e242456d8c25185a30bc022817102b203b400d85e5181a0a0462c851520ba073a184c0b70df60c220b2c36b02c9113614384b4888f3a84000442ba06a154a211c37b00e5090e26b912684331614761417f89421baa072c5090a621c542cc84171e96084c1498fae81b3146429284fd02ee05fc06c8f1701ca108c21540e58a1a1ef410a846f088e167c1c3838d080a445421a40d982ee05fc0ae8243180600ac28c844d01b2039422d8b9f168a1ef40298218889b14340ae82431806146429284fd02ee113422d87bd08de111c27a840507662d1228cc52509fa05dc0bf80c900d6143432e846f035e111c1c6847908f60dfc1c38519048605746018c831912047c2d985c7168a03c46f68b9f20a62f3c63d451981923c5c6718ce9023e16cc21a80f11bda2eb48298bcf19a110ae631867308560e341c385188a4b1a8432e45198e3a000227ec1ff0cb913d60bf838719060574671417fa2c605fa1a9c6d704290bd617a835289e72bc404f831518ed13260038f771a8a16e428c8357012613c225bd18f1e463d7c0a244a588ee06921e1c0e70b8d0dae0ac815115b905965788165181d018e23381f9071e018a0fcc203135d018e031803503f213f41b583c3129e03ea1e1c149096e0a6e051918f1cf1018e01a81810bc2) (ReplayFast.packedGroup 6 0x2c367833d0d76001418586df0976152488180930b0215f403f80b712120f5461f40638006032403183d51ace18b459340638006370c6b680631679002e002800b08ce0c2c36f83da8113184424a8159191d021e24a834a80ff000c23383830712185a005c07f0016021c16f81770996036458b40878bc2002c219859f0d52115c03f84c5000a1b7c064806d01e2132c16f80d916de021c1e085bb1ae2171c6c2408796de077487d8d868017002c03fc67f0412439c03684148017001418586df001604e40cc82df099601e40368e4f0422021c359819d05e63e042f2407981f60b9c07e400b8dbe295430880a505be122424a86110996002c0b48d8c8017184403f40058d36096c36f85e103020014049811f064e002c04481a70312001c35f8239026a31f47658455037626a4247400b800a1b7c12d81af0016082430880790cb6195416d88c30b02125405b8d9c80f31a6c0d7800b0412001404986110dbe047c12d813500f2001c32c82db11860b3403fc495187101e630886df023e197c11c8455037614e462c400584b617840c080050022002c129807901fa028c003831d00fe02bc32f833d1a861b3c7058a1508823de484c877e815f01fc002800b002201e407e80a3063a082412d865b015e053c16f8a37016502be2f081810efe123c08580b280ff0014005801100f203f4051831d01f6082412981af0dbe17840c08485091603cc1d488d518e201fc6f984cf09a62acc19e819301ee3e4c265820f0ac20f5458a80bf1add01e6002800b0412004434d81af072a0e4405783270752150430980790b7e0c940788539041a204a057c00b0d3617840c080b3087202bc17c80f10d6502ce005820904a61b7c2f0818108ae1afc17482f905be123c8be83ff063e2822057c69b0016094c2f08181020610e41788303002e0a3c103863506e500160d7800500da154a002c0cd04b602bc32a81af0296069c36f85e10302032407d80fd016608448448ded0066176419985330a6a078424784010b960012066c25b015e19540d7814b034e1b7c06684570d5211ac17982e9068202cc463870109ae133c16f89ee819b06bc0668a5514b6084407d40cd84b602bc32a81af0296069c36f80c90cfe08242ec800900da1c041d480fd0666135c2678ded006617c4002c0cd05a600142e98c4e819b106406640af835e052c12d865f035e052c0d381ad0d36106436f8007018a01e40578211118e3b240ec80fd14aa37b415e85b108b106b60d7814b04b61b7c2f081810cbe18c4254848f0bce10020d3c25b0112001c0c4865e82971afc62884f70295062634d825b035e16dc03c80af0166248a044c3270d36096c0d786df0bc2060404486550b7616dc8828079015e3e4c1088ec9066502262be86310112123a0c2c4a1035e06b407a814882ff14340d78683047e29ac222417980da05e436f80a482f3040c0368a910bf2029462882510cbe001c6fc41758d7a243c1cc415b80223a8a0a1c517065d04be09682b682331984418411785aa1eda086c4ed1c8a39c45418364820f08e43e04063808e032408340278882270a011c203135e009c23380630a02008a083d05d1e9504060fc839e81cb143407d806b083208bc7ad806102021a0c1cb80e50b7e0c94252881e82033e6c208844881cb01ac1178f5b0cae13e417082df1dca08c2068ca59011b27743d84029818216fc07c8d3901f601e4384806b090200a472a808d14b21732046c0fb00d601e406085bf01f234e424080290702135472a83870e1215a461980030caa0b840a185f1018201e43848a59178d00a607c85bf040a023407d806b1866151c06b89730e1200a41cb859101a21c2c170919b0552450a068c0d110de27b408b89d2818301e407c80fb00d6000c060800714a24224080840718fa08144d083810cae13e436f84d90d620974072827d127e05740ba85250be604241a68a1481cb039440941018182001c07d8003064a204c32f8325000e097435d80e5903e209c3f081790f55030603c80fb000603e40358029155200442a986fd06e215f420386410c5626841c084f90af6135c30684a50c0e2f1a03cc0f901f600a40018395071612e40728011011a154c03c865b0dba15f40604079840603ec072801101f2023403c8185000612e425d83950202123c20084d109aa135c083857b0126143c32f41078b7e14445324101840603ec07280111c9e03e4046838b072a000c17f863105e2005c32f85bf1e5a0a3c1f440e581f6000c25c84bb0716080c1ca80f900523b240518183020216fc1d7856912e60c9c10280e5091e0be4359811881cb001c08683ff020e17c47bc84b101c9046607d8395020216fc2a380f90052028c2b483af000e0e2c10186330be223241c88203049a1c1c1d381f70c0e127424d8a5d11ca0eb4515410181f203ec01480a3000e0e2c10180030232237c4b98c7d064e04d4080860d025e047c1f4412f8d76097407d80031d92060c25c84bb0716080c1ca806b01f200a44f68f7918a219d48be848f025e14e404c8684825f16cc29281fd152d046607d8ec907160e54192811902161aa422c80c18182024a08cc0f901f600a4051877f072a001c7648183000612e425d838b0406123c1d484d7099e134c2f8860d049214f4080c00701f6197c00140f784d209ec08740eb89ce)) (q (ReplayFast.packedGroup 6 0x344c05f8cf707e603f407d8075000a032418a8cc50a02104c011805b036205240a3833f0a31008e00c800f08420084007801915fe344c05f8cf70a0241040bb40218032003c06480210842008c0b0817718da013c1cf8c672086011c18a8c5e809f008400c802302c231b405f8c650b62003c21080fd01f601d4002805f070a031c0b9821309ba013c7cd8f9318c2140c7d3876c809f00c40ff86a10146047c81a895e8047006407e800f0042108401880fb00ea00145818ae10b6206e457c802300be031c0098105009e07fc35080a3023e09ec4af404f80be00142ec8f931caa253404c40238032003c0108ae103722be458185b101fa108407d80750a1a1314002839f15fa19ec821842915ea0f540f9852b0b723a8411380c5013222bc76c89548043006407e80fb001e13144a7807900b63b5c010816d009e0fcc011839f15fa0f542ca8b050bd23512027c019001e01e407e80fb129e3b5c010816d08c2143407b86f115f61bcc55340238032003c03c80fd01f6253c76b802102da00140278001070a187c5804021803203ec07e8075000a06c4007806100b6253c28680c9159e305405f804518320c541f98c130026140420980d90a31006600784c50046196c08b806b0032008c2ec800f0d42001404084c50cb61954010845f053a1b0c40284991035009e0308fb514e900860358019004617640d7847b071a16fc00784c50cb6041c1c38021019233dc8a98ce71a2608f43c18225043e21441704023804201ac00c8387001e11843788023071a041c40983d913be19c42918593018a137c0f5833b01ea3b12011cbb70c022eba00cc019004e01a41ec83d71a12341c2d88d070042003c2628005019235140628777072e03d4011865f0522001c4874069804e006401080f900da003c286867b02fe19d41eb8588804f00641ec83d7001e131468485b91a0a340c00280810042289432d815702c6306c2fe82770c4a342a00cc021001e00145d8801917662ec407c806d0a1a1314013867b02fe19d45d6816f1725009e5d983d517723a8400089b70c363dcc5dd4023906a008c05580ea804720d4443892b1139008600780f1014e00840838027048e0e1c011850d000a20d480f8e290bf61a0c44e4023801e029c0028022804f03c40108107001e1b5405380051026008e2df80810b063d02010c38d01e201b4035800f000a0f9c5168175202a086c36440198b420202007c0270032041c0648119001e2c041c8838b19f234141d884e506221b8c722836300422d5407883d71769003e08c84dd0032041c0138005022603ec07e80690206003c1c18023065a2bf45708aab15ee252467f87148227046426e8019020e024c0648391071604a467a823d0b8e0ec46618b51062203c43718e4506c60d7c0898c1b050a09ec68586270bf904a6001839102320064083812901e20f2c30182470caa196c1ea880305aa333470a41298a120f5c26e80c9175e0ec432841198032041c01380c9160634741c8838b19f6341c2e383d716ae03c45db40278032009c083c5b10c11009e033800f08ce01ca007c01901f603f403a80050206089c0348e890046024c1018467004e171425c86550976041c00780b51e663eb42008a6d05ee465a083c25118a2001411380a7018e08a40e68a2f0585040e07e8019000a01a401183830126119c19285bf000a009c04c8c6707aa31ba034c0fb0032024c233839b1f8e1a542ec8e55064a000429c802798a2116200cc39507120e3c00c8027006602fc69383d51a0d00ce67a83d519f9009e57e83d5160900661ca80fb01fa01d41c4838f000a0324113802700322c0c57e8afb15ee13942d883110df21b8c3708af51c8a16641b1835f02262b3c4a7904315c20a5457c4019872a03ec07e8075000a089c0138389071e119c0648019017e33d466980470b620c44370859919fe3d2c3988c6480330e5407e80fb071e0e240648018804f0e241ca80fd01f60e3c0498467019203dc013801999f6336c6838019003a01446108069129e19dc67f8c6c804f03241d88cf5008e0c546608033004e338c0af816b18ca257460c40279392410c0138c1903ce054c63240f796060ec457d40f385aa38a427e881681c30d1c0d187a502aa093206cc2f3067e4572066c2df000a132c28a8a590b6633a2059cb0b1a0202fc69640af8a4a01fe0ed8118801720d444b83c71139001600286cb00fe0d1c005865f000e07fc120400b80fe0014271800b04121b2c22884190dbe195405780b3019a0b543d780d9139a0fc46e8880081b308dc3ee40cd8bfe02ba059c00509c6025c2b7840c815f0014365865500fe138c0ff800b0412114436f849505aa20841ef881680ff00140ff800b04121b2c20c807f018a196c057888280ff001420c807f0166177c10c40b380fe00140ff800b0412106409488b3015f1b2c32a84190dbe132c2e98e6d10cd01fe00281ff00160824308807f06da132c16f8d9a80ff00140ff800b0412184436f85df047214e400080af08e5002e0368e90800b0014185841900160cf403f80c50e12196c880859d0a92024a03fc00b067a001418586df00fe02bc07e86cf0166196c1f091010a923cb405b890918a902ce083800a815f08e4070800280ff002c11c841900fe000c32d8ec280ff002c11c841901fa01fc3848ec280ff) (ReplayFast.packedGroup 6 0x747cd8023045e0a6400086910a0616cc009800f0192009c57b8b0515f6138429885a70e2a0eac2cc802104de2b82013c023003a3e6c117829900021a440078003071603c437484070caa16a488f84948047003c0138003009a16ec2778f7100020e54286806b20520e341c9804500460074002805d20163b540a481470b121bcc07c89dd04ae25cc15d82e9146e21ac4848427183901760078027000601342dd838d09de3dc41ca80450046007421b840a809b009c011804d00ba0e1c03183d519c9018e013804d00ba0e441c383d5127101760078027008a09f4011806b0006007400280c900ba03c476a8435038a018c7cd8f931caa0afc203865b0995018e013805d01e201341ea806196a234141688cf480bb01343058027004601ac00e838b1caa1732026c00f004e011413e801d0192347c0268cfd0b8e2d640788bb907ae2f3c6848f9b19b901360138023001e01146768391132501160228002804f004c00780fb01fa010c02f8afd07aa2c1435781011f8d008e01180270cb600741628005009a20d4418882b066a16cc090404d803a013409687bc809b0014009801d058a008c013865b144a18a4259818b1181009e00980031615008e007802305c2009c35780c51e6619542b284e900061992013c0230026009c00180fb00862c1402f804787aa2bf2013c007003a001432a84eb087a1162011c023098a003c01380458b6e0312013c023004e1ec4162804503ae2772022c005003a01140008047127e0b2c21383d91761011e00e8f9b0119009e002801d058a008c17082df0526009c0228043001e03c402383871f26071420384eb0102159c3b040478526009c00280c700f6007476a804301e21314007854701ae03240d281d722420aac4c08fcf008e319c66a8d09009a2d42023c3d518de10a468a404590d6220c418870d0279010e00280fb1c6e03f2013c013001e00fc03580fb15fe0064236805f15c22bdc57e84290285008e00e80050406073407984ea803b003c2a3800508ce06bc37384910616007432d8081004603e40538027066e063c3478dff09d644c43e140339d061732013c023001e07fc35084670dce00742dd86470cae01b432d859f035e11e42a380d70192009c8af876b03f60a2c7158434804f003c23386a10dce00742dd864700da008c07c8d69014e07fc32b90df00d616dc00280810cb606bc185854701ae0b1c01384b51e5a00c416f813b145e013a018d18113f608b2013c30b08f21a8401390531e5a1c42011c01d08ce003c0ff86a10dce16ec323865721be16dc32d80f1004608bc0728a4b067e02746ab4023801e119c35086e7003a16ec32380f103fe195c86f85b7000a196c3c980d0803b119c350800f000a007401180fb003211a42104023801e119c286802308ce13bc1c68f710d05008e00e800f03fe101c787827d0f810076233800f035e0c2c0ff857d04ba194a009c00f000a019c07d80fd00ea010c023801309de007423381ff035e1b9c3508421029e0c2c2dd8ded08d23ee43258e2c803b004c021806701f6003c0028921003a02d435780230b760a1c23480448047004c03380fb003a02d402189210046004c03380fb001e007405a86af0062080c021800508d20632011c005004500c6007801300ce03ec00e80b50d5e010c49080050a56008e0fe83d518cd0076009806701f6248400784ef008e010c07e8073003a008c87183c507ed008e07d800501fa01d4063803101fa07e427783bf0a76008c264805a80630cfc277822d05f60b0200ec06701f6001407e8075018e0cfc00780470026010c064859f0b7616d47168973098a07e402280330062007405183ab0df2332c3168cbe80b715dc0cf8578802b13bc00283310bd612ac00a833b1c6214fc49a4013808e010c03380fd01f601d4007800500b60e7c1d0844f00be26bc27c84130026031c024919b1caa013c16c817680b7011c021806701fa03ec03a800f000a119c0fc8fc70736031c72a805b067e0b0c17d813e80b7019c07d80fd001e07e47e3846707363954244404f867e24ea023c06701fa003c023804f08ce07e4336404f81fa0e7c1d0844f1f3613e42094047808e22fc00740478a3e003c27781e100ce03f44b980fb00ea001449e8223043a089c02e80430a8e035c064859f0b76131414381f9071200cc022803100262ad410280a304d60eac10786f907aa330a022c067031a0f541ee404380ce03f407d800f000a253c00c846703f2052402180b1055a3e6c1cd900f0b76034a021c06701f6016c002800f0032119c0a3810b01fa01d40d88149067e03d41df854701ae00842508023045a0c0c24784b9008609f42e184588087003c03380190042128407e83bf01f6016c0028467028e042c2a380d700ea06c40a4833f004608b4181848f097207e4149838900660074031402381fa07e42338695073616d40e3402181fa00640fc846701f601d400281b100421a5410a839a804300140a4833f120238b414d401981f603f403a80050362253c262801903fe06bc350814d061626bc03083a10b7607942aa857c8033143426280fb01fa01d400281b100b6253c8718149078a26bc07a833f029a1bbc03086410cbe17a471685bb039d003e007801901f603f40108aff0046010c0228c6919ae253c030814c80470084007801915fe))) (q (q (ReplayFast.packedGroup 6 0x6c41dd8001000e14ac00f82030239001e00380150431001e00980fd000a001c04780d50b3e03ec03a8015018e017c01f896b036224f41dd80010192463c08e83ab06221b842cc8019003f01f40ac848c80330f5479883dd161d001e00980fb01fa01d40028015018e017c00f8007231e07fc3378018800f004c07d80fd00ea001400a80c700be06c40008007012e009410186a10c0e04cc1ea8022804b004c07d80fd00ea001400a80c700be25ac53c84670049007e00980fd000a000400f809708ed007e000800508ee004c07d80fd00ea001400a80c700be25ac0d883bb000207fc3378607023a150c097807c803315ac01240158042004c198865b0cb2012407a825d002a006407d80fd00ea119c0ff844f014500660098001000a0524308849502ca04440a480af0015005612e80f500920cc400980fb016a007c00a90cb05f60bb476d865b0cb2004c07e80fb000200140648019004e07fc48a861112422aac0149043092a13ca014c99f021e0e3c4b34027826237b415e401f81ea26fc07d4019830a12da009c01307260e542308021000a023c00e80030cb23bdc378806d1ff60e3428681310032146c341809f004e03e40678ed5043218dc5c48d611b4e007c65840278042004c002808f003a000c32c8ef707260e5423086f10262006428d850d071a1a0c03680f1053618dc1eb863a803300740008005002600840478393072a118400186591dee1bc4098806d1cfa06f400c80f1014637b403b8ddd0432373c0b48c4c8033004c1ca8393003a008429b84db000a023c23080030cb23bdc378813100da3fec03580c901f2033c10c80c7171235846d3807103e2022a009c003003200040028a59002601ac013838109a6133472a838b08c20e1c0018001000a196402d83250de2204c06080f1019e024447e82191daa057430f8cb8804f004c1c5800503fe06bc350837f004e0074014837118a20c5c001830b08f611bc036806b18fa12f43078a75079205147308a09167e0d341004029803a137a013c1af0616004c1c586a10006000400280270cb602042c082e103460f92013c1ff00260e2c000800508ee1a8408f81af061607fc00080b70b0200a422a8027188a3a0c0ae8c0c80530c942be825d043216cc6f0402788aa3124622861f18b1004e001806d000a004c23381ff035e1a8428683970cae2b0418585910cf61a0c81a832502fe05e42fd828d0159004e001800500420ebc0138c510292184400982030bea01240bd8ee51fde11841cb8483043226640608ec906de102c29680f100f60d3426c89810d3a1512009c021000a0ebc0238012804f00840018659075e004c013804504ba08640148581016e16cc22a8c5480530084022825d063201b40358005040617d40bd850d00521a1c1dd8344808b009c01080030cb20ebc0098005008a0144024817b1daa15f4098871280a30014023c5b3001501160138021000619641d780c102f616041f4402780420ebc002903d023e01240bd83bb018100960008005004d008e002845b010236d409681908027004c6db85ab004600940018655000a0004303845b1b62080c013c3a701c213d2012c001000a09e2011c0131b6e16ac00283af004603d410c40238292026464b40138006000400280130042196401183d5195605740a88dc9188e080c08f82b900fd008e00180210cb20074002814901ea314476a80c102f602dc2c083d717e100860078000803b000c00cc001000a196c52c401380060004002801314ae006432d83d507ae378c5f78ed5012a32aa00cc0130f26133403581d514ae000c03680190cb231440e1801d00420d3c01183250126107440f402389a61334036806b000a15e4203809702b60ef2010c33906f20d4200ec7930006196403581d518a2092c19c800520163b540a382ad0022386c55482fd06020fa200cc06b03aa295c00080050c0e150c6f1842f1956402c1568c4702ce3642009c0050026292c2948019003a0b7c0a484ab04ba0bf419280990a7232b200ec01d0a2609741b08f6505fa03c404986d5019d0076002814901990066001865b05be0f542658d908027000407a800f800a2962000c0190002003c68f801307aa3412009c0130002009a007c01300060004011800f09de16ec00e80f10d120fda00ec0030b761a2a009c0010032007400980fb160a2c044908046800301142cf801d0042006401182130026003c2a380d7000a3fe47118e251cca2c0468291170a061484203806d19b2000413f841700a20f5c35186a5176a1b6c1148f2706fa0ff425f900b02120e4460f820119f200940868cc6808b007401085830032004c00780051ff22c0468280030b6e20d41eb8f408033003c2978019009e011400185b70b0616cc00e8005113a15c441a404f81fa04041cd4045803216cc0118213003a003c00280c900da013c0788d69008a01741ea8b51079e330c8af90730a3207bc1fc82230292335421f8c6680bb013c02283910a1a01b40118d6901e216cc109801d001e00140648b59079e332c8af90730a320fe406c814904f6102a027c019009b182c68483d71771011600c852f01e201841ea8cfd05a22d6200cc01d00420062013c387004d00863388692803300747cd80230026003c1178299000200841f98383070e0bbc57f801915ee2b8402790048043) (ReplayFast.packedGroup 6 0x240405282af1c9a455a018c00b064500a60008013002a002c1bd800300520e7c01380728053002c10182c68027000400a800b06f640ac74f8013080600c4013802910de17f2018c0010016004c21140298002001c19f8bcb130a2a747c585c90081004e000800b205600541bd800308de119c00c8e4f1e2e01540198012802b000400a874e804b382401140158002005400382df067e0b84005837b0ba2078c2b7898706ea2ae48bf4015802a00760008680802b000417082df000e03fc0188e0900120044144400f9d3e4522005c0010caa001c2f082e50aae1b142fa8127003a02f400a80350f5e002c16f90e70f7a116c007400b8002007432a800705ca1b142f085f5017a005401a80a10eb6155c2ba8025005211fc7c48bd50856119c0054029804a00dc17882ed0caa001c17286c50bc217d400e80bd002a00d405c85570686060400185b7220a07b4532822d074a00a41ce813713ae100425d848e804b000401b82ed0caa17842fa80bd002a15d400e800705ca1b1401a80a10eb602e42ab834300061344266803b08fe16dc79684fb045a0e941468029073a0094015839a806f000432a85e10bea02f400a8575003a001c17286c5006a02843ad8557006e1344266803b08fe16dc79681de8077243c7c4914d051900de00086550bc217d405e80150aea007400382e50d8a00d42ab8003000e00dc0f5822121ad00de00383430302000c4dd858f0be216fc1168e6700520aca01ac001000e02e41a1818103c600c42ba8957063a00f44dd85f11da100c600382df03920b82014c4670282390c009401d817a000432a801d03fe1ef42f086d708a2001c2ab81270bea00543d7800f801e032a00ec5e10bea001c14f84ac802700040018fb3073d000e0148007003a0d0c2dc80030062390c71684cb05be004c490838d071207fc510814d006e00d200ec001005216ec001801300be14d4003837b226a3b8c1db81c1003900c6001801321ce2482014c00300261b9c4904013800e1b140008003071a0e141c4800706f6131423085b90b761bc41178ac90eb6019414b82471cb20282001c00100060dec0098395071e00a402685b50b7202ca014c0010006004c1ca84670646080c1bd85350a66078400391351d76065c08e8507023638240e08f0d00a600762dd83e680270004001837b0a6a001c26285b90026013474f91351d760e64209809b11ce0cfc00e40138002000c26285bb0b72001c00984530d01004e00084c50b7616e40038e9f226a0e641db803b0085000e00985b90b76000c1708007030214d429981e105be38240188175005200fc021c7af0b9e0f540218b8903e62d9a021c1f503e2358201fc0010c0a37a41cc403180060b7c2f0800708ce0e543de855700160ac42ea40038006119c1ca80bd0015000e00080130b76001c01480bb09c6000c0189095041600d405e8014806300a400380bb09c6000c01880130b7606041cc8a3d041600d48a4801480070004302911300060e62018c0130b72001c1a185e10a6a14cc716822d02ea2e5401886d7006b00042dd80a1035500c6003886f099623fc0184013898a000423387bd0bc208cc0038557024e02f400940298d8a001a013c001000e0cfc7cd8027032e153411a85a4804f3e6c003833f098e3c1429380e8804b3e6c72a9007081d008e00087670ba21dd44b08780804300042e8854e803b0b7c2658282800f0004003801d0db2177c35c86ed0cb60d6419e80a1093e131416284310a920b3c873811f0b021ef400f9149036e1d4a00fc3951212128a00ec23b00090066000849f07ea2d3a00ac0011d59002e00087bd0406002c09380138eb2003e00083a30eb9002e00085e103360d0416f84cb032a022404340078002030c005800f0026001c18588f3067206541b38e9c800f00040058013000e003c06180010cb6080c00a8ac91d3a0e5452384af1d1d005600081950da22a92009c467000d003e003800f0942119c009400f801e002c32d800704061bac3de80150da2052401c81510cc10056000800b0cb61bac00383590406047c16e80b70b020ce48808015079a3a3c18440158002196c1ac80c31d3a19f462d40138002002c00787bd0cb60d64061801305ba0ce488080a11d3a162a009c0010016001c32d820301861b4400984051d3a0012009c1490c221ef42ff870e801f000400580c306160d9c74e874e801700041bd800708ce002a003c001098a195432d913d066e001c00586a1001e063c6fd86c309d60b54212400f800202ac0548328801700042b9913c800f0004262865b06f50016000874e800700d43bd4001800e0014000800b004217ac32d87091e66000c2268043011e0e3c1b5918e8017000400e80fc8003001c002800101fa000c0108659018a388c71280cf009203d412e81ff1c421254718800a800300040078007000a03147118e250956012419d80f504ba3884718801501e2293c0f48aa903fe004a00ac007018a03d47128e2104ba001400a850d003211bc0ff84b708910066002814908e900560038e23018a12ac12e8e3101ea38947108049000a119c009c4950017118c0054007800a004c07d80fd00ea0054063805f000e013c2df8219002603ec07e8075000a0054063805f000e0e7c101896b03620eec000811d003d001e00980fb000a00544b580fd00ea)) (q (ReplayFast.packedGroup 6 0x2400a80050dda001c2c090e70672010435f829300020ab400d8001206606fc57384cd07020e6a004c007002a001437690e70672010435f81370d760604149831906a20ab41518009002e0c1c39e805d00bd00262c080010035000e2c08003000224242f280b715b605c4612400798a20052002c0050f2d000e00280090002000c23381ff0d421e94028845f00e9000e00a8009000631440034003823e1a8400280030f7a005400486590222061a004c0150d9e0004024400380060a1c08f4003850e000c004801505ae3ef473b86bf000d002600a8317155e000c1438fbd1e063d94175800680070a1c00a83171f7a000c0048aaf0da2397a004cfbd002a0c5c16b8bcd1cbd000e233800b0003008c0238015001200040068003001e1a7c0038a9108ce00d2007c005000200540048083001a003c23380128007001400a80010012020c001801100271ef448481868023003400180010012005434f8006801f001400a80010f4a117c0048083001d000e0028015001a00043d2845f0012020c2338003001f03740078c448007011c0008015001a002434f8a91062e000c017802d04aa00743074003804200040238a9108ce00f402c86ab0a42009400280010f4a117c00a80090106000c034804a801b001400087a508be0054004808300b6013c015806b00ca015c02c82b9000e119c22581ff0d56019c31c802100d21634025805317d500260088467008e0034727801108ce003400f8009002a004c72684ff049e3a12009c26100210026008801f002a002424f86eb0cb2001400f824b0b9228c412180390592000419280308023007c00982a50022080c0be4013802a007c30885c900023e2c00982b88023005400f86110b9200240088f8b0571004600a801f00120c5c30883390b920004201890100aa0ad480582b10022060c1ad91431412196417a4009a1ca002200fc001003e004c01180150002007c003889b0b020c2c32c8028803f008c00f8467006600d653a81ae80670004031401f802a0ce41308bf70b0100262c083d1063619640924003800a00c4000c01500021bb400480230005002600a86bb00c2019401786050002097c35f818103fe1a5c021848b0e7a0022000c0150d7e049c000802303fe1ef40218c5100660fbc43940098046005437685810d76147405b80728003008c00a86bb04b21bb40328001006e00242c0804d00da02dc5c54009802a1aec12c86bf009e019419e8041008a00041278a5508ce005437680370f5e002422f8354801300d41f1880e8003002400a86bb003e2ef4000401f806600ec3dc40198bfe01ba00ac00500e2007a002c005007e15ca002c467004d000e001801500090036006801880eb037c002407381c6001200fc01f000901c605e80048003000410b406f8aa20012036c001010901ae0008f7480af000402b40698006237a033c00d07f501960008f8c80c7000454340618002297a02fc00d147101760008eae80b700044d94053800615b2028c0010809013e0008a34809b000c4524049a2920012023c001205501160009094808700048994041801a2a6201fc1a1000900f6000806e80770fb400240398006164a01bc0030af900d600188188067000c3f8403180061eaa014c00d0985009e0018001001a0d4a012c00d0dad008e00685f48043000c535401f80060d2200ec4670395005600a881507da209a00ac015101e0fb440c4015803a005439d87bd21ce157c1f68e8c803b178c08a825f0b022f4a00ac6b50fee0fb43ff400d800a003400185e107d63a32006c46f001a1ef2003c495000d00360018001001a1d8c2378015097216142ff84471a610056000800d0ec611bc2c285ff08b609d2006c00d025a0fac2f08834801b000423785e1001a065c564846f0bc2004a006c313097200e2005c267007205740ac8b2e800f04ac00086110292001c07680e701b62bc45a38f3b1749001e3088149000600043b185b30b5616c46568cb90e82027a001c0030cb6002c18680068017000c32d86d100160032007c1150f39002e0058908801b000c32d86d1001e002c00685bd0b02047c05b8001000600342ef80db01da2e5c74f8ada801f00040058003001a16f432d8272801b0004006800f0006196c005801d0da2047c48d80150b02161a00ec0070006196c186400d8002001c001833b0cb6028400681e314661b6424980ef1d823b8c1154015800e3f6c001400f800e000c32d800b002a003c37690b30b010056001865b158e000400a80030cb63a7c397400f8002003c74e40158006001c32d800b06761afc1ac90b3098a10c48a482b1023e007a005c0d50007002c143802100460b8416f8007067e002c00184c308f6005400e4021804a008c17082df04a2001c19f8481090611bc39280210f790096003802305c2002c54f83568047045c000874f001606a4679401592ae2a7c0da847c80270004815840280170004001800b06f60054009802308ce07fc350848702461c42011c013002a002c32a8003000e1ef40148031004e0e7c1cd8203006607440e9802317960abc8f08e4d006a1bfc01240358236287c14640238062001c01981d10026000c0058015004e0e7c101833f00521ef432a8901014a051c1ad8a11004500ce0098003001600540188027073e080c0148251000e0cfc32a8f050576) (ReplayFast.packedGroup 0 0x4e119c000861100321ef2000c023002a001437680070006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30138 : (runProg 6 (evenMask 217) (s30138,get4 s30138 0) p30138).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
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
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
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
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h20 h24 h40 h60 h63 h64 h76 h78 h80 h84 h88 h100 h103 h104 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u17 := (R (R (R (R Z4125 u14 14) u20 20) u78 78) u84 84)
  have u81 := (R (R (R (R Z4126 u14 14) u20 20) u78 78) u84 84)
  have u33 := (R (R (R (R Z4127 u14 14) u20 20) u78 78) u84 84)
  have u97 := (R (R (R (R Z4128 u14 14) u20 20) u78 78) u84 84)
  have u12 := (R (R (R (R (R Z4905 u14 14) u20 20) u76 76) u78 78) u84 84)
  have u39 := (R (R (R (R (R Z5080 u14 14) u20 20) u78 78) u84 84) u103 103)
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have good : Claims4 f s30138 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5136 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1139,(R Z6398 u64 64),Z1139,Z1139⟩,⟨(R Z2133 u97 97),(R Z7173 u80 80),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨Z244,(R (R Z5366 u20 20) u84 84),Z244,Z244⟩,⟨Z1350,Z6632,Z1350,Z1350⟩,⟨(R u109 Z2320 109),(R Z7331 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3373⟩,⟨⟨(R u1 Z408 1),Z5996,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1496 93),(R Z6787 u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2558 113),(R (R Z7452 u64 64) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3756⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6170,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z7008 u64 64),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2786,Z7703,Z2786,Z2786⟩,(R (R Z4797 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5181 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1190,Z6442,Z1190,Z1190⟩,⟨Z2187,(R Z7197 u80 80),Z2187,Z2187⟩,(R u60 Z3061 60)⟩,⟨⟨(R Z297 u78 78),(R (R Z5413 u20 20) u84 84),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1388,(R Z6672 u64 64),Z1388,Z1388⟩,⟨(R u109 Z2357 109),Z7377,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3498⟩,⟨⟨(R Z509 u76 76),Z6036,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1535 93),Z6843,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2612 113),(R Z7476 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3813⟩,⟨⟨(R u12 Z782 12),Z6214,(R u12 Z782 12),(R u12 Z782 12)⟩,⟨(R (R u100 Z1870 100) u104 104),Z7063,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2841,Z7749,Z2841,Z2841⟩,(R (R Z5062 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5224,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1216 24),Z6524,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2233,(R Z7264 u64 64),Z2233,Z2233⟩,Z3195⟩,⟨⟨(R Z349 u103 103),Z5573,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1411,(R Z6712 u64 64),Z1411,Z1411⟩,⟨(R Z2484 u80 80),(R Z7401 u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3613⟩,⟨⟨Z557,Z6082,Z557,Z557⟩,⟨(R u93 Z1591 93),(R Z6900 u64 64),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2719 113),Z7519,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3881⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z6278,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1967,Z7082,Z1967,Z1967⟩,⟨(R (R Z2890 u88 88) u104 104),Z7791,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩,(R (R (R (R Z5084 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5322 u20 20) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1317,Z6564,Z1317,Z1317⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z7294 u80 80),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R u40 Z366 40),Z5848,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z6764 u80 80),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2525 49),(R (R Z7422 u64 64) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3689⟩,⟨⟨(R u12 Z574 12),Z6120,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R (R Z1734 u33 33) u36 36),Z6948,(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩,⟨Z2769,Z7557,Z2769,Z2769⟩,(R (R Z4763 u14 14) u78 78)⟩,⟨⟨(R u29 Z1044 29),(R Z6341 u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 (R u39 Z2032 39) 40),(R Z7127 u64 64),(R u40 (R u39 Z2032 39) 40),(R u40 (R u39 Z2032 39) 40)⟩,⟨(R u60 Z2962 60),Z7837,(R u60 Z2962 60),(R u60 Z2962 60)⟩,(R (R Z5111 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5143 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1143 u88 88),Z6414,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2151,Z7183,Z2151,Z2151⟩,Z3041⟩,⟨⟨(R Z269 u14 14),(R (R Z5371 u20 20) u84 84),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1355,Z6640,Z1355,Z1355⟩,⟨(R u109 Z2324 109),Z7347,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3422⟩,⟨⟨(R u65 Z446 65),Z6008,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1500,(R Z6791 u80 80),Z1500,Z1500⟩,⟨(R u49 Z2578 49),(R Z7457 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3762⟩,⟨⟨Z729,Z6182,Z729,Z729⟩,⟨(R u100 Z1852 100),Z7027,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u63 (R u39 Z2801 39) 63),Z7714,(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩,Z4824⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5193 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1194,Z6496,Z1194,Z1194⟩,⟨Z2198,(R (R Z7201 u64 64) u80 80),Z2198,Z2198⟩,(R u60 Z3068 60)⟩,⟨⟨(R u39 Z309 39),Z5441,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1392,Z6680,Z1392,Z1392⟩,⟨(R u109 Z2363 109),(R Z7382 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3545⟩,⟨⟨(R u12 Z513 12),Z6048,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1556 29),Z6864,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2616 113),(R Z7480 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3858⟩,⟨⟨(R u12 Z794 12),Z6224,(R u12 Z794 12),(R u12 Z794 12)⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z7068 u80 80),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u24 Z2847 24),Z7760,(R u24 Z2847 24),(R u24 Z2847 24)⟩,(R (R Z5068 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5249,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 (R Z1227 u20 20) 24),Z6536,(R u24 (R Z1227 u20 20) 24),(R u24 (R Z1227 u20 20) 24)⟩,⟨Z2238,Z7280,Z2238,Z2238⟩,Z3208⟩,⟨⟨Z353,Z5621,Z353,Z353⟩,⟨(R u60 Z1417 60),(R Z6733 u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u49 Z2490 49),(R Z7406 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3619⟩,⟨⟨(R Z561 u76 76),Z6090,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u24 Z1623 24),(R Z6931 u64 64),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2736,Z7532,Z2736,Z2736⟩,Z3885⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R Z6310 u80 80),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R Z1972 u104 104),Z7088,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2921 113),Z7819,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R (R Z5090 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z5331 u20 20) u84 84),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1335,Z6576,Z1335,Z1335⟩,⟨(R u100 Z2279 100),(R Z7300 u80 80),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3319⟩,⟨⟨(R u24 Z370 24),Z5956,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R u93 Z1484 93),Z6772,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2530 49),(R Z7438 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3704⟩,⟨⟨(R u12 Z578 12),Z6136,(R u12 Z578 12),(R u12 Z578 12)⟩,⟨(R u100 Z1749 100),(R Z6958 u64 64),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2773,Z7625,Z2773,Z2773⟩,Z4770⟩,⟨⟨(R u93 Z1082 93),Z6350,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 (R u39 Z2039 39) 40),Z7153,(R u40 (R u39 Z2039 39) 40),(R u40 (R u39 Z2039 39) 40)⟩,⟨Z2982,Z7844,Z2982,Z2982⟩,(R (R Z5118 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5160 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1147 u88 88),Z6426,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2164,(R Z7187 u64 64),Z2164,Z2164⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z283,(R (R Z5386 u20 20) u84 84),Z283,Z283⟩,⟨Z1359,Z6654,Z1359,Z1359⟩,⟨Z2329,(R Z7352 u64 64),Z2329,Z2329⟩,Z3463⟩,⟨⟨Z459,Z6016,Z459,Z459⟩,⟨(R u29 Z1505 29),Z6813,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2588 49),(R Z7468 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3771⟩,⟨⟨(R Z750 u47 47),Z6194,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u100 Z1859 100),(R Z7033 u64 64),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2820,Z7719,Z2820,Z2820⟩,Z4869⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5202 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1198 u88 88),Z6508,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2210 u47 47),Z7238,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z329,Z5526,Z329,Z329⟩,⟨Z1396,(R Z6688 u64 64),Z1396,Z1396⟩,⟨Z2435,Z7388,Z2435,Z2435⟩,Z3559⟩,⟨⟨Z524,Z6060,Z524,Z524⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6869,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R (R Z2651 u20 20) u36 36),(R (R Z7485 u64 64) u80 80),(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩,Z3866⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z6242,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R u40 Z1936 40),(R Z7073 u80 80),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u40 (R u24 Z2856 24) 40),Z7776,(R u40 (R u24 Z2856 24) 40),(R u40 (R u24 Z2856 24) 40)⟩,(R (R (R (R Z5074 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5261,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1281 93),Z6548,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2242,Z7285,Z2242,Z2242⟩,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z358,Z5674,Z358,Z358⟩,⟨(R u60 Z1426 60),Z6750,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u113 Z2508 113),(R Z7412 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3635⟩,⟨⟨(R u12 Z566 12),(R Z6098 u64 64),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6937 u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2750,Z7536,Z2750,Z2750⟩,(R (R Z4753 u14 14) u78 78)⟩,⟨⟨Z979,(R Z6324 u80 80),Z979,Z979⟩,⟨(R Z1976 u104 104),Z7092,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2934 113),Z7825,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R (R Z5096 u14 14) u78 78)⟩⟩,⟨⟨⟨Z194,(R (R Z5343 u20 20) u84 84),Z194,Z194⟩,⟨Z1342,Z6584,Z1342,Z1342⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R Z7305 u80 80),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,Z3333⟩,⟨⟨Z380,(R Z5970 u80 80),Z380,Z380⟩,⟨(R u93 Z1488 93),Z6777,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2550 113),(R Z7442 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3716⟩,⟨⟨(R u12 Z582 12),Z6148,(R u12 Z582 12),(R u12 Z582 12)⟩,⟨(R u100 Z1753 100),Z6987,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2777,Z7690,Z2777,Z2777⟩,(R (R Z4786 u20 20) u84 84)⟩,⟨⟨(R u24 Z1107 24),Z6368,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u45 Z2084 45),Z7160,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2993 u124 124),(R (R Z5123 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5174 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1158 24),Z6434,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2182,(R Z7192 u80 80),Z2182,Z2182⟩,(R u60 Z3054 60)⟩,⟨⟨Z292,(R (R Z5401 u20 20) u84 84),Z292,Z292⟩,⟨Z1380,Z6662,Z1380,Z1380⟩,⟨(R u45 Z2334 45),Z7365,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3489⟩,⟨⟨Z505,Z6024,Z505,Z505⟩,⟨(R u93 Z1528 93),Z6834,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2602 113),(R Z7472 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3795⟩,⟨⟨(R Z772 u80 80),Z6206,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z7052 u64 64),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7725,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,(R (R Z5058 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5208,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1205 24),Z6516,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2222,Z7246,Z2222,Z2222⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z340,Z5555,Z340,Z340⟩,⟨Z1407,Z6694,Z1407,Z1407⟩,⟨Z2467,Z7393,Z2467,Z2467⟩,Z3589⟩,⟨⟨Z551,Z6068,Z551,Z551⟩,⟨(R u93 Z1580 93),(R Z6877 u64 64),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2682 49),Z7492,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3875⟩,⟨⟨Z926,Z6260,Z926,Z926⟩,⟨Z1943,(R Z7078 u80 80),Z1943,Z1943⟩,⟨Z2871,Z7785,Z2871,Z2871⟩,(R (R (R (R Z5079 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5296,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1293 93),Z6556,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u12 Z2249 12),Z7290,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3306⟩,⟨⟨(R u40 Z362 40),Z5796,(R u40 Z362 40),(R u40 Z362 40)⟩,⟨(R (R Z1460 u76 76) u84 84),Z6760,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7417 u80 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3644⟩,⟨⟨(R u12 Z570 12),(R Z6112 u80 80),(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6942 u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2762,Z7547,Z2762,Z2762⟩,(R (R Z4757 u14 14) u78 78)⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R Z6332 u80 80),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u40 (R u39 Z1987 39) 40),Z7119,(R u40 (R u39 Z1987 39) 40),(R u40 (R u39 Z1987 39) 40)⟩,⟨(R u60 Z2957 60),Z7833,(R u60 Z2957 60),(R u60 Z2957 60)⟩,(R (R Z5103 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5354 u20 20) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1346,Z6596,Z1346,Z1346⟩,⟨(R u109 Z2316 109),(R Z7319 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3352⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z5988,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1492 93),(R Z6782 u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2554 113),(R Z7447 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3733⟩,⟨⟨(R u12 Z588 12),Z6156,(R u12 Z588 12),(R u12 Z588 12)⟩,⟨Z1765,Z6995,Z1765,Z1765⟩,⟨Z2782,Z7698,Z2782,Z2782⟩,(R (R Z4792 u20 20) u84 84)⟩,⟨⟨Z1127,Z6384,Z1127,Z1127⟩,⟨(R u109 Z2116 109),(R Z7166 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z2998 u124 124),(R (R Z5131 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5139 u14 14) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1140,Z6408,Z1140,Z1140⟩,⟨Z2136,Z7177,Z2136,Z2136⟩,(R u60 Z3009 60)⟩,⟨⟨Z247,(R (R Z5367 u20 20) u84 84),Z247,Z247⟩,⟨Z1352,Z6634,Z1352,Z1352⟩,⟨(R u109 Z2321 109),Z7343,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3375⟩,⟨⟨(R u65 Z434 65),Z6002,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1497 93),(R Z6788 u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2575,(R Z7454 u80 80),Z2575,Z2575⟩,Z3758⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6174 u80 80),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u100 Z1846 100),Z7017,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2787,(R Z7704 u64 64),Z2787,Z2787⟩,Z4804⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5183 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1191,Z6444,Z1191,Z1191⟩,⟨Z2189,(R Z7198 u80 80),Z2189,Z2189⟩,(R u60 Z3062 60)⟩,⟨⟨(R Z298 u78 78),Z5422,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1389,Z6674,Z1389,Z1389⟩,⟨(R u109 Z2358 109),Z7378,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3500⟩,⟨⟨(R Z510 u78 78),Z6038,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1553,Z6845,Z1553,Z1553⟩,⟨(R u113 Z2613 113),(R Z7477 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3823⟩,⟨⟨(R u12 Z783 12),Z6216,(R u12 Z783 12),(R u12 Z783 12)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7064,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u40 Z2843 40),Z7754,(R u40 Z2843 40),(R u40 Z2843 40)⟩,(R (R Z5064 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5231,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1221 24),Z6528,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2235,Z7273,Z2235,Z2235⟩,Z3197⟩,⟨⟨(R Z350 u103 103),Z5587,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1412,(R Z6716 u80 80),Z1412,Z1412⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7402 u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3614⟩,⟨⟨Z558,Z6084,Z558,Z558⟩,⟨(R u93 Z1593 93),(R Z6916 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2726 113),Z7522,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3882⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R Z6294 u80 80),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1968,Z7084,Z1968,Z1968⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7793 u64 64),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩,(R (R (R (R Z5086 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5325 u20 20) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1321,(R Z6565 u64 64),Z1321,Z1321⟩,⟨Z2269,(R Z7296 u80 80),Z2269,Z2269⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R u24 Z367 24),Z5858,(R u24 Z367 24),(R u24 Z367 24)⟩,⟨(R u29 Z1468 29),Z6766,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2526 49),(R Z7434 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3690⟩,⟨⟨(R u12 Z575 12),Z6130,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R (R Z1735 u33 33) u36 36),Z6950,(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩,⟨Z2770,Z7559,Z2770,Z2770⟩,(R (R Z4764 u14 14) u78 78)⟩,⟨⟨(R u93 Z1070 93),(R Z6342 u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 (R u39 Z2033 39) 40),(R Z7136 u64 64),(R u40 (R u39 Z2033 39) 40),(R u40 (R u39 Z2033 39) 40)⟩,⟨Z2965,Z7838,Z2965,Z2965⟩,(R (R Z5113 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5144 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1144 u88 88),Z6416,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2152,Z7184,Z2152,Z2152⟩,Z3045⟩,⟨⟨Z270,(R (R Z5383 u20 20) u84 84),Z270,Z270⟩,⟨Z1356,Z6644,Z1356,Z1356⟩,⟨(R u109 Z2325 109),Z7348,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3434⟩,⟨⟨(R u65 Z447 65),Z6010,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1501 29),(R (R Z6792 u64 64) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2579 49),(R Z7458 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3763⟩,⟨⟨(R Z746 u47 47),Z6184,(R Z746 u47 47),(R Z746 u47 47)⟩,⟨(R u100 Z1853 100),Z7028,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u63 (R u39 Z2804 39) 63),Z7715,(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩,Z4831⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5194 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1195 u88 88),Z6498,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2199,Z7206,Z2199,Z2199⟩,(R u60 Z3072 60)⟩,⟨⟨(R u39 Z320 39),Z5474,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1393,Z6681,Z1393,Z1393⟩,⟨(R u109 Z2409 109),Z7384,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3546⟩,⟨⟨(R u12 Z518 12),Z6050,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6865,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2617 113),(R Z7481 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3859⟩,⟨⟨(R u12 Z795 12),Z6228,(R u12 Z795 12),(R u12 Z795 12)⟩,⟨Z1924,(R Z7069 u80 80),Z1924,Z1924⟩,⟨(R u40 (R u24 Z2850 24) 40),Z7761,(R u40 (R u24 Z2850 24) 40),(R u40 (R u24 Z2850 24) 40)⟩,(R (R Z5069 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5251,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1254,Z6542,Z1254,Z1254⟩,⟨Z2239,(R Z7282 u64 64),Z2239,Z2239⟩,Z3209⟩,⟨⟨Z354,Z5623,Z354,Z354⟩,⟨(R u60 Z1420 60),Z6741,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7407 u80 80),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3620⟩,⟨⟨(R Z562 u76 76),Z6092,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1629 u64 64),(R Z6932 u80 80),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2743,Z7533,Z2743,Z2743⟩,Z3886⟩,⟨⟨(R (R Z958 u17 17) u20 20),(R Z6312 u80 80),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R Z1973 u104 104),Z7089,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2927 113),Z7820,(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R (R Z5091 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z5334 u20 20) u84 84),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1336,Z6578,Z1336,Z1336⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z7301 u80 80),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3320⟩,⟨⟨(R u40 Z371 40),Z5958,(R u40 Z371 40),(R u40 Z371 40)⟩,⟨(R u93 Z1485 93),Z6774,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2531 49),(R Z7439 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3707⟩,⟨⟨(R u12 Z579 12),Z6142,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u100 Z1750 100),(R Z6970 u64 64),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2774,Z7627,Z2774,Z2774⟩,Z4779⟩,⟨⟨(R u93 Z1083 93),Z6358,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 (R u39 Z2040 39) 40),Z7154,(R u40 (R u39 Z2040 39) 40),(R u40 (R u39 Z2040 39) 40)⟩,⟨Z2989,Z7846,Z2989,Z2989⟩,(R (R Z5120 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5161 u14 14) u78 78),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1148,Z6428,Z1148,Z1148⟩,⟨Z2176,(R Z7188 u80 80),Z2176,Z2176⟩,(R Z3049 u124 124)⟩,⟨⟨Z285,(R (R Z5388 u20 20) u84 84),Z285,Z285⟩,⟨Z1360,Z6656,Z1360,Z1360⟩,⟨(R u45 Z2330 45),Z7360,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3465⟩,⟨⟨(R u12 Z474 12),Z6018,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u29 Z1507 29),Z6829,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2589 49),(R Z7469 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3773⟩,⟨⟨Z767,Z6196,Z767,Z767⟩,⟨(R u100 Z1860 100),(R Z7038 u80 80),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R Z2834 u103 103) u127 127),Z7720,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,Z4887⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5203 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1199 u88 88),Z6510,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2212 u47 47),Z7241,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z331,Z5536,Z331,Z331⟩,⟨Z1400,Z6690,Z1400,Z1400⟩,⟨(R u40 Z2450 40),Z7389,(R u40 Z2450 40),(R u40 Z2450 40)⟩,Z3564⟩,⟨⟨Z531,Z6062,Z531,Z531⟩,⟨(R u29 Z1567 29),Z6874,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u100 Z2660 100),(R Z7486 u80 80),(R u100 Z2660 100),(R u100 Z2660 100)⟩,Z3868⟩,⟨⟨(R (R Z905 u17 17) u20 20),Z6244,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R u40 Z1937 40),(R Z7075 u80 80),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u40 (R u24 Z2859 24) 40),Z7777,(R u40 (R u24 Z2859 24) 40),(R u40 (R u24 Z2859 24) 40)⟩,(R (R (R (R Z5075 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5264,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1286 93),Z6550,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u60 Z2245 60),(R Z7286 u64 64),(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩,⟨⟨(R u24 Z359 24),Z5694,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z6753,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u113 Z2511 113),(R Z7413 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3639⟩,⟨⟨(R u12 Z567 12),Z6102,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R Z1654 u88 88),(R Z6939 u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2752,Z7537,Z2752,Z2752⟩,(R (R Z4754 u14 14) u78 78)⟩,⟨⟨Z980,(R Z6326 u80 80),Z980,Z980⟩,⟨(R u40 (R u39 Z1978 39) 40),Z7093,(R u40 (R u39 Z1978 39) 40),(R u40 (R u39 Z1978 39) 40)⟩,⟨(R u113 Z2939 113),Z7828,(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R (R Z5098 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5345 u20 20) u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1343,Z6586,Z1343,Z1343⟩,⟨(R u109 Z2313 109),(R (R Z7306 u64 64) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3335⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z5974,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1489 93),(R Z6778 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2551 113),(R (R Z7443 u64 64) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3719⟩,⟨⟨(R u12 Z583 12),Z6150,(R u12 Z583 12),(R u12 Z583 12)⟩,⟨(R u100 Z1754 100),Z6989,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2778,Z7692,Z2778,Z2778⟩,(R (R Z4787 u20 20) u84 84)⟩,⟨⟨(R u24 Z1108 24),Z6374,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z2107 u33 33),(R Z7162 u64 64),(R Z2107 u33 33),(R Z2107 u33 33)⟩,(R Z2994 u124 124),(R (R Z5125 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5176 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1174,Z6436,Z1174,Z1174⟩,⟨Z2183,(R Z7193 u80 80),Z2183,Z2183⟩,(R u60 Z3055 60)⟩,⟨⟨(R Z294 u78 78),(R (R Z5403 u20 20) u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1383,Z6664,Z1383,Z1383⟩,⟨(R u45 Z2335 45),Z7366,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3491⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z6026 u64 64),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1530 93),Z6835,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2603 113),(R (R Z7473 u64 64) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3799⟩,⟨⟨(R Z773 u80 80),Z6208,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R u100 Z1867 100) u104 104),Z7054,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7728,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,(R (R Z5059 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5211,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1209 24),Z6518,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2223,Z7254,Z2223,Z2223⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z343,Z5566,Z343,Z343⟩,⟨Z1408,Z6696,Z1408,Z1408⟩,⟨Z2473,(R Z7394 u64 64),Z2473,Z2473⟩,Z3591⟩,⟨⟨Z554,Z6074,Z554,Z554⟩,⟨(R u93 Z1581 93),Z6879,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2708 113),Z7497,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3876⟩,⟨⟨Z927,Z6270,Z927,Z927⟩,⟨Z1956,(R Z7079 u80 80),Z1956,Z1956⟩,⟨Z2877,(R Z7786 u64 64),Z2877,Z2877⟩,(R (R (R (R Z5081 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5299,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1299 93),Z6558,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z7291 u64 64),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,Z3310⟩,⟨⟨(R u40 (R u24 Z363 24) 40),Z5797,(R u40 (R u24 Z363 24) 40),(R u40 (R u24 Z363 24) 40)⟩,⟨(R (R Z1462 u76 76) u124 124),Z6761,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2522,(R Z7418 u80 80),Z2522,Z2522⟩,Z3649⟩,⟨⟨(R u12 Z571 12),Z6114,(R u12 Z571 12),(R u12 Z571 12)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6943 u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2763,Z7548,Z2763,Z2763⟩,(R (R Z4759 u14 14) u78 78)⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R Z6334 u80 80),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u39 Z1993 39),Z7123,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u60 Z2958 60),Z7834,(R u60 Z2958 60),(R u60 Z2958 60)⟩,(R (R Z5104 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5357 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1347,(R Z6598 u64 64),Z1347,Z1347⟩,⟨(R u109 Z2317 109),Z7321,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3353⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z5990,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1493 93),(R Z6783 u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2555 113),(R Z7448 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3735⟩,⟨⟨(R u12 Z590 12),Z6158,(R u12 Z590 12),(R u12 Z590 12)⟩,⟨(R u39 Z1783 39),Z6999,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨Z2783,Z7700,Z2783,Z2783⟩,(R (R Z4793 u20 20) u84 84)⟩,⟨⟨Z1128,Z6386,Z1128,Z1128⟩,⟨(R u109 Z2121 109),Z7167,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2999,(R (R Z5132 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5141 u14 14) u78 78),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1141,Z6410,Z1141,Z1141⟩,⟨Z2144,Z7179,Z2144,Z2144⟩,(R u63 Z3012 63)⟩,⟨⟨Z263,(R (R Z5368 u20 20) u84 84),Z263,Z263⟩,⟨Z1353,Z6636,Z1353,Z1353⟩,⟨(R u109 Z2322 109),Z7344,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3382⟩,⟨⟨(R u65 Z440 65),Z6004,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1498 93),(R Z6789 u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2576 49),(R Z7455 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3759⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6176 u80 80),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u100 Z1847 100),Z7022,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u63 (R u39 Z2795 39) 63),Z7712,(R u63 (R u39 Z2795 39) 63),(R u63 (R u39 Z2795 39) 63)⟩,Z4815⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5185 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1192,(R Z6446 u64 64),Z1192,Z1192⟩,⟨Z2191,(R Z7199 u80 80),Z2191,Z2191⟩,(R u60 Z3066 60)⟩,⟨⟨(R Z299 u78 78),Z5434,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1390,Z6676,Z1390,Z1390⟩,⟨(R u109 Z2360 109),Z7379,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3505⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z6042 u80 80),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u29 Z1554 29),Z6851,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2614 113),(R (R Z7478 u64 64) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3830⟩,⟨⟨(R u12 Z784 12),Z6218,(R u12 Z784 12),(R u12 Z784 12)⟩,⟨(R u109 Z1905 109),Z7066,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u24 Z2844 24),(R Z7758 u64 64),(R u24 Z2844 24),(R u24 Z2844 24)⟩,(R (R Z5066 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5240,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R Z1224 u20 20) 24),(R Z6530 u64 64),(R u24 (R Z1224 u20 20) 24),(R u24 (R Z1224 u20 20) 24)⟩,⟨Z2236,Z7275,Z2236,Z2236⟩,Z3198⟩,⟨⟨(R Z351 u103 103),Z5601,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1413,Z6724,Z1413,Z1413⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z7404 u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3615⟩,⟨⟨(R Z559 u76 76),Z6086,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1604 u127 127),Z6921,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2731,Z7524,Z2731,Z2731⟩,Z3883⟩,⟨⟨(R Z934 u81 81),(R Z6298 u80 80),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1969,Z7085,Z1969,Z1969⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7796 u64 64),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩,(R (R Z5088 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5328 u20 20) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1327,(R Z6566 u64 64),Z1327,Z1327⟩,⟨(R u100 Z2270 100),(R Z7297 u80 80),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3317⟩,⟨⟨(R u40 Z368 40),Z5942,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨(R u29 Z1473 29),Z6768,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2528 49),(R Z7435 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3691⟩,⟨⟨(R u12 Z576 12),Z6132,(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R (R Z1736 u33 33) u36 36),Z6952,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨Z2771,Z7562,Z2771,Z2771⟩,(R (R Z4766 u14 14) u78 78)⟩,⟨⟨(R u93 Z1076 93),(R Z6344 u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 (R u39 Z2034 39) 40),Z7138,(R u40 (R u39 Z2034 39) 40),(R u40 (R u39 Z2034 39) 40)⟩,⟨Z2978,Z7840,Z2978,Z2978⟩,(R (R Z5115 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5146 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1145 u88 88),Z6422,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2156,Z7185,Z2156,Z2156⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z276,(R (R Z5384 u20 20) u84 84),Z276,Z276⟩,⟨Z1357,Z6648,Z1357,Z1357⟩,⟨(R u109 Z2326 109),Z7349,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3460⟩,⟨⟨(R u65 Z452 65),Z6012,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1502 29),Z6801,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2586 49),(R Z7459 u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3764⟩,⟨⟨(R Z747 u47 47),Z6190,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u100 Z1854 100),Z7029,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u63 (R u39 Z2807 39) 63),Z7716,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩,Z4836⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5195 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1196 u88 88),Z6500,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2204,Z7212,Z2204,Z2204⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z321,Z5477,Z321,Z321⟩,⟨Z1394,Z6682,Z1394,Z1394⟩,⟨(R u109 Z2412 109),Z7386,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3547⟩,⟨⟨(R u12 Z519 12),Z6052,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1564 29),Z6867,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2626,(R (R Z7482 u64 64) u80 80),Z2626,Z2626⟩,Z3860⟩,⟨⟨(R u12 Z796 12),(R Z6234 u80 80),(R u12 Z796 12),(R u12 Z796 12)⟩,⟨(R u40 Z1925 40),(R Z7071 u80 80),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u40 Z2852 40),(R Z7762 u64 64),(R u40 Z2852 40),(R u40 Z2852 40)⟩,(R (R Z5071 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5254,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1255 29),Z6544,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2240,Z7283,Z2240,Z2240⟩,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R u24 Z356 24),Z5648,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z6748,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u113 Z2506 113),(R Z7409 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3632⟩,⟨⟨(R Z563 u76 76),Z6094,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1639,(R Z6935 u80 80),Z1639,Z1639⟩,⟨Z2748,Z7534,Z2748,Z2748⟩,(R (R Z4751 u14 14) u78 78)⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R Z6314 u80 80),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R Z1974 u104 104),Z7090,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2928 113),Z7821,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R (R Z5093 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z5336 u20 20) u84 84),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1337,Z6580,Z1337,Z1337⟩,⟨(R u45 Z2298 45),(R Z7302 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3328⟩,⟨⟨(R u40 (R u24 Z372 24) 40),Z5962,(R u40 (R u24 Z372 24) 40),(R u40 (R u24 Z372 24) 40)⟩,⟨(R u93 Z1486 93),Z6775,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2532 49),(R Z7440 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3708⟩,⟨⟨(R u12 Z580 12),Z6144,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u100 Z1751 100),Z6982,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2775,(R Z7629 u64 64),Z2775,Z2775⟩,(R (R Z4784 u20 20) u84 84)⟩,⟨⟨(R Z1091 u81 81),Z6362,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u40 Z2046 40),Z7156,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2990,(R Z7848 u64 64),Z2990,Z2990⟩,(R (R Z5121 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5163 u14 14) u78 78),Z35,Z35⟩,⟨(R u24 Z1154 24),Z6430,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2177,(R Z7189 u80 80),Z2177,Z2177⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z286,(R (R Z5398 u20 20) u84 84),Z286,Z286⟩,⟨Z1368,Z6658,Z1368,Z1368⟩,⟨(R u45 Z2331 45),(R Z7361 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3467⟩,⟨⟨(R u12 Z475 12),Z6020,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1509 29),Z6830,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2590 49),(R Z7470 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3793⟩,⟨⟨Z768,Z6198,Z768,Z768⟩,⟨(R u100 Z1864 100),Z7039,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R Z2835 u127 127),Z7721,(R Z2835 u127 127),(R Z2835 u127 127)⟩,Z4894⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5204 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1200,Z6512,Z1200,Z1200⟩,⟨(R Z2214 u47 47),Z7243,(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z332,Z5538,Z332,Z332⟩,⟨Z1402,Z6692,Z1402,Z1402⟩,⟨(R u40 Z2453 40),Z7390,(R u40 Z2453 40),(R u40 Z2453 40)⟩,Z3566⟩,⟨⟨Z538,Z6064,Z538,Z538⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6875,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u100 Z2666 100),(R (R Z7487 u64 64) u80 80),(R u100 Z2666 100),(R u100 Z2666 100)⟩,Z3873⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z6254,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u40 Z1939 40),(R Z7076 u80 80),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2867,Z7778,Z2867,Z2867⟩,(R (R (R (R Z5076 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5266,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1287 93),Z6552,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u12 Z2246 12),Z7287,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3304⟩,⟨⟨(R u40 Z360 40),Z5736,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z6757,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u113 Z2512 113),(R Z7414 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3641⟩,⟨⟨(R u12 Z568 12),Z6106,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R Z1655 u80 80),(R Z6940 u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2754,(R Z7538 u64 64),Z2754,Z2754⟩,(R (R Z4755 u14 14) u78 78)⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R Z6328 u80 80),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u40 (R u39 Z1983 39) 40),(R Z7094 u64 64),(R u40 (R u39 Z1983 39) 40),(R u40 (R u39 Z1983 39) 40)⟩,⟨Z2942,Z7830,Z2942,Z2942⟩,(R (R Z5100 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5350 u20 20) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1344,Z6588,Z1344,Z1344⟩,⟨(R u109 Z2314 109),Z7311,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3339⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z5978,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u93 Z1490 93),(R Z6779 u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2552 113),(R Z7444 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3722⟩,⟨⟨(R u12 Z584 12),Z6152,(R u12 Z584 12),(R u12 Z584 12)⟩,⟨Z1756,(R Z6991 u64 64),Z1756,Z1756⟩,⟨Z2780,Z7694,Z2780,Z2780⟩,(R (R Z4788 u20 20) u84 84)⟩,⟨⟨(R u24 Z1111 24),Z6378,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z2110 109),Z7164,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z2995 u124 124),(R (R Z5127 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5178 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1186,Z6438,Z1186,Z1186⟩,⟨Z2184,(R Z7195 u80 80),Z2184,Z2184⟩,(R u60 Z3056 60)⟩,⟨⟨(R Z295 u78 78),(R (R Z5404 u20 20) u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1384,Z6666,Z1384,Z1384⟩,⟨(R u45 Z2337 45),Z7368,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3495⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z6030,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1531 93),Z6836,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2604 113),(R Z7474 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3800⟩,⟨⟨(R Z774 u80 80),Z6210,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u100 Z1868 100),Z7055,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7730,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,(R (R Z5060 u14 14) u78 78)⟩⟩,⟨⟨⟨Z87,Z5218,Z87,Z87⟩,⟨(R u24 Z1210 24),Z6520,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2224,(R Z7256 u64 64),Z2224,Z2224⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z347,Z5568,Z347,Z347⟩,⟨Z1409,(R Z6698 u64 64),Z1409,Z1409⟩,⟨(R Z2482 u104 104),(R Z7397 u64 64),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3593⟩,⟨⟨Z555,Z6078,Z555,Z555⟩,⟨(R u93 Z1582 93),(R Z6880 u64 64),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2713 113),Z7513,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3878⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z6272,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1957,(R Z7080 u80 80),Z1957,Z1957⟩,⟨(R Z2887 u104 104),Z7788,(R Z2887 u104 104),(R Z2887 u104 104)⟩,(R (R (R (R Z5082 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5313 u20 20) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1304 u81 81),Z6560,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u12 Z2255 12),(R Z7292 u64 64),(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨Z364,Z5798,Z364,Z364⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z6762,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2523 49),(R Z7419 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3651⟩,⟨⟨(R u12 Z572 12),Z6116,(R u12 Z572 12),(R u12 Z572 12)⟩,⟨Z1712,(R Z6944 u80 80),Z1712,Z1712⟩,⟨Z2764,Z7553,Z2764,Z2764⟩,(R (R Z4761 u14 14) u78 78)⟩,⟨⟨(R Z988 u81 81),(R Z6336 u80 80),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u39 Z1996 39),Z7124,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u60 Z2959 60),Z7835,(R u60 Z2959 60),(R u60 Z2959 60)⟩,(R (R Z5108 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5359 u20 20) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1348,(R Z6600 u64 64),Z1348,Z1348⟩,⟨(R u109 Z2318 109),Z7323,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3357⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z5992,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1494 93),(R Z6784 u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2556 113),(R Z7449 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3737⟩,⟨⟨(R u12 Z591 12),Z6162,(R u12 Z591 12),(R u12 Z591 12)⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z7000 u64 64),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨Z2784,Z7701,Z2784,Z2784⟩,(R (R Z4794 u20 20) u84 84)⟩,⟨⟨Z1131,Z6390,Z1131,Z1131⟩,⟨(R u109 Z2122 109),(R Z7169 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u63 (R u60 Z3000 60) 63),(R (R Z5133 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5142 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1142 u88 88),Z6412,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2150,Z7181,Z2150,Z2150⟩,(R u63 Z3018 63)⟩,⟨⟨(R Z268 u14 14),(R (R Z5369 u20 20) u84 84),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1354,Z6638,Z1354,Z1354⟩,⟨(R u109 Z2323 109),Z7346,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3384⟩,⟨⟨(R u65 Z441 65),Z6006,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1499 93),(R Z6790 u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2577 49),(R Z7456 u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3760⟩,⟨⟨Z724,Z6178,Z724,Z724⟩,⟨(R u100 Z1848 100),(R Z7026 u64 64),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2796 63),Z7713,(R u63 Z2796 63),(R u63 Z2796 63)⟩,Z4819⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5188 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1193,Z6494,Z1193,Z1193⟩,⟨Z2197,(R Z7200 u80 80),Z2197,Z2197⟩,(R u60 Z3067 60)⟩,⟨⟨Z300,Z5439,Z300,Z300⟩,⟨Z1391,Z6678,Z1391,Z1391⟩,⟨(R u109 Z2361 109),Z7381,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3540⟩,⟨⟨Z512,Z6046,Z512,Z512⟩,⟨(R u29 Z1555 29),(R Z6855 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2615 113),(R Z7479 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3854⟩,⟨⟨Z787,Z6220,Z787,Z787⟩,⟨(R u109 Z1906 109),(R Z7067 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u40 Z2846 40),Z7759,(R u40 Z2846 40),(R u40 Z2846 40)⟩,(R (R Z5067 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5245,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 (R Z1226 u20 20) 24),Z6534,(R u24 (R Z1226 u20 20) 24),(R u24 (R Z1226 u20 20) 24)⟩,⟨Z2237,Z7279,Z2237,Z2237⟩,Z3207⟩,⟨⟨(R Z352 u103 103),Z5606,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u12 Z1416 12),(R Z6730 u64 64),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z7405 u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3618⟩,⟨⟨(R Z560 u76 76),Z6088,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1606,Z6930,Z1606,Z1606⟩,⟨Z2734,(R Z7530 u64 64),Z2734,Z2734⟩,Z3884⟩,⟨⟨Z936,(R Z6300 u80 80),Z936,Z936⟩,⟨(R Z1971 u104 104),Z7086,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u49 Z2895 49),Z7818,(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R (R Z5089 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z5329 u20 20) u84 84),Z141,Z141⟩,⟨Z1330,(R Z6568 u64 64),Z1330,Z1330⟩,⟨(R u100 Z2273 100),(R Z7298 u80 80),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3318⟩,⟨⟨(R u40 (R u24 Z369 24) 40),Z5954,(R u40 (R u24 Z369 24) 40),(R u40 (R u24 Z369 24) 40)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6770,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2529 49),(R Z7437 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3694⟩,⟨⟨(R u12 Z577 12),Z6134,(R u12 Z577 12),(R u12 Z577 12)⟩,⟨(R Z1737 u33 33),Z6955,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨Z2772,(R Z7604 u64 64),Z2772,Z2772⟩,(R (R Z4768 u20 20) u84 84)⟩,⟨⟨(R u93 Z1077 93),(R (R Z6348 u64 64) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 (R u39 Z2038 39) 40),(R Z7144 u64 64),(R u40 (R u39 Z2038 39) 40),(R u40 (R u39 Z2038 39) 40)⟩,⟨Z2979,Z7843,Z2979,Z2979⟩,(R (R Z5116 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5158 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1146,Z6424,Z1146,Z1146⟩,⟨Z2159,Z7186,Z2159,Z2159⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z277,(R (R Z5385 u20 20) u84 84),Z277,Z277⟩,⟨Z1358,(R Z6650 u64 64),Z1358,Z1358⟩,⟨(R u109 Z2328 109),Z7351,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3462⟩,⟨⟨Z455,Z6014,Z455,Z455⟩,⟨(R u29 Z1504 29),Z6809,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2587 49),(R (R Z7460 u64 64) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3765⟩,⟨⟨(R Z748 u47 47),Z6192,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R u100 Z1858 100),(R Z7030 u64 64),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2817,Z7718,Z2817,Z2817⟩,Z4852⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5197 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1197 u88 88),Z6506,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2209,Z7224,Z2209,Z2209⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z328,Z5495,Z328,Z328⟩,⟨Z1395,Z6684,Z1395,Z1395⟩,⟨(R u109 Z2421 109),(R Z7387 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3550⟩,⟨⟨(R u12 Z522 12),Z6058,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1565 29),(R Z6868 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2628,(R Z7484 u80 80),Z2628,Z2628⟩,Z3861⟩,⟨⟨Z883,Z6238,Z883,Z883⟩,⟨(R u40 Z1935 40),(R Z7072 u80 80),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u24 Z2853 24),Z7763,(R u24 Z2853 24),(R u24 Z2853 24)⟩,(R (R (R (R Z5073 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5256,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1278 u17 17),Z6546,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2241,Z7284,Z2241,Z2241⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R u40 Z357 40),Z5657,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u12 Z1425 12),(R Z6749 u80 80),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u113 Z2507 113),(R (R Z7410 u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3633⟩,⟨⟨Z564,Z6096,Z564,Z564⟩,⟨Z1645,(R Z6936 u80 80),Z1645,Z1645⟩,⟨Z2749,Z7535,Z2749,Z2749⟩,(R (R (R (R Z4752 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R Z6316 u80 80),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1975,Z7091,Z1975,Z1975⟩,⟨(R u113 Z2933 113),Z7823,(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R (R Z5095 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5341 u20 20) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1341,Z6582,Z1341,Z1341⟩,⟨(R u45 Z2301 45),(R Z7303 u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3331⟩,⟨⟨(R u40 (R u24 Z373 24) 40),Z5966,(R u40 (R u24 Z373 24) 40),(R u40 (R u24 Z373 24) 40)⟩,⟨(R u93 Z1487 93),Z6776,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2549 113),(R Z7441 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3710⟩,⟨⟨(R u12 Z581 12),Z6146,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u100 Z1752 100),Z6985,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2776,Z7688,Z2776,Z2776⟩,(R (R Z4785 u20 20) u84 84)⟩,⟨⟨Z1095,Z6366,Z1095,Z1095⟩,⟨(R u40 (R Z2056 u36 36) 40),Z7159,(R u40 (R Z2056 u36 36) 40),(R u40 (R Z2056 u36 36) 40)⟩,Z2991,(R (R Z5122 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5172 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1155 24),Z6432,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2178,(R Z7191 u80 80),Z2178,Z2178⟩,(R Z3051 u127 127)⟩,⟨⟨Z289,(R (R Z5399 u20 20) u84 84),Z289,Z289⟩,⟨Z1369,Z6660,Z1369,Z1369⟩,⟨(R u45 Z2332 45),Z7364,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3488⟩,⟨⟨Z495,Z6022,Z495,Z495⟩,⟨(R u93 Z1527 93),Z6832,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2591 49),(R Z7471 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3794⟩,⟨⟨(R Z771 u80 80),Z6200,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R u100 Z1865 100) u104 104),Z7050,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R Z2836 u103 103),(R Z7722 u64 64),(R Z2836 u103 103),(R Z2836 u103 103)⟩,(R (R (R (R Z5057 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5206 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1203 24),Z6514,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2219,Z7245,Z2219,Z2219⟩,Z3158⟩,⟨⟨Z334,Z5552,Z334,Z334⟩,⟨Z1406,Z6693,Z1406,Z1406⟩,⟨(R (R Z2458 u47 47) u64 64),(R Z7391 u64 64),(R (R Z2458 u47 47) u64 64),(R (R Z2458 u47 47) u64 64)⟩,Z3575⟩,⟨⟨Z550,Z6066,Z550,Z550⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6876,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R Z7488 u64 64) u80 80),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3874⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z6258,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u40 Z1940 40),(R Z7077 u80 80),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2868,Z7783,Z2868,Z2868⟩,(R (R (R (R Z5077 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5279,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1292 93),Z6554,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u60 Z2248 60),Z7288,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3305⟩,⟨⟨(R u24 Z361 24),Z5739,(R u24 Z361 24),(R u24 Z361 24)⟩,⟨Z1440,Z6759,Z1440,Z1440⟩,⟨(R u113 Z2515 113),(R Z7416 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3642⟩,⟨⟨(R u12 Z569 12),(R Z6110 u80 80),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6941 u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2757,Z7546,Z2757,Z2757⟩,(R (R Z4756 u14 14) u78 78)⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R Z6330 u80 80),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u40 (R u39 Z1984 39) 40),(R Z7106 u64 64),(R u40 (R u39 Z1984 39) 40),(R u40 (R u39 Z1984 39) 40)⟩,⟨Z2946,(R Z7832 u64 64),Z2946,Z2946⟩,(R (R Z5102 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5352 u20 20) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1345,Z6592,Z1345,Z1345⟩,⟨(R u109 Z2315 109),Z7318,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3351⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5980,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1491 93),(R Z6780 u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2553 113),(R Z7446 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3724⟩,⟨⟨(R u12 Z585 12),Z6154,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R Z1763 u97 97),Z6994,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2781,(R Z7696 u64 64),Z2781,Z2781⟩,(R (R Z4790 u20 20) u84 84)⟩,⟨⟨Z1114,Z6382,Z1114,Z1114⟩,⟨(R u109 Z2115 109),Z7165,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z2996 u124 124),(R (R Z5129 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5179 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1187,Z6440,Z1187,Z1187⟩,⟨Z2185,(R Z7196 u80 80),Z2185,Z2185⟩,(R u60 Z3060 60)⟩,⟨⟨Z296,(R (R Z5408 u20 20) u84 84),Z296,Z296⟩,⟨Z1385,Z6668,Z1385,Z1385⟩,⟨(R u109 Z2356 109),(R Z7369 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3496⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z6034,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1533 93),Z6837,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2605 113),(R Z7475 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3811⟩,⟨⟨Z776,Z6212,Z776,Z776⟩,⟨(R (R u100 Z1869 100) u104 104),Z7057,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2840,(R Z7740 u64 64),Z2840,Z2840⟩,(R (R Z5061 u14 14) u78 78)⟩⟩,⟨⟨⟨Z88,Z5220,Z88,Z88⟩,⟨(R u24 Z1215 24),Z6522,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2225,Z7262,Z2225,Z2225⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z348 u103 103),Z5572,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1410,Z6704,Z1410,Z1410⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7398 u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3595⟩,⟨⟨Z556,Z6080,Z556,Z556⟩,⟨(R u93 Z1590 93),(R Z6886 u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2714 113),Z7517,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3880⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z6274,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1960,(R (R Z7081 u64 64) u80 80),Z1960,Z1960⟩,⟨(R (R Z2889 u88 88) u104 104),Z7789,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩,(R (R (R (R Z5083 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5318 u20 20) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1307,Z6562,Z1307,Z1307⟩,⟨(R u60 (R u12 Z2258 12) 60),(R Z7293 u80 80),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨(R u24 Z365 24),Z5802,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z6763 u64 64),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2524 49),(R Z7421 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3684⟩,⟨⟨(R u12 Z573 12),Z6118,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R (R Z1733 u33 33) u36 36),(R (R Z6945 u64 64) u80 80),(R (R Z1733 u33 33) u36 36),(R (R Z1733 u33 33) u36 36)⟩,⟨Z2768,(R Z7556 u64 64),Z2768,Z2768⟩,(R (R Z4762 u14 14) u78 78)⟩,⟨⟨Z1042,(R Z6340 u80 80),Z1042,Z1042⟩,⟨(R (R u39 Z2003 39) u47 47),Z7125,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u60 Z2961 60),(R Z7836 u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩,(R (R Z5109 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5364 u20 20) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1349,Z6630,Z1349,Z1349⟩,⟨(R u109 Z2319 109),Z7328,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3359⟩,⟨⟨Z406,Z5994,Z406,Z406⟩,⟨(R u93 Z1495 93),(R Z6786 u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2557 113),(R Z7451 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3739⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6164,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u100 Z1799 100),Z7004,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2785,Z7702,Z2785,Z2785⟩,(R (R Z4795 u20 20) u84 84)⟩,⟨⟨Z1138,Z6394,Z1138,Z1138⟩,⟨(R u109 Z2128 109),(R Z7172 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u63 (R u60 Z3005 60) 63),(R (R Z5134 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30138 ok30138)
