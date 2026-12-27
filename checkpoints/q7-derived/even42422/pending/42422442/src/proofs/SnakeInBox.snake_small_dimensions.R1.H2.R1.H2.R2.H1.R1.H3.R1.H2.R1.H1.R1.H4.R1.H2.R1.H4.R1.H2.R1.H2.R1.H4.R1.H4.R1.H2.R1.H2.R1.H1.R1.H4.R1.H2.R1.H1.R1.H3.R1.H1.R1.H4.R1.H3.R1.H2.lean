import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s30592 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195235) (lf 8781713156148537688168) (lf 57349)) (node (lf 8412526040113556504708) (lf 6420241642551826022428) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14295834821) (lf 140747891458070) (lf 14295834821) (lf 14295834821)) (node (lf 16040911047) (lf 78071231545358) (lf 16040911047) (lf 16040911047))) (node (node (lf 1122313) (lf 963853888912908312) (lf 1122313) (lf 1122313)) (node (lf 26941189349391) (lf 7896071249239915102252) (lf 26941189349391) (lf 26941189349391)) (node (lf 15906611409) (lf 107762541953072) (lf 15906611409) (lf 15906611409)) (node (lf 16577880275) (lf 108862657576996) (lf 16577880275) (lf 16577880275))) (node (node (lf 13959807112) (lf 900827139535339566) (lf 13959807112) (lf 13959807112)) (node (lf 65424767508503) (lf 8265096208204882935862) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804653068439) (lf 1044949473161969744) (lf 135804653068439) (lf 135804653068439)) (node (lf 141304358953151) (lf 130857453863016) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 963870386017198214) (lf 963886879429279828) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9224227824150015983770) (lf 1071941932861472780) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 140752589668572) (lf 7305793433487435923464) (lf 140752589668572) (lf 140752589668572)) (node (lf 3195179) (lf 127550328864816) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597579) (lf 3195253) (lf 1597579) (lf 1597579)) (node (lf 12416508069) (lf 9371729701549977747484) (lf 12416508069) (lf 12416508069)) (node (lf 963880284776317062) (lf 15570526312) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040960235) (lf 90169885884436) (lf 16040960235) (lf 16040960235))) (node (node (lf 1253513) (lf 810737553593761820) (lf 1253513) (lf 1253513)) (node (lf 1071952929991475342) (lf 7822230230848925761582) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1504246260973486094) (lf 138005219033136) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 69826975031351) (lf 17181229094) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 46732801155093) (lf 963869287243235380) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651826838) (lf 9371909869724328706120) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48933972287513) (lf 135250333057112) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195139) (lf 828752497295687716) (lf 3195139) (lf 3195139))) (node (node (lf 101715094446217) (lf 6346382606463792283672) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685058205) (lf 882790748645785614) (lf 12685058205) (lf 12685058205)) (node (lf 1876131) (lf 1044909887320686600) (lf 1876131) (lf 1876131)) (node (lf 3391803) (lf 1062950674377670712) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000343173) (lf 3539325) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 7822320292945868685340) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 90170356072484) (lf 57729796874309) (lf 57729796874309)) (node (lf 8523735087) (lf 10066722838) (lf 8523735087) (lf 8523735087))) (node (node (lf 1206988891270258692) (lf 1008895937198424092) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 8929043885775664726162) (lf 8265042160611307880494) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 891820488761327684) (lf 16309215443) (lf 16309215443)) (node (lf 140204310421687) (lf 129754720993336) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 117110136316053) (lf 963870386754863158) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515703) (lf 891797947497889800) (lf 1515703) (lf 1515703)) (node (lf 1728715) (lf 1152998479547695112) (lf 1728715) (lf 1728715)) (node (lf 3178765) (lf 140748628820006) (lf 3178765) (lf 3178765))) (node (node (lf 990878240020267148) (lf 7895981166252251250712) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17114341567) (lf 85222083657748) (lf 17114341567) (lf 17114341567)) (node (lf 7315693637) (lf 9395634188) (lf 7315693637) (lf 7315693637)) (node (lf 3260743) (lf 1071964470836396100) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2617368583) (lf 774702703288090648) (lf 2617368583) (lf 2617368583)) (node (lf 59926403915789) (lf 9371729710346070769708) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035269) (lf 1130517866820010022) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944113) (lf 82469278056470) (lf 7449944113) (lf 7449944113))) (node (node (lf 3154239499) (lf 900814488306286627) (lf 3154239499) (lf 3154239499)) (node (lf 134702591025317) (lf 7822320306140008218676) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269653364932) (lf 140754334285892) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 135256306679992) (lf 130855172161606) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 5838659603) (lf 963877535526600768) (lf 5838659603) (lf 5838659603)) (node (lf 1414164371881738282) (lf 698136016963354636) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1810645) (lf 130851011411976) (lf 1810645) (lf 1810645)) (node (lf 3473695) (lf 101160975794224) (lf 3473695) (lf 3473695))) (node (node (lf 1400995) (lf 7896026202248525037592) (lf 1400995) (lf 1400995)) (node (lf 140750441922744) (lf 882790749182656534) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892455) (lf 90169483231246) (lf 1892455) (lf 1892455)) (node (lf 3277145) (lf 1044949469739286608) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548875) (lf 3211625) (lf 548875) (lf 548875)) (node (lf 10847144912193109418018) (lf 7379472334386467536924) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1630279) (lf 11141341222) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 1153029266276384782) (lf 15503777959) (lf 15503777959))) (node (node (lf 1188989885655097350) (lf 1008889885857701912) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 25841409253391) (lf 7896107278036934131756) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062970472298791108) (lf 114359611818032) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 7852679221) (lf 129753378816036) (lf 7852679221) (lf 7852679221))) (node (node (lf 12013707411) (lf 1144009973803499566) (lf 12013707411) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 7822320312737077985344) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553951382) (lf 1130534362313244752) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445881521099734106334) (lf 130857722298476) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 31337759301653) (lf 1008922871206674499) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575901) (lf 140747891376140) (lf 4362575901) (lf 4362575901)) (node (lf 843877) (lf 8707745983091911983112) (lf 843877) (lf 843877)) (node (lf 3359023) (lf 17180590128) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 15637880999) (lf 8264952078723155656732) (lf 15637880999) (lf 15637880999)) (node (lf 1646665) (lf 16846274670) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 9932832788) (lf 1941613) (lf 1941613))) (node (node (lf 1138699) (lf 819740898585133084) (lf 1138699) (lf 1138699)) (node (lf 35737416622125) (lf 7084369475098456277038) (lf 35737416622125) (lf 35737416622125)) (node (lf 663625) (lf 891813891691561016) (lf 663625) (lf 663625)) (node (lf 13798700558169410289718) (lf 720944) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 83418980840614172431630340) (lf 1008905279020490804) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772813337) (lf 698136016694919176) (lf 31339772813337) (lf 31339772813337)) (node (lf 761931) (lf 1071984265065775208) (lf 761931) (lf 761931)) (node (lf 3326211) (lf 882795692824231972) (lf 3326211) (lf 3326211))) (node (node (lf 828746454143238280) (lf 7084252369413516525592) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362592311) (lf 85221681332238) (lf 4362592311) (lf 4362592311)) (node (lf 1892515) (lf 1107960283043397640) (lf 1892515) (lf 1892515)) (node (lf 3375425) (lf 891820484265033796) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074117765) (lf 3441023) (lf 11074117765) (lf 11074117765)) (node (lf 11745468587) (lf 8265096193911231774748) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 1098968479434702884) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203773485231) (lf 114359276273686) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11610988683) (lf 1144021518205829148) (lf 11610988683) (lf 11610988683)) (node (lf 64324987412517) (lf 9371900848231422787630) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135158341) (lf 107762542116932) (lf 64327135158341) (lf 64327135158341)) (node (lf 17249001717) (lf 17181376568) (lf 17249001717) (lf 17249001717))) (node (node (lf 117110136283269) (lf 1008906378532118582) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526453) (lf 85221278679048) (lf 12953526453) (lf 12953526453)) (node (lf 1663131) (lf 82472499068936) (lf 1663131) (lf 1663131)) (node (lf 3277077) (lf 1153029267886997542) (lf 3277077) (lf 3277077))) (node (node (lf 157234323701774) (lf 7084333434206809341976) (lf 157234323701774) (lf 157234323701774)) (node (lf 1581121) (lf 1130511268542185492) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 17181016076) (lf 6778560549) (lf 6778560549)) (node (lf 3359055) (lf 1153055658179723332) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4765048839) (lf 819738699561877528) (lf 4765048839) (lf 4765048839)) (node (lf 90673421238059478307602444) (lf 7822230229749414133804) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 936859236700815496) (lf 1130531060959739942) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315529777) (lf 7674674279463350894614) (lf 7315529777) (lf 7315529777))) (node (node (lf 385039) (lf 963864884028997667) (lf 385039) (lf 385039)) (node (lf 134702322458773) (lf 8265096207105371308084) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002017000365523092) (lf 138001997561926) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056435) (lf 13959364688) (lf 2056435) (lf 2056435))) (node (node (lf 84023517546404981246148614) (lf 1144019869408149568) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548443) (lf 738675560435449868) (lf 1548443) (lf 1548443)) (node (lf 17114603743) (lf 8781397851398063046664) (lf 17114603743) (lf 17114603743)) (node (lf 3195173) (lf 936856480001851440) (lf 3195173) (lf 3195173))) (node (node (lf 10773348927599370608674) (lf 7822284261949826400280) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 581699) (lf 936833944711200790) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 114358739402766) (lf 7047274535) (lf 7047274535)) (node (lf 3473755) (lf 140751447720016) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138821) (lf 3391851) (lf 1138821) (lf 1138821)) (node (lf 12282355879) (lf 9371720694350722990108) (lf 12282355879) (lf 12282355879)) (node (lf 6912925767) (lf 12349300792) (lf 6912925767) (lf 6912925767)) (node (lf 1908967) (lf 1153030365788028942) (lf 1908967) (lf 1908967))) (node (node (lf 13490004103) (lf 1143997876692082712) (lf 13490004103) (lf 13490004103)) (node (lf 91277957943850287122169870) (lf 8265096202707324796972) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062970471896088716) (lf 127553751547952) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16443662549) (lf 11140464678) (lf 16443662549) (lf 16443662549))) (node (node (lf 7748434236364146507923) (lf 864790088797028387) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 7896161332227578953792) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348821) (lf 1130538760359821392) (lf 53332287348821) (lf 53332287348821)) (node (lf 9408965512754617893054) (lf 134156391448686) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 48932092846103) (lf 1008923970718318659) (lf 48932092846103) (lf 48932092846103)) (node (lf 499765) (lf 1130485979371716622) (lf 499765) (lf 499765)) (node (lf 843843) (lf 891787498916200456) (lf 843843) (lf 843843)) (node (lf 3522863) (lf 140753326932016) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 15637717129) (lf 7822239228152575868956) (lf 15637717129) (lf 15637717129)) (node (lf 40136939708425) (lf 2097403) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726061) (lf 135249863294996) (lf 15906726061) (lf 15906726061))) (node (node (lf 2885804043) (lf 900805692213452828) (lf 2885804043) (lf 2885804043)) (node (lf 3691421747) (lf 8264961095818015064110) (lf 3691421747) (lf 3691421747)) (node (lf 1712329) (lf 138001058037816) (lf 1712329) (lf 1712329)) (node (lf 16577880247) (lf 16375513136) (lf 16577880247) (lf 16577880247))) (node (node (lf 99516339626131) (lf 1144021519816441908) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115288719541) (lf 1130493675550572552) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810643) (lf 1130534364192292972) (lf 1810643) (lf 1810643)) (node (lf 3482023) (lf 1062939679261392932) (lf 3482023) (lf 3482023))) (node (node (lf 1269907) (lf 8264843990133075312664) (lf 1269907) (lf 1269907)) (node (lf 4228309039) (lf 1130534357884059662) (lf 4228309039) (lf 4228309039)) (node (lf 1990851) (lf 1153052355618258952) (lf 1990851) (lf 1990851)) (node (lf 3506497) (lf 9002902928456405270596) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221798021) (lf 98966985793588) (lf 13221798021) (lf 13221798021)) (node (lf 15772016811) (lf 9371954881531346681884) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745161) (lf 91269867372582) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407344877742) (lf 135249997512726) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 11611119757) (lf 810742494416699427) (lf 11611119757) (lf 11611119757)) (node (lf 64325255864341) (lf 7084369478396991160372) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610133) (lf 1130533261996294212) (lf 64327403610133) (lf 64327403610133)) (node (lf 17249001657) (lf 127556503011396) (lf 17249001657) (lf 17249001657))) (node (node (lf 7822230218758660702340) (lf 900825483422728227) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526425) (lf 1071941932593037320) (lf 12953526425) (lf 12953526425)) (node (lf 794717) (lf 1153003977105915912) (lf 794717) (lf 794717)) (node (lf 3375389) (lf 1153035864956862502) (lf 3375389) (lf 3375389))) (node (node (lf 157234323701774) (lf 8264925054926368129048) (lf 157234323701774) (lf 157234323701774)) (node (lf 1441187619047702576) (lf 85222083985428) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638241445) (lf 1153030365653811212) (lf 15638241445) (lf 15638241445)) (node (lf 3342675) (lf 1153035867104346182) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13355786375) (lf 900803493189935128) (lf 13355786375) (lf 13355786375)) (node (lf 846771849111306380) (lf 7084369473998944649260) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 876619) (lf 1098969578946330662) (lf 876619) (lf 876619)) (node (lf 1657385143260282928) (lf 1153029266813255702) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 9597722761) (lf 1144008874291871788) (lf 9597722761) (lf 9597722761)) (node (lf 9002839869819446395028) (lf 9371954894725486215220) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 1071965573368102982) (lf 48934106488855) (lf 48934106488855)) (node (lf 208914457788476) (lf 135253889826896) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 118207768879239) (lf 954873085252239432) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564827) (lf 828747552983023628) (lf 1564827) (lf 1564827)) (node (lf 1585320401323098192) (lf 891787497708060680) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3326245) (lf 108857557303344) (lf 3326245) (lf 3326245))) (node (node (lf 11611185285) (lf 7822320290746845429784) (lf 11611185285) (lf 11611185285)) (node (lf 1630403) (lf 1130531059885998102) (lf 1630403) (lf 1630403)) (node (lf 7986798663) (lf 17181032462) (lf 7986798663) (lf 7986798663)) (node (lf 3375457) (lf 1153052360450097232) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204359) (lf 3408241) (lf 1204359) (lf 1204359)) (node (lf 15503646887) (lf 7379481341585722294300) (lf 15503646887) (lf 15503646887)) (node (lf 127008023060679) (lf 16845946950) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908937) (lf 1071934784022446094) (lf 1908937) (lf 1908937))) (node (node (lf 1122437) (lf 878296495806578716) (lf 1122437) (lf 1122437)) (node (lf 131404458746023) (lf 9371954890327439704108) (lf 131404458746023) (lf 131404458746023)) (node (lf 7449747471) (lf 130852286480432) (lf 7449747471) (lf 7449747471)) (node (lf 16443547829) (lf 127554489745446) (lf 16443547829) (lf 16443547829))) (node (node (lf 46731190509587) (lf 900818886352986164) (lf 46731190509587) (lf 46731190509587)) (node (lf 7010591510958326464662) (lf 9371954901322555981888) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348761) (lf 138004547862616) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248821441) (lf 17181884534) (lf 17248821441) (lf 17248821441))) (node (node (lf 48932092846089) (lf 1144031966183538774) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953559221) (lf 1130494775464869902) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 1153030365385375752) (lf 1892581) (lf 1892581)) (node (lf 3424567) (lf 882806687940509752) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (node (lf 127554490237064) (lf 7822284264148849655836) (lf 127554490237064) (lf 127554490237064)) (node (lf 57730333745223) (lf 828752501791981604) (lf 57730333745223) (lf 57730333745223)) (node (lf 909419) (lf 936830092259754004) (lf 909419) (lf 909419))) (node (node (lf 7453250302387237781643) (lf 963859940924637212) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308936883) (lf 7896071250339426730030) (lf 16308936883) (lf 16308936883)) (node (lf 102158438002440724053245970) (lf 1130534360702631992) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781975) (lf 108863999754296) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339658901) (lf 900819985864613942) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526455) (lf 828747552714588168) (lf 12953526455) (lf 12953526455)) (node (lf 1827027) (lf 1108016360619688046) (lf 1827027) (lf 1827027)) (node (lf 3178761) (lf 140748494929956) (lf 3178761) (lf 3178761))) (node (node (lf 1279072875734867988) (lf 6715389545532692463640) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 8523341871) (lf 140754333843470) (lf 8523341871) (lf 8523341871)) (node (lf 7852597349) (lf 6789077436038792790028) (lf 7852597349) (lf 7852597349)) (node (lf 3195205) (lf 8560226106682844512324) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1543577607) (lf 702645109250031640) (lf 1543577607) (lf 1543577607)) (node (lf 59926403964965) (lf 7379481350381815316524) (lf 59926403964965) (lf 59926403964965)) (node (lf 110514274869385) (lf 1130511269750145062) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976937) (lf 9076536757075279380502) (lf 7449976937) (lf 7449976937))) (node (node (lf 10537246853) (lf 819749693805658147) (lf 10537246853) (lf 10537246853)) (node (lf 99517816152213) (lf 7822284277342989189172) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632852) (lf 1130537660042870852) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443580601) (lf 17181474884) (lf 16443580601) (lf 16443580601))) (node (node (lf 3691192343) (lf 954868685058244672) (lf 3691192343) (lf 3691192343)) (node (lf 516157) (lf 1107970729612066824) (lf 516157) (lf 516157)) (node (lf 761885) (lf 108860778528776) (lf 761885) (lf 761885)) (node (lf 3522845) (lf 140748629147686) (lf 3522845) (lf 3522845))) (node (node (lf 352291) (lf 8264952076524132401176) (lf 352291) (lf 352291)) (node (lf 106115624304824) (lf 747682760361295894) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547845) (lf 6124994650483552600078) (lf 16443547845) (lf 16443547845)) (node (lf 3424599) (lf 140750776631366) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11208417415) (lf 954852741401444376) (lf 11208417415) (lf 11208417415)) (node (lf 8707709974640019669132) (lf 8264961094718503436332) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15906463941) (lf 140748629696550) (lf 15906463941) (lf 15906463941)) (node (lf 7986896979) (lf 1153035863883120662) (lf 7986896979) (lf 7986896979))) (node (node (lf 9530605704) (lf 864786796906020910) (lf 9530605704) (lf 9530605704)) (node (lf 31339772796967) (lf 9371810780636921724982) (lf 31339772796967) (lf 31339772796967)) (node (lf 12618104419557713788998) (lf 1130538759688732742) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 210015244697662) (lf 16375513176) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 819738705199775878) (lf 1008916274136809539) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 2056371) (lf 936833944040112140) (lf 2056371) (lf 2056371)) (node (lf 193520556769360) (lf 7305739390291907379208) (lf 193520556769360) (lf 193520556769360)) (node (lf 3260711) (lf 114355115524144) (lf 3260711) (lf 3260711))) (node (node (lf 15369281669) (lf 9371900836136794882072) (lf 15369281669) (lf 15369281669)) (node (lf 11953940565910847266882) (lf 1098963531296833558) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16577798375) (lf 6789149494732342476814) (lf 16577798375) (lf 16577798375)) (node (lf 3490145) (lf 140753326932056) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155653) (lf 3260771) (lf 1153052362060709992) (lf 155653)) (node (lf 1368103) (lf 6641602571436743295004) (lf 1368103) (lf 1368103)) (node (lf 15369674949) (lf 140754333909014) (lf 15369674949) (lf 15369674949)) (node (lf 16040911015) (lf 140747018207246) (lf 16040911015) (lf 16040911015))) (node (node (lf 1188963496369373188) (lf 963877532842246168) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 26941189316623) (lf 8265006130714777223212) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906513037) (lf 138001863180336) (lf 15906513037) (lf 15906513037)) (node (lf 9224480056519836713138) (lf 114360215797796) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13959790728) (lf 1008901980485435427) (lf 13959790728) (lf 13959790728)) (node (lf 30239992635415) (lf 9371900852629469298742) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116066455) (lf 1130531063778312272) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304358887647) (lf 134155988795496) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 963870385950048390) (lf 963886874261880899) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548349) (lf 1130534357749841932) (lf 1548349) (lf 1548349)) (node (lf 1153045214564942032) (lf 7674728314962298044424) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3375405) (lf 130849266401328) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335443) (lf 3277173) (lf 1335443) (lf 1335443)) (node (lf 11208532105) (lf 7084360458003596869660) (lf 11208532105) (lf 11208532105)) (node (lf 1035937878814244998) (lf 16846225512) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906726059) (lf 9932505108) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490135177) (lf 810733699330375708) (lf 13490135177) (lf 13490135177)) (node (lf 1071961176664260750) (lf 7896017207143898185774) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1504262754050588686) (lf 17181138992) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 13798732086116386390102) (lf 12348489776) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 29139004465157) (lf 963869282075697204) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653868811560468630) (lf 9371954905720602493000) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287234073) (lf 17181139032) (lf 53332287234073) (lf 53332287234073)) (node (lf 3219847) (lf 9076626836764408348708) (lf 3219847) (lf 3219847))) (node (node (lf 828746454143238280) (lf 6420169582758764707864) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12684992669) (lf 1130511268139532302) (lf 12684992669) (lf 12684992669)) (node (lf 1925351) (lf 1062924286098604040) (lf 1925351) (lf 1925351)) (node (lf 3506491) (lf 1071957873766629432) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074084997) (lf 3359103) (lf 11074084997) (lf 11074084997)) (node (lf 3154485291) (lf 7896107269240841109532) (lf 3154485291) (lf 3154485291)) (node (lf 44535120437257) (lf 1062939682415673380) (lf 44535120437257) (lf 44535120437257)) (node (lf 909359) (lf 101165136543766) (lf 909359) (lf 909359))) (node (node (lf 10537246859) (lf 1008892084880957468) (lf 10537246859) (lf 10537246859)) (node (lf 1482805) (lf 9371846805035894243374) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 1130512371275055172) (lf 14430134419) (lf 14430134419)) (node (lf 140204310323415) (lf 130854232637496) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 99516339626117) (lf 963877534855512118) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639129) (lf 1130512367248523272) (lf 12416639129) (lf 12416639129)) (node (lf 2056403) (lf 1152999579059339272) (lf 2056403) (lf 2056403)) (node (lf 3195149) (lf 828753596807315494) (lf 3195149) (lf 3195149))) (node (node (lf 990895282651873428) (lf 8264916047727113371672) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819292335) (lf 137998641790996) (lf 12819292335) (lf 12819292335)) (node (lf 7315693605) (lf 9395961868) (lf 7315693605) (lf 7315693605)) (node (lf 3293511) (lf 1098986069003272260) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764852231) (lf 783715955561054232) (lf 4764852231) (lf 4764852231)) (node (lf 90673421238059478307651620) (lf 6715425585324827770924) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912455598217) (lf 91269867700262) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449747505) (lf 1107967979624464406) (lf 7449747505) (lf 7449747505))) (node (node (lf 122891) (lf 900814494413422636) (lf 122891) (lf 122891)) (node (lf 134702591025301) (lf 7896107282434980642868) (lf 134702591025301) (lf 134702591025301)) (node (lf 990909030104334484) (lf 936857584546742342) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140753999036600) (lf 134153707094086) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 3691175943) (lf 1008911880586788928) (lf 3691175943) (lf 3691175943)) (node (lf 1564861) (lf 698139315498287116) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 135249057988616) (lf 14832803997) (lf 14832803997)) (node (lf 3490079) (lf 1107986671322202160) (lf 3490079) (lf 3490079))) (node (node (lf 1466531) (lf 8264961083723387158552) (lf 1466531) (lf 1466531)) (node (lf 140750441906360) (lf 1130511268676403222) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449944167) (lf 91268994875406) (lf 7449944167) (lf 7449944167)) (node (lf 3359067) (lf 1062963868517204048) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548883) (lf 3260777) (lf 548883) (lf 548883)) (node (lf 10847144907794593103878) (lf 7822194192156302082076) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5839069255) (lf 16845684774) (lf 5839069255) (lf 5839069255)) (node (lf 9076870068535266164902) (lf 7674737325460087685134) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1188989885655097348) (lf 1008913529116033048) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 61026049777679) (lf 8265042159511796252716) (lf 61026049777679) (lf 61026049777679)) (node (lf 990906280788394124) (lf 138002668585008) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 7852564533) (lf 130852890460196) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161191059) (lf 1144009971319988270) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 7896107289032050409536) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108003719927611542) (lf 1098992668690514000) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445881521099734106302) (lf 134156257230956) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 48929945346069) (lf 1008922877850550356) (lf 48929945346069) (lf 48929945346069)) (node (lf 532541) (lf 140754333827084) (lf 532541) (lf 532541)) (node (lf 827459) (lf 8781532959386884407304) (lf 827459) (lf 827459)) (node (lf 3408175) (lf 1062977062656868400) (lf 3408175) (lf 3408175)))) (node (node (node (lf 872488965) (lf 3277175) (lf 872488965) (lf 872488965)) (node (lf 15637733513) (lf 9371756723147742019612) (lf 15637733513) (lf 15637733513)) (node (lf 44535120453701) (lf 16510050422) (lf 44535120453701) (lf 44535120453701)) (node (lf 893035) (lf 127553281785876) (lf 893035) (lf 893035))) (node (node (lf 1006739467) (lf 864780749122306076) (lf 1006739467) (lf 1006739467)) (node (lf 3288719405) (lf 7379517380278345973806) (lf 3288719405) (lf 3288719405)) (node (lf 794705) (lf 1130512370469748792) (lf 794705) (lf 794705)) (node (lf 13798732086115580952630) (lf 15570108464) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 86321931657363) (lf 1008913530995081268) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953558553) (lf 698139315229851656) (lf 35737953558553) (lf 35737953558553)) (node (lf 680011) (lf 1130534363923857512) (lf 680011) (lf 680011)) (node (lf 3350935) (lf 1153029267752779812) (lf 3350935) (lf 3350935))) (node (node (lf 101165338640520) (lf 7379400274593406222360) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362592303) (lf 137998239465486) (lf 4362592303) (lf 4362592303)) (node (lf 1990891) (lf 140746615881736) (lf 1990891) (lf 1990891)) (node (lf 3408193) (lf 8560181070686570725444) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221601413) (lf 3473791) (lf 13221601413) (lf 13221601413)) (node (lf 11611234443) (lf 9371900838335818137628) (lf 11611234443) (lf 11611234443)) (node (lf 57730333810761) (lf 1130537657895387172) (lf 57730333810761) (lf 57730333810761)) (node (lf 140203773452463) (lf 10067050518) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10537246853) (lf 783720896249823267) (lf 10537246853) (lf 10537246853)) (node (lf 64324987412501) (lf 8265105211006091182126) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135158293) (lf 138001863344196) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577896681) (lf 108864805060676) (lf 16577896681) (lf 16577896681))) (node (node (lf 6641530511650192507012) (lf 1144014371850010678) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416622745) (lf 137997836812296) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956932425629850) (lf 7305586267904576503816) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162391) (lf 8781541983078813581350) (lf 3162391) (lf 3162391))) (node (node (lf 19193315342) (lf 7379481339386699038744) (lf 19193315342) (lf 19193315342)) (node (lf 11806208975238779568176) (lf 891797948303196180) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906709733) (lf 1153011673955860492) (lf 15906709733) (lf 15906709733)) (node (lf 3408207) (lf 936857580050448454) (lf 3408207) (lf 3408207)))) (node (node (node (lf 9597689991) (lf 878301993096364056) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125925) (lf 7896017206044386557996) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044945627757707400) (lf 1130533259983028262) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7047094321) (lf 828744800714293270) (lf 7047094321) (lf 7047094321))) (node (node (lf 11745222795) (lf 1008900880973791267) (lf 11745222795) (lf 11745222795)) (node (lf 6936804533563976614036) (lf 9371900851529957670964) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653250196) (lf 1044943975603830854) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056427) (lf 127557308317776) (lf 2056427) (lf 2056427))) (node (node (lf 100615582834835) (lf 1144019866924638272) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056381) (lf 747682759690207244) (lf 2056381) (lf 2056381)) (node (lf 17114587351) (lf 1153012773199069192) (lf 17114587351) (lf 17114587351)) (node (lf 3227941) (lf 107758045659184) (lf 3227941) (lf 3227941))) (node (node (lf 10773348923200854310916) (lf 7896071238244798824472) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 614467) (lf 85222218203158) (lf 614467) (lf 614467)) (node (lf 7986864231) (lf 129751902421006) (lf 7986864231) (lf 7986864231)) (node (lf 3490139) (lf 8707908152260916215888) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3457387) (lf 1204357) (lf 1204357)) (node (lf 11745419399) (lf 6641611578635998052380) (lf 11745419399) (lf 11745419399)) (node (lf 5839052807) (lf 13154607172) (lf 5839052807) (lf 5839052807)) (node (lf 15638257865) (lf 936826793724870670) (lf 15638257865) (lf 15638257865))) (node (node (lf 10268778631) (lf 1144021517937393688) (lf 10268778631) (lf 10268778631)) (node (lf 91277957943850287122137102) (lf 9371900847131911159852) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1062970472298741900) (lf 138004279394352) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16443662517) (lf 107763280150566) (lf 16443662517) (lf 16443662517))) (node (node (lf 1220629) (lf 864790095440904244) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 8265096213702441074752) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106603593) (lf 140751448268880) (lf 48934106603593) (lf 48934106603593)) (node (lf 17249067233) (lf 135255903092846) (lf 17249067233) (lf 17249067233))) (node (node (lf 31337759285257) (lf 1008923977362178134) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094009373) (lf 10403037198) (lf 4094009373) (lf 4094009373)) (node (lf 876611) (lf 8560181037701221892104) (lf 876611) (lf 876611)) (node (lf 3424565) (lf 140753461166128) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 15637880969) (lf 8264961085922410414108) (lf 15637880969) (lf 15637880969)) (node (lf 48933703852103) (lf 747687708499165220) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676909) (lf 17181081620) (lf 15906676909) (lf 15906676909))) (node (node (lf 9597722763) (lf 900827138327379996) (lf 9597722763) (lf 9597722763)) (node (lf 7717969971) (lf 9371765740242601426990) (lf 7717969971) (lf 7717969971)) (node (lf 1843409) (lf 1130531062167699512) (lf 1843409) (lf 1843409)) (node (lf 17114783975) (lf 16509747248) (lf 17114783975) (lf 17114783975))) (node (node (lf 117108525670547) (lf 864791194952532022) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416639157) (lf 747682759421771784) (lf 12416639157) (lf 12416639157)) (node (lf 1810635) (lf 1130537662727225452) (lf 1810635) (lf 1810635)) (node (lf 3514795) (lf 1071946878650351652) (lf 3514795) (lf 3514795))) (node (node (lf 1269899) (lf 9371648634557661675544) (lf 1269899) (lf 1269899)) (node (lf 516151) (lf 1107970730014720014) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 1153055654153191432) (lf 1990819) (lf 1990819)) (node (lf 3522881) (lf 9076689904751377694788) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7231862348606289805445) (lf 117660831105059) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1417261) (lf 6641611587432091074604) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877828) (lf 137999849750566) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 139654017663150) (lf 17181098006) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1286285) (lf 810742501865848876) (lf 1286285) (lf 1286285)) (node (lf 64324987297813) (lf 8264961099116549947444) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 1071964473856475204) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577798329) (lf 130855037943876) (lf 16577798329) (lf 16577798329))) (node (node (lf 7822230220957683957892) (lf 900825483422752832) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1581241) (lf 1130534357481406472) (lf 1581241) (lf 1581241)) (node (lf 6510321693) (lf 9127198728) (lf 6510321693) (lf 6510321693)) (node (lf 3391773) (lf 1062940778773020710) (lf 3391773) (lf 3391773))) (node (node (lf 1335331) (lf 9371729699350954491928) (lf 1335331) (lf 1335331)) (node (lf 1441187619047669808) (lf 1071941933398343700) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443613413) (lf 140746884317196) (lf 16443613413) (lf 16443613413)) (node (lf 3424597) (lf 1044943972181147718) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10134610055) (lf 900809545872900120) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877763674276) (lf 7379517379178834346028) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1925323) (lf 1130537658029604902) (lf 1925323) (lf 1925323)) (node (lf 1657384043480219696) (lf 891795195497594902) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 14026924173) (lf 810743593928343587) (lf 14026924173) (lf 14026924173)) (node (lf 9002857884217955877012) (lf 7379562420672666271798) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254295) (lf 1130534361642156102) (lf 65426915254295) (lf 65426915254295)) (node (lf 1711431637323710524) (lf 17181573200) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 118209782161559) (lf 963880277192015939) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056383) (lf 882790748511567884) (lf 2056383) (lf 2056383)) (node (lf 1585320401323098192) (lf 936823494652854280) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3162407) (lf 1071965570347876400) (lf 3162407) (lf 3162407))) (node (node (lf 15369347237) (lf 8265042148516679974936) (lf 15369347237) (lf 15369347237)) (node (lf 1663171) (lf 1130533258909286422) (lf 1663171) (lf 1663171)) (node (lf 7986798631) (lf 738668410120208398) (lf 7986798631) (lf 7986798631)) (node (lf 3408225) (lf 1153055658985029712) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (node (lf 100617059360903) (lf 7822203199355556839452) (lf 100617059360903) (lf 100617059360903)) (node (lf 118210990497927) (lf 13959913552) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925227) (lf 140747018534926) (lf 1925227) (lf 1925227))) (node (node (lf 13490004101) (lf 783715955829489692) (lf 13490004101) (lf 13490004101)) (node (lf 131403384938639) (lf 6715425586424339398702) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449698319) (lf 138004682096688) (lf 7449698319) (lf 7449698319)) (node (lf 16443416757) (lf 129753513033766) (lf 16443416757) (lf 16443416757))) (node (node (lf 15944596496389) (lf 900827139937992756) (lf 15944596496389) (lf 15944596496389)) (node (lf 9076653869361651925158) (lf 8265096218100487585864) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106505241) (lf 130852286480472) (lf 48934106505241) (lf 48934106505241)) (node (lf 141304291655872) (lf 747687704002871332) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 10330573028832560988180) (lf 1144037461594194016) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953559213) (lf 85221681004558) (lf 12953559213) (lf 12953559213)) (node (lf 1925349) (lf 936823495189987336) (lf 1925349) (lf 1925349)) (node (lf 3178809) (lf 1153029269094957112) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4630683653) (lf 3441021) (lf 4630683653) (lf 4630683653)) (node (lf 1044936279761125512) (lf 7896071240443822080028) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 48933166964745) (lf 882795697320525860) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449960495) (lf 1153035863748902932) (lf 7449960495) (lf 7449960495))) (node (node (lf 1155085) (lf 963856087936163868) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 8265006131814288850990) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 1107986673805738040) (lf 14430150867) (lf 14430150867)) (node (lf 16577781943) (lf 114361557975096) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525703317) (lf 900827140072210486) (lf 117108525703317) (lf 117108525703317)) (node (lf 106115288719513) (lf 1130504670667014152) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827019) (lf 1130538762373087342) (lf 1827019) (lf 1827019)) (node (lf 3211529) (lf 828753594659766310) (lf 3211529) (lf 3211529))) (node (node (lf 1279072875734867980) (lf 7084324427007554584600) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1040447) (lf 738675560972320788) (lf 1040447) (lf 1040447)) (node (lf 7047258181) (lf 7305586270103599759372) (lf 7047258181) (lf 7047258181)) (node (lf 3293509) (lf 1153035866970128452) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617319431) (lf 878287699444989976) (lf 2617319431) (lf 2617319431)) (node (lf 26941055082509) (lf 7822203208151649861676) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035271) (lf 891803996086911014) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449976913) (lf 747680004737122326) (lf 7449976913) (lf 7449976913))) (node (node (lf 11610988677) (lf 819749701120606252) (lf 11610988677) (lf 11610988677)) (node (lf 134702322573477) (lf 7896071253637961613364) (lf 134702322573477) (lf 134702322573477)) (node (lf 117112149942421) (lf 1107993270875504708) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248886969) (lf 114362497499206) (lf 17248886969) (lf 17248886969))) (node (node (lf 5838675991) (lf 954868679756505152) (lf 5838675991) (lf 5838675991)) (node (lf 499755) (lf 1130538755527983112) (lf 499755) (lf 499755)) (node (lf 15101305045) (lf 114358336749576) (lf 15101305045) (lf 15101305045)) (node (lf 3359007) (lf 1153051258119880742) (lf 3359007) (lf 3359007))) (node (node (lf 417827) (lf 9371756720948718764056) (lf 417827) (lf 417827)) (node (lf 1153027620231151800) (lf 1130494776001740822) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547813) (lf 6789077437138304417806) (lf 16443547813) (lf 16443547813)) (node (lf 3473751) (lf 8781695123058330501190) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13355901063) (lf 954846689523949592) (lf 13355901063) (lf 13355901063)) (node (lf 1062952877763625100) (lf 9371765739143089799212) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14832771269) (lf 140754334040102) (lf 14832771269) (lf 14832771269)) (node (lf 16577896691) (lf 140747555405846) (lf 16577896691) (lf 16577896691))) (node (node (lf 114358739894408) (lf 900815587817930787) (lf 114358739894408) (lf 114358739894408)) (node (lf 31339772796951) (lf 7896107283534492270646) (lf 31339772796951) (lf 31339772796951)) (node (lf 12617969311018801217558) (lf 140754334302278) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 210015244632126) (lf 16509747288) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 963853893275631750) (lf 1008916280780783688) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1400987) (lf 85221547114508) (lf 1400987) (lf 1400987)) (node (lf 141302345490641) (lf 7674674271766769500168) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309863) (lf 1044949469739221040) (lf 3309863) (lf 3309863))) (node (node (lf 99517413499013) (lf 8265105198911463276568) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953940559313576148996) (lf 1130537656955863062) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257863) (lf 747675609374965774) (lf 15638257863) (lf 15638257863)) (node (lf 3514795) (lf 1108016358136594520) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90119) (lf 3309923) (lf 90119) (lf 90119)) (node (lf 56628003266567) (lf 6715389547731715719196) (lf 56628003266567) (lf 56628003266567)) (node (lf 14295801989) (lf 11007123492) (lf 14295801989) (lf 14295801989)) (node (lf 16577781959) (lf 9076626824669780443150) (lf 16577781959) (lf 16577781959))) (node (node (lf 1188989884648439812) (lf 1008889885857439768) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 61026184060967) (lf 9371810775139363586092) (lf 61026184060967) (lf 61026184060967)) (node (lf 15906611397) (lf 108862053597232) (lf 15906611397) (lf 15906611397)) (node (lf 2007157) (lf 11006574628) (lf 2007157) (lf 2007157))) (node (node (lf 1543675923) (lf 1008901984982138926) (lf 1543675923) (lf 1543675923)) (node (lf 65424633258007) (lf 8265105215404137693238) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108007568553951430) (lf 1130533262801600592) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304358887615) (lf 135255500439656) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1253401) (lf 963886881576763476) (lf 1253401) (lf 1253401)) (node (lf 4362575925) (lf 1130537656284774412) (lf 4362575925) (lf 4362575925)) (node (lf 140752589668560) (lf 882780299661443080) (lf 140752589668560) (lf 140752589668560)) (node (lf 3391789) (lf 134148203937840) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597587) (lf 3162487) (lf 1597587) (lf 1597587)) (node (lf 15637733541) (lf 7379508363183486566428) (lf 15637733541) (lf 15637733541)) (node (lf 8486466154191170060422) (lf 15838961772) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943787) (lf 101165002326036) (lf 16040943787) (lf 16040943787))) (node (node (lf 1646729) (lf 878300893853155356) (lf 1646729) (lf 1646729)) (node (lf 1071961176664227982) (lf 8264952088618760306734) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1504262754050555918) (lf 882806692436803640) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 13798732086116386390070) (lf 13288128560) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 46731190509573) (lf 1008905279020367907) (lf 46731190509573) (lf 46731190509573)) (node (lf 1515577) (lf 9371954913417183887446) (lf 1515577) (lf 1515577)) (node (lf 12691760790363645214744) (lf 17181925464) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3260675) (lf 1153022670682914852) (lf 3260675) (lf 3260675))) (node (node (lf 84122707067016) (lf 6641530511643681980440) (lf 84122707067016) (lf 84122707067016)) (node (lf 864795044384964764) (lf 891797947900542990) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1990887) (lf 1071931485487562760) (lf 1990887) (lf 1990887)) (node (lf 3522875) (lf 1153052358839484472) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (node (lf 3154468875) (lf 8265042150715703230492) (lf 3154468875) (lf 3154468875)) (node (lf 57730333745221) (lf 1130533259848810532) (lf 57730333745221) (lf 57730333745221)) (node (lf 8523735147) (lf 107762206408726) (lf 8523735147) (lf 8523735147))) (node (node (lf 11610988683) (lf 1144003926019784732) (lf 11610988683) (lf 11610988683)) (node (lf 31339638579237) (lf 7896161322331974303790) (lf 31339638579237) (lf 31339638579237)) (node (lf 16309182611) (lf 936856485035114564) (lf 16309182611) (lf 16309182611)) (node (lf 140204310192311) (lf 134152767569976) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 117108525670533) (lf 1008906378532012067) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526453) (lf 936833943771676680) (lf 12953526453) (lf 12953526453)) (node (lf 1728667) (lf 81372987424776) (lf 1728667) (lf 1728667)) (node (lf 3244301) (lf 7305793449980110340134) (lf 3244301) (lf 3244301))) (node (node (lf 990895282651873420) (lf 9371720692151699734552) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17114325175) (lf 828747553519894548) (lf 17114325175) (lf 17114325175)) (node (lf 7852564549) (lf 129751768203276) (lf 7852564549) (lf 7852564549)) (node (lf 3342663) (lf 140750642413636) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617434119) (lf 810737553325326360) (lf 2617434119) (lf 2617434119)) (node (lf 90673421184014633310388236) (lf 7084360466799689891884) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128106595131529) (lf 137999850078246) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315726417) (lf 140747555078166) (lf 7315726417) (lf 7315726417))) (node (node (lf 3154239495) (lf 900814488306475052) (lf 3154239495) (lf 3154239495)) (node (lf 103915996881045) (lf 8265042163909842763828) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269653364884) (lf 1130517868967493702) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140753864818872) (lf 135253218738246) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 5838659591) (lf 1008911876090257472) (lf 5838659591) (lf 5838659591)) (node (lf 1548467) (lf 698140415009931276) (lf 1548467) (lf 1548467)) (node (lf 1810589) (lf 17180983304) (lf 1810589) (lf 1810589)) (node (lf 3522847) (lf 140749836845104) (lf 3522847) (lf 3522847))) (node (node (lf 1351717) (lf 9371765728147973521432) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 891797948437413910) (lf 1597507) (lf 1597507)) (node (lf 7986815079) (lf 9529851918) (lf 7986815079) (lf 7986815079)) (node (lf 3391835) (lf 1098992666073038928) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 7895981168451274506268) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6912811079) (lf 1269808) (lf 6912811079) (lf 6912811079)) (node (lf 1908841) (lf 891790797451083790) (lf 1908841) (lf 1908841))) (node (node (lf 10268778631) (lf 1143997876691820568) (lf 10268778631) (lf 10268778631)) (node (lf 91277957943850287122169894) (lf 9371846803936382615596) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062963874826322060) (lf 10402594864) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 7852433461) (lf 135250937036836) (lf 7852433461) (lf 7852433461))) (node (node (lf 12013723795) (lf 1144021519413788718) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730988573316399126) (lf 8265042170506912530496) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108007568553853078) (lf 1130537660848177232) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445881521099733975230) (lf 135255768875116) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 31337759301641) (lf 1144030864524427348) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094074925) (lf 698139315632504846) (lf 4094074925) (lf 4094074925)) (node (lf 827427) (lf 1153029265873731592) (lf 827427) (lf 827427)) (node (lf 3457327) (lf 1071984262045827120) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1409359877) (lf 3342711) (lf 1409359877) (lf 1409359877)) (node (lf 12416491657) (lf 7084369465202851627036) (lf 12416491657) (lf 12416491657)) (node (lf 48933166964805) (lf 16846340214) (lf 48933166964805) (lf 48933166964805)) (node (lf 893029) (lf 130851816718356) (lf 893029) (lf 893029))) (node (node (lf 2885787659) (lf 864776894858919964) (lf 2885787659) (lf 2885787659)) (node (lf 4362477615) (lf 7822239238048180518958) (lf 4362477615) (lf 4362477615)) (node (lf 6510223433) (lf 1130517868027969592) (lf 6510223433) (lf 6510223433)) (node (lf 17114783987) (lf 15838576688) (lf 17114783987) (lf 17114783987))) (node (node (lf 99516071190675) (lf 1144013272338382900) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953542169) (lf 10402988040) (lf 35737953542169) (lf 35737953542169)) (node (lf 190221686292554) (lf 1108013062084804712) (lf 190221686292554) (lf 190221686292554)) (node (lf 3416479) (lf 891802892078989348) (lf 3416479) (lf 3416479))) (node (node (lf 101165338624136) (lf 7822122132363240767512) (lf 101165338624136) (lf 101165338624136)) (node (lf 532543) (lf 1044920335231418382) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 8781695088973470040072) (lf 1925315) (lf 1925315)) (node (lf 3440961) (lf 8707755023276515573828) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074183301) (lf 3506559) (lf 11074183301) (lf 11074183301)) (node (lf 15772000427) (lf 8265105201110486532124) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852041) (lf 140748495478820) (lf 48933703852041) (lf 48933703852041)) (node (lf 139654017663206) (lf 127553416003606) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 11610988677) (lf 783720904101576748) (lf 11610988677) (lf 11610988677)) (node (lf 31339638464533) (lf 9371909855430677545006) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610181) (lf 1044942876092203076) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896633) (lf 114362363281476) (lf 16577896633) (lf 16577896633))) (node (node (lf 7822122132367603810436) (lf 1144014369366499382) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515701) (lf 1130531058946473992) (lf 1515701) (lf 1515701)) (node (lf 1810525) (lf 7674521149379438624776) (lf 1810525) (lf 1810525)) (node (lf 3277079) (lf 1153030367398641702) (lf 3277079) (lf 3277079))) (node (node (lf 19193643030) (lf 7822203197156533583896) (lf 19193643030) (lf 19193643030)) (node (lf 11806208975238779568176) (lf 1130512368053829652) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443580645) (lf 1153012773467504652) (lf 16443580645) (lf 16443580645)) (node (lf 3457359) (lf 8560226107782356140102) (lf 3457359) (lf 3457359)))) (node (node (node (lf 10134560903) (lf 864780748853870616) (lf 10134560903) (lf 10134560903)) (node (lf 130304812884133) (lf 8264952087519248678956) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044949476249747592) (lf 1071947981182058534) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1657385143260479568) (lf 8707691947592964833302) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 11745222791) (lf 1008900885470511148) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424759972) (lf 8265105214304626065460) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 1130531063107223622) (lf 1761367) (lf 1761367)) (node (lf 208914994790460) (lf 129756331606096) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 118207768879251) (lf 954873083104755784) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564851) (lf 1130494775330652172) (lf 1564851) (lf 1564851)) (node (lf 139653010940118) (lf 828737101985349640) (lf 139653010940118) (lf 139653010940118)) (node (lf 3260709) (lf 1071964470836232240) (lf 3260709) (lf 3260709))) (node (node (lf 10773348927598900822020) (lf 8265006119719660945432) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 680003) (lf 137998776336406) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 130851414065166) (lf 7449927751) (lf 7449927751)) (node (lf 3539291) (lf 8781695128555888640080) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 15503581351) (lf 6715398554930970476572) (lf 15503581351) (lf 15503581351)) (node (lf 56630687883271) (lf 16845930564) (lf 56630687883271) (lf 56630687883271)) (node (lf 15638241481) (lf 8560226076996030562318) (lf 15638241481) (lf 15638241481))) (node (node (lf 110511187370119) (lf 774708756574732316) (lf 110511187370119) (lf 110511187370119)) (node (lf 91277957943849737030778894) (lf 8265105209906579554348) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7449747527) (lf 129752774836272) (lf 7449747527) (lf 7449747527)) (node (lf 134706483601589) (lf 114360350015526) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 15944596496403) (lf 878307492533633076) (lf 15944596496403) (lf 15944596496403)) (node (lf 100617327796375) (lf 9371900858127027437632) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106603545) (lf 140754334384208) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249067201) (lf 17181818990) (lf 17249067201) (lf 17249067201))) (node (node (lf 48929945329673) (lf 1144031964036055126) (lf 48929945329673) (lf 48929945329673)) (node (lf 499757) (lf 738675560569667598) (lf 499757) (lf 499757)) (node (lf 942147) (lf 8707754990291166740488) (lf 942147) (lf 942147)) (node (lf 3359031) (lf 140753998102576) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483134469) (lf 3375485) (lf 2483134469) (lf 2483134469)) (node (lf 101166211170440) (lf 9371765730346996776988) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729796874311) (lf 1130494776941264932) (lf 57729796874311) (lf 57729796874311)) (node (lf 130307833233580) (lf 828743699055116308) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 11476787339) (lf 954852741669879836) (lf 11476787339) (lf 11476787339)) (node (lf 12282405043) (lf 7379562416274619760686) (lf 12282405043) (lf 12282405043)) (node (lf 15101206729) (lf 1130533261190987832) (lf 15101206729) (lf 15101206729)) (node (lf 17114783959) (lf 2097200) (lf 17114783959) (lf 17114783959))) (node (node (lf 117110136283283) (lf 878307492667850806) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107974297) (lf 1130494775062216712) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056413) (lf 140754334613612) (lf 2056413) (lf 2056413)) (node (lf 3547567) (lf 1098968476817227812) (lf 3547567) (lf 3547567))) (node (node (lf 1286173) (lf 6420241640352802766872) (lf 1286173) (lf 1286173)) (node (lf 8523341879) (lf 1130538755930636302) (lf 8523341879) (lf 8523341879)) (node (lf 8929278100447367282850) (lf 639588118806249484) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3547567) (lf 1153030369411907652) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 139651063988259) (lf 1105927) (lf 1105927)) (node (lf 26941055131661) (lf 6715398563727063498796) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455614661) (lf 1130504672680280102) (lf 114912455614661) (lf 114912455614661)) (node (lf 139654017630382) (lf 6125057705276382412822) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1417357) (lf 810742495423397932) (lf 1417357) (lf 1417357)) (node (lf 93089501971846011145191444) (lf 9371765743541136310324) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400632900) (lf 1130534361507938372) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17248985321) (lf 134153572876356) (lf 17248985321) (lf 17248985321))) (node (node (lf 7822230220957885309060) (lf 900827140743299136) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953526425) (lf 1098963530357309448) (lf 12953526425) (lf 12953526425)) (node (lf 761941) (lf 101164197019656) (lf 761941) (lf 761941)) (node (lf 3440925) (lf 1098969576328855590) (lf 3440925) (lf 3440925))) (node (node (lf 303139) (lf 7084360455804573614104) (lf 303139) (lf 303139)) (node (lf 1441187618913452080) (lf 1098963531162615828) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15906676933) (lf 1153051256375050252) (lf 15906676933) (lf 15906676933)) (node (lf 3359063) (lf 1062958370959065158) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11208351879) (lf 900803493190197272) (lf 11208351879) (lf 11208351879)) (node (lf 1062944631225090188) (lf 7822239236948668891180) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1663115) (lf 1107976778201088038) (lf 1663115) (lf 1663115)) (node (lf 7986913395) (lf 1153030366324899862) (lf 7986913395) (lf 7986913395))) (node (node (lf 14026924169) (lf 810743601377476654) (lf 14026924169) (lf 14026924169)) (node (lf 9002857885867424645268) (lf 7822284278442500816950) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426781003799) (lf 1098987171132375110) (lf 65426781003799) (lf 65426781003799)) (node (lf 2089087) (lf 15570108504) (lf 2089087) (lf 2089087))) (node (node (lf 118209782145171) (lf 963880284506996808) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466539) (lf 891797947766325260) (lf 1466539) (lf 1466539)) (node (lf 193520556802136) (lf 74772696662024) (lf 193520556802136) (lf 193520556802136)) (node (lf 3211559) (lf 1107994367903711280) (lf 3211559) (lf 3211559))) (node (node (lf 12148056197) (lf 9371846792941266337816) (lf 12148056197) (lf 12148056197)) (node (lf 1728707) (lf 1071941933532561430) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 8560027918612425900046) (lf 6912794663) (lf 6912794663)) (node (lf 3440993) (lf 1062977062656868440) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 7895990175650529263644) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023044231) (lf 1269848) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315742795) (lf 82473304375316) (lf 7315742795) (lf 7315742795))) (node (node (lf 10268778629) (lf 783712101566103580) (lf 10268778629) (lf 10268778629)) (node (lf 855780147877691534) (lf 7084360467899201519662) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7449665551) (lf 138005084799024) (lf 7449665551) (lf 7449665551)) (node (lf 1103514964915290292) (lf 130853024677926) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 29139004497941) (lf 954862087988478004) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925142) (lf 9371900862525073948744) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332425) (lf 138004682096728) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162371) (lf 1153012775078117412) (lf 3162371) (lf 3162371))) (node (node (lf 84122774184073) (lf 1144037459110920259) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559197) (lf 828747553117241358) (lf 12953559197) (lf 12953559197)) (node (lf 1990885) (lf 8560226073697495678984) (lf 1990885) (lf 1990885)) (node (lf 3211577) (lf 891813887195267128) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4630814725) (lf 3473789) (lf 4630814725) (lf 4630814725)) (node (lf 127555698213000) (lf 8265006121918684200988) (lf 127555698213000) (lf 127555698213000)) (node (lf 57729259986953) (lf 891802896575283236) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927727) (lf 140747421188116) (lf 7449927727) (lf 7449927727))) (node (node (lf 24740957888517) (lf 963877533110681628) (lf 24740957888517) (lf 24740957888517)) (node (lf 16308953267) (lf 9371810776238875213870) (lf 16308953267) (lf 16308953267)) (node (lf 16309199059) (lf 1130538758749208632) (lf 16309199059) (lf 16309199059)) (node (lf 16577650871) (lf 12348751928) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516071190661) (lf 954863187500105782) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953526455) (lf 882790748243132424) (lf 12953526455) (lf 12953526455)) (node (lf 2056415) (lf 140754334629998) (lf 2056415) (lf 2056415)) (node (lf 3293449) (lf 91265371078694) (lf 3293449) (lf 3293449))) (node (node (lf 10478164998020038557708) (lf 7379472332187444281368) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12953575607) (lf 747682760227078164) (lf 12953575607) (lf 12953575607)) (node (lf 7047258149) (lf 1153003977374351372) (lf 7047258149) (lf 7047258149)) (node (lf 3342661) (lf 1044942872669519940) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764803079) (lf 774702701744513048) (lf 4764803079) (lf 4764803079)) (node (lf 59926672416805) (lf 7895990184446622285868) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912455614601) (lf 1130512369261789222) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976881) (lf 828744798566744086) (lf 7449976881) (lf 7449976881))) (node (node (lf 11611119757) (lf 864785690750451747) (lf 11611119757) (lf 11611119757)) (node (lf 134702322573461) (lf 8265006135112823734324) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510330671253) (lf 1130538759554515012) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153056760913526968) (lf 13288276038) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 47832447000599) (lf 954870336271843392) (lf 47832447000599) (lf 47832447000599)) (node (lf 516139) (lf 140747891343368) (lf 516139) (lf 516139)) (node (lf 1843421) (lf 9127526408) (lf 1843421) (lf 1843421)) (node (lf 3408159) (lf 882806686598234160) (lf 3408159) (lf 3408159))) (node (node (lf 1351843) (lf 7084369463003828371480) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151800) (lf 85222217875478) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369543845) (lf 9076473702282449567758) (lf 15369543845) (lf 15369543845)) (node (lf 3178841) (lf 1153052359779008582) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13356032135) (lf 954870333587488792) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 7379562415175108132908) (lf 1433647) (lf 1433647)) (node (lf 15906513093) (lf 101165472088112) (lf 15906513093) (lf 15906513093)) (node (lf 16443662547) (lf 11006246948) (lf 16443662547) (lf 16443662547))) (node (node (lf 114358739894408) (lf 900815593925050414) (lf 114358739894408) (lf 114358739894408)) (node (lf 31339772698647) (lf 8265042165009354391606) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419557713788950) (lf 114359611883600) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1720444884563640382) (lf 2097240) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 963870386017198226) (lf 1144024264971190339) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 2056363) (lf 1044920335097200652) (lf 2056363) (lf 2056363)) (node (lf 141302345474257) (lf 828737104132898824) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326247) (lf 1062963868517138480) (lf 3326247) (lf 3326247))) (node (node (lf 125906229502117) (lf 9371909843336049639448) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 1107970730551590934) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 9076545759876487626766) (lf 15638257831) (lf 15638257831)) (node (lf 3539297) (lf 140753461166168) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 548871) (lf 3178857) (lf 548871) (lf 548871)) (node (lf 10846928735012479320070) (lf 7084324429206577840156) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412670170696942895236) (lf 16845668388) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 882783598196326414) (lf 16577781927) (lf 16577781927))) (node (node (lf 9740205143286557491204) (lf 1008895936929988632) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 61026184060943) (lf 7822320301741961707564) (lf 61026184060943) (lf 61026184060943)) (node (lf 15906414733) (lf 138001997414448) (lf 15906414733) (lf 15906414733)) (node (lf 7852679253) (lf 127554355527716) (lf 7852679253) (lf 7852679253))) (node (node (lf 10134659219) (lf 1008901980485607470) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 9371954895824997842998) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917328870719638) (lf 1071971070926241872) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140203773386943) (lf 17181769832) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 13745439023113) (lf 1008922875703066708) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575917) (lf 1107970729880502284) (lf 4362575917) (lf 4362575917)) (node (lf 140752589652176) (lf 8560172030501967134728) (lf 140752589652176) (lf 140752589652176)) (node (lf 3457325) (lf 135247849783344) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7158066364012550996100) (lf 3211639) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416508041) (lf 7822230220953321111580) (lf 12416508041) (lf 12416508041)) (node (lf 1035945575395639430) (lf 15973179502) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9224444023324234301610) (lf 114359142055956) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13490135177) (lf 819744752848519196) (lf 13490135177) (lf 13490135177)) (node (lf 8781505959233624260750) (lf 9371756733043346669614) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 1130511270958104632) (lf 1712209) (lf 1712209)) (node (lf 13798732086116386258998) (lf 13959299120) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 46732801187861) (lf 1008905283517022260) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953558581) (lf 698134917183275016) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691792317210438467608) (lf 1130533264412213352) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3293443) (lf 7305793448880598712356) (lf 3293443) (lf 3293443))) (node (node (lf 101165338640532) (lf 6715317487938654404632) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564735) (lf 936833944174329870) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 1098953083654438920) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 7674737355146901635140) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3408255) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 9371846795140289593372) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933166948361) (lf 1071946881670430756) (lf 48933166948361) (lf 48933166948361)) (node (lf 8523735087) (lf 108861718052886) (lf 8523735087) (lf 8523735087))) (node (node (lf 1155211) (lf 1144000075715338268) (lf 1155211) (lf 1155211)) (node (lf 64325255864371) (lf 8265096203806836424750) (lf 64325255864371) (lf 64325255864371)) (node (lf 1744981) (lf 1130517868833275972) (lf 1744981) (lf 1744981)) (node (lf 9372058511608756486326) (lf 135252279214136) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 117110136348821) (lf 1008906383028650038) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115288703129) (lf 1130517864806744072) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056395) (lf 1153002877594271752) (lf 2056395) (lf 2056395)) (node (lf 3293453) (lf 882796792335859750) (lf 3293453) (lf 3293453))) (node (node (lf 8117414155484147122316) (lf 6641611576436974796824) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114325167) (lf 882790749048438804) (lf 17114325167) (lf 17114325167)) (node (lf 7852564517) (lf 135249326424076) (lf 7852564517) (lf 7852564517)) (node (lf 3457353) (lf 8781695121958818873412) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4764917767) (lf 819744752580083736) (lf 4764917767) (lf 4764917767)) (node (lf 90673421238059478307651596) (lf 7379508371979579588652) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044949476249747652) (lf 1044926383417786406) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315726385) (lf 7305739397988488773654) (lf 7315726385) (lf 7315726385))) (node (node (lf 122887) (lf 954857684640038947) (lf 122887) (lf 122887)) (node (lf 134702859460757) (lf 9371846808334429126708) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098995421161226388) (lf 108862053744710) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2089211) (lf 17181491270) (lf 2089211) (lf 2089211))) (node (node (lf 5838921751) (lf 1008913531800387648) (lf 5838921751) (lf 5838921751)) (node (lf 1548459) (lf 10403020812) (lf 1548459) (lf 1548459)) (node (lf 15101321431) (lf 1153011673687425032) (lf 15101321431) (lf 15101321431)) (node (lf 3178789) (lf 891820483057057840) (lf 3178789) (lf 3178789))) (node (node (lf 10773132750418740527108) (lf 7379562404179991855128) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 565315) (lf 1130512368188047382) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 108861181181966) (lf 7047274567) (lf 7047274567)) (node (lf 3440987) (lf 1107999865461997648) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 8264916049926136627228) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4899528711) (lf 2056240) (lf 4899528711) (lf 4899528711)) (node (lf 1621353597059760200) (lf 8560181040999756775438) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1122439) (lf 1144003925751349272) (lf 1122439) (lf 1122439)) (node (lf 91277957880799342247591950) (lf 7896161321232462676012) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1062970472298791052) (lf 16845045808) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 13724904574675183108148) (lf 17181212708) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14161207443) (lf 819754099167117364) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 9371846814931498893376) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 1107999867945271376) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099197104318) (lf 17181802604) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 48929945346057) (lf 1144030862041055299) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094074909) (lf 698140415144149006) (lf 4094074909) (lf 4094074909)) (node (lf 942183) (lf 7674737322161552801800) (lf 942183) (lf 942183)) (node (lf 3506479) (lf 1071986461069115440) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (node (lf 15637880997) (lf 7379517370382741323804) (lf 15637880997) (lf 15637880997)) (node (lf 57729259987013) (lf 2097307) (lf 57729259987013) (lf 57729259987013)) (node (lf 892973) (lf 134150351650836) (lf 892973) (lf 892973))) (node (node (lf 5033271307) (lf 878307490923020316) (lf 5033271307) (lf 5033271307)) (node (lf 4362477613) (lf 7896026214343152943150) (lf 4362477613) (lf 4362477613)) (node (lf 15101206729) (lf 101165472350264) (lf 15101206729) (lf 15101206729)) (node (lf 16577880279) (lf 15972810800) (lf 16577880279) (lf 16577880279))) (node (node (lf 117108257235091) (lf 1144013269854871604) (lf 117108257235091) (lf 117108257235091)) (node (lf 1405154423445291032) (lf 738675560167014408) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1827037) (lf 1130538761970434152) (lf 1827037) (lf 1827037)) (node (lf 3449251) (lf 1153030367264423972) (lf 3449251) (lf 3449251))) (node (node (lf 1286299) (lf 7895909108658213191704) (lf 1286299) (lf 1286299)) (node (lf 8523358271) (lf 1071941932995690510) (lf 8523358271) (lf 8523358271)) (node (lf 1925283) (lf 1153051256106614792) (lf 1925283) (lf 1925283)) (node (lf 3473729) (lf 8781541999571487998020) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221666949) (lf 3539327) (lf 13221666949) (lf 13221666949)) (node (lf 11745452171) (lf 9371909845535072895004) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874249) (lf 140754334023716) (lf 57729796874249) (lf 57729796874249)) (node (lf 1144045712696983726) (lf 130851950936086) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1155205) (lf 878297596391964716) (lf 1155205) (lf 1155205)) (node (lf 64325255864357) (lf 9371954891426951331886) (lf 64325255864357) (lf 64325255864357)) (node (lf 48933972254741) (lf 1130531062973005892) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249001705) (lf 13154058308) (lf 17249001705) (lf 17249001705))) (node (node (lf 7822230220957885309074) (lf 1144021519950659638) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416622745) (lf 1130533257969762312) (lf 12416622745) (lf 12416622745)) (node (lf 6510321749) (lf 675614716802023432) (lf 6510321749) (lf 6510321749)) (node (lf 3424537) (lf 936839987864404006) (lf 3424537) (lf 3424537))) (node (node (lf 19193643022) (lf 7895990173451506008088) (lf 19193643022) (lf 19193643022)) (node (lf 1441187619047702584) (lf 936833944576983060) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241477) (lf 140746883989516) (lf 15638241477) (lf 15638241477)) (node (lf 3539279) (lf 8781587036667273412678) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11208302727) (lf 864774695835664408) (lf 11208302727) (lf 11208302727)) (node (lf 130303739076749) (lf 9371756731943835041836) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249731208) (lf 1130534359494672422) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1657385143260479536) (lf 1153022669743390742) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 95667109314694) (lf 1008900880973979692) (lf 95667109314694) (lf 95667109314694)) (node (lf 9002857885867424759956) (lf 9371909858729212428340) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254343) (lf 1130533262130511942) (lf 65426915254343) (lf 65426915254343)) (node (lf 208914994659388) (lf 130855843250256) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 100615582834823) (lf 954873077803057219) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564843) (lf 85221546786828) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 882780298319101960) (lf 1843297) (lf 1843297)) (node (lf 3309861) (lf 140750642249776) (lf 3309861) (lf 3309861))) (node (node (lf 12148121765) (lf 9371810764144247308312) (lf 12148121765) (lf 12148121765)) (node (lf 1614019) (lf 1044920335768289302) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 135249460641806) (lf 7449927719) (lf 7449927719)) (node (lf 3318163) (lf 8781713142954398154832) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 1597573) (lf 1597573)) (node (lf 12282290311) (lf 7084333436405832597532) (lf 12282290311) (lf 12282290311)) (node (lf 98531217821732469624815622) (lf 13288824902) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908965) (lf 1044913185855569934) (lf 1908965) (lf 1908965))) (node (node (lf 10268778629) (lf 774704902311346204) (lf 10268778629) (lf 10268778629)) (node (lf 131403384971431) (lf 9371909854331165917228) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436399631) (lf 138004547862576) (lf 5436399631) (lf 5436399631)) (node (lf 16443547861) (lf 11140792358) (lf 16443547861) (lf 16443547861))) (node (node (lf 29139004465171) (lf 900818892459933748) (lf 29139004465171) (lf 29139004465171)) (node (lf 135801968320663) (lf 8265105220901695832128) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348809) (lf 127553751547992) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304358772929) (lf 135256305746036) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 48932092846101) (lf 1144031961552699459) (lf 48932092846101) (lf 48932092846101)) (node (lf 499741) (lf 747682759824424974) (lf 499741) (lf 499741)) (node (lf 106994141370981130044981282) (lf 8781541966586139164680) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408183) (lf 7305793459875714990136) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630618117) (lf 3391869) (lf 4630618117) (lf 4630618117)) (node (lf 127555698213028) (lf 7379562406379015110684) (lf 127555698213028) (lf 127555698213028)) (node (lf 44535120453641) (lf 90170355744804) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 81369766428692) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 954848888547205148) (lf 13624270987) (lf 13624270987)) (node (lf 12148170899) (lf 7822284274044454305838) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 1071957876786708536) (lf 5839167571) (lf 5839167571)) (node (lf 17114783927) (lf 107764488110136) (lf 17114783927) (lf 17114783927))) (node (node (lf 86321931657349) (lf 900819985864507427) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416639157) (lf 137997836484616) (lf 12416639157) (lf 12416639157)) (node (lf 1810587) (lf 1130537662861443182) (lf 1810587) (lf 1810587)) (node (lf 3383707) (lf 1107975676206186532) (lf 3383707) (lf 3383707))) (node (node (lf 1279055281468375052) (lf 6641602569237720039448) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 516143) (lf 140747891392526) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 1152999579327774732) (lf 7315726437) (lf 7315726437)) (node (lf 3178821) (lf 936856480538820676) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1006706695) (lf 734172511369134104) (lf 1006706695) (lf 1006706695)) (node (lf 24741897609229) (lf 7084333445201925619756) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595147973) (lf 882796796832153638) (lf 128106595147973) (lf 128106595147973)) (node (lf 1144045712696983726) (lf 6789140491931134230550) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 95118293049477) (lf 878300894926897196) (lf 95118293049477) (lf 95118293049477)) (node (lf 93091568025198314593337364) (lf 7379562419573154644020) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762089264516544363790356) (lf 1098986071620747332) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17248985273) (lf 135253084520516) (lf 17248985273) (lf 17248985273))) (node (node (lf 1237015) (lf 954868679756480547) (lf 1237015) (lf 1237015)) (node (lf 1515673) (lf 1130537656016338952) (lf 1515673) (lf 1515673)) (node (lf 6241820701) (lf 107761266884616) (lf 6241820701) (lf 6241820701)) (node (lf 3490077) (lf 1107976775717814310) (lf 3490077) (lf 3490077))) (node (node (lf 319523) (lf 7379508360984463310872) (lf 319523) (lf 319523)) (node (lf 141300197744825) (lf 140754333892628) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676901) (lf 1153055654421626892) (lf 15906676901) (lf 15906676901)) (node (lf 3408215) (lf 1071965570348023878) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13355835527) (lf 900827138058944536) (lf 13355835527) (lf 13355835527)) (node (lf 1062952877763674252) (lf 7896026213243641315372) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14027415749) (lf 1130538757541249062) (lf 14027415749) (lf 14027415749)) (node (lf 7852679219) (lf 936831191771381782) (lf 7852679219) (lf 7852679219))) (node (node (lf 14026907785) (lf 819750800632234030) (lf 14026907785) (lf 14026907785)) (node (lf 1499191) (lf 8265006136212335362102) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 1107994370387132486) (lf 65426780905495) (lf 65426780905495)) (node (lf 210015244697710) (lf 15972810840) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 118209782145159) (lf 1008916274136809507) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466523) (lf 1130512367516958732) (lf 1466523) (lf 1466523)) (node (lf 193520556802128) (lf 140746615554056) (lf 193520556802128) (lf 193520556802128)) (node (lf 3227943) (lf 140750776483888) (lf 3227943) (lf 3227943))) (node (node (lf 15369412773) (lf 8265096191712208519192) (lf 15369412773) (lf 15369412773)) (node (lf 1613893) (lf 1130534358420930582) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 8781388847497343172622) (lf 16040927463) (lf 16040927463)) (node (lf 3473761) (lf 1099008059235991640) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204363) (lf 3178869) (lf 1204363) (lf 1204363)) (node (lf 8486322024707295297670) (lf 8264925057125391384604) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575462789314) (lf 2056280) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 13355938164705535279146) (lf 675621311187435540) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 110511187370117) (lf 878297595318222876) (lf 110511187370117) (lf 110511187370117)) (node (lf 1071961176664260774) (lf 7379508373079091216430) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1504262754050588742) (lf 135250333057072) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 2023543) (lf 135251071254566) (lf 2023543) (lf 2023543))) (node (node (lf 46731190542357) (lf 954862082686738484) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076626847213796245654) (lf 8265105225299742343240) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332377) (lf 138005084799064) (lf 53332287332377) (lf 53332287332377)) (node (lf 3187075) (lf 90165859450916) (lf 3187075) (lf 3187075))) (node (node (lf 101715094462613) (lf 1144037463741677664) (lf 101715094462613) (lf 101715094462613)) (node (lf 12685058221) (lf 1130504671069667342) (lf 12685058221) (lf 12685058221)) (node (lf 1876163) (lf 1153035862943596552) (lf 1876163) (lf 1876163)) (node (lf 3359035) (lf 936849883469054008) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9463472261) (lf 3506557) (lf 9463472261) (lf 9463472261)) (node (lf 127555698196616) (lf 9371810766343270563868) (lf 127555698196616) (lf 127555698196616)) (node (lf 48933703852101) (lf 1130512369127571492) (lf 48933703852101) (lf 48933703852101)) (node (lf 1040495) (lf 1153055654958497812) (lf 1040495) (lf 1040495))) (node (node (lf 1206988890263601156) (lf 1008892084880695324) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 16308920467) (lf 7896107279136445759534) (lf 16308920467) (lf 16308920467)) (node (lf 14295916691) (lf 140749837656120) (lf 14295916691) (lf 14295916691)) (node (lf 140204310421719) (lf 127555697705016) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 117108257235077) (lf 954863182198366262) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416639129) (lf 1130511267736879112) (lf 12416639129) (lf 12416639129)) (node (lf 1826971) (lf 140754334679156) (lf 1826971) (lf 1826971)) (node (lf 3326217) (lf 1107976775717486630) (lf 3326217) (lf 3326217))) (node (node (lf 846763051944411276) (lf 7822194189957278826520) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575599) (lf 1130494775867523092) (lf 12953575599) (lf 12953575599)) (node (lf 7852630117) (lf 90169349013516) (lf 7852630117) (lf 7852630117)) (node (lf 3162439) (lf 1062957271447437380) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1543626759) (lf 774708756306296856) (lf 1543626759) (lf 1543626759)) (node (lf 59926672416781) (lf 8264925065921484406828) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595147913) (lf 936839992360697894) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449944145) (lf 891795194289455126) (lf 7449944145) (lf 7449944145))) (node (node (lf 1171471) (lf 864785697394393132) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 9371810779537410097204) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470204565) (lf 140750642962500) (lf 134704470204565) (lf 134704470204565)) (node (lf 140753999134904) (lf 127556637229126) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 3691175955) (lf 963875879145463872) (lf 3691175955) (lf 3691175955)) (node (lf 417835) (lf 140754333794312) (lf 417835) (lf 417835)) (node (lf 15101304989) (lf 127552476479496) (lf 15101304989) (lf 15101304989)) (node (lf 3440927) (lf 891813885987192880) (lf 3440927) (lf 3440927))) (node (node (lf 1368227) (lf 7379517368183718068248) (lf 1368227) (lf 1368227)) (node (lf 140750441922748) (lf 1130504671606538262) (lf 140750441922748) (lf 140750441922748)) (node (lf 9003074085041038983332) (lf 1153003977508569102) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211609) (lf 1153055658313941062) (lf 3211609) (lf 3211609)))) (node (node (node (lf 7305658333200028598407) (lf 963859940656201752) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941189349415) (lf 7822284272944942678060) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027366541) (lf 138001057775664) (lf 14027366541) (lf 14027366541)) (node (lf 16443662515) (lf 101166076067876) (lf 16443662515) (lf 16443662515))) (node (node (lf 13959807116) (lf 900815587818102830) (lf 13959807116) (lf 13959807116)) (node (lf 65424767508519) (lf 9371846809433940754486) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804653068487) (lf 138002668650576) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304358953199) (lf 129757942218856) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 7896026202252887867526) (lf 1144024269602144328) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056347) (lf 1062934733606715404) (lf 2056347) (lf 2056347)) (node (lf 123709958095056) (lf 1153022668803866632) (lf 123709958095056) (lf 123709958095056)) (node (lf 3162411) (lf 1071971067906097200) (lf 3162411) (lf 3162411))) (node (node (lf 125905692565637) (lf 9371954879332323426328) (lf 125905692565637) (lf 125905692565637)) (node (lf 11953940565910645915652) (lf 1130538756467507222) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577847527) (lf 1153012773601722382) (lf 16577847527) (lf 16577847527)) (node (lf 3162467) (lf 140753863868504) (lf 3162467) (lf 3162467)))))))
set_option maxRecDepth 524288 in
private def p30592 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17fc36385ab0cad460e8898806a3030a14105511d87ce171426683fc8a1b0fc422c911c8a17142c29c850ca15301f4854517f897614222ecc67b0bb216d28bec4cf07f940e61f79038a2eb0c1c8ba517b8be213dc20b5179a2b20174406873d810e0c863f7873c863f0c7c1b68320a2eb075c8ba51778026003c0bc51758bd20194106441f87e2107a3a6c1d7020a062417e820d02d21de440a874c85eb01dc21142f185ea0d9417851738df245c681181cca2df156c8b6c5670afd45ae09d856309c945a6257915ca2cf165c35188011066209a8b2c38b072a2992714c5350a5e0f143864181830238940ca8ebc8303064c0cc8e2882fb060400c817ca1c31adc8705163875a43c28b0d1611c523af40c48e4aa2c3458471281911c3945860cb818b1c85457e083814aa2bb156c2bf515b907a1e1e40e8786a2b3179c307515784860a428aac5dd0401136e26d854a906f0a4441b88390f15454e1e18318a2a316cc013514f820e05ea8a6c6e70ca5203e3d3880ea297175483f41eb83aa00d413081ea9eff041c0a84f7d8c7e3e4a7bdcf7d1efe19647bd511b86c2446c41a514983be087e303821ea28f1c642c25145877e428a2c3c35307c116162c3852f0b09450e42787a586c21ed43d2514190921e664178798838b06bc0e2513f8e0a0efc32744bd897a1a0a410c833104144f637f864ca27707841258026a2730bfc1065137877e0f6289ac27d0ca144ce1f48069082d44c63b68823902a208a897c04f029944b60ef86030b6944ae10691298caa1ce2893c7030ca5449604287698ed2448e419873aa2431954403511f810a1efe3df88310e711f4e41787d2a23b011420346818b6a1ba4340854aa23721143cf511987560f32396c8370e5a445e3f98574a22b0e2c37643fb87ce0fea889c8310f7d444629b85490915443e00280bea21b07540f5510b853a1942884c2130ca1441e1c886eca2031ba4880510587ce16ec22083fa81830304881c7450ed5440633e854aa1ff16ec222860ea1fb041c0a650f1a1e215d287dc5610802122a87cc6e70ad61b1438650f7876605640e650f5876e03a40e750d78756435a879c57721e30f44877c7f90ff61ec2391c5690e4543b62a7851d0ae11c8e373871707821c3a1f1c72f0ebd05562ba84d10371053e0a7801302a90f861f1836307c11c8600687230e41109e03d8426a1d71b9c356870d0a721a0a874c57721cf1bec872d0210fe11d3e417874e884f0fc42818605084d438e1e38710a1c30f1438550c1800e000486050df8ac2123a86ec69b0dc1436e1f8845b0bf6109286cc2b50635435e1c583d0a1ab431c3ce50d3803e05ea868c10702fd1c463738710a19f0fbc0ee8051004d433625d854aa197115c86150c997622ebc2a547bb8fde1eea863c8330ed1431622d90c38bf642fa084c10907011dc602682e902a11cae3958770817306cc05c50c18b76183c84183fc8fc320543f0442187e2108285fc3f1084542c63008609053d42a61f890b085b70b6c2ed867f0d391cd63b285770e6a1ff23add0a90eb542f631b82a2a177128485cc7310ec142de3f88576a16b007c0bc50378c7e129437d87cda06e1f32859c6210c9942c63048422a15f077c10f50ad820e05e2855c4af0afd1f263e490a9908a1fc2853c1450266009a852c12f027e009a851c2490545070e2b181c2a1431584271509f826e009a84ec3f1084d426e3ec8576a1330fc43048426a11b06bc846509783be182410f5095873a0f7a414c55d095e122a3a2c8290e89422e0d7908aa12721143e44749902a1d22848c8330f711f5642287d4a11f1d4c3f947318e621f323c2c8390f091f6681887f28e5f1cbc3ec508d8aca422e1ce81c4a1131eec3f7876ea10f0e6c82f50858aca403a385c6e70e15420e3dc8833101142062cd907f8c4218d2421c8430ce141f63c9882f107541ee2ff864ca0f3092414f5077849218cc0f982728b4b16942d5864c8b3716642cd864ca0eb1ccc41f5073817641c6314905e9087210c4228816a0df052420284ea90371cc440d504f8726413a836d021106941ae31f86f6a0d30e6c1ec506786a20f62832c3472031418e0f081e3070141861d7863f20bb41741e7505f849209da82ed0110df5404e31f9012a0b741141e750598f561d4e41c87528eff41141e6471f8e3e1dfc123505783de0e7c138505587e60fd42a5505382261a14272505187e2180403d8422a09f1564826c62f0de1412e15a904984920e7c1c050478ab206e2822d0310f55410e1d0813907a541060e281c10742054281fc33f035540f62ac86eea07705040d650398bb2101a3b9c7670cab20c43b946538ca6168c32a47b38e6a1eca3c8c7350f211ffe38f87ff0b2d40de40e884a8f1b20743c64789908a1e2281ac107004d40ce25d84e4a06320e441b502f875a0f440e7902d8f5240ae422875aa05318fc813c3bb204b1bec0e79023909a1d8e3fd8762a0432114421501f817609da80ec36506351cde421884b0e6e1cc441a87cd0de214a4251501b868a40661cc83d8a02f0e841765015873e09ca809c3af0df60f44808c843108a1ea2807c1af01ba0e8c0e247338e661d5a1eac4ab0aed070e0d7813b03850f4e0d781c286b30f541ac83d2a01b154c1c481b8a0170eb40e65009814e06b2803c4730911401619583a907a5) (ReplayFast.packedGroup 6 0x177492f52738b8e0b4c04192718ed207b28ecc5c923b149be3eb84f8a4db16f491f526b877a4192934c031010d499e21e9158a4cb00ac931c0570109498608382df02a1497e0288406a3170c848c5525d8b9248b28f5c04f23d5496e2e3923ea30317bc8c0525984b602fa92bc07d219549562f787faa49f0b3c927525380f6430a928c5c907f549162fd9244a49317bc0159248a49f171c0f6462788e6189a926c2b50639435686a832ea49717bc02d92498516491e04291290415491622d82f4a4871c74920c741017d48fe01a825b221948f601d82cd03d948ee03282fd235548e69108808a46f14bc2845235873e417a919c0d5091948c60b68110a45f14e42bf472b807a172491682cd0f7a1cac0f6522d899e0ff2915c69b09cd489e2229226a45313c42198416a44f1724886908907f948961cd83d924470dbc13b5143a2861bf2910d0c703d9487e09c921d8742486e2b283d2a4331d9c0f651d9807a0ff40f684c723b1124e02d91d0891b12342998492a42f0a6c30190aea133019c84c521586760f62909c3bd07b548462ba87810fe5483e15a82eaa41b0af425e520b84a216d28fdc69b09c147b62fb91229beb13840a84de19bc247ec8f68df508be3a028ccc3c5070137d66fa8de08f83463427787c09bef1d4c8064df5a33201c4741920b1bea197c9048df6862f019418b520b80e23a0c24c909d0c023a2a904c601213927860c8830109e62782903c5bb0c1d48164039158a407424440490fea40304d408851ff8b72183a8fec037220947ee24b8e82a3f317141fe51f7873a0f4a8f6d1ed1bc11f063e087e10a4d47d62b281c0a3e7138c2a0848aa3e314ec2bf51ef855e404a8f6d1e92333466474151eb89be40e28f4c07108414736038882e9e4711d405c4e579cae0c1c7914e5985fa0bfc72c51bb80da05ea422c8451d0546ce03091cca34717a4105501da03a0f6a8ccc4971d0145f61e1831aa2f7030c0135179a062413a837c71907c141062fb90b2a06f125c24a8df69e5b15a4389855d0b0521164228f2d08563ca2422c43f08663c9a41cc5bb22b120ce3a4800c90631b541f044258c121092417c5fb084905562a98154905710f48bc481d835e410240ac0692365204e2559036902310e48e4480580ae4732401c2ff23311fee02d918e8b1b01942c645d987de17623fcc06923451fbe1f4917a8fdb01a48dd47eb8ac241ba0f4c1d503d1079e0ea81e683db07540f643f987ce0fe21ffc3e707fd083e0eb820e840f075c103441787d2105a105c1d7041508260eb82088f6b11148be47658f6a1d923acc7b50eb11e863fd87a08f4f1fec3fc47298f4e1ca239fc7a70e7d1c9e3f787268f871fbc3e147478fde1d1a30fc81d0c3d1f1e40e87c68f2720bc3c947e790721f9a3c0c8390f011c9641c87248f4721143d14795908a1e523f4c8151055091e41982468e8720cc3a1471d90621c7230fc8130c3d1f9e408861e8b2f20142cb47e59006165a296c7ed0a591f8e3f3852c8fa31fa429647a38fc614b23d0c7eb0a591e063f2852c89731f4425c43618f460d82392c7a106c1091e3c08246801b1c94006471d8e3a0032393c72700191ca6394800c8b5716ac31a51b1835e46c28c8c0692321466e21d919a85eb0fc417a515583ba455225ec6e9097907ae2e181eaa3cf0efc834411183620442341c6e90d051c2637387088e1b1b9c386470f8dce1c3a0dfc1af037d07060d781c0838f06bc0e3420183ba0802313c6eb0c4d10961f884248583078c160503d872e40f28e1c605238543e61e290f8a12f01f484b51d386ea0dbc18d42dd888a474a106c5e903ae4484106427b85ba0e0213ac27506ce09ea8f2c113034d478e22c90bea3c301c484e517d807645f28efc07123bb180485f504b8786412a3abc75706c21fec3d151db8c0619328ecc2c302a11df63d3877ca3af14c428251d58ad6438a8e9c03b21fe420c8be5121a242183a8bec3e70b7645f28e7d059079542661f491ce89bb01f484c44db89ba136a1fec3e707f946ae0eb820c862f075c2f491aa843f01e40ef8317043d47460168195010d473e2788416a303075c8c051cd8bd2463a8e5c077213947262dc9158a27b188489e480f901e1cfa8e3d129010547162fd8429217d470e1f8807b0a0610923a6c0650e9947062b084e4a37f17ec211c3f100e2108a8ccc05b0be646628dec01f01dd1e7e422879f06c1463e0eb918ea36713c41f485f5236646ee17e9190a3730fc42fd845f0845466604586750d5246643be44eb8d7a0c7a273c4e70a6213aa8d4c069235146de1cd8270a36b1af4285440787de101a8d9d189082d46c62b181c0a35f150429d85048e9720c43a551ad86021aa22c6c58d0b1246ae17e820ca35346348c4808b83ae022a8d3c2e3029d46962d385a9004d468e1f4830722f646448c4d1890f8546860b981aaa33f19348cec6ad0b69466e02e918ca3331e9c4164801906620042cb481f903e209641888248007000c0b4513983ae016c045c5f32271022604480010115465e1f3803107f9448e3108650a1a3067c86847b98ea61d72355d1230f711a9e355858f0d4d4656018911ca327075c2f98307041946460eb85f5041944ae0eb818d05fa44ac044518f8506082a8c6c3e90be213bc20b518b901a183a8c4c7ef0ef5461e2db860ea30b)) (q (ReplayFast.packedGroup 6 0xa40d990c505e64a44932805d00b62e949428c5a85e74efc2e1923f0ede0c8401482f300ba10c421d80831992013c5e88d2303261b6c65742f386d2097c1bd827719ea07941b4853706ee151467384471982013c1798bcb09ca0b4c2688a68a77f170c91f876f06421dac3a2825f005202fc00280ab2522020c21486d50db2348c21d8199195249fc5ce53aba756338c2268ce6a75710dc21d8cfc99bf1b5466f4c498a9206c429b81b318924f0c9d54bd58d1a049c5ea53ab810208d436d8c4c8d570fec355808498932dfc6248c9583664a12624c08101f1310e62686d518912dfe32e8c26919f14dc2a481b303624f0c64a93ab06d20dec13b854903620dc429b81b309220fbc01381df053e4f149e388cf18864efc5bf4c4384b6097c62153c7a78e0a1c1418c6ca78f152429f85370a8a2e5c14290c8a78b06cc0774c95a7560da41bd82770a9206c41b88537036632545b78c99186e098424883ef004e077c14f8c51119e0a2c0778b9aa787433c24853c198ae0a0c5d053bf96d62d845b4828304ba233a9dec1b301de09f492353bba25202129d5d3ab0a6e4ee62a48490a76f0e249d9c3ad079d4eae9d585490a6e4ecc24753b58d6a14129d9c1b303620fbc01385af0b52433c1b893b3047203d49cf8650a76716bc2d4837b06e2194414e80f5046a1b6c61753b18daa1c329d5c1b10366077c9d58026a75f01742f385bb231602129d6c05d01094eae29b854907de1242467c1b10366233c4668026a753056c0e553a784220cfc11e53a582820d2c0d453a38baa174c27053a18aa2416c378539f83c2077c14e522b8aa64b220a4c14924554e0e1749382a73b11bc234939b8bf642729ccc7310fb54e5e8478574a72b423c2bb539381b2071a9c8c5410a7614229c7c1cf04d31d6c2ba426584d20d6c132538d842e0c7a9c5c0df01fd4e26047810089b312dc28a84d8a70f0aac3208f8ea68f0eec9a3538586ae4e02978c36706c6084c97853838bb608029c0c21304694dfe19f821704694df61e382a58d6a15ac38642a1854a0dbc150537b827646c29a8c3a126a14de6306823ea6ef028411f53758f4220fc98c5373a65a2c3a9b8c211063d4bfe97f86f0a6b31b149ac536f8276138a9b6c21126d7474c14f48438c5e0abc421536982e206aa9b3c5d104014d962b487130e1f0f1c38753638abe410a9b0c0d303814046808930e87bb0f0438b83dca6bf0efc14f535d87820f62833c3bf20cd4cc61aa9330a6930eec3509348a647157c38b935287bb0e641a383dc8523090c074829090774c8c41d535b8c824d5a9acc17306394d5e1dd86faa6ab0ac418453538ad2160239bc63f0e6d4d4609c81be8f230a443c884a2a5c7044c971534f877e41929a6c3bd07b149d61219274a6970c3c03c90aca283450437e534982ce1bf49a3d02303a142f606f90bc8f071e7c3c18262a68b18bc985c3bb26154d0e3c78290a6830d241ee533f8d6e1c323cbc7250f2e0c223c7c7630f1d4cf62ad92b2a677084414f5339a09e4cde41a9021266b0ed4977533386ce0d8c1b28211053e1bfc18d5331873a0f72846c0d32119400e3299002a65f090c1558266a65b15a43898580a6570804994c5db0dc1427e0508357035603e40d6810700e603ac84f5327895615c2992c0a1069606b2421c3af10854c2e378930b10694c8e3e984d8a643086c8a9531f812e040a98ec68520794c6e1d786f8a42b0ef490a506f86aa41ba98cc3910d1a1bba98bc1ef056e0baa98ac83520424c3a989c4b30aba15fa984c0cd26114c4612483c705454c3e1dd92eea61b07bc175530ba0424bba984c0c5004d4c1e0f78234a60b11d4247930389164c062ea8406a5ff1e8441f52fd879a4bee82286f0908718fc421430b8d420c2c97cd1410df14bde06a8102a5eb050427242d787220b5c37752a987464aa2979c5690afd044625f8110a5e303b414e52ef8c7e1bea954c55f25514bb61a892eb812606aa974c3970ab218a437852e782720bba972c1ef05d94b8e34282eea3e347c424752e182260bc296fc14105dd1cde39b86faa5bb20fc3d38570a5b703a40e852d987821c541ef484390861bea85cd0b909454b5e1de833d07b14b56317904f25a7456c13152d18f1a0a32967c6a10562450a966c3bd067a0f72965c605083d1f363e6849ea59304740dc507d8f7206e216bd07d05ad4b1e37d87cd09454b161ba8272a5870f641b78272a57f1c6495f52c1828e0f4a95fc34907c14af63d0884ca5771f4c26a52b9877e0f7a95bc6a10df14ac638c92b0a56b0b243cf52b38ace1602958c55b0b014abe1a883e0a55b1c642c347918f221f3a955c60508454aa606881c4a0330ef41989018a54f055c34f831ca54b084414e52a380f61082950c3bd06760f723dfc05b087617d404387bf082d4a7e2e4923ea53b06748a751cd88be473286ad24f059e435294dc05701054a660c9923d252f1da404451bd89da46f281ac07320694a560858026a52717d41055291a24a48fa947c3210111485e03a9216a51b059c8c8528b84fa46f603991bd03054a2605980eea50f00bc892926ca50b0a6c077528383320222940c5690e1949fe03b91dca4fb012408151f989a647e293dc5e90c1d49e62f490fea4ef02ac103872182be1c8293ac79f0f06099a89ad1350415079e16681e6a4bf) (ReplayFast.packedGroup 6 0x4f4c936876b0ede1d143dd91e323fa4f028f1cc49174a01148d291e2a7a72eb41418c66a79f30cc1418b94a22330349e1837106f60a7481b8369270609c400293cf0b52233412d8c3d23c644429e7d037000a06c40d992850132009a9e4c1b103660fbc0228026a78740dc0028b750132469405290bea06f306c9e793c306f64f3c2a493c906d24e0c1388c1b000a303429b848b06e20dec14e9037036206cc02291a5004e16bc9e98651278d4f4e05288fca06f06c40d9842b278a01148d280270b5e19449e388cd04b640da9e7d3c906d20dec9c18271183600146068b67164e4f349e793d1086a10ac66653d1813206c40d993d1004d4f3e0d881b3008a009c9e793d1814a238c12d8c04a79f10d42198d16a79b0bcc310836906f64e0c138911e964f0dec1b88b26a793152429b83ef09154f1624b8ba0a787125c5b05383836606c48679110a50b0fc460b528386f60da48e3822504e1471e2e5907e800b001408151a780560212881d1031992110c67e5103888e11346624d39994a06646644c2f810a44a48c04b7380b6471c8c04b559a0e110c6694b51811206546314053888e345a002c00500a6308259ccc6d18b62cce24e8b9680a7014c07c4b2fa1de0f52593c29f2789186e015803116e5014e1b4837b0c3609c402981b306f60dc40778225053d186e02982f308fa186c1bd8371165e0a7c151822516d230bc3678b26965f4f1407c4b2994b20abc55a4b27a48a2d146158c1717aa307230dcc0d00a60bcc2e58b270c6a186c0d981b10b5e16b40138b290daa2d72595d103017d2ca659e8b5106f60dc45958b2f16520a8c1438b32965f49145a085ed044a2d542e2803707ce2cbc0ea923f0ece1dbc3ff87bb0d0e0ffa599cb5506d20ddc1128229165e2ce4176825b059e294a595cb3d16aa17145a8837b06d20dc429b83770a8a2ccc14f8285278a2ca403091a7009a08bc59584e905de34e459c51a796662cbc91f919f8ee6460269cc4d305a22a82029c2f30c42014c88f8d3896d300bc0158b68a23f172c31a4d39800a308265dc04d2705014e002805318412f5602e911f2335014e2fb82f30c420da41bd8271197614fc1b88d3900a615142fb81b303620da41bd8271219e0bcc2eb81dd0c4214dc1bb86d509c21a0c2da80170daa0dec82b8bd49a7317dc179862106d20dec13885d7197606cc0d890cf03ba14dc1bb85450da61b2c2708d39004e2f5417793cf0c9a06ac35a86b703052f560d881af02a618644b8891b17aa22ca69cc5f703ba005c8cf4cbb836606c4867842923ba2d145a08b3d085a2d225a2cb450862111c6734b45998210ec664400585e6001465d8b4508fa10a48ee8d3921ff11442248cc89a732d042178b3c968b001469c8b4508962d2269cc005197f11442278cfc997700146068cbb08a232fa35fc49d1741001635f8c0d000a32fe3308d1a96c7015c5d447b58cc233c235fc2f3000a2d8c65f8d390d7e06cc0d890cf199216ec0ee860d19ce0fc430091dd004e44f43da804d1a4232bc5e885e50326462c04446bf8c42175c0ee853f06e2339c1f886010b6a427432686bf0e1934e60028cbf036606c48678cc916c600145bd802b275d32fe0028b7b16c600146068c41250e198402d80571a36318c64a8ba899772d44638c66118192d8e0028b488bc717fc89e40538e1a1932002cc0d036206cc0298005164e2cf48678b2f24da19848638b51101206cc0d890cf165e16f48ac866b1682178c5a24005800a304a3dac2f30bae077431083770a8a4f2423586010b6a44f436b8682800b303417981b1035e06cc867800516d216f401787b510122034863832103da02241618185031e06545b28b6317f3013c8af47b5836606c48678b690b7a19848ac866b17022dd45bc85e388aa4772002c005036606c4867866b08fa3a0a002c02b04b649b4943876b000a1d1405f4053981a014c17943118622180c2ff8c74862334e43038c6c85c7017420b405380a61cec1909091101a4f3487f4053a506178c2dd80532122202433090ff277e45642f085e905c61ed45ba8cf119ee316c9328311242e2e923dac1b30f6a31d469c8b87250a49945d947b5884e1ed489e93c317e91ed69e18c0085c732dc65d913d197d014e01885bb07ee1ed41fe911d098e30440448085030a014c02d81af18e2469c5de4053810a0174044818f030a06c40d981df04420b8c5e5805327a10b8e0d7934b029e0b8c5fc53cf836206bc026814ca507178c5938b39250617a45998221165e49b43b787bb27994a0e01b85bb036206bc30782dd10122cac84890c707fa447494f84c716aa2cbc171804d02a5178e2dd81b1035e178c30782dd1012203484890c706424a0c5938b2b006e4a7c1fe911d165e131c5aa804d16b30ba40a945e38bc2178c2f293d30e764f3c9418b58a7a742449e653d187e2009a9e7d28316a14f362f285e30bc216ec9e68b5116b32d6489e8b5ca79b00c41fd53cb8c4244b29e4c3ef07e211aa9e1c18f01114efe2f2860e83f707ec1385151836206cc2d89150a77301749d8c199010d46960d881b323494a5e35693b10d0533d694b81ea919f111c64642f3981a309446782f30a6e01149dc4c49815602fa179c2f316592dfe60b842f18410bce5b382f30cce3082179c5490a6e123c62485c3247e1dbc1908b7f119e))) (q (q (ReplayFast.packedGroup 6 0x12c0248029173630ec8fc8c4297372d8c9278cdf19ad2df66648c41195e2dbe2e4929896c7172491e4b6180a6003c002807f100a011c5e88b6104522f125b0c00f000a01240238bbb00962f1c014819901122d4639d909124a1201603f800f000a0124023804b0052315c5de8c330b922d4439d9091245a318a3dac00f000a01240d8853f0a8a436c11a83570da60d040bc850886230654664407f801e4714029cc2500fe0c4424390ff062201fc612848700a50c46610807f184a478c18880310f690c468f1831100fe30945b08b6300aa01dc2418c89100a317a5b1cb6123c60c4403f8c2516c62df462f805b16dd2df61bd8371102a03cc14e4b6f8bd22dba402cba7277620125b7cc2506f60dc440a93bd05392d8e5b091e300fe2d8c6448b67890630925b1cb67278e2d8c02b80850e7219548d18cbe96cf037c5b1c66116cd2d8603f831107e24f5402391e3184a2d842418bce96c30c4403f91e3184a2d8403e80850112015c0ca8b63192a31c45b3c5490a7e14dc2a290c901e6341a3fcc05b18110c4603f8c2506221fe45b2c031090e304a3fcc66b184a1fe402e808516c31cec8488bad0f691fe6612848319c50c466128c8500ba0c44042873b2122120c2438c89220a32023dac483090e3312188c031090e320203fc00500fe01d418887b5197e31423dac00500fe01d41888c2517ba345c3da87f9005644445b747f9800a015404287390caa468c321800500ea01cc9e147b5800a01546488b7d18ce34a40158c2e86232f746128d1700fe3094310800500e601d45ee80550ff20c445ba8c5b17ca00ac04287390caa468c8ba827d27be33da188c00500aa2f7403f807500e6309431087f906221ed42ff8839a27a2e22188cc250c4200ac04287390caa444c1888bd9234609f49ef8bfd17aa2faa188c5e7184a18843f790990622468c13e93df1a410c4631b8c25062231d489e8c788ff333ac5be8c6717de00ac2fa87f9010a34b439c93db27bd1ed65be8b6516d62e1c21e87f880ff2f7403f8ceb174a32145ba8c251a02499439c86552366316c00291090f6901fe5ee800500aa01fc21e8bb300f22d8401580850e720c84889880d16ce2e6c41c8661175d20e603c8b8f173618dc335883896cf001403c8c25092e127441c910917e920e62f38055184a006c3f7909910722d9c23e8cc896cf080c1888c25198a341c68786210bb247246854b618bce10f45b08b6516ce1ce4889909916f52ece2f3843d000a0154612837b06e20a745d9802b16de2d845b58805093a1dec5c087c30c42105c9ef8b7b09de2e1a5d9c37106f60a74002843d00aa30942a4853f0a6e151404287390caa32645cd8b97230243243108c9f27be2eca64fcbd51751326621e800500aa021439c865506e20dec14e8c25093a333464c862127be327c5ea8c8c999b10f461291b316721884328831117aa318a5d6c5bb07f501fe002805519222df45d6802b199a021439c865500fe2fbc03c8c67249317d43fd407f975a00145ee808102ae01fc612849d1a52442630186212211345e6668ceb1a03113c2248ce308fa3302666c43d0876345a5f4c5ef2302082c1458b9a97bb0dc4002807706f601f414e8055184a2f7440a847d17d232646408c51173632445b7844924912fa65f48ccd175e19845d64ccd96ce1ce432a8cbf100a49546944cbf98ce19846364be9984a11f487f805380a633325eec00517ba2fa465f8d01089a345a5f4c07700f601f402a8be916fa2fbc5d68c6727a64f625f4c05500fa01ec03b866b03af2e9c5f48b7918be2d9c01580ab0506075a5b3d26516cd2f761b8800500ee0dec03e829d00f630946288b9b19222dbc5ee8c890056113c925926519321ce431086010caa45d464f864f0dfe328a84dd09b0de14f9e3008650996f1b6c6514b9d996e12745ce4b2990ee2ca424e8d06a7cb03c400253e38a7e14dc2bf53e1836206cc2d685af004d4f7e2ff8650a7bb168c31a53db84fa4f6a5acc4df16b14f6e32a820aa7b300ac93280ab03af075c39c53d78506063417e929b2252081a9eac1b10366077c03e8026a24b172401e91252219075e0eb86550416081c2c8815f0e394f4624b8c16a79f003c07753cd80ea03ba9e4cc891a0e460462f53c399e24f065fa8c6d006e346a9c1c559072e1bc28a8d02d079d3046594887696ff1e1c3d74b298932255624b8cf090ef152429f85370a8a2e9c8648495174920ce4198128902b180489147bb88fa09da179c43b102900de0c784f10f7d001600280a505e600143dd847d06f60da41b8803704e207cc0f881ef0c620774118822d234a45442da83f107b22dfc48d8955182202841968876806f0bcc00287bb181a06c40d9803703ba175c02182230462080401383f108fa0dec1b880f517260a7480d8b7f18120a0c594403785e61eec23e8c13181a00143dd8b67006e301412d929f0ed61d146249382a3fb00f42e491fd253d4e0e07a8b92a50b311c24e8b9496ff2dfc60951fda1120fea8f1c66b181944463308b808f77152400287bb0a6e077c9e4848aa06f306c60b8c27892a309a3ddc7bb164e1eec81b80052222305c22c927ea22330340028c1b27060da41bd8271206e4f349428b671826308422093d08f7740dc1bd93831836001460682f306e20a749e19111278e47b49e7803504b6) (ReplayFast.packedGroup 6 0xf525b8d06b039a1a7c0ab850896d70f1c325821520f12da60a281c696cf0e5c2ac8753206206e4971903c96cb155408f839703712d86108915296ab15a41e2870c96a340ac81081cd06021be259cc1470d361392599c0d126a12cb6069937a96531adc18e4b278aa615d247ec4ab11f925561b7836304e520ce0558033106523fe0ad81cc91fb14642bc48fb8aee43a43f886372056451406f81ce919f15d487286f890ef0f0c95248398a5e14e4415c69b25e91fee1cf87fa900b0e7c1a681ef0ff74b1497247f98ab206ea0e2c56503891ed6359919c890b0124137820088f311e4242854a8e7b174c9e542e3806216ec41585e70b7645640188809100e424488983fd0a2a0b8a390c05b23451afe84890c723b119ee23291be8c3718842a4c6010c9914fe16981ec8a6f003c85f445b8c9a1ad4965405380e603ba01fc053165a00fc188c06b27c900fe6128311011e10a401f8005234a03dc24390bf08b6339c671843f1981116e22d8cc90866331222dc42d085633f21bbcc13183a10b460b4311807e06c40d9808f000a03dc0528b9318360c4401383f127a10c466068b9306e2077c9cf88fd0506302203fc5c900fd075e0c181a6807f003c01f800480ff00f433d40578bea01a432a913480ab00f42e4910c80a7309402b8053168a11f49d5405383ae001403b8053010203f2029c3f100fe4f54612805708fa014c62b844718c5014e0298c0d00ae0fc403f93d503ae001403d8077184a0dc41bd829d0f6a11f430d85fb08520c4402a853f0a8a0ddc3698509083d0dde1bb844719a634e45b9437797d64f5c65743119742111c5d441d780ae3094243805303ae491488141d7984a0fc403f93d500a60dec1b8829d0f6a015c612848716ce2d5460d844309322e8202bcc0d00fe3094029837b03620dc40d980570c36075c1f893d508b6491414e8815278e23f4013805500f6120c1b8837b053a4f1c47d88ff06ee021439d87390caa0c445f48b6b172e2f6463c87210db60c6455543118a9214fc29b8545170231b4864927717e9015e02b81d78622305a02bc1d700fe30941f893d5090e1fec02b87f918260fc49ea81b30362009c0ee873d0062021439d9091277a16241fd405787e201fc9ea86bf00b6015c5cb46bf86e20fc403f93d506f60a7460681b303621fec01381dd27c2075c0298c25090e17ec32886be8ff7075c0298c25090e0fc403f93d5181a0dec1b8805500f601dc14e87b5278e1afc11787fb0062021439d8739212219541fd93c90b12082c5cb849918d91fee5f08c5719a632942f7912a8f6b17ec89146bf8d7e198c66293c900624eea35fcc470d7e334a39ecc3318ae1afe0178b5083af01fc6068311000a1afc02a801d19c64f5403d807703ad1afe00280810d7e01dc07e46bf800a01541888c0d00a630945ba86bf0056021439c865500aa33c48c08c5b00ea3042188c053184a0174188802b0c361cf45b48b79045e2dec5b8819901121ce4889918d170e17e424a883917011cf66128b650621186e23e84830c350c46612873d09061fec2048c0d00fe014c1888b29044a077c0d881b300ea009c1f78c2700ba021439d9091198a4944741431180ba1ed41888b2700e6021439c865522264f2420b849518da4a345fa4311881221dc608831118bd1fee39e8c2500a6172c31085f70c6a120c129826f0ff6309424384830bee188402e865104fa201414d9125278a3312402cc25090e017404291250e72315c32a92928ff7017474180850e72195424b8651172a09f414d929318651cf60028c2500a61cf43fd807300ea006c2e585f7003a18842da805d010a1ce488986550ca2193413e929317b21fbc3568c748ff717dc310837b06e24a0c885472181561c8239ec05d010a1ce432a8005181a014c3fd873d00f220142c485ed17024a441129284900b017404287392226105c4028bf509e2346a402c49d171e13c45d447fb80ba021439c91130caa001403a80730f6a105c3fd918117b213c463147fb800a01d403993c08f6b17b42fa8c6c8e7b102459c93c725251afe00d801d0b9618842fb85b50c9a14fc1b883770a8a4a5a33dc3fb2112443203fc00f000a012c03f8c81119e003c002804700fe2f040248c37009632040298cb718fa1cac646407f801e00140248047009600a4029807f0cf61ed43fd88050452255402e8b9d16661afc39e92848d7f1afc6694b33801e00140238bd3093a2e3239ecb6303261cf43b7495599822f2c61e8b6f19512016007800500fe1ed407990368ff7003c002804b16891ed6029800f000a1fec612467b8f6a01fc0078005184a014c2e5867b001e316c6368b2716651ed603f800f000a012c0298c250406016c5a287b5164e4f1c40287390caa460410585f519e1201601480848f6b003c3fd80048623016c10180850e7219548c08955279101fe007800500a6020403f82030f6a17ec0248047009600a400a800f002e30942e5880506212d465a88084900b012c881805b0052021439d8739212219548c083fb009230942e48c470ff7172c33dc62101b618d2188d10300b630945e38c3b19920c448e88b7324e61ce46698cd70caa18842da867b19b617cc3fd93bd174101fe029800f000a012403f8805009600a45b0822916fa0654044873b2122431c5cd8ca524ba30e25cdc00f000a)) (q (ReplayFast.packedGroup 6 0x40f29f8c12114914fbe0908e32a7db4d0c83a8b8ca7d30e5c9f453eb865a47145d053e9908e213c608d37f18214f960ee81df046d4f8635e86e2a7bf18fc3218acea7b707c406d8274a7b30aec18e53d78ece19545c753d582b6066a9e8d02b20424b049ab80df27a14f4e1a0831aa7a318dc1534d2d878a34b29e4c5fb0b694f1e1b2831c852f084443b82a106ea0a5a9e2c6190479407619c901ca6d70f0c1088339278a1d8c426906b26ae1a7c31b936aa78b0ce41dd92c1039a4f0e06f815727634ec443b53c1878a1adc38a870ca77b1a148194c8d8396055c9b88b610dfe323280ec3bd0e2a1adc80e53bb87661e54815830903924ee610180df05394ec61ba8b60a7570c9c583537f872e4dfa9d0c2bb16c10c2e1da830a8f4b1e9442086eca73f086c14e4315862a0a729c9c69109790d76815902119ee0dd46754293849241cc423875d19d50a3e149835d051d4e26850854121f54dfe3a99031208e0b4481e46978d2e1a4460e53598b9a1a729a5c2d320794d0e1c78557024e06e299fc7ab26330ea41e75073872e15643a9903120e533ae1dd8cea97d30ecc5f450738ff241cc37847938bf21b1a3aac75303710b563aa879305a90f6e1df83daa5eb1a5c2da51358ab20e5c89a87f8a5cf14ec24552e587ea0fbc27052e38092011c17552e1875e4bba60ec6491839099e1c38266a5ab003c0a652c987760732962c3bb16a14b061dd81cea56f1584248854109d1267e31f899ea54f05f472152a5a05a43da94ec399226d106620c846ca5331a1497052978ba2173417852938c6e037c150528d8976428620090a08ba7174c31a42978dfe0a5a8add15b0dd94a162eb8634a5071a8437e4297852e0c6a93bc4bb0ac210042705265a0424994939c63726ad49961d9902b2042073c18280df0f3e0904151525d8ac240ca182c3b520d60c140e64c378dd230da866c561219932662b283a119314956261854aa4a30e1c1e8524b8ebe1d3c0cd523d83ba078c17652278d36158c9134cf7877633da916c3c5267d48a634286e4987b090c61e5227828e40ca1b0c76306c1482e2eb907e9a0f04f468351f9875e0f428f1c07302f1478682283d0a3b3411481e51d58ac2122261ec64318794746399884ca26b1d6489a4b9d869a2e728e2d059079d468e2ab91a2a37f044c0d651a58aae0e248d1c11f037146760b79320a32b169c2d6864ca31f0eec15a831b227a45ce34f815722e534866908b189bf30e5c8234dd99bf20c046ec517189821abc3498c46a2ab037c8145145877645c49ab51438c7e3c52812c3bb2049338e1cb8ce2a27b0ad418c51058176441289ac8410de544ae41a9021172937967488de505163aba892c2851e250be6036817885130be4144511186ea09c2885c3bb172a059c8b842d985b20e02144c3b105fe0a248a15109907e1ccc5b25107822606a2882c7330ff1440e37c8b67108d43fe0c68daaa1c70ad435b831a9a432aec320871b1a414096124829d20f2037c31b902483fb07f43fd50db877e406a864d02326b542f626886ee9843158c6104d1b856a335c82586e91a3541361d4832b079d40de898868e9a730e2c3774d2d8d8a1c42694c157039934863298f149a370ad482583c30dd6087268bc69b02820bc2687c5ff0d8d342e32590e29a0f07d41784d0182e2106c2854cfd82ae0c6267bd02b204241ac95381cc99e314c42a0849099a70ebc6694ceba6ae42f40e74ce7a0ea1fe2671d0310ea615643fc86f1017618a491a4cdf8716404a66dc6eb049a0e0266bc39f03fa1a641764cd3906a2104666cb5118213316317824304c5330606e81be997f196c3784cb79912411a657d02d039932a62ac86f0994b40c43784c9f83620adc8244c958ab20e5c64a81b88c2b185434c86e09933050c9c94c95a0ea40f2648c1310286009a646c375053d322682c83d0990b029c0ab81a899030e7c1ba82d904e131f686b8c758f5231c681590f498db0dd41b3837b1875319e0b389fa98c70dd41b382ec98bf278c0ad8b0498b70ad462bc211063531460ae8e42988f0ae43414c4385721a4c8754c418d6a47525f2c56108022f942704c3da1ea0edc9a14c3ba0c6482c1c04c3987560ea45584c3785720e02619d15121ed30be81683ca984f11bc8f08466984b15548264c21828e071a60ec64b0b69306e1268626982f0ea482d4c118f660f3a604c77323552ff61d681ce97eb0e8c06e827697df19243134beb8f660f425bcc3a116f12fa60b381cc97cb15042444be18282139a5eec1f7047d2f6620084e6843b16d435d821d06352f5630c86e497a70eb41e846bb8d621aec2da4bd183de08fa5e7c39725a92f2e01c927285c710bc1714bc780b64f5a5e2c38b27412f0602d93b0977b10ec9dc4bbb807a489a59cc56316712ece2dc93be8a7f171c29f4baf878a4d625d4c09326fd2e9e0769388974b0e849734ba1871e4b225cec39f25c9124e228849283cf00e40f34b9b80ce48a25cbc03b24590186030918e89730fb425c471f83b21c7a123c1d9048d2e561da92b68ff30e5c3fc4b93807a49425c7c06925252e362aa9318970f111c8ca4b81807647e25bec19f26952dee036929c96f3158c96047ef80ce1fba242c77f220d070e1ce81c2884b175c242407d80fa10925bac05122a92dc61dd902b20422dc25b9d30f21ca) (ReplayFast.packedGroup 6 0x3d46ff4daf9a8608c43678daf1d693cbe01a825b18921ddc3a385890ede48fa6d8ce1b0322377a6d7ce8f1dce00d412d85f50eee03d46f84d439a861b3c77e843b1dcd350e3678d648eef018462487450eed350623f822b044a3cbc7e8847d1a8235940cc8efc9a833504017924f0ed61dbc3a283211a8601740414d43805e3ddc6e8825b221e020a6a0cd771a8236bc0f5825b006a1dac86a874505ee31246a192170cba36c27e8cfff1b6610ec7ef4d9f9b3e3f447ec84371fd13f4621d844d1fa1367e6d58d9f08663662a6dd4db1b56065c6a354db8332064c71e4f2f9ace3ce421d8f2ea98f531c7e88fb5087e3f62a6ccf891eee10b47b754d7888e00c47ac8f89178e39eaa6acfb5088e3f62a69ce1b088e38227ddcfbb1b1a36ac21f8d9e9f77534c22684471f75534e7e284431fd15346a688dab08623f12a68c42d08763632a63d4c71f8a10ac7f454c7881210cca6354a7a94e3ce2a67d033083d4a2e17b928aa99b00bc04254cb80b60212899c5f52265532636786d31d91531e7dd842d1fa15316167825d03d13e6e7cd8fc91e5639c47a4819105fa0b3c19754c38d1e163c91d54c19e623e847fb803d249d44c689881eca97f102c6c854bd859e3f0a7cbcf9d1f2e111c6bc54bb80e24312a5cd031270532de1c58cb69913322480654b78ea652d63f983d4a967144459354b18aba4cb26b8cd6f085a35c2299c5410a661382a57c56109c14b5600c92d4a0fb15641cb907c9aff35fc0cc84471f3535fe6c68d7f085a06446cc91c31aa152b606a8274a95710c40c68fd9238639eaa54d08f0ae5529e797842d1e5512161c282af0c5e1212a52c159076609a2a51c55b206552866fc87b90399527e5d087b911fd49461579250a5bf0ad419a92dea93b0e6c90a549b87160abc31792fb24a1523e15783cca7ef43bc2bc53a1864e0f32385c3c70e154dbe2fd841ea1cb43942bc483b971a1a3441d52ff871e06e297ac3bb03a1438e19b90e2a457158c9b74bbd805e2ef2683c3b325e92fbe19f93a08a7f0d2c683425184a22fba262c0390a7d0dee1c7922a857f0afc262436986f600fc314836904ed23ee1dd88faa59f0e2c97f5295876a4b3a84dc551213547ee1c4948e8b9b06c49fb41fd8b9a07f2873d0e70ae9052634d92e5029247ec94a84e693fb27d428b89fca93336142208da0a92f0bb48f582eaa36b05cc8da549586c60c72a49d49112ea14444b84ca58716329268bc34f1a2d524628b851d1309523e8e281ba898704b4261548d875a23fa80fcb670ff20dd480f548b850e4b02a44c7f30aed5176a2e8576a90f18242da5485938a148c54654838f560f32a40c5410a661392a3fc36d06c60bb2a3ec139035951ee1d790f28217042c0a6547383ba51ca874c3af21d151e60cc90d498430e8461042b7897e0ada25ec2b9097951de2248fb6a8eb0e240dd546fa8de3ef42188fd2a8e707841395471a8de36142178d90a8df10f42248fa8a3f30e2c8fc546d82ae142a34ac629007d130e2618694a8d7173c20352f9876a4be41865469a8d227a428c8b10a8d3147c28889eaa8cf0ebc8f044898aca1222a31c38b276548c60ab8268a4030774a3147358e6a072a067c0cf004d0ade15b92008d2b0adc91844bd8d2a12f2a32c3630e21518e0ef8234a8c33f2c7f0843d1b351b061e286c12801517e0b38268a8bb1d6c0e6426984d207328ccc6e7056a4662a2dc07300ea44f2a2cc0710201515e14382831d3951568228358a3c30e2c8f08d38838b034c0e25453875a3e8e2bb875b039d3d0e7b08f43050a3e8aa28c3ad271d513e3d3857899d740848158249078633aaa26c563201d317e1a180a10c22317aa25d3430f722fa2a24c019001e054a97ac16703a11a4634892f4a88f02840805445876e23faa04d0a5035932a61cb875320621fe465480bb2811510e32082b1076a0aaca0f8243108e1d743c586fd039a0c1c1465441a0da1bc2a1fc16f04360c7a62fc219047904de09b8c5ea11342245b1543d810e1da4886543b868208448e98876a873175c1004c6780f242ba09bc15918cd035e06b8137037d50de0f18023003605ec1915435869607d404e8234a8670d5c0d540d98aca04dc06c53a182d64e82a18c69b25bd50be0b3830aa85b20d48274cc1874633029ddc15927752da62b183a301ae2da2729c1591ca54a0e1da9282a8570e6c96653f1823a4fc21aec3c306b91e961c68257059e0b143d241c18bd217bc33740d981b20702a14caa5064e2ac2a13c38b0de1509635784c10a09508e13f83088d031814340542187660eec583541f84860e3439246f387221bcaa0ec34116c1182e329860aa2e70f0c10883bb16c245cc18d541ba0621bb4a0cc7850e4a0b24131541784860e543c28725058a3312a0ac6bd0dbd036e0f880daa82740b498c534b83e609c2823d34b208d504608e814b1c45503e35a917ea81b0e6ca05c71525994b661cd92d8a81318a413a54078d8a45fa06dc0db04e1501683987aa85270efc1cd8292a8070eec6195401857a0c6a9ffc211078640929fec211078641e282ec3af20b913162628682a2830ed48a0830ca7f74fa437d53f98cce3c1a9fbc6e9057e0e029fac5a90b5e19329f9d02b204233aa16bc68d0aaa048416b46f78c6e1bda9a6c34107364d329ded047207a044c9de5229a452)))) (q (q (q (ReplayFast.packedGroup 6 0x33ca204c22308110a1e1118287081330640348c0a850f088c1168c0f050e2e7c2044bab8cc231ba5cfc0f5173e2eaa651c22d07e208c437586e903ba180499485b4973f03d45cf866b19592e7e17f866b1a2110261438223045a17646078655181646cc5da82ff173d0a1e1bc8373044608b418d85d9181e1954375837d0dce102414e8ca3050e46cc1428c5317610a1e37586e717320a1c6298c6e9947029455544098446176432a84090412302a629c6010cad10261118c0b014a088c1168c0f050a0de41b9831b01be10243738aff26b6212c398866b094917661168223046207744038ca31926314c63f8cdb1942323c2f491ff193a1bac93c8c83230e176464b85ff08fa326c32f8c8a99b717a430791870b76325c6418c4f08fa323c64591a9196b197c64386011935328e1188223045a201c2db8c2298f706740838df498f317fc32b4c4f8dd61ba40ee83ef0bba16d21fcc5bf099a0fe25dcc27d0cad16de37586e903ba16dc1f88bb90bba16d430086670cc219ac626cd3108fa34225dcc3f10dd61ba40ee8bb90b6a178430092071807198466a4bb98bae176c5dc85e90cce31aa5dcc66723fe34ca2dbcbb90b6e31346018c4f198649e46744c4f8f3a1bac373864d0bfe33748d48cca989b32ac3ce8ca6987b179c2f48c5c980731743ce8c588b6f1bac37481dd07de17742da85ff0b6e199c635847d175719ac63045b7980616dc333866b175646a4677847d19c92eae786847d1a2116de65e93bf0b6e19ac5d54c038cce19ac5c54bb9977230063308cf2977319843338d310f3a335423e8bb78cd634225d5ccb508fa32b25c5cd1908fa33fa5c4c655236631bc24e8c5c96bf319464791b317552d762dd85b919b120862fa80610ee601523f6c25d22191e762dd842f22b11e6e26685c50d1d1dae27785f10d510c561ba83148ed30eb4879474581d230f2369c3950c5e426a2fcc5511f45163e3d587b10b1b1d4c81887a702ab055481e4537823e37e484794b289ff056487b8329249509e612e943c80530e7c8248cdb0ca1000e3678003005208ac7504029805210a4a6486d30d9e09e46bf8fc5295636aa13cc6cf005209e4153d4d129aa366213cc6cf0d965324014800329a23eec13c92451aca00c422394d31ffe3d6494d82250e763ce4863924e84f33f247a48d8d1f6a08949228f2b1c1200bc94d8769249d000e36780291db21b3c36594c900521b4c00182790852111c21682a72386531c6cc8fdf0462171426694a729b200f4167924f0ece1db432a88230d1e163c03080f51c210a9e36786cb299200a4369800304f2111c27f82a70462359227fc6cf0d96532401486d3000609e421684471fbe3fcca5d8db2854f1b3c36594c900521b4c0018279085a133427f94a71cea0b3c15344ff8d9e1b2ca6480290da6000c13c84cd0b8a111c27f803d059e493c15387670eda39e432a8823248a1a3c6ef8e650b1e018227fc6cf085217e42118d6684f3080c2148fc51ffe3fa413c94d11b563f648e1924529ae534a13cc2311e723e2401e924f0ece195413c91c31fb217d4030845b81ea386a13cd24f0ece195473d87ed05fa01947ec90d5040e49141418db0800710a42538fbb298e08c411591cd238613b413c80031f8a3ffc79c8f891cf600f417e8065249e1d9c32a9181040e3ff4141927f1c35000e21f8fc91e563e6c738879b05fa01940c8874b0006435213ccf49087e3d62014c6cf04f200a427f845b1eb113fe27f84330a6e367c1158f4c8a6f19ec22692571ad513fe7a8845b8456495c6cf402984f21b3c0148ef2854f064419740298d9e3bf4367802908663b9a014c2790d961b3c3b58029054e344c6918c4d089a08c45ae42a78d9e1b2c13c82a70ed600a421491c30a6e532430b85f90cf613fc6d58f39031a077492f84c7065e0b4422d8e3c89ff1b3c3658279054e1dac0148429238614dca6486170bf2064427f844d1d06077492f84c7065e0b4471d845b883e0fbc22d44ff854e19ec36786cb04f21dac0148429238614dc1f794c90c2e17e46b381dd24be131c19782d11a8e107c22dc6af09fe116c2da432f85fa0cbc3cd87450caa16323b5cfff1fe6113433d8db28053532436782790852470c29b82fd0c2e0b3c2e3867b0052101c2638745065e064487f47458f3a1e6c4108655298514de73c8e7b089a19ec6a8445b88e6136a014c029009e536c86a42a784f20fbc21494c90c2e1b4c36585f90d9e0dac37486eb1a4a34fc68a85b5089a10cc0ee81df247a2d7c67d8c4f18f647348e182cf0d7a300c17e890e84f30fbc21486170bf21b3c23f8745248a2e2429b837306d61ba41be86eb1772116c2da8d3d03ba077c23e8279189e31ec1538d3504c20a2c466453797121d149228429238611fca6486cf0a6e30045db925718f21dac5ae807100091dae0158bc7194514de21487450ed61d1421485f90a6d2e263a2847f0d9e2e2492b8dcc971311fc3678dd3299210a43a291c31b7a06445c486cb1bae2e2c17e876b0052014486a8dca8ed71dac30b86cb0bf2101c23d847709b6533a3b5c4ff25951d1623f94c90d961b3c6a08d43046211f43a28dd71ba2372c6e78dd51b9a0b3c2e385f504ba07a43b3865500c203d46db47459a8611f411886cf0d9653246a08daf1e823c747ad803504b607ac3b587451892) (ReplayFast.packedGroup 6 0x497c23f84e504ee195a3f7c7ef0cd632d23f7cc8b19ca1804281460b80b616dc3058451089210f43f742098412152467d47ef991e46042f7460b8b6e0b8c30589010dae338401887ee920316dc305890112ea016c17185b70c16303c4068321100e444c8c091b30bd246ac17b872104fa33545d189e122ea2f8c0398afb198644cc27690d1010a00b45e44afb8dd61b9c62949e199aa1bac3738c7919b925d62db860b120220341908031299524065ae927a8fdf16ec37482e10bb61a7426383fd210649ea305c60b181d1a062ee86e905c21a7426f8bc30926323a305c05b0b6e46043058681176d1d361708d33090e2e12340c74d0b6d182e2db91b300b64604305880d0642469c340874d8e421b3613e914c8d032ec40798b828c17016c8c08c4f0bba0fbc2db82e3045e1bac2a3837f0a7a14d40ee860b0bfe1a046798d1d10221b3469b460b8cce016c8c08c4f0e9a1804305474d88fa34c2305cc4f0e4209f4373860a8caf0b7c5ba46058dd60df41b986e70c0249fc14e86568b6f0b8c1178c2286f332ec37042e385c6181461142e38c2207742e8874d0b6e0b8c03386eb0dd2313c2da8379198600c410387ef0d9e33ea3f7cc5d19f244e43bd8321178233a21bcc53d06e61b9c1bc85430fde10c457d831b120218644bf893b0d4214144ba490198ee32841be83730c32278414f8d3b050a240257dc7ef086214d42a186cf0d96186427089711a4a133469f47ef8fde33743678ce08fdf316489c877b0f86466c66545b78c0a019c0ee8b4d0ba218446278b3f0e9a1bac37485b5166e2cd437586e715f61fbc2db4afb87ee081a3a6c6eb0dd20fc49e4405180a22d62309c5fb04790b8e1718ca7189e18143088cb285c71d3465586131966019c59d82e31961184e0338b3b0e9a32ac2188c5506fa0dcc37381dd0ba231fc57d86130bee0a7c65c82850c7e2b0a57dcc7f18aa1bac1be86e906e61b9c2da89e1053e32e4142863f1219278637391948fdf0df41b98637050a0a7c30c89008e9b1bac37481dd07e2181465985d127911816033860d0479152637586e70a9117be6748ccb1a3a180462745d988722d2a2dbc64d16a51436224926887f34a3c3bd42dd88a233a2103c207169633a42188cca840f081c59f843b1985081e21684471685019e111822d00ce10a410383f905ba4aac1bc837306321ba429e86e70a86141c36385ff0a1a3004643450d8872143216ec3f9040e019c1168223046216dc61e8429050e0b74674925f195631745f38cf909e61d345e684df0dc116de1fc8067085214f42a1850923d1109e3308c2887f3109c033842907f2470c1f88207045a08c437586e903ba1b842ed85b50c0216dc222850c8b6f300c641442787f2081c6278601084e143664786611a39109e1be83f9189e1804033842900861774286822d2386081c118836b089616dc23e847f04ee109a2dbcc8b0a0719846844427a1ba08021fcc06707f2081a204c6b90a090fe61438c1905bb10e421a8c8f0cce2e2a143c287085e10e4665428799d2111466142098cc234f2103c2311845019e1188067040e0824676420780ce08c42ec8655045a32cc1118c691926081c5f891130dce01a42fa8b8f232244cc8c0806104fa0bdc20484ed230a34aa104c231044608b40338c9307e2176432a8cb318d2081c5f886eb0a8e0dfc29e853503ba0a1c69585ef050a082416e82ff0d0234ba16ecd2b1926175c32e8d26850f109c65142078dd61b9c032923b05fa46042f08207177234aa033c5d90caa08b411186eb06e61b9c1bc8c0f0b6e202484882870632019c2f491b305ba1ba429e86e70a862f7c5c88bed00d6140c5ff83f917ce141c03486c7230217fc5fb43f98dd6151c1bf853d0a6a07741f886050d02313c2eb85db17c62fcc1fc8bfa8a072fb429e85430d3e0bfc8d4850904122f9c142920917ed0b76032923b22ea082c8c08cb9197a09f463c406784460de41b9822d050e0c642ec8c0f22261ba43738bdb05ba30f462e80670fde105c63b84ed0d8e17fc5c48c6f1732125407a8c6085bb0a1c1118bdb045a31541bc83730632176460785b710161f84412853d0a860b743028c7718ca1424279830113c2029c57d42dd8a060fc437586e903ba313c2da8c590bb631cc16e8c77060219d435484f318c90b7637486e705ba1b1a281c3f10dd61ba437381dd0bc2179462785b518ee31642ed86c718e60b762768c65099a06442924287844608b460785b71012424414385e10bd22e0461e42878bb2303c32a86e90dce0a1c16e91b3041646ac13e82f708122e7c30285030d8d2e7e8898655230246ac17b820b04fa1ba43738b9f0d8e17fc6144b9f8dd61b9c2768417173d102617b85d90caa4604889822d081232f465c8ca31956463465844098bb219548c0911301162ed469d8ca319f246f489942dd850e088c2ec8c0f22260b7462e8bab08121bac373907a881331dc8c68c6485bb088c1168c55181e16dc40587e1101242441b9837908120c6c5c0859918f62efc16e8c5908b2143426392a309da31940cb852485bb0b746324c7b80da06748564b8184460fc402186eb0dd214d42a181dd189e16d462c85db03ee31cc5c08c7b177d10261f886eb0a8e0dfc29e853503ba18143408c4f18ca175c2ed8c5918d60fe46394287850e109c2044b9f98f2)) (q (ReplayFast.packedGroup 6 0x22f2171c5ad0b4e0fc41f78ee91db615fc233864d0ace3bbc3678ef109de0b8a5c2c3ef07e2119c2348025002e028c078881d0daa4b925c0c3770b5a169c459855f16b225fc5c28b810c9a18fc7774b8596b225fc2d685a707e2193431f8ee097030ddc5ac897f092e1254813479b896a0ddc266874d1166157c5ac897f0b5a169c3cd857d0c9a450a3cdc4b506ee13343a688b30abe2d644bf85ad0b4e193431f8c288e9b06bc45984b527c50dde1f883ef0f362e041bb874c97030fc460c842f0ed6308a3a6cb810afa0fc43b5874c8afb0fcc1fa857b0afa152a5c0c79b07e23b9c2168efc967f0fbc5cc479b967e0fc41f78b80899b13341f883ef0ed61e6c7658ed108723b3a3cdc4cd0ed61e6c216842f1de91e6e26683f10ed63b7c2228edc8ed70fc43b58b851dce1b5400186db1dc63b9476e8eb90cea111c6ac82311d020b3c3cd4b858ed610b45c28efc8ee71dcc9274b858ed610b421880030daa1b6c6ae8ef91df63af42f8823104563a1474b803d00d20bfc604924e8ed70fc41f78ed91d961b5400186db1daa3b5c7678eb70cea17c421d8d5704563a4c03482ff0ed646aa5c0cecb08663b3a3b5c7790fd21daa59acb3507e20fbc5c08d810866360a5c0c43f085a363a59ac44716692d4e5a98df8969f0ad41cf930c911707640ed872490fb0ab486b44d3903619b2266c4d3169e2e1c5d18b8110fa262c2668b85131606d41f88025002e0fbc23480a31116053408f8e3890fb2d3c26984b51dd22ec45c081b5004a005c26983f107de12d423480a3029a2e1c5a7801d099a21f42bf8e270ace062c0bd8e4897632e040da8025002e134c1f883ef096a11a4051814d08ce2e1c5a78bb1099a21f42c28e27032e1b6c75d4bb19dd215f477e4b818ac20fbc1fa8b80975b07bc13a4bab87e20fd49da4ba3969e15642bb84d307de1fcc3a990310ff24e0c05d8629096212325cfc56125c9029e1f883ef0c32029c2354b999996332482a4b87970e2e1625884d2967f2e1459f83ef0af615f460a8c1320a92e463998b89822637e25c3cb4f170b0fbc7664b4f969e134a1efc39907bd2e0e1d783ce969f129c1f783f10c32119a59dcb3b130a147c05188829677144428c80a310f92cde2ac83d489a72e0c4bd855909a625c45a78b370fe615dc2538b3a97032e042704b53a0ea4e0a5a7cb4f0fe615845a94b4f97062c9c4bd44d3970625ec2ac83ef169e3b3c88b8753206237e4269903c969f2e0c4bd84ab169d2e0e2ae85ad0b4e2e0c996884712fe193459b863f1ded2e0e996930f12fd2e062718b5d8d0a044c64a4b598dce15a482a4b5387de0fd43a990311bf240f4089868509d12d3e2a88b3729112d3605d84cf99ce4e0a266c4cd099e325259fc3ef1db12cee1f983ef07ea158427091d509161a1431480bb22692cde818875307de40f46fc8685022613442738970966b0fc41f7844d08763e9a13cc5c304f12bee7c384f71cc100ee01d85c921120ffa3cdc5c7007a44c43cd49e180b200bc0c6808692eb0e5431785510de11d363a68ef51dd210d476e49019202391c2798ee4920313c42778e509023125c6f747ef8b861fb23ddc6691fe91d363a68eeb08723b6a3a6c44b08663b7a366c0d501fd1a061cb905b2705196622c91e88c170cdc86e4607850a1c82302c05b248d17be901911c8bb31bac1be83730dce19343298603053916de663866b199d150e02e802d0326021a171c63f13310b762ec8b42841310f416e40678412089403382e319da321c2a18c0085c7082411281dd0c120b8c2eb8c230bde1bac37385b68bdf325c37586e70cb2193464d45db8cce34122dbc6670cc2193469842e38dd61ba41f8948680cf019c1718209044a2d3459b86eb0dce19848ed8b5285c70b8c10482251845150e37586e723b50b8e10486eb0dd2179c21e82e307de17748968543230e16dc2ed86611899176e64b847d191516de335865f1935150e10482e3189e181c4039113183e466c61642e3887a0b8c018879d1012124e8488bac85c70b8c66c85db0412320c37486e70cce33443308cd5232a4f2a171cc15087a017401891c9101a0c8404242e1809a4982104cc0b0412019c17088070caa2cdc1718b4300d246045a986cd171d0b8e10480670b6e0b8440386550bd21bac37481dd07e20b8c5a584930c022bec62785b504fa2cfc2ed820b218213345ab44938412019c5a98b370cc216da171c20900ce0b8c2db834d16960df41b5844508962cfc5a3847f0f762dd2170c20900ce0b8459f8b370b6e19ac3338b4708fa2d3a170c06704122cdc2db85e90b761e743078b43085219843028b52841316dc171860b0eea424417085430b6e0b845ae85b70c161954403926704110b862db8209087a182c32a88070ef60c8417182e10926472464e449385c616dc305877b064219544038209087a0b8402d91a70cce124c4088b850e9a109469944938b6e45642dc8d1e85c3177437482e10d3a137c36b84931a4908263058655100e1dec1908775212216dc17182090d0217ba249c49317ad1a063f78c4e841308242f7c5430bde320c6478b87193917be5ae927b08a2112433085ee8a871ba417085db0d3a131c36b8ce10b7611248cb42098a861a0436b82088a8711f42a1890108aa321a480c54308aa195e3338cee8a870df41b585350a86) (ReplayFast.packedGroup 6 0x9a22b8c7c90ae124ee87783ce8ae71d6c2b9492b878a0cf435b93c72599246e1db949e91af1a6c5f048b38d1a38ba457c0d3091522960ac8e1c90ab4e0c836935690a7090c1558bce908b2114052805512f521161f883ef00aa25ec258846890430cc490942ef87320bba401c56526c11fb615a83c516511fa62188d5e8eff0e443bf8b8c8f3741640dc42ef856a0cc417745b187164132240c0df0395075e1dc90e6814f075c17180a712ce154424083ef07ea1334457922b12ba2e3441f87a707aa259a053c0a70b611de626688c88e9b3be475e82cf1d091c0e2a887f107a916c61aa848105860b8c02a859f07e216c44bd8703038625c434e868d1d8a3be4a49857d236a25fc49d83bb16a220d45c6470380aa116a240c055014e116c02a80a7243e246a0ebc1d707160b8c1f983ef07ea1c0c4958551099a1204452922b0e9a1fcc81886f10c5218bc46b856501ba1242381c0a705c601541f783f512f6133424088b32456154438189710ee71fcc3b5d03117191d3638183f107de15d42bb84a70ee611a20ebc1d7099a015405388b283af0d3c2408025003a0fd459c81390ed61d343428ba5056a075a3b9cb3b29251dae17180550d4a25ea3a6c4810aa234e441f87a7014e1c0ea4985748c3b0f14871448180aa0fc48da8481014e24ea240c57d00aa1c0c240861c8e070b8c02a80a712f51a96051947c8903015424086a5064e029c48d46a58aa20e2c59793188b8b1e9c1ea44818aa215f41c583c905c60d3c2408d390d0a171498c87a920424c6c34f85f18e361b7a2e2c5510716133424086f10c520ea402a83f307de029c4598b510fe215dc253848889030fc48da857d00aa20d442087b3090217142f8861d814e25fa2f8c3a916a11716810902b07e246d42be894f26361a7c28584c982ae402a240d319079e0ebc4a74467a10a18d222dc4cd11650f962b38504840f2bec7b841e9899a22ba02ac055040e10e40f483ef0ed63b42103c3ef03d20fc476541e980aa10b422283f10ed63b7a02ac3ef1d9e0fbc30e8055040e119c11981e90462132411583f1085600f47a78069298e000c36a8fe70d4a3f920f4cf9908563e7a02ac055040e17141188f390c3a0f940f48055040e12041f78fc51ff217c422d43e580aa081c2e2822b1eb107a67c48055840e1714119822b046218741f786d50d9e01547b58f611e3e3cf47c28f87007a01a435240558b8a1b3c36a8207046608ac11884810c3a0fbc1f285f500d21c0c3a68775218e01547948f991f86170ca624055840e171411582330d9e187424082310daa0f942fa81e900d21d343ba90c707de1c0c02a80f51be5015612e80548e9b16b42d39181041609f43a6808b0ca23d0a3a6c5ad0b4e19447fd47039f7e3cc47868fa11fee00f4352c773011507a630e8481040e1714118822b04661b5436783e50bea0fbc0308775218e07a4a608fbe83d3187424082070b8a08c411582330daa1b3c1f285f500c21dd486383ef093a1a942e1825d03d217c4a5e8f988d4b187424082070b8a08c411582330b4e1b5436783e50bea01843bc87e90b5a3c8479a8f3705fe3ccc33a86a50dea19322f8c25d10410f961f283ef1e8e3c6c7a98f551eae07542e4803d0fda19d42f887670c561ffa2e2c3ef0902187477a842f1f7e199c2e24481840e03dc2408ef5040e03d4381861d07de08c4115874d1d52370c74b8f2f1d091d367038e011c3236d46f98dfb23da4a7c13e93d68e07120430e820707de03d43818231045612747038e011b6a37cc6fd929f00d2467a381c74d0c39120630e83ef0c1a1714240861d085e2cfc2d685a707de19847e0864d0e063f123a6c49d1c2d0a5e1e282968c3b0fc476e45c59f0210bc7b544c987e20fbc422446788ce3edc2178fe088cf10d42158fbc881b3dac2188f70840f2d241f783f1081a119c103843b088e17147cb82a700061b547d98fb10c3a13242d685a707e20fbc2be899f0c9a3eba30ec675088e10ec1f883ef0a2e14744018f45044a3c9c01785c7249e0b3c81b45c587de0fc420684670db60a9a233d46f087611442238faa881b0fc41f7840d167a51c459a8da0881b081c20684ed08ce13265cf898a88cf0fc4a5f840d88ce0fc459e8d911b4e17145cf8855130a13243cd840d0dea081c4c9854f10a61d3425383ef07e251c46d083e5054e000c87687151b521fc43f989610cea459c3d1903107161874378479b933216b42d3879a90ab169c59e83f11b4e364423385ad07ea2d046d485050ad619346d286750be217141f2863f10aa18e48b34b41967a0fbc1f894710006368259ec3f108ce10b46ac498ba922264c289898a966b1b54153457d8ad62eaa233c3ef1aad081e1f783f1040e119c59a857d085a10ec59e8b588afb119c59a83ef07e2081c2be8b4116b115f62338b3507de0fc41038b45088e15f47da446787de0fc410384670e9a2d662be82a696930fc41f78ecf1dba10c46ae479b8c9a18fc6d2474d87e20fbc3a68d851b2210ac6cd474d87e20fbc3a6843708863ea23a6c3f107de3edc2188fca88cf0fc41f78b4516910dde1d9945c85c715743cd84cd0b0a0ddc3a68b8116b20b8c2d685a707e20fbc2bf84670c9a159c3678b85170e12547894b858b5a169c32683f11dc212646f38b850c7e23225c3c497092a37b477b8b8509de))) (q (q (ReplayFast.packedGroup 6 0x472a5bbc2a30bca0a725b6d15103992d7e15a932096b70504a514b598aaa1e025abc40b09492d5663887508d671acc325870a96970aa488c4b498a3215d25a3c35310b52d1628c8b268de750643794afb87164bec1e844d989b22bec47f45d784920a7482f85d704e12d0e2b4871707821c323cdc3890f3606f25a0c75320624ef2272c1130ea637e2270c4e517f2138259fd02b20152cf61d78b3b870a15649f54b398ea640c46fc90530ddd2cd605081ac919f0ebc4674b318abe4d4a594c4b50b092bee3e9875e933f09ac13683809327493c33a8767104a1aa24bfc30105fa3cfa04fce6305fe396a04ac09f012a009a355c0310886016c355496784be02fa00bc0b3008e005a4a7c6b716a924d603b84209263153c2ba483b906a20fc8158733039e20ce6fc88330ff1160e2ae84b30b05203e0b5816f019d2006043880f1765005e00b90348f83005ca0447b5802e3242348c0170d211cf600b8c1c8d2f005c34b46bf802e30ea35dc01718d9195e00b8d1a8c8b005c3da45e5802e4f2a2efc0170e79087600b821c8bb3005c35d45d5802e42922dbc017214d16d600b93088a93005c84f4547802e44ea29ec017225914d600b85b4804f005c01345038bd2016c2de802f0a0646ac29a8087065248e493d45358b7a462a281c5e90b7a448224cc4991c32125c7eb4499892a126470644718aa22bea213c4b70aaa20ea1b9c107033a010435f42dd864e4c62031cc3100c60dcc1b583d90a7a14d4373871b096615fa143c32b280508265238ae727da2c72031c0630bb1075602e843b0f81018e031806712620754040823883ab303c0ea8549084d0756607850303aa0a1c253847d0cae10e43338b8b050d075660780630a0624c461886d70da216dc2a388070caa07545ad8c77236603d45da41d58baa019c2a38809100e431c0ea8c3f24da03dc5bb41d5a22619540ea80f516bd075603384ef226630d407b926d16d9018e28184a71862019c3688227215208245988b5b168607542de85e507d20b7436b915916ae2d2c40488070cea13bc889882510021aa43518417076a018c3228471258d0826854820918621b440338c07185a306460f85bd2336460c9df45db80b653322ecc9311845175603382388b6f019c2de85b91895151e93d860f0bca31da281cc0f1262140c2a385b71a0619a469345b78a8e19ac2ed45478a8e1bac2ea86348a8f019c1be836b04e2121c49a45039262308c2db8c310cd6140c66380671d061bac2a38b470892176412985d31a1a2e4c848880917661b4468845d98892019c03f8e828a8f17642a385350915176607885d88b6f24c42db89311862177c33386691a05177e6828d2708821b5c00b8d2700ce1bac37485df1a66253c2f085e90b6a077c635494f80ce311401e85ef1a3124c636d8c30921b190c31f8acc91f70cb41fa48c9802e0f0c12482b52096327c0d9836925c6009ca2d939e915f0dd41b382ea819f005c06380ce913f005c065917a913351a444c45d7802e175c9e5489996262c5c28a89ec912740a45284845a6b6408c87a45c58b8a20fa2bec551071615f42ba90e70fe640c432e86f08afb0ebc2a8857c8ef337dc3f9475b965e4eca02ac385065a0f3a00bc055002e264a171c5690e1100962a88b72802f0b8c012897f002e15bc457863f0e363c52171c55116e600941718778899b12ac31f90e887e71a14314880485c712c41f941bd87122e0a00ec3970379005e00b88af0eb60b8c00e85ad211a133224ec0df09391336266889885c7423444f899f12ce0b8c422875b0aee1fc4815889321ea2322449c99f12ce0b8c422875b0aee1fcc3a987f12056005c47d889321ee0dec4a7901912612326810930f1219227e4cf896705c621143ad85770fe2408400b88c926b623ec44f496785c6154442248998ef2259c86492c08b4f154c5b94331877a0cc200ec0170736419c00b85a7003a527485745ad877e41e22cfc39b20cd133606f88af12ce1276a2b8de488b7034413843f182b20dda00bc4cd05c621148468899002e129c36943ef8726468a198c331249900869f990b6802f0b8c42284ab0b5a116c21488af0b3e0fc400e801707de00847668edb1dde12747418201014a0d1494e80ef020112765c9803d0f7a1cfc24e8de901e24eb46ad445b80aa423422d45ad87de16b42464afb8e5a1bc24cfc2e30956211249ac37d126926662aa84b7024220ea4c9c2e31089262e617948c90430e64410486ba8824d5a1f9c3f307de21aa4a1c3ad24a116b62d6859f0c6924d60338272922b028c08048bd8726097c0dd48af8b5a169c3ad864c90d71594457485b873a0f623adc2e3004a21122bec38b21e1143ea098be887eb523481693b283d31d6ca4640a786824dc2012c025130a029c2be81e90a1e0e2c1c8891483d313342a883f503d222f42b9c4ab0ae5143e1f983ef01a61594248848b0c52129c84d43f5899a216a012c0a7130a009400e83f5004a007419b87ed0afa05ea1fac17910d60fc41fa856b0d6a143a47ed02d21ad220e2a894a490d712ac435475b8eb623f2435c5510aee1fc4815893511062fa44354935a1ee250c1d68934930b1c542c34943a1ee23fc4a1497b8aa60e243b44971a9524d0a4b0c3c112c1259e266889e92c31c54998495d8816127a2b9c5190ae652323e4c51902b6) (ReplayFast.packedGroup 6 0x250a4bfc1dd01a625a65c3897e8e9b0cb42d785a103be077431a874d27ca08e41a080a512d2238a4bfcdbf04ba3702471c8db11c64c6429184ad27ed1d360ee861912fe26347518e7f04ba238c291874c931b077436d8e8f1d6a3bf412e852311c525fe78786db1d81234e4698b8512d318bc1578eac85af0ac416b490983be078c1e293d289bf0d1426f93e50daa1b2c75a8ec906d6300c1da44df8dae1b640ef81dd0472137c07b8f071d6a19ac77944df8b4216cc34e84c703ba46c426f8e8f1b923c1c75a8efd1db2096c5dd48f98aa234e247ad1d9079d2336960929326ad22e608994a2916b0e141c388d29167249c4a38887075a0e1461948a58a3e24c2433c867114a21e2433cbc3116a24721dacbab076920c646f885f0656236a1dac90f12660cb4433436b86d6233415788f886d70aac15688de868b078c0ee836b06c60ed41a482ed10620d1204fc8b31172027c72e48b9860e25fc79d48b39ec625fc7314863872a18bc256909a87af191c0749348876b0dac1df83bd07820e9c1eb83b5125a23c44a589090722090c15887250eba4abc87b888e876b0f5c1b583b5255e0ef41df88f70036008c0bc8e5310c50ed61da935a912b148ca5243b587ae22cc1b583bd109a1d8c1da8895121d0ed6423875306d60ef41da92af10ce42341bd88a6876b21343b1884706d60e9c158941f07690f5e1b583d7116615441df83c1074e077445c88f111a623341c8935b108e40c4378908d12d2300245cc5af0b4218d42d4836b227e22cc1df83c1117224b447a862f270d22e61b583bf077a0f041d388b9072a252c48482b112ea090c88d48b98b5e168431a85a906d644fc1df83bd117218bc9c388f691734cdc4ba48b389d60dac1df83bd078223b44cd8947120a510c4934895a55e43dc43243b5a1ee4abc42f436b86a60ed41b583d8868b0d149f243b586a60ed20d0c015004606840a543b591660f641c18399073a22e446993e507c222540ef81e303ba1c6438a86cf11da23c418d88db076a25a62ac8c07108e1fcc4acc6fb0cb615da45cc62f116700fc83188b907320d4c2d781df03c207749f283e111661b5488f80f11d5a3b047448e9b1e160a746f582cf050623d245cc1df03ba0d4c11a48b38b5e447c0ee8dc51d820f847448b8b0daa234c1678f0a8d2b07840f1839b28e61a541c048a590ca049c42b44eba55a095a166c4b5228d0b2606a827084af2fec00a802304ae244c43682c90ab64cb44b493f50c7e0b34954814b1156047460542cd8b5e168446f86350c5e3c22164c86d1226168400a80230b661a740a888b312b1095e166855f265a13ac1c58bfb0b5e1684954863504ae217c60c88f084af157c996838b055e18bc78782571e161bb436b88411d821ecc19691f9111d095e31781dd1d120abc1c582cf05920d641d687a90f3e095c0698dc489d70b342af838b2552234c99682af17bd0b365fd85a1002a008c2d9814b059a1a745e488a51142247408f84ea914b229409088b5823a22d2452c01b004638bc346898d0e26253c0bc88a512790b362ad932d00462fec00a814b07164fd460588b917ae0b345f98bcd10ae231460cc32d20c12f3608e8bcc97e70e2c4508bf317be1564423866719490b360ee8f01059a30625ebc55b17f6307436d86d510ca40cc60a91609173156c99684c717f622e45eb4c1d8b52006c0ee86db0daa1b3c819874d213a3054480916110fd0b3678382cd1d0d306631f892c859b0b341698ebf0dae3c0a605c55b265a4fd47198e2d1832302c7154c1983ba38842ad8bfb03be1b6c36a86cf1c4a40cc7178bab182a0b3c18f890e982b006c011817a9817197c2598e26916704844594bdf9226404c4964bc997f62f2443c47098b5e16a43868bdf0e1130262ae91f097733a3c76482cd1771301e3a9903126fe411c73f4bed864e2fb2601c1df03c645f2600c62f11292ffe1ab8b3497f70d5c5fb4bf9a7660c945fbc0a124012fce970892c97e3156c9964bed99524cfa59ed0310ea60e449bf90471e49263645a8b3d131923ee1c288fa97cf0d045f1c6190dc12f6e1d78bda97c30eb45ed4bdf878e19425edcb8d208a015245cc023003622e408e891d12264cf41c4817b124252340ad902b0f522f6c49681bd032e39ea5edc913129e243c5d593189173228445a88ab267a0e1447d88b897af219442b886d179b223c1d693e9261d2ee61678c9489d7077c5e48bb90e262f342ab93ed122624b41d6879b29420c945d5815702b6243c2758920979b228445588c5171a0e1419683ad0aaa1a34a33940329360ab441a88a7112a33ac44d4bb9979216842d984c70d3a008c00a814b177222843468e3e97732f3448991a50ea21d4c81587ab291a24845dc90f7121d2ee61d6894f177224b419281bc979b1a342d085b3098e1a7471f4bc990ca4fb442b4bc3823e048445044f792023b7477d84f71c952efe0b984ea9773077c69484ea976f077c0f18be9039a33f44874bb5909a4bba5d9c38f27d52ec62b5940e97572eac194832710d92eae432832b12252e9600a802303c6077417682eb0d360532106c5bd24f60834404800124412e8e0ef81e30d7a0c6a5cfc3ad195e250a5ccc8d310be047444a4b8b970e3a2412d8eac970f098412f8e7c970b16bc2d08634970712546ac409d813a07c411a4b818bf6)) (q (ReplayFast.packedGroup 6 0x16ca106c4eb0abe0f4c1a682c303ba3a2c0ef8e9d03c63b0c17686d50d923c0477b8f1305fe0834214844523d63b4a03fc07f0e0a4fd2432c1e103ba0b2203fc1dd1d1e0d8c0f0886504a609c4a39848709063b64779807f087e3bf2432c1dd1d1e3ad42d785a10c6a0d14787825d10bf00ec46f449d806a2cac8864285893a37946f682851bc521464558913002a008ca08886c8d2b1a541a2483b877e1a523b6c89b0c822312272c4ab12f50dae320914484af0e5c2a88c8905a647820b0c1611225074e12c855302c20dac0b0823904b20e240ef81dd03a613941d6876d177e223c60387ab04ad1db61d684bb07120054011832506860f3c47a814b111e1ea434290330a5e2dc2272cbb1078a055c5d1832509930eb45b641d383be078c0e986b7078a50dc1a1831a83a7074c447834317ed074e0b08259075a08e40bf83c903ba095c3d58753201a044c0e983430e362cf212bd3e90df6154c1c483cf07a24dfc3f986630aed074e2a987ab0f621d4c3d3837b0ff221fc05d8b270aee145c253938910e5058611c84c702fe0964493885f04ae1fc43f9902b0ea640c480688f902261a14264892102c25234432416190a2074c0c283ad039e402c02f81611065095e42f84c709ca095c3428c950eda23e2272c1df002a008c089814b201a0d0c3a88bbf2056408449083ad20162edc59384f3078a41ac496425790be095c3a8902b09ca132625d90330d7a14bc264850884af217c2638389201a095c3b6c85103be074c41a902b0eda06141a18bbf12420eb40e7900b00be058441d476d906a40ac42088650eda0624805485f8792243c42f8bfb0769095e12b84e589ca248242fc3a90aa60e2447a93190d0247ec34287ab0f6218a405d87530f4e40340898561256e10045a089171242145c59344e5964e145c5ec891684af15849de423984b208e412b891d09ca219c432900d0bd71d4c3f988a489cb0e242c78bf884af008c00a815327da095c2a9887906d70eb45d94257a7da077c1ab825726fe0c9c3ae87f3127a2efc4c08b270a2e402c642896c84af0e249d9838903ba301c3d5423982fe096449393ed130d05fe12c817f047217ac1e48257174a0d8c1cf85830792095c389836b075a13922c1c5670b05215e34288b884730f2411c4709a09e0abca2a45eb82fe0f2412b834f04b20f2412b85670e120eb41e485b306c60e7c1b584e583ba13942f547098e261ad43844837873e16ca418c3ad29351e6e1218643106e413a3b6c3890f664eca0bfd4b102fd1d5e2b485828b530ccc62d4319a05652320bfc3190792095c0bf83250b522e941cf836304b20774272836b83be07841b593f5053d13962ac946723f21a143d584e505e10c661e4825702fe0c942d48ba506c6077c00d802303c6223c1958319129516a60bf83250792095c12c85a9075a17ae2ac949b0bd616ca2d4c2590b5205fa3aac4b3181116a61d783250792095c00d80230b52060c0d383250b660d8c0ef81e1022637e43a8902116a24f449ad88f68b67078c0ee82eb85da2d7417545a9875e15641c481df03c6463c2d483630d3e440a2d4c1df03c607742d9417f84b216a40bf45eb873e23c22d4c389075a16a42f5815716d916a61e48257069e16a22f5c1dd0792095c1a7838903be44f4a3f868511e916ce18f831b02ae0d8c0e682eb0eba044c3aa45a98b5216cc3638ec71d7a0f2412b801b03ba17ac4ca84ef213a3ae20bfc3c904ae16a40ef801b004616cc0f1817f0d8e0cdc5d28363063305ec18c45eb875e0e242ac876c82ff0f2412b834d0046006c1e482570bd605fc12c838903ba2e941cf8757128226542ac83a90edb23d494c879a8eaf1d5c4a58c51111d1d5e1d78389079e1ea48108b9511b619de31786808bd7077c19b8c15063d137e3d4902b204223321ffc32b186509665fd83c904b2095c01d839f069a2e9212ccbfb10ae07840ee88c100760eb406a905704ea2284314832d178908e61a6825680772fec26f81df002a008c0ee8831029608e47478ea11d6a38cc5cc88670072096c12e84c71b923c3c24184871de63b642e486ab00760ffc6b28ec90f6e08cc07886551e0e46cc6f8423989be20c40ef81dd098a09642f593e504720d04052885e8bd717ac443425984b23ac2262c6d50dae4f9212cc4df068a008c00a814b1c46219c2638b99181a077473e8c0f116a171c16984c511421db4411868f170a19dc1d28ead1716418c12c87f9074e1d5a469ce7d1d623acc7548e230b8e19d426882d3206e131242fc34504ae22d4157885e910f0d141da8023002a052c00d81dd0db61b540bc8e2522c239fc76282d310c917ae1a28023002a052c2d785a903be077417b834127ca1b543678c03063e24241b5864f182a388c75784ed1d4639f47588eb3007217ac4c9483189be0d142d785a103be0d345d293e524020d8c30c8635110e3a8c75a8ead0d9e43643178830910f16bc2d08ba50c6a0e0c1b183450b52077c0f0836b053a0a7c078864d0c3a0d140ee88870e26217c459cb8b12d2371242fc85f1062238c4764887868a07746e48ec9171620c226fc4df0e9b0e840e244df868a095c0ee84df110e23b4493832d11660d047518e7f04ba1d32459c34504ae249c443832d11651d362d793e5223e3b0226fc4df116a1544469874d10be25fca1388410f66) (q (ReplayFast.packedGroup 6 0x8865e08efa810b3acc1108ee500ba179c01c8429005a30ac61685dd0cc23c4c1168dc70056199c0428f0d0642179440691ff1e2e32ec33f867d08f2219c38382990ca508b604080390c1a11fc23642218072115402ccef10cd63aca01cc039064a183401691eb0dc100e601691eb1e2e16e476380391d1a077492f84c7045a088477d8eb31ac63a7c228927b0cc2201c405880d1e2619543f0832123661fb46f78dc724fe005c45389010a4900e676380611d3e089c6b1802f1d6600e40168efb16fa394402c818f250e09e438040398072079e0308e9e8073089c6b1843d007100b60168eb2832b42a474f402d805a3c1401b847d117100e68548ee4806f199c786402d9c6200dc6f78eb300723b9433d8d63005a495c74f80571d1a432c03d8e51178e08bc76340399d6600dc6f78e3100723bc423f8dc70066020e0418e9f08fe371c055847d1e1a259c3a3876f044a07ac746408388fe371c2fa847d1e1a097c3bb4039902200de718803700e601ac03b80751ca2358c7728e9f005a172201bcefb21963b9401c8e8d0462358c1128e9f1c620654016805b006e1efc21d8e5109da021c39c8655171e4a2c8c840399c62018474f8eb30d563bc423f92451b8e3b9477d872104b600e40ca805d1796020c78b873b218e079c36c8ec68d5738c40308e9f1df63acc35587218456358a355c4a700720204226819502060224243873b1e1a431c3f745c9806e3bea251c1991df50186759805780ae3b940308d6309463b5c33d8f05117201846b180571dca128c76b867b0b91128e25186ab1de1128e2518def00c2358c02b8ee50cc63c4c93f845f11811aae2518def00c2358c02b8ee5248a17262d68f050cc23c4a251c0611ac6015c772807109463bc433591b91e09128e0308d63094603dc6e344a38b92096c24ec0ab093901860308ed70c0a1c8478280611dae1724017805b00ae3b942518dc70f6e37bc92286aa8e43018476b80571dca199c39086611e1a09f440a8f1280c3016c02b8ee500c23c143ba918123663c4c6f7927f08aa22e63358ef08eeb00bc3ba90c724da1fbc380cdc7090e3c32030c02f00b6015c772845700c21c046f7828324c61cec39c90c70caa1fbc1058f0d0b12121c91f8dc68e03015c772927f0e023c4a030cefb089a018477847b78b921edc3f788b91e191c8602d84490e42195446d48b989061aae3558ef08f6f1dbc19092630c0b111c77d406180ae3b94922867b08fe03e202bc06100ae358c21d8efa8b7b19a4378406180c2358c02bc05711723bc2030c5bd0bea01a401787b71de201846e384a30c0a170c380827d1e1a47b478947b7805e16f42fa8069092a3c4c2ed85f70e761ce486386550fde082c786827d2245018623f8ed700c21edc5c940618bea195403088e28b7b01a478285bd11da23c46b1866b0946231477848f19e0a23b402b8ef111e2199c786847d23fa3b5a476c8ed1e0923c678288c511db10e477d48c59b8e01a44628d6311b6195492488e381e637ba46dc02f0e720212462c5bd240a195407891b31bdd23063358f0480af125c6f7805701e2371a02bc4951e2619ac78285f70cd23c3478c86210daa015c78b876724b522e62fa80f701ea371c6f7825b006a1dda380c5db22521c0245ad0991ca1229e0ca818f1c62005c72848a18d620af418e40038dbe000c372489b836216d41b4488f86f6423c5a2488790e634a243fc24910ed21e605181aa8f4b15ac3d2487387161d7481590310f521fc4a1383d10cd215da3b4c4ab0ed121b61c487a90f5640ac3a9900b031606e2433c067133d217e1df8b4690031c54495431586da0c523a2c2ab0e891fb602d91a68f4b05cca0344eb855613aa3c8c6b712111c0602d91808d930d0c5df43db87360f6a35dc3370fd90b860cf82e086230dbc18846578e26253a2d9c631183516b622e91de85170e34a0c426184c21e92144c28b051114061559416843b0f0c10e44eb872a331226fc3370cad128e01a929083fb172c0fe437d869e50c21adc34327c10c461be86ba85a7148c2bc425987821c541524239875614a425187910f9e0d6c5f541d3927615d20d0cc710fe105ee1cf84ea8037068411c801a82c307840f186e707820e0200dc1a109be006c0d0817b03ba078412b8865073e05841568865073e07740f0825702fe096448282d303a623da0bdc62903420c4431481a103c2077413883a3073e22ac4898559270620fc3998ba117f621b200dc1a103c2077400d817b04ae22ac06a8271195215641cf87f307aa13ac4b144df83ba52b2188c0bb01ba133c455417b82f6068211cc39b10c905ee0ef85ad10761b9c9fa401b83422fec0f081dd04ae09640ee838900364ecc65487aa80370c940ee81e104ae0f240ef80150036008c0f193e52402029403184df076a052c43b8c0322a608e407883110d9605ec27384bb04ea140423c44df864a0e7c5d2445b878e0e02169c38917d9095e1d1845a841b137c9d941a1868a217a03fc07f1e2a0d8c0d08865068906860d083630389068603f8363041a1c0478983c5078e077474581df1d3a0e9c0d08ec305fe24cc45388f702fe16cc156894704ae05820d0c6db0dae3c047888ef7069a077474581df1d3a0054011816105a638b40d0814b1ac2061402d802f08a22002106c71b09d608340bf88ab069a) (ReplayFast.packedGroup 6 0xc948b9434587d60fb43c0432f87864db20dbc385023a47140db4321872e426a18bc561192a40f4089883f220a47ca179cb8d107e0b8e3d388a485c30e2c60b8d3885bf01dc41742cfa8fe44f20fec61103de40540fe87fb049a1a4c03f4299870e523a13cc3bd16c24dc410883750d3e1bdc14f4239855e1392116c7b10f4e1ea481083af0aa22564028422789a620f2111c2ad2025048638982e2807b00f409089ab024e27c2090c11d0242290201eca2513ae047c5704015802a00f201bc015006d088600a889a802f005400b4095802a025210ec015101d082e00a88c883cf005444f40cf802a033a0a4c0150291078e00a87c083c300543da41df802a1a420eec0150e79067600a8696832b005426f417f802a19120bdc0150439058600a85d8829700542ea40c1802a16da054c0150b69022600a854880ff005429a4027802a009a032c065232501662ae857f0a762cb406993030ea900fe2778f768037062c0cb8e5c802b078400a81dd04ae16bc2d08635002a034c00d8ead03ba39f400a81b51b8200fc01a80c103d5006e00a81e103ba095c2d785a1003618d4069803f83ba22ca01dc0d30205008e2588102802b00541a280890736094c05d94730c5200fc0b0801b181e1a5441d807f099e1db200ac059002a02a40f184c5173a00ea00ac05917f605ec00a802303ba052c05484c50e3600ec3c88253076a006c75186d111a502a60548eb480b322ac5fd85af0b4207740ca88ab04a6006c02c885082f705fc0ce817b10c9067645585af0b4207740cac8df0c6a18bc5c584ce81530abc00d408983c207748db8344810f12ac84d40858956190c074823928a5020e87b902d2009018625a916c80bb154496e8b8c80b70ac43924059869a20da02bcc7507a101462a88afa808706440c68d5c807b1a4401b403987160a1a01bc5630b6e40ca018c23d008608da016c10500be1c72015c0391e0a00ac76b802d088a3bea016ceb300723c143308f13006e00e4015802d00b211ac01e8e9f1dae358c0188f05102a0a6c6f7926309261cea01ec02b1dae00e478285bb24f600b46b1802b1dae00e47828efb00ae3a340ee805b100e203432a8321236614343f68def114e371a016c0391e0a00ac76b802d00a23a7a016ceb300b200e4782802d0bce3b9422e88b8805b3acc0158ed700723c142dd803d0cc219ac7898ef10b5a00b40158ed700723c142dd880921220ff426388072226016422e8efb1dca17bc5cb90991e2e38c4728819d06e6041c3b88e8c807b00ac76b803d04463a3202cc05d1d66203419088070caa0184772802b1dae01646b1803100723c149318def24fe0bd478986090c0e3a7a030c02b1dae01646b1803100724ebc782405d80563b5c01c8f050b7645643078ee500723c142f4819480b300e4782805d1dca179c02c8e9f00563b5c77d8223044e3a34763872b0f3a38c4404880706e6444c45a405d832a01660158ed700723c14028ceb300a237bc2dd91b30caa201c93d40519d66014407a8ef080a3230401cc0591ac600e40288e9e80b3016401c8e9f00563b5c018805d00c21dec190822080c300e474f802b1dae00c403080830f79018601c8e9f00b600ac76b8031010a16242e0820b00c23c32042c02b07f63b5a041c73f0441018613e80391d3e47b48928eb280bb00ac3028ed6807300ac76b822b1ac618140158ed70456358c01882291d8e0894746805d0e76431c927803880bb0174718802b1dae08ac6b1803104523b1c75982251d1a077c93189e11bde394400b91fd1b8d01760158ed70456358c01882291d8e0894746819316c61dbc190929b1bde017477292451de2110c5b7405d8862150a02ccec70db63c6201ccf170daa3c62015c02b1ac600e4782805904563a7a02cc0391e0a00ac6b1805184623acc02b8e8c807300ac6b1803908c60162016d1591dc900ae0288f0500c239440158ee500f6432a015c02d00a23c1402e8e8d045e3b1c0308e51044a3a7c0838efb0332077421d80831bde01cc00b8dc7005602243df873909da19548c882f70305020e02e8e8d00a23c141128e9f1df610ec1178ec703323acc1fc924880c301447828efb00ba3a341178ec700c23b9417982251d3d018601680511e0a0174746822f0102055c0d58efb1d8e06642e7804f08ae432c92b91eb080e006474f8f17098e0cbc1618b75210a052a02ec0511e0a0174772925703cd01760288f051df610ec02e802f00c23a7c0428e51031e021c39d8739218e444c84c85ed1e2602a46f784971de2020c75940a985363acc8f687ef1e1902160308e9f03be00b40288f051df600bc0278107045201e47638027177a0214054873b1e2e1d0c8f584611de220440ef80171d6649646e340858b8e00bc5de82cf24e1014602c8039085200b423f847d1df6371c78680511d1a33d40c2818f04f23942028c051010a3a7a028c039085200b42f48051045a1cec39c90c72226100414c845508fe11f477d8ee51b8e3c3484c81eb1ca20b84746429980a2020401680611d1a0b7c97b8b74845b00e4214822d0bb63a3213cc107009e100423f847b103a43f2116c03908521fb46e3802d00a20b7c2128f0d0cce3aca028c03908523b1c2818e8d00a210a4251808880a317a401c8429005a1ce41908655101a0c5c8ff8e511e2e041c65d908500a1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22c219dc33b068b128c00482cd132e1c8c31b83b507f20fb41f483eb16b21f2c24f433b859a0f7426a84d70676056c448433b80120b341ee84d509ae059c4a683bd02ae0fe42ab84af06764a841b283450639135e1fc855708a913561fc855700120d145a143dd80120fe400385130a2a25f443a83dd0cae2464a258938898b1c8c2628b42895f1c6400443b580121c641da43458d3e0d12004c009296212bc4b544c58c6e1a7c26244a187da0fac3d143f987f20024166896b17e2256a1fcc2cd07f2128426a88c709ae41bc44844d7800e25f425189970a3615640ad845489ab15a495844c587da0fa41f5849f273213e21a2c3ed07d20d12250c2cd131e1c5c3ab43f9859a13141fc9323131d0fe638c81c3073a001c1f483eb16621614448897d094e146c1fc87db0e62128407492b91215131616684a32646265a166c2cd001212be00384af12a50b3638c8585094e0fa41f582cc88bb0edc22e44af87d20fac25482cc8947159c989449388e601fa22ac3ed07d21152231d0310ea637e442b903c88b3159c8bf41878296009c20284e28013001c004818700b312cc06c8058830f52c4003818708b212bc4584459875e1564231418787da0fac463897d0712156422c92ce8013061c00480070aba12cc8b692f3132e124c4be40098946157426284b322da0022262c4b30aba45b42448007095e25ca004c007001222ec28d88b080130fb41f585590f4600243a891a487c70f8c27d418789661574003887525e6061a251c007094621d42af932d030f12a40c3889089474aa42af800709464cb4259916d038a13541c184c489ab146c2578996898b25f48f788e48947157c259916d0946157c259857f0a724aa400383e901a630249d186350b46107c76e44a3a962001c251896f131e12be25481868947157c259916d038a0e842448be11245061e1f483eb030d00261c583eb07da1e8441f86ef075e1e043ae87b10b2a162c47f80550012207c34744938a3612221a2c34524dd12261fc83e3291911e61f683eb257a2e52231c3ed07d6118a235c389065a473c5d0445d81d20bea22cc3ad07da0fa41f584a90f421e043d887cb07a2197424f4457856a0cd45d7431788020c5c3428be50a6618a45a690fa88ab0d143eb84fa884b1a14378862917c90bee1f483eb2176073a0c3c18725c10b3698781878c7e1f32003c4b5000e16120a4c3ed07d614b43b281cc80c3056c005c63f2289001e38c80070e26061c03082cd118e05242aa800b116d05261d6849280171004257855b07ce0fa4005916d1d9614ec45d90fb02b623ec0638e45114601ec0a442cd80c20fb41f582cd16b20bec00584010a76034c41442fb8abe12d40e2916d0742260c47d891e859b0eb43ae87ab039a518c0c8818d07ce0fa41664061830e22b44b583bb00c2257c47f87630911061e1f683eb0ab20e5c3d187810ea21ea441a875d1bf2468c5d086ef21ee044c34281870316056c0c493b312b6528c4af418ba59207341d6896a830f044c0c392c9125e0bbc4a6418787ce0fa40c58187059b3b3c76e84591ab9091e2af857e82d318a48434007895e451c003800b0ad20fb41f5886f12d60eec977884716b20d144ad855908b9001e003858507ce0fa477384551db1002e2ae90aa800f0eb416684290ade16542c88713084a13b429387df0fba1d2c412800711221a8c01586d100161d740e6815710f1002e1f683eb16b20d142ac8456800f0e2c0034009875a16542c888470eba1eac83581cd235a4eca003c845075a002c00480070b2618fc97091ef20ba4514423824702d20bec39244258e260b341c584290ade002c003846b084a149c44088bb132e1f7431f93630e9641748a28923064e05a2212c38b084a155422b847910b242148f7886088f340a406f84b51229115e44888c708ae263a212c3ad07da0fac3c088470eba07340ab84f326361094448446b875a0e2c1f683eb0ab211ac3d187810ea21ea4423875d1bf24ecc0e68113064a055c27981a726362242235c3ad0926265a1fec3ed07d611aa166c47907fa131425182cd09be4d8c26a8061130513562af83e707da0fac2aa87e30fa6135c26a81130d1a0f4c49183a322da4cb446a84a7108624ba26fc3ed07d622dc5ac884725c2118446342cd89be0b3445644df8abe12d48b685850e32257a251c4a3165a22ea262c47907fa13141d6855907da0fac29687650eb2073c3fc80df017612d405180fa898b1314269c4b50aba45b2262c2cd12bd01862af806089470f9c1f48edd1d9e11548b7447996521c64437846111220eec23c849387da0fac29687a1259e1ecc42691f90cba1bea230c71316510ff61fe83ed07d20fac23084fb02ce21a432b889108f211aa244c84d261d11e644883e707d215642aa885910f612bc8b484010c7e14ec7d48fc10c361222230c3ed07d61f5c397878110921534996930f11210ff61fe846088d70eec231c7a1176911861f683e907d61f8c39784fb02ae1096051943287fb0fb41f4854d265a12d405185850afe14e42ac855508c213ec3978849261e0ff4212446182ae059c0d583430dae22a48b5893e88bb12bc8b48401228e14e491588ac88af04ec8b48539214110964c7856921550ff659688c687f74aec3f143f987da0fa40ad84fa876b129c2c243738786084414f820d06ea) (ReplayFast.packedGroup 6 0x4a3233fc5910e8119f62a9854f14711426284850502e24772004c6b9001119ee5848a3726862b5a322c7f30ffa1ecc2d046338c66191421787e88c8b3b7c2248d588c673b2c768843d1aad186e0d892548baf175c06480268c1f093413b445b8dce092422d46098b321a74370460784ee09d402685468c0b46d485486c88bdf0ebc3f88ccd0ff917b6298923686470ad419145e98c6618c403f45d78bae009a2edc24904e10b6603382d88bb317644f2832713b5130626085088bb30cac1968ad4801312ec0ef8009080652ba2ebc5471e451756260868281270d2c0f7809327010b761c282dc88d305c423442e1864e1a3417045c9895a43b22e0c17125d916ee25d8561105511a60b680268837106c23445b982da04ac0d34095804e02549b442d786520b5a2dbc019001e05422dac211067e50022d9c5b300fd16be15d802685c70b8c3d845ad8d5a07721f5c4bf07d516ae32191568b470f0c99d45a187164dfc9d9459d871e06ea2cbc59d0b55162e3148cf081af0e8c06b45638ac6162a2c4c753203d00b634788230b11001e003802c8b2b001c419400d800e00322c9c0070e511646003871c8b17001c2cb4589800e1f922b8c0070ffd158e00387268aaf43d455c45498766056408f94a08a870e5461245358ab22e82296d031051644521e5c38b07560f2c3d5862f04860a2c2424425884a1bba293c317161514961e087152681143615a8b66852f084414b42bda0be09c42eb82bd10cd0a5e14b80df1919140e38a92ae89cb1a3424244e3877a0ce442d44df8eba1d7c392879928450bae1cf81ef056a0baa26bc38723dd135615683ab21e513161cb832128f619748744085855a021202bc2ad00ad12be439900b039e017c2a883d501c60ff43f944a180be03841fec75307f9122e1db84ab01d217e2244c551293511e63178395010d11762ac883087fb001c1cb85591bf206ec082803324850c161dd902b20420c143cf43ed856a0ccc8b943eb82664282116c22d23f10fa61b18cf686631d74423906b25921a7c0ab833087cf1c649664291852201fa166c1571761062e34d9276800f0b3400341498d360bba004c6b90d5e01fa003c0090ab2001c1f389650292267400483eb07da1e84426931b0d3e14b43b287a30f5206f41f4818b2582241c18080df287625221f4c009000e0f9c4b28389029226741d783ed07d61e8c3d0852d0f5221343b283d129161bea1f3c0070292267400483ed07d6156425087a1106a213499a904f12924d3447743db81461004258846e85a30e240b38b6c852313046234149800e05244b283ad00120e5c2ac83ed07d61e8c3c087510f5220d43ae94751bf243d405d89071a724ecc37883d105a218a445e8929246a23ba0a4c0090ab2001c1f683e907d6096438a89910f461f443c087510e621d743fc8be921ea02ec4a4890727821adc19e90e11c520f6c29d8637093e129c245914b091d00de32183b70521002600382cd118600241f683eb006e26242aa81491322144c28a897911121e8c41a83e7133a11e45c6894912520d0c35243e7800e0b344618037131200240a489910a2a22244b0896507d60fb42aa87a3106a2e34a1389290c5e04e466088ee8293001c16680371312155400483ed07d60f9c44483fd133a09644b283ad07162d640a487ab03220f3a1fec2cd000e00dc4c4855507f90f9e00382cd006e26242aa83ed07d60f9c9ba892887cf001c16682fb11850f761d180d1038d00de01b82cd000e200c461414789624e2201bc037000e0b3406988c2806f001c16688c30ac600dc8458964806f0eb416680071186051c494813b1112015447d87a9132240ac81090f5120e00dc987899c806f12ec2b181af0dce1ad45d8856b1882141403d854b0c92192c01b43b5880212c4299848a87030cb4a3143458aa220c217dc13909864d440f38171011a0692166c55107da0fac3d1870280130d1400485510599086625590e5261d00261a282fb0012001c4c8821907ba222210cc00707020864494832d065225944a4884526d6241a10cc381064a001c9139171131215548468965075e0caca4d894911de1af415a80d120ae2eb466b862323a6086403f4381800e42344b2901128c50d1617d8009000e0d141c083e7132209644b24381800e0f9c4c8800707ba22241da845507020f1c48343b5800e055c0ac8bb11292262435d83b487bb001c59683dc8703034c1d6838b0dce06bc0038b9f11de0e8c6608455120e09241c08c8116da0cb44944455855a31f201bc1df08ea00da1a2c00707ce267217dc2fb07760bec00388c307d20fac31f86fb10961cc4255849e85f7002445d88c705f6096445642fb918e0eb400388c307d20fac255845d0af20bec44e87f10ffa037c1e390930f66127c4a186372146225a004c009000e230c1a28009000e154446143f987f20fee05081a287f305ac0b781e6801300240038565165a410c1f38989076b0ed449443e787d60fb42a8921087bb26241da921f12510ed61f383ed07d6155434683fa8013001c00488890aa2001c444834587da0fac90842cd87d20fac31f84ab0ae2127a004c15b059a002219dc5510ae90b362a884548013001c4618489211a2592003c34506760b340048007211a231a003c007076a1314004400786760b3425783f9000e0d14289897d1662)) (q (ReplayFast.packedGroup 6 0x13521bec34f0d360df496f86e50dbe0ae43c944df8d364972141caad03162aaa140c5610f3907260ac84df03920a0c1408796918f457c020c047008203e21c6c38d04860edc95a84ea84c30e341db82608d830eb44c5410d84220f0c1a086b70d8250ec9b8832f27a6077407580ed021a185c0188026912315ac62086b50c9601ec00a419d8ad6310435a819d112123160b386a125f111ae2ac846a91870edc96d48c186220a7a0c3c561030d1bce379878a8ba7174c1c8941a917b0f1435b8343117705ac9ec45d38f16174a379c39120621bca162c401058a43ea45cc3ad21ae1ea43d5902b039e12840e6489f8ab2526a2e9c0e90b550b1e1a181a8858b11cc24685d307690986121862f058e0b14130889e8d472da43518bb0916f07340e7878381c6017c1fe42c78f060b1c8ad82628927123486f8403092522d66cb8dad085e362a456c6d1115922ce009800f03051b4645986d1103d22ce21f844b089a361a458c07321a6014a457cd9d28c210e46c748ada932366a008c011279d22ae04d8091004d22a6083912e860705bc0b580a8851b0ab4146429580f206aa097c3bb0486191c074872506060a52088c2bb025e044244bc0cf112d03ee25380fa914f028481f48a38686468244fc2ab24e920ce419807e913b184403f489b89522d5a44bc48d091e101423a8026912349dc2844889825e052c0678f228e970e1c3a548819752092c42d487b86ea0ae45bb47bd95fa059c58f41e183c243d20dfc38b064e14b4a41412d82ae2e7a049c34b0125035e1d180d701a206fc433812b0fc9024e049812d0f7921d606280a908d24baa1dcc3b902ce1a84941914110960d7c968467385620c9ca17426584ca19cc0f2937890df02841ab863f10c24512436c641055a3e4a434c61703e608fa1fcd37b02760fe219fc34f014221a204ec21117de21fc19f809c90d307f45e845b5875a2bea0fcc3430d6e50fc050943b04222fbc11a85b5065e03ac0fc8026813b03b4075809d004d024e124809290cf028407c4865811a4e12430c1570355216e096813d004d1f4e0ab91068d331adc1e3824911420c740ee836505761f4a049c0930d31216619f93b08e1f077438741dba7562bc20ecc1d903b61e7a42bc63f26911d2e3a5932e90a31904435428b85161eaa41dc2ad055626ea3a5cb7f0e950c0e18192f4906f05f47324833878608441a08161280120bea02946290570e5c59c470783de415c3838b5d115d207640e841e90530c9c168431586820c52411c6631e01207e7dc8fe1088e367217ad0bf05ea516240ec9350c0242a4150405b8722016a2cac1050b292056389937c82431ad409047c98aa21f22408c3ad07160ffa352c551284d158e35287b0882715441d68b2f00a9104620884130ac5203e1cf850c901b1d443a9875920421fcc4209357197e15da286c3370a190786816874a838f07840e3480b97d229c227ec69f09f907e60fc81dc9013034419981ef20ae22bc12581e1011e085c98341519efe4f640a848078a324f523ffc09101f91f761dd87c886ff0edc3e44195832a0dfc3ee47fb875a0ffa3bcd4b706f51c761c48553075a1c742ba81d30ef209a23f7c55109991fb681889748fb31f644ba47e9a66a29c2240c1f5047d09e619c8278862b08449b8831b02ae120418a4145828a04cc3f2c0eb01da009a053d02b2016055c35e80a6857b0f0c0d783a30492034415e90a28fc70d0410880a5278916be07580ed0b5d1f864a18a048fbb0cdc105471d87121f7438e93b30ea2064459f47df86c641ca3eed00d07121c740cb93b28fb7250c50147d782b20ecc19147d381524d2a39fc5750a461cfa3e8d0a928d91f368ee85048a0f141c28247cb8c7e190c4e947c196e6274a3bcc1890ef10b461d982d0876b15841da41b7865a06da0fec34d03f91efe72c8e568e3b154c43642e58cd21c7216cc2e505b116d61e185b48f7b0e7c98b47b78a2224c23dac515133114961cc85248b530f0c2d447a1872e301a3cdc2ab0f351e761cb8b408f230e2447a458f872e163a3c0c3ad04d1082e1cf820a8eef15441c581d28eeb02e401347578aa60e240e9474986561d5a191c11d2941050e0ab86ba801b1d240064029835e0f14362856b1a5a1b9c15a9199028604c401485470c0605dc1914771873e15e23b7c3250af11db650a82dd14251d5e1c493188e970e1c5a546998152415a2c4d1710d3201fa274c5cf09d115e681892e90b11068625581a10af1075e32081d68e8f151c138464f8c4217dc327474386a208f206dc24901b6092483b821303ba17342eb473fa1ee2bfa39ec18d1ced183e891860e8e7715ac696473999e252ba395c6611ddd183e30786508a0f087c28344098c021022394cf791ed2111c6b9453ba4a614120c0c1811a8a35540cb8d5c8a5f14bc29d84908e4f129c7d141558eba40ac3a990310fe20552391ccf10a091c867bd871d1fd619847f7471d8cba199c7f6410983620422383c1ef18c6415a381ce371ec206247304701a2024d6237bd0970d9e17f4633850a8daf154c28e89708da311442228d828b1b0e5c423858d10991ae6452908f16c91aae0d083d48d4b12aca2746a382ee05d42eb453d8a7a474a34ec22b03551a5e8bb90fc80f712ec282807b22fd1a562668a208d2719141ea46918b8a2e32347d27716ba) (ReplayFast.packedGroup 6 0x40ac39981cd0fa637e2092c56b0d6a2ec40c584bb09be01ec28290ad2186182a070c62f072a2142014c553076e09a49c7857500be03843f990310051037622e88b88053413c1fe40138052004c0928151153a0e6c06e921515364abc8858715154d03760148151153a037455141518052054450983890aa60eb44798013030a21cc80581cf02be1eac2c7875307dd057e092802902a2284c06a83ad0aa621cc0e780df2016055c0099463064a02840d480fd0226129c9ca8df882a34214092c0290026294c0928a9d06aa218c4ba8a9f107e423480487331712284a092c029068a294a011c0a3004500a60098029024a15445b9855102a20e641a78b3314424d3406a8ab30af20ecc3ae87f3039e15dc06f84a701fd05461a7815105c6057c3c982b714b50b8e1a7815102be0eec1cb8551060220346fc811305c640248158a590fe21722180c34f02a2057c15bc3bb072e1544827880d106a37e4815811305c5057e5308863209e2b0c41f8b912011054690f8479140104962928029802600a40a88125075a0adc599815f07160e7c2a8856f0e360d1c180837d15920fce11684c5067f198c334886a860316ac2dd8aac856f004c0148151024a0eb40af833f06020ada19fc01300520544092838b19a61a94314833e860316ec564415f86022ccc1c5839f0aa20d3c2b7871b0d460d1c1f9858d0b1e143428883d10fe615dc2d5815f159916ae1ad86190c090d1e2a8869486032ccc1a3839f069e0fcc2c6858f0a3a518c2bc875d20160c0437c8ac3014218645e843478716154451085ef19a608b42bb86690d49054600980290b561cb4347834702a22ab21a3c013005216ac347867f056f0eb42a8834f10e6402c0e78be902ae037c56282b702821a6c3f58347035119fe35a8013005216ac396867e8d1f2ccc396834f0d1e1a8a396c3ad0aa2221c35d46a38b2a2852347cb33075a15441a7868f0d461444a2f46a38b2a2872347c6b505ee19fe1d68551069e21cc80581570a16425c2dbc0a1260d16ae5998a17069e165606a870685070ecc2a8857504d24e3c3f981630ea60ff405587f880531544009834f0ade00a409283ad05061a6c38d8bd50006526c52c4283802600a409283ad071615442ca82830b5614443db91630fe640c446d86a4850715441d6859507160bec141858d0b1e0f441a28a61098a057e3319356824b009455e40298aa2057c1d680290142221c9d2402982be0eb42a88595024a16ac014851124621aea2d5d49b14b904960af82fb08ae04922cad49b14b504961d685512936232c500812514a9057e23c8a5682a307bc68b412587aa154c1d687f10fe640ac3a9900b039e4034a3a805f02be04940a8457d8cfe3122141c2830d2900a628887b704d21ff40b3802887e70e7c1d685510aea1d5c3b787f287df017c2ca81b8868f02342eb433181560ff218bc85b03590b8e1a381cd02ae0fea141c5530a9e286a0a8cc49015619fa014c7b3120d004e0098029138e054455185190aa22d243ee94a50fe62a9c54d903112ea503452941518052004c06ec259004a2a9a028c54f16e5004e01489c7153a0eb400987c91545004e0148a9d00261fbc55340138052271c38e8a13075a1ad42a8838b293621cc1ff8a53039e2a6c1d18cc101ba037c35183c50b6e2a8428f84ab0eee426c192862902a2004c3034029805201442a885250f810146292908d00a2146428f8283158a0c5c50e42838a3e148c1a4908d07320fbc171872d0af21d7419890f705050b8e28f852306920e641718283056a0cc48188b6711c90fbe5108ac90d1e2b0a171c51f0a4643dc3ae88df0d3615843ce9277143101461a485510aea01443f987f106920e641de82b50a1a33dc51040518aa215d43f994a5073201442bc8a1480a31544a528575120a29548bc87f2805300a44e483ad0e9a268c47b80d511a500a6014805107e60b8c38e83ad0afa2882171c5ab073e0b8a028c02900a20e7c1f783f38a32148c28f83f30e3a2874396ca190316286a1f9cab9156a062c55b43ef85c61c7448286bb0aa2055c3c042e3942e15441f9850d222d01461718051142e16ac29183ef062d014638e85eb075a280431780508b57154439685aa87df062c55a42e387de1c7447882e3143500a60148b790aa223e428f88ed156d23e62a888f910120fca47cc5750fe640c42d5838b0d4a458c46dc9750cba19a48748a60805332641d081af24362de4098855111f2236c28f8ab711be0eb41c5802907fe2ab247cc5750fe21fcc815903107e61aec8cc861d02ae01e480585470b5725d452b43f38aea1ff43d987f32062529455485ab0d4a0fcc47c49078b562aa2482c883142924062c8924091ef12244da48f5855e26d22f5c2af14010fbe4e48ab70bd60fba478c94314010fbe4e48a57156e0fbc50b45ab92862952147c2ab0b550816102828e91df2a045889109209d162e3fc93830176162a29bc537152523b62668ac891cb25d450048e388f226d246fc47914b50c5e18b84b111be238c4e748df8a32148c55f48db91b6146428f8ac4862f237c4e7831711c7145c4e548df8a32148c18b8abe91b7273428889ce91ab026408148d3869a1c1a464c4b1062d1b961c486e48497092c79147978d3604d625f813523811e4e1a780a120751b962a986e488a7102c22946e58956))) (q (q (ReplayFast.packedGroup 6 0xf44283821d128607e4502421d875a0f4428384e70366250c50841b3a6ae18dc1b9419d81424e9a0a3c2b106c22fa20a1c21d0355001e0a1800708f2281c2938a56828706cc0ce8553000e050c08c847914ca0e3c11c83d50fe61d4c0dd81b90176044c0a38a7d0a2e003454042398aa6132a0d9c1b3033a001c11c88dd050607e45384239833a154c25741b3800e06742a985750fe6154c8188975099506861a1816f0351067600385ea815706cc292405f8d6e14da003c0070286017c11c8561015604142a9811914d604a61ea84bb05cd02ae11c81190a2e02ac082c5530d2502ae4648a6680bf04641a28551140604141ea4033a61e293a006c4bb0339001e0a18007098e00342a981290342004a006c18528a21e042ba805f0fe61ff43a987b3128600341c285a922c64034a3a82ad0246045c05588cb0af9001e0a180070aa600cc094c33b020b0e141d687f10ffa40ac3d9900b05ba163c1e840338232158c3ed4007898e15d43fe87b30fe61d4c1d6826902ae51440c28943001a16a416e900d28ea048c0558c490e82001c42c88d8801b017c08c87db11a24034a3a8033020a04a4055800c8287050c28785bf88f229fa287c1430cfa143c2df85ea8be319f4a5b867a8bd711e4503450f8286143c33e85750fe61fb453f450f828619f408c85750fe640c43a9850f2686153e4ba8a648a1f050c5038a390fb224c2286c3270a1d050e0a185530a9e17ac28683d5010a1fc43fe8a5b20561ecc80582dd02ae216453a45efa2e60dd443b45eb8472050a2a7c54f0aa6046411c8a690b7f0f5426287f28a9f0e242a983ad0eae09a42ba832502ae1fcc3a991e50371050e0a183451416153c348458f82ae163a0a1c119144e050c50145bd855600da2d4c3ad070a458c2ba826903a61ff40ab83270f66163e28388590fc116365b98ade8ae74bbc5154537868650fc1e188bb004d14962b0854b08ea061a273ca35140a135c516413f827e1014273451d8e363df2286d3430ea61fcc2a783d4884f14442134507855a17aa27dc7e915090fce34a868e87df1a5428380ed019e4c7c01343e987d2143208cc2c302be04943c98118849f40ac0e781d907dd08b61a582b504222fbc8ce9435004e03ac12788768233049490f811908f2154409283f314224d3c503838b045a0fb450285ef19a616f42bb43f3823211e42a88125072e13ec1c9851d07e62a4a19fc33f045914761d683970aa216342c7851d098a518c1e887f3064a15dc334866327061bec0a880a3151913ee08c84790aa204949a784cb96e62a121ffc80b1501046623c8551024a04649a78a07075a21cc8058157069e1aec5028be9141a45c462081dd0142055630b8bdc823311e42a882c3024a06141cb8119075a0e4c0aa88e710e6402c0e794b707dd0556092834f075a0e5c0aa858f0a22147480583d102ae13143f9857707fe2a2433480a302a24e0a262c3970ea640c485e81b887270eb41cb857528a209a43f9805f0ea6222c19881ba823311e40928119269e29fc1a785110a3a2a041be8a7c82330e5c23c8551024a15d43f887f30faa1d4c81881b903761bbc3788113006616fc9a788dd14fe1314315828302321a1c2658a8114e22d6435d80af072513161a791710d6a3104325864903ba162494b86e0895f1f642ba445b814617c40a8931c882341ac96488cd0d3e1f421ffc34f0d6a31041be850b0c96108c0d5439382ae104427d437da2e21ad4620861503b90b9e41587f284f70b9c13d42b781a2415a0fdc6e7078e327c1cf80d503f60da422d41fb873e092406a869503f609dc9a5860b004d0496161815f024a09240c5c0d520ad052607686a282870abc1c3854f0ed104963a681250aa205240a189a9106226820a1c479137621741d684ae824b05240928551056e050c23c8a070ae628320a1c5510586057c38e818b15022a1428c94a5028629c20c5c55112ea1b4c41f84a70f4e2d240c58574856f15441dd87dd06fa0adc51d437d8aa21f7438e837d11de2a04089869b10c62f6458541438d6e16a2092c1490aa200940928479140e28441c583ad07fe21cc80581431409049638e86b908f22a140928a7e829314940a4855108f22dcc4e2414987320e4c23c84c502922a5c5088519168a1544a5287f30a1a29ea0a4c69b0aa21f74506837d022605245ec8a77112a2a22262c551098a1f7429b8a10898b283435c8a8e87270e4c0128a110aa21ae4549869b0ac249dc25d882b290a445a1bec551072e0df21c9c2c302be00941c986bd0b510e4e37c869b24ee137c26281130aa60e4c3a8875320561fcc39f46f992ea20d441f902b0f4e43dc4528b028d4b523481689428d4712c43ff4695849e03ac23a80c701711a3e25888ab0202040c07680ce8cff12c487d460b81da21ea2e4d0070c99085610a8611047916ee21b8fd289030264240431185420a742fb831087270e4c2a981b8807f3e2401f8f948907040424180f883f709241cf81fa8b57186411f457997d22772244c489137d149e2a986aa8a0f040407f808d019d13165088863148d068e261813926a2030c06581e708d202340d1437d901a06e2180c01703550b8e84b850682ab0e5c0aa412fa6b6211c425884d0f1a1d8c09742b7a93628320c5c56f13d622642918526812f025c013415f8916004a0a8c835107e) (ReplayFast.packedGroup 6 0x13a40bd43938956017c16d825906e615442bb87f10fe640ac8188be907221bc43178377821a26e21b9c47913810d6608c8479136d0cfe19c933325ad0b6e0af908d067e0b6c12c848b14390b6e16d83458aa61de219fc2db0aa2146499382db211a223c2a887150a321fcc818897506fe2804a52942b14290b6e96c82d4858b12c416242d58916001c471400988e60022163c3531c8509ce16a92fe843b0f1c46b8d17188620e42ee870e83ff0d94a4a41df91660d120e5c31f11420c742ef836506ea0b6c13941a780262aa427f89c8834319fc200847303be14ca0b1c52b093d02e61c8855100be12ac372847907aa426c4da87f30fee1ff431480d50ea640c49bf87c70f6637e469c835902261a143338bd9256e272c1fb851708a502c644787dd11f628fa02fc0a100be001c010839b06aa0f641b780d504ee0e9c2a984830206037c393408d834e06ac046814a804312ac02f800701aa008425880a301fa037c2a985770e6a1fcc0ab87531bf2044c1ab81a88043001c05c869503420fec02f8553036a11e425585770fe61d4c818802103f617c46549073207a497c1b2826d0d0a162c12881cb01621b5c180833e8163154c2bb87f3206240f43a98df9072e1fc44ab8ad915ea0b2c1d9837702c61e7c7d180b107f9072e1a186b70a6e1a0c0ff817a8043154c2bb87f30042338c10e40218492154c2bb80210fbe1fca0d0c0070172017c2a9849b296902e60e580070ac20fec02f855306e61fc416380b920562fa40d04373966e017a05cc56101aa1fc43f9902b0ea640c44158df90a82162c0898405014202e2163c7f10fe640ac3ce8556839712ac02f83fb0aa615dc3f887f320561d4c1b941a189162aa205cc111058e06840ab80270a8e072c06f80b886e743d41b9424f8fe61d4c80687f12056402c81883ad0712154c213903d0726134412743938aa60e4a1fdc4ab00be154c2bb87f10fe61ff481587530f66402c80693b702ae044c19283fa8937158434a8753206241cc654882b097e162c97890ce884f0e3c3f98c110ff90fbe15688b886f31bfc284433f92220a0c56840218aa60082138c49b01ce038c3d1859309ea19e425c41d7866a082a09fd0a90c65017e02f908d027d025e04b81e2827f0284003805f03ae04fc2a8839106aa035491286290de220d4287902b06b904fe003805f06aa140c0eb813f144215441c880d5244a08e6314930a83af04fc00983b7000e017c1cd83550a060f64329836f01aa008c13b8271014207bc97b80f91456289423e80df0aa2190c0eb8813087610b46c5413f800e167c02fc007210a08e41bc833f0aa20e441f7869507aa1fc43f9902b20622e343778a390d0a0d2c09f8a3b17d2017c51643ef8916285a1bcc239067e288c00381fb02bd0cfe11c8025147d08e61bc855104720cfc25583ad070a0b0c003945309aa15dc06f87fd10e6426c3d981cd0c521db41ab815727b622f435b938d0bad08e6255833f078e001c12483ad070a514c2bb80df0fe21fcc3fe829d205640c43d981cd27660b740ab832510fe08e40508347842622240d4433f875a0e141f78347055a088c26a83d1067e1eac8f090310d1a292c253842487df001c25583ee867f12b419f8a4687df514c2bb80df0ffa1ecc16e887f0fde28d21bcc00707de0de402ec7ef14560eb42a88873039e037c02e80d5071609241e39311053a12ac1ea909b0fe618a481882751a72084c9ed81f30d0a009c0ee86ad057d0fbe1bc8007073e12ac1c5909b01aa41c21bcc08500250d760ab88c2819b219c1ab8bff04d20334083887486971b9c2b584bb176205b40b880ab8156061a180c55909890a5e2b08896851b0eac146424b870a0fba0e1c34b0b6d036e0098aa481930614092405d8192092a028c3c7052d00a614d80da800f00a402e800706aa11e40e187150b4e01420e1c587000d01462a9811914de52d42b08753206220ac02887a080bb00a400381c308f215445b98503142101465ba858a808f08941bc40338b360802014c007211a11e40198a0b023229a41c88551000e00a40128a9304b22a3c0238517095d00a6003835508f200cc2a888e7005215d41418a5b0fe229d4957835d0e2a2a4a019c033211a001a019c47900a24fb4003830104b211e402883550066283402e8427095a044c8048a08860311e402893ed14224c545c640518232001c028850314dd05ae18081ac81f709a45ff815702265282019c511171a20d481085030065011e051835509ce40240d5811302ae05ac0a9804703721d443a9902b0fe6072c2bb80df01f5143e1aa81aa89cf0d5480480a3289206ac08381828997055c13444af85ce2a1a1fcc173114d0fbe1d493a086c30d0c1fc433f8aa20cfa173c7730f6d074e1d781d2800f001c08c8b2d05ce154423c8a650d2229fa173c007038a0d9c401812b01b2034c5968565075a154417380df0fca3e8c25380230206023498280ee85cf3c8c013808d01f1087658a93ed15bd001e1b0821d05ce154c00380df09563e8c36983b3076e29c40fc8a5686e7004c9a18ab686c308741738553000e037c25586d31f460eec5424345820e054a19dcbef07dd0b9e10e85ea84d30284a19421d843a001c06f85530956514a088c16b022108e65c68a30843b001c06f83ad039e1d8c426902b0f5204643ed838505ba)) (q (ReplayFast.packedGroup 6 0x526a014c3a909c9009668393b90611008689586ee80271af462b4007800e017c0924007800e169c0104007805200842a994b50042009400980070ea640c43fc8975270602ec0b48a6e805300a40108553004a001c38e858c8053009402f80210052154c26689d48053001c56f871d13b5008601080250aa2001c5b98a2a804b00a41a28024805300942a9802900ba1584464812900be169c00389fc80bb00949f6805f000e27e42a98013095611e42668321137e03244f4402580520174291851f072215440108013004a02c405c84ab08f2133484d8a09019228da058c5510042001c0588a46804b0e442a88021002600942558479099a426c5058a39019318a4042405d800e008402f89b307221544009805d017226ac2568863213626843148085099a26a205cc3910aa202c625885c5084901762a8805f00421a444d64029843200a402f802100ba001c4d988831469021e810902b07764b04964935720d60764138408581aa421a014c219005201762a9805d0aa6017c0098007164e1fcc3a990310c8a16749c1904f13de02ec3149087138901769cb837a8053008400980070aa200a452785750fe21af4815808480530e442a8800700be00844d9801316921fcc81886f112ea18a450880d5210e02c2012c021000e292c179805f13650086003805d019200a401280b90a32148c04381050aa20ebc842949b14d60084533410595de008457340258052017406480070172147c0128aea8173423402e80c9005242148b28551010e004c05c83af119e439c0e9869f0c6e0c94195832f2936298a05cd08500520174064800708f229ba043d08d005201740648105010e4234014805d0192154405c8574820b4234014805d01922b6445280b98fe640c4842854e810f14642918adb00422b5a014c05d082642341c8805d0172148c069808700520b1423c8a7c8053034c009802901f9021e1c88105010d02e61c88551000e004c2ba84710fe21fcc314902120621bbc342810501a612ac05c811901fa1b4c27d41198ade001c38d856502f604641a09414823325d454040b98aa202e43ee805c820b18a402e82f3002618bc0698a7f01fb0e8c82f40b9a11a001c05c8af9095615441f8805c8173001c02e82f3162a159400980d302f62a1443182c5161d02161e1831480bb009402f908d000e27bc1d6855100ba526c4e2405d800e017c009812513b642344f7838504922fd4014c629010d004e012805f0916001c4e9801300520d1451040298916001c02f89d30026423455e88fb07022b343d887a7114a2b2401084ab05a62b0a010c0d30962086a003c007024a04640104007810a001c07e802900be15441d6949b017100a6014825300be001c07e8551010a041438e805c820b269412783d481fb001c08c802900be42148b28359010a0eb43fd81e9095611e42fc828314c6037c35a943a817326dc38e8a02810b001c08c80290aa2017c4ea83d50fe240ac87b810d15a100a60af800780520d14003838500520cb42a8875a800f001c08c80290916285c2a884ab0aee1fc481590f7021a28b2037d0cd08e64f9c8d740298052021408283c7075a154402f8385000e0f54255887329361ff4a29900b13421ecc06f815701aa092416e93b326220a7407c89a7064a01bc34c408580520eb42a8805f000e051404288730172402c16681a6810b02144d140c188ba0fba014c007023200a42a8805f135227ac9f689e90ac204a2014c1190aa2017c24583d513921fc4815810d0af1001e00384130181001e02f80c1000e03f400a83730052069a07ec0070aa21594069805f01821b9c0a28695201e0dcc1d6856b0d6a3104244864b171a20d441f902b0f4e07345fe857702ae037c25393910a1603f430d88ab084505162a886910579001e2a880c1070a001c16a8029075a1434a4d805f06ed00a61e3856507460f741248145053a00a498842d5a10a0b52003c2e70aca03048078006857b02144e641a7810a273a003c00711f60eb424440c1834e0af400ac6b50ad606bc37384bb219a1414239847500f60054060860128ca486a15ec05f02320b6c2df82f305790b6e08c855101a60e8c1c882db05e61aac2558393156d069e08c81a706fe11e4540437f8232017c15e855116921fc4815837f08f2046408683fe86ff154423c837f14ad0af623c89ba834f0e4406982bd02320e8c0d3848b09562ae41c9d0712135069e08c80d307220e8c16d856507ba04cc5b4855116921fcc81886f10c520e8c069905f16921fd43a787f1205614642b283dd0226017c08c837f2752201c0d380df064a1adc2eb821723a62fd216dc05f091612ac84d907113910af608c805f0ade22642a885750fe21fcc8159031171a27a4588837f27522fa455b80df15ea0af42df421b8cfe11d4946840107d622ac20d80c082f70f740a282bc82334b6408c908d00be09640bd855106b20a0c5a4821b0fe61fb45014283823211e4535421b85b6017c0bd811906b21ae41cb85510e2a1acc28c8b490fe61d4c81887f9037225d437886ef0176044c4688a690c521a1495b828304a2100c531817f241a01fa0bdc3930aa20e44179834507aa154412c8715211a0b6c02f87f10fe640ac81889750de21bbc50586290d0a43dc2b08251140a502c80e880127821adc19e83650436453c29c920d0dba) (ReplayFast.packedGroup 6 0xe00184c713420b34389886f142113260ab88a6854f03c40b54003898e268426482cd0b0a12d45048a07054e02841ab8bff1aee000c7c4844723d63dba153c2cd0a0e02841ab858517fe085425a8a09000632ec8f58865217e0a9a264c4c7134241bc16644c7859a13242638a070e32160a264ca0d02b614440058a10898f0b342878a0d0992284438984c70a2e282a264c5210992280a287c50f11f628442908a028a2f4cf416644c9865a0e141d682cd11f601542648a0d0f52055c810906b0d3e11645ed8a0a898f0614263851f1422145c290c38b04461fec50083ed1409147e166850f141a205422a8a008a334a9412545179406053c9f74511a9620b32287c2cd0ad21c4c9168a05291a0cac81587a928c514362a183588a13122c435450589161bea27dc59927b913e685985c889eb107416b80da89d3104c29083f089cf1b8490686171139135607480da860703a421141178606045a148c1f705210b9617287210cc619ac80044d186ca4442265c0d509961232266c38b25f9132e92f94ac898b18bc16a44bf845a024c1ee8be905b512e620f807d0c2512be87a8218895b0b2c10c8b551bf1076e1c98be90809022e2328045080d000617f867513261aa4000882d0efa022a003c00703b512ae00393f0893f001c3de448b800e4f7a0eac00703a904de00381368913001ca104485800e50a223cc007187111c60038b0488a7001c4754427800e270a212c00714bd108e00389d0883b001c558441b800e28ca20ac00715a5104e0038afc880b001c57b43ff800e2c1a1fdc00716350fde00389f687e3001c58043ef800e2c4a1f5c007158d0f760038a9487ab001c58f43b5800e29321c9c007162d0e060038b2486ff001c4f6437b800e2c321bbc00712490dce0038a6c86bb001c4ec4359800e2ba21a3c00715d90d160038adc8677001c578432f800e2212190c00713f50c7600389e2862b001c4ff42f3800e26c2173c00713e50b6e0038a7885ab001c54142d3800e2a42166c007141d0b2e0038a3c857b001c528428b800e2912141c007117d09c60038a28849f001c5244245800e287a10dc007159508660038aba842f001c58c4205800e2b3a0fcc007153107a60038b2283c3001c4bb41df800e2b920e9c007158106a60038a8a82df0d345e841638dfa2124425872f0e62058c27c41698d86342a0a5c6e90dd601fa091c71302460f1c94041238b5a4d9208bc1ef073e415c440920e81cb0d8c911409d800e015c56e8a3d157602740038a8304860edc2ac80e9055618bc379828e813b001c58b8007157603a41db864301aa008c586889b0f9e1d9426581d080af001c0a58105013a015c4928a2915da2b4c22e82d107de2fa4536832501b61d740508b6b10d240c48398ca9207a09b497881f10d0a094434a807f02fe0afc0134057813a041402b8007071629342868a32804b059c81587950049015e003814b00ae0f1c082809d075a03941248117064a0c9c05093ed26fe2c043ae81cf039a037c0ab83470539045e0728253075a02b2072c007075a02fc193845d14f102fe33b80ad8ab20e2c9db91fb0f221a043d487ab0d121a2c315878903b21d4c6fc811702460b2c3cf80ad017e1d042c8871f0ae20394156863d0409015e0038105013a0eb41c58057149a28cc50f80e9064e341c1568c2e80af001c082805704a602741d68169064e50a44a283ee82d3001c1c593b70f5207641f7816915950276003810502de02720d3c7a90f5640ac45b41878f0607320bdc24305320a2c242416f829607e4003814b020a015c0b78455143d05be12983ad078a1adc1a182f707161bd42ac816f055a21f457d91e10f521eac314862b0c5a1a240ec875326fe1fe46fc8f630176045c09182cb0f3e09041228277017e0d943a0831b104a16442b884dd0d4e10547af416f800e0eb41a18acb12064fb4563816926fe1d7405081cf039a037c0ab831d063e06a41ba8217111105a61c584c9276e05943d487ab07fa40ac07181ce80af001c02b8a1f006e283a02bc007075a1564a4d805714bd052e0038105029605a40888af082d30eb40b493e925de001c5928829160d05a60038a4d14a219cc519414b800e052c04eca2908ba015c536809d01b5052e003871b029605a4528889301be135c43f8a0e82d30eb42ac93e92936027400392ef1531052e00383ad27be194c7c982ad143e4fec5674145800e2ac40f08a788223001c576910b15a50416082932d0ab6195c0a24105820a117426b8a2b055e0eb4259803714420444525877f064e0cec51a41118d2a1574259857f0a72044451a8327090a1a148e08ba7029504461a18110806f0eb431782af048600dc296878a822312cc088915d011a14e40b78186820b04141d680fa82bf455407f414597fe077c1344105820a057c5064105828a12cc0b4817b020a28420bdc4b30ce6057c19d8a0482d305a422a8a2082d30e140af82231401057e2598104828b0eb45018a2b0ae603541c5863f108e212c3aa90310e6218a4a1386ed0a5215543428a27076a2894254895c82530d74134412580ee482202bc3ad0712015a08ccceb0f51041605092f68193001c5368b8d152102e60038a6d0efe2a42058c8ad0da202c440f84431f7902c62279476812b11a401380950a1606ac20e842280bf001c690405d8aaa)))) (q (q (q (ReplayFast.packedGroup 6 0x4160828a37255a0a2a082c10503120a2c1f58165041504160fb8a4703120fac1c5828b0ace088c50c810509762dc43d493ff036504160fb8a4703120fac1c58223143204144d583af079229042ce8555144a526c0ca8a08820b06241f583f9051606241f58165020907de14581890cae0faa0c4c28b0312291c88584a31485062614584b303ee1ea43d5902b20622fa45218189144a2e348b78a40831307dc3d4902b17d2290c3d5903107520a2c0c480030c5e526c5cf91150aaa05643428a4116b626aa0c4c1fb031107de14582dd10fa06cc51281fb143104ee504838b0966200c3a68a67171a2a1c09d916f137a2a2419686c083730abc1568a0914b212cc401874d067e299c0998b8d150d06ce43e946312862964504832509660714401874d067e0d94533810702560c9c1968b6113bd01461d6838b036601441e841b388ba23840d3c3ad034d014622e82ad14b206d41c59463064a06e4423875d03ee0fac10581b3151a014487c41f7875a16c407d89bc8373518c192845d0ab20e2c3a990310b4206e43fc9383207a299c08980bb0c521a1417881f503ee1574259848f091a5204203420b807a041610583ad020a0cc4001949b0aaa131c520433188ba0154156822d14b1082e521845d151105961f5803d00c64aa4082833503ae05940c4c4551431059617583ea80ab0eb41c5902f07a21ea43d5902b03b21d4c0e687f902ca0cc201ec063075a00f40c4841310fa518c4a180550a0e0c941058a670cae0fa4546420ba552082c5124413875a1ea43d5902b291a290c95481c515121d341b28b9f0c5e0abc57181570a5a090ca0e8abe831326ac95489bd12861ea432b9021261e27d201ec3ad113e00f443889bd0182272c32b93ff13e900f61d6889f167600f43ae87ab291a518c5448ae3064a0baa01ec3ad1676227c031838b0ea61fe405d803d07ea2a2457183692096115455f403d875a2cec44f8325007a2a243b88ae2807b15641c5875303720624089903127060eb44458b3b113e523481580c10f520f4432e9145007a52c4546403d8ea615642c1803d09362a7a1f5c41307d62bca209d2ad08250fae209855d265a0fac57f443d902a015a1f5c93708260ebc81492ef09ae18fc07180e7108e29cc8a292a907fa28ba01ec1b5007a37e20f9c1f308460eb4161843d07d60d0c1e4836100ae116c122443d83e6108c1d68b8d106a40ac26481cc8593181402b41f3875a0e4419688fb04362f849d983eb0f5240ac81081cd02ae2ec42828204835708649db8244831715641228555165a0faa062c0c520ca054e1b7818a818b0d5483483c1073644dc2458653255e0b24050836f06da527484281f103e6054c3a19097018a12c406a827708fa10f40f481d303c212d414540c58206040406293cc82a7184436781ad0356041c0a993930b650b261aa906906de0e6c16445c58e2a0f7a25ac55901c21282019c4b5006516fe1c5839505a916ee2dd8345071209c22ddc385071e0b2a183c3071bb516de1d9879f04824eea2cfc3c703ba230222dd1b50d921af43d2845b215115be054870685db0e840d782b523321b1439d91d30c061894148c58905220bb22b4d0f5023a41f2228c36525ad113e2288569089e15bc6c8435186a22cd22bac09924f90cfe34a8ba7019e2354013433982961afa019c57501460a9c080403180660cfc018403386720f82018c3390422167c80c83bf07b2479c1b3933b0d9e08dc01880328b5b3e2c32d8f8c8b3f0cf42cf45a9a68e4c3a2d3d14503f1167e1e1913706ca315a00dc7030036387c0c88e348b3b28dc5208bdb148d00062f980008b03475c2c045998b3239cc7ce818d1b2116662cc8e67031e35e22ccc1910332352a2c9c32b065a105216bc34507de0b5c202459185ce077c196837a8b1f4fb417982d7083513d621184f507d5163608f83588afb0d1416593ed07dd0eae3b583ee82f718bc2be824504e20cb41d5817a8a2f1c6c24586530a2d162e2ac838b0de22d4c2be884102261ecc43e8749083a160e1998b4e8afb15641c586f116a6210408e87b310fa036a2bcc11d16a5089e11393828aef18a4a564575814612d408144a18c824d6c8a290270942211a2b9ce691af6063c7cf456f8ad210d46d0456988a2113c22584331b25113e227844d0b75158e30e871a8aaf155c10c455b86fe31f4211455790221072228c8af28c2114421d8fcc8aa7352472581991c8515467278ef703223b0a2a7c531245d151e98087548a870eb465b45378332392a299c8611185069686192530032003c0d581a5069e054a295c48b2005149e1d683b70431149607490b91185148e2ae92e726250f9e0898b52873b0e741f345198392146223cc2ad08f2091459d80da8a430dfc15684228a23144416a82ad0849058e35081628a3f108c15584268a2f3e4c288842503f221b416a451185560abc10c450fa66a1012224c63f057910f645a8449087a10c47e344499fb611247d7440d881a35c46ba440d881a111c21d8f668a0f28649548a58898f0f24259879322de015a1f4c3e90e9a000a1f4c5070a1e0e2c11183af07d20f441f680fb098e26d21f4c337056a1ea41f487aa8a1f23a406083ed14b9141e1c583af0a0e29dc14380fb1381141e1d78cdf221603ec4dc84c782b652348a2875d0cba52e2166d0f705b5) (ReplayFast.packedGroup 6 0xe840a9814106fe10140ac80e911861d843c6828f05aa0344258860f0c0217dc20c82f90a1505060a982ad18fa054a07bc0f7027b15ac0b48c410c9216248b881dd0d6a185c37040f7824215ac12c86b501ee1d3409e92d5028242a48ee861d02a60a14008801f0299054e2ab842282831ad42b5813d01ee1d340a0874d01ee1ad42b5813d25aa18741e2924d0e76180c0ba88a92246033c39141418d6a050209ec13d21b9050634b850a827f06642b9413da2fe12ec29d40019d123a6c0008f0a81ef03dc09e814102a61ad409f84570dee048400482590c2e02840e184070a2212a4394413f8dc247ac05080b081ef002435a80f70dc20ba48f580a1027e08ea07bc12102a6050409c84570ad6096435a86f70daa03dc388837128fe06cc00481c3014214440d2840c81ef115c0a986f7098615ac38283790bee19442a085450c4a03dc16c823482a7048412c937d054a054c104c5111d6905b60b682091bba0bf4702420985fe0c1a0b6cdd91bf9048609087130d6a4acc104846120a217b2055c4bb00f645fc0b680aa84471abc2604207840e13c42778e62842b397c10384f31ee9082e1288b6b00fd05e608381790d7a453a104c5670b0107a63dc84ae83c320ec47a41d385ca1c842d687210cbe19947c741b9802e0602071c1b903a6038a0dac0a90e8d06660da81990e79007e00f801901dd077e0b58102816302c4237800883af47a425c41d38cd61caa0e3c1c71d5a3bb43358efe838f071c33286671d4d071e75586691dd506e675588231dd506d66cd81911a9906ce033925f08ee43320d4c0df0b51069e90f800307921c6c0d38357014208540aa8559075a1a540d4903d284e1a14314853f04a205fc03f917105720afc25f80270eba4bc45b341a986ae02840a841a788a603042124189866e1c6c35d84ed0ac601e48a78e231d46065c75440f78132023c07a80f70ee905de26e91cb053905760b383928277102c0044105863a0c9c1ae40e788da113c004406185620eb419683850a3100f61d081c680130024030837b0aba00f49b940e39d4e197c757403d807a04142ac839700c200244a8930f205218fc42380e701c64514435862f07f90186956815d02760fac03082e7007a041438a81e921ee442c2a4875d07aa0a041fd415d82760fac1d9806105ce05640f0803d020a05dc0f484b503a60c8c1df815c82ef04ec1f583b300c20b9c01e81050ab20f0415283d5293e05761ef81de827700f4082855900c20b9c0f0803103a60edc25a81e9027643e41ea949f1042077a09dc03d020a078401881d3096a04ea030c061255d04ee38a81e880c31c5438c803d020a04ec82788350c5e133c1cb806107d607a41aa8305258a0954751413b818a06a2030c719018a06a401e81050e2a07a4827883520424d6c01881d280b313ec2cb86c6807b4234004803d00c22c2201ec00906f612cc2b292f322da00f41dd8b0b1006044c3a68ad70aaa1a3426c805913cd0186004837b09661594979916d007a2c2c596806113cd048e9fc8eb480a30eb444f81a680130574259855d25e606240048455158500260ae84b300123cb40ae4009875a0144004889f020900260d7815d031200f42b383ad00a22e7ca4d806302ae155458e90cd00121162028c18900a22a340ae92a9020a0eb40c4803d02460824573846316761eac4fa82dd02ed048e0ae92a9020a06241cf8195105e0fac195809313e901460ae8051036a4aa40ae81b30f5640c40dc813a80a3048c3d5810502ba01440ae81fb03ae195c1f585b105ba275a0ebc1fb02ba0f2421e4123820a40c49c1862903ae057425992330246132a0fbd37f0159075e028815c830f0eb40c38bfc8247100c091419b86660baa0c4c4d703120e241d7863f25c2211c44590290f0645120c4c15d020a4aa41c5815d20264b844239031037105761e4806302ba0eb422a818903a60fac0cd8105113e06a40eb82c8833706241f5845503a60eb40ae80d70352526c2aa836107f5062617b83ad02ba11540e98189020a035c0d48b9f2936135c0ab849f0aaa07a45d883fa83130eb40ae889f03520624193809303bd06261d6889f035202b4417839f03bd05de30283ea82bb05740f482e703360eb40bb83d511fe40ac3d4810d031105de0fb83fb097605740f4819b0d8a15ac39d8bb102ee1f320fbc19b02ba07a41d682e70aaa2f840ef86bb066e0bb40ba8177293604142b781a883370b9c40883ea82bb0ebc173838b050e0fac0ae83d511f623fc0ef902b07da1ea40c4c87d03a505761c582e7050e0fac1e4884503a605741f6859082bb21140e9838b075e0f3c3d4902b2042104207dc6df0e021b8a01ec189020a00f407d8b7915cd03ee07d89f51642057447d8b0e82bb03ec4fa8b2102b607a40c48105073a0fac0be8329058d00f607d89f516422c7401e87b515cd00f659080fb13ea06240828b1d03ee2c3c0f4803d07420e2c28a81e90abe0fac0ae832b07a6044c0cd874f0f5a4c620fbcb2101f627d40c481050a2a07a42af91f7073a044c1f584ff257e2b9a0c4c1f703122c3a0fbc39701f627d459081f7151a52341fa88fb0eba0c943b88ae683ef18bc9c183191069073e0e693c3039d03ee0f48189161e0eb402c80fb0209062695681e8824f0624179835d024e0fda0c4c4ab0b1a09c20b2c6250a79)) (q (ReplayFast.packedGroup 6 0x108c19780c10e9a0bca012c427130a0dfc22e82f30e9a109c157862f078e0034190835d004a043418e4025875a0ac419380410496090401287a8839f00dc02ec05d065e42140fd92d905e60d741bf8051276e0eb42d0832501721d740e7405da5b214842ad4037851627bc18a8037138a11544e98249050e07dc43b4037851627bc1d6803700ba27e201bc28b13de11744d983150966034c3a691f513b604cc01b833f13a50a2e18a84b30b0a1c6418a428784924ab495489ef13660354446805128c6415c2ec41f781be094c0ca89db05160a1c1d692a9136607dc3ae8bfc85171c64a15428786fe195c4f7428589ae26a2140cea909de3a9213dc0b9080a0ca41a2427384e609ec70a81291c1d09ee065814d1c1509ce7098e0d028a385a130cd5901fa355a000c0011d81096609d84a482e309640b880151add09666b980091ed108ee8b78ee91dea088c0a28edc83933b440e48ef4844747a449a8100827304e42de42219d8635840c68e4e83e719041dc415582aa12dc0b3813b07c6341a0b1c1550276058a0afc0d50966057a0eccd551d7a063c72141d58de220d43c485bc83970e5c1ca800283570b4c22e824e82ef072c0bb81ab1dd1072e76780cb1d99072600a8eea8387151c04a41bf801a0f720d9c429082d002622380088357111400441a5895200220ccc443001105de220800882e3113400441698a3600220aac5130011054621d8008829b10e40044147886e00220a2c435001104a62198008824310c40044105885e002207ec42d001103ee215800881a3103c00440cb88960022061c3b3028d02fe1c78272814742c40bb40958966148a009c3c30025022e1a6815480af0f2402b408981a203f2037c5cf011501861d881c880830ea40df40298a6a4744987400d8242003200ac43f0011003600a810d04b2028c01485bb002a0f1c0068041075a02e41e787a92056018420a90f706b901861d683cf0f520764030831d1676106a030c2b10f5216dc02882f280830d14202837f0fae0b2a006c01501460964006869500c20d1420283ef07662e3441a8bff04d240ac0ab846903a2037c020406180de00a400a800d0282018412782e1083501860378015001a01849f6832707e101be1d680150d2a096405180290b7631042b5841506ee09c422e837300a24c6419280a102a221a49c181dd0c52088c9ed846880c30eb405f4029802a028c12c806100de00a404a80cb01110256051801500c2096403780290d6a0d5c2dc809501860222014c07b210a02e41c5802901f61fec20a40fb875a204416d84e507e100a605c835d084e0fdc014831c8173164c08240aba65608fa03dc2d706fd01be62086490ad61ad4596917f00f642d44484061821a0056030856b0d6a03ec388801507460344807860f0a62102200ac0a300c201bc05c8015075a094c05580db090a02b412240fb8146018403781290172005412c80d501ca18a48428141284e21042da87b3055a03ea0a0c5550ab2093a094c34b00dd03ee24281aa81731ad41e2873b02e60d0c3d2860503962f9a037c0150146096403780ab88aa0052037c423027a155a00ac061014615ac12c86b50dce0d1405580150e7601bc1f78b8d106a40ac257406f80f60884037401584b20dfc051825905ae10141a287d7002a0b2a055c345043202ac1f78b8d106a40ac094406184b2018410c82d504860edc05183450a2218bc2e94061814609640a680fb01720dcc213832d00c20b6c2888140817303ec0a680a3075a0aa4121814505ee18bc0df835d0b2602e20a2c0a301f605a420a831d065a05120b4c3ad01460e2c0a680fb05521cec0a0863707a21ea43d587890a0213548ab40fb84b214440508357030a028c35a80fb06e60fe40b4832705b503ee0a680fb0552028c0b8817b84c20f2a0b8c0a11146105207dc14d04860aa40508357030a028c1c5856b0d6a0bdc0b4832701f62cb422e827081f70d5c0bd909705c6509428591af0a6215140b880fb215e1bdc304417b81420d5c11a850d0c5e079496941699ec23d8c6b681d51ebe425c11a93c516ea00242238f5c829b028c12c813d02a6028c09e8485084a0e2c1d682590316144431792fc8283028c09e80b906ba0f2c21340b9875a09642df83cd0f5640c405180b906e6143400a817a8173028c1e5846b01720054001413d83e6036a09cc78f1185028e1a680a281ef0b3421340a3828204f409c812101ee028c12c85110a420ab45a78556828304f409c8121014648741d6838b07a21eac81887a920561eac1c583ad02ca076482781868273048412c80a302724874165413984b2048407b837f0146165416a862f09be2d4c08f83ee81ef028c99240a987a21ea43d5902b03b2061a051c12104b21ad408980f706fa050409c84c30146340429380a9029a059622a8244829b32543428be2815304e410c82cb01d21e6c29982d50eba0e7c054903125d2181a0a0c12101ee09641be8113029a12b409080f704b2053435a802b06fa1854214917109da1b9c37a816902820bdc1e2924d02ca1a9c30c8be7104e4374174827b212222a46098b93180905a609080f706fa096439d8140829b048407b825906fa1ad42b582ed029a1c441b7814106fe10140ac82190a4e03a446187610f1a0a3c15b82d4829b048407b82590d6a0bb41be85270262) (ReplayFast.packedGroup 6 0x40a0eac5b70ea107260ac852482c707e416d82d3084a0f74323816282c309340b091d2820b05f409b8e471c9a041472241658de215348074147865a0dca021c59902ca04fc0a380431af906e60dc803683830fbc3da834483730cb419d41a9840e0852090c32b23223a52004c0091aba3b3c0908edc8013098400481511d9502de7b98f6d01fa3e0a059c0b7016612420d0c48b1f25066e6b481211e950666a3f901a83133aa475381291d4905de1f48a9682e3069412c41659ce639dc0a38d4e82ab034c1624141814a039a097cfc11f5e05446c541279aca3b640908ee6823304646ca8da301fa362208cc1191f7e05447d64119801204847ea411781e206e2066c1711ed63de40cc8d74812f05dc0e4408d904200b475a819b0a2101560cd833a804b009402a808d021a086435d834302ae045c09c82d4811b015435b8025001a027445e857d068650fc34a809680ab0434012800d0686027435d8055022e144202ac09d005a00d61c48bd308ba1eac02a877107b9009608680350dea00940168325001a023406083ad113e066c28883dd03123ad2060c21907260edc47f875d20621dc482782d4811b00d437a8025005a0234016832d06ee030406d408d86fe0d140f48534806b00d4016800d0ab20184384813d055a01542a18321023a0d1a030c37f04320d1448d8392806b00b4006803506fe08641c994450eba40c4827880f05a900d61cb83ad0e120f3c3d5880f0a22109c36083dc805b01840168003006a0e7c16580cd03de176c0b24035806a09c4066808d0232003415e930f108e40c45c6824f0c0a317c0d0411984e2023403082cb05e60cb40068035005a000c03082cb057a2114a3181190489033601680d5000500d620d803502ae0184165838b0ff609a41794035883600d415e81a900c20b2c1c5841b0ff60bcc09383b5005a03340014127806a0af403082cb07161fec179802d000613b41eb80570126091201ac06105960e2c3fd82f3005a000c00683b500ae07ec1a7824501d207bc0508d170b560554127402d80c200b4165871b055e3ad2016c061059600341da802d0d4a0bca016c03504e200b420d8127045a0912093c03504e200b420d86bb02ae04e201ac06105960abc129862f011a003401a408d8586018416583b500ae23ec179403580c21c6c2248f9121023e4a016c061059600b4193827106560bcc192862f055e0e1c050879302821bc441e8787103600d4122804101da03ac18b40418142511c07c84a70176099201ac62f070e1e4c0a081d4805b18bc03082cb055e0ea41c38283053213343d487ab028215543c4878520621bb401a8041048a0f2c12184eb0f3e0a342e382b30c7618f4016404180c20b2c1d482990f5e206c3d49021055e010403082cb07520a643d490212056049c37d82bd18820232093c06105960ea414c87a9205611246208be90769023687b82f300c20b2c3c98056806b0184165862f07520a643d7881b0f52408415784cd02820a0c101808d048a00d41208041025e11241018126825f1bec15e8127878e0a7a020c6370ce21bec33784a7057a1834325800d034a100461340358506018416582af0c5e0ea414c87af103607041c387ab20621bb43c287a9099a1554294826700821e7c13180350566171c09386390059049e0e087e70ae24862046c2af0c5e0ea414c87af103607041c387ab20621bb43c284cd0a521ea43a583cb048613ac01a879f0b8e0acc0f687670ae218ec30f4061824e091413c841b00c209c49a782f302b20efc1ef8715057a11248a24061824e091403081cb000604bc17983550a060af431f862f001621ac0ab81410d2a0232097c27908360ac4093824507660efc03081cb030a0ca40ac90f70eba1d7c3b187250f322134120830904060a7c31b935706a60af438a800d02fa39ba093c587024e09c4030800304f2106c38a94430579049e1cc834907b20f0415e80610006072c13c812f0835018606282f3073609e4093806121b60d24122836b26ba0af2030c279018a0bcc20d827105620e441948287048a01841a98ea2850f0a1c96c82bc850f09e420d83b3018a0bcc09383bf04e20ca415890f70ebe1e641848203204909e613c8031048909e613c934d0006090c155862f076e174a13cd01904e102e605c827b06fd09de0938185026e056413b8113023a047c20a84df07e109de0ac8127030a04dc13b8415005200341ff427796a618bc16d862901aa37e43a8902b246a43d420e412782b2106a05fc0bf05e60fdc9f6835c817f049c05f8277082a15241384277824e163c05fc24f07e20d640a08b5305620ca405f86290c5e0794a5682d2810b4ab413b831d010a109c84682f32672073a13bc1cf010a109c13b88472062423482782f284ef4d6c211828704f102161cd832103ee021496b831c810b4234179839701aa0c541cd8b95108e40c49c18629010a09dc07284230482191c94a901b06b90a1e9568321050e055c258817d006222c421181390d9a109a143c28b02764a8c0d2815702fa00c414384b30e2e194c3e58fce851704ec9518ee6850f009401883030b51078641d81e11391092e4d789c1113e27aa0fbc6f5039f00dca58802482f704ec73a4025806e073c213802508460edc0bd87150782425417983030f3505ee211837f055207dc0bd835c83ef))) (q (q (ReplayFast.packedGroup 6 0x49c079812f01ea2d4c089811d05e20dca07ac0bb001e08c411986cf0daa0284036802d021e046413b81270cba19a42e181eb0b4e12743b3800d0e2a05b432a91cd00ce0b5407a81211db504be2ac8397099e06ec32e87510ea6169c81587ab001a1c545f485b10725049e3df8e54823300b416d831d08ba101413b871500160ffa087c09f05b60c7431783e7003501b6036817d215a0bc492e80be81e7096c12e84ce81bb1b6c75140cd8e3604f4436802080bf1c6c0d0805f055a04f2063c5bf03f2083416a40b7805a001c006805b084a0b5422980dc80cf39746dc825f1cd618640b483dc80b7413c41a902b08ba076a029c39706520ac40ea8534803f073c18e8397204a4994a16842680270cec1b580da801f019c00f800f0db60824007801f064a014c3148013005a4e0c41a902b095e0eb434040138b9608bc0094053845e52b200fc00f00a608bc02d827512aa092414e80f30db6007a033c353001d016e007805b06ae0d041a68353084e0dcc00382d511f606fa02dc00f00a618bc78786db001d014e2e5822f00a60f1c02d8b6b0b3e035426886db0db243aa02dc4fb0b2e167a029c5cb00a6471c31a862326be019a029c05306a6001a029d04127f9003e02d8053046a003c2e58611016e09bc135826d03e203e43f286310bd220cc2e683c7000d02de90592850b2e188c2cf80678b46001a02dc053046a003c02d861900ce09bc28b40678e36040c07c924508fa049a02dc05300b64c1c063405b80a6003c2418619001a0b7c0a84053846a003c1f0805324164a14311935f0e2a42340168483241618a430686190916089c2538103090e05ac066851f022e0882029c235001e18a430691e720d209bc98392d9269a0e9c30c810301f211f432784a7248a122c05b866d025e205c40c819b20424bbc19d820507fe09fc02d401388ce093412b400f846a003c0fe800f01aa03e408184b100a6491491280e506d2174403381f10c22046482f87e520f20d940098251041643ac0bf9393207214bc38640138c2212c4003864d0126004c239810f0ada152c23d80088233031c0038653015216ca063d085004a0034063405381aa489484285d10e361b3c36a8025001a20140f88053018f027406b805c80a71f9415f820a803f3ad478786691de5003e30c800f003e040c0808049018e05ac0298ba70fca430c004879724bd014e077805300ee05441f0901b0d9e054a00fc00f0ba2129c098801f0232145c004800d03ad04661f0839920321b3c1ec836d06de0e9c1e086530c4e1844148807f083e12f408c862f02c5007e92f847f207603e4922801f02a20f8480c901b0d9e478c0a9c3c10a16122c3298221010905462888ea51d5205446a94131801e07d4098925f08fe03e43cb87e48263003c94e8009218a494c40e8b5f025b0034003400f8ba22dd410081ed001e15d425890c5030206b408c862f084d03b616d82ab0839035e00380b904ee00349534089a89a0222056c2f116f60b3a054c6b12801029e87b841481272d842d793b081130dfc0e08392807f18140b98878807717ec17a4021800e115410283c30716084401081f900760ccc096913c80770e2c18a83ad03720f3c1fa87a9014e0e02010c3ad049221fc06a80df20ae2ff40dc9150800f00841c580890e36001c28b86530342122c1568205031621ac3148667295a14ac0f7822f090a3e92003c03b0e3600840448489007e001c049802d01ae02a43178f9109f603640e2880321660d8c1b3812b0fca0a8a054c0ed03f1024e1c5845d0151001e010808909120abc09881f901ae024c016833b000e02b2098c021055e00fc01d8089091203b61c5930f108e2134427888b0ec61ecca31818705ba0c9401681a301ae0dca01fc0210716022424483ff261e404c15782db01ae024c01693e9082900ee38d80210716022401d83ff007e404c02cc2af02a60b6a01fc3ff0ca621b420e403b8e360084098803b0342122c156821b2692081201dc089014204c40108153007600fc42b81f8807f008409880890142054c01d871b055e18bc7018f9101da13ec02c909d007d00ee1c083dd10864ce4253803b005904c6010808901be04c41c080e90436054c1ee8843094e511a0a9c0d70126015a098c0df02621c6c010808902ca054c15780f9033e035428b419f804202240698057012609020b2c0210112442c003816701d208140498b9f03f1054e7b2816705a23994016819f100504c605080888043008410b8089005a101499c82d501aa219c13480df02ae16a2010c08900422cb41f740218042022410b82fb068a2e3412788348043022410b840507260f5c10c80d70b7e04c41f7855500421a343a6834482632cb4044c089042e18fc044837f02b2451410b40278d2a1594069921d007a0d34098808f004d03de3fd82da81130e2c12282ad055e09640a98207108e213442790310ec61ecc07b81bd011218a40b241bd805a41cc0de839f0171096610b83ff10220c52127d021040d05660ac8404848b1c6c75a4243826e20da120c2db03f2442c1ee422da61e085a013c23d0902009a025d46b008a012a10ac0df071e0ac418586a1172a4be44238203051240c414e904f0849081e970850e83db08d411e804d26cd076604081d9031a14da013c213004d068632981a083d304a475c404b8096) (ReplayFast.packedGroup 6 0xf24288810d00270f240078185000e00840098511055e08441f68147018d004e0078185079216fc8098020801f004c00d837f003a003c21382af039e1bd428e400fa10a003a00ec00f210a006c009837f084e0abc31781cf0dea1c6c2cd907f1f21006e00788030256034c842856501b2487c5968023000a02841ab80f9047e08f43f293cd2872497c0594013a11a003e002800f00260d0c00d806d004a0d6c00e819d0a2d00760168005003a015c1168847206248a200ec005014205ba00dc343005a001401883f90a06031400d820503f2214c0f293768037156490a838324d60314281803100361094317850880370014070864126b60f74423884b20621cc406483db01d205c2009c00f005a073c2ac8011077a00c419e842301c241a42134011805a15641cb800500da3c1c0918eb50cc221aa007c00f0022073c04286f5000d0046016800506ae028411e823f0406079400880130a06031400d80ed003a0aac0fc83d707b9007621293390409006e00d821b084a107410288c506be2f3a00dc85305b607e40f983dc8027004400280a1013a05bc28880b680230d5c01680110036007402b83450726004c06a800506ae028411e821310ce037c0758d0703c60eac3ae401380220e4c0b3834505620ecc0028357014208f4101823f05aa004c827401d86ae00b4008801b000e0f1c050800502de022c017805d003a0abc0d383dd17d2310c10e875d0ebe07740d583010e5e1c2c25b84fc803b0044050800502de15641ab839305aa413c41a883f20561ccc68380df10ce02ec8df801c805f0284002816f00220d5c017839305aa413c3178835107a40ac3c3881b1a0e037c020402f814200140b7839708ba2f4c2298050803700b4202805700b200d2008c3570a06031489b83830ab2004416d934507fd004628180c500220f7499c8380802300141ab80a1047a080c281934f226e0d9c1df80c5047e00440fc833b0912059c82782b1002720d481587951a0e0c3406f869f10ce01240554011972a211c42690310ec6413c02a8373042a341a007c00f001a001c1aa80c5000a02841a885c10022004c11f86952292011a009c355000a02841a88269047e01342344011800a02843a1400f805a073c18e9339084e15641cb81cf04720354006800701ca0d4c8344005801e001411280110026006c017831d06ba073c8468391005a156499c863f084e15dc435402f8036423430c801b00260044002800f04ee00bc01f8715001a13740be817b068d00fe0028013002202fc0178561005a0cec05381110f3a1d72017c02d0a6a1d64420802d023a004413b800f044a080c29a8b53209e1d443148795295a0b6c19483b326a9004e009801b8022001c37a800f045608a4002800d039e04dc0be85528027003c112822907c21b540cc401180224064008800f0422004c0468eb510121442009c011056a003c11282290daa405c0364011801e084417b80110026144400782251cfa08ac1148eb51d46354c36a802f1d5251e47584013a10a00440078211044a08ac1148005005a01b40128eb51d923594290818d1772004a008c0110b0e1b3c36a84e3005a003c1158229000a4b5c0c081ff0226231c8af814f16a6045c02786290e710046271802d001e0844002832f039e12d42114009832a07ec00340058036003c108801b068600fc00780670456186403e80630c2e01d44538bff054e087c0028103002203bc23a80b5001211f48f584070dbe139c26d91270c4d019e00d83430142050c07c401b801e2ffc134810700f2033c007801b0bfa019c30b86d504d201e45ff810703061b3c857906706ca175403f885f005a0d9c0ab8503045603e406f829b0c4e18a49c18835205612240e84067a55e006a02ec055055e0574202405585b6059c1ee401b801e006c109812d00aa060c0838bfe80ab003c114869c8037003c114822b0bfa0a54857400f8036003c11980a100aa003402e806725b2421401680d703f607f406086290b15015600780990462023c00d861704660154003839b036a18441f092c30daa1b3c15f85e880ab02840b08257005a4d3438d8ca91772211c02a92730e364ff404680cd0689007e8c481b28037006c2c3800f0466028400f80670132027c0498516813f003c11980a1003e019c04c809f02ea1af428b87e52875027e00f801b001e02845bd91bb03620aec04f83c30411027e00782330142007c03386110c2e08c418d80a90d9602b428b833910060e92033c6b7078a0034079831e803f006c00780a10c2208cc30b801f000e1bd400681cf048604dc0be85111cde0f1c2cf8c4304f5007e2c3801b803e423400782330d9e007c07a86d5011e028430886170e3600348e6817d013e14442cf82bf03ce0f1c00d8066813f027c0d4847080cf1b3c36a859727261a0c0378cf08037003c11986cf003e03d4050871b001a05f409b86f5039e06bc04786110c32185c1b283750036079c0848597186e02e40338e6c8213167c16085111842027c2748e6080370dd41b2814b0212173400d859f0a2103d6050831f09c61c6c1e2800d01e70c6c15d91ba803f1b3c0078233003e01b41de8451063501b6012871a803f003c11980a10d9e00b411886d500da043c07981cf0a3e1bd400f83bf0e3503ce007823104661b3c36a80a100da00b4087811904ee)) (q (ReplayFast.packedGroup 6 0x39a002c00d0016004c0118e490102008c0808103002e0012009c013002b003400540138046063c7744011850200aa006c3570066000a004c03b0011000630c8000800b389c0c98eba8007007401a91e90002008c006801d006a47a400080150046000c24380051f9601347b840058002008c00e803523d2000c0788273002a121c00284971fc1001601181451ef2199c7f140038002008c00a801d008a001401f4001802a007400d806f004600442fb802d2166169424980f1003a0044011801b005a16940188653046600d45bd91cd2762343c27b8011003a005401891eb0466008c00d802d0b4a00d45bd86532762343c2e780a104560c441d385f704623784859806f092602ec0478297026652b400c800b239a00ac0c4800104ba000c5404011803a00d40188b7b00364734050822b004600b4005804300260a8401c890d004e00a40084039803a028401a803116f6004c00591cd0046011a014c6cf0db60c7c0238aaf159a00e455c4013803a02840058015006a4734037802300d6008401486db0aa2012c00981911c9204a4723404b9dd2125476e4043803a02840058023003600b401a803116f6473413e80210d9e1b6c0284031802a007403780310a72470401186d5004100ee25d810a806b0094018401d804600740804003800605dc0db8a6a803b0054011810300360074073804b006a008436d86d503be470400580170b3204fc0948042802b008c00a80230076008c04b405380460082024c02300910076011801d004a088a028c55109ee2432027cef509de3b7a023c169093205a409d8fca802b0054023404d8cd61eea024c6db0041011e7678edd01f63ba2002c23b000901062698004807f070c00240338066001201ec247000900de04a8004806b153c0024031a6260012017cf2d000900b69798004805345740024027a28e0012012c5670009008e259800480431614002401d8afe001200dc55d0009005600a8edb01fa3b3200ac129002a3b2a009c0050af610840f48eba801b003476d80cb1dbd0036094814d1dd5002e0fb8005255a001400580370966004c00d9029001a0a1200dc005001612cc01b800320520036069938a8017001400c8397006e003400584b3034a006c317801d2026199c775401d800a057c4dd401b8c7e215200cd2ad0009004e0af8004801f0494080400d80160294007400b800a52c400680df001618dc8138036801b002c0098005096652c408084650019002e00280130016134c1f9801927360014a588037096618fc7778ee1092e409a009c0050966073c989856726de18fc0098eef1dee04a47704013800a12cc2ae93130ace4dbc04285850a9e002c0e786f50bee003436786d521660cfc0258755026a034c06a84e109ee0eec12540119ffa3fc40948fdc801707dc005400f800a12cc081810101ce4c4c05880770ace121c90481d2801b00142ae85f709f1002e00287cb0ca612cc01b8eaf1e2a003400580ff01be409a006c7190009002e06a81e080130f94002400780e24822002c007211a00b4003800d00620efc00280090016003c149833b00a60ffa006c0050012003c006820501b60044014802c8023003400380090016003c0c284e3289a13d2006c007211a00b400280090016094c0068007211a00b42b4800e801b0ddc250833a800f002c002800d042e001c8428010801b0014003800900be001400781850042001c9ff800a800b002c002940d210a0092002c00b25b2002c00d8249001a0f1c051800f030a05f409b800500263934723866b1c963924258814c8037003c006801300360ab42ab401b80360024005800f030a022200dc009001e061401684790ab20182009c00f030a05f409b8e408013002c06a905706de406c004800b0026001c38d88090119004e007818500160e7c06a905706ea07bc0048005002605bc1a6800d014a08dca4b90970209004e00588090049002686d80090017008c016801300160b54017801d004e085a005c01b00620d4c005871507c1002e011800f04ee00b40058489039a52e43ae4027801a016a011c02310be006a011c0d30b7e004c16a801b001e061400280230e3600341c9815b006a207409d8027003a0d14202817d0186397c12a8dba806b034c2b2801b0d2a004c00781550382052401e40238026006c0078185000a009c00e800702b201ec359800d02aa05f41c9841f02f500762df80130016006c08683410fc6085c0d283bb0e6e037c2f7400b8026002c84684c4801700b400d8013001e18bc16a8031077e09dc16d800b00a607e42e283728037006c009800f003a086428b800d0726056c09c401d803600743178023040a00bc846802c805f0e54317800f209e15642678b53106a02f408a811f010d008e00783c10e2a42541ef802d0af2036a00ec74500371094229801305aa003c87a80e90c861d743b0908d0ea640c4398802d039614d43fc9383207a37e48d18373017618a43428113022a046c16982ef256e0b6c20081a50392129405780d11201004e009800f030a003400d802f0026003400d801d0c5e00340078943173e1ea43d5815702b61e1481886bb043644541c68346803700741d6801b001e10941ee88fd11fd0076009810d001e061400e8023005f04dc5cf4023801a004a00ec01b001e020c16d401b8792003c15785bf01ee) (q (ReplayFast.packedGroup 4 0x1401a80090006008c05281011ab635846af8b8117050006011802f000600d40038005002609f400090410b3616948598edf0bca17842ff8e9900562e3c034877b0f86013c0d94005801600343358004801b00d40048023000e00446ad86590019001e0118007001d0046335800a801b004c01a84dd054203c401b400b806a002400180231aa60244005845f2412038a005c053001a00447208ea9002a3aac005819101b9005675480111c823a9402980231d4e00042f38b9b005e1f143be80150c42178c326802b0c0601947484011806a00340be82f71d4a004c13e80031d52005c751830f06263a4400880690bea007c1074017806a00340048d5316f6388c0cb800a802b00547574013800602940094015800a125475240138012000401181011ab6004c03b8d59092a35848f680e68027008c08092890205002600480230102040c000848701610026004800d0046002c01086db03b100260408001000601040118101020601cc0018487273900060118001038d001601180051c92005400b802300360062002c017002a008c0028009003a3aea004c003013602440068023229e009401e8179001100160028012803b008c7748023032e389a00dc1911dd100660118eba802f000c01180490281004e0118d5a800b008c00280810092) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30592 : (runProg 6 (evenMask 217) (s30592,get4 s30592 0) p30592).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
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
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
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
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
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
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h15 h16 h39 h56 h62 h64 h72 h79 h80 h84 h88 h102 h103 h108 h120 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s30592 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3767,Z7833,(R u1 Z3 1)⟩,⟨Z934,Z5088,Z934,Z934⟩,⟨(R u102 Z1749 102),(R Z6290 u64 64),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2613 113),(R (R Z7111 u88 88) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z141,Z4099,Z141,Z141⟩,⟨Z1151,Z5458,Z1151,Z1151⟩,⟨(R u102 Z1964 102),(R Z6454 u88 88),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u113 Z2933 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4384,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1370,Z5688,Z1370,Z1370⟩,⟨Z2234,Z6606,Z2234,Z2234⟩,⟨Z3244,(R (R Z7475 u16 16) u80 80),Z3244,Z3244⟩⟩,⟨⟨(R Z563 u79 79),Z4650,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1499 93),Z6086,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6839,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3519,(R (R Z7667 u88 88) u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3843,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1017 84),Z5114,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1813 u103 103),(R (R Z6326 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2708 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u84 (R u72 Z184 72) 84),Z4138,(R u84 (R u72 Z184 72) 84),(R u84 (R u72 Z184 72) 84)⟩,⟨(R Z1197 u88 88),Z5514,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z6488 u88 88),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z3018,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z475,Z4446,Z475,Z475⟩,⟨Z1411,Z5778,Z1411,Z1411⟩,⟨Z2257,(R Z6646 u108 108),Z2257,Z2257⟩,⟨Z3319,(R Z7515 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z605,Z4906,Z605,Z605⟩,⟨(R u93 Z1532 93),Z6130,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2510 113),(R Z6863 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3591,(R Z7713 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1042,Z5150,Z1042,Z1042⟩,⟨Z1830,(R Z6374 u108 108),Z1830,Z1830⟩,⟨(R u56 Z2796 56),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),Z4170,(R (R Z273 u8 8) u38 38),(R (R Z273 u8 8) u38 38)⟩,⟨Z1304,Z5546,Z1304,Z1304⟩,⟨(R u109 Z2121 109),Z6534,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3038,(R (R Z7439 u16 16) u80 80),Z3038,Z3038⟩⟩,⟨⟨Z501,Z4490,Z501,Z501⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5994,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2322 109),(R Z6730 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3372,(R (R Z7577 u64 64) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R Z719 u80 80),Z4960,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1583 93),(R Z6186 u88 88),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2528 49),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3647,(R Z7750 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4063,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1114,Z5430,Z1114,Z1114⟩,⟨Z1856,Z6420,Z1856,Z1856⟩,⟨(R u56 Z2847 56),(R (R Z7336 u88 88) u108 108),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u15 Z314 15),Z4329,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1348,Z5610,Z1348,Z1348⟩,⟨(R Z2183 u108 108),(R Z6568 u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7457 u16 16) u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u15 Z525 15),Z4532,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6030,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z6789 u16 16) u80 80),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3464,(R (R Z7636 u88 88) u108 108),Z3464,Z3464⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4996,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6254,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2575,(R (R Z7068 u16 16) u80 80),Z2575,Z2575⟩,⟨Z3729,(R Z7797 u108 108),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3794,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z958 u20 20),Z5092,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1765,(R (R Z6298 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u113 Z2617 113),(R Z7136 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z4103,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1160,Z5467,Z1160,Z1160⟩,⟨(R u102 Z1971 102),(R Z6462 u88 88),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u62 Z2953 62),(R (R Z7406 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u65 Z440 65),Z4418,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1381,Z5710,Z1381,Z1381⟩,⟨(R Z2238 u108 108),Z6616,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3258,(R (R Z7479 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨Z568,Z4655,Z568,Z568⟩,⟨(R u29 Z1503 29),(R Z6098 u64 64),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2490 49),Z6843,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3536,(R (R (R Z7672 u64 64) u88 88) u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨(R u84 Z1024 84),Z5122,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1818,(R (R Z6336 u16 16) u80 80),Z1818,Z1818⟩,⟨Z2734,(R (R (R Z7195 u16 16) u80 80) u108 108),Z2734,Z2734⟩⟩,⟨⟨Z194,Z4143,Z194,Z194⟩,⟨Z1203,Z5521,Z1203,Z1203⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6498,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R Z3023 u60 60),(R (R (R (R Z7427 u16 16) u80 80) u88 88) u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z483,Z4451,Z483,Z483⟩,⟨Z1416,Z5958,Z1416,Z1416⟩,⟨(R u45 Z2299 45),Z6658,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3327,(R Z7524 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R Z615 u108 108),Z4910,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1554 29),(R Z6142 u108 108),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2514 113),(R Z6867 u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3614,(R Z7734 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),Z5173,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,Z6390,Z1834,Z1834⟩,⟨Z2828,(R (R Z7299 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨(R u102 Z283 102),Z4188,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1316,Z5571,Z1316,Z1316⟩,⟨Z2144,(R Z6542 u108 108),Z2144,Z2144⟩,⟨(R u124 Z3079 124),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z505,Z4495,Z505,Z505⟩,⟨(R u124 Z1452 124),(R Z6002 u108 108),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2326 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3417,(R Z7596 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4968,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨Z1606,Z6196,Z1606,Z1606⟩,⟨(R u49 Z2532 49),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3680,(R Z7767 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4075,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1121,Z5436,Z1121,Z1121⟩,⟨(R Z1866 u108 108),Z6428,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2856 56),Z7345,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4345,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1353,Z5633,Z1353,Z1353⟩,⟨Z2187,(R Z6576 u108 108),Z2187,Z2187⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7461 u16 16) u80 80) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z536,Z4550,Z536,Z536⟩,⟨(R u93 Z1487 93),Z6046,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2411 109),Z6814,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3489,(R Z7644 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R Z905 u20 20),Z5005,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6262,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2579 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3738,(R (R Z7802 u64 64) u108 108),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3803,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z967 84),Z5101,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u39 Z1782 39),(R (R Z6306 u16 16) u80 80),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z7144 u64 64),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R u72 Z174 72),Z4119,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1172,Z5489,Z1172,Z1172⟩,⟨(R u102 Z1975 102),(R Z6470 u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u124 Z2975 124),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z455,Z4425,Z455,Z455⟩,⟨Z1395,Z5732,Z1395,Z1395⟩,⟨Z2243,Z6624,Z2243,Z2243⟩,⟨Z3263,(R (R Z7483 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨Z575,Z4675,Z575,Z575⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6108,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2497 49),(R Z6849 u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3543,(R (R Z7681 u64 64) u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1031 84),Z5131,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1822,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1822,Z1822⟩,⟨(R u102 Z2770 102),(R (R Z7200 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u1 Z206 1),Z4151,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u29 Z1255 29),Z5527,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u102 (R u72 Z2069 72) 102),(R Z6508 u108 108),(R u102 (R u72 Z2069 72) 102),(R u102 (R u72 Z2069 72) 102)⟩,⟨(R u124 Z3029 124),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z491,Z4468,Z491,Z491⟩,⟨Z1440,Z5976,Z1440,Z1440⟩,⟨(R u109 Z2314 109),Z6676,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3335,(R Z7547 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4916,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1564 29),Z6156,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2518 113),(R Z6880 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3618,Z7738,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3923,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1083 93),Z5186,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1838,(R Z6402 u88 88),Z1838,Z1838⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7305 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z287 72),Z4317,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1323,Z5587,Z1323,Z1323⟩,⟨Z2152,Z6552,Z2152,Z2152⟩,⟨(R u124 Z3085 124),(R (R Z7447 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z509,Z4513,Z509,Z509⟩,⟨(R u84 Z1456 84),Z6014,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6778 u64 64),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3451,(R Z7611 u64 64),Z3451,Z3451⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4974,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6206 u108 108),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2552 113),(R Z7008 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3706,(R Z7775 u64 64),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4081,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1142 u88 88),Z5443,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6438,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7361 u64 64),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u72 Z380 72),Z4366,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1357,Z5646,Z1357,Z1357⟩,⟨Z2198,Z6586,Z2198,Z2198⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7466 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z547,Z4564,Z547,Z547⟩,⟨(R u93 Z1491 93),Z6058,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z6820 u88 88),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3496,(R (R Z7653 u88 88) u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u84 Z921 84),Z5014,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6272,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2589 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3758,(R Z7814 u64 64),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3827,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z971 84),Z5105,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1799,(R (R Z6316 u16 16) u80 80),Z1799,Z1799⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z7154 u108 108),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z4132,(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨Z1192,Z5502,Z1192,Z1192⟩,⟨(R u39 Z1987 39),(R Z6478 u88 88),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u124 Z2987 124),(R (R Z7417 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z466,Z4431,Z466,Z466⟩,⟨Z1407,Z5746,Z1407,Z1407⟩,⟨Z2249,(R Z6636 u108 108),Z2249,Z2249⟩,⟨(R u124 Z3309 124),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z585,Z4692,Z585,Z585⟩,⟨(R u93 Z1527 93),Z6120,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2506 113),(R Z6855 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3575,(R Z7690 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1038 84) u88 88),Z5141,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1826,Z6358,Z1826,Z1826⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z7265 u108 108),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨Z244,Z4166,Z244,Z244⟩,⟨(R u93 Z1287 93),Z5536,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2107,Z6520,Z2107,Z2107⟩,⟨(R u124 Z3033 124),(R (R Z7435 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z497,Z4475,Z497,Z497⟩,⟨(R u84 Z1444 84),Z5986,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2318 109),Z6694,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3351,(R (R Z7551 u64 64) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4954,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1568 29),(R Z6168 u64 64),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2524 49),Z6921,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3633,Z7742,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4051,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1102,Z5421,Z1102,Z1102⟩,⟨Z1848,Z6412,Z1848,Z1848⟩,⟨(R u56 Z2841 56),Z7318,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u102 Z291 102),Z4321,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1341,Z5601,Z1341,Z1341⟩,⟨Z2159,Z6560,Z2159,Z2159⟩,⟨(R u124 Z3093 124),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u15 Z518 15),Z4526,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u29 Z1468 29),Z6022,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6784 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3458,(R (R Z7617 u64 64) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4986,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6242,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),Z7055,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3719,(R (R Z7781 u64 64) u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4094,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1146,Z5449,Z1146,Z1146⟩,⟨(R u102 Z1956 102),(R Z6446 u64 64),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2907 49),(R Z7376 u64 64),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4378,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1362,Z5662,Z1362,Z1362⟩,⟨(R Z2210 u47 47),Z6596,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z7471 u16 16) u80 80) u108 108),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z559 u79 79),Z4571,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1495 93),Z6070,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6830,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3503,(R (R Z7660 u88 88) u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u84 Z925 84),Z5041,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1733 u38 38),Z6282,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2603 113),Z7096,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3762,(R (R Z7826 u64 64) u108 108),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3771,(R Z7839 u64 64),(R u1 Z5 1)⟩,⟨Z936,Z5089,Z936,Z936⟩,⟨(R u102 Z1755 102),(R Z6292 u64 64),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2614 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z4100,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1154,Z5459,Z1154,Z1154⟩,⟨(R u102 Z1966 102),(R Z6456 u88 88),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2942,(R (R Z7403 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4401,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1374,Z5692,Z1374,Z1374⟩,⟨Z2235,Z6608,Z2235,Z2235⟩,⟨Z3245,(R (R Z7476 u16 16) u80 80),Z3245,Z3245⟩⟩,⟨⟨(R Z564 u79 79),Z4651,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1500,Z6088,Z1500,Z1500⟩,⟨(R Z2485 u80 80),Z6840,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3527,(R (R Z7669 u88 88) u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3847,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1018 84),Z5116,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1814 u103 103),(R (R Z6328 u16 16) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2714 113),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z185 72),Z4139,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1198 u88 88),Z5515,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R u39 Z2001 39) u47 47),(R (R Z6490 u64 64) u88 88),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R Z3020 u60 60),(R (R (R Z7423 u16 16) u80 80) u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z476,Z4447,Z476,Z476⟩,⟨Z1412,Z5782,Z1412,Z1412⟩,⟨Z2260,(R (R Z6650 u64 64) u108 108),Z2260,Z2260⟩,⟨Z3320,Z7520,Z3320,Z3320⟩⟩,⟨⟨(R Z612 u80 80),Z4907,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1534 93),Z6132,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2511 113),(R Z6864 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3595,(R Z7714 u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1044 29),Z5151,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1831,Z6382,Z1831,Z1831⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R Z7296 u16 16) u80 80),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u72 Z275 72),Z4171,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1307,Z5550,Z1307,Z1307⟩,⟨(R u109 Z2122 109),Z6536,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3042,(R (R Z7440 u16 16) u80 80),Z3042,Z3042⟩⟩,⟨⟨Z502,Z4492,Z502,Z502⟩,⟨(R u124 Z1449 124),Z5996,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2323 109),(R Z6747 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3373,(R Z7581 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R Z720 u80 80),Z4961,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1590 93),(R Z6188 u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2529 49),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3649,(R Z7751 u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4066,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1117,Z5431,Z1117,Z1117⟩,⟨Z1857,(R Z6422 u108 108),Z1857,Z1857⟩,⟨(R u56 Z2850 56),(R Z7341 u88 88),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4330,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨Z1349,Z5611,Z1349,Z1349⟩,⟨(R Z2184 u108 108),Z6570,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R Z7458 u16 16) u80 80),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R u15 Z529 15),Z4534,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u93 Z1484 93),Z6034,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2362 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3465,(R Z7641 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4997,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6256,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3733,(R Z7798 u108 108),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3797,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z959 u20 20),Z5095,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u39 Z1770 39),(R (R Z6300 u16 16) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2626,Z7137,Z2626,Z2626⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z4104,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1167,Z5468,Z1167,Z1167⟩,⟨(R u102 Z1972 102),(R Z6464 u88 88),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u62 Z2964 62),(R (R Z7407 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u65 Z441 65),Z4419,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1383,Z5711,Z1383,Z1383⟩,⟨(R Z2239 u108 108),Z6618,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3259,(R (R Z7480 u16 16) u80 80),Z3259,Z3259⟩⟩,⟨⟨Z569,Z4656,Z569,Z569⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z6100 u64 64),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2493 49),Z6844,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3538,(R Z7673 u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3855,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1025 84),Z5126,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1819,(R (R Z6342 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R Z7196 u16 16) u80 80),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R u1 Z195 1),Z4146,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u56 Z1205 56),Z5522,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6500,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R Z3024 u60 60),(R (R (R Z7428 u16 16) u80 80) u88 88),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z486,Z4452,Z486,Z486⟩,⟨Z1419,Z5962,Z1419,Z1419⟩,⟨(R u45 Z2306 45),Z6660,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3328,(R Z7530 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4911,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1555 29),(R Z6144 u108 108),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2515 113),(R (R Z6868 u64 64) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3615,Z7735,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1076 93),Z5177,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1835,Z6392,Z1835,Z1835⟩,⟨Z2831,(R (R (R Z7300 u16 16) u80 80) u108 108),Z2831,Z2831⟩⟩,⟨⟨(R u72 Z284 72),Z4313,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1317,Z5572,Z1317,Z1317⟩,⟨Z2146,(R Z6544 u108 108),Z2146,Z2146⟩,⟨(R u124 Z3080 124),(R (R Z7444 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z506,Z4510,Z506,Z506⟩,⟨(R u84 Z1453 84),(R Z6004 u108 108),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2328 109),Z6770,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3422,Z7601,Z3422,Z3422⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z4969,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R Z1627 u16 16),Z6198,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2549 113),(R Z6958 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3682,(R Z7769 u108 108),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4076,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1128,Z5437,Z1128,Z1128⟩,⟨(R Z1868 u108 108),Z6432,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2859 56),(R Z7346 u108 108),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u72 Z329 72),Z4349,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1354,Z5637,Z1354,Z1354⟩,⟨(R Z2188 u108 108),Z6578,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7462 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z541,Z4551,Z541,Z541⟩,⟨(R u93 Z1488 93),Z6050,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2420 109),(R Z6817 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3491,(R (R Z7645 u88 88) u108 108),Z3491,Z3491⟩⟩,⟨⟨(R Z906 u20 20),Z5006,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6266 u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2586 49),(R (R Z7077 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3739,Z7803,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3806,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z968 84),Z5102,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u39 Z1783 39),(R (R Z6310 u16 16) u80 80),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u84 Z2664 84),(R Z7145 u108 108),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u84 Z175 84),Z4120,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1173,Z5493,Z1173,Z1173⟩,⟨(R u102 Z1976 102),(R Z6472 u88 88),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u124 Z2976 124),(R (R Z7413 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z459,Z4426,Z459,Z459⟩,⟨Z1396,Z5733,Z1396,Z1396⟩,⟨Z2244,(R Z6626 u64 64),Z2244,Z2244⟩,⟨(R u124 Z3296 124),(R (R Z7484 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z579,Z4676,Z579,Z579⟩,⟨(R u29 Z1508 29),(R (R Z6110 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2500 49),Z6850,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3566,(R (R Z7684 u64 64) u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1035 84),Z5133,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1823,Z6350,Z1823,Z1823⟩,⟨(R u102 Z2779 102),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u65 Z221 65),Z4152,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1267 29),Z5531,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u102 (R u72 Z2071 72) 102),Z6512,(R u102 (R u72 Z2071 72) 102),(R u102 (R u72 Z2071 72) 102)⟩,⟨(R u124 Z3030 124),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z492,Z4470,Z492,Z492⟩,⟨(R u84 Z1441 84),Z5978,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2315 109),Z6680,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3337,(R Z7548 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4920,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z6162,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2519 113),(R Z6882 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3619,Z7739,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z87,Z3950,Z87,Z87⟩,⟨Z1095,Z5418,Z1095,Z1095⟩,⟨Z1839,(R Z6404 u88 88),Z1839,Z1839⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u102 (R u72 Z288 72) 102),Z4318,(R u102 (R u72 Z288 72) 102),(R u102 (R u72 Z288 72) 102)⟩,⟨Z1327,Z5593,Z1327,Z1327⟩,⟨Z2156,Z6554,Z2156,Z2156⟩,⟨(R u124 Z3087 124),(R (R Z7449 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z510,Z4515,Z510,Z510⟩,⟨(R u124 (R u84 Z1457 84) 124),Z6016,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2333 45),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3452,(R Z7613 u108 108),Z3452,Z3452⟩⟩,⟨⟨Z830,Z4978,Z830,Z830⟩,⟨(R (R Z1631 u16 16) u64 64),Z6218,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),(R (R Z7021 u64 64) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3710,(R Z7776 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4082,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1143 u88 88),Z5444,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 (R u102 Z1905 102) 109),Z6440,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7363 u108 108),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u72 Z383 72),Z4369,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1358,Z5653,Z1358,Z1358⟩,⟨Z2199,Z6588,Z2199,Z2199⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z548,Z4567,Z548,Z548⟩,⟨(R u93 Z1492 93),Z6062,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z6821 u88 88),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3498,(R Z7656 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u84 Z922 84),Z5016,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6276,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2590 49),(R Z7088 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3759,(R Z7816 u64 64),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z979,Z5108,Z979,Z979⟩,⟨Z1800,(R (R Z6318 u16 16) u80 80),Z1800,Z1800⟩,⟨Z2681,(R (R Z7157 u64 64) u108 108),Z2681,Z2681⟩⟩,⟨⟨(R u72 Z180 72),Z4134,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1193,Z5509,Z1193,Z1193⟩,⟨(R u39 Z1993 39),(R Z6480 u88 88),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u124 Z2988 124),(R (R Z7418 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z470,Z4432,Z470,Z470⟩,⟨Z1408,Z5769,Z1408,Z1408⟩,⟨Z2251,(R Z6638 u108 108),Z2251,Z2251⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z7494 u108 108),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R Z588 u16 16),Z4706,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1528 93),(R Z6122 u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2507 113),(R Z6856 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3581,(R Z7696 u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1039 84),Z5142,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1827,Z6362,Z1827,Z1827⟩,⟨(R u56 Z2791 56),(R Z7271 u64 64),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z247,Z4167,Z247,Z247⟩,⟨(R u93 Z1292 93),Z5537,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2110 109),Z6526,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3034 124),(R (R Z7436 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z498,Z4476,Z498,Z498⟩,⟨Z1445,Z5988,Z1445,Z1445⟩,⟨(R u109 Z2319 109),Z6696,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3352,(R Z7567 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4955,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z6178,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2525 49),Z6923,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3639,(R Z7747 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4052,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1107,Z5424,Z1107,Z1107⟩,⟨Z1850,Z6414,Z1850,Z1850⟩,⟨(R u56 Z2843 56),(R Z7320 u88 88),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u102 Z292 102),Z4322,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1342,Z5602,Z1342,Z1342⟩,⟨Z2171,Z6562,Z2171,Z2171⟩,⟨(R u124 Z3096 124),(R (R Z7453 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u15 Z519 15),Z4527,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u29 Z1470 29),Z6024,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2356 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3460,(R Z7626 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4990,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1654 u88 88),Z6244,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2557 113),Z7057,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3721,Z7783,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4095,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1147 u88 88),Z5453,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u102 Z1961 102),(R Z6448 u64 64),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u113 Z2921 113),(R (R Z7382 u64 64) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4381,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1363,Z5666,Z1363,Z1363⟩,⟨(R Z2211 u47 47),(R Z6600 u64 64),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z7472 u16 16) u80 80) u108 108),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z560 u79 79),Z4572,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1496 93),(R Z6074 u108 108),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2469,Z6831,Z2469,Z2469⟩,⟨Z3505,(R Z7661 u88 88),Z3505,Z3505⟩⟩,⟨⟨Z926,Z5042,Z926,Z926⟩,⟨(R Z1735 u38 38),Z6284,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2604 113),(R Z7100 u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3763,(R Z7828 u108 108),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3773,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z955,Z5090,Z955,Z955⟩,⟨(R u102 Z1756 102),(R (R Z6294 u16 16) u80 80),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2615 113),Z7126,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z4101,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1155,Z5463,Z1155,Z1155⟩,⟨(R u102 Z1967 102),(R Z6458 u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2946,(R (R (R Z7404 u16 16) u80 80) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z408 1),Z4402,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1376,Z5693,Z1376,Z1376⟩,⟨(R Z2236 u108 108),Z6612,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3246,(R (R Z7477 u16 16) u80 80),Z3246,Z3246⟩⟩,⟨⟨Z565,Z4652,Z565,Z565⟩,⟨(R u29 Z1501 29),Z6092,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6841 u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3528,(R (R Z7670 u88 88) u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3850,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1019 84),Z5117,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1815,(R (R Z6330 u16 16) u80 80),Z1815,Z1815⟩,⟨(R u113 Z2720 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z4140,(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨(R Z1199 u88 88),Z5516,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R u39 Z2002 39) u47 47),Z6494,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R Z3021 u60 60),(R (R (R Z7425 u16 16) u80 80) u88 88),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z477,Z4449,Z477,Z477⟩,⟨Z1413,Z5856,Z1413,Z1413⟩,⟨(R Z2266 u60 60),(R (R Z6652 u64 64) u108 108),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3323,(R Z7521 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4908,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R Z1552 u126 126),Z6134,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2512 113),(R Z6865 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3596,(R Z7729 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1056 29),Z5152,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1832,Z6384,Z1832,Z1832⟩,⟨(R u39 Z2801 39),(R (R Z7297 u16 16) u80 80),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u72 Z276 72),Z4186,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1309,Z5566,Z1309,Z1309⟩,⟨(R u109 Z2128 109),Z6538,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3044,(R (R Z7441 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨Z503,Z4493,Z503,Z503⟩,⟨(R u84 Z1450 84),Z5998,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2324 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3375,Z7588,Z3375,Z3375⟩⟩,⟨⟨(R Z721 u80 80),Z4965,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1592 93),Z6190,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2530 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3651,(R (R Z7753 u64 64) u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4070,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1118,Z5432,Z1118,Z1118⟩,⟨Z1860,(R Z6424 u108 108),Z1860,Z1860⟩,⟨(R u56 Z2852 56),(R (R Z7342 u64 64) u88 88),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u15 Z317 15),Z4331,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1350,Z5612,Z1350,Z1350⟩,⟨(R Z2185 u108 108),Z6572,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R Z7459 u16 16) u80 80),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R u15 Z530 15),Z4535,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u93 Z1485 93),Z6038,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3467,(R (R Z7642 u64 64) u88 88),Z3467,Z3467⟩⟩,⟨⟨Z883,Z5001,Z883,Z883⟩,⟨Z1659,Z6258,Z1659,Z1659⟩,⟨(R u49 Z2577 49),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3735,(R Z7800 u108 108),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z960 u20 20),Z5096,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u39 Z1771 39),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨Z2628,(R Z7138 u108 108),Z2628,Z2628⟩⟩,⟨⟨(R u72 Z172 72),Z4117,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1170,Z5472,Z1170,Z1170⟩,⟨(R u102 Z1973 102),(R (R Z6466 u88 88) u108 108),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u62 Z2965 62),(R (R Z7409 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u65 Z446 65),Z4420,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1386,Z5712,Z1386,Z1386⟩,⟨(R Z2240 u108 108),Z6620,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3260,(R (R Z7481 u16 16) u80 80),Z3260,Z3260⟩⟩,⟨⟨Z573,Z4670,Z573,Z573⟩,⟨(R u29 Z1505 29),Z6102,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2494 49),(R Z6847 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3540,(R Z7674 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3857,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1029 84),Z5127,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1820,(R (R Z6344 u16 16) u80 80),Z1820,Z1820⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (R Z7198 u16 16) u80 80),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R u1 Z200 1),Z4147,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u56 Z1210 56),Z5525,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u56 Z2047 56),Z6504,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3026 124),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z488,Z4466,Z488,Z488⟩,⟨Z1425,(R (R Z5970 u16 16) u80 80),Z1425,Z1425⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z6666,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,⟨Z3331,(R Z7532 u108 108),Z3331,Z3331⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4914,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z6146,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2516 113),Z6870,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3616,Z7736,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),Z5178,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1836,(R Z6398 u64 64),Z1836,Z1836⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7301 u16 16) u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z285 72),Z4314,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1321,Z5576,Z1321,Z1321⟩,⟨Z2150,Z6546,Z2150,Z2150⟩,⟨(R u124 Z3082 124),(R (R Z7445 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z507,Z4511,Z507,Z507⟩,⟨(R u124 (R u84 Z1454 84) 124),Z6008,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2329,Z6771,Z2329,Z2329⟩,⟨Z3427,(R Z7604 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4972,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R Z1628 u64 64),Z6200,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2550 113),(R Z6970 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3684,Z7770,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4078,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1139,Z5438,Z1139,Z1139⟩,⟨(R Z1869 u108 108),Z6434,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R u56 Z2861 56) u64 64),Z7348,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u72 Z332 72),Z4350,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1355,Z5638,Z1355,Z1355⟩,⟨Z2189,Z6580,Z2189,Z2189⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7463 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z542,Z4562,Z542,Z542⟩,⟨(R u93 Z1489 93),Z6052,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z6818 u88 88),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3493,(R Z7648 u88 88),Z3493,Z3493⟩⟩,⟨⟨(R Z907 u20 20),Z5007,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6268 u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2587 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3741,Z7804,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z969 84),Z5103,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1785,(R (R Z6312 u16 16) u80 80),Z1785,Z1785⟩,⟨(R u124 Z2668 124),Z7146,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z176,Z4130,Z176,Z176⟩,⟨Z1174,Z5494,Z1174,Z1174⟩,⟨(R u39 Z1983 39),(R Z6474 u88 88),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2982,(R (R Z7415 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z460,Z4428,Z460,Z460⟩,⟨Z1400,Z5737,Z1400,Z1400⟩,⟨Z2246,(R Z6628 u64 64),Z2246,Z2246⟩,⟨(R u124 Z3297 124),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z580,Z4690,Z580,Z580⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6114,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2502 49),Z6851,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3572,(R (R Z7687 u64 64) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1036 84) u88 88),Z5137,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1824,Z6352,Z1824,Z1824⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7227 u88 88),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z232 65),Z4162,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1281 93),Z5532,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u72 Z2074 72),Z6516,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u124 Z3031 124),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z495,Z4472,Z495,Z495⟩,⟨Z1442,Z5980,Z1442,Z1442⟩,⟨(R u109 Z2316 109),(R Z6688 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3339,(R Z7549 u108 108),Z3339,Z3339⟩⟩,⟨⟨Z671,Z4952,Z671,Z671⟩,⟨(R u29 Z1566 29),Z6164,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2521 113),(R Z6894 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3620,(R Z7740 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z3970,Z88,Z88⟩,⟨Z1098,Z5419,Z1098,Z1098⟩,⟨Z1845,Z6408,Z1845,Z1845⟩,⟨(R (R Z2838 u103 103) u120 120),Z7307,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u102 (R u72 Z289 72) 102),Z4319,(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,⟨Z1328,Z5597,Z1328,Z1328⟩,⟨Z2157,Z6556,Z2157,Z2157⟩,⟨(R u124 Z3089 124),(R (R Z7450 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z511,Z4516,Z511,Z511⟩,⟨(R u124 Z1458 124),Z6018,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6782 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3454,(R Z7615 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4980,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6222,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),(R Z7030 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3716,(R Z7777 u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4083,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1144 u88 88),Z5447,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 (R u102 Z1906 102) 109),Z6442,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u49 Z2895 49),(R Z7369 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z386 72),Z4370,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1359,Z5656,Z1359,Z1359⟩,⟨Z2205,Z6590,Z2205,Z2205⟩,⟨Z3211,(R (R (R Z7468 u16 16) u80 80) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z554,Z4568,Z554,Z554⟩,⟨(R u93 Z1493 93),Z6066,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z6822 u88 88) u108 108),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3500,(R Z7658 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u84 Z923 84),Z5020,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6278,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2591 49),Z7089,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3760,(R Z7818 u108 108),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z980,Z5109,Z980,Z980⟩,⟨Z1811,(R (R (R Z6322 u16 16) u80 80) u108 108),Z1811,Z1811⟩,⟨(R u49 Z2687 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u84 Z181 84),Z4135,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1195 u88 88),Z5510,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z1996 39),(R Z6484 u88 88),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2997 u126 126),(R (R Z7419 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z471,Z4442,Z471,Z471⟩,⟨Z1409,Z5773,Z1409,Z1409⟩,⟨Z2253,(R Z6640 u108 108),Z2253,Z2253⟩,⟨Z3317,(R Z7500 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z593,Z4707,Z593,Z593⟩,⟨(R u93 Z1529 93),Z6126,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2508 113),Z6857,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3582,(R Z7698 u108 108),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3877,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1040 84) u88 88),Z5143,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1828,Z6366,Z1828,Z1828⟩,⟨(R u56 Z2794 56),(R (R Z7277 u64 64) u108 108),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z264,Z4168,Z264,Z264⟩,⟨(R u93 Z1293 93),Z5541,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2115 109),Z6528,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3035 124),(R (R (R Z7437 u16 16) u80 80) u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z499,Z4486,Z499,Z499⟩,⟨(R u124 Z1446 124),Z5990,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2320 109),(R Z6700 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3357,(R (R Z7571 u88 88) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R Z696 u13 13),Z4956,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1580 93),Z6182,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2526 49),(R Z6931 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3641,(R Z7748 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4061,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1108,Z5425,Z1108,Z1108⟩,⟨Z1851,Z6416,Z1851,Z1851⟩,⟨(R u56 Z2844 56),(R Z7332 u88 88),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u102 Z293 102),Z4325,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1343,Z5603,Z1343,Z1343⟩,⟨Z2180,Z6564,Z2180,Z2180⟩,⟨(R u124 Z3100 124),(R (R (R Z7454 u16 16) u80 80) u108 108),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z522,Z4528,Z522,Z522⟩,⟨(R u29 Z1474 29),(R Z6026 u64 64),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3462,(R Z7633 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4991,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1655 u80 80),(R Z6246 u88 88),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2558 113),Z7066,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3725,(R Z7793 u64 64),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4096,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,Z5454,Z1148,Z1148⟩,⟨(R u102 Z1962 102),(R Z6450 u88 88),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u113 Z2927 113),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4382,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1368,Z5667,Z1368,Z1368⟩,⟨(R Z2212 u47 47),(R Z6602 u108 108),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R Z561 u79 79),Z4587,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1497 93),Z6078,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2475,(R Z6832 u108 108),Z2475,Z2475⟩,⟨Z3506,(R Z7662 u88 88),Z3506,Z3506⟩⟩,⟨⟨Z927,Z5046,Z927,Z927⟩,⟨Z1736,Z6286,Z1736,Z1736⟩,⟨(R u113 Z2605 113),Z7105,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3764,(R (R Z7829 u64 64) u108 108),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3793,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z957 u20 20),Z5091,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1762,(R (R Z6296 u16 16) u80 80),Z1762,Z1762⟩,⟨(R u113 Z2616 113),(R Z7130 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z165 u20 20),Z4102,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1158,Z5466,Z1158,Z1158⟩,⟨(R u102 Z1969 102),(R Z6460 u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u62 Z2952 62),(R (R Z7405 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u65 Z434 65),Z4403,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1380,Z5701,Z1380,Z1380⟩,⟨(R Z2237 u108 108),Z6614,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3257,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3257,Z3257⟩⟩,⟨⟨Z567,Z4654,Z567,Z567⟩,⟨(R u29 Z1502 29),Z6094,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6842,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3531,(R (R Z7671 u88 88) u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3852,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1023 84),Z5120,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1817 u103 103),(R (R Z6334 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2731,(R (R Z7194 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u84 Z187 84),Z4142,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1200,Z5520,Z1200,Z1200⟩,⟨Z2030,Z6496,Z2030,Z2030⟩,⟨(R Z3022 u60 60),(R (R (R Z7426 u16 16) u80 80) u88 88),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z478,Z4450,Z478,Z478⟩,⟨Z1414,Z5954,Z1414,Z1414⟩,⟨(R Z2267 u60 60),Z6656,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3325,Z7522,Z3325,Z3325⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4909,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1553,Z6138,Z1553,Z1553⟩,⟨(R u113 Z2513 113),(R Z6866 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3613,Z7733,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1065,Z5156,Z1065,Z1065⟩,⟨Z1833,Z6386,Z1833,Z1833⟩,⟨(R u39 Z2807 39),(R (R Z7298 u16 16) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z4187,(R u102 (R u72 Z277 72) 102),(R u102 (R u72 Z277 72) 102)⟩,⟨Z1311,Z5567,Z1311,Z1311⟩,⟨Z2136,Z6540,Z2136,Z2136⟩,⟨Z3051,(R (R Z7442 u16 16) u80 80),Z3051,Z3051⟩⟩,⟨⟨Z504,Z4494,Z504,Z504⟩,⟨Z1451,Z6000,Z1451,Z1451⟩,⟨(R u109 Z2325 109),(R Z6763 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3378,(R Z7590 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z722,Z4966,Z722,Z722⟩,⟨(R u93 Z1594 93),Z6194,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2531 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3656,Z7755,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4074,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1119,Z5433,Z1119,Z1119⟩,⟨(R Z1865 u108 108),Z6426,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2853 56),Z7344,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4341,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,⟨Z1352,Z5616,Z1352,Z1352⟩,⟨(R Z2186 u108 108),(R Z6574 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u15 Z531 15),Z4536,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1486 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2409 109),(R Z6805 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3488,(R Z7643 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R Z904 u20 20),Z5002,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6260,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2578 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3737,(R Z7801 u108 108),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z962,Z5097,Z962,Z962⟩,⟨(R u39 Z1772 39),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7139,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),Z4118,(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨Z1171,Z5488,Z1171,Z1171⟩,⟨(R u102 Z1974 102),(R (R Z6468 u88 88) u108 108),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R Z2970 u60 60),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4422,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,Z5716,Z1394,Z1394⟩,⟨Z2241,Z6622,Z2241,Z2241⟩,⟨Z3261,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3261,Z3261⟩⟩,⟨⟨Z574,Z4671,Z574,Z574⟩,⟨(R u29 Z1506 29),Z6106,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2496 49),Z6848,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3542,(R Z7678 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1030 84),Z5128,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1821,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1821,Z1821⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R Z7199 u16 16) u80 80),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u1 Z201 1),Z4148,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u56 Z1216 56),Z5526,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u102 Z2067 102),(R Z6506 u108 108),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u124 Z3028 124),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z489,Z4467,Z489,Z489⟩,⟨(R (R Z1437 u20 20) u60 60),Z5974,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2313 109),Z6668,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3333,(R Z7538 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4915,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1557 29),Z6154,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2517 113),(R Z6877 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3617,Z7737,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1082 93),Z5182,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1837,(R Z6400 u64 64),Z1837,Z1837⟩,⟨(R Z2835 u120 120),(R (R Z7303 u16 16) u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u102 (R u72 Z286 72) 102),Z4316,(R u102 (R u72 Z286 72) 102),(R u102 (R u72 Z286 72) 102)⟩,⟨Z1322,Z5580,Z1322,Z1322⟩,⟨Z2151,Z6548,Z2151,Z2151⟩,⟨(R u124 Z3083 124),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z508,Z4512,Z508,Z508⟩,⟨(R u124 Z1455 124),Z6012,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2330 45),(R Z6772 u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3434,(R Z7605 u108 108),Z3434,Z3434⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z4973,(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6202,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),(R (R Z6981 u64 64) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3688,Z7772,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4079,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1140,Z5442,Z1140,Z1140⟩,⟨(R Z1870 u108 108),Z6436,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z7352 u64 64),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4351,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1356,Z5642,Z1356,Z1356⟩,⟨Z2197,Z6584,Z2197,Z2197⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7464 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z546,Z4563,Z546,Z546⟩,⟨(R u93 Z1490 93),(R Z6054 u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,(R Z6819 u88 88),Z2435,Z2435⟩,⟨Z3495,(R (R Z7651 u64 64) u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u84 Z920 84),Z5011,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6270,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2588 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3756,Z7808,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z970 84),Z5104,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1789,(R (R Z6314 u16 16) u80 80),Z1789,Z1789⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z7152 u108 108),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R u72 Z178 72),Z4131,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1187,Z5498,Z1187,Z1187⟩,⟨(R u39 Z1984 39),(R Z6476 u88 88),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u124 Z2986 124),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z465,Z4430,Z465,Z465⟩,⟨Z1406,Z5738,Z1406,Z1406⟩,⟨Z2247,(R Z6630 u108 108),Z2247,Z2247⟩,⟨Z3300,(R (R Z7486 u16 16) u80 80),Z3300,Z3300⟩⟩,⟨⟨Z581,Z4691,Z581,Z581⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6118,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2505 49),Z6852,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3574,Z7688,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1037 84) u88 88),Z5138,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1825,(R Z6354 u88 88),Z1825,Z1825⟩,⟨Z2787,(R (R Z7231 u88 88) u108 108),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z233 65),Z4163,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1286 93),Z5535,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2084 45),Z6518,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3032 124),(R (R Z7434 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z496,Z4473,Z496,Z496⟩,⟨(R u124 Z1443 124),(R Z5984 u88 88),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2317 109),Z6692,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3341,(R Z7550 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4953,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z6166 u64 64),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2523 49),(R Z6900 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3632,(R Z7741 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4050,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1101,Z5420,Z1101,Z1101⟩,⟨Z1847,Z6410,Z1847,Z1847⟩,⟨(R Z2839 u103 103),Z7309,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z290,Z4320,Z290,Z290⟩,⟨Z1330,Z5598,Z1330,Z1330⟩,⟨Z2158,Z6558,Z2158,Z2158⟩,⟨(R u124 Z3091 124),(R (R Z7451 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z512,Z4525,Z512,Z512⟩,⟨(R u124 (R u84 Z1459 84) 124),Z6020,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u45 Z2336 45),(R (R Z6783 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3456,(R Z7616 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4981,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1639,(R Z6232 u64 64),Z1639,Z1639⟩,⟨(R u113 Z2555 113),(R Z7035 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3718,(R Z7778 u108 108),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4084,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1145 u88 88),Z5448,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u102 Z1951 102),Z6444,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u49 Z2902 49),(R Z7370 u108 108),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u72 Z392 72),Z4374,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1360,Z5658,Z1360,Z1360⟩,⟨Z2209,Z6594,Z2209,Z2209⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z7470 u16 16) u80 80) u108 108),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z558,Z4569,Z558,Z558⟩,⟨(R u93 Z1494 93),Z6068,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z6828 u64 64) u88 88),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3501,(R (R Z7659 u64 64) u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u84 Z924 84),Z5037,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1712,Z6280,Z1712,Z1712⟩,⟨(R u113 Z2602 113),Z7091,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3761,(R Z7824 u108 108),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3842,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z988,Z5110,Z988,Z988⟩,⟨(R Z1812 u103 103),(R (R (R Z6324 u16 16) u80 80) u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2705 u61 61),(R Z7176 u88 88),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z182,Z4136,Z182,Z182⟩,⟨(R Z1196 u88 88),Z5511,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R u39 Z1998 39) u47 47),(R Z6486 u88 88),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨Z2999,(R (R Z7421 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z472,Z4443,Z472,Z472⟩,⟨Z1410,Z5774,Z1410,Z1410⟩,⟨Z2255,(R Z6644 u108 108),Z2255,Z2255⟩,⟨Z3318,(R (R Z7505 u88 88) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z594,Z4708,Z594,Z594⟩,⟨(R u93 Z1531 93),Z6128,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2509 113),(R Z6862 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3589,(R Z7705 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1041 84) u88 88),Z5147,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1829,Z6368,Z1829,Z1829⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z7291 u64 64),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4169,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u93 Z1299 93),Z5545,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2116 109),(R Z6530 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3037,(R (R Z7438 u16 16) u80 80),Z3037,Z3037⟩⟩,⟨⟨Z500,Z4487,Z500,Z500⟩,⟨(R u84 Z1447 84),Z5992,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2321 109),(R Z6708 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3359,(R Z7576 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R Z718 u80 80),Z4959,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1581 93),Z6184,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2527 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3642,(R Z7749 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4062,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1111,Z5426,Z1111,Z1111⟩,⟨Z1854,Z6418,Z1854,Z1854⟩,⟨(R u56 Z2846 56),(R Z7334 u88 88),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z300,Z4326,Z300,Z300⟩,⟨Z1347,Z5607,Z1347,Z1347⟩,⟨Z2182,(R Z6566 u64 64),Z2182,Z2182⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z7455 u16 16) u80 80),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R u15 Z524 15),Z4531,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u29 Z1477 29),(R Z6028 u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2359 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3463,(R Z7634 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4992,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6252,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2574,(R Z7067 u64 64),Z2574,Z2574⟩,⟨Z3726,(R Z7795 u64 64),Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z139,Z4098,Z139,Z139⟩,⟨Z1149,Z5457,Z1149,Z1149⟩,⟨(R u102 Z1963 102),(R Z6452 u88 88),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u113 Z2928 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4383,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1369,Z5671,Z1369,Z1369⟩,⟨Z2232,(R Z6604 u108 108),Z2232,Z2232⟩,⟨Z3242,(R (R Z7474 u16 16) u80 80),Z3242,Z3242⟩⟩,⟨⟨Z562,Z4588,Z562,Z562⟩,⟨(R u93 Z1498 93),Z6082,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6838 u64 64),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3517,(R Z7663 u88 88),Z3517,Z3517⟩⟩,⟨⟨Z928,Z5050,Z928,Z928⟩,⟨(R Z1737 u38 38),Z6288,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2612 113),(R Z7106 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3765,(R (R Z7831 u64 64) u108 108),Z3765,Z3765⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30592 ok30592)
