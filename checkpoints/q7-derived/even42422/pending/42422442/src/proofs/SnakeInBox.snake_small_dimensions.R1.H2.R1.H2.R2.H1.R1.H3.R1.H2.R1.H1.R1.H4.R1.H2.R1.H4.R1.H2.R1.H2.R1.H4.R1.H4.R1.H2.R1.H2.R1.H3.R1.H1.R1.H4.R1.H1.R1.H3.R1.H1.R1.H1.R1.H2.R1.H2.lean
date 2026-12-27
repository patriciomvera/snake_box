import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s24965 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135007169977540662) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 134702859460757) (lf 918834384776822838) (lf 134702859460757) (lf 134702859460757)) (node (lf 1007711) (lf 1071965573368102982) (lf 1007711) (lf 1007711)) (node (lf 141304224719085) (lf 140750776483908) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 13758472325) (lf 1135024766928781398) (lf 13758472325) (lf 13758472325)) (node (lf 8389107757) (lf 136353133035596) (lf 8389107757) (lf 8389107757)) (node (lf 15101272273) (lf 8560226073697495678984) (lf 15101272273) (lf 15101272273)) (lf 3408159)) (node (node (lf 117659959222406) (lf 1116978477548552220) (lf 117659959222406) (lf 117659959222406)) (node (lf 98531217821735768159698950) (lf 85221546786828) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943819) (lf 101165136478230) (lf 16040943819) (lf 16040943819)) (lf 3408225)) (node (node (lf 11611234443) (lf 8264961095818015064110) (lf 11611234443) (lf 11611234443)) (node (lf 1712209) (lf 138001997414438) (lf 1712209) (lf 1712209)) (node (lf 16443547829) (lf 12348424230) (lf 16443547829) (lf 16443547829)) (lf 878300894926897196))) (node (node (node (lf 1089541) (lf 1135012667535679552) (lf 1089541) (lf 1089541)) (node (lf 135802102669463) (lf 136351656640566) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956932425629850) (lf 17181638811) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099197104318) (lf 1153049061244076102) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 95667109314694) (lf 17046683715) (lf 95667109314694) (lf 95667109314694)) (node (lf 8523358271) (lf 136353804124246) (lf 8523358271) (lf 8523358271)) (node (lf 1892515) (lf 936825693676109836) (lf 1892515) (lf 1892515)) (lf 3375413)) (node (node (lf 12684861589) (lf 783720898397323308) (lf 12684861589) (lf 12684861589)) (node (lf 57729259986953) (lf 137998239055886) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127393965) (lf 8560226081394077073430) (lf 139104127393965) (lf 139104127393965)) (lf 3309935)) (node (node (lf 1062952877763674276) (lf 1144009971320078382) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5839151123) (lf 16844881968) (lf 5839151123) (lf 5839151123)) (node (lf 140204444672183) (lf 17181638694) (lf 140204444672183) (lf 140204444672183)) (lf 810743601377476654))) (node (node (node (lf 4764917767) (lf 112161125417036) (lf 4764917767) (lf 4764917767)) (node (lf 516157) (lf 136352327729216) (lf 516157) (lf 516157)) (node (lf 14832738461) (lf 7674584199774221926408) (lf 14832738461) (lf 14832738461)) (lf 1157564758855778496)) (node (node (lf 14161207443) (lf 95667980976156) (lf 14161207443) (lf 14161207443)) (node (lf 1441187619047702576) (lf 738675560167014408) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443580645) (lf 118756785569806) (lf 16443580645) (lf 16443580645)) (lf 3522881)) (node (node (lf 417827) (lf 105564659515436) (lf 417827) (lf 417827)) (node (lf 1044949476249747592) (lf 1130512368053829652) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1144045712696983726) (lf 101166076002340) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3359103)) (node (node (lf 1071961176664260750) (lf 9150404814656219037748) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098999269854691476) (lf 12349300804) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 206716307161204) (lf 118760543928368) (lf 206716307161204) (lf 206716307161204)) (lf 878307492533633076))) (node (node (node (lf 5033271307) (lf 117660831105102) (lf 5033271307) (lf 5033271307)) (node (lf 1466539) (lf 136352864600136) (lf 1466539) (lf 1466539)) (node (lf 139653010940118) (lf 101164197117960) (lf 139653010940118) (lf 139653010940118)) (lf 3383707)) (node (node (lf 810733704834072708) (lf 9371765730346996776988) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 680003) (lf 1130531058946473992) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 738671705970737172) (lf 16040911047) (lf 16040911047)) (lf 3457359)) (node (node (lf 6912532487) (lf 9298122878036193493036) (lf 6912532487) (lf 6912532487)) (node (lf 130305886871693) (lf 137999715532836) (lf 130305886871693) (lf 130305886871693)) (node (lf 13724918087124272316468) (lf 936838887815807012) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 864780749122306076)) (node (node (lf 8929043885775664726162) (lf 963869282075787316) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798002144061571222) (lf 127553751547972) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956185273) (lf 14497022020) (lf 141303956185273) (lf 141303956185273)) (lf 1135006070465912884)))) (node (node (node (node (lf 1335429) (lf 918839882200670272) (lf 1335429) (lf 1335429)) (node (lf 9002857885867424759956) (lf 9150503894947532996662) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810635) (lf 140750777180230) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345000124) (lf 140751447654468) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 95118293049477) (lf 15033172035) (lf 95118293049477) (lf 95118293049477)) (node (lf 12953559197) (lf 1008923970718318670) (lf 12953559197) (lf 12953559197)) (node (lf 843877) (lf 1153049057083326472) (lf 843877) (lf 843877)) (lf 3522847)) (node (node (lf 18790662164) (lf 117658213859356) (lf 18790662164) (lf 18790662164)) (node (lf 127008023044231) (lf 137998105083916) (lf 127008023044231) (lf 127008023044231)) (node (lf 68726792478797) (lf 936849887629803542) (lf 68726792478797) (lf 68726792478797)) (lf 3539297)) (node (node (lf 1417261) (lf 7527136368864564609070) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 127553751547942) (lf 53331750395977) (lf 53331750395977)) (node (lf 69827109511255) (lf 17180262438) (lf 69827109511255) (lf 69827109511255)) (lf 918841537910636588))) (node (node (node (lf 4630618117) (lf 918844280247222307) (lf 4630618117) (lf 4630618117)) (node (lf 1107986675685277846) (lf 109964048269376) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 6510321693) (lf 1130538761970434152) (lf 6510321693) (lf 6510321693)) (node (lf 141304359002305) (lf 8707908152260916215888) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 14026924169) (lf 1144052852273938499) (lf 14026924169) (lf 14026924169)) (node (lf 516143) (lf 136354475212896) (lf 516143) (lf 516143)) (node (lf 1990851) (lf 1153035863212032012) (lf 1990851) (lf 1990851)) (lf 3359031)) (node (node (lf 157236471185422) (lf 7379508371979579588652) (lf 157236471185422) (lf 157236471185422)) (node (lf 57729796874249) (lf 85221681168398) (lf 57729796874249) (lf 57729796874249)) (node (lf 1135037413930401964) (lf 1153051257046138902) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3277175)) (node (node (lf 1062952877763625100) (lf 123156980039726) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728659) (lf 138002668585008) (lf 1728659) (lf 1728659)) (node (lf 140204310421687) (lf 14497022000) (lf 140204310421687) (lf 140204310421687)) (lf 107214061289518))) (node (node (node (lf 13355786375) (lf 963882483530252364) (lf 13355786375) (lf 13355786375)) (node (lf 1007679) (lf 9372062987713613070400) (lf 1007679) (lf 1007679)) (node (lf 6510338127) (lf 101164196872200) (lf 6510338127) (lf 6510338127)) (lf 3195139)) (node (node (lf 29139004465171) (lf 6715425576528734748700) (lf 29139004465171) (lf 29139004465171)) (node (lf 175926223011888) (lf 137997836484616) (lf 175926223011888) (lf 175926223011888)) (node (lf 16443547813) (lf 140747018207246) (lf 16443547813) (lf 16443547813)) (lf 3227973)) (node (node (lf 1351717) (lf 900814488709169196) (lf 1351717) (lf 1351717)) (node (lf 15772262603) (lf 85222217875478) (lf 15772262603) (lf 15772262603)) (node (lf 1144045712696983726) (lf 118758262046756) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3506559)) (node (node (lf 35737416622125) (lf 105565196386356) (lf 35737416622125) (lf 35737416622125)) (node (lf 1761367) (lf 138002669437008) (lf 1761367) (lf 1761367)) (node (lf 141303956300009) (lf 1062963868517138480) (lf 141303956300009) (lf 141303956300009)) (lf 918841538447507508))) (node (node (node (lf 7453250302387237781643) (lf 136347495546947) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2056363) (lf 1008918473160114252) (lf 2056363) (lf 2056363)) (node (lf 193520556818524) (lf 1062950676256882696) (lf 193520556818524) (lf 193520556818524)) (lf 3244303)) (node (node (lf 188423) (lf 7527172387765978988572) (lf 188423) (lf 188423)) (node (lf 11953940561512800755778) (lf 1130534357481406472) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 136904835915977) (lf 1071957876316946452) (lf 136904835915977) (lf 136904835915977)) (lf 3342673)) (node (node (lf 7046750245) (lf 139649520484396) (lf 7046750245) (lf 7046750245)) (node (lf 8707854109071898132620) (lf 1044925283906158628) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980549875) (lf 7674737337554715590692) (lf 16980549875) (lf 16980549875)) (lf 85767142006812)) (node (node (lf 11363716799950764785684) (lf 8265105214304626065460) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 15101272279) (lf 138004682096708) (lf 15101272279) (lf 15101272279)) (node (lf 9445854496202495295672) (lf 1044943977549987910) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 1144021519816441908)))) (node (node (node (node (lf 1335431) (lf 1008911880586788928) (lf 1335431) (lf 1335431)) (node (lf 1499191) (lf 12214452278) (lf 1499191) (lf 1499191)) (node (lf 1827019) (lf 1044949473161969744) (lf 1827019) (lf 1827019)) (node (lf 14093884496544902398014) (lf 140753326932036) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1171471) (lf 1144037459110920259) (lf 1171471) (lf 1171471)) (node (lf 16980091061) (lf 1144037459110920270) (lf 16980091061) (lf 16980091061)) (node (lf 1892581) (lf 1153003977374351372) (lf 1892581) (lf 1892581)) (lf 3211559)) (node (node (lf 1269907) (lf 9371954881531346681884) (lf 1269907) (lf 1269907)) (node (lf 8486466154191170060422) (lf 138003205947404) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68726792233005) (lf 891795194289618966) (lf 68726792233005) (lf 68726792233005)) (lf 3342691)) (node (node (lf 59926672416805) (lf 900815588220796974) (lf 59926672416805) (lf 59926672416805)) (node (lf 1513262256791060552) (lf 130852286480422) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 69826975260759) (lf 14496071718) (lf 69826975260759) (lf 69826975260759)) (lf 11544059948))) (node (node (node (lf 11074084997) (lf 963880284506996808) (lf 11074084997) (lf 11074084997)) (node (lf 136901614297269) (lf 112163071557696) (lf 136901614297269) (lf 136901614297269)) (node (lf 1843421) (lf 140754334629998) (lf 1843421) (lf 1843421)) (node (lf 141304224751841) (lf 140753059381352) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1712269) (lf 7895981168451274506268) (lf 1712269) (lf 1712269)) (node (lf 12953575599) (lf 9372081019704308629600) (lf 12953575599) (lf 12953575599)) (node (lf 7315726437) (lf 1153003977508569102) (lf 7315726437) (lf 7315726437)) (lf 3391803)) (node (node (lf 1581213) (lf 98967589650476) (lf 1581213) (lf 1581213)) (node (lf 128107668906183) (lf 1130517865209397262) (lf 128107668906183) (lf 128107668906183)) (node (lf 69826438324303) (lf 90164517191716) (lf 69826438324303) (lf 69826438324303)) (lf 3187075)) (node (node (lf 61026184060943) (lf 139649654702126) (lf 61026184060943) (lf 61026184060943)) (node (lf 16443449555) (lf 138004279394352) (lf 16443449555) (lf 16443449555)) (node (lf 140204310192311) (lf 135252279214128) (lf 140204310192311) (lf 140204310192311)) (lf 11677491246))) (node (node (node (lf 891795199122014343) (lf 1117004870861127756) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 1548467) (lf 963880277192065096) (lf 1548467) (lf 1548467)) (node (lf 8523604055) (lf 140746615472136) (lf 8523604055) (lf 8523604055)) (lf 3293443)) (node (node (lf 29139004465157) (lf 9150395794262824747036) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953559225) (lf 137997836648456) (lf 12953559225) (lf 12953559225)) (node (lf 7986864231) (lf 972891878251429902) (lf 7986864231) (lf 7986864231)) (lf 3211591)) (node (node (lf 125906229502117) (lf 112161729380396) (lf 125906229502117) (lf 125906229502117)) (node (lf 59928551710733) (lf 1130512368188047382) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577896691) (lf 101166076166180) (lf 16577896691) (lf 16577896691)) (lf 112163272884259)) (node (node (lf 3691421747) (lf 9298059832039456702516) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856248672326) (lf 138004280049768) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 136905775456441) (lf 130856380121136) (lf 136905775456441) (lf 136905775456441)) (lf 1008905283517022260))) (node (node (node (lf 42334217805837) (lf 139646433083459) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362575925) (lf 1144026463994495052) (lf 4362575925) (lf 4362575925)) (node (lf 15101321433) (lf 118756383162376) (lf 15101321433) (lf 15101321433)) (lf 3490073)) (node (node (lf 5838921751) (lf 7896125283639350624284) (lf 5838921751) (lf 5838921751)) (node (lf 11953940561512599404548) (lf 1130538755527983112) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 128108541542600) (lf 7674584207470803320854) (lf 128108541542600) (lf 128108541542600)) (lf 3359063)) (node (node (lf 3288637449) (lf 7896017207143898185774) (lf 3288637449) (lf 3288637449)) (node (lf 44535523106831) (lf 140754334023716) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980582645) (lf 972891879727824932) (lf 16980582645) (lf 16980582645)) (lf 13087506460)) (node (node (lf 99517816152213) (lf 9371954894725486215220) (lf 99517816152213) (lf 99517816152213)) (node (lf 136904298930391) (lf 936857584546742342) (lf 136904298930391) (lf 136904298930391)) (node (lf 2089211) (lf 127557845844072) (lf 2089211) (lf 2089211)) (lf 963877534855512118)))) (node (node (node (node (lf 1597579) (lf 12885450816) (lf 1597579) (lf 1597579)) (node (lf 11437512784544503578646) (lf 8265105215404137693238) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2056403) (lf 140751448268880) (lf 2056403) (lf 2056403)) (node (lf 140204310388959) (lf 1153035867104346182) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 5301985295) (lf 16912769148) (lf 5301985295) (lf 5301985295)) (node (lf 1564735) (lf 1135043453861691470) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 738667309266403340) (lf 1876131) (lf 1876131)) (lf 3457321)) (node (node (lf 1279072873654419468) (lf 9298275991627431346204) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 57729259987013) (lf 1130534357749841932) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307900154029) (lf 7674737329858134196246) (lf 130307900154029) (lf 130307900154029)) (lf 3342701)) (node (node (lf 130303739125925) (lf 112161863598126) (lf 130303739125925) (lf 130303739125925)) (node (lf 15101206729) (lf 17181925414) (lf 15101206729) (lf 15101206729)) (node (lf 136905775538391) (lf 140751447654438) (lf 136905775538391) (lf 136905775538391)) (lf 1135001672419401772))) (node (node (node (lf 4764803079) (lf 1117002671837872200) (lf 4764803079) (lf 4764803079)) (node (lf 1116998273120780468) (lf 963875879145553984) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1810637) (lf 972859992011096072) (lf 1810637) (lf 1810637)) (node (lf 1157564759124410592) (lf 1153051262549065832) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 1543675923) (lf 7527055294175667142684) (lf 1543675923) (lf 1543675923)) (node (lf 17114325167) (lf 1130481580922486792) (lf 17114325167) (lf 17114325167)) (node (lf 7315693605) (lf 738668408778031118) (lf 7315693605) (lf 7315693605)) (lf 3408193)) (node (node (lf 1335331) (lf 819749695416352812) (lf 1335331) (lf 1335331)) (node (lf 128107132035209) (lf 1130534357884059662) (lf 128107132035209) (lf 128107132035209)) (node (lf 13503516619794991923246) (lf 1044925280483065892) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3416479)) (node (node (lf 91277957943850287122169870) (lf 819754093462863924) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14832836757) (lf 138004682096688) (lf 14832836757) (lf 14832836757)) (node (lf 9150697582724241866934) (lf 14496071728) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1144009973803499566))) (node (node (node (lf 13490004103) (lf 1144026466477916236) (lf 13490004103) (lf 13490004103)) (node (lf 1564851) (lf 9298122893429356281928) (lf 1564851) (lf 1564851)) (node (lf 1040479) (lf 118756382998536) (lf 1040479) (lf 1040479)) (lf 3449251)) (node (node (lf 99516339626117) (lf 7896026204447548293148) (lf 99516339626117) (lf 99516339626117)) (node (lf 1597507) (lf 1130517864806744072) (lf 1597507) (lf 1597507)) (node (lf 16040927463) (lf 140751985033230) (lf 16040927463) (lf 16040927463)) (lf 3391821)) (node (node (lf 1026915284114751620) (lf 11543363628) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928551661581) (lf 140754333909014) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007157) (lf 1062950678135930916) (lf 2007157) (lf 2007157)) (lf 783715955829489692)) (node (node (lf 16308936883) (lf 112162266251316) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415303) (lf 114359611818052) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641238745) (lf 1108019656671526960) (lf 136905641238745) (lf 136905641238745)) (lf 13087703092))) (node (node (node (lf 11610988683) (lf 14362001475) (lf 11610988683) (lf 11610988683)) (node (lf 4094074925) (lf 9298122895628379537484) (lf 4094074925) (lf 4094074925)) (node (lf 15101305049) (lf 972886380290555912) (lf 15101305049) (lf 15101305049)) (lf 3473693)) (node (node (lf 118209782145159) (lf 9371864809538799108124) (lf 118209782145159) (lf 118209782145159)) (node (lf 47834057990151) (lf 1130481581190922252) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449976939) (lf 82466593619990) (lf 7449976939) (lf 7449976939)) (lf 3391835)) (node (node (lf 1333122667527831560) (lf 9371756733043346669614) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 61028197523471) (lf 16845832230) (lf 61028197523471) (lf 61028197523471)) (node (lf 16712114357) (lf 1153035864822644772) (lf 16712114357) (lf 16712114357)) (lf 1144021518205829148)) (node (node (lf 101716973625493) (lf 7527136373262611120182) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711885001) (lf 1044943975603830854) (lf 16711885001) (lf 16711885001)) (node (lf 14020088513050675347516) (lf 140753998643318) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 12214362166))))) (node (node (node (node (node (lf 1106053) (lf 1144014371850010678) (lf 1106053) (lf 1106053)) (node (lf 134702322458773) (lf 7896125297933001785398) (lf 134702322458773) (lf 134702322458773)) (node (lf 12765696389844770111562) (lf 1130534361642156102) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 141304224653533) (lf 118761215098948) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11611119757) (lf 1144031961552699459) (lf 11611119757) (lf 11611119757)) (node (lf 8389107741) (lf 138552156323916) (lf 8389107741) (lf 8389107741)) (node (lf 17248821465) (lf 1153035862943596552) (lf 17248821465) (lf 17248821465)) (lf 3440927)) (node (node (lf 1543675913) (lf 1134992876326469660) (lf 1543675913) (lf 1543675913)) (node (lf 127008023060679) (lf 137998104920076) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772246187) (lf 1044917583901753366) (lf 15772246187) (lf 15772246187)) (lf 3440993)) (node (node (lf 15772000427) (lf 100067235512366) (lf 15772000427) (lf 15772000427)) (node (lf 44535523156041) (lf 114359611818022) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298276040563618513076) (lf 14495907878) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 819749701120606252))) (node (node (node (lf 872488965) (lf 1144019869408149568) (lf 872488965) (lf 872488965)) (node (lf 855785096552530070) (lf 138550679928886) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1810525) (lf 17181925592) (lf 1810525) (lf 1810525)) (node (lf 9408965512754617893054) (lf 1044953874765250640) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 9597722761) (lf 17047249022) (lf 9597722761) (lf 9597722761)) (node (lf 4228309039) (lf 138552827412566) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 140746883989516) (lf 1990891) (lf 1990891)) (lf 3391797)) (node (node (lf 14832345229) (lf 9297942734051098345516) (lf 14832345229) (lf 14832345229)) (node (lf 57729796874309) (lf 85221681004558) (lf 57729796874309) (lf 57729796874309)) (node (lf 1135037413930598604) (lf 1153035863883120662) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3482023)) (node (node (lf 1062944631225090188) (lf 8265105211006091182126) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12470512451469747699730) (lf 108862053597232) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 136905775440055) (lf 140753058463782) (lf 136905775440055) (lf 136905775440055)) (lf 878300895061114926))) (node (node (node (lf 4765048839) (lf 112155421147203) (lf 4765048839) (lf 4765048839)) (node (lf 499763) (lf 138551351017536) (lf 499763) (lf 499763)) (node (lf 16980353181) (lf 9002749773083725561864) (lf 16980353181) (lf 16980353181)) (lf 1157563659344150720)) (node (node (lf 7748434236364146507923) (lf 9150368772665060474908) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 175926223028284) (lf 85221278269448) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638241445) (lf 140747018125326) (lf 15638241445) (lf 15638241445)) (lf 3547567)) (node (node (lf 1351843) (lf 9150449846254446313516) (lf 1351843) (lf 1351843)) (node (lf 1044953874296258696) (lf 738675561106538518) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 131407344877742) (lf 90164517273636) (lf 131407344877742) (lf 131407344877742)) (lf 3383707)) (node (node (lf 130854635823246) (lf 9297978767246163886132) (lf 130854635823246) (lf 130854635823246)) (node (lf 134154915823764) (lf 108864000450630) (lf 134154915823764) (lf 134154915823764)) (node (lf 206716307161192) (lf 1044943972181000240) (lf 206716307161192) (lf 206716307161192)) (lf 900827139937992756))) (node (node (node (lf 13624254603) (lf 123151745400899) (lf 13624254603) (lf 13624254603)) (node (lf 1466523) (lf 138551887888456) (lf 1466523) (lf 1466523)) (node (lf 1843297) (lf 936849886690279432) (lf 1843297) (lf 1843297)) (lf 3195149)) (node (node (lf 1237015) (lf 7527136358968959959068) (lf 1237015) (lf 1237015)) (node (lf 1630403) (lf 1062934733338279944) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 7674584206371291693076) (lf 16577781959) (lf 16577781959)) (lf 3178833)) (node (node (lf 88859811120685952352403462) (lf 123156845821996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062970472298815690) (lf 90170355908644) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 139104933028083) (lf 118758262210596) (lf 139104933028083) (lf 139104933028083)) (lf 900827138327379996)) (node (node (lf 1482805) (lf 1008905279020580916) (lf 1482805) (lf 1482805)) (node (lf 9076770979996205891734) (lf 138004279394372) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303956054201) (lf 127555697705028) (lf 141303956054201) (lf 141303956054201)) (lf 1135014320561684532)))) (node (node (node (node (lf 1597573) (lf 918841539252813888) (lf 1597573) (lf 1597573)) (node (lf 9002839869819446395028) (lf 9298077847537477845046) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056413) (lf 140754334302278) (lf 2056413) (lf 2056413)) (node (lf 9445872513899808129212) (lf 127557845188676) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 112710479093893) (lf 15033983072) (lf 112710479093893) (lf 112710479093893)) (node (lf 16980123837) (lf 14362001486) (lf 16980123837) (lf 16980123837)) (node (lf 876645) (lf 1153052355618258952) (lf 876645) (lf 876645)) (lf 3309861)) (node (node (lf 18790662152) (lf 9298122869240100470812) (lf 18790662152) (lf 18790662152)) (node (lf 1035945575462789314) (lf 891797947766325260) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 68726792478765) (lf 118759605059606) (lf 68726792478765) (lf 68726792478765)) (lf 3162467)) (node (node (lf 26941055131685) (lf 864786791201767470) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502292552) (lf 138004279394342) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 69827109511223) (lf 127555697704998) (lf 69827109511223) (lf 69827109511223)) (lf 94568939372588))) (node (node (node (lf 4630683653) (lf 918844288233209928) (lf 4630683653) (lf 4630683653)) (node (lf 1107989974287310998) (lf 9371846814931498893376) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8389369933) (lf 140754334580840) (lf 8389369933) (lf 8389369933)) (node (lf 141304358969569) (lf 1153049061915164752) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1712271) (lf 1144052856904466556) (lf 1712271) (lf 1712271)) (node (lf 8523341871) (lf 138553498501216) (lf 8523341871) (lf 8523341871)) (node (lf 1990819) (lf 140751985016844) (lf 1990819) (lf 1990819)) (lf 3408183)) (node (node (lf 157236471513110) (lf 7527082324569524437036) (lf 157236471513110) (lf 157236471513110)) (node (lf 119311039013063) (lf 137998239301646) (lf 119311039013063) (lf 119311039013063)) (node (lf 9298226494919463764140) (lf 1153052356557783062) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3408249)) (node (node (lf 1433647) (lf 9371954891426951331886) (lf 1433647) (lf 1433647)) (node (lf 16309215443) (lf 14496784432) (lf 16309215443) (lf 16309215443)) (node (lf 135805995245751) (lf 127555697705008) (lf 135805995245751) (lf 135805995245751)) (lf 963877534318641198))) (node (node (node (lf 10134610055) (lf 13691543628) (lf 10134610055) (lf 10134610055)) (node (lf 417835) (lf 9372081002112122585152) (lf 417835) (lf 417835)) (node (lf 8523620447) (lf 74771354402824) (lf 8523620447) (lf 8523620447)) (lf 3219847)) (node (node (lf 1946329093) (lf 7527082315773431414812) (lf 1946329093) (lf 1946329093)) (node (lf 12953575609) (lf 101165472743432) (lf 12953575609) (lf 12953575609)) (node (lf 1892455) (lf 118756785815566) (lf 1892455) (lf 1892455)) (lf 3293509)) (node (node (lf 3557138469) (lf 109962706092076) (lf 3557138469) (lf 3557138469)) (node (lf 13758980235) (lf 137998776008726) (lf 13758980235) (lf 13758980235)) (node (lf 7986913395) (lf 1044925280483147812) (lf 7986913395) (lf 7986913395)) (lf 3539327)) (node (node (lf 4362477615) (lf 9371810779537410097204) (lf 4362477615) (lf 4362477615)) (node (lf 65426781003847) (lf 14497022107) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956299993) (lf 1071971067906097200) (lf 141303956299993) (lf 141303956299993)) (lf 107214463942708))) (node (node (node (lf 1155085) (lf 136352529055822) (lf 1155085) (lf 1155085)) (node (lf 2056347) (lf 13690847308) (lf 2056347) (lf 2056347)) (node (lf 1585320401457348688) (lf 140749837500424) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3375385)) (node (node (lf 450583) (lf 109961632350236) (lf 450583) (lf 450583)) (node (lf 11953832472922519257092) (lf 1098963530357309448) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136904835899593) (lf 140751985082388) (lf 136904835899593) (lf 136904835899593)) (lf 3277139)) (node (node (lf 3288653833) (lf 9298276000423524368428) (lf 3288653833) (lf 3288653833)) (node (lf 1062970472097464460) (lf 1130531060825522212) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104664576181) (lf 972886382169604132) (lf 139104664576181) (lf 139104664576181)) (lf 963859940924637212)) (node (node (lf 11363716799950764670996) (lf 117659824472116) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 14564384969) (lf 17181139012) (lf 14564384969) (lf 14564384969)) (node (lf 1024123) (lf 118761215950928) (lf 1024123) (lf 1024123)) (lf 864791194952532022)))) (node (node (node (node (lf 1597575) (lf 1008911876090257472) (lf 1597575) (lf 1597575)) (node (lf 65424633258007) (lf 1116992771199713334) (lf 65424633258007) (lf 65424633258007)) (node (lf 2056415) (lf 1130531063778312272) (lf 2056415) (lf 2056415)) (node (lf 14093884496544365527102) (lf 972891882009526342) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3154239499) (lf 16644333688) (lf 3154239499) (lf 3154239499)) (node (lf 12684992669) (lf 16643981390) (lf 12684992669) (lf 12684992669)) (node (lf 1925349) (lf 738667307253137420) (lf 1925349) (lf 1925349)) (lf 3227943)) (node (node (lf 1269899) (lf 136349911810076) (lf 1269899) (lf 1269899)) (node (lf 1035945575395639430) (lf 1044920335097200652) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429720636300764741676) (lf 936831191234412566) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3211625)) (node (node (lf 59926672416781) (lf 109962840309806) (lf 59926672416781) (lf 59926672416781)) (node (lf 123709085556937) (lf 138004682096678) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826975031351) (lf 118760543928358) (lf 69826975031351) (lf 69826975031351)) (lf 13087637548))) (node (node (node (lf 11074117765) (lf 1008916280780783688) (lf 11074117765) (lf 11074117765)) (node (lf 136902151184567) (lf 9150503900445091135552) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305037) (lf 140754334695542) (lf 15101305037) (lf 15101305037)) (node (lf 141304224751809) (lf 140753327816812) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1712265) (lf 94568469331996) (lf 1712265) (lf 1712265)) (node (lf 17114341567) (lf 139654889193596) (lf 17114341567) (lf 17114341567)) (node (lf 7047258181) (lf 738668406764765198) (lf 7047258181) (lf 7047258181)) (lf 3522875)) (node (node (lf 1843357) (lf 9150395803058917769260) (lf 1843357) (lf 1843357)) (node (lf 119310502125705) (lf 1130531059349127182) (lf 119310502125705) (lf 119310502125705)) (node (lf 69826438324271) (lf 891802890870767652) (lf 69826438324271) (lf 69826438324271)) (lf 3219847)) (node (node (lf 25841409253391) (lf 9372062977818008420398) (lf 25841409253391) (lf 25841409253391)) (node (lf 14564352149) (lf 129752774836272) (lf 14564352149) (lf 14564352149)) (node (lf 135805189939383) (lf 17181376560) (lf 135805189939383) (lf 135805189939383)) (lf 13087653934))) (node (node (node (lf 1122313) (lf 1135019267223158860) (lf 1122313) (lf 1122313)) (node (lf 1548459) (lf 13422411848) (lf 1548459) (lf 1548459)) (node (lf 778327) (lf 101164196954120) (lf 778327) (lf 778327)) (lf 3326211)) (node (node (lf 99516339626131) (lf 9297969746852769595420) (lf 99516339626131) (lf 99516339626131)) (node (lf 17248559293) (lf 891797947497889800) (lf 17248559293) (lf 17248559293)) (node (lf 7449927751) (lf 1153035863346249742) (lf 7449927751) (lf 7449927751)) (lf 3227975)) (node (node (lf 125906229436549) (lf 9150503889449974857772) (lf 125906229436549) (lf 125906229436549)) (node (lf 59928820162629) (lf 1130517865746268182) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577880275) (lf 891813892295540772) (lf 16577880275) (lf 16577880275)) (lf 117660831105059)) (node (node (lf 92487031301390908245950482) (lf 918833285265195060) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12617996332616565440534) (lf 138004682702958) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 136905775325369) (lf 17181638704) (lf 136905775325369) (lf 136905775325369)) (lf 12080021539))) (node (node (node (lf 9887652997285959254020) (lf 139651063988302) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4362575917) (lf 8265105227498765598796) (lf 4362575917) (lf 4362575917)) (node (lf 15101321425) (lf 1044909887320522760) (lf 15101321425) (lf 15101321425)) (lf 3375389)) (node (node (lf 5838659603) (lf 112160655638556) (lf 5838659603) (lf 5838659603)) (node (lf 1630279) (lf 140747891343368) (lf 1630279) (lf 1630279)) (node (lf 1117020816129425608) (lf 8560027923010472411158) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3424599)) (node (node (lf 7046832165) (lf 8264952088618760306734) (lf 7046832165) (lf 7046832165)) (node (lf 61028331806735) (lf 10402267174) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104933028021) (lf 8560226089090658467876) (lf 139104933028021) (lf 139104933028021)) (lf 1135014318951071772)) (node (node (lf 103916265447589) (lf 136351522422836) (lf 103916265447589) (lf 103916265447589)) (node (lf 136903762043081) (lf 1130517868967493702) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056435) (lf 130856380727406) (lf 2056435) (lf 2056435)) (lf 1008906383028650038)))) (node (node (node (node (lf 1335443) (lf 13087801408) (lf 1335443) (lf 1335443)) (node (lf 11437512780695877238806) (lf 117659958689846) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728667) (lf 140754334384208) (lf 1728667) (lf 1728667)) (node (lf 9445881521099734106334) (lf 1044953874094161990) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 9961593105863866925062) (lf 16912449603) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 4362592311) (lf 1144052852273938510) (lf 4362592311) (lf 4362592311)) (node (lf 1925351) (lf 7674584201973245181964) (lf 1925351) (lf 1925351)) (lf 3457327)) (node (node (lf 1279072875734867988) (lf 9372062967922403770396) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 40136939708425) (lf 1130485979371716622) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127590605) (lf 972886381230080022) (lf 139104127590605) (lf 139104127590605)) (lf 3162479)) (node (node (lf 130304812884133) (lf 9298077843139431333934) (lf 130304812884133) (lf 130304812884133)) (node (lf 123159329734856) (lf 12349300784) (lf 123159329734856) (lf 123159329734856)) (node (lf 136905775538359) (lf 127557845188646) (lf 136905775538359) (lf 136905775538359)) (lf 1135014320024813612))) (node (node (node (lf 1543626759) (lf 1135017070347386952) (lf 1543626759) (lf 1543626759)) (node (lf 136351858475188) (lf 12885540928) (lf 136351858475188) (lf 136351858475188)) (node (lf 2072797) (lf 1153003977105915912) (lf 2072797) (lf 2072797)) (node (lf 1157564759124410560) (lf 1153052362060709992) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 5570207763) (lf 783712102304301084) (lf 5570207763) (lf 5570207763)) (node (lf 1144019871287656622) (lf 698139315229851656) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7852564549) (lf 7674584203072756809742) (lf 7852564549) (lf 7852564549)) (lf 3440961)) (node (node (lf 303139) (lf 7896026213243641315372) (lf 303139) (lf 303139)) (node (lf 128107668906121) (lf 85222083575828) (lf 128107668906121) (lf 128107668906121)) (node (lf 140203773485231) (lf 1071946878649942052) (lf 140203773485231) (lf 140203773485231)) (lf 3441021)) (node (node (lf 104465350082702) (lf 7896026217641687826484) (lf 104465350082702) (lf 104465350082702)) (node (lf 16443449493) (lf 135250333057072) (lf 16443449493) (lf 16443449493)) (node (lf 9372058511608756486326) (lf 127550328700976) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 819754099167117364))) (node (node (node (lf 13490004101) (lf 1144026463994478659) (lf 13490004101) (lf 13490004101)) (node (lf 1564843) (lf 9371909869724328706120) (lf 1564843) (lf 1564843)) (node (lf 15101321431) (lf 1044909887320358920) (lf 15101321431) (lf 15101321431)) (lf 3482023)) (node (node (lf 10537312389) (lf 8264961085922410414108) (lf 10537312389) (lf 10537312389)) (node (lf 565315) (lf 118757658787848) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 1153049057485979662) (lf 16577798375) (lf 16577798375)) (lf 3457357)) (node (node (lf 1026919682161262724) (lf 1116987273641574444) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 100344237589254090412032012) (lf 90170355662884) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727597867123) (lf 1107986674409717796) (lf 68727597867123) (lf 68727597867123)) (lf 810737553593761820)) (node (node (lf 12282388627) (lf 9150503893848021368884) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415255) (lf 138002668585028) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905641238713) (lf 140753998102576) (lf 136905641238713) (lf 136905641238713)) (lf 1116991674574110772))) (node (node (node (lf 13758472331) (lf 14362894422) (lf 13758472331) (lf 13758472331)) (node (lf 4094074909) (lf 123158993305676) (lf 4094074909) (lf 4094074909)) (node (lf 15101305041) (lf 8560181037701221892104) (lf 15101305041) (lf 15101305041)) (lf 3490077)) (node (node (lf 100065692762246) (lf 963856087936253980) (lf 100065692762246) (lf 100065692762246)) (node (lf 98530627489893313900199942) (lf 738675560435449868) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040960235) (lf 101165136396310) (lf 16040960235) (lf 16040960235)) (lf 3539291)) (node (node (lf 1400875) (lf 7527091332868290822190) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465414) (lf 10402431014) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980549861) (lf 1044953871812460580) (lf 16980549861) (lf 16980549861)) (lf 783720904101576748)) (node (node (lf 134702591025317) (lf 864791189248278582) (lf 134702591025317) (lf 134702591025317)) (node (lf 1117015867454570696) (lf 1130531063107223622) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 14020088513050675216444) (lf 936857579513495620) (lf 14020088513050675216444) (lf 14020088513050675216444)) (lf 13087719478))))) (node (node (node (node (node (lf 1138821) (lf 1144014369366499382) (lf 1138821) (lf 1138821)) (node (lf 6936804533563976614036) (lf 8265060179407863906358) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827037) (lf 1130537660177088582) (lf 1827037) (lf 1827037)) (node (lf 9445872513900345131228) (lf 1044949469739221060) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 13758603405) (lf 1144031966183538774) (lf 13758603405) (lf 13758603405)) (node (lf 12953559221) (lf 139651667968076) (lf 12953559221) (lf 12953559221)) (node (lf 17248821457) (lf 1044953869933412360) (lf 17248821457) (lf 17248821457)) (lf 3473695)) (node (node (lf 153933104447496) (lf 1144000075715428380) (lf 153933104447496) (lf 153933104447496)) (node (lf 118210990497927) (lf 101165472776204) (lf 118210990497927) (lf 118210990497927)) (node (lf 9224444023324234301610) (lf 1107967979624464406) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490145)) (node (node (lf 11745452171) (lf 9297978763947629002798) (lf 11745452171) (lf 11745452171)) (node (lf 53331750412365) (lf 138002668584998) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023543) (lf 127550328537126) (lf 2023543) (lf 2023543)) (lf 878307491996762156))) (node (node (node (lf 4630585349) (lf 1144019866924638272) (lf 4630585349) (lf 4630585349)) (node (lf 1107989974287311026) (lf 139650191573046) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 6510321741) (lf 1130533264412213352) (lf 6510321741) (lf 6510321741)) (node (lf 141304359002361) (lf 1071975472529522768) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1171597) (lf 1144050655733727352) (lf 1171597) (lf 1171597)) (node (lf 516151) (lf 139652339056726) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 140746884153356) (lf 1925315) (lf 1925315)) (lf 3424565)) (node (node (lf 8117414155484147122316) (lf 9371729710346070769708) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535120437257) (lf 137998239137806) (lf 44535120437257) (lf 44535120437257)) (node (lf 1135037413930598572) (lf 140751985098774) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3178869)) (node (node (lf 1062952877763674252) (lf 117659421818926) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1761491) (lf 138001997414448) (lf 1761491) (lf 1761491)) (node (lf 136905775308983) (lf 140753461166118) (lf 136905775308983) (lf 136905775308983)) (lf 819750800632234030))) (node (node (node (lf 9597689991) (lf 112163272900684) (lf 9597689991) (lf 9597689991)) (node (lf 1007677) (lf 139650862661696) (lf 1007677) (lf 1007677)) (node (lf 1826911) (lf 1153011673687425032) (lf 1826911) (lf 1826911)) (lf 3162371)) (node (node (lf 1220629) (lf 9297942725255005323292) (lf 1220629) (lf 1220629)) (node (lf 1441187619047702576) (lf 137997836402696) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443613413) (lf 936826793187737614) (lf 16443613413) (lf 16443613413)) (lf 3178821)) (node (node (lf 1400995) (lf 9371810775139363586092) (lf 1400995) (lf 1400995)) (node (lf 1044953874766045320) (lf 85222217793558) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 139654017663150) (lf 891802890870849572) (lf 139654017663150) (lf 139654017663150)) (lf 3408255)) (node (node (lf 1071961176664260750) (lf 9371765743541136310324) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134155184259220) (lf 138001998348358) (lf 134155184259220) (lf 134155184259220)) (node (lf 206716307144808) (lf 118761215098928) (lf 206716307144808) (lf 206716307144808)) (lf 918833290969448500))) (node (node (node (lf 13624270987) (lf 639043) (lf 13624270987) (lf 13624270987)) (node (lf 2056371) (lf 139651399532616) (lf 2056371) (lf 2056371)) (node (lf 1585320401457348688) (lf 118759604944904) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3244301)) (node (node (lf 188435) (lf 105563585773596) (lf 188435) (lf 188435)) (node (lf 1663171) (lf 1130533257969762312) (lf 1663171) (lf 1663171)) (node (lf 8121032777) (lf 101165002178580) (lf 8121032777) (lf 8121032777)) (lf 3211601)) (node (node (lf 3288653861) (lf 136350985551916) (lf 3288653861) (lf 3288653861)) (node (lf 990906280989769868) (lf 891802896575283236) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16712114419) (lf 1044925280483311652) (lf 16712114419) (lf 16712114419)) (lf 918823944650850332)) (node (node (lf 11363464594523139899412) (lf 12080234548) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 9076798002144061472918) (lf 129752774836292) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136904835801273) (lf 936857586492899398) (lf 136904835801273) (lf 136904835801273)) (lf 1144013272338382900)))) (node (node (node (node (lf 1138823) (lf 963875884313002048) (lf 1138823) (lf 1138823)) (node (lf 9002857884217955877012) (lf 9371864823832450269238) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810587) (lf 118761215713360) (lf 1810587) (lf 1810587)) (node (lf 9335178535360133824700) (lf 17181638724) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 112711552966797) (lf 1135030262339436640) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685058221) (lf 1135024762163740750) (lf 12685058221) (lf 12685058221)) (node (lf 843811) (lf 1152999579327774732) (lf 843811) (lf 843811)) (lf 3326245)) (node (node (lf 18790645768) (lf 123155772080156) (lf 18790645768) (lf 18790645768)) (node (lf 963880284776317062) (lf 1130512367516958732) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 68726792429645) (lf 1107986673470193686) (lf 68726792429645) (lf 68726792429645)) (lf 3260771)) (node (node (lf 59926403964941) (lf 7896071250339426730030) (lf 59926403964941) (lf 59926403964941)) (node (lf 1513254010252525640) (lf 129752774836262) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 66528440279127) (lf 135252279214118) (lf 66528440279127) (lf 66528440279127)) (lf 107213927071788))) (node (node (node (lf 9463472261) (lf 109964249645128) (lf 9463472261) (lf 9463472261)) (node (lf 1107989974220161174) (lf 918839882334961728) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6241755165) (lf 1130534364192292972) (lf 6241755165) (lf 6241755165)) (node (lf 141304358969537) (lf 1153051260938453072) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1155209) (lf 6715389547731715719196) (lf 1155209) (lf 1155209)) (node (lf 1040447) (lf 139653010145376) (lf 1040447) (lf 1040447)) (node (lf 8929278100447367282850) (lf 1153049057351761932) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424567)) (node (node (lf 157236471513102) (lf 810742496161595436) (lf 157236471513102) (lf 157236471513102)) (node (lf 128107132035271) (lf 891797947900542990) (lf 128107132035271) (lf 128107132035271)) (node (lf 1135037413527748780) (lf 90163175014436) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3424633)) (node (node (lf 26941189316623) (lf 136351119769646) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 16846094384) (lf 14430134419) (lf 14430134419)) (node (lf 140204310323415) (lf 129754720993328) (lf 140204310323415) (lf 140204310323415)) (lf 1008901984982138926))) (node (node (node (lf 13355835527) (lf 13690830915) (lf 13355835527) (lf 13355835527)) (node (lf 11585104751533025017898) (lf 918844280381472840) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 794719) (lf 118756382916616) (lf 794719) (lf 794719)) (lf 3227907)) (node (node (lf 3557007381) (lf 7896017197248293535772) (lf 3557007381) (lf 3557007381)) (node (lf 141300197744825) (lf 138001058430984) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047274567) (lf 140747018371086) (lf 7047274567) (lf 7047274567)) (lf 3342661)) (node (node (lf 88255274414894044026257412) (lf 9298059827641410191404) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1053954476615417994) (lf 101165472858134) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7852679251) (lf 1098968476816900132) (lf 7852679251) (lf 7852679251)) (lf 100066497421366)) (node (node (lf 4362477613) (lf 7527172400960118521908) (lf 4362477613) (lf 4362477613)) (node (lf 65426781003799) (lf 16846094520) (lf 65426781003799) (lf 65426781003799)) (node (lf 141303956299961) (lf 140751447654448) (lf 141303956299961) (lf 141303956299961)) (lf 963869287243235380))) (node (node (node (lf 24740957888523) (lf 138549404860494) (lf 24740957888523) (lf 24740957888523)) (node (lf 9224227824150015983770) (lf 1117004865827618892) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 193520556818512) (lf 891787497708224520) (lf 193520556818512) (lf 193520556818512)) (lf 3408153)) (node (node (lf 712727) (lf 9298059818845317169180) (lf 712727) (lf 712727)) (node (lf 97926681079912863791333380) (lf 1130537656016338952) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1117020816129425608) (lf 738672804811276310) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3293523)) (node (node (lf 7046832167) (lf 9372080991117006307372) (lf 7046832167) (lf 7046832167)) (node (lf 1062970472298815628) (lf 1062939682415673380) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 16443662517) (lf 8560181053094384680996) (lf 16443662517) (lf 16443662517)) (lf 10940022812)) (node (node (lf 101716973740197) (lf 123157382692916) (lf 101716973740197) (lf 101716973740197)) (node (lf 16711885015) (lf 17180876868) (lf 16711885015) (lf 16711885015)) (node (lf 1040507) (lf 1044949475108126800) (lf 1040507) (lf 1040507)) (lf 878307492667850806)))) (node (node (node (node (lf 1204363) (lf 12885426211) (lf 1204363) (lf 1204363)) (node (lf 65424633159703) (lf 1135007169977630774) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826971) (lf 1062963871671484496) (lf 1826971) (lf 1826971)) (node (lf 141304358953199) (lf 8560226107782356140102) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 5301723147) (lf 16643981379) (lf 5301723147) (lf 5301723147)) (node (lf 16980091053) (lf 16912449614) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 738667307924226060) (lf 1990885) (lf 1990885)) (lf 3309863)) (node (node (lf 1286173) (lf 138548935098396) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 1130531059214909452) (lf 1646665) (lf 1646665)) (node (lf 139104127639757) (lf 1044917583901917206) (lf 139104127639757) (lf 139104127639757)) (lf 3244397)) (node (node (lf 59926403915789) (lf 918829986730311726) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027432137) (lf 135250333057062) (lf 14027432137) (lf 14027432137)) (node (lf 113038991888536552793096246) (lf 118761215098918) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 1116987276527599660))) (node (node (node (lf 11074183301) (lf 13422362691) (lf 11074183301) (lf 11074183301)) (node (lf 136902151184565) (lf 9298077853035035983936) (lf 136902151184565) (lf 136902151184565)) (node (lf 16980386013) (lf 630578717843881992) (lf 16980386013) (lf 16980386013)) (node (lf 141304224555201) (lf 140753462034542) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 114358739894408) (lf 6641611578635998052380) (lf 114358739894408) (lf 114358739894408)) (node (lf 12819292335) (lf 698134917183275016) (lf 12819292335) (lf 12819292335)) (node (lf 7852630117) (lf 738668407435853838) (lf 7852630117) (lf 7852630117)) (lf 3350935)) (node (node (lf 1843393) (lf 9297969755648862617644) (lf 1843393) (lf 1843393)) (node (lf 128106595147913) (lf 1062934733740933134) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826438291535) (lf 936838887815561252) (lf 69826438291535) (lf 69826438291535)) (lf 3375485)) (node (node (lf 61026049810447) (lf 9372080992216517935150) (lf 61026049810447) (lf 61026049810447)) (node (lf 16443400341) (lf 138004547862576) (lf 16443400341) (lf 16443400341)) (node (lf 9372063017957968363734) (lf 108856349327408) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 1116988376039227438))) (node (node (node (lf 73735) (lf 1135019264605519939) (lf 73735) (lf 73735)) (node (lf 1548443) (lf 1135017065582280776) (lf 1548443) (lf 1548443)) (node (lf 8523604047) (lf 74771354484744) (lf 8523604047) (lf 8523604047)) (lf 3350935)) (node (node (lf 10537312403) (lf 7527091322972686172188) (lf 10537312403) (lf 10537312403)) (node (lf 17248559289) (lf 1130512367248523272) (lf 17248559289) (lf 17248559289)) (node (lf 7986798663) (lf 1044953870336065550) (lf 7986798663) (lf 7986798663)) (lf 3293511)) (node (node (lf 810742502000967812) (lf 9298077842039919706156) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535388872717) (lf 1044920335768289302) (lf 44535388872717) (lf 44535388872717)) (node (lf 16309182643) (lf 936849888569327652) (lf 16309182643) (lf 16309182643)) (lf 774708756574732316)) (node (node (lf 12282405043) (lf 7896125296833490157620) (lf 12282405043) (lf 12282405043)) (node (lf 12618104422856248672278) (lf 108862053597252) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303956283625) (lf 140753058463792) (lf 141303956283625) (lf 141303956283625)) (lf 12080930868))) (node (node (node (lf 9887797112474035109892) (lf 1008923970718318659) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 4362575901) (lf 117661435084876) (lf 4362575901) (lf 4362575901)) (node (lf 17248821471) (lf 140746615717896) (lf 17248821471) (lf 17248821471)) (lf 3391773)) (node (node (lf 5838921751) (lf 9150503880653881835548) (lf 5838921751) (lf 5838921751)) (node (lf 47834058006599) (lf 140754333794312) (lf 47834058006599) (lf 47834058006599)) (node (lf 136355080093896) (lf 9076536757075279380502) (lf 136355080093896) (lf 136355080093896)) (lf 3490135)) (node (node (lf 7046733833) (lf 98967723868206) (lf 7046733833) (lf 7046733833)) (node (lf 61028197556239) (lf 16844718118) (lf 61028197556239) (lf 61028197556239)) (node (lf 16712114405) (lf 8781587017975575740452) (lf 16712114405) (lf 16712114405)) (lf 1144003926019784732)) (node (node (lf 103916265447573) (lf 138550545711156) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101272265) (lf 118760544624710) (lf 15101272265) (lf 15101272265)) (node (lf 2056427) (lf 17181638840) (lf 2056427) (lf 2056427)) (lf 1008906378532118582)))) (node (node (node (node (lf 1597587) (lf 1116998271643877440) (lf 1597587) (lf 1597587)) (node (lf 11437512784544503480342) (lf 123157516910646) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2056395) (lf 138004280311912) (lf 2056395) (lf 2056395)) (node (lf 9445881521099734106302) (lf 1071975471858434118) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11745222795) (lf 16913031292) (lf 11745222795) (lf 11745222795)) (node (lf 4362592303) (lf 123159664394326) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 1153011673955860492) (lf 1990887) (lf 1990887)) (lf 3506479)) (node (node (lf 1279072875734867980) (lf 9372080982320913285148) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 57729796874311) (lf 738675560569667598) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104127590573) (lf 8560181045397803286550) (lf 139104127590573) (lf 139104127590573)) (lf 3244399)) (node (node (lf 130303739076749) (lf 963865983540903982) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 16845832240) (lf 1728595) (lf 1728595)) (node (lf 140204444672231) (lf 130856380121126) (lf 140204444672231) (lf 140204444672231)) (lf 1144008874291871788))) (node (node (node (lf 2617368583) (lf 1144024267454660680) (lf 2617368583) (lf 2617368583)) (node (lf 136352328261814) (lf 117660629778496) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810589) (lf 738665108900970504) (lf 1810589) (lf 1810589)) (node (lf 9482770506747171569856) (lf 9076897093423981297774) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 10134659219) (lf 7895990175650529263644) (lf 10134659219) (lf 10134659219)) (node (lf 1581121) (lf 698140414741495816) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 972867688995258382) (lf 6778560549) (lf 6778560549)) (lf 3473729)) (node (node (lf 319523) (lf 100067101294636) (lf 319523) (lf 319523)) (node (lf 1044953874766045382) (lf 85222083657748) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 140203773452463) (lf 1098968476816818212) (lf 140203773452463) (lf 140203773452463)) (lf 3506557)) (node (node (lf 130854635823274) (lf 8264961099116549947444) (lf 130854635823274) (lf 130854635823274)) (node (lf 134155184308434) (lf 17181138992) (lf 134155184308434) (lf 134155184308434)) (node (lf 2039929) (lf 17180426288) (lf 2039929) (lf 2039929)) (lf 878301994975412276))) (node (node (node (lf 109960357789828) (lf 1144026468625399884) (lf 109960357789828) (lf 109960357789828)) (node (lf 1564827) (lf 123158724870216) (lf 1564827) (lf 1564827)) (node (lf 17114603743) (lf 1098953083654111240) (lf 17114603743) (lf 17114603743)) (lf 3514795)) (node (node (lf 12147990677) (lf 100066027552796) (lf 12147990677) (lf 12147990677)) (node (lf 581699) (lf 138003205914632) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 1153052356020912142) (lf 15638257863) (lf 15638257863)) (lf 3359055)) (node (node (lf 8412526040113556504708) (lf 117659287601196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100344827939109294114947084) (lf 137999715450916) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727597867061) (lf 140749837729828) (lf 68727597867061) (lf 68727597867061)) (lf 878300893853155356)) (node (node (lf 16308953267) (lf 9298077846437966217268) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061571270) (lf 14496784452) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641107641) (lf 108863999754308) (lf 136905641107641) (lf 136905641107641)) (lf 1116999922052169780))) (node (node (node (lf 112710479093899) (lf 1135024764781297750) (lf 112710479093899) (lf 112710479093899)) (node (lf 8389107765) (lf 9150593979034708475980) (lf 8389107765) (lf 8389107765)) (node (lf 17248821469) (lf 1153030365385375752) (lf 17248821469) (lf 17248821469)) (lf 3522845)) (node (node (lf 117657878806662) (lf 1008892084881047580) (lf 117657878806662) (lf 117657878806662)) (node (lf 98531217785703672605851654) (lf 85221546704908) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726091) (lf 1107967979624382486) (lf 15906726091) (lf 15906726091)) (lf 3318163)) (node (node (lf 3154485291) (lf 819750794927980590) (lf 3154485291) (lf 3154485291)) (node (lf 100948774286038799349235726) (lf 16844881958) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104664461493) (lf 140751985213476) (lf 139104664461493) (lf 139104664461493)) (lf 878297596391964716)) (node (node (lf 134702591025301) (lf 105565330604086) (lf 134702591025301) (lf 134702591025301)) (node (lf 778333) (lf 1062958374113345606) (lf 778333) (lf 778333)) (node (lf 14020088513050138345532) (lf 118760543928388) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 1116992774085738550))))) (node (node (node (node (node (lf 1204357) (lf 900827140743299136) (lf 1204357) (lf 1204357)) (node (lf 9002857885867424759972) (lf 112162400469046) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810643) (lf 1130538759688732742) (lf 1810643) (lf 1810643)) (node (lf 9445872513900345131196) (lf 1062963868517138500) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 13758734477) (lf 15033720928) (lf 13758734477) (lf 13758734477)) (node (lf 12953559213) (lf 9372081008709192351820) (lf 12953559213) (lf 12953559213)) (node (lf 9445746397716005191888) (lf 140751984984072) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3490079)) (node (node (lf 153933104447496) (lf 8265105201110486532124) (lf 153933104447496) (lf 153933104447496)) (node (lf 127007083520135) (lf 85221546950668) (lf 127007083520135) (lf 127007083520135)) (node (lf 1941613) (lf 140747555078166) (lf 1941613) (lf 1941613)) (lf 3514795)) (node (node (lf 15772016811) (lf 9371765740242601426990) (lf 15772016811) (lf 15772016811)) (node (lf 53331750412361) (lf 14496784422) (lf 53331750412361) (lf 53331750412361)) (node (lf 69827109511283) (lf 134148203610150) (lf 69827109511283) (lf 69827109511283)) (lf 918828892922937388))) (node (node (node (lf 1409392645) (lf 1144021520621748288) (lf 1409392645) (lf 1409392645)) (node (lf 9076653869361651925142) (lf 9372062982216054931510) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389402717) (lf 1130534363923857512) (lf 8389402717) (lf 8389402717)) (node (lf 141304359002337) (lf 140751985573968) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1171593) (lf 1144052854756982908) (lf 1171593) (lf 1171593)) (node (lf 8523341879) (lf 9298276023513268551766) (lf 8523341879) (lf 8523341879)) (node (lf 1925283) (lf 1153030365653811212) (lf 1925283) (lf 1925283)) (lf 3506485)) (node (node (lf 157234323701774) (lf 6715425585324827770924) (lf 157234323701774) (lf 157234323701774)) (node (lf 57729259970569) (lf 101165472792590) (lf 57729259970569) (lf 57729259970569)) (node (lf 1067481769849749676) (lf 1153049058022850582) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3252619)) (node (node (lf 8707709974640019669132) (lf 9298122879135705120814) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1990867) (lf 114359611818032) (lf 1990867) (lf 1990867)) (node (lf 140204310421719) (lf 1108019656671526950) (lf 140204310421719) (lf 140204310421719)) (lf 918841538044854318))) (node (node (node (lf 10134560903) (lf 963882476215304259) (lf 10134560903) (lf 10134560903)) (node (lf 516147) (lf 9298276011418640646208) (lf 516147) (lf 516147)) (node (lf 6510338135) (lf 74770012225544) (lf 6510338135) (lf 6510338135)) (lf 3187075)) (node (node (lf 1946329107) (lf 9371729701549977747484) (lf 1946329107) (lf 1946329107)) (node (lf 175926223028272) (lf 85221278351368) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906676901) (lf 118756785651726) (lf 15906676901) (lf 15906676901)) (lf 3195205)) (node (node (lf 1466531) (lf 7527172396562072010796) (lf 1466531) (lf 1466531)) (node (lf 5302231115) (lf 137998775926806) (lf 5302231115) (lf 5302231115)) (node (lf 139654017630382) (lf 936838887815643172) (lf 139654017630382) (lf 139654017630382)) (lf 3441023)) (node (node (lf 3288719405) (lf 7527136372163099492404) (lf 3288719405) (lf 3288719405)) (node (lf 134155184308372) (lf 114361558589520) (lf 134155184308372) (lf 134155184308372)) (node (lf 136905775554745) (lf 1044949469739221040) (lf 136905775554745) (lf 136905775554745)) (lf 918833285130903604))) (node (node (node (lf 13624500363) (lf 1597518) (lf 13624500363) (lf 13624500363)) (node (lf 1400987) (lf 963882476215320652) (lf 1400987) (lf 1400987)) (node (lf 1585320401457348688) (lf 1044936277747367944) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3162383)) (node (node (lf 5838659603) (lf 9150449837458353291292) (lf 5838659603) (lf 5838659603)) (node (lf 1728707) (lf 1071941932593037320) (lf 1728707) (lf 1728707)) (node (lf 13282196222757368004680) (lf 101165002260500) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3244369)) (node (node (lf 2617548809) (lf 138550008840236) (lf 2617548809) (lf 2617548809)) (node (lf 1062963875027697804) (lf 1130512369127571492) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 136905641320629) (lf 140748494766116) (lf 136905641320629) (lf 136905641320629)) (lf 918841536836894748)) (node (node (lf 11363716799950764785700) (lf 1144013269854961716) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 9076798001593970114710) (lf 138004547862596) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302812229816) (lf 118760544862278) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 1144013269854871604)))) (node (node (node (node (lf 1204359) (lf 963875879145463872) (lf 1204359) (lf 1204359)) (node (lf 9002857885867424645268) (lf 1008906378532208694) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827027) (lf 138003206504528) (lf 1827027) (lf 1827027)) (node (lf 2089087) (lf 140753058463812) (lf 2089087) (lf 2089087))) (node (node (lf 7527046286980775231620) (lf 1144037461594194016) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12685058205) (lf 15033172046) (lf 12685058205) (lf 12685058205)) (node (lf 106994141370981130044981282) (lf 6051207673089068548108) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162407)) (node (node (lf 1286299) (lf 9150593952646429409308) (lf 1286299) (lf 1286299)) (node (lf 1035937878814244998) (lf 936833944040112140) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 68726792429613) (lf 140749837615126) (lf 68726792429613) (lf 68726792429613)) (lf 3309923)) (node (node (lf 26941055082509) (lf 105564793733166) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513262256791076936) (lf 138004547862566) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 66528440148023) (lf 17181376550) (lf 66528440148023) (lf 66528440148023)) (lf 1008900885470511148))) (node (node (node (lf 10000343173) (lf 963880277192015907) (lf 10000343173) (lf 10000343173)) (node (lf 106115288719541) (lf 7896125303430559924288) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369885) (lf 1130538762373087342) (lf 8389369885) (lf 8389369885)) (node (lf 141304358772929) (lf 1071984269159415912) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 14026907785) (lf 7527046286976412385308) (lf 14026907785) (lf 14026907785)) (node (lf 12953575607) (lf 9372063005305799114848) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 1153051256375050252) (lf 1876069) (lf 1876069)) (lf 3359035)) (node (node (lf 1288081174635397134) (lf 7896017206044386557996) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 114912455614601) (lf 1130512367651176462) (lf 114912455614601) (lf 114912455614601)) (node (lf 1957999) (lf 101166075920420) (lf 1957999) (lf 1957999)) (lf 3449251)) (node (node (lf 61026184060967) (lf 138550143057966) (lf 61026184060967) (lf 61026184060967)) (node (lf 16309182611) (lf 127553751547952) (lf 16309182611) (lf 16309182611)) (node (lf 140204310323383) (lf 130854232637488) (lf 140204310323383) (lf 140204310323383)) (lf 11678277678))) (node (node (node (lf 13355901063) (lf 13691805772) (lf 13355901063) (lf 13355901063)) (node (lf 1564861) (lf 112163608428616) (lf 1564861) (lf 1564861)) (node (lf 6376054863) (lf 1098953083654029320) (lf 6376054863) (lf 6376054863)) (lf 3260675)) (node (node (lf 3556941829) (lf 98966515908636) (lf 3556941829) (lf 3556941829)) (node (lf 17248559295) (lf 85221278515208) (lf 17248559295) (lf 17248559295)) (node (lf 7047274535) (lf 972886380693209102) (lf 7047274535) (lf 7047274535)) (lf 3162439)) (node (node (lf 99517413499013) (lf 7896125292435443646508) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679437) (lf 138001058545686) (lf 1679437) (lf 1679437)) (node (lf 7986896979) (lf 140748494602276) (lf 7986896979) (lf 7986896979)) (lf 109964249595939)) (node (node (lf 1466419) (lf 109963242962996) (lf 1466419) (lf 1466419)) (node (lf 65426780905495) (lf 127555698122856) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775456473) (lf 127557845188656) (lf 136905775456473) (lf 136905775456473)) (lf 963869282075697204))) (node (node (node (lf 42333143932939) (lf 138546787237955) (lf 42333143932939) (lf 42333143932939)) (node (lf 1548349) (lf 1135019264605536332) (lf 1548349) (lf 1548349)) (node (lf 193520556802128) (lf 936823494653018120) (lf 193520556802128) (lf 193520556802128)) (lf 3424537)) (node (node (lf 5838659591) (lf 918820091125661724) (lf 5838659591) (lf 5838659591)) (node (lf 11953940559313576148996) (lf 1107970729612066824) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136355080093924) (lf 738672805482364950) (lf 136355080093924) (lf 136355080093924)) (lf 3342675)) (node (node (lf 7046750217) (lf 7527082325669036064814) (lf 7046750217) (lf 7046750217)) (node (lf 61028331806791) (lf 1071946881670430756) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104933028069) (lf 1153030367264423972) (lf 139104933028069) (lf 139104933028069)) (lf 10469531676)) (node (node (lf 101716973740181) (lf 9150593965840568942644) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709622509769) (lf 17181925444) (lf 123709622509769) (lf 123709622509769)) (node (lf 2072827) (lf 1062963873617641552) (lf 2072827) (lf 2072827)) (lf 963870386754863158)))) (node (node (node (node (lf 1335435) (lf 12886237248) (lf 1335435) (lf 1335435)) (node (lf 11437260579116744491030) (lf 1144014369366589494) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1728715) (lf 1130534362313244752) (lf 1728715) (lf 1728715)) (node (lf 141304358887647) (lf 8707800060372300988486) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 5301723143) (lf 16644595832) (lf 5301723143) (lf 5301723143)) (node (lf 16980091037) (lf 17046683726) (lf 16980091037) (lf 16980091037)) (node (lf 1876163) (lf 828752500785184780) (lf 1876163) (lf 1876163)) (lf 3326247)) (node (node (lf 1279055281468375052) (lf 139648446742556) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 44535120453701) (lf 1062934733606715404) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104127639725) (lf 140747555242006) (lf 139104127639725) (lf 139104127639725)) (lf 3309933)) (node (node (lf 95119232770189) (lf 8265060175009817395246) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206733) (lf 17181138982) (lf 15101206733) (lf 15101206733)) (node (lf 140204444672243) (lf 1062963868517138470) (lf 140204444672243) (lf 140204444672243)) (lf 1135001675037114412))) (node (node (node (lf 1105927) (lf 13423370312) (lf 1105927) (lf 1105927)) (node (lf 105565532897460) (lf 9371864829330008408128) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101304989) (lf 666607514191822856) (lf 15101304989) (lf 15101304989)) (node (lf 141303956119745) (lf 140753998905462) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 1204243) (lf 6715398554930970476572) (lf 1204243) (lf 1204243)) (node (lf 17114325175) (lf 698136016694919176) (lf 17114325175) (lf 17114325175)) (node (lf 7315693637) (lf 828752500919402510) (lf 7315693637) (lf 7315693637)) (lf 3375425)) (node (node (lf 15033958556) (lf 7527091331768779194412) (lf 15033958556) (lf 15033958556)) (node (lf 128107668971721) (lf 1071941932995690510) (lf 128107668971721) (lf 128107668971721)) (node (lf 69826438094895) (lf 118758261964836) (lf 69826438094895) (lf 69826438094895)) (lf 3391869)) (node (node (lf 61026049777679) (lf 7527091336166825705524) (lf 61026049777679) (lf 61026049777679)) (node (lf 16443482329) (lf 130852286480432) (lf 16443482329) (lf 16443482329)) (node (lf 9372063017957968363702) (lf 114354578554928) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 1135002774548742190))) (node (node (node (lf 598025) (lf 1135019269370642508) (lf 598025) (lf 598025)) (node (lf 2056381) (lf 117661166649416) (lf 2056381) (lf 2056381)) (node (lf 778319) (lf 891787497708060680) (lf 778319) (lf 778319)) (lf 3416479)) (node (node (lf 12147925139) (lf 819740899323330588) (lf 12147925139) (lf 12147925139)) (node (lf 1153027620231151800) (lf 936833943771676680) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6912794663) (lf 1071975468100337678) (lf 6912794663) (lf 6912794663)) (lf 3342663)) (node (node (lf 1026919682631049378) (lf 9371864818334892130348) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 59928820162573) (lf 1062934734277804054) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224480056519836713138) (lf 1044936279626416164) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 878296495806578716)) (node (node (lf 12148170899) (lf 8265060178308352278580) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248573974) (lf 138001997414468) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141303956283577) (lf 140753461166128) (lf 141303956283577) (lf 141303956283577)) (lf 12080144436))) (node (node (node (lf 9887797121270128132100) (lf 14362632278) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8389140541) (lf 9150548943038434689100) (lf 8389140541) (lf 8389140541)) (node (lf 141302345474265) (lf 7674737322161552801800) (lf 141302345474265) (lf 141302345474265)) (lf 3440925)) (node (node (lf 118209782145171) (lf 9298077833243826683932) (lf 118209782145171) (lf 118209782145171)) (node (lf 56630687948871) (lf 698136016963354636) (lf 56630687948871) (lf 56630687948871)) (node (lf 136355080077512) (lf 1153011674626949142) (lf 136355080077512) (lf 136355080077512)) (lf 3359067)) (node (node (lf 7046832137) (lf 9297969756748374245422) (lf 7046832137) (lf 7046832137)) (node (lf 52232104501263) (lf 12349300774) (lf 52232104501263) (lf 52232104501263)) (node (lf 136905641205941) (lf 9002947946860493013028) (lf 136905641205941) (lf 136905641205941)) (lf 1144000075715338268)) (node (node (lf 134702859493557) (lf 139650057355316) (lf 134702859493557) (lf 134702859493557)) (node (lf 16711950553) (lf 138003206422598) (lf 16711950553) (lf 16711950553)) (node (lf 2072701) (lf 140753059119208) (lf 2072701) (lf 2072701)) (lf 12215148598)))) (node (node (node (node (lf 7158066364012550996100) (lf 1135012670153392192) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015777091735) (lf 9371954895824997842998) (lf 105015777091735) (lf 105015777091735)) (node (lf 1663131) (lf 138004682965102) (lf 1663131) (lf 1663131)) (node (lf 9445881521099733975230) (lf 140751985492038) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11745222791) (lf 17046986878) (lf 11745222791) (lf 11745222791)) (node (lf 532543) (lf 9371954913417183887446) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 76969035481100) (lf 1892547) (lf 1892547)) (lf 3277107)) (node (node (lf 10478164998020038557708) (lf 7527055302971760164908) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 44535120453641) (lf 85221680922638) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307497500845) (lf 1153030366324899862) (lf 130307497500845) (lf 130307497500845)) (lf 3285391)) (node (node (lf 846771849111306380) (lf 11677581358) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7718232147) (lf 10402431024) (lf 7718232147) (lf 7718232147)) (node (lf 140204444672215) (lf 134154915053606) (lf 140204444672215) (lf 140204444672215)) (lf 1144021519279570988))) (node (node (node (lf 4764852231) (lf 1144024269602144328) (lf 4764852231) (lf 4764852231)) (node (lf 136352328261812) (lf 123158187999296) (lf 136352328261812) (lf 136352328261812)) (node (lf 16980353229) (lf 828752500516749320) (lf 16980353229) (lf 16980353229)) (lf 1157564759124213952)) (node (node (lf 12013707411) (lf 8264925057125391384604) (lf 12013707411) (lf 12013707411)) (node (lf 1441187619047702576) (lf 1130485978969063432) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906709733) (lf 8560027918612425900046) (lf 15906709733) (lf 15906709733)) (lf 3506497)) (node (node (lf 352291) (lf 7527136367765052981292) (lf 352291) (lf 352291)) (node (lf 972891882211819656) (lf 101165472841748) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 139654017663206) (lf 140748494520356) (lf 139654017663206) (lf 139654017663206)) (lf 3539325)) (node (node (lf 130853629149326) (lf 100067638165556) (lf 130853629149326) (lf 130853629149326)) (node (lf 120960776290452) (lf 17181925424) (lf 120960776290452) (lf 120960776290452)) (node (lf 66528440393833) (lf 936857579513495600) (lf 66528440393833) (lf 66528440393833)) (lf 864790095440904244))) (node (node (node (lf 1006739467) (lf 117653516173379) (lf 1006739467) (lf 1006739467)) (node (lf 2056383) (lf 9371954905720602493000) (lf 2056383) (lf 2056383)) (node (lf 17114587351) (lf 140746615554056) (lf 17114587351) (lf 17114587351)) (lf 3547567)) (node (node (lf 12147925125) (lf 9297978754052024352796) (lf 12147925125) (lf 12147925125)) (node (lf 614467) (lf 1044920334828765192) (lf 614467) (lf 614467)) (node (lf 16577847527) (lf 972859992816402452) (lf 16577847527) (lf 16577847527)) (lf 3408207)) (node (node (lf 3691372583) (lf 9150548925446248644652) (lf 3691372583) (lf 3691372583)) (node (lf 130306155323595) (lf 90170355744804) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727329300533) (lf 891802890871013412) (lf 68727329300533) (lf 68727329300533)) (lf 819744752848519196)) (node (node (lf 16308920467) (lf 9371864822732938641460) (lf 16308920467) (lf 16308920467)) (node (lf 8191327264458147414166) (lf 16846094404) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956185305) (lf 114361557975108) (lf 141303956185305) (lf 141303956185305)) (lf 1135006073083625524))) (node (node (node (lf 11610988677) (lf 1135024762163740739) (lf 11610988677) (lf 11610988677)) (node (lf 4094009373) (lf 9371954907919625748556) (lf 4094009373) (lf 4094009373)) (node (lf 141302345441489) (lf 972891877848776712) (lf 141302345441489) (lf 141302345441489)) (lf 3359007)) (node (node (lf 117659959222418) (lf 10469621788) (lf 117659959222418) (lf 117659959222418)) (node (lf 98531217821732469624815622) (lf 137998104838156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726059) (lf 140747554996246) (lf 15906726059) (lf 15906726059)) (lf 3375457)) (node (node (lf 11745468587) (lf 7896026214343152943150) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644900102929465358) (lf 108862053597222) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980549813) (lf 1153049058962374692) (lf 16980549813) (lf 16980549813)) (lf 810742501865848876)) (node (node (lf 103915996881045) (lf 109963377180726) (lf 103915996881045) (lf 103915996881045)) (node (lf 761939) (lf 1130533262130511942) (lf 761939) (lf 761939)) (node (lf 114852565098911132447113276) (lf 1044943972181000260) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 1135007172595253302))))))
set_option maxRecDepth 524288 in
private def p24965 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17bc75d4d7988ae3b3a6bbc5f11d7d030e08880c28aaf17cc2ab461b8be2186a30fc5f10c3d18862f88620869b0b941a64125821e04920aec14302b9056e0a1815a82af050c0ab415982860562282c5f50a0918262f786088c0f17bc30346058bde1812188c2e3062107860a381e082ab050c0aa460d8bde18322a3c2830a8d35ce15b8ed29ae310fc7344d69807e010c6594d4784c2096c112448b874a0f720d4c48b0a71068e0d18253035134d62708e9485df351c1778d349aab0ad472b42ef82da0bba34bc6b50d2d338e26f8ce299e3117c7574ce38c2a16d265dc04d0625326e34b848f0d6a1c421d9c3b3084131062258eb285df35cc78b82ee8ccf1cc4333471d8e4e1c72363c193096e0d6478f42ef85de0c542518d728d5f00bc02e46958e861abc12642ef85de1a540248c408d2b0bbc6b98d691aaa31047868d711a6a011465d8d47035a00dc0238cf109ae04f40568c9b0172338c6bb86c702c6084411e82d51af102e605c80270d29310678c8c409def12fc78a4ee589a60de417e42ef9e3231046b982ef061f0b8c26e8335061d35d677b809a878f169411442ef9ae63c5c17743c38786101c1e34d61850e067a257c5a507c50bbe6b48f19188235cc7838ef919e234d402e8d610042135c021813d0616029c1088d47197606b40b1869705de1ad425786d709e63b9426c8d749df33be4783c33b1ae13be602e8021005e00b46718c9b0172029c6a38cbb1a6a1a5626b8043027a0b740d68ef90ca6194435a86fd0dae1a5417f80f502c51b1e16e86910e661b1c78380291ac13ca617e8f27813619a43694f25882e10441ee4f2384c206ea790c253037535de1dd8d7684430f6c110800e83df07d40f7826c9e3f13e42894f1d893e128400f42ef85ba1a4439986c705dd165e2cb84ac9e37180431d4d779aee12ec6b04f199a6a05ac6a34f179e1a355278ac4fb0a4d3c4e0d785389e2313ec2a14f0f85b600941774f0d8bc235e2785c6750d013c260c3826c9e0f0bbc6b04f0589b2150a781c41106c535d61bc8d7487cb0b6c25d82ee87c70f8c20783e49e030e941f04eff89aa0f3c17f422b808e0172114c22904b208aa77ec4c10bb213ca77dc4c10bb613ca77cc03b00be000277bc6930cd31c9c334430b800e000c07d420f800603f2105c2e306150406026830e81ff083c128820a801f040400780fe9d8f1684756452d828600cc0aa4529853e113476344938a5a124c2944ef582fa06e2779c2b5044502f605e80fc94cf03b45334ef18be217bc31e4e9185623a42777c74b0d67093436186b29ddb08643a386ad8e5e1ab2775c3a70aad3ba607083c09dcf05140c0801e9dcb135c17ec2dd05f93b8e16e804305fd3b8636786e29dbf05fc0dd4553895a17cc2a984208e6f136427746578e6e195c76ec70108d11cee13a82c28e5b1cec2e086598cb21cb2176c2db05d91b3e39886ce9db7103420f83648bf317ac2fc4ed985b612cc19182ec9daf15fc304435b868e10941ad4ec79d8e11a276ac43906c93b4e2f8845f0b62187a768c2a501d604aa767c2a9013204b2752c29d1d493b362bd856909593b2e14085110bf93b262358ec7858a3b1638287070d7d182e2f882b308ba18bc30f84df051610d430584fb1d713b0622e8ec09d8717bc21d85710c193b062f8862f1d7f0acc3104ebd87aa1bcc3414ebb887e182a75cc5ef0c12182c2a884c50959192e0a18031099207ec0ad46498002192c3244eb78a020d3275ac5f10b2e187c20785569d6711ac3098eb18e821bfa337c72f0cdd3abe15c86229d5b0adc30e4eab898213ba754c1dd04d93a9e0ea82249d4b09dc16246238be2188a751c3a508413a860bf819e8e371cc438d4b3796722cdc21046cb8dfa1b2a346c4dd1d2902fe05f826c8cab19543464069822601a2186c2e306193a56171830e8cff3a5433f4e9f8a5e07021bec37d1d3b196c3424e9b89f614fa74ccd0705aa340274bc0bd01f53a563a186fe9d27036c06a801e9d2305fc0e04e8f88720efa189c2e306253a3673e846a9d1710cc1c983649d130e941e24e878d92199639386649d0b29ec3138a828dbb1d0c36e47158e4e1c52741c43306c93a062f7860a9cff1ccc36346f18e861bc2370c6750e01196e32d86e09cfb393c38046f58e0e1bd2379c6590de539ee21f836a9cf30a1c735461d8be2187273bc55d04fa17ea27bc4fb0a4913d60bf81bc894713d424884f6893b1274251853e9ceb1244249853e9ce70b2439e4e7180d6141c7354e6784f6399a737c22d04c20712736c145028e09b2735c17f03491a3e34787310d8939a62f782950a4218322a3c5eb0a8d399e2f5842f0aba17ea360c29b0d81399638582c29cc71ae433ac7390ce90b0638582c09cc30a340cf4e5f8d721a8e39c86a29cbb0b9417384209cb707b472a4e59818a15641e04e5783aa39560bf828d04d9394e217811a8e17393c35c46618cc21bc41ea46c183a208622a3c42f0bf515162a2849b0a8d197e32f86c08c8f191c385848e8d371c8c34d4e51874a0f02727c7390e6d393635b8e4b8e8619fa724c7490d0f1c1c34347418e861d02723c06b0349391612882248cf70a340d0465d8e821d0c35b42c98cba19ea163c2c904820b1a721c42904ea046a720c44d053e04aa71fc34906c511be5408385152511b623783fd08d9) (q (ReplayFast.packedGroup 6 0x131c0ac4eef818a3d4a74fc5ed0b16074477786108e5b1cb42a3469d81223a7a0dcc69d03713de626381568d3b1a1c34e4f7782ae3dd626484c70c191b6e22586da9ee70a5c740424b88561be20f3c24b0316079a1aec34706b93dc63188f6f8ae61822328c6510ddd3d6e2288f5a9edb0a843084f6b8dea0f5203cc07f00f13da60bf82b9038101e603c801e9ecf07541044f658ae23d8a160c2c10bf53cee22c8f3a9ec70a5431884350c113d8635686829ebf1d043094d8582ce36127aec09f03753d6e2c48610825f115c04c812e9eb3131c0ad4f57850610bc28385fc9eab0e941ef4f538ab208227a8c0c501fd3d3e35a84649d3b3a741bf4f4d9c9204b27a5c4e304153d2629b86129e8f033408d4f459c9e1b0a281c1a500ce140c1a64f43818a0efa7a0c51112290ec61d884209e7f0bd41eb4f3d8b26184279dc2a70db7162c30846798db619e237ac6f50e913ce626481569e6f0d342104f358cea19b2799c19f0306148a798c03502a93cbe0718585044d3cb626181569e57130c793c03102b13c6622e861e9e2f013469a4f0d80660562775c0351dd53c1e01a84c90406056a734c0631cd13bfe35c82c29df307ec0ad4eeb89863b960fc815a9daf13042ea84ec9d0f013c346450586921412737c1d5044d35162f283370945350e26e85e5066213ca01ec37100790c061e483009a7713240ad4d3983aa0ad41134d3389223a52698c03100b933ce1468e6a99c3021c1b34cbf89b213c265ec4c302b11ce61b887388e1f096c0d2430f80920c3a1b6c03102a90d9e1b3840906d90ee630a870e87670ee41d94cb98ac612b265ac6ff08d132ce15782d6891300a41aa84888e8711a4391c6b10e0112261c686e50dc639fc36784888e3f00fc75b81b11e4d1c460ea82048daf07747594093830e12b2021c0431966024c65a8cbd06761b5a382c4df0e211b5e0b68cbe8087024c18a82ef0e460dc401f80431a6e0cec69c84cd05fa1b4c37380ad19720e32021c723007e024c18a82ef00861b5c34b84d70e3e06b40b180eb0e4600fc049831505de010c36b869709ae1c7c0d683710da619a404d805f0e0a1d0a38fc72305de024c18a871f19de350c05680430da204f401f82dd192a017c0148c9381ca192238fc0430da204f401f82dd008e02b464a805f017a03f467080b70e3d1c8e049831505de33cc699833500921c8c69c80ad1a6232e4649838d0e1a03ca679c09319e6351419d8d6a85d339fc1744667896e017c014819300ee3a1c176403d835a00f43334cf386660cd46bd816d1a91199e02f83550136199c371838c89cf03cc73f87130966139a676c463026d1c16382816299331364647c4bf09dd294615b826c905f12c4273472f808e02f2394c431077d1c9e21983628e470dcc18984e11a750c4606b80c281e700a439340938e46024c65b87291979024e188822b05de1cbc0498ced015a324c02f803f06e20b7407280ed105e0bec3688649005234c2049c72f05de0dc4115831100861b4436b8697191e02b452884d7027a00fc16e80f301ea058c0d68093192a19240148d42991f010c3698669007e0dc467781ad0136017c3a1c0ad191d1cbe3918e6f1aa635bc2f084a28e470c441158cf301da295a188c72306220bbc3a187290e4632da394c5e509451c8e188822b05de39dc391872f015a33dc01d8729062e0dc476b85e507f604d411e82111932350c02f8d310e0f135c0d687069daf0bbc73b8ed68c9b193404d47239cee1c8c177431186220bba76cc4db0ba213ca679cced19e605b46774ed79aa60c5c6a84ed3933a03d44be4ecf83b6030a765cd571a5e05b46a0464d8cd21932760c3bf1d7f105c1b2470d8dce1b22188c70d00920c446b183231af539de024830c9cdf01241884b67869601a25b2cb6516ce1082722c2b51cdd35d6130822c89130bb424482fc9adb12fc2784d65818e1922115c22b000e011c07e4d459ada34cc0b68d449973324c1aa8d308e471c8c65c4d5f8d6e0b0a65ccd6d0646357a3a1ccbf064632e239cc4cd05fa3b841c74733826a0fea398ce4505ad1cbe24185df07f51ca639483fb0bbe35ba394c4831add1c9e1aa8ed88e470c7418b8d648e3f009c3244711893a16d2387c49d19c51c366b583171ac51c1e6ba81628e0b0844007431189ba0c4237ec2b703851bee16e8efe8df317ac765460b8bde3b5a2ffc60b1d810d6e1c2835a829b17ac2ff413b82760532174c2db05d10bae16d82ea85e30b6c1784163827a058a17fc2dd05fd18462f686108d8717ac73b45fb8bd617ea17dc2dd05f50c0616e83008bfb17ac2fe46138bda184a344c6c30d1119f6361867c8d6b1c1c38246718e0e19c2329c6b50ca51a7e37e869e8ca31bf432846d58dfa1b5236dc7230db51a6639186988d4b1cbc35246b18e721ac2126c73904991b6639c86d88dd71d0c37546a98e861aa2327c71f0c9d074e38f81d28def1c7c39446e78e4e1b9a331c7330cc519163988644891f1c4424746ef8e1e123a376c70d091d100e37d84028dd71bdc20146b18df2100a1d1c6ef07451a7e37683a28c9f1bac1d1424d8d6209320e9c69f03a5000632780008c9b193400046458c8a0002328c6510001194e32980008087135c021837105f93aee270820a9d6f00fc772410185c60402759c5f31dd539a61728eb69caf) (ReplayFast.packedGroup 6 0x2e445bf871f163d3f3658387a902d62e445bf8379163d0cb619684f09f97008425f83151f963f2426e84f09f97008418a84bf1a8a13c426e8bc306362f020abcfcd02ae3f2c1ca813b02d63eec2518f2d046a2dda7e6c157021e0e5c09b4157881a3f3420d81571f9f0cdc1de41579f9a008425f85270926103424d841b09da055c1de4fcd804212fc293849b1f9604ec0b584ef0bb62dda7e5c021027612fc206841b1f762b2c7d68eeb07893f265fa831b17b9055e12a840d02ad3f1677c813b1f6f3f1456f430b9df204ec1858fb71f893f0e26c853e9f6f008427d84d91f6d0c2e77c802115be2b6c26c830b1f83177c5794faf82e62b0277cc13b02ee3be238fc05f06f21c7a77ccef902753c7601f8f289dfb007c01a83be85ff00e417f4ef982da2b0a373c0b3067904ee09d8baf0dce3be456346e78dce04ec5d7803116793be60b78b72982b126c2934bab829e067a373c11102262eac00f84970dce04ec5d780b3158e103420d8175182a2e6c5af8ef9078930560ba8b9b1dca2d7a5d5c13b175e050c59ecb5f02d22dca373c02104ce044412a81130dce007c0a18499094e067c4744b3789060b5409b46e7974e04ec5d78b01083e10341718b9f06ca2e8c191835510560d0407986c90dce0d5419180a7071a0dc459141579dfa055a474c41f081a1df61b285268d1704440898f1c82772eac5cf8b010042099c12e877d174e3b6c1aa868b06622e8c09d84d911d22edc5b981bd16460dbc0db8994827712fc09d84ee8d171a2c010877d097e02d427888e984ce097408984d9105306f4050477d9a8a2e6a345cbab067604ec251430b897e0cdc27641578bbe1822010c4b900422e7a09dc5df1779008625c8b0117661df412a8267034a107c20684b706b20dac09d819516be2eac01a840d083600840ab84c9078900860188ac7006a0954131815300420c9c18d8baf174613746a18b370411008601a8b3d00622b1c16d8021021e0bb4362830b105223a402a806d1f850c2e01a8b3d00622b1c088810f02062d245cd830b01fa08bc1f781368277103420f836b09722c045d983590efa095413381a5027600d43458b9a966f0c5477e8baa8d172dbc59e81fb1f8224aa09dc40d083e0dac25c8b0117660d6425b877d04aa099c0d28b5f02762b1c0b38b7282772d7c08788af004200bc59e80cd02763ebc34544b989721df459b8ae300622db40b28b8c95f702cc60a44b98efa12e457d841b081a2c4e01783be95f72cdc25c8ada8e33017c03b4717883e103458944b984aa099c0d2877d09722cdc57d8193083e103438b871916270da456b835712a11c6659b825504ce06943be84b90e2e2bec0c980210e3212dc1ac80ab156e017c03b86650d920bc238cc25504ce06943be84b9166e2b3c38bcafb0e2e1c640b9805b16262f8238bc40d083e0dac0c98716962700bc5b784d91df92bee55a8031005e2bec0b98b1309b22dbc7e3833b1df93f1e206841b077d2cde59b81771f8b05ac5c44fc3818e19127e0c10f019a22ba7dfc0cd167d2dbe206841b07892cde0298fbb0efa095413381a5081a106c01a84c3161e3eb41e24b0f82d62dda333c3590ccd12e6133825d037a12e238bc35912a11b2e38b86cb05d91c66567803116c519562268f92897312e459b8fba89732cdc25c851395f6059457e44b9881a107c3be836b04aa099c0d28b3716de2c3c25c8b6306b2247c0d78b5a8973059425c835916f512e60b284b9005e13e4010810f115e144c38c86550276033459d4b6f96de05945c84b37881a107c1b5877d0062095413381a5166e2ad47dec16b15f92cde08981931f7a0d6459b891e9f7b2b3c7d9c16b16f53ebe36582f0966f02845834b0f961e3ebc58b4b0f831e064c5b64b07960e06c40d68b90960f107c20a840d08362c7c0d78b368f17044c050477d84aa099c0d2841f081a1df45d98b010f160dac5af81950f0e0d645cf478b84aa099c0d2811102261e2a3becfb304aa099c0d2811102261df40c8819315f61e2e0ac8143092e007a3bec25504ce06947d9840d083e0dac3be878701561e2a3c6c29f05851e1e08881130f0e1e2400f478b8f160d5c1a98b068f172c3c1ac8bd88efb099c088825d022606ec3be878d003e1e2c7de87868f1b1e343c48fbd81322ca41ac8af69f773eec0b2817115853eee5ad816b15813ee67dc817302da2d6a7dccb6902ca2e227dbc26704ba150c7dac0ab03753ece0888113162e3ecc00f814316da063c12a8267034a1e427d9c25504ce06945c68fb302ca2db27d9c49702b13ec60c887928efb0444089877d0ef6007a7d7c19115f504a607681288c1710ec148860a9f5b07ec0ab467980e204721aec385084a01c408e867906b93eae26283bc9f53109c73285fc9f4f1ab435d4fa58bea14042104fa388523d1a7d0c18503813e7e172836286bb10941ae4f9d8ad615f42564f9b88961b6c75884688db70a9c36d4f998dc211a27cbc6e108d53e5633f846c8117022c0924f93825a385633f84689c0b3814640831b1c293e4621e86310ae23e327c7c4fd06993e3614b86089cd339a42104f7388863dca7c5c4c902b93e2615c8f878b3e070e22f861e837f070c12d81be8df3109474686f89f0b0ae43104f83899205627c0c4270d853dfe1458e809efb0ab422c86129ef709e40a581ea9ea7))) (q (q (ReplayFast.packedGroup 6 0x1c6c1318bce8e37098c5cd816d16ed192e0db83791da5098e206841b04c604ec0238b45169205b40b28b5503522d0a26ac4d517f1176e1bc8f1c86030cec1ee426384c600b6001802d0045098e32580b301c6105412e8263083604ec02280490e3612fc18085db0676179476c822d07ce1ccc11e45db81c6105420d83df170e05940214301860212fc02480450bb6016476c413b816602b409d45db882a038c20d83e704ba099c0dd8ba716462e8c5b98bb71776176c0db83cf13391c6e7dc8b3d175d192e263864b02b51c5e26f85428c9707e43258b6e8d1b107c2068365004601140248ba716462c045cf8ba306e21c5a1b4c0b106d500865d98b8d0e36008457d432d8162008a010c32d0702103420f836300422c5c346836915c51b8e0878b368d1b099c12a810f022600b40d0808e86d30cb45b6816717190cb60108b17171a2ecc19680a30e350cb60108b17022600cc08883691766050c00f82e317fa2e34133825d166a06ec196436986d22d5c39c8bb286d31a345fe8369171a038c3718b350e0e2eca39ccb8d008e1c6e0b58ae28e0f099c12e809106e206b402881bb00b22642346cb8d00921a321b4c3690e360124383471b80422c5c01981430222044c00f82e30e0f2f9418b8bfc8dc700840528b1680432e34010868d95c605ac5d943698dc62b8a010c021166a01ac346402180d61c1c571836906e22ff4024802086d32e340488381083e1034035836904ce0954087825d034a2ecc0dd81ad1176265403889208e2f0d5418b805914991c1e048838100d61b9602980b48dc70c945f2469188b204b2346c04500411a2e38682ec8cd310bc14185fc8cc72ef40b58b968c93393416145db86e60dc46004513885e17f21edc31d0e71041e0838b7302ee2e22083c16b02de2eba04dc4591e7639247684073958e01cc55b825504ce026c0d280ab156a2b8c0c987168137026c0118073156e013402584bf15862b1c133825d15960c0457381bd035e041c1bbc4db0ba213ba180c011002613642ed409b9586026c5634107957a2b0c569841504ba098c20d8aef045a0f9c1e7821512fd01ce5638ac300e6026e0b68ade80e701cc5698acb013612fc6a18ada81372b1c0118267000609540d28cbd1f7501ce56d82f305ba2ad402f8091158e008c01b8267021e097456181bb00a204f426b81ad01c602d41c0848101360ddc1bc8ae70a8a0c04007821102c61a4473f810705ea01cc55d83bb159e2bac01483e480e7198c0138649018e01cc03a81890326063c1a78ae31582131c78a4107917a268c21484670e0619bc08380271ac90c060878481026e105412e83db0c3e0b54565409b835a135c383809b042219a400786d306010e362cf83dc8617121430442ff894a125c1ca8526804704ec059802285d70c741918bd4844313ec782413b8276088417582ff062a3ee420f8415081a106c346838c85ff04ec17f826704420954175819f0046107c20a840d08360d947dc830b066a0e361c68b7e86173ee420f8415081a106c346830b071b05945b242ff85d6144c09d422185d604ec289825d04ce0bfc0dd841f071a0954175819f0442008c09d840d0dc60d9434583550dca1c6c0c7805b128d1c6e5ad8d69163a135c1b8805f035a3ca2372c1110226007c3c38841031e0dc458e46e3862e1a2e5b18b2916f6063c1b881ad1241135618b8be0871b129412a826705d6067c010849711d10bae11080230276008420f8267022209742068113028600c41b2868b003e0bac17f81bb071a13547888b0689ab1e9c3d4835506e22ca21c6cafd15ee0cb61b881ad0f510bfe053802285d70b8c011813b16162f541aa80a705c62dfc133825d03762cb40d687a684432e0c011813b081a106c0b6816518220bbc5e381a99dd6192c1e24157814e06ea011c15700462b5c09d816b1705008e0d480231f7a04ea011c1a9004604ec1aa8fb28353008c55a8355159d008e010813b1df2055c1968fb7083e10340118ab504422b041b28acf035213640a1884f0bb62b2a0d4cad3062e00a40898ae706de134c38f838d156e1b9437180a11cfe1c6c0d581a905d90886133815704ba044c11088290169088612a82670292067c09d80211df2055c1108fb680470cb4011831f064a2f52011c13b1f7a04ec0118fba84433b6c77b402382760cb4011816b16fd008e011813b04421b4473f816b05d62dea110c13b1df23edc5878eeb02d6044459d8103168a2e1c11080fd172a0f2426a82fe871b0dbc1c6477d8ac6155a196cfc509ba0b8c088840d0836044c3be8143003e00d41968331077d1df60108fc50f1613ec0ab84bf083e099c12a840d033e1df23c5c78b1586055c09d826704ba06f457381af15ae2ad420f840d06ca2b3c1aa89988bb712fc131841b09f6326425685db0ba2155a3c5c0211f8a12fc09d816b16ee350c5c3432d9ada0082185cb8316f62d6c1aa818f128d055e09d8ef91f6e0c2c09d802104ce095412e84bf02ae067c58f8ab515ce2e441968ad3037a2bcc3c5831509da177c56d478b8e3e1e2c55b4b918d1600d47e383371f82128a58fc021097e0c2c09d80ab1f962e4419b8b1f09e12e467e5813b01560c2c5c88b1f89ba05ac58f4b91827602ac133830b04ba0704089811104aa055c0cf8143004212fc206841b065a3f3477e4b1f95fa) (ReplayFast.packedGroup 6 0x2baa017c02f01c12c061528b009ce323a473885fc9f7b19d408d4f618cee1a940f2421981ea114c10c8f6102553eee0a58d5c9f731cf41648aea9f6f15d4256414d885e0a0c0a688e89a7706940d080331a753ece0b9817118cd3ebe17383bc9cd339a435b4b1f8a762c7a746c2911d1a18327d6c209006a081a7d4ce4917753e3622c82ad02553d46148857f08761832348c2ad0d213d3621c836b082e0f127a4c2c31c9a2eea5b3c51114f501f60c2807d16cd3d1e2ac8f509e7b130c26080fe9e7714bc04881be9e5f0fac1d28e8e9e5313142924f1d81b2054e0a980fe8e971d2c3094ef38c2a0892025cef3009606fa78ac45f0c453c467be82ad08b23d320bac17518a53c361028ebd02b13c2673a815897832f045dd4f05898e14922bbc1d50aee2bca77ec5f51e113be61d283eb182310e41de4213893614920bdc741182217b41528e4b0e821a4410980910d2a05ec0e04ef788723612109c2a708b22b2c109812a9d4710e47514b878ae6189457146f588820a3c5c343d18dea0f42162c27305893bbe3418edb8cde042274ec579087a3a7276ccebd1e1a08125cdc459055a392c3a08b9a9d7b081426482089d3b03746c24e8d840e131c5b14e7f8e921a1c4d14e698e822b2a72dc2a1058936161f68e509adb168411345f98e1617e26b4c70b0a8d359615182ab143d053633e814c9a97106420583be97bb13645ee4d439cc60b0a526c453149934b679a810c987b30f46a58d8518b530f661e816f02ea34b262fc5ef051a2ca40d0840d03f61832623cc5f1b12059c6a74be5851a07b45f24c3d987a05a46234cf1893e129429f457d851a15f428e8606988305dc0b58d8a982314bc7be4c0d96861a0a5b2c2831ca5159e1d585990ace2d925cfc2ad08b22e7c7be4c0189f62ca25fec31918ed2f0e1568bc297f3314462f816d19112fd60ea822297e30c147aa4bc780d62f1a5cac283085e2e520a6c73f02992f960cc826c97c31cdc2778bdd89b6188a57dc43d15f52f56277873709b618725e7c453055a2b0c07a8b9e979714dc54741f183e209b25e3c2c911d12f0e0bf81bb09ea02442978691178339247be4b5785722d5a5dec0eb04312c8e21e8b22977711647684bb788560d5c2fe4bb385360b0a5a2c0c516892ebe13b85fa974f16c43114b578a7a14ec5ab4ba388aa3d223a5cb0b0e952e7e724812a97372b2c797812a972f051c5ad469d9efa1a743484b958bfa39cc4744b918bea060c1364b55811a2d525c6c1cf0d292e2608881d71ca92e0e21782831706046a5c3c0d901152e0e73985468247048c0468e6896ff15642e04b7b88720d8a5bbc29f0c92268a5b9c28d04c207c40cf4b6f9c9635e45474b6d81e204225b4c26104a6099c0494a1981da28625b2c1d90aad2d8e1038209006a0562443c887111612b25afc59f19e12d6e0eb801e96af0a3472a8e6d03b212b257ec43915fa0ef20dccd79055206e25aac44102492d2605c820c968b15641064b438cde042a58ec5af1639024e736809304d92cfe14e829b130116e624a84910b712ca61468b28967b19247684b3b9c9a0afa59bc345067a01241894b3582fe0a340398e5b033d2cb60a781a296530684593c1ed04d92c8e06e8124963f14f425641a783da069a58ec5a909592c5e1d383bc961f0fe41e14b0b8cbe0b0a583c547018a15641e14b058a761412580c0f508a604aa57ec41706c52bee14680dd011a049257bc15900620d12579c2250b47166c2d184ac89130c5c2444aef8bda31021aec2771f510bae13f835c83cf09e40f3426385d6098a094c45302512bae13d8f468d3f0b8434f464f85c2193a1d1c2e10745074e0a081d28cf309fc33c4acb88b22b2a561c2a7158523a614188e895cf13247d643e580560f9237dc0410df514e61bc84d3036213e429c419d898e0672571c4431f192b7e1568e4b0e821164565812b0b0a038c1f04679885a19e256bc42d0586398c33c4ad3885209ec23486e11f452b3e06d812495970ab43084ac7850610bc33a8e4f02363bbc2a34ac388a23cf2560c45d056e187a55ec44b08d10f062bc83c095770a3408780831aaa102c0924ab781d6390255ac447085211a2526cebd0255268e22980ed02552676048812c932b11a4758861092430ad40dd48e9885e047245dc5211cad165e22b861f0c360a642978e9d025908762ce8596833b00cc0ce815c84370874123821a8dc7136c2e784f28227044408986e29083138429f447f88fe18e2414c5710c111ea65fa8bdd062e30323c5c0870a450bae1758bf106322f623c3c0a503751ce605280228e67105412e86270c411b8e0a18033003d198e25982ec820f3a342fe4073804200b633181070cc600b40398ac715be02e47d746638e6602e401680730e721e1c37186628f0f1ccc25f80b90046000c0ad802d00e61ce40fd8eeb083610341e0473996ee05ac5cd40b9806602e2399c02d0d191c6e25f87078bc213ba346cfbb16e62d7c0b38ac68bb30cdc2ec84a289ab13545c4816716d113560b7817516b5098e26a8c108173131c0ce8158805b00b4023813a805b1c6c01682630e6602cc19d86af008a0124056868d178e2c9c5bb8bc317820c5c383402d8e36098c016873301660cec02e8045009202b43468b3f178e2c9c5bb8bc3160a2f0418b80b916991cce1318bca8e37)) (q (ReplayFast.packedGroup 6 0x2e2c0b58bb089c717cc2f884e30b750f662f985f10ba60f6280dc40b08320ef21ecc4e307b216d2787c4b3064e3c3a78bc5f30bde07ec2ee901a9de30b5477845498bea09a412f85f109c23c5c0dd8548a12f12146074fe18bea17cc1718fe0a12b0d6417650938bea17c442045bb87b216ea848c32717ad423e6058bef06362bd2846c5ef0be2120c31c508b95ba2fdc18d8bdea113422418e832317ad42265f9831917b5421e1b9897ca10b2fec5f1831b15c11a2e1a984b70d160e4231ac28b0c69420e21c8ebf9d7e0f12840c29f04e2074415f81270d6d3b2614f844d1d912d5e2f88b569ee30a4421a8f709fbb0acc7ee507f81d63bbc7684ee39dc6387a349c6650d251b2e3658e1e9dc7321c18d8e0c8d97383418b8e268d8f02141b344d789ae3b8a347c35900521b2c36342f185e21a3c0b1507d8cea2d9283dc43906d5404e80989eca0f310c41de436986d22dea204c41708120ef26d6c431077a3566207848698d331a46d681711ab141de05683668b9f17242e785d11be941d61cb84331e06121a303c28b0c0d41ce07582a5164d18d631a86089ca310c41f48e50834f0a3413081a6a0e310bc2328e7d0a8d3e9e38086751c9e23a4334806b1f4d3c2e5b28f0b025541be5758f0b13451a9e0e886a696172c2c3844fb785863edc35f500f8c66403a836c2b90c3941ae26e820aa0d33b147f54eb19d6211b2282c5150a09419e28d857b0c19419613882c2a0c718a46b95061888e11a27d1c27b02353d7e2c483d69b6b0aac4ca4c6598ca0c9c1908db487b700fc1ed456f852a15ba582c18716092e8e1558ba2875f09ec7d141df83be0eba74fc26700e6141c12a81a49ba30a9c74f4107884e041a6a1c2751a8536762258f5f08d1331e6388323190933066ce8cc119ae06bc6634d9d9b3a37446c1505f850217ea82ec27f0239416e0068003011d350e6a1811ca0b339cc1255057853e268a821c67511d201ac14681a504c22b1a723cac711d209847234e1583b215b42ab473b853e1cea6e1c70108d536ee70a846a98cb36ec18d8dc298b731946d44c57a08632140b68c4c98ab316c62a831918ad415613f811a9e9f3d3c3a44f5f9ebe1bfa829c46d20a33b14163504f8af20f12823c143208d4136221860ca06340c45ce40d7800e075c06b8f0c96470a3c591431187520c421dbc1d9076d412e1938e02a0632b340bb8bd098833104818504984ea047272dce5b1c160c6c70d5047828a0682822ce5b18e20c6463c4e5b86420c9c6fe46f784ee396a2cac6f70b2937c6156865498cb31940bb8df0a08705ac0bb8d9aa083393416242c185420b0256bc27f15ad2656225899498833104820816d189141066208c66a07f10fc1b1503d85522c9a81dcb01101940e6040801e8623075c1885037898e3c9a817c1f9205d23de2138429084a23da1dbc56d1d650ec61db83b09287093c31148e79466250c33c88e6a06b0aa44c44ffd856e16a47fe503384ee0b0a70ac67f02552c9e2268e15025507ce0f98b2694a317c40ea8a50a0633604629816f1b5540be0fd83c2946b109c2128a34a05b392c768502b851e043c5adce6d16b609b2814c44d08d536760d881ad1b3937460db8dd0858309dc1605027889a0a7c812c46b0cfe04b2811c44d0df14086324812c9f27113414f8f929f6f1ad4236469d8e82392c0bf82b50d39049e15481268acb15947db4f798cf2398c16241b381da0aa40d94f618552268a296cf790a5a0d9a354c43b1d9a1822289c2830cea393c474851300d63d8210bc0ed03673bbc4d141279c961aa434a81270366085a80fc3a515bd40760e89006943303ac50c4bbd854a2ef227bc4bf09ed406e2648582a03310f41df46c185361b0280bc1470036004407e822c8adf14742b7860684330a9410c501588760ef25aac29316a93f660758fd8959f05bc6c44089887a0a4c0448ace9f9b0ad47e650138296258a798cf391ef214b47988f4ca023169407e4fef855e3fba7f8c28b055e3fc2807c28b105140360db8d88a01709dc2fe455389c6154a804cbbb0b162ef634186ad8d5a2ef2803c17d04f209325dec1d1177939160718e449cff0ab473f8f5a96cf2aac5b3896291770a5445d5005852a158c3045003852a09b2800c4c70a453ffe032834c9fdb167c7f64f618a0e068a2aac27b019a3d8457541e18aaa0eb40f04d3b9a76181a7e5c2b1050e3f2a7a4c2ad1e913ff60ee82249ff70ad427a474b85421d2a1d7c3af0aad3fe625084a70a7d3fde72587410d393fd61388fea9ca7394c2a380c51fb53fce6a18aea9fe318cc7f7c23305ad20a621d882897972ab45e589a88d4f03c43534fed87da3c027f5c2a105853fa635b87411eb53f9e07681089fc710fc7f14fe5887618227f1c51b0ade18125d3c2b7174d32e621f8e570c12145428d8cb89fc313742564ef384c23bca7efc2b70b423f76316861e9fb715646c24fd9854a392c0938eed812206ea76dcedb0ced399e7338fc68d4f0a9c2c98eed158519c633886a69faf0a7c15f4fd5833e3f462638fd09fa707742b28eb29fa300c40ad4fcd9c961d045cd82610d393f2e0bf8e710e8a1a0434e4fa78a0e0d9a733c67d0e7e399a360cfa70d8115d62ba8565163d3f1e2178aea9f4f3e9c15f4fc58d722eca738c283085e19d47278e708d3b0ab434e4fc18ce6) (ReplayFast.packedGroup 6 0x2b741ec8acc815f02bc56480a9015e2b441a9852f07020404134825f060206f44cc40af81520e040808045015e12c40d481b706a61a3c52783330656028c588432b8a5e09a412f81c1133206c420941b782da2df20d4c04501520e0408081a90992102c20c8ba106a6293c19983bc835300c4054852f0702040412f85f102b22e8427a8353150a266429b8a6a815f02a45f18353176202a41c08101008a102c20c8a4f066602bc26483bc815f011405483810202293c297825f15ee2e2c27a81af133102a601c81b70152141c05781a906562fec2668ae086573f8456a848f1e5506a605781b7015200e4022833917ae2fec16d84b709860cac77581a9168230141f286c5027a1c1c605413d8996136426d8c03180e2e0427c854b027a191a19cc0af1fc216ea057c1b7007202bc19581a9203611fc605432b80722f12057c0af036e0cac84985db18610cae05781b706720cac2a48bd2867302bc2fa85f11082307a057c1b7015e0ce426b41a99e0e06a226bcac902de2dd219cc039099a2e92057c1b7015e0ce4266c03100920cbc02e433982ee05b45624301835e2b12057c039015201142588bd70d1e2c340bb80af15a902a601c830117ae2ffc2668ad5206e062405c8b0d00520ce45fd80450d2e0d3c33186c90cca1c640548b2e899b13345d24339974a0ce456a84cd82d62e0219cc3390946302c2f08bc486033f841808bb1171605ac0598ae086030c045ba816f01662b22180c16d02ee02cc56241b7970a00e45f98fe1182605b45d441a99e2e352a01cc039036e06a42a98c12835300e40db840b08322e145d4816b15b206a45e440398bea17c41808fc3060200e4266835306aa06dc0808697184a138c27344cd860200e40db810105e6011434b853909ce2ec45278341014630ac58a84d7099914e60db81010d2e0c04179804504d2095c2f884e709c601ac0d2853900623c2229cc341149d139e134825f0be206ec2a244e389c6139c5ba817701462b12273c16f02da028c56444e3960605b457f44d78b7a01ac1348257034a17cc2f88c25096e1b8c0c986c512ae2e2c36784d7079216246718c28899b01ac1348257034a0bcc2668c250326254c4a384e30679133626684e6891300fc1b8848888272ccc592816d16410c0629c82f3036e00e408080450bea17cc20985f10832050c34b8c2d06a61b5461384c31772213c5428a4f095a136c2748c2f17262a040b5858915d20c0453a46d58a721b4e5dc816d172514e60db810100720dbc369869704d2097c0de85388da70d4c5354539971e2ed40d7899e807306dc08085f50bde25f45f184c30e3e06dc5ed899117d20dbc4c88be909a606dc29c8bdb0202011453586d306ae1c8458486d505fa00e438e49918a72141c4be8be3098617d413485f304ae050c26c84ad001605640d28b7d174205ac38ec0a315a11b4e4be8be30986050c5d086d3099613645f48b7d09f23c4a369c5f50be6219c256453992fa2f8c0db8bdb008a2cac1b8871d0da614e45d0471d807e17d42f882fd1d6e132c29f8be88a7317d42f8871d0a723f0c5f4497d96fa05b45d0471f8a462f9a371c02921291a5e2fa85ef2001192e2f785f10c7117662f18ef0836f17642ed81b688ff178c23f45db8bde17c416a84850c7d06de0db80b3206117660db8c2b177e05b45cc4591806a3b9223fc5ef0be211fa271c5e317a106de0db8337083b406c7838d4a836f02ac05884c3197e097c13481c1008a06dc5818b1915f206c41bc8990836f10742618cbf008a13c426581b7177205ac5c941b789c62dd4592805f036e176a271c71f02d62c8220ec0b30839123e1348257091d10762058419083a138c7e784a289c7102c20c8af50bbe0ef220ecf070bb2352a080c41d08160d9405c8362808b0114080908b09c60c5425185df211d138e271804502024212271c04509c60c8418c8ad089c70404022909115a9123e05781a4808b123c02281010166011c00983150bea09a42f9825f04ca050c0dd826b2112138c5f98b2f17022d445d28bfb035a130c37184ad045a301c26c8215210e300a271c48f020202cc84480130bea17cc0a184e3098612b412f8269008a06ec02385f10a8a16445f98b2f17022e9460183730d2d164612f8269037616443258b4716962d4c58d83710d2f06b44cf464b8826097c13481bb0be2151413284190d2e2ec45928b751772136c11683e70c951a5e2f885450d2e2e145908b9306e206c44cf46978be2151434b8b31167206bc1b7899e8d2f17c42a2841304be099420c81ad0d2e309c60b84db06e208b41f38ed28d2f06b41bc899e8b230c742a9cba902da2e12271cbe3062e304a247c3151a6109ae5ef8bf7062e303a080c31502024264135410182023f845f1810102de2df2135cad102030b8c2fa8269083a17cc135841304be102c2f8826502860b6c84d84b3064e04042a984ad099613842478037009e01340248309157e08b40e28ab9158a2bc45748215036e04f44bf897d130e058c29885911935123e84d8327062a34c4562816d1591040684d8327062a1324263849109660b6c12f8265020234cc01b804f00922afc5628add15ca2bb455c84cf0a922ba427c81b7091e2bc41ec822309c5123e09e854b042a123c34b8162a1373f842dd8ae1062a42660248d309fc3050c2618fe08b77)))) (q (q (ReplayFast.packedGroup 6 0xfcc18a833905f20e6a23ec2e7202911ee76b8ee28057117c01542f985c6422c17c833905ca0b9c23d433985c60ce46388c79062e31fa19cc2e306720c7c1928dfc86730b8c701831b1c250be61718fc915b509ae22682a51b7501be00082f9004f0ce417182e505ce009c0db848308e211e418b8c0918161082013c2e3004e11f403787a8804f0b8c1358381004d11f617182e505ce11fc365847b88f611cc210433985c60b941738339070212dc365847d08ea09ac3d48420896f120c238847917de2fac72e448f864e2ff217cc001062a004c005805d05f2000425d8315093e125c171848f18fe31bc6418c77063212da247c315093e125c17184c9062e0c8c63c8c7d091e31ea264c315093e125c1718c7518e231b418e848f18e512ee02b8000896f3814247c5df09e50e7e1cf8b6485f30be42474413a0b219e217cc001062a0e6c17c87011c9e19a428380b1071b0b9483d42f9870211b217bc13f028209320dbc481090611c423c8c1918363972037c4851841009e84b8c228003000401383f500dd053621c839506c903be14281d5045e2b1a036c5591705009e013848e80570b8c173838c804f053423680270056000438086751c9e23a4334806b0a0e01861ca8366804f009c03087010cea393c47483590cd101860a6846c805705342368751004e053400082d90dfe1c0436e86f10cea393c5b288e90a8e19a401581b709760bdc20986c50d9221441f587150cca156c42480c7088e2114077807700be018478f837e804f009c0a68339000210bc17c82f70e02123c036846a87e710e47d742f9888a053421782f908d61c0400082f7004d0be60a68339091d01b617182e7088e1124225886100da21ca17bc3f9082501b61f9838c804f053419c848f09ae01ac25b82e50992009c76a8844804f053419c848f096e01ac26484e305c637ec000842f05b2112423587010e1219d4727865f16ca151c33486c3004e12d42ad850706ce1d443e4841307d6212406382f705f213fc3c4806d0a16194227fc36717b22f6c7048ddf05aa08f44058d55058e072c3d344e3885e214443583670892141c2358e7d0cd1132644b814d0672123c236814d067201c425b8e09085e1c0472786c31c9e19a428385f70c861e4c3ec82d5208512de0a68339091e000421785f7096e1324271806b072a190c42780710f26219c14384491cd611ac3d986ff09cf392c6bc44e3829a0ce424784d791d2133e33a84cd8e0211b2264c14d085e141c334873d0d6a40a225bc14d0672123c000842f016631d46de81771c1e0cdc209870120510ce625b848508f60ce225bce0917b62f6423f44b1818a2d9220ec4831c110536000814d083a0fd4247441d829a10bc2588701083912c633a8e4f070223a4334806b0a0e0d9c1a840ef80da142c322864701de0be42c683d6883b0fac20e8468829b0534037848f894a127c24b84a9110d11fe23a847d1cb91076224844710c10f9614186751c9e2edc474414d870205341a8c867070a213a000c35110660f9423680010e02104e33a8e4f160e2d921f2c351106600041c0882d070a0534415439f9ce619a21a8c00100df0b9c218806f077e02ee2ac80c5170501be1739078800301bc000843101761a0409a9057100d05862f8845d1cb902ee17386751c9e2d942a380c50ab20f12037c00107920f944158413085e17ac41984690e0219d47278b6511d2151c334802706a201bc1ac850d0a121ac41d0839f0e9e0b64009800b07f62bac2de85610e4a017432381610c8900061f2882b08261d3c21785eb05b2004c005883107d220cc23487010cea393c5b288e90a8e19a4013835100de0d6428685090d62153405d864f0dda000402e816180aa05846254413882620c41f4841c8827113c41643e588260f94240841c87cb0f94219841d906611244164413883a0e0424084131065107621783e5086620cc7d38468882711b483887010ab219d47278b6511d219a4062840b80d6141c7a643e585ca3e7c1b2850707b301ac5ca433997d62fbc2398e5c829b0b941738439077a2dec1b285590a0e01ac0a6432b882e2dea180c4fb09fe0702174c491182907ee6328c54836f12dc37141a987120e1c535413d9552139452e4101886a18d2057c2831cca19a2054cb9d02da2de2022c4830bb100e605780391fc216ec0b7817716e900e601c804517f602bc0bb8ba4808b02bc01c8bd7004a014c0548381020201142fa85f30286130c0db8bff096e0d4c17686c90e2a04f40c48f1f18061364256882b0e6e302c2ef833e827b00e45eb80a9036e2ffc1a980af004a011425b82ed0d8a130c16d85f50be6050c7968cbd001612b409e8c0503f62f12057c0a90702040401c826904ae050c05784c31fc22f5c56a8f2b036e2ffc0d283530352300c53580a305d106a62fa85f309b2213c25640af815e06a2174c373165d06a601c8bfb03522e920dbc0a90702040434b41a982da2e02057c0a90702040405781a90d2e2b920d4c41d009200c40db40af808a02bc0d482e917c6029c59980ad1762199c58a42e985c617d42f9840b0832050c36984e1095a13241de80490816106419986af078906de199805c835302bc17180a9008a17d42f9814315c22ba456884b109c20d4c25684c915da06a40db882f05d21c4a0dbcae1099e2b120d4c5bf15e2) (q (ReplayFast.packedGroup 6 0x17c41d98e2d087a397422f80b11646041a010c5d306a6048c67882d90c2e008423b888b005610ec321436388da1c0433a87710cf2213a010c5f10026002c00c8e5d021e00841b1808f076612e4313888b08da1c2432f881b053e2124162875686c7004c17283628ba7048c67885f10a0e174c33386170c5d199e09184a5092e149429382d90cce0a5c57183bb0d5d199e09184a5092e14942838cf10cce222c03986d08ccf0d4c676462f80e639722e9c4a5092e174c29346198be2117423c84a5092e14941728e5d06d60ecc0104353826233c409185f1094a125c00982e50c320d4c31786290a4a199c72e802107660d8e19683628ccf222c21c86670eae1d9c81187728ccf10e4211888b00de1e6c42b844d0ccd1bee3b8847f80de22721d9c47f11390d4e30c8cf10be20b641a983b3087600b47bf43538246129424b852502621bec218843906a6222a37dc6fb026a222a37dc1230c3233c42f88e5d0262004c172832d16f61bea30cccf108ba222c30b84050262048c30c86fb894a125c2938f7f06a5186624f8cf108ba222c01582d908be0fec24b82e305ca0e5476a80ad09de0d02295c43d1cba06de22f83fa824706dc098812319e2129424f852b0a85048e67881b7086e186414982d9094a127c2a18123080a1c2c1498725094a125c2918ae307761b5604181248247129424f8cf1036e150c3928293021e17c424b82e70aa6148c0918e6a8da310d40b0437f8c5222ea0dbccf1036e222c3b8852f094a127c2a18867089205fc15c842900de119c44e86ff0ac21b7442783471dda0dfa295c17f05723ed20dbc1b705b1068601c81a086a70d4c29545d9894a125c2938f510ea113261488f6e87670b9417383b30762176216cc4a5093e14fc26482f905b20e5441b42d98002222c26482d9085202ac252849f0a860ae41c08edf10ce213c3c984490ccf3e5c33c42d98ee2129424f853f0262000416c8619911600ac30b85530c850b6626480ab016602c42f882f9094a125c1718cd91c3e38346438dd3195600fc02f86671c660b6439085530a450b66706802505c6387c17c82d9003a004c22f861901fa38dc69286fb079e1b443a98c9289930004445849f092e0b8c678802b0daa13223aec28b0c520b5a392c2e5088202341b246d589de0cf22e9c43f0a490bae22086d48057004c00e802b01f61fc417587250c4a1c9423187c1026d00ae3ae82eb056e00ac7c385d28fb310a439b47c1852e20a22e9c81b0fb21a5c43d402b8eba0bac312802b020f227441d810704ee09f43e04107889a041c1a885d2820f0b94042844106d60d942838381020d1d76175801d00261d7431287e3003a004c11885f501fa00ae1f6802a8fc703ec3f887248ebb1f8c1188013003a03ec3f8875c8fc70bac00e80130fc60adc07d87f10c161c923f8c2e305ce117c2cf83e68fdb109c83947e3803a004c7c380fd0bea1d7617584630e4a2e1c09b4725889a1d7472687248ebb206c3fd850d11391c9676887f1053e1fb22e9c81b10f62274213872485d70acc316871d02621dc431682b30ba60b5c14584a5092e0a1c292826f089a0b9421487e30eba119c3808675023a01ac1b58aeb05d51f8e214862d0566174c16b844d08720d4439b82eb85160bac3f1475d85ca0e041b183508ba70074098800b01c2174c7ee840505ce1d741df45d38016007407085d30b8e0f0a428c62d05661c76142871c8fe33b444d187f0909310a413a8ec8908318b47f7483b80de1dc2190c32118dd20ce15e8136905f0bd41bd47258e4a415a405c0ed164d1ea6234827716151e9e1c2846a8ec71d8c39b87c28d8b0374362475d803a002c17382350bba174c07083c5080a3f723a8c7c90f0219e43ae474f9e8a1c0239bc4670dc20eba392c67f08cd1c8608784411cb91c7e154906e8e3b08d416b4715819a0422389c6ff08d91c2e0418e6a8dcf043433786bb05851b8e82b80ed1ddd06e60be809903711b5604283648da7021459146cf88763dfa365c70b0f191b16173843d209d1abe220808502491a5e1388b768b7f0a842df468f85ce4062331c2970249194615c84f48c9f08bc659464784ee2dda322c083164514e614285388c6b0a4410445f583aa0adc6b645db85ce15fc2ecc43b078916fe1388fe91fd516ee0e8858f043116366a68d3d02d6310a2b0c2e50a42021c73d455b85ce10ec1df45538bde043c2218e5c8a9b398c08d45499c120d64654453983aa08bc104452b8ece1dcc252849700160064047852b0eae092c288873d1c2232bc35a835508d9143613b8bb2899b0abc111435380de215c252849700160064047852b0f3601c433c8ca5195e19d41a984cc8a170e1437c4509a0d22af225bc02707ea12da27fc2a113290d0e071858507c50bae14382850f021f243e5851105d50ce60718e408003000419c84d70685138e21a845d0c4e121a21bc10f086e058226bc497093e13ba000c2f9113a0004099877086870b8c26486e70685132617c88368977116c1ee44b7907601bc3b1447f909e14443c9447d82e605946cd43df88b60f7a23dc2b11dbd0fce0538cd086f30de443342f985f20c54009800b00b90be61f982f905c6379c18d8de087e70b8c17c8e5b062a125c24f84ed0bc23b8a1cdc45f08410ce62b8847c85f30c5424f82e305f2411423d8c8485f3) (ReplayFast.packedGroup 6 0x168a25bc0011f3912b60008e9280f3000403c44a980023b9a252c0011d99127e00085fe88ff000475c4351800212b200fc001003d02a60548cd706e23872054c36f06e6333a022c04501520d421e7c427089618ba1b4c9f5126214444ec435186d20d441e785df21190f3e0228bcc86d32f44022c35106d201145d6436986d210dc1e7835088ef2dac0b28b8a88c304cc4754437807205b40b98b5c879f011460e436986d20d421c4ca8b134a14dc55243698bde17c42f082d50c750d465df803916e205945cc4343874a0fa41de42f985663c52171c5cf0945097e000807b2071083e000811300450706003820e835306a4527416180023ff458f410787120e145294027974639246bc401384ea2eca005c6b70f190006005881b0026000421b888b087a17c40878e5d08be009c27a835108da1bfc725905710f5009e00980010016009c08388068003004c00581370002176425b41078be2043c21b843d1cba222c22f8161106211b4015c67f20ad009e00985f100160be4013888b026e00ac087852a8027002c40d8013020e0fa444583ed00160fac09b81c102c211b4384865f0f1a09dc138827305c6097c3e141618702058423b42e384ee09c4139825f0f961f743c08387013611b43de847f0dfe14dc34e87a284bf2c8c06e80830bb61e6a0e0c013020e002c1f4888b026e0fac4138873107e0a7c1c3846d0e12197c161827704e222ac3f480dd0bb5041e00582f90002222c09b844d0d1e037408388270fd220fc13884f510ba10943c68ec50a91041e0058001026e222c2268013094a0ab434780dd0002222c17c82e3020e1adc37f81c120ca1f0a0e0c4f50a9210947fa87c8820f392c3a08e4106863db2010c4270f51007658584688027002c010801310c2187400e888b026e1184087843d0aa639741b4825f04d2024404c81c10f5500761fa80271061004e30e801311160fdc1fa8027107239fc41f4013803a004c07e800b08c604dc230810f087a154c72e83cf0d8a041a1e7c00b093e0b8c254863d0b6a302c5ac83cf186518760058001111604dc230868f0aa603740834619854240ca2ecc0210e661b422b0cf930a5206c46ce455b88ba186a2a4c35108d513d61ca8160899f09d47f544a58016206a172c2b70c41002e27a813511161134267800b050e008423584a50e06228c32c802b112e04c437d80190c52101430482e50ab216142e044f5826a222c2148618894b0ab409a888b089a133c005802108d61bfc7258741025a024474884a50f65133e005813511160d4409885610df512965d18866892f0ab47ca89a2871b0abc2a442ff845e3a9a173c2b30eb907ee664900d1bad06de15884f4831f38f46d381af1bb1048e041819e80df3d3c36d40198c5235da005c793026a222c30c842900320e04098806f201e129438086750876127c24b82e300160b9c13f905d023601ac06283c50ab6176c0ae81b70246112c17f8395071a13b43b18601016607ec0c78c451ade0c6c6b342ff80de098c2ec41238702048a0dbc28b003204d401086291d0235dc17f81b6894b00641c0813508da222a037c429094a125c292806f0f36133c33c905d10ae01ac1c6461982621dc22a4c22f1cdd135e15689a28973109c82f43b385aa36aa1bccecb097205cc0b28d8a85cb0acc30e40198f2600641728ed500d604d444581310ee2219c21484491f3241721b4c881110a109c6f84019826a222c00c84770032127c24b84f1094a125c293836900320b8c70b8e071c520c6441b436989ae006428383b3106e04d444584970016213c1bc836889af006424f84970766403c27643798f2606441778f5102b9006624b800b0cce00640ac82ee8033129424b85270cce152400c86190cce00841bc8fb11b950de630c82e309ae0d043338793032a06446508dbf01460de46624619894a125c293866705aa37ba2a4c4d7094a125c2938667076638a46e4816d1b2d135e25284970a4e199c26b854907661b3c2f08dee8a93199c32784d705c60cfc79582ef094a125c29386330033002c00c8f731c5a023c2a4861919511b3e25284970a4e1c2a327c6cf0262193a367c4a5092e149c33386cf0e170ecc71646cf894a125c29386ce8c9f0cec33381351116193c16a809108da1bfc3808e4b0cea1c2c31486910ef2217433c879e8e17129424b8527076637ba333c13506a2222a327c00b003202d4098808e8c5f195c2fe4619832a1e220d0c2690341185e18e832918d9174e6978d4102d630fa25ccd8102d236aa23fc44b05423ac4309447788ee21141c4882c88ef0e141c3882a86d72cec82b436985c60e246e38db7063236fa1b1c2850c9d0d4e0c88c9c85d7353c16ccd7f02da34fa131c4cf075d048e43987790fd2112439b402185ca00841c0812311160b64175843f207e0d94290806b010a1134131877085d711fc16c8021070205843b842d98246222c1a8802084c710a423487010cea047413f879282c30b94175412385b233c4010838107ea20dc24f849705c60fdc21884ed04c60582010c0210ba6048c67882d900160b9400c8353086e0d8c30c808f072e1c9a1b1c4350da2095474043538ba60d4c091888b08da1c2432f836b06c61e1439d875686c71bec1728363087e0da21b5c35319e200842e9812305ca11dc220808506d511de7b9810f1116))) (q (q (ReplayFast.packedGroup 6 0x59c0808797114e1f7c3ff813b0f6d04060c5803d05620abc15982990bd6113408087e50f3a200c3dc827d02fa074412686811da104060c8803d02020abc15887a50022006c07d80eb0596343a080c18b089a064421381010b7a00f415782990272004400d82d10c223df42a584d10a661f542af80fb035e1d34376880b0b2906be0d78d89042a341a0d7c1af01d633fa196c52f03f606c40d78cc285a3062c01e82af0e921a1c1688bbb0f750b463a28675007a0abc7d48131075e1d7a0c8c2cf0079062e080806d007a0ac415782b305321e3c44787f30f5a04ec3e84167a01e040209dc1d10bda401c3408bba8203156401e82af05660a642ae810102761e743bf87950f061e3c2c586db0d5a1d1a09dc55d095600f415982af094216dc4498559049e3f9415982af05621564080813b059a227c3fb844b02861f542c582791ba236c40c58d5a8277223c3f987ad0fa209e422c817d1ba1023e250849909dd01160a1804517622d840b48b74808b050c21b8476807b01140a28147007a0a2c13680730a0e1e0400480170022008c047841f065a40fa01ec79102ce00f40a28011028e04ec136403d85a6059c01e80ad028606441a98ca30323050c0ca81931a9d059e01e87550d1a0a1416884cd0b1a05140c88167014a1e8c0dd87a1038e36ca2c6c4990956160c0a187790b1913361688285099a1e8c3bf44cd850a0514008801b0322059c05287a3037613343dd87a101f603ac0af8cfa8323050c0ca85d282cf050c0b381910ba5059e0a18c9f186a059c64a468d828a051c3464755828a051c169868d84da050c346403d80e600f4736458d8b1a1d6c6c3816718b90bae69b816d1af50a260a182ea807b0a2414280090022050c16883790faa1ef405980a7015a017418a833500360024070803d02961d54673816519c900f60a182ef196e35046a98d2f192e00f46a847bd850a1f543d1c2d105120a140a187a30f57174c62981671b011e8e0a185d300360024070814b02ca05c43aa8c368eeb34b45754771885e3ee4334402d828a051c1439047005a09b22aec7d51126157444c476b8a420a54823475b82e2059462744cd8022006c0a382af0ee21332390c5131f8913360a384cc80db01b409981350e42006c00480e10ed603343df83f70f9609d43e690571c961adc3de87bf0cce2ecc3dd472180da04d409987750eb61c843b04775819a1f52036c133026a006c00480e100da1dae3ad876107ee09c43e58b770ed51c8613883f70c5611d43c68b770eea1adc80f876a80db04cc09a801b001203843d1806d0e42207c2178b65086219cc72587ab0c562e0c4118559055a3614837880c8f570fdc3e587ab101a199c4d182ad10451c86008801b0e420fdc3e5887d01fa03b466f47cb88620e941df4721853e1c823e4c43107ee121a036c7a30f7e1f7c2188b650ce6392c82b87cd00da36123e1c6b90f191ef626787e48f470fdc3d147b38726121a3d5d03b0fd51e8e31884350012006c3d18487081e15c47c88ee88f4715c43188435094e12643028f63072e149a3cfc5711b091e6e111801b002203ec075813707ee342a111c01b0446051400881470f3609b407d80eb059e343a3cdc011003603ec0758b4e8f2709ec7f947898c5604da3c3c45f1fd9088e008801b044603ec3c380eb16991e1e00d82230012043c3c280e10ebe3efc3dd422384ba004400d814704451e160a381430af2081a3c0c10f0bde0a5c73647798f2a1dfc2ae87968eab1dfc06687548ee71724277422384461dc68088224876715247564001856205fc00087871d3d00063b98771056239540bf8285033e053c1d98001013a06ea1d9c2b1013e3b7a0bac779076605d46a047799f66355c0bb8c3e8ee7029423d4771850a099401c820705620b5c2f785f1026a15e431c47579db62d92324c649025514162188e8b07ea105c1df412583923de2090c1870a0901f60998a1d00fa0a5c5118427026227f43ab8b23137e09c421e812116ee1e3450d86b91c9e1b0c5d78fdb144101f609889fd0eae2c8c4df8271087a04cc50e8a1108921fdc092829f16ee1e3450d86b70d7e392c35a8d79025604b4236898301c602441c08385070e281c4ff807d1daa0fac256841117e11d5e3ab8133143a10940428a068eaf04cc50e844d010624f40428a070eae11ac1c28a108eaf04c44fe82730ead1d9e7f58adf0d6d1d8e7268d7888ff11fc30f475d8b5a169c1a8465d85423d6c32e84ce81170a5c22180db01151d5e38487538cbe1e323a8c43b0e6f15c41de454d84ea153426747338cea393c7294725818a41f2390c2710e1710bc7f94343886a15c41a146fb853e1b46777812a8d9f19d47278b651cb217ea362c6270ba30a44304419b88ba10d430f847f0c4106660cc819b04d916e6218834286ef0ddc2e885b880ef064c03b46a98afe3a22295c49b04620754248852a8d1f40dc1b3467f852a40142b78e810a2e0d4223fc4df1d0213ec23f46678b422b02327c04d061918f627d84e106a1122e22d848a8c5f11346dd406389fa018c1a6400180022e5a30ec00116b517fe000902a8bb700043544565800215922ecc001197115de00085768b6b000458f4575800215d22d1c00116ad024e00080928aa700045b4454980022c7210ec0010439044e00081128a57000457944f58002) (ReplayFast.packedGroup 6 0x5140a181230eda050c0a2812304ea0a7c2c1878d0d721afc28986b509620654214844d08d112c60a28147028617bc14a876b208e067c283806b00e612c413682b910b1174e15c826c8b8f02940cf41238526048a2c1c6130f19157634881b11ef914a622b86488a0b129c24c81450286067c3c5904689ab1db442584b1885a350a144c289086e36240b48dd4886f05940b98da286af128424c87068673174c0b28171189100b6016803c85a3050c0568c46858307f411c420188ba18820faced50012006c28280e10afe10220f7cf7100d906be13a842d02350656080888c815f02bc3df4193884e202a0bcc1011065045e33a8701156902be080876d0fa21f7c08b80af02f21bfc3808e4b0cea393c721855d018a15640ca90570f9905e60d781790ab2064c2ae41af8012006c0704179815e10a413a8179035e04720bcc0af02f206be3398e4b032a2ad43e64195874a0fb46c285a5080a0ce41f0417984ea064c0bc866883271acc39f417988522ad43e68e53087205e40d740af8f760a6c2148275099a2ecc0578d430ab21ae4283806b0cea390c06281931e9a1f120c9c2750286104c390877e82f30d5c814411782021f443b687df053e10a413a81930a51040635683e90d5a1db40f78101022e07d410081470286065433182c1049e08942d888a502f21e72160c1430fee09d414d8bb30d1a1332100c1010e8d07d608086ad0932002400d84ab0b06045c0f786bd0ed9045e08081ef0d5a1db40a38143053e1c940fa8205018a080413a814502860b0c35c86750d32045a100c29f04ea129c24c879705862b5c35c88530cea045c03583970a4a0d9a0fac6ad02021c94146879704ae0954356829f08b61db456b885308660e941008420820322643b686ad03de01b43c2824f051a07d415e806d0c56040436541f5857a01b422d81431f0e07d408082c083eb10dc2198397090d07be0f781f50b0a0b4435641ef8d5a1264004801b0956160c258876d0d5a07d42c2845b09421264008801b074a0f8407180fb043e13bc14f85f104ea05140a182c30d7619bc3e580c503de135408244b18eda1ab413a829f05861ae433a84b1114e153626681f716c912c63b686ad04ea0b0c35b845b203d0b46036823100da116c0088431074a15e46c28e9707c107d60fa86ad0eda0a7c22d827505861ae433a83a507c2038c32483fd0dee046c0fbc55905a107d6356876d03ee01b42cf85c703ea226221bc85908261e720fac89f0a9a07d472841f78d5a1db413a81f7086e03143a685b10ffe0a7c07580130c921ae41fe8fbc83ef1ab43b684990012006c255858304ea051c0a181f7053e0b0c26686b90ab219d4258820c83ef07d40fb8e508e9b229c26786b70e823db422a886c8e8f1ab4392c4990012006c25585838b06038472846f784ea133444c4193885e09d40a182c3099a02bc6a186b90326144c3bc46cb82860b0444f46bd851a198a356c6ad0ed91ace13a87528d5b09d45bb88768d3301ac0cf4101828a04047fc81bc858310bc16086f70d1b156435c872501fd198e0a38143040e02ec1024195854209d421781948a9b0a8413a8147028610bc2668b450a9906562668f470a9905e613a87c30cea393c5b288e90cf219a4062806b0326065442c82c70a0a1af441e869909ca015c0bc42018012006c747840904020382309c6b70c23392c3a084b88bbf09dc3c6459584ee1b2c361458d884a11a22afc44d1da115762138bae8a67407c35b44cd9ad20b0a25cc6911e763df2081cc871a4a040c675447788b60fa4243443787d21f2a20fc44d06a7109c2344279851e09e2168c0c51ca109e60a3814301ba0832111c3a507da0ef210acbb30d6e392c55b41e7875e1d620d7c765075e1f120c8c4091da9063e35b82c4831730347c641678886198a09cc5df1b5104063d787910392205a01ec03d055e04040b3824f046a088c09c4167827200f415882af0566004400d81670f3a1ee40e380fb0315059e255803d05660abc25085b702720ac4008801b01f6059c0a1818f0b1603ac67a816519f9063e3ca81c70f69059e0b3858b0f6a062e0af80eb19f1059e0758d048277050c3da858b1b1a05946ad4139820200f41578783055e0ac43d2824f028e050c0e38139046a081c1bc85d51b6504e615782b10f4a071c1278147028604ec09c82cb040d04ee0a18d4f059a350209cc2af0ffa12ac15984a10b6e0ac43d281c71006004400d8143027205a41678c471b66376c6ea85891df603ec3f7833506760f8a09ccd89059a3602080c03d055e1fdc09c85f7020200f415882af0566129c25084990956150409d85b70b06227c3d7818f0b16224a09dc139020200f414c806d027600f415887ae82771e443ea81d104fa17ac25384a1093212ac0be86b30e7e12e44434139827200f4159889e8273040401e82b102721dec15782b10f4a1e842f68011003603ec075813b0d023e3209dc2af05621e940e8827905321a8c12681e70596340209cc459007a0abc09c813b02ce1eec09a81310fe62b4c3af416780360abc00880fb09560acc25085b70532059c3ed858b01d60b2c68641678bda074480390090f2904ee09c85ed007a0abc14c813b201e1e5c80e87de8277403c3ff4139807a11643a282990d0204b404882990c260b3c1964101807a0ac415782b30532)) (q (ReplayFast.packedGroup 6 0x21c435c84e30cea153443744cd8aca154c16e839708ee120c22d827508ae0a7c16186490d6e038c07587f9074a127c56f85b11141127e22d86ca85bb0b74426400b801622521e8c57f1ae1002e16e800b07ee0f4421884ab10b60e5c219813300160a7c3bb827508fa220c23b863111521ccc77f400b87a204cc2a984770c621dbc44d8459085e002a1e8c2dd072e213216ec13307a21dbc13a82dd0c4e226c14f8b77099a21e43c685590d72394433a80c5035d0b76218876f085a0f4422e855705ba0b7c243838110ca0a7c22b85490f623e14297837b0dbe19d424f8aeb0bd61f5c305889a87a3228427a855705421574318889507a221e41d285751ea21f5c22d82710ecd15d630085b88abb13d430587d70aba1596099876e8abb0a842adc42d0f25002e13b82df05c217b400544f59142226c2f6845909e9155e1f4855388fa21e227ac2e105be10ac27a45498132152212ac25d04aa04ea24cc2b902751146078855287a30b8416e84510b120f447ad43d98932156457e84090a0e0f6476a454985ba0b7c22b837d025914ae43487690cba133c299885e8a0b14cc267447d88a6415c34186f308f913d637584b689e72b7c25bc6b70bbd12c606e87d6895b10cc3d9400b8dd6002a255c45d0c56121a07ac58f054a03d4526447d85c20b7407683d285d711f41754197832e07ca253cf510afe2d22252ce4b0e821572250c1d50c69127e16f82e10d61126621c8b830a8e031439e8bc71d810ece28a801a86af10ec13c42cd85660a2c21f82cc86a318ac2ad400980121af2196c0090d590b36004832c857700242554279801212c212fc0090a0908de00483b2843b002431e41f580121d720f7c0090cfd04ee004813a8323002429541798012097a0b0c00902c1055e00485da828b00242b241438012176209cc0090aad040600485b4815f00242ba408f8012152203cc009043901b600484f480bb002425b4045801212b201ec00900f100b600484a4803f002424f401b80120d4200bc009003d00460cc8158801300f40578357003604cc01e802d003601b411f8017028a040404780110012050c61e805d073202bc24180ad0046294431d8f51007a00b4057806d047e051400b80110046294431d8045094e12640fa8526820300f4016806d047e0a3c1488101102d01b600b803d046201b200dc03d005a04dc0088143011e30f401e80ad004602cc00d8017005a02bc0a281230272190c32082970e0d04e601e802d015e129c24c85e30bae04e431f86b30322149a09cc0af007a173400b84a709420adc80b845f0a86188a022c1450286398200dc143011e30f400b8145056a055a00bc0af007a00b411e85d7046e005c2f0813903de0aec3158279026d005e04780af007a00b411e85e1008a08dc00481450022005c2ff8179003507be0df803d005a050c053881709e630f209cc70b02723fe20bcc1ef026d04e6057803d005a08f411b85e50f11006e01e802d0fd602bc11e85e10022006c0a180fb01d633bc67c81691a05023e01e802d011d00f601e8139011f13cc40b403d815e023c01e863302f104e60a18379015e04e4047c143011e0de2016c0af094200f4143802d208e1c6c022402d815e0b3401641b98a6e06e2168c17118a10a260b58c44815f0a2401e81890e4a02bc1684289902e13cc14445e58012051400880170be20ae42ff44f3839a02ba144c4a10932050c2f2828909e6311a2f2cdb3051217946e944f389e60cec6e94725828a050c6b0803c8e431d8c75241ef83de0402385c4a70942150a383c5f1056e39b237bc28d14a1080615c82008d970e941f483e08d7b159435e46c1806a0f0a35ec43d095a3612326cd9f0c02368201dc03b00be19322fcc2770bf1100e215834708051ace14b904c8d5b044403c8e9e8d53112c3a54117822e0eba34cc2b51dbd1a3622f859f0c4a0ae430f467d856a3c8a046c08d16aa14846b88f070345199e2288f5e8cc70adc77945578462155a0ccc039033117d621d86a88353041c0d4448f8646123a12cc2591e4511de21884768b8f10ec3cf448b87d2122a17fc2af05fd16de11885f48aef10fc833426984b609a21b0c07d11b9095e315866680c70d8403141a184ae06822abc2b50aed154e13886c08a830a94804451380722f920f9c03903e509a613485528a0b117c3ae861e89ab0e1c23644b188be12ae14582b3065911fe0ee8556865b18a423f80188597189441442439f9a1ada0f3c2b30c5a3e1a0cdc243176506563c381478c8635ca09dc627033502be3c884a7094205140a38143032a02bc1439047033e141c03981e702f211ec2a082cb055e0b3c09d80a5035b0cb466e81ad1b4904ee14390470a0e01cc0f381450286128425587b90f4a048c3cd85b70275079e0a281470be20acc1364179850e1412057c79103ce411c14a829302f2050c0d1806b208e0a4c3b08295103e23a433e873f028a19ec057842f0d8620742a385590a261c0403688110ec2002400d80e1156a20341f683c283cf06543c881450286141c40b84b1049e0a640cf806b03ce1dac09184d48963141c0398145028e079c23dc5ef2005079e0a18145024614143b6826f051a02bc0f3829d0e1622620f3c143028a048c080876d0f6e1eb4334873d0592079a0cac1950f2205140a18817050e171c23d41958f22) (ReplayFast.packedGroup 6 0x12a630a857d03e9036651884250f1d034e08782b70b62294406c80d3095203e43a9478f889a11ac37f8e4b1af228ea3c5c2731f6d1e2614681fa8f0f256c54c841312011e161398fea82bb16c43a9406f889601ba01ac15d006a00cc0b341e183c20e6a36fc3eb1e0107ee7278f570dbd05ae0bb816b1b4506b60d681fa8e2f131410641a183420a1c59482d683870a1c2a285f105660b5c0e1823b0306300212fc2b304bd070e2a2871703850f9e22f861507cd1e0e54d87ed142d180e30185171e6d07ce0f9819e8f0316c417f439b8be20e6a2d5c4051e0511fe22f8ba687570eac4614047808e01247aa43ab918a1b0c45a42eb875616ac23f416985d635246c181691b9d1dfe6c48dd502d2353a3becdf718d605bc6c7477b9d0e0f723bcc27d119d106e20d81e08eef0ac40bf82871cf2147c1808522817f044405f476f9e66068a3b6c0e30b69147e0d284c7033d10662f9851e878f03e41e341e188320784136476b884e10944cd4597868e02642cb42039822080c74745a388be145c28e85a303ea3aba3b4c3a507ba013c780476785420a744d040bb9df202ec797475187da0e943a847659c9612da2e9c5f102fe174a3b0c0991f251d7e22690248ebb168c0de45018a023ffa3adc7170c411d6607c80f7002d1d560e582c68ea70754116451f8a3e146400d41f1807207c2190ce05091e0c846fd44eb939629247c08a4a89d313a4275801a8e9f0eac1f043ad802a0eb479b474d83b611ea3a3c64115c51cfe182833e85a30b4469f419d9f160674359472587260fd419f47238a5e39122b7c56f00f11c6e03c906c8b3b076c00b41ef8c4a15bc0f7900502021674836435f87520d7a385c429084a23c2383c51d0a2e006a009ce6900251bbe13d811c807700ec4d246ed9c9635e451c46df8cea391a365c39307ea2bf22f9c5f31d511b1e22b8b3c80772a945d18a8a8017002c01d46538016194a360c00b0ddd1af600586ec86270c4c1a046ad9af22a2a33fc481190d195e24284811c1918f64af841314ed18d64f583af12111816214890a8bff075456345f791b22bac4dd45f588ae2a222f2c22f1f9a1bfa2f1c4270e9e107a2eec2950275057e0af81cb1b01176e5de8ed08bb308fc11445cd8cae1b0a2b2c235000114ae14f81c9208235e20aac1551e721b021afc0d51d1d0b7e340874515963e34122c58501c60e32026c6730dfe1cd44748bb708d5002e026835f0852113400582450aca11a42f582490dfe1c045938e4b0cea038c2e6882101da2bac768887f0fc2200416dc5b107190916005835f05be013421488a90bd61592005c35f089a0b7c02684290aca11a412286ff0e02392c33a811b018a002c5758ed10fce2014295857f0a722092005c2db009a10ec13c800a8b9b0af4026800b822a002c09b42e1818a0f0a16dc2df009a0d7c2148115001615941248b27026e0b6c076888285b70b6c3148bec85bf0d7c225804d08520b8416f85ed0e8516d62d2838c8aeb10ec01686048abb15e429c41dd83ba1df22abc22f0001154e21d86090c0a094428d8515011e08dc75981008a9b0a2c31486088a530a7c6a144b185261b5223ec18303023cda232c39505bb10241b2404d809a0d7c16e85ed0b990b76026835f08961dbc23e82dd10fe0a5c1568465108e04c4357880f01ba1f3c13890650e961adc35f8e4b0d6a1a44236837310bd11962f6852885bb1dbc098889b009a0d7c3b7855710320b74232838105b6153477c8865070e20d2232c46d0e12197c7fa84b085bb0a8422585ed05c20b7c16e8553084a1c8c232455388da1c241a9865f20ca1f1a16ec2a10896154c1a987c704e241943a586b71c960b744214553884a154a2abc76f052e01341af85ed0aae1dbc14b86af06be1574212884c8abb01342a9835e8aaf14a435788088a5310942b2404d809a0d7e005888886a703742fa404d8aba10944268557074a1dbc2ae84230a5211f41a9857502620a5c2f783fd021e15dc2da845f08420d240fa881906960a5c3578045018a02141d286fb01c60f841f383bb00920134359835f016916d63b7852908fa0d4c2ab855d0aea04c4412829707fa0a7c04286af164603143f3827120ca1b9c35b86bf00a6392c35a812d08da02441c080b48aeb10941fe88a910aa04c4410800b0aea051c4004575853615d483282c30fc209cc57d87988aeb40b435b455d8ede04c440c844d0a55155e23e887886a7155c005835310e9142e224850a8aaf0d4c0058891001604c42ab83fd102609dc2fb829f0c9203ac0a387f48aaf002c0988813053e09dc2f582e105be0b0c35b85750dd514a63b7847d0016155c2ae85290b6a0d4c43a81e71025173621385648b6b21fc0f388208a53226c00583530a5221d22bac45710c514a629480e30f0d14a614f8277001614a4431455d8ede155c2ae88a88acb0b8416f844d0e85157600583531121155e3e086251141154e225852a86a7113416f82e10bd6109c358870106a514ae17082df08d214ac37f82450dd515361dd86c70c0238322a4c52119c114ae17082df003a09243a142bb88760aea23ec47d0ede04c440c44f58bba178c30444a184621282005c00b026a2062266cf7d05bb0dcc34841f79c9e19d45b281f70a8d002e26682dd053e002c2de8133072e1da413a847d10be116c1f4852b0586))))) (q (q (q (ReplayFast.packedGroup 6 0xacc30f85ad0b4e09e42068d7709521c1c0c181a087cb03340718f0a8757071c77a4229a01e23da0a3c429084623dc13c88f881a716041e1406f80de2664114806f01a6051c2118427150609e45424147845201bc0698147066f079c542414781a601bc11482a9028e0aac537835714e1051e15481470557026432a414794da29c420f9073164e1c0450080e31c9e16c40a3422980de2664037802714d5070e4b78aeb1171051e1c68f8113a501be0a38385133e051c1c280d30452079c54b8229028e0e1403780d3152a0e140e183e5066d070e155844b0d022eec0958a1101c6070a114c14700de034c1148385084a11bc54a8a97207a107c83980e30e02284472785b11f021e52114c60f0f32051e1148147084a113423587010dfe392c1d58ed113050eae06981e70cea0abc119813107560f8e4ba83af11810eae0ea8b9b13610bce36e8e4b068e0dec17983dd07c60e7407186eb049204aa114c14704520b3e21287928453034c037814704521094226846b0e02393c09880d30f020b3a114c44d0f3e1b6a0a3c425089a11ac37f8e4b01a60aa46bc812b01c6051c7688a11038716941198228828f1094226846b0dfe392c6bc806f01a60eac36187970262051c1428425089a11ac3808e4f0dfe392c3ce824b0f061e8416a8c190385051e069806f0d8610940a347978d860eac212844d08d61bfc7258d790e02393c3ce824b0f061e5c09882870dfe392c6bc870101623a7c0e187a183f63b4446b41c388be0b540e18d768f3b41cc50a4783a0e624e2361c3ab089a109423586ff1c960aa409580e31ae616c416a822887571b0c226842508d61bfc7258d7908c618e43c1821102620eaa361c44d084a11ac37f8e4b055204ac0718d790e02393c3a08acb0b0a1e7454a809b0d861e843cac38d13c91b6e212846b0e02393c4da89b30df21e54361892512f20a1c11781310db51e7e09884250f3d1e6e15782331fde09445cd477985061de23cbc131028d1e2e83988e08f0f092c3c38f8112591b6e72789b51366231c1258f81124a07ec4bc43ab884a1e6c36d41538b02037c0a9414788da1bfc7258d79055241cc0a388d71372399c50a42cf884a0eac131897480df034c807806e83330d8433c893c820f081c2838073033101be167878b01a6109408387970f3a04c4037879b0f3f11b437f87411c9623043c982631f1a2b2c12289748f3711b437f8741174628443d182af045e1e6a3cbc2cf0f16041c23686ff1c961e5a167c0d3201e1e2c1678799870a10940698a93152e267c04d844b05562c9c5088db508d2038c2c28701071a19d44f28aeb066f04c447f42cf81a6403c3c580d3059e0cda36dc90520e6098c50b836313cd0cde3ce84250f3e11b437f87411c96151409880b3066e1e5c36d87a106c61e8c29b87988f47279413188fe8f431e4c5d18a10866f38d46eb8c8b066e05dc71d479f87d6389a3ccc97504c623023cbc79913610b3e3c580d302620b5416787968f3b10943cf479788da1bfc3ce879b136223045cd82630f2d1e6e23686ff0e82392c3cd479d88da1bfc3a08e4b084a1e743c98799174636d42c58a108f3f113423586ff1c961e765498d7913591e6e3cc8ba311fe098c5cd81d513c91e666bc8a968f2f07544ba4795a0e6261a3c9d07313051e2e1ab80d28c0f18a43838b7f0c0d1dae543844d00411cce139827712a9119621c8464894f0a4425344038bd6100a008c4c7002107fe21287a682eb0b540ba41f183fe07c20cec033033915be312856e83bb166c0ee4191856a0642324c2830e65139e14f86488363020c0b340d381a629ac0d880d309ce266454187651af11d9e224875595061c4e14f80208363034c0d88a6a8c5f038c36f41b181a6139c14f8449133218bc6bc8e4b0d6e0d4c83289d881b30a7c226801c81a703642738385084a034c54a844d053e1ea2069c0d9070a267c27380d9070a034c3b38425070a2a5c6ce8655157a06c482840d381b20e144cf80d909ce0a746768297084a0e142269073003a2844139827112b2279404180d302cd18be4cc88f3053a10a413a801c8c3341cc03e457d819a3c2a02ec29100ba1822273c0d908cf28c41c28a3a828f1134317846701d61bfc2738a1281b3051c06c857d0e261dac3aa8793053e113423587090cbe41943c5861912ed1e2e226846b0e12197c14f86450c321e2c49147938ed6113423587090cbe177c4da47558ed6113423587090cbe1cec2ef88c48e2715f406c8ced0e2610944cc4713853e113423587090cbe41941a9897481b3051c06c829d0eaa1e4c82984a50e251e4e2128429084e2a1c47c8fb706a609c44ef475581b21d54225846b0f231c2432f86ff094a0b1a3aac0d9028e409c2dbc099152d051e2be844d053e1e4c3aa876b08d61bfc3848e4b0cbe04ac0718ab720ca051c2ef89850b6e25da0a3c5df08c6051c4c247558afa1e4c3c8829f0eaa109c47b905303923edc4aa827101062c8c4ee47558afa11343aa47938f261e542be829f1f6e11b4137827304e209d437f891f12de22e47258083156e059c069897a8f2b15f40e590528f271e442be844d084a11ac37f8e4b156e260c2d882b7053e1134212846b0e12197c83286ff1c9604ac071875312e91e462be844d084a1d5623587090cbe1d523c7c28d047a07ea2bec0d9131d) (q (ReplayFast.packedGroup 6 0x8a4237806701f206a474e80be83530064114846f00de03e403381a9038b073414b8443056a0e941f685c71d8607741748fab0a4e09a427d80db0389073654280f7039a07863098ff483230a7c5068139889a2cf207bc5a5056a043c1478231032207542b384a9078e3bf400d80f702723af478e8017040e06140f841cd93ba184425b40f980de08a403380f90d1a2d7c29d825881f301bc114846f003203e404481cd04e2006411480671d3a27620e6c29f05861adc72581cd03533d2403e40f982fe020c14981a50a0e0a7c1ae8a82817f09cc138892a80cf11bc11480f9003201bc23181a90a4602fc033827304e20d4c4954067853e0b0c35b8e4b089a019a0e6cab7141902fe14b84430bde043c0bf8083039a06940b385170582117c15c840d04d607840fa80bf08360d34757800d01f60f9c36f8d348583020c0b386410e8e0b041dd8df4842b254c13982148a470064237829f089a148a10ac2151411098e14f8b3c835311bc114801900de098c044856512a209cc542845f0b6215ac0d4844d0c5e139a2b5c273053e3eda2b2c06f0452098c044846f00322544139858284c711bc07c801908c6190c6b9826308960a84291c767004229ba285ca3520e627e2275c27508520362264c0bf01c111be00c80f914610dce57589c6866f10a48394263946e0a7c3b5422981f233b20a3c633099103e600c80f9066e04c407c8229089601bc00c8cb50562392c7fb8ed104c21e0c50340f98262098c00c814720e6281c00c844d00de051c234870111e62b4c4ec855706c619d40a380f90c520dcc4ab40f98aae0d8c11782850cea118c31c84eb08fe0b6c82e866301f201ac0118a5086e709fc285426380de0064131846f0262026c1b9852314010dce1b9842911e5148e22588ef08522b4c23485e513a5098e00c813104c5142e08d80c50afe14e2131ca8108da1bfc72587411f1a2b2c0718263013616141c68a0684c723cc13189d886e70ab46ce83730ca913ae7278955115e254c7c085ff12550bce49e82f308921be4511439b873a1baa179ca150826235a162c2d51f99096614980831cd6148c0e6c29302fe020c28f40db81b603540aec09d013e005a00cc425089a11a400c844d0a161bfc72580679da201f200cc44d084a0064234405d81121c1a00cc067053e113403786ff0e12392c32f8e41025a419407180910d3200642d284a912620734162401980de142c2268067053e1bfc725812d01221a6472080e3056a043c00c846304b20a5c17981d51dfa01740ae864085e701bc37f8067089a0a7c725812d01221a64384865f20ca10944988273003909b66ba892084b3113414f86ff1c9604b40488699084a118c3218d730c221592033c50b05e6006422680670b1901762218f7305d20172033c06f0dfe184414b84430bde0ad408783a5148a11fc1cd853b0a020d34033825904d9022615a810f02fe1a6423d8089013a027c2ce42f3889a142c00c806f09d619ec36d86ff0b4a113421283ed08ce28ec383856b1496117c5af852f05e51c1e149817f010639ac28f852309f63fea33dc44d003201bc33d86db83fe28ea33dc67b0dfd13ae285801900de118c3218d7304f21bfc3808e4f09d601bc33dc69d0c0f11342d1c467148615ae37c89408acb0074010827312d913ae15a810f149613ac125894502fe2aec0f881228a17006467644a9846234e2206c2b908be3e1430f85a70a7a05fc14a826b0e0e34ea135c295057205fc135840d00e6141c33d860d037a05442b5810084d70ae40bf85a30cf605443ae4019826200620d0c6ff0e02392c33a8ed115d619e4493417b95d619e449a4019803205ec03781e70342403c55941a18342403c48a41a1a01e113415881a11c963fdc76882610f06288a0d0c4250ce62bac33c89f50aca259a0cccaeb0cf224ca00cc17b084a00640cc81a104d60d5c3c5426ba0e6237a0d0c91520c6245a0ccc06f04f2184437f4019889a05ec03784250a1600640d0907308d21c0433a81988343113421281a120c611a438086750cf225a20d0c44d084a1cd423487010cea19e44b6878112690066226806f056210940bf86db0f2a17bc0d084690e06196400c84a900022e2462f8507166a3d7401e40198562117c31480190c3e14f42c285a70c0d0686212879715d60684075846f04d5068651389c10c5206823cbc44d0ce6392c7688a208f2b01bc36d842520e6288a39ac44d15a51b6e0bf8287056210942ab86db20c61a6404f832d08f6073c0ed803d033e05242aa89f68db7113421284690e0219d457589f48a171134158842504f21bfc3808e4b0e823fdc33a8ed11f1a2b2c0bf8aeb0cf2038c2c28931071a24f213cc44d0b1905ee13c806f02f6079c226850b0db6392c768836104663f3448b46db8e6a1b6a285c1e7056205fc48b844d1fee1bfc0ff88fe82f70a0c20981e7056211342858969009a3fdc0bd8261127a1e0e1198b9a809b0a0c212804c8a1711340f382871ce23f2c38081ff152d12a637f87011c9619d47688aeb138909e603784a90a161b0c13c46db849622ca361ce670826109420f90730e0224c4077893c8a17107c14387011ce21094839850b000208bc1b0450b883e1c047278f81119d12a62548425050e1134237846b0e0239c448944a99226104c4b2427991fe142c45941a188be) (ReplayFast.packedGroup 6 0x29d483086ff0e02392c33a80670252070c04882bb087610542a68f7f0ad215ec34c867d05d2024a0ffc1ff19d9092682b8a308453415c4e341ff803200ac53a81dd045e075414288f720c21c045418ac711e5077647b8019005629d483087010cea23dc4798aeb13b101760158a8500ba00ac00c8a75140e036622582a70b2607741ff899480bb096402e80d9049200ac51880cf00561a5c4ec40d98492036402e82590056112c0ff8229018a03b415686d083ff03e421488e30d2e232a06cc05d04b200ac00c84630c82182c06c842911c623d42df88ca81b341840ff86e101b108c621d857f1d19017612c802b00320174165802b201e08c2165ca030136403c53b405d82620964015805d11e60b0621480f880bb00ac22580190e1623c402e8ff114ed09660158259084e2a0a12cc0f9049300ac00c8a74848b0a942c78a4c84632f3c73f8a0883bb2b0c07881dc83ff07fc83084ff0e12162432f8ff513b507fe4ea81fb84e214220f8c131145d06660c2801681b30dcc471406f846217fa02ec2ad1f362b4c4ca8b27140609144ea404d819a3b6a015c04d084a00640cc805d00de00ac212844d01b211a4384865f12ba09cc3c640d9889a0a5c087808303fe059c37f87091c96197c06c80890ba60a7c5b99065156e26ea06cc44d03fe1bfc72586ad134901be026806f04e6109406c406f80de013400c8425005625840c8c44d0e2501be03782c1009901be02e804d03320064212844d00de064412c853b0ca1064638989a680df0a7422680210ec22a3202ec04d057a33b2026c425009a1864037805d009a033e0ea80dd094e2c8a026c04d19d90176026805d0c0d01360cc806f00ba013413c813103320acc067817b8c5a1c72067c425088e11a43808e4f0cea033c33c817b04960e14481417b8df22452067c8b312ce1b0c4b2404d80de01740cc8279033200640988285009a11340ff87010cea393c42080cf0cf2092c48540cf91622584361895e80df0664037813102f6064406781cd852e0b2a067c0cf139106a60b380c51fcd033e212880b0492111c23486ff1c9604a407687030cb219bc38086d9102a28ec5208347012e02543a18fe702160e741d080c5019e0d4c0b386530ab201ac36685c51e1e0d6a0c8c17b00ba01bc09884470b4505ee00c806f026228f2037c463026e01740cc801900de403c173823b078e111c2128469051618a40bd819111821bfc725812901220d7437e41a182e235f20c8c42500cd05ee212844708d21c0433a867915d624c2037c01903320f1c2238425101611a438086751c9e05ec37f824920e61b7403788ff068e0e1437582f30c5a16841198ec70a5e0dec1e58df882f705ec57583690cd101be00c83c7084a111c23487010cea06440d4842500de1b0c0bd4191884a11a40d087011c9e19d40e6838520e606420e6c4250f0e05ec48141a99c9e19d40fd88cf1f02244a02ec1a90c8a01740d48ced02620e340e681f1059d07360e6838d8332006402682798c52182a0d4c05d0352109483989fc835301740d48279084a111c23486ff1c960a1c0cc82cf0c5204a40488f6906bb14ec29e8156859f109422384690e0219d437f8e4b101641cc094824101221ddc035811d06c109e600c844d026210942c686ff0e02392c33a8ed10bed06a602e8019039a06a20fdc9f5075e24520e6c42500ce0b3a0d4c13104f2109422681a8809b113402641a98dfe1c047258675071a073202ec1990be2118c02e81a90aae35540878136835306a400c835c835304c402e81a9045e06641738425088e11a43808067118208bc14681fb135d06a602e822f033204c4173827900321c04146890903f62a8a02ec1a900ba06a400c83c70332109422384690dfe392c0bf82b71dda04a21e3c44d0b1a1c0433a8634835300640d4813106bb0d742128067131d0d764c6844d0b1a1bb437f41a9803206a4212844708d2019c380867507c506a613c86ff0e02392c33a842503520e141ae41a9889a10940d4838d9af20d7647d8aeb13c10d4e21e83c4803b1134139829f00390b06212802a84d70a7c832419984d6066400c8425154a00ae223802b08d109ae1a9826a83a7074c35e426b85820664225801904d61e144ae426b84d61afa160c2c10332109400c80f90c8a0d74267890886bb109435f86b515790b060cc801905820d4e21280f8858327ac150844b084a09c400e426b8d6a07fe0ff8a8a845315cc250420781da042a0eec5931ed506660cc81dd026229120eec1dd0032109407c8a3c83bb04c40cc41cd9da225fa0ccc199148a006448b8425089a2a9423486ff1c9607340ee41f180020b5430541dd960228920e6c425089a11a4380867515d619e40e689f70aae25a20e6c425154a019c4d841998032118c09b842501f224240e681dd0896109423486ff0e020b147e6869d0cea1e6c0cc41dd884a26942258469207a36d438080e30b0a19d41c68634809b286c7688e4b1546013448441cd884a07168398a1a835325c43ec88bc83331094575867912be24bc7cd822f1275064646f86f9115903e6156880a81df403c09b406f884a01bc55a87010cea19e40cc88e701de25aa037c63d154d019e154880a8033019c114806f00322d7c1d2843d07da02bc1de401981f201bc114806708de00640e281a912ae09cc0c841a98032))) (q (q (ReplayFast.packedGroup 6 0x3fdc7e0414191b608b44884127821202240678083026218a42068a19024e050c066907f058a2812093c90f11b616ec48341098106022415880cf066e04245e189f08213033c041813101120cdc158817f0d32027c196847b039e0a5410a803d033e05245e1891114fe10b42aa40898106403c4f680890212106c55441098112042404181311356244453f8a1f1aca10b40e8891104f62bac07586731c96050409341098112020c0988357143224344f680cd058a0422044c35301122ab2091caeb0cee1a94066827b019e0a542f7855503d205242ac819f087601fc2648e888113020c0989063121a27b406680890213265c0d98a72811310b40c78a9c810728fc09b8109038e033c04481e113da033c041817f024605240b380c504e207440f286a31f8907860f789bd03c2287a0e3c0cf021205fc091814901120a7c0418167018a0d741b487470ab207ac0e34369819e020c0b3817f0572036c0dd435d821e0a544de8271058607ac35c85590d461d1c0f281cf0ba504260848a3e85cf10843018502821327b41738109167e0d72084c0cf05ce020c0b380c504e22cfc83286bb0cde0e34075810884b30a7c12c906483d709c40f582c285cf0d4c173435d94f627b42ad890c85cf28fc173829f06d20d7445f855b12e50d764f6829f04e20d742ad88fc85cf033c0418167018a1b8c54e8443021e0a7c173845f1ae611fc1d28fa50a8613841f380e30da2115c547436994d2275c1b4899685cf27c44d5827106f50b16216804c847702747d0422d8a82243a0d4c0f10351071e4f7809b13e104f60bc8366819f08ec55680cf147e071c09e80cf147e07541178230838f287480781b981362aa209ec0cf147e0b9c09e8a1d13da08ec2a08aac827b033c51f82af202627b44b1823b155a0a2c098890d019a0ab422c8217153a10ec7bb81b9135204f43048f7f0ab213142b48f7b0d42392c095812d01c60244490867d045a09a209ec5bd05aa0b1433986a10cf23dec53d85591df204f420041b9838e06e220dc541143908ee0678a3f04760b9e8078aa88477033c51f86290c1616f44b180cf147e04c4486827f13da404c173823b20c6033454e80ed042e091c084867103c90f8e1fc8464835303345b6858f089e01340d4866a845b16cc11643a1819a33a20c7c0ed0099033e1d08833019e0f8c55682a113da41941f18aad0c26063a1f1c96304e60f8c20d8a1c884719bc38a441b951e115c13143e392c6063c547845704e62ddc14f8a9d0b621e3427386b701c6392c4ce838486e70f8c2a985150a3615a40808236831f258c4d48373053a063c5b789a888070294055861d087e15fc06f8ebe8803128c6ab43e3960a154c2ba857b0a7a08da128c6d70201050e22985f482430ae43128fe307c6050c12884010202048400d44018c4a158c75a43e3893614f438d43cb8a2a146c04741b983722a3a1e3c6b7080240b21d0c29f12c6287413986c7151d0e364c0835d141d0e1615a826c806b0a5c2218f7500690dee1ae8a8e86e707244b1436984e20d763b1878c86b7244401388fc8487090c16143539352009c54741ef8c4a0ae40f784051f0a187c29d856e866f05fc15c82950d32029404f87390a3e17cc080865082831004095413f827e050434a4291852204ea179c44f068e0e0c41742e988b217b41cd8ade859f0a0c36742cb8cbe100a153c689080507fe0ff820a84b3129435b41eb9cbe07aa124c08f0c45091621690488027162c0094229852a1474260860c83ff193c0ff421582fe0ad43a641ff89c206fa0f8c34509ba0cfa0e1c003014106c63b782610e2d067607185b1093d04e62cf835081df038c24f404d809a2baa05fc05d01de04e40ce8193017e00ac00c81c3170e03b40d881f11646020c0ee821483e3077451941b193f22ddc3718273018a06c449b41c3940628bc14d844d167a09cc5918083129d06a61ff8660833b33b40c9c0ef027209e402e413981de02fc0158019035206741478139088e142c14f819320e62cf437184230e66031436a41938326282a09cca79140628bc14f8277027106a6098819d91ee00ac05f9073140d03be0ce80bf00ba00ac00c800f01de0a5c2218131038618940d480ed1a4a13d468741c3805602fc00c81a901da070c4db89db03bb09141ff907283871a5c4fc85bb146506a650189d5145e03ac226827109cd03be05f80190056118c07781a9088e07740e1907f15a623520eec9b7066e232a0e1c0cd11aa16ec47a41a991e21cd44ea419d83ba02fc00c802b033a06a409886970a1506a64db87ed13b9067653c8a0313aa09f4075844d09ce07c20a5c427201502fe05f81c3019e11340ff802b0eaa28c205fc0190056070c11481ff14ea03b4223819d0296022405f846c833b006401581c3045207fc53a80ed088e06743418e4b0cde1bfc23681a9017f119c05f84e68353020c0d4419da0ae40d44d1414b803200ac0e1822903fe29d437f8e4b20ae271c381866f1fce03140b380830162067449f846702960bba114c1c3005600640988a750452006401581c314ea04c483086ff1c960922114c427146a1a5c4ee41ff8262070e0ff8463038604dc02e862906c5070e01588f30056006421481c304b2418437f87011c9619d4575822884b313ac51741c3885207fc02e82b70be200ac00c86290516) (ReplayFast.packedGroup 6 0x1ec1428051010203d42138127122e2a9455a90730e0201bc5124127884e03e44848127038903d6551891505822aca040c1e30032008c03d8051089a03d45598917084e020207ac02300a20ab407a8427028241cc593876d06c10506213844d0101049e14281ea81eb113448a8967024e1a0433a8141055d020621c86491db901ee158817a80a302fc3698023028e33b2011c0bf00460144251807b015a02cc34782d880f7014401184a302d501460f180190046118c369813700f60ac414282d703fa003c188860b00d2033c07a8081072a014461081f9034101460f180190046118c369813705620a1416b81fd00d201ec0078311019e01441ab816a80a3078c00c802308c61b4c09b807b05620a1416b81fd001e0c443058069019e03d40bc80a50352014207ac3951daa0d9c05a83490a4a12fc04f8491062501ee15a8285045e0b5a03ac69300e9008e36984630c96078c00c813701ea01ec16a802281af027c39c402383aa0ac4142806901ae0bfc30a85a90b5e012c0bc8023002e054c049407b88c61b4c09b80f503aa0b54118863880d3061404e834b00f601a208cc09f1e4503d623186d3026e0b5416280f507f6128c62d80ad016608b207ac17d0b020b140f1801908c61b4c09b828505620b54007836b089a09e418883950332061c25f8f3d06ce0314035811907fe109c214821511be03d448c411988d21c0433a811906a5066605380590331061e23186d303c204da0bec4630da604dc0f18019050a0ac416a82c5001e0dac13c8311054e061c1fd84a303b2078c00c84630da604dc1588c5b014e02b4059817d06cd061e11d8395019e06f40c381d983b22d8a0dec4ef17c2126c29285aa830f0d141dd81d9037a081476c81871e0a0d9a162c1e30032118c3698137050a0ac416a836b058a160477c84a306010d4e839836086030c040568c40858b0d7416283b706a50dae325863904623d44283807304c23c8c04e809f08050da60e08f0c858b0ae430a85a705890d7629e85ad05f10d6e71f853e83fb3be40fe8f2e83f33e0c0fc435797aa0ddc6a284bf0b56187a1a9c10105f10c06620837901661a3a16cc77f06020b6219bc3f918210c0621b877e85bf0e5419e41f9887207b40fc801106560f1216dcf9902350b1613481bc857702b434741a18342374a0b5cbf902d62b3c6ea4199837606641308fac834306846434199833206ea157c27f0852046a0d4c1a9037d0a9e08083a7054d076613081d9020206f2153c3b91c2a0402116cc5b0d1e05a20f0c2d5188106a60dd849d1cea1384134417d86023ca2091c17f051a2eaa07fccd91c3e0dc471340dd854e048a00cc01903c2079406e80ff02fa157207fc2a900ce268c34387490852109c05f80dd028e21441e481310352247206ec0bf050a019c213842901ba08bc0be8f670afe1b4c48a40dd80ce10a421380bf01fe182c314822d07a20372116c2a913461a1c3a4806708520f240d488e103ba246a07fc13111be077448c40dd8dea0374142860b0afe15dc16a815901fd070e322813682fb0314154844701da1b42015c34f005500660f281e1003205f421482a90caa0264545417d82622422096c917004e23fa00cc01903c1049e0958ed101c616d4511401983ca04c41168019084e0aa4226865508d2026437f8701058a0a1415781d5045e2e6c5638904803304c4093812d01322a541e88018824f04b404c8127085223fa093d073089a11a437f82a911fe2a5c4ac8a110bda05f413f82af045e049a096c44d055204b434387490caa10a40e18916845b04c411682a9057602642138b2701c60b6c162d07314210aee21382a90ca908b600c845f059a08b42148914845b006422f82cd05522c9c32a907301c6026416d8a14842b109c30241ef9af223fa0f5c06f05bd07964ba81e503c2064c0a38851026226bc213844d08d207ac38086ff046a0a1415781d500de2e6c46341eb884e1e4a0f2c1e1135a118c0f281ef0c720d8c09881ea83df064c1e8844d026215fc0f582af03aa08bc29c80c5118210a423486ff0e022e6c33a9055124907ae0f584290f2507ae45b809b118d079609881eb083e1c042139073050a260c0ea822f03c907ae13c89ae83cb2b1c46041dd81da07720f0c0bf0da633b20a3c43f028d07461bc836d1881071e29b8a3a83872e8c47f4141818a05020dcc1c9116506ce1ca83d883530d8456189088293109c21488d28287166c7e941418af23bda097c29f06d5049e5c68b9a82470aa40974109998e31fa027c04f01f9041e00281c2819f016c02c8016811b38747178cd707b63892041c0cf010614847a880cf0106023445d82d5019e020c0468295010e1484735837f17961514098810702460e840844123819e0a540468083010e1484735837f179615146b883bb1be5041e4f18973004e27c2046c0cf0106023409b408980fe2cb2041c0830c16022408386330c5228740dc8aac820f033c04181d5011208bc15782950afe041c7a8410986b622fa044c1370106191406740838106403c04180cf01120a540848123137a27bc04d89f10c5210344f4858f0432073c15d84150ba5048e09381090106022415880cf02fe04c40a081230286150453e842d1fb23f02091c08301120ac4067817f02622abc53f8a1f152206a421681d102462a7a0a1ca05085a)) (q (ReplayFast.packedGroup 6 0x17400c84630c82290c01bc08500d2084408a81ab01ea2b8c7b98167099615641dd80db008a00dc03ace0d1956193466c805f005201d40b14035812a00d4004805d092e290c042857107c6025a01ac0950d4e0004015800900ba00640d584630c8205ec5718f73117603d414b80350ab2132c03480850d5e01141dd8037195635f43268e0d005212f4178405180122a9200cc01903ca1134569805100322302028c01900a2079422680bf026201e406a80af025209ac35f86b508da055c4cf41298262263a06ac13103ca00244c6827107121d2a03cc1e50d2e263a028c019001226c200cc44d05520354213807900320a0c09481271b3a11a48398db50caa031c37f8701036a0142094c0190372035200cc079004e00644f280d500f2002413e812d084e009c0988141147501e606a8427003201e41418121019a049a03cc00900f2245a090c00913ed035606a81210032009c39a89e48243035421482a9089a0064155800915a6279a06ac0d5001204b206ac079004e006406a89e5152a02fc0428167018a0aa422682710f22408404886e7029211b206ac027026202fc06a8121015e071c04b8eb11ef904860988a3881ab04c407681c7173d01e60988019001201e44fb82a9089a002413885b7204102be0428395015d0256098807980122912033c42708961732011c75907c10026000800913ca112401180670e2627d2033c0230012019c27588ce80cf02fc033800913ca1124011817d126209cc08a829f16ee139c1318fb713d6038c1b0838708be16c436f89ce8047002401189c880cf00240f28067003201e4226829d004227d203cc07900ce006400481e5126214ac4f24079817e006400481e513ca35e472586ff08da0e042a440678012008c00c89c8805b088c51e4009805a019c0c880bf012a0734004807880cf025405f80670013167c22f810f0be20e9475183ed07ba0d241a587690012011427089430d5d019e0338023147a008c13e8427012a418438087031c9e19bc2fd85591fce081c0628057161e28a2033c095039a019a04ac463004604dc04a8121017e0a5c22686af018a15dc042907f0252035414b85770116043c01185f1147a117c1d28ea306920d2c0fa80170ed20eec3598ae300fa11fc3ac86d7043a0f9a094d07f017e008c7f380ed042e19ac336866f0482091c1548e4b0de21a8c38181e902524184236855907fe025c1e983d5029a0dc42c2841113f6262c1288eae812b09c405f8121010a0a5c35780c5053e02547db86e7012205261c086e4815f05341a580ae824305240908191004629020a4c5e3024301e4033802d053e09c47db8381017e117c08785f11d460d2c0bc80af9e5e0fac1af80cf0e7e011203cc07900cd021e25880db0d3101e634b8aa280cf008c521402d99da008e03380bf026200b4043802306fe02bc03c8121029241cc4df4079810e05fc14381a50a32147c159862d00f2187c20284111f6a0d92090c02d017e0dfc0d0411783862452057c2b302a614f40db402d817e019c0988001015e18a4166812108be045c01688d1119a07741b988c8805b019c05f80af0c520b3422f8117000210a4016907306e626ea016c42900ce02fc057828b0c52048472b8117087e153428a8001156a1c0c32c802d20e60dcc4e04117822e02ba016c5590c5217042c2906d0a7a00b208bc0bf059a117c2228067024218a40988ad31212244c0ee8192815f000409881bd022e05240d48067017e079c3168131119e27ac3bc880b054a049c4df8439018a3f7c763840f015e0f120d4c1a9022f06f40f3844d0262045c2138469017e04c40de81e70c5a000437f87011c9619d41d7890911662c041b082331e623eea08bc915022e2a8a0dec001017e04c40d081bd13ea0e044678fa7083d06f60d08001026205240de8001017e04c446789310ef2113420f812720e21c0406285590cea393c82e840b0bf906f60d081a9800227d20c9c37306c1054e0bf82871cf23a7c20c406782a6064c0f280bf02620064166845f13d6233c21480668327064c0a982cd08be06a40988909201e054c0c986290516395c28d8515117606a40a981310c52230448988b311fe0aa40ee8d7901320d8434282370d3614bc1d541a982a6064c166844515a5054e00c81a903ca04c40a482a902a619520d4c131035206f40d081e7121106860de81a10262070e2f18912837b06840dcc0cd04fa109c09341a18e6a06820d4c131022e06a42138067118106a608b81a1826224520ccc6750ddd061e2ac8f7a8087029c0214185829a0fe41a48145081105f60438521052a39aa0bdc6971cfe291a04bc097147505e654a838714c5055e1c3899282a702644f24097870e28a2009c9f71392004c4df4095889a0a7c810400b80160dd404b80950dd6194c1e6854f0745051e2278f3e824701fc091401983c600620a0c29d0ac1044608883ac824f113416d41198a22290a07ac2971ee614540ab4081855a17b42148aef08d61d7c37f870106ea0e6c167407b8ce619d46e18e4b0e821332037c1b91181008e2f882b917120a3404380231d3e174a011c08700d2048c08c80168003118c0f18019004602fc0e1828d02fe0ac400080871d3e07ca028c4d11c9e151c2a58e4f0bd60a0c334854705ee1a5425a84f903a5008e05f86d308c604dc0f180190046) (ReplayFast.packedGroup 6 0x1f421880e308ae3d0c368411180fa03c4218845d02223d5424585b1074a3a5c1df4111886211742f88d351d2a11fc24d85ad022203ec24f40f181e204aa093c13311e503c653a807d04ae281c078843109560e640078a4f024e29ac17a8d1a825729d408f806e8253117412d817f03061d6c78c412784163d2c2708350824316f4037411f84ea2dda037c06f0106191c05f406f80de0d8408f858f20ae392c10c86b70335047e099891280df04cc489829f20ae392c34386b70e923d6c48b806f0bbe2452037c431056e11742f880ed053e0954313813b0bba187c172826f04a616140978a4d00de0e741b984210a02248208ec083017d045e21a86c4822b10d42e841098af2394207cc0cd002503be084895d010e114c07c88b3022a250414f80ed01de004c7b889671e1615e41704115810e18dc07c80ef00260a1411a811505320b5a08ac08701f203bc0098f7112ce08d44ae80ed116604242298f0b018a15740078d0a82130fdc04340f98266021a077c3f711660334077895d01ea25a4156845901f23c2c1a1896681f3038c075849f0b4a24f207ac3a508b610c4315859f02723e1c24584e104ba0ef47d2814481df22cc066845301de25a412b907f127903be07688b309ae108c34140e981d60b1c1e3908081cb124410940db9d360d6a06cc8b31e8223ca01cc2650072081204ac0bf00f602360098e6700e9014622b812a808b02046bc808480330c9406c4013802602340284013808a233c04689c9053e02540098481003227ac22980ed13461a0c33786f307ee0fd44f989cf0cba27dc08580db137e003c11c858f1a120c7c1eb40db812a2b042c2814713c9006604a8013090211da009c095011a272402288cf086200644f58477074a0e5c4ec89e508ae004c4fb8d73137e3b4434086751e8606ba009c095003227ac23b89e5072e27641a380ab011a0114467860f01b624c402e89f50026009c4ba4013808a233c3a88699002627ca06dc045119e2764216809508b619e41748672803302542188045119e02344e4829f1346392c35b8019099e27da00cc08d13920a7c04a89a30d0a196c22e848707320e5c4e789d913ca0bcc00c852f040225d2046c13501290006000808c8107000404140d980021a2a06ac001202503460008b66819700041ed40c980023a12063c001071502fe0008aaa817700041c840af80020e3a04cc0011539025e0008a3e812b00044f6408b800227c2043c00112c502160008a8e810300044d4407d800229ea03dc001121901e60008a1c80eb0004554407180022ab2036c001156101a60008a5c80cf000452f405d855a11640fb87450d022b2c095858501dd014600089ed026600044e489ed119e09d45bb878d13d61adc35c845b07d20e9456f81f713ee189c4fa4045800204cc4f640238b62008a01bc4350c62121a01ac2b91e3100b6127870e8057130c27840218ca61ba200ec42f00e2092c39e82c91e86047a00cc4531af20d1c17a838301320df2005c1090016388c1928e0a80170ca48254009838e263a000c001005a112c015801d085202fc004801901f2002c7e587d313d624c421c80bb13ca273c010838713e60fb4040400b805a112c00e8429017e002400c81ab13ea05f4498827f13ca01ec157811d0196031c0058cb4805b0024090402b803a002427589c880430a04156844b0bda107c6ce8995164e19541e786ff0a6a14c42c380e506ea143c360869f0dd5007600e88cf001300ac05f801d089a00240168021006a109c46f80d920fe157c48580c51c963cbc37f890309aa23b201ac353005b113400c81ab085209ec093846901a2032437f870100160662015c00908962b4c015400b8e82392c2f682ad0d223e347be8acb027e002a015c01900560084004844b003a00d41198fcd0dfe00b423440358042007408b402b8042002400e802b03f600b621389148043008405f801902fa002400e86110d421bfc23688b3121223fc1c3803511d500860048021201e007473f8912805700744724021803a33b2004c7350012245c00ec02b00420004016801d084e27d2016c02d00420004498402d80ce00ac004805d010a00640108441000212c4043804501b6141c02881bf084e14bc5e089c28057019c00c8001004200b403482731e9226fc225800900ba02140b380db018a0a5c2bb81310056118c01b86411d86145403686a90e461bea034c00900ba05f449840678012008400089f680a300b40108001157a1c04727814b20e6270a00ec01d005b000409889c9004300b4138844d04c601f401682710f1a1adc3a0844d00423db42c2874b0a5e0a7c00c9021012239142734021805a09c4226829f2042024427380e304c61a5c00480190042014451282b50b4a09b2010c00900ba021400c844d005a09c414f902101221e3435f86b509ce03a41318697057a00ac08a81ab08c6190402880af004211b40bc80f502ce2b8c7b984cb0ab20eec03a402d826200b201acf2f1df203140c3402d812a00d4033827d1482109c225800900ba11a43808e4f0bf615640348441005901a601a842701f20252022c2931cd500d601a8a43001201740428167018a0254225907f00f900d601a800900ba006403c8a43010a01a414b808b0aee059c2b88ec3008a145403686d7003628f41f68759061212ba03cc02b0012)))) (q (q (q (ReplayFast.packedGroup 6 0x1a422e861f0b0a03342ed86e313fe35cc52b40718cea1ae439d400380062992037c00314ca01a409982b900d21174475827500de189c2ee82910c42187c4a4892909be14ec14f84570aea098c2ad89ff0796251a037c06f0d721cec475406f91d609d4034806f129a009c4e88a5508ae098c34b89ff09ce067452c406f8cea252c0138fc7139d007e00f86b8800701a42308069000629840338a5708b6133c35b83e9203d019e32e806e8007019c531800300d1019e13b807100d204cc02e88ea803f295c0fb8a6280070af47b8801314520fdc3188f91003e0d0c03388eb0ae20a8452b906f085a000c1cb8dac80e32ddc52b406794b601c44758067023e28aa033c13500cd01c60998066808b101c6ac40438086348468983191a31007e47584e3008a3d941cb801f04ae27fc1518f7100e224a409289cc80e310d412b89ff0ae218241278f191f0e161452b80ef0392114200fc01f1451011627180ab13260ae47908498807b116c00340398c2a0edc0804027824617c415c8b8902ba3b7a003c00700f203ac1528039004e021408e84570afa00f2013c01300720114142811d000e01e40138235054a04c403d828301161a045dd89a300e2079c04c4045800e03ac03c4027808a026403a8285000e01e404d807108be0acc04380810b0a187c098807b05aa022c0134087823a0a0c01e40278d02009a040c11d026201ec217800700f2026c038828501061cb43ab8559018a020433a8e4f11d217f403585070116021c106808d1e9a0342046c2b3050a3a7c5c8815105aa097a043c50700d6001c03c82a5023a17ac0e781a7049a0634043408b823a10bc72785fd0cea23a40038079054a17ac56381cf049a06343c480868103001c03c866d0d561cac085821b02de170a022c075000e01e41e4858f001e0a944d18e990d0619bc32c810b02ee170a01cc097008a00e435b4045823a001c28680788073001c03c8e4b004f03547684007804e004c003809704e2035c01c4007808a01c422c800701020aa4013813100f6047400983e50071011608e8027026201ec21780070102004c045807503ce1c7c04c4027808a04dc0228097012a01d408e8277004e2ddc04c40278126023403880f70102009c042409581060252046c28f021e29442d88d46808b020c0464039823a004c05e8131007201ec7e386731c96011205ec11d002609f40418097017a025c14f809300e218fc1218db304b20202049c0df023a02fc041863f012502fe05f809701bf08cc03a808b8106022a05fc11d04ee02fc06bc0e309ce035622b8084817f047404180bd84ee0af45bb81950131025604580bf0b7a190c049c09704ee2ddc3c680990d6e35cc0388e4b0c220112045c08d0116004a046c13100f600e411781d5050a02fc56386810089022e05f8e670079010e0888323063a344201cc135000f04c40458007023a01ec7e58070800f00e40468233000e173c0218db31bee05dc0b98c6b06da3572021c039000e02342e785a50b960554021408d8072020c04a408b823a001c01c85b1026201ec2178013031e0262021c1750166010a003c1350106001c05f406d886a020a025c13b188e059414440078096001c11980390119001e01c8013026a020c0038039009601b415a80bf01aa10bc7e385550ce6073c1238e4b044e268c07180991f1a0be4038406d826a020c7488287014a39ac28380cd073e02fa025c135007b04c403d4007856a1cc46a3803d05a6001a01ec2b51eb9001e6a3804b000e00f40368135010600e415a8d470376029c2498c411e5a0344634406d9242012c003803d026a020c01c80ab027a13dc0e8403d826a020c29782b5026200e40bf803d1cd6147c76f850702c20244788807b011601b2025c2b5009609840ed815d0375010e06a804280970ad4112403985fe00e409a808306c608bc15a8bf500961854049872f0c72172462040938c2a020c2d2863880970754117803901be137c2d9804b017900e611782850aae0ad417f80f3050a075417f822f0412154475e8039056a024c13480d7037503ce0ea85b306d22fd206fc1d5045e012c14282b501e60754117804b056a08ec05e80df0eb103ce01c871104123af4107856d012502ee1aa80f30e1a02ea09dc2d11b1104e628d83b2825b0a3409681a281130a34044814f025b06c40cf408b8ee2022a095c4ef03e2128a093c0ed181a268a004c0091489023e15b808f0ea61762090c2b7049103260648321091e185a088cd211a3a0c5c68a40f18bce0b8c2f440c986420324192831718f50326639831f1bfd01f6133847c808f23944898121121100de03e8003026a28c2001c07d000600dc13a83e916ee29d201bc8f3026601f2001c07d00062a1453580370732011c53a845b01e22a04064812681e3000c5428a6b00fa00dc1cc804714ea0e94218873702662a0c02e88f2808f293c22a807d01da415c17a86830eca1bcc541866707a610d4540839d0e6d00de0018a8500fa011c09988f301922a0401b8a8300ba1d9426b8a7481931974267853314e9011e03e82a108b629d482b86870e923d6c5408765150618c42b88dac800701f402383990005011e03e80f10862117424380c90266177c47981f70d71000e03e80f1149e29ac1d2845d0222003400180470046281c09580eb00ae30e2095c29b074a) (ReplayFast.packedGroup 6 0x41404884dd09b206fc66080a9133d041602181151c4e0414251411581f6010c6e2816d1c45041602185e11bd5020e021800b010e13740418043001641ac04340fb808636546c8808b1b3603ec6c8808d061e313207dcd9101f601fc6c940fb8086365207acccb199e01fc66840cd817a0b0a059c1df05d603ea041c1331dae04ba021c0d1008604540598c570199010e08a84a30b9e034408280f50166020c021906a82af345c03f8d2282ab2a8c3718a4282a7007c0df861b005f06b401740f182660c3206ec00b02660374327806881bb000407080b520b6049406e40cd81e2373a043c0cd010e31c403f8c78810f0334043808d1bf9052e6e08dc500fe36e20a4c1491c0637f40428e0a8293052470980811c45052603f808b1c350356177807f1ad5001e06a8006828f1b2c00340a18142001a041c083000d02be0578006813f027c00341458e52001a084c109000d05062568006808b0114003413f8f92001a02ec05d000d04f620e8006827707dc00341378956001a09ac49f000d04ce23b80068263095c003412f8b72001a095c4e3000d04a683a8006824b0fa4003412387ee001a08fc3f5000d04761f78006823710c4003411988ba001a08bc627000d04561cc800682230e4c003410f8c56001a083c487000d0416242800681f311e400340f788ea001a07ac473000d03ce219800681e336e40018c5881df11c400340eb800e10cc26c82211c7e150a06dc0070866136406d40e98976001a070c133000d037e241800681bb0c3403440d78e4a001a055c0ad00c1012e02585e106721eaa04ac0ab012902c606380b081ab0e4c219833b090e02b42088e8a816302c470440838cfe195c0418e1e81a3120400340cd9c0631fc0418e1280cf15fc03340a19c9e092c05040c9819a0324046808b18cd03366ef8c63000637b2064cc6100fa378a063c0c700fe021c63a40c798fa023470040bf9282046401b40bd84ea09cc45940bb9bda377c0408de48163320c0418e188133134c1b780990129024e01f83710156024a057c04507bd0266770809881573b8404d40a183ee22ca017c02f135900460ea828d1d3e05fc0918cf3056a00440cf409f8e4e02e4741409d80f22a82016c25b1faa00b204dc315018d026618a80ae812f0c541764095862a0bf2049c31505f5000e1938002811b0c94001408b8646000a043c31f0005021618e800281070c6c00140818632000a03fc317000501f6194800280f31394001402388be008a03ac45701b9009619180ba8033009400c406588760192036c1150105019e08b808280c73dc4041404f885e0b3a01ac04d1212286c01a8a3c809b013c00340439e020e943bd4035800e117431582a500863e2401a8585009a004c01380ef0f920e5c02bcad7006d0136075804c8087001c22e862b01d6010c4cf87c908ae0e6476880030d06015c5a14043800e11743158043039603a41fb87c90026001c3158129051a18ac2bc8399016203c4817819e809b01341fe85da8087001c02181c901de013e1f880f4808709d40748fd7025e004c35b86b91c9619d47688d7907fa046c062800702122a2a006c5990e9d001626d8772800300040598083000201b414a830b0106000423980430afe00340418001072e04cc03685ef077e013c283851700e610841a68005002a0382027c06d0106000414a804e80870004041806d052a010c027c4851d01010e0418001001a18041cc8003074a0ea41da8103009e3b8a017c9a51362019c4c7400d81061204000c00d00a602040418133026a000424188bb07d2182c02380f900c500062a480010086020c23a800d015a01b414a85ef074a01f403a81a48003003400080c5010604d4040813300a6043479a8078800300042bf83c2800300340568043010611d403f84e3010204cc14a802f00020f0c2bd860102b6068a03fce9f00da0a542f7801507520b9a031c047006e004c21687748087020c036848708b60a54740851d008a22ec271800d015a04d4029808102662c4c305823f02b6067c0bf8545008e00dc009842d019a3e8c33b866f020a022c03d8daf01da072c4d2400180fe016c01881c1033e000c73b84a3010a05fc021854501160002006c08100da0034005822900c501962b48b1680c704ac005400d80da020c14a85ef001a02d424184711d021824283806300e60ec2006c00d013e02740418549010201b41f483f503fe01a411484ed09360d34238832d00da020c14a85ef0762021a006c08307d20fd4327806d01060a54006832d0bde0284032848308e20232006c06d00d208a404183f5010213b424d8549052a17bc006834d014a120c2388e9f011b0ec4304408b81da0e22043c4830c11021603f8ea1020d02067b280828017002c1a2800280f703b451e4079806e011c21681af023628f4120821680eb16e4300847680df015c001406986820324001c0031452007e09a8006800701e403a801f00d2000c22e86270c1601ec1c083971326004c01b8a5304e204bc074859700de295a03dc06900f2000c313829f00ea11dc09988eb04ea0afc35b8e4b1346295a03cc075003e298c4c9872114a501d600f81cb132501be2d889fe803f01a409988eb000601bc1398a5308ae01d4313801e80eb000c15c806900de09cc03a89cf0522007e5318647003e1e3203ac0030572)) (q (ReplayFast.packedGroup 6 0x10c31d814d082e005419e8303030900860428119023e0502001c017010a010c08f8065027207c400180ad0c02119200bc085023e005a00cc0e111fd005e021808500c202b400581f10252051c2ea8eaa802b047425f8335000a03a2007ce4b0e8200ec7b084d71361001e13a80168007000c0218045001e000c02180070086389c001c043004200ac001833b008600847158e091836306400c811d00b6016405680f901de03f46548015018200c41ac8421069e3e3c7164021815a00640168003023a0cec02c80a701fa009405b803f06e2032c7078cad00520d5402f80230042026a00cc0a7005a0064001833b015a00bc0218e2b1b9a05b46cc403180be00a425980431b9a025c36486650e3201dc0b981891c5a3d4c177402f808200941b880cb1c1e32b4014835500be024c011809b01ce00862468020804b336c6468025199900b600183330676010c70c8e011c420094016402b814e334a007c14502661cba003c003001e383401580af003202b40538007195603fc1aa8a66805b02b4653402b80060cbc19a800f815a389c7068e31004a32aa001c00f0006012402180f0801f00ac09180430946003a001c02b01a200b4017800300fa3822017cc83011631d2016c02f1906031c017802d191100be01780311c5500be0178031805a02c2017c08d00dd006600c80431a45006600c8d16805b04cc8354023807e0dc404a40198032008c01580ad192200b419a80251a4d00b600c80ad1922029c65884891a3d008e00c8381004601a4187805680470ccc19d8d1f1a4e032c65880250146324200ccc3b011a00646948023024600b41988d1f00aa026464c8d2a805b30ec693816f19fd008e6838c3b0702002c0818df51dd605c467b401b807a04740a0400f80a60522004c0850012003c06b40098086021400780090045005e1418a428013002404e802a8013005c03d8043015a0d9c76a833b01e61044083834909d203ac00482d500963c6c16e400980f6010c19d80f3015a3b542088107069213a400b802f06ce006c20b80eb003e0024000863b17ba093c12d802d0406067a004c525022e00246f9402f8086003c018802f005601ec01e80f3020e00140568f251da900c6017802b001e0b7a00bc085001e010c00b8023805e0cf200bc0430046005c05381be804712fc83b40178202036a007c085002e00c4007802309c200bc1bc814d08220d24248814102220b540258061082e03cc019860105b9012e0878121047900ce31d85d7066d008e042801700c200c40078111027206140118333023a32ec05a4023829a0d2c20884170222002c0a08b3706f20b5431d823d00b6008a018c4dd029a01841a484e9191d005e00b80ad010e021400b80ad0222002a00bc08509ba003c00b84ef061e012a00bc4c1097e051a007c085014a00c4088808309220c0c18385910066141c05c8073029a105c1a5801700163c9c0678fd103ae030c0078512802f12441818307006616440888123002e2b9c29680e501be01b200bc0b9029a0d2c20b850700e6007c11f823d029e144c10f8ecf002d00ce2c8811100c22dec195803302260d2c0ad8159002e07b40cb80c3001f087c0074083810a044404f80a50036131c03080830666021a04fc0f3013d029608880f309ba130c00d809f869238fc05c8ed48063021408880a501523104018809f19c23d6420b820281530aec00540a5810a0ccc06f877c813f044404f408781be05aa042c02f0055020e056800a8103010c08c810f027d01fe19f80868073034c01c407b897e02aa03cc11b023e041a037cc7500fa383a034cd230116349a02bc1571a3d014e06f805701be014c03f808b1c41015e09e806f1c5500be03d80df003e010c091811f015200bc305823f010602ea029c13d1c020214707402f823e048c021801f00f602a403c8081024a08ac029805700d23b541a4836701c200bc04784c521060314086866d0cea011c5b28154805f047c092812301de007c06f807b0102029c054802f008601e411585450e0a0e12017c04300f20b940174079847a01e405d402f837e00ba04ec12309450206021807b01be047c058407b80d2037c0218125023e193c05e80b480d3049408f8069014a037c07781231e963aec0a94069815202b4021806880f308f4041406f8102386202bc0df003e010c0918125023e015c04e84a300f629040378079190208ac690409d8946038400f8043008e09d47158b770139015e092812301aa015c00f80e1008e00dc05fc42d04ea1cec5bb85290d722a8c7278bb680af047c0378123003e02fc11f8125147a01ec520810b031601e43358a4500ae392c0138f61131d02fe08f81230946037c021811f017e032206ac123023e128c06f801f0086182c06e823f017d015e091811f0946037c021812500de015c63380bf810602f602480f080af038400f823f0c16124c05e80bf01b20a7c093805712b902f62518e388153048c08f84a28107020c03f808b1bd1020e6f180851bb90026070801f0c7600241c480010105024600f8a43017e0e7a041c0bd16ed00ae048802b0086020c053830f01e90246021800b00560fcc021800b0056029c66a808b199500ae0418043005605240248d3102d200ae041830f012200ac07d8043029602a40b28d628153010c0a58091005603ec0b280d48123) (ReplayFast.packedGroup 4 0x37c07b80050006007c01b8a3b147a2914216834705d219cc33c894100020174521400b800a007c021813314790026042804300f100160048003006e0a7c00f80e10ab6004c03881af018a1cec35b8e4b20ae00140848aa5026200d2002c003053e00dc2ad8013001201c433c873b0d721adc72590570016000400f80050f1e08f45598a23004e057c4d740058012000c14f80370ab6004c03886790e761ae435b8e4b20ae002c122806b035e0314000812d02a23a7c04480850086004400680bf134a047c002400d8002007c021800d0c7604ca006c1d5051a007c15b86f7172206043ac808e8017000c01b80e112ba25a4050806712cd00260428009023a00f42824009853e09d46af860f1c961d0425c800e800b072c6e24003800a007c0018a430012021408f81b28013001400f80e111c9001600280170a0e03cc07080850086047c001891504ee002c09b89171e9200240a183608017038448a801f008e04bc2ac85f90bbd001600180050042037c08c85f104ea005c283807300860f6414f8b770e762a8c35b812f1d46392c54a84c509fa01440fa80e3026900160028275010a010c08f83d916ee2a8a002c005015a0052002c009010a006c08e803d003e010c24a807f00160c1431d8005001a17540594015810a006c08e8017003e))) (q (q (ReplayFast.packedGroup 3 0x18c48a8123007a01342798916800b000c00f8085000a001c0768453001200dc51d8a45085a0d1c2f682ad09ae41bc3408687002619d435887490cf20e744a0800114863d6c7858a41018a046c08f83c08013000c00380ed000a007c0428043006e28ec08d811f026e04ac5208a431cce104c0098941004e263c6bc80750d020e740274007803e00240058043010a001451e811d0256001c521804d148228ec08d83a5009e007473386811282004c6bc8027131d00260058119000a000c00f8085008628b45178457023a01340958a331486399c4e3800902761a046bc8ed1131227e4013847f0122031401c400b8016) (ReplayFast.packedGroup 2 0xe9431d8adf00021adc0664007800a038400f88e5053e048c00380130102245c004803d0a664192004c0e1000a007c4728007002609c40044007800a038400f88e500c6245413b800700132ddc484400780060014070801f11ca018c48a8037009a001c48b839d08b2177c1658018800f0014070801f11ca)) (q (ReplayFast.packedGroup 1 0x1c4898047023a000409589150856177c2ca86b70d72004c72580a1004e07bc4604001800e0014070801f008e245c042811d007a239414f80430266) (ReplayFast.packedGroup 0 0x14001801f01c2021402188e5006e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24965 : (runProg 6 (evenMask 217) (s24965,get4 s24965 0) p24965).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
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
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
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
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h12 h15 h20 h28 h44 h56 h64 h72 h76 h79 h80 h83 h88 h98 h103 h106 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s24965 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4507,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1352,(R Z5672 u103 103),Z1352,Z1352⟩,⟨(R u45 Z2304 45),Z6586,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3195,(R (R Z7740 u64 64) u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u72 Z286 72),Z4688,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u29 Z1509 29),(R (R Z5811 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2479 80),Z6857,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3462⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z5169 u103 103),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨Z1791,(R Z6054 u88 88),Z1791,Z1791⟩,⟨(R u113 Z2719 113),(R (R Z7332 u28 28) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3759⟩,⟨⟨(R u93 Z1076 93),Z5527,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2030,(R Z6416 u83 83),Z2030,Z2030⟩,⟨(R u106 Z2992 106),(R (R (R Z7567 u28 28) u83 83) u88 88),(R u106 Z2992 106),(R u106 Z2992 106)⟩,Z4320⟩⟩,⟨⟨⟨Z35,Z4547,Z35,Z35⟩,⟨Z1396,(R (R Z5702 u56 56) u120 120),Z1396,Z1396⟩,⟨(R u109 Z2328 109),(R (R Z6650 u44 44) u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3261,(R Z7786 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4719 u56 56) u120 120),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1557 29),(R (R Z5857 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2514 113),(R Z6974 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3563⟩,⟨⟨(R u80 Z709 80),(R Z5423 u103 103),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1828,(R Z6120 u83 83),Z1828,Z1828⟩,⟨Z2780,Z7371,Z2780,Z2780⟩,Z3824⟩,⟨⟨(R Z1143 u88 88),(R Z5565 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z2096 45),(R (R Z6456 u88 88) u98 98),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z3032,(R (R (R Z7617 u44 44) u64 64) u83 83),Z3032,Z3032⟩,Z4370⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4590 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1468 29),(R (R Z5747 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2364 109),Z6798,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u65 Z447 65),(R (R Z5111 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5974,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2550 113),(R (R Z7100 u44 44) u83 83),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3619⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5460 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1867 u98 98),Z6200,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R Z2835 u120 120),(R (R Z7501 u28 28) u88 88),(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3880⟩,⟨⟨(R Z1198 u88 88),Z5595,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u106 Z2185 106),(R (R Z6494 u28 28) u98 98),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R Z7653 u44 44) u88 88),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩,Z4428⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4628 u103 103),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u93 Z1493 93),(R (R Z5783 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2433 u79 79) u103 103),(R (R Z6829 u28 28) u98 98),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,Z3341⟩,⟨⟨(R Z506 u76 76),Z5137,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6008,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2613 113),(R Z7203 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3684⟩,⟨⟨(R u20 Z946 20),Z5497,(R u20 Z946 20),(R u20 Z946 20)⟩,⟨Z1960,(R Z6356 u88 88),Z1960,Z1960⟩,⟨(R Z2970 u42 42),(R Z7523 u98 98),(R Z2970 u42 42),(R Z2970 u42 42)⟩,Z4146⟩,⟨⟨Z1304,(R Z5626 u103 103),Z1304,Z1304⟩,⟨Z2238,(R Z6546 u98 98),Z2238,Z2238⟩,⟨Z3096,(R (R (R Z7690 u28 28) u44 44) u98 98),Z3096,Z3096⟩,Z4463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4519,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1356,Z5677,Z1356,Z1356⟩,⟨(R u109 Z2315 109),(R Z6598 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3207,(R (R Z7747 u64 64) u98 98),Z3207,Z3207⟩⟩,⟨⟨Z290,(R (R Z4695 u56 56) u120 120),Z290,Z290⟩,⟨(R u93 Z1529 93),(R Z5823 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2490 49),(R Z6873 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3467⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R Z5179 u56 56) u120 120),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨Z1811,(R Z6064 u98 98),Z1811,Z1811⟩,⟨Z2742,(R Z7345 u28 28),Z2742,Z2742⟩,Z3764⟩,⟨⟨Z1095,Z5533,Z1095,Z1095⟩,⟨Z2041,(R Z6426 u83 83),Z2041,Z2041⟩,⟨Z3005,(R (R (R Z7577 u64 64) u83 83) u88 88),Z3005,Z3005⟩,Z4336⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4553,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1410 u83 83),(R (R Z5713 u56 56) u120 120),(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R u45 Z2333 45),Z6668,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3294,Z7803,Z3294,Z3294⟩⟩,⟨⟨(R u72 Z386 72),Z4731,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z5863 u56 56) u120 120),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2518 113),(R Z7015 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3572⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z5433,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨Z1837,(R Z6130 u98 98),Z1837,Z1837⟩,⟨(R Z2784 u120 120),(R Z7391 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3855⟩,⟨⟨(R Z1147 u88 88),(R (R Z5577 u56 56) u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6464 u88 88),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z3038,(R (R (R Z7636 u28 28) u44 44) u88 88),Z3038,Z3038⟩,(R Z4392 u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4600,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1476 29),Z5751,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2384 45),(R (R Z6807 u28 28) u83 83),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3319⟩,⟨⟨Z465,Z5115,Z465,Z465⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5984 u88 88),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2557 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3635⟩,⟨⟨Z883,(R Z5465 u103 103),Z883,Z883⟩,⟨(R u109 Z1905 109),(R Z6246 u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2839 u103 103),(R (R Z7505 u44 44) u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3885⟩,⟨⟨Z1203,(R (R Z5604 u56 56) u120 120),Z1203,Z1203⟩,⟨Z2189,(R Z6504 u28 28),Z2189,Z2189⟩,⟨Z3083,(R Z7662 u88 88),Z3083,Z3083⟩,Z4436⟩⟩,⟨⟨⟨Z244,(R Z4639 u103 103),Z244,Z244⟩,⟨(R u93 Z1497 93),(R Z5791 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z6834 u28 28),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3385⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z5148,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R Z1733 u42 42),Z6016,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2662,(R Z7244 u28 28),Z2662,Z2662⟩,Z3696⟩,⟨⟨(R u20 Z993 20),(R (R Z5505 u56 56) u120 120),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1974,Z6378,Z1974,Z1974⟩,⟨(R u106 Z2978 106),Z7531,(R u106 Z2978 106),(R u106 Z2978 106)⟩,(R Z4159 u103 103)⟩,⟨⟨(R Z1330 u28 28),Z5638,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u106 Z2269 106),(R Z6556 u98 98),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3104,(R Z7699 u28 28),Z3104,Z3104⟩,Z4468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4534,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1360,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1360,Z1360⟩,⟨(R u109 Z2319 109),Z6606,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3234 u64 64),(R (R Z7762 u64 64) u98 98),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z300,Z4707,Z300,Z300⟩,⟨(R u93 Z1533 93),(R Z5831 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2506 113),(R Z6931 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3500⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5186,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1815,(R Z6076 u44 44),Z1815,Z1815⟩,⟨Z2754,(R Z7353 u98 98),Z2754,Z2754⟩,Z3774⟩,⟨⟨Z1108,(R Z5543 u103 103),Z1108,Z1108⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z6434 u83 83),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z3011,(R (R (R Z7590 u44 44) u83 83) u98 98),Z3011,Z3011⟩,(R (R Z4354 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4568,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1443,(R (R Z5721 u56 56) u120 120),Z1443,Z1443⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6700 u64 64),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3302,(R (R Z7822 u44 44) u64 64),Z3302,Z3302⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z5096,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1581 93),Z5868,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2523 49),(R Z7067 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3591⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z5439 u56 56) u120 120),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1852,Z6140,Z1852,Z1852⟩,⟨Z2801,(R (R Z7491 u83 83) u98 98),Z2801,Z2801⟩,Z3866⟩,⟨⟨Z1158,(R (R Z5583 u56 56) u120 120),Z1158,Z1158⟩,⟨(R u106 Z2165 106),(R Z6472 u88 88),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3044,(R (R Z7641 u28 28) u88 88),Z3044,Z3044⟩,(R (R Z4407 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z139 u83 83),Z4612,(R Z139 u83 83),(R Z139 u83 83)⟩,⟨(R u93 Z1485 93),(R Z5762 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2394 45),(R (R Z6817 u64 64) u83 83),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3325⟩,⟨⟨Z476,Z5124,Z476,Z476⟩,⟨(R u80 Z1644 80),(R Z5992 u98 98),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2586 49),(R Z7145 u44 44),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3644⟩,⟨⟨Z927,(R (R Z5477 u56 56) u120 120),Z927,Z927⟩,⟨Z1934,Z6260,Z1934,Z1934⟩,⟨(R u113 Z2921 113),(R (R Z7512 u28 28) u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3938⟩,⟨⟨(R u29 Z1255 29),Z5615,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2210 u44 44),(R Z6512 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3087,(R (R Z7669 u44 44) u88 88),Z3087,Z3087⟩,Z4450⟩⟩,⟨⟨⟨Z267,(R Z4647 u103 103),Z267,Z267⟩,⟨(R u29 Z1501 29),(R Z5795 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2468 80),(R (R Z6841 u44 44) u98 98),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3437⟩,⟨⟨(R u12 Z522 12),Z5159,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R Z1737 u42 42),Z6024,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R Z2677 u84 84) u120 120),Z7312,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z3716⟩,⟨⟨(R u20 Z1001 20),Z5515,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1984,(R Z6400 u64 64),Z1984,Z1984⟩,⟨(R u106 Z2984 106),(R Z7539 u44 44),(R u106 Z2984 106),(R u106 Z2984 106)⟩,(R (R Z4176 u56 56) u120 120)⟩,⟨⟨Z1341,Z5646,Z1341,Z1341⟩,⟨Z2274,Z6570,Z2274,Z2274⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7712 u28 28) u44 44),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4539 u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1383 u28 28),Z5693,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2323 109),(R Z6626 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3254,(R Z7775 u64 64),Z3254,Z3254⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4714 u56 56) u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1553,(R Z5835 u103 103),Z1553,Z1553⟩,⟨(R u113 Z2510 113),(R Z6949 u98 98),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3512⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z5190,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨Z1821,Z6088,Z1821,Z1821⟩,⟨Z2770,Z7362,Z2770,Z2770⟩,Z3817⟩,⟨⟨Z1128,(R (R Z5555 u56 56) u120 120),Z1128,Z1128⟩,⟨(R u72 Z2074 72),(R (R Z6448 u64 64) u83 83),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z3028,(R (R Z7611 u64 64) u83 83),Z3028,Z3028⟩,Z4363⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4580,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1462 u76 76),(R Z5726 u103 103),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6772 u44 44),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R Z3311 u120 120),(R Z7836 u64 64),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R u1 Z408 1),Z5106,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1594 93),Z5960,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2529 49),(R Z7085 u98 98),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3615⟩,⟨⟨Z830,(R Z5446 u103 103),Z830,Z830⟩,⟨Z1863,Z6156,Z1863,Z1863⟩,⟨(R Z2810 u56 56),(R Z7495 u83 83),(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3875⟩,⟨⟨Z1172,(R Z5590 u103 103),Z1172,Z1172⟩,⟨(R u106 Z2175 106),(R Z6480 u88 88),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3049,(R (R (R Z7645 u44 44) u88 88) u98 98),Z3049,Z3049⟩,Z4418⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4618,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u93 Z1489 93),Z5777,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R (R Z6822 u44 44) u88 88),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,Z3333⟩,⟨⟨Z502,Z5132,Z502,Z502⟩,⟨Z1659,Z6000,Z1659,Z1659⟩,⟨(R u113 Z2602 113),(R (R Z7157 u44 44) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3672⟩,⟨⟨(R Z932 u84 84),(R (R (R Z5484 u56 56) u103 103) u120 120),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1943,(R Z6292 u64 64),Z1943,Z1943⟩,⟨Z2946,(R Z7517 u28 28),Z2946,Z2946⟩,Z4134⟩,⟨⟨(R u93 Z1287 93),(R (R Z5621 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2223,(R Z6538 u98 98),Z2223,Z2223⟩,⟨Z3092,(R Z7685 u88 88),Z3092,Z3092⟩,(R (R Z4456 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u72 Z276 72),(R (R Z4679 u56 56) u120 120),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1505 29),Z5805,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2474 80),(R Z6849 u44 44),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3455⟩,⟨⟨Z558,Z5164,Z558,Z558⟩,⟨Z1783,Z6032,Z1783,Z1783⟩,⟨(R u49 Z2682 49),(R (R Z7320 u83 83) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3735⟩,⟨⟨(R (R u20 Z1015 20) u28 28),Z5520,(R (R u20 Z1015 20) u28 28),(R (R u20 Z1015 20) u28 28)⟩,⟨Z1996,(R (R Z6408 u28 28) u83 83),Z1996,Z1996⟩,⟨(R u106 Z2988 106),(R Z7545 u64 64),(R u106 Z2988 106),(R u106 Z2988 106)⟩,Z4188⟩,⟨⟨Z1347,Z5654,Z1347,Z1347⟩,⟨(R u106 Z2282 106),Z6578,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3180 u64 64),(R (R Z7732 u28 28) u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩,(R (R Z4499 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4510,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1353,Z5674,Z1353,Z1353⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6588,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3198,(R (R Z7741 u44 44) u98 98),Z3198,Z3198⟩⟩,⟨⟨(R u72 Z287 72),Z4691,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u29 Z1510 29),(R (R Z5812 u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u80 Z2480 80),(R Z6862 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3463⟩,⟨⟨(R u12 Z567 12),(R Z5170 u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1799,(R Z6056 u88 88),Z1799,Z1799⟩,⟨(R u113 Z2726 113),(R Z7337 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3760⟩,⟨⟨(R u93 Z1077 93),(R (R Z5528 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2031,(R Z6418 u83 83),Z2031,Z2031⟩,⟨Z2994,(R (R (R Z7571 u44 44) u83 83) u88 88),Z2994,Z2994⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4550,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1407 u83 83),(R (R Z5703 u56 56) u120 120),(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨Z2329,(R (R Z6652 u44 44) u64 64),Z2329,Z2329⟩,⟨Z3263,(R Z7797 u44 44),Z3263,Z3263⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4720 u56 56) u120 120),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1564 29),(R (R Z5858 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),(R (R Z6981 u64 64) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3564⟩,⟨⟨(R u80 Z712 80),Z5429,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1830,(R Z6122 u88 88),Z1830,Z1830⟩,⟨(R Z2781 u120 120),(R Z7376 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3830⟩,⟨⟨(R Z1144 u88 88),Z5572,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2107 u42 42),(R Z6458 u88 88),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3034,(R (R Z7622 u64 64) u83 83),Z3034,Z3034⟩,Z4372⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4591 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1469 29),(R (R Z5748 u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2365 109),Z6803,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R Z3316 u120 120)⟩,⟨⟨Z455,Z5112,Z455,Z455⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5978 u83 83),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2552 113),(R (R Z7106 u64 64) u83 83),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5461,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1868 u98 98),Z6238,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7502 u88 88) u98 98),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z3881⟩,⟨⟨(R (R Z1199 u83 83) u88 88),Z5596,(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨(R u106 (R Z2186 u98 98) 106),(R Z6498 u28 28),(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),(R Z7654 u88 88),(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩,Z4432⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4631 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1494 93),(R (R Z5784 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2435,(R Z6831 u28 28),Z2435,Z2435⟩,Z3373⟩,⟨⟨Z512,Z5139,Z512,Z512⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6010,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2615 113),Z7207,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3689⟩,⟨⟨Z962,(R (R Z5499 u56 56) u120 120),Z962,Z962⟩,⟨(R Z1971 u98 98),(R Z6362 u98 98),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2973,(R (R Z7524 u44 44) u98 98),Z2973,Z2973⟩,Z4152⟩,⟨⟨Z1307,(R Z5627 u103 103),Z1307,Z1307⟩,⟨Z2239,(R Z6548 u98 98),Z2239,Z2239⟩,⟨Z3097,(R (R Z7691 u28 28) u98 98),Z3097,Z3097⟩,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4520,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1357,Z5678,Z1357,Z1357⟩,⟨(R u109 Z2316 109),(R Z6600 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3208,(R (R Z7748 u44 44) u98 98),Z3208,Z3208⟩⟩,⟨⟨Z291,(R (R Z4696 u56 56) u120 120),Z291,Z291⟩,⟨(R u93 Z1530 93),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2491 49),(R Z6880 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3495⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z5181,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R Z1812 u103 103),Z6066,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2743,(R (R Z7346 u28 28) u44 44),Z2743,Z2743⟩,Z3765⟩,⟨⟨Z1096,(R Z5534 u103 103),Z1096,Z1096⟩,⟨(R Z2052 u8 8),(R Z6428 u83 83),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z3006,(R (R Z7582 u28 28) u83 83),Z3006,Z3006⟩,(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4556,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1411 u83 83),Z5716,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u45 Z2337 45),(R Z6672 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3296,(R Z7807 u64 64),Z3296,Z3296⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4732,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u29 Z1568 29),(R (R Z5864 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2519 113),(R (R Z7021 u44 44) u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3574⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z5434,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨Z1849,(R Z6132 u98 98),Z1849,Z1849⟩,⟨Z2785,(R Z7394 u64 64),Z2785,Z2785⟩,Z3859⟩,⟨⟨Z1148,Z5580,Z1148,Z1148⟩,⟨(R u109 Z2121 109),(R (R Z6466 u44 44) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3041,(R (R Z7637 u28 28) u88 88),Z3041,Z3041⟩,Z4400⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4606 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1477 29),Z5752,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2385 45),(R (R Z6808 u83 83) u98 98),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3320⟩,⟨⟨(R u12 Z470 12),Z5118,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u80 Z1638 80),(R Z5986 u28 28),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2575,(R (R Z7130 u44 44) u98 98),Z2575,Z2575⟩,Z3639⟩,⟨⟨(R u20 Z894 20),(R (R Z5469 u56 56) u120 120),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u109 Z1906 109),(R Z6248 u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2895 49),(R Z7506 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3886⟩,⟨⟨(R u20 Z1206 20),Z5607,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2203,(R (R Z6506 u28 28) u44 44),Z2203,Z2203⟩,⟨Z3084,(R Z7663 u88 88),Z3084,Z3084⟩,(R Z4440 u103 103)⟩⟩,⟨⟨⟨Z247,(R Z4640 u103 103),Z247,Z247⟩,⟨(R u93 Z1498 93),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6838 u28 28) u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3432⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z5153 u56 56) u120 120),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R Z1734 u42 42),Z6018,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2668,(R (R Z7277 u44 44) u64 64),Z2668,Z2668⟩,Z3703⟩,⟨⟨(R u20 Z995 20),Z5506,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1975 u98 98),Z6380,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2979,(R Z7532 u44 44),Z2979,Z2979⟩,Z4166⟩,⟨⟨(R Z1333 u28 28),(R (R Z5639 u56 56) u120 120),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u106 Z2270 106),(R (R Z6566 u64 64) u98 98),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7705 u28 28) u44 44),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,Z4470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4535,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1376,(R Z5684 u103 103),Z1376,Z1376⟩,⟨(R u109 Z2320 109),Z6608,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3235 u64 64),(R Z7769 u44 44),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4710 u56 56) u120 120),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u93 Z1534 93),(R (R (R Z5832 u56 56) u103 103) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2507 113),(R Z6946 u83 83),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3501⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5187 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1817 u103 103),Z6078,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2757 u56 56),(R Z7354 u98 98),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3794⟩,⟨⟨Z1111,(R (R Z5547 u56 56) u120 120),Z1111,Z1111⟩,⟨Z2067,(R Z6436 u83 83),Z2067,Z2067⟩,⟨Z3018,(R (R Z7598 u44 44) u83 83),Z3018,Z3018⟩,(R (R Z4356 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4572,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1446,Z5722,Z1446,Z1446⟩,⟨(R u109 Z2357 109),(R Z6712 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3303,(R (R Z7826 u44 44) u64 64),Z3303,Z3303⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z5098 u56 56) u120 120),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1583 93),(R (R Z5871 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2525 49),(R Z7082 u83 83),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3596⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5440,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1853,Z6148,Z1853,Z1853⟩,⟨Z2802,(R Z7492 u83 83),Z2802,Z2802⟩,Z3868⟩,⟨⟨Z1160,Z5585,Z1160,Z1160⟩,⟨(R u106 Z2166 106),(R Z6474 u88 88),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3045,(R (R (R Z7642 u28 28) u64 64) u88 88),Z3045,Z3045⟩,(R (R Z4408 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,Z4614,Z141,Z141⟩,⟨(R u93 Z1486 93),(R (R (R Z5764 u56 56) u103 103) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R (R Z6818 u28 28) u88 88),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,Z3327⟩,⟨⟨Z491,Z5125,Z491,Z491⟩,⟨(R u80 Z1648 80),Z5994,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2587 49),(R Z7151 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3645⟩,⟨⟨Z929,Z5478,Z929,Z929⟩,⟨Z1936,Z6264,Z1936,Z1936⟩,⟨(R u113 Z2933 113),(R Z7513 u28 28),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3950⟩,⟨⟨Z1278,(R Z5617 u103 103),Z1278,Z1278⟩,⟨(R Z2211 u44 44),(R Z6520 u28 28),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3088,(R (R (R Z7672 u44 44) u64 64) u88 88),Z3088,Z3088⟩,(R (R Z4453 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z4648 u103 103),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u29 Z1502 29),Z5802,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2470 80),(R Z6842 u98 98),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3451⟩,⟨⟨(R u15 Z525 15),(R (R Z5161 u56 56) u120 120),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1765,(R Z6026 u64 64),Z1765,Z1765⟩,⟨(R Z2678 u84 84),Z7314,(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3719⟩,⟨⟨(R u20 Z1002 20),Z5516,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1987,(R (R Z6402 u83 83) u88 88),Z1987,Z1987⟩,⟨Z2985,Z7540,Z2985,Z2985⟩,Z4184⟩,⟨⟨Z1344,(R (R Z5647 u56 56) u120 120),Z1344,Z1344⟩,⟨Z2276,Z6572,Z2276,Z2276⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7714 u28 28) u44 44),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4540 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1384 u28 28),(R (R Z5694 u56 56) u120 120),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2324 109),(R Z6628 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3258,(R Z7776 u44 44),Z3258,Z3258⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4715 u56 56) u120 120),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 Z1554 29),(R Z5837 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2511 113),Z6951,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3540⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z5191,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨Z1822,Z6108,Z1822,Z1822⟩,⟨Z2777,(R Z7363 u44 44),Z2777,Z2777⟩,Z3818⟩,⟨⟨Z1139,Z5557,Z1139,Z1139⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z6450 u28 28) u88 88),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3029,(R (R Z7612 u44 44) u83 83),Z3029,Z3029⟩,Z4364⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4584,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R (R Z5728 u56 56) u103 103) u120 120),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6778 u64 64),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R Z3312 u120 120),(R Z7839 u64 64),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R u1 Z415 1),(R Z5107 u103 103),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1604 u79 79),Z5962,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2530 49),Z7087,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3616⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5448,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1864,(R Z6182 u83 83),Z1864,Z1864⟩,⟨Z2828,(R Z7497 u83 83),Z2828,Z2828⟩,Z3876⟩,⟨⟨(R (R Z1195 u83 83) u88 88),Z5592,(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨(R u106 Z2178 106),(R Z6486 u88 88),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3051,(R (R Z7646 u88 88) u98 98),Z3051,Z3051⟩,Z4422⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4619,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u93 Z1490 93),Z5778,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2409 109),(R Z6823 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3335⟩,⟨⟨(R u106 Z503 106),Z5133,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6002 u44 44),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2603 113),(R Z7162 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3675⟩,⟨⟨(R Z933 u84 84),(R Z5485 u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1946,(R Z6350 u83 83),Z1946,Z1946⟩,⟨Z2947,(R Z7520 u28 28),Z2947,Z2947⟩,Z4138⟩,⟨⟨(R u93 Z1292 93),Z5622,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2225,(R Z6540 u98 98),Z2225,Z2225⟩,⟨Z3093,(R (R Z7687 u64 64) u88 88),Z3093,Z3093⟩,Z4458⟩⟩,⟨⟨⟨(R u72 Z277 72),(R (R Z4680 u56 56) u120 120),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1506 29),(R (R Z5807 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u80 Z2476 80),Z6850,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3456⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z5166 u103 103),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1787,Z6046,Z1787,Z1787⟩,⟨(R u113 Z2708 113),(R (R Z7321 u28 28) u83 83),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3741⟩,⟨⟨Z1042,Z5523,Z1042,Z1042⟩,⟨Z1998,(R (R Z6410 u83 83) u98 98),Z1998,Z1998⟩,⟨(R u106 Z2989 106),(R Z7546 u44 44),(R u106 Z2989 106),(R u106 Z2989 106)⟩,Z4314⟩,⟨⟨Z1348,(R Z5655 u103 103),Z1348,Z1348⟩,⟨(R Z2293 u76 76),Z6580,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R Z3181 u64 64),(R Z7733 u98 98),(R Z3181 u64 64),(R Z3181 u64 64)⟩,(R (R Z4500 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4511,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1354,Z5675,Z1354,Z1354⟩,⟨(R u109 Z2313 109),Z6592,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3205,(R Z7742 u98 98),Z3205,Z3205⟩⟩,⟨⟨(R u72 Z288 72),Z4692,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u93 Z1527 93),(R (R Z5813 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2481 80),(R Z6863 u44 44),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3464⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z5171 u103 103),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1800,(R Z6058 u28 28),Z1800,Z1800⟩,⟨Z2731,(R Z7341 u88 88),Z2731,Z2731⟩,Z3762⟩,⟨⟨(R u93 Z1082 93),Z5530,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2032,(R Z6420 u83 83),Z2032,Z2032⟩,⟨Z2999,(R (R Z7572 u83 83) u88 88),Z2999,Z2999⟩,Z4328⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4551,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1408 u83 83),(R (R Z5704 u56 56) u120 120),(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u45 Z2331 45),Z6656,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3291,(R Z7799 u44 44),Z3291,Z3291⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4726,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R Z5859 u56 56) u120 120),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2516 113),(R (R Z7000 u64 64) u98 98),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3566⟩,⟨⟨Z722,Z5430,Z722,Z722⟩,⟨Z1831,(R Z6124 u88 88),Z1831,Z1831⟩,⟨(R Z2782 u120 120),(R (R Z7382 u44 44) u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3842⟩,⟨⟨(R Z1145 u88 88),(R (R Z5573 u56 56) u120 120),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6460 u88 88),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z3035,(R (R Z7629 u64 64) u83 83),Z3035,Z3035⟩,Z4374⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4592 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1472 29),(R (R Z5749 u56 56) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2382,(R Z6805 u64 64),Z2382,Z2382⟩,Z3317⟩,⟨⟨Z459,Z5113,Z459,Z459⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5980 u83 83),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),(R Z7110 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5463,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1870 u98 98),(R Z6242 u83 83),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7503 u88 88),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,Z3882⟩,⟨⟨(R Z1200 u83 83),Z5597,(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z6500 u28 28),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R Z7660 u44 44) u88 88),(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩,Z4434⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z4635 u56 56) u103 103) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1495 93),(R (R Z5785 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z6832 u28 28) u44 44),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3375⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R (R Z5144 u56 56) u120 120),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6012,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u20 Z2648 20),(R (R Z7216 u28 28) u83 83),(R u20 Z2648 20),(R u20 Z2648 20)⟩,Z3690⟩,⟨⟨(R u20 Z990 20),(R (R Z5503 u56 56) u120 120),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1972 u98 98),Z6366,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u106 Z2975 106),(R Z7525 u98 98),(R u106 Z2975 106),(R u106 Z2975 106)⟩,Z4154⟩,⟨⟨(R Z1328 u28 28),(R (R (R Z5628 u56 56) u103 103) u120 120),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2240,(R Z6550 u98 98),Z2240,Z2240⟩,⟨Z3098,(R Z7697 u28 28),Z3098,Z3098⟩,Z4466⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4530,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1358,Z5679,Z1358,Z1358⟩,⟨(R u109 Z2317 109),(R Z6602 u44 44),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3209,(R (R (R Z7753 u44 44) u64 64) u98 98),Z3209,Z3209⟩⟩,⟨⟨Z293,Z4702,Z293,Z293⟩,⟨(R u93 Z1531 93),(R Z5826 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2498 49),(R Z6900 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3496⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R Z5183 u56 56) u120 120),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R Z1813 u103 103),Z6068,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2751,(R Z7351 u28 28),Z2751,Z2751⟩,Z3771⟩,⟨⟨Z1105,Z5536,Z1105,Z1105⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z6430 u83 83),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z3007,(R (R Z7586 u28 28) u83 83),Z3007,Z3007⟩,(R Z4340 u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4560 u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1412 u83 83),(R Z5717 u103 103),(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u45 Z2338 45),Z6676,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3297,(R Z7811 u64 64),Z3297,Z3297⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z5090,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R Z5865 u56 56) u120 120),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2521 113),(R Z7026 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3575⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),(R Z5435 u103 103),(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨Z1850,Z6134,Z1850,Z1850⟩,⟨(R Z2786 u120 120),(R (R Z7489 u83 83) u88 88),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3860⟩,⟨⟨Z1154,(R (R Z5581 u56 56) u120 120),Z1154,Z1154⟩,⟨(R u109 Z2122 109),(R (R Z6468 u44 44) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3042,(R (R Z7638 u28 28) u88 88),Z3042,Z3042⟩,Z4402⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4607 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5753 u103 103),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R (R Z6811 u44 44) u83 83),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,Z3321⟩,⟨⟨(R u12 Z471 12),Z5121,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1639,(R Z5988 u28 28),Z1639,Z1639⟩,⟨(R u49 Z2578 49),(R (R Z7136 u64 64) u98 98),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3641⟩,⟨⟨Z908,Z5471,Z908,Z908⟩,⟨(R Z1920 u103 103),(R Z6250 u28 28),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2901 49),(R Z7509 u88 88),(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z3927⟩,⟨⟨(R u20 Z1212 20),Z5608,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2205,(R (R Z6508 u28 28) u44 44),Z2205,Z2205⟩,⟨Z3085,(R (R Z7666 u64 64) u88 88),Z3085,Z3085⟩,Z4446⟩⟩,⟨⟨⟨Z255,(R Z4642 u103 103),Z255,Z255⟩,⟨(R u93 Z1499 93),(R Z5793 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z6839 u98 98),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3433⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z5155,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1735,Z6020,Z1735,Z1735⟩,⟨(R Z2675 u120 120),(R Z7307 u83 83),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3704⟩,⟨⟨(R u20 Z996 20),Z5508,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1976 u98 98),Z6382,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u106 Z2982 106),Z7533,(R u106 Z2982 106),(R u106 Z2982 106)⟩,(R (R Z4174 u56 56) u120 120)⟩,⟨⟨Z1335,(R (R Z5643 u56 56) u120 120),Z1335,Z1335⟩,⟨(R u106 Z2271 106),(R (R Z6567 u64 64) u98 98),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7706 u28 28),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,Z4472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4537 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1380,(R Z5685 u103 103),Z1380,Z1380⟩,⟨(R u109 Z2321 109),Z6610,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3242,Z7770,Z3242,Z3242⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4711 u56 56) u120 120),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u93 Z1535 93),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2508 113),(R Z6947 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3505⟩,⟨⟨Z671,(R (R Z5188 u56 56) u120 120),Z671,Z671⟩,⟨Z1818,Z6080,Z1818,Z1818⟩,⟨Z2768,(R Z7356 u98 98),Z2768,Z2768⟩,Z3813⟩,⟨⟨Z1114,(R Z5551 u103 103),Z1114,Z1114⟩,⟨(R u72 Z2069 72),(R Z6442 u83 83),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z3023,(R (R Z7605 u44 44) u83 83),Z3023,Z3023⟩,Z4358⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4575 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1452,Z5723,Z1452,Z1452⟩,⟨(R u109 Z2358 109),(R Z6719 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3306,(R (R Z7829 u44 44) u64 64),Z3306,Z3306⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z5102,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1590 93),Z5954,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2527 49),(R Z7083 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3613⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5441,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1854,Z6150,Z1854,Z1854⟩,⟨Z2804,(R Z7493 u83 83),Z2804,Z2804⟩,Z3873⟩,⟨⟨Z1164,Z5586,Z1164,Z1164⟩,⟨(R u106 Z2172 106),(R Z6476 u88 88),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3046,(R (R Z7643 u88 88) u98 98),Z3046,Z3046⟩,Z4410⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),Z4615,(R u20 (R u12 Z149 12) 20),(R u20 (R u12 Z149 12) 20)⟩,⟨(R u93 Z1487 93),(R Z5766 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2396 45),(R (R Z6819 u88 88) u98 98),(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3328⟩,⟨⟨(R u106 Z492 106),Z5129,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u80 Z1651 80),Z5996,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2589 49),(R Z7152 u44 44),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3649⟩,⟨⟨(R Z930 u84 84),Z5479,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1937,Z6270,Z1937,Z1937⟩,⟨(R u113 Z2939 113),(R Z7514 u28 28),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4130⟩,⟨⟨(R u93 Z1281 93),Z5619,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2212 u44 44),(R Z6534 u98 98),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3089,(R (R Z7677 u64 64) u88 88),Z3089,Z3089⟩,(R (R Z4454 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z269 u8 8),Z4675,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u29 Z1503 29),(R (R Z5803 u56 56) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u80 Z2471 80),(R (R Z6847 u64 64) u98 98),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3452⟩,⟨⟨(R u15 Z531 15),Z5162,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1770,(R Z6028 u64 64),Z1770,Z1770⟩,⟨(R (R Z2679 u84 84) u120 120),Z7318,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,Z3722⟩,⟨⟨(R u20 Z1005 20),(R (R Z5517 u56 56) u120 120),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1993,(R (R Z6404 u83 83) u88 88),Z1993,Z1993⟩,⟨(R u106 Z2986 106),Z7542,(R u106 Z2986 106),(R u106 Z2986 106)⟩,Z4186⟩,⟨⟨Z1345,(R (R Z5648 u56 56) u120 120),Z1345,Z1345⟩,⟨(R u106 Z2279 106),(R Z6574 u44 44),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7717 u28 28) u44 44) u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,Z4495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4542,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1385 u28 28),(R (R Z5698 u56 56) u120 120),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2325 109),(R Z6632 u44 44),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3259,(R Z7778 u44 44),Z3259,Z3259⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4716 u56 56) u120 120),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1555 29),(R (R Z5853 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),(R Z6958 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3542⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z5192,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨Z1824,Z6114,Z1824,Z1824⟩,⟨Z2778,Z7364,Z2778,Z2778⟩,Z3821⟩,⟨⟨Z1140,(R Z5560 u103 103),Z1140,Z1140⟩,⟨Z2083,(R (R Z6452 u28 28) u88 88),Z2083,Z2083⟩,⟨Z3030,(R (R Z7614 u44 44) u83 83),Z3030,Z3030⟩,Z4366⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4586,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R Z5739 u56 56) u120 120),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z6794 u88 88),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3313,Z7849,Z3313,Z3313⟩⟩,⟨⟨(R u65 Z434 65),Z5109,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1606,Z5966,Z1606,Z1606⟩,⟨(R u49 Z2532 49),(R Z7088 u44 44),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3617⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5450 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1865 u98 98),(R Z6186 u88 88),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2831,(R Z7498 u83 83),Z2831,Z2831⟩,Z3878⟩,⟨⟨(R (R Z1196 u83 83) u88 88),Z5593,(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨(R u106 (R Z2183 u98 98) 106),(R (R Z6490 u64 64) u88 88),(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,⟨Z3052,(R (R (R Z7651 u64 64) u88 88) u98 98),Z3052,Z3052⟩,Z4424⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4620,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u93 Z1491 93),(R (R Z5779 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2411 109),(R Z6826 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3337⟩,⟨⟨(R u106 Z504 106),(R (R Z5134 u56 56) u120 120),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6004 u44 44),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2604 113),(R Z7169 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3680⟩,⟨⟨Z934,(R (R Z5495 u56 56) u120 120),Z934,Z934⟩,⟨Z1948,(R Z6352 u83 83),Z1948,Z1948⟩,⟨Z2959,(R (R Z7521 u28 28) u64 64),Z2959,Z2959⟩,Z4140⟩,⟨⟨(R u93 Z1293 93),Z5623,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2236,(R (R Z6542 u44 44) u98 98),Z2236,Z2236⟩,⟨Z3094,(R (R Z7688 u28 28) u98 98),Z3094,Z3094⟩,Z4460⟩⟩,⟨⟨⟨Z282,Z4686,Z282,Z282⟩,⟨(R u29 Z1507 29),Z5808,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2477 80),(R Z6855 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3458⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z5167 u103 103),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z1788,(R Z6050 u83 83),Z1788,Z1788⟩,⟨(R u113 Z2713 113),(R Z7330 u83 83),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3756⟩,⟨⟨(R u29 Z1044 29),(R Z5524 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1999,(R (R Z6412 u83 83) u98 98),Z1999,Z1999⟩,⟨Z2990,(R (R Z7551 u44 44) u64 64),Z2990,Z2990⟩,Z4316⟩,⟨⟨Z1349,(R (R Z5659 u56 56) u120 120),Z1349,Z1349⟩,⟨(R u45 Z2297 45),Z6582,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3182 u64 64),(R (R Z7734 u44 44) u98 98),(R Z3182 u64 64),(R Z3182 u64 64)⟩,Z4502⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4516,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1355,(R (R Z5676 u56 56) u120 120),Z1355,Z1355⟩,⟨(R u109 Z2314 109),Z6596,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3206,(R Z7743 u98 98),Z3206,Z3206⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4694 u56 56) u120 120),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1528 93),Z5816,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2482,(R (R Z6868 u44 44) u64 64),Z2482,Z2482⟩,Z3465⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z5178,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1801,(R Z6062 u98 98),Z1801,Z1801⟩,⟨Z2734,(R (R Z7342 u64 64) u88 88),Z2734,Z2734⟩,Z3763⟩,⟨⟨(R u93 Z1083 93),Z5531,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2035,(R (R Z6422 u44 44) u83 83),Z2035,Z2035⟩,⟨Z3000,(R (R Z7575 u83 83) u88 88),Z3000,Z3000⟩,Z4334⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4552,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1409,Z5706,Z1409,Z1409⟩,⟨(R u45 Z2332 45),Z6660,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3293,(R (R Z7802 u44 44) u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4730,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1566 29),Z5860,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2517 113),(R Z7008 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3569⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z5431,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨Z1834,(R Z6126 u28 28),Z1834,Z1834⟩,⟨(R Z2783 u120 120),(R Z7387 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3854⟩,⟨⟨Z1146,Z5575,Z1146,Z1146⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6462 u88 88),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z3037,(R Z7630 u83 83),Z3037,Z3037⟩,Z4388⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4599,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1473 29),Z5750,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2383 45),(R (R Z6806 u83 83) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3318⟩,⟨⟨(R u12 Z460 12),Z5114,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5982 u88 88),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2555 113),(R (R Z7111 u44 44) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3633⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5464,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 Z1873 45),(R Z6244 u83 83),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7504 u88 88),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,Z3883⟩,⟨⟨(R u20 Z1202 20),Z5599,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u106 (R Z2188 u98 98) 106),(R Z6502 u28 28),(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,⟨Z3082,(R Z7661 u88 88),Z3082,Z3082⟩,Z4435⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z4636 u56 56) u103 103) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1496 93),(R Z5790 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z6833 u28 28),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3382⟩,⟨⟨(R u12 Z516 12),Z5145,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6014,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2649 u56 56),(R (R Z7227 u28 28) u88 88),(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3691⟩,⟨⟨(R u20 Z992 20),(R (R Z5504 u56 56) u120 120),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1973 u98 98),Z6368,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2976,(R (R Z7530 u64 64) u98 98),Z2976,Z2976⟩,Z4156⟩,⟨⟨(R Z1329 u28 28),(R Z5631 u103 103),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2241,(R Z6552 u98 98),Z2241,Z2241⟩,⟨Z3101,(R (R Z7698 u28 28) u44 44),Z3101,Z3101⟩,Z4467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4531,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1359,(R Z5682 u103 103),Z1359,Z1359⟩,⟨(R u109 Z2318 109),(R Z6604 u44 44),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3211,(R (R Z7758 u64 64) u98 98),Z3211,Z3211⟩⟩,⟨⟨Z298,Z4706,Z298,Z298⟩,⟨(R u93 Z1532 93),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2505 49),Z6918,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3498⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5184,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1814 u103 103),Z6070,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2752,(R (R Z7352 u28 28) u64 64),Z2752,Z2752⟩,Z3773⟩,⟨⟨Z1107,(R (R Z5538 u56 56) u120 120),Z1107,Z1107⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z6432 u83 83),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z3009,(R (R (R Z7587 u28 28) u64 64) u83 83),Z3009,Z3009⟩,Z4350⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4565,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1440,Z5719,Z1440,Z1440⟩,⟨(R u45 Z2339 45),Z6696,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3300,(R Z7819 u44 44),Z3300,Z3300⟩⟩,⟨⟨(R u72 Z392 72),Z5093,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1580 93),Z5867,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2522,(R Z7030 u64 64),Z2522,Z2522⟩,Z3589⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z5437,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨Z1851,Z6136,Z1851,Z1851⟩,⟨Z2787,(R (R Z7490 u28 28) u83 83),Z2787,Z2787⟩,Z3861⟩,⟨⟨Z1155,(R (R Z5582 u56 56) u120 120),Z1155,Z1155⟩,⟨(R u109 Z2128 109),(R Z6470 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3043,(R (R Z7639 u28 28) u88 88),Z3043,Z3043⟩,(R (R Z4406 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4608 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1484 93),(R (R Z5757 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2393 45),(R Z6815 u83 83),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3323⟩,⟨⟨(R u12 Z473 12),(R (R Z5123 u56 56) u120 120),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u80 Z1642 80),(R Z5990 u98 98),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2579 49),(R Z7138 u44 44),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3642⟩,⟨⟨Z926,Z5475,Z926,Z926⟩,⟨Z1924,(R Z6252 u28 28),Z1924,Z1924⟩,⟨(R u49 Z2907 49),(R (R Z7511 u64 64) u88 88),(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z3934⟩,⟨⟨Z1254,(R (R Z5613 u56 56) u120 120),Z1254,Z1254⟩,⟨Z2209,(R Z6510 u28 28),Z2209,Z2209⟩,⟨Z3086,(R (R Z7667 u44 44) u88 88),Z3086,Z3086⟩,Z4447⟩⟩,⟨⟨⟨Z256,(R Z4643 u103 103),Z256,Z256⟩,⟨Z1500,(R Z5794 u103 103),Z1500,Z1500⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z6840 u98 98),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3434⟩,⟨⟨(R u12 Z521 12),(R Z5157 u103 103),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R Z1736 u42 42),Z6022,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2676 u84 84) u120 120),(R Z7308 u88 88),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,Z3706⟩,⟨⟨(R u20 Z999 20),Z5512,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1983,Z6386,Z1983,Z1983⟩,⟨Z2983,(R Z7538 u64 64),Z2983,Z2983⟩,(R (R Z4175 u56 56) u120 120)⟩,⟨⟨Z1336,Z5644,Z1336,Z1336⟩,⟨Z2273,(R (R Z6568 u64 64) u98 98),Z2273,Z2273⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7707 u28 28),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4538 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1381 u28 28),(R Z5686 u103 103),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2322 109),Z6616,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3245,Z7771,Z3245,Z3245⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4712 u56 56) u120 120),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u93 Z1536 93),(R (R (R Z5834 u56 56) u103 103) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2509 113),(R Z6948 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3506⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R (R Z5189 u56 56) u120 120),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1819,Z6082,Z1819,Z1819⟩,⟨Z2769,(R (R Z7361 u64 64) u98 98),Z2769,Z2769⟩,Z3816⟩,⟨⟨Z1127,Z5554,Z1127,Z1127⟩,⟨(R u72 Z2071 72),(R (R Z6446 u64 64) u83 83),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z3026,(R Z7607 u83 83),Z3026,Z3026⟩,Z4362⟩⟩,⟨⟨⟨Z88,(R (R Z4576 u56 56) u120 120),Z88,Z88⟩,⟨(R (R Z1460 u76 76) u84 84),Z5724,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2359 109),(R Z6751 u83 83),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3309,(R (R Z7832 u44 44) u64 64),Z3309,Z3309⟩⟩,⟨⟨Z406,Z5103,Z406,Z406⟩,⟨(R u93 Z1592 93),Z5958,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2528 49),(R Z7084 u28 28),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3614⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z5445,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨Z1861,Z6154,Z1861,Z1861⟩,⟨Z2807,(R (R Z7494 u44 44) u83 83),Z2807,Z2807⟩,Z3874⟩,⟨⟨Z1167,Z5589,Z1167,Z1167⟩,⟨(R u106 Z2174 106),(R Z6478 u88 88),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3047,(R (R Z7644 u88 88) u98 98),Z3047,Z3047⟩,Z4414⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4616,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u93 Z1488 93),(R (R Z5775 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 (R u15 Z2397 15) 45),(R Z6820 u88 88),(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,Z3331⟩,⟨⟨(R u106 Z495 106),(R Z5130 u103 103),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1654 u88 88),Z5998,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2591 49),(R Z7154 u44 44),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3651⟩,⟨⟨(R Z931 u84 84),Z5480,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1940,Z6274,Z1940,Z1940⟩,⟨Z2942,(R Z7516 u28 28),Z2942,Z2942⟩,Z4132⟩,⟨⟨(R u93 Z1286 93),Z5620,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2214 u44 44),(R Z6536 u98 98),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3091,(R (R Z7684 u64 64) u88 88),Z3091,Z3091⟩,(R (R Z4455 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z4678 u56 56) u120 120),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1504 29),Z5804,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2473,Z6848,Z2473,Z2473⟩,Z3454⟩,⟨⟨Z554,Z5163,Z554,Z554⟩,⟨Z1782,Z6030,Z1782,Z1782⟩,⟨(R (R Z2680 u84 84) u120 120),(R Z7319 u64 64),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,Z3733⟩,⟨⟨(R u20 Z1008 20),Z5519,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1995,(R (R Z6406 u28 28) u83 83),Z1995,Z1995⟩,⟨Z2987,Z7543,Z2987,Z2987⟩,Z4187⟩,⟨⟨Z1346,(R (R Z5649 u56 56) u120 120),Z1346,Z1346⟩,⟨(R u106 Z2280 106),(R Z6576 u44 44),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3158,(R (R Z7722 u28 28) u64 64),Z3158,Z3158⟩,(R (R Z4498 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4546,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1392,Z5701,Z1392,Z1392⟩,⟨(R u109 Z2326 109),(R Z6640 u44 44),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3260,(R (R Z7781 u44 44) u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4718 u56 56) u120 120),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5856,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2513 113),(R (R Z6959 u83 83) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3559⟩,⟨⟨(R Z696 u13 13),Z5422,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨Z1825,(R Z6118 u83 83),Z1825,Z1825⟩,⟨Z2779,(R Z7369 u64 64),Z2779,Z2779⟩,Z3823⟩,⟨⟨(R Z1142 u88 88),(R (R (R Z5562 u56 56) u103 103) u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z2095 45),(R (R Z6454 u88 88) u98 98),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z3031,(R (R Z7615 u44 44) u83 83),Z3031,Z3031⟩,Z4368⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4588,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R Z5743 u56 56) u120 120),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2363 109),(R Z6795 u28 28),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3314 u120 120)⟩,⟨⟨(R u65 Z440 65),Z5110,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5968,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2549 113),Z7089,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3618⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5455,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1866 u98 98),(R Z6190 u28 28),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7500 u64 64) u83 83),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z3879⟩,⟨⟨(R (R Z1197 u83 83) u88 88),(R (R Z5594 u56 56) u120 120),(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨(R u106 (R Z2184 u98 98) 106),(R (R Z6492 u64 64) u88 88),(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,⟨Z3054,(R Z7652 u88 88),Z3054,Z3054⟩,Z4426⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4627 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1492 93),Z5782,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2420 109),(R (R Z6828 u64 64) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3339⟩,⟨⟨(R u106 Z505 106),Z5136,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6006,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2612 113),(R Z7181 u44 44),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3682⟩,⟨⟨(R u20 Z941 20),Z5496,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1953,(R Z6354 u88 88),Z1953,Z1953⟩,⟨Z2964,(R Z7522 u98 98),Z2964,Z2964⟩,Z4142⟩,⟨⟨(R u93 Z1299 93),Z5624,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2237,(R (R Z6544 u44 44) u98 98),Z2237,Z2237⟩,⟨Z3095,(R (R Z7689 u28 28) u98 98),Z3095,Z3095⟩,Z4462⟩⟩,⟨⟨⟨(R u72 Z285 72),Z4687,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 Z1508 29),Z5810,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2478,(R Z6856 u44 44),Z2478,Z2478⟩,Z3460⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R (R Z5168 u56 56) u103 103) u120 120),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1789,(R Z6052 u83 83),Z1789,Z1789⟩,⟨(R u113 Z2714 113),(R (R Z7331 u64 64) u83 83),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3758⟩,⟨⟨(R u93 Z1070 93),Z5526,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2001,(R Z6414 u83 83),Z2001,Z2001⟩,⟨(R u106 Z2991 106),(R Z7556 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩,Z4318⟩,⟨⟨Z1350,(R (R Z5668 u56 56) u120 120),Z1350,Z1350⟩,⟨(R u45 Z2298 45),Z6584,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3183,(R Z7735 u98 98),Z3183,Z3183⟩,Z4506⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24965 ok24965)
