import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s24434 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008905279020490804) (lf 57349) (lf 57349)) (node (lf 128105521160359) (lf 6715425586424339398702) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535523156041) (lf 8781478916191355863048) (lf 44535523156041) (lf 44535523156041)) (node (lf 958549) (lf 130855037943876) (lf 958549) (lf 958549))) (node (node (lf 13490004103) (lf 756688305516773400) (lf 13490004103) (lf 13490004103)) (node (lf 29140480991253) (lf 7896125297933001785398) (lf 29140480991253) (lf 29140480991253)) (node (lf 12765570287955020955674) (lf 7305586274501646270484) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3277079) (lf 1107993268392165444) (lf 3277079) (lf 3277079))) (node (node (lf 12147925125) (lf 8264898036627138740254) (lf 12147925125) (lf 12147925125)) (node (lf 516147) (lf 1130533258372415502) (lf 516147) (lf 516147)) (node (lf 7315726437) (lf 1071975468637208598) (lf 7315726437) (lf 7315726437)) (lf 3473749)) (node (node (lf 1802388) (lf 810740297138339880) (lf 1802388) (lf 1802388)) (node (lf 1646665) (lf 138004279394384) (lf 1646665) (lf 1646665)) (node (lf 16040943787) (lf 140753326932000) (lf 16040943787) (lf 16040943787)) (lf 83568521404440))) (node (node (node (lf 872488965) (lf 918844288233209928) (lf 872488965) (lf 872488965)) (node (lf 15772000427) (lf 900815588623450158) (lf 15772000427) (lf 15772000427)) (node (lf 5704933395) (lf 118756383260680) (lf 5704933395) (lf 5704933395)) (node (lf 7986667575) (lf 15839461484) (lf 7986667575) (lf 7986667575))) (node (node (lf 42334217674763) (lf 7379481339386699038744) (lf 42334217674763) (lf 42334217674763)) (node (lf 828761849185206420) (lf 1008916274136858696) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 761941) (lf 134150351650836) (lf 761941) (lf 761941)) (node (lf 3211559) (lf 1098997069622706246) (lf 3211559) (lf 3211559))) (node (node (lf 100615985504407) (lf 783713202218582046) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228309023) (lf 138001997414432) (lf 4228309023) (lf 4228309023)) (node (lf 16443547845) (lf 1098968476816801824) (lf 16443547845) (lf 16443547845)) (lf 3162467)) (node (node (lf 158336117121048) (lf 8855355982071061905448) (lf 158336117121048) (lf 158336117121048)) (node (lf 119310502125705) (lf 1130537662861443182) (lf 119310502125705) (lf 119310502125705)) (node (lf 8855504637150434525356) (lf 135250937036836) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 86867056287774))) (node (node (node (lf 11074183301) (lf 1008918477656555596) (lf 11074183301) (lf 11074183301)) (node (lf 95119165653132) (lf 7527091336166825705524) (lf 95119165653132) (lf 95119165653132)) (node (lf 12617996332616565440534) (lf 9395503116) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2056435) (lf 17181868148) (lf 2056435) (lf 2056435))) (node (node (lf 43432789794827) (lf 7527091320773662916632) (lf 43432789794827) (lf 43432789794827)) (node (lf 135802505339063) (lf 1080981565829988430) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101321375) (lf 7305649325995941199894) (lf 15101321375) (lf 15101321375)) (node (lf 3506487) (lf 1108016358136594512) (lf 3506487) (lf 3506487))) (node (node (lf 7896026205551422750854) (lf 8264961087021922041886) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2097336) (lf 1130538757541249062) (lf 2097336) (lf 2097336)) (node (lf 16577798375) (lf 101160438923296) (lf 16577798375) (lf 16577798375)) (lf 3375481)) (node (node (lf 6641602578041397330052) (lf 7379508371979579588652) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535388921925) (lf 8707538817509052563464) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192058031) (lf 1153049058962374692) (lf 132507192058031) (lf 132507192058031)) (lf 783720897659125804))) (node (node (node (lf 13355786375) (lf 1008923970718318659) (lf 13355786375) (lf 13355786375)) (node (lf 131404458745999) (lf 98961684283444) (lf 131404458745999) (lf 131404458745999)) (node (lf 123709622509721) (lf 7231862345302922264590) (lf 123709622509721) (lf 123709622509721)) (node (lf 3416479) (lf 1098997068683182136) (lf 3416479) (lf 3416479))) (node (node (lf 5570453523) (lf 83568521494552) (lf 5570453523) (lf 5570453523)) (node (lf 3825639449) (lf 1130531058946473992) (lf 3825639449) (lf 3825639449)) (node (lf 1892581) (lf 828744800177422358) (lf 1892581) (lf 1892581)) (lf 3424585)) (node (node (lf 101715094462613) (lf 963857187447930910) (lf 101715094462613) (lf 101715094462613)) (node (lf 1026932878649893058) (lf 1130537659237564472) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 132506789404841) (lf 1098987168514752544) (lf 132506789404841) (lf 132506789404841)) (lf 3441023)) (node (node (lf 8486285992611741450374) (lf 8265042159511796252716) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 990904631520952460) (lf 101164197019656) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507192107241) (lf 1107976775717748774) (lf 132507192107241) (lf 132507192107241)) (lf 810743594935025710)))) (node (node (node (node (lf 1138821) (lf 107214598160438) (lf 1138821) (lf 1138821)) (node (lf 128104447385737) (lf 810743596075876398) (lf 128104447385737) (lf 128104447385737)) (node (lf 62127843434569) (lf 8560172030501967134728) (lf 62127843434569) (lf 62127843434569)) (node (lf 16443654372) (lf 127556637229126) (lf 16443654372) (lf 16443654372))) (node (node (lf 11342651529) (lf 6420241640352802766872) (lf 11342651529) (lf 11342651529)) (node (lf 64324987297813) (lf 1008906378532208694) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056413) (lf 891794094777696276) (lf 2056413) (lf 2056413)) (node (lf 3359007) (lf 1098997069488488516) (lf 3359007) (lf 3359007))) (node (node (lf 17044108140551) (lf 7379472335485979164702) (lf 17044108140551) (lf 17044108140551)) (node (lf 1564851) (lf 1130531059751780372) (lf 1564851) (lf 1564851)) (node (lf 7852630117) (lf 9003074039953478221846) (lf 7852630117) (lf 7852630117)) (lf 3424599)) (node (node (lf 18144022421519) (lf 7527091329569755938856) (lf 18144022421519) (lf 18144022421519)) (node (lf 57729796874311) (lf 138005219033168) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742765) (lf 140753998102560) (lf 7315742765) (lf 7315742765)) (lf 1008913529116033048))) (node (node (node (lf 2483134469) (lf 109964249694280) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 918829987132964910) (lf 1417261) (lf 1417261)) (node (lf 46734814781461) (lf 1098953083654373384) (lf 46734814781461) (lf 46734814781461)) (node (lf 1112522164304265398) (lf 2097368) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 13758472331) (lf 7895990173451506008088) (lf 13758472331) (lf 13758472331)) (node (lf 1098979476296204436) (lf 8855446071655795523656) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1810637) (lf 891794095449096212) (lf 1810637) (lf 1810637)) (node (lf 3391789) (lf 9003074066341757288518) (lf 3391789) (lf 3391789))) (node (node (lf 100615985488019) (lf 6715425577628246376478) (lf 100615985488019) (lf 100615985488019)) (node (lf 516127) (lf 138004547862560) (lf 516127) (lf 516127)) (node (lf 1892455) (lf 12348489760) (lf 1892455) (lf 1892455)) (lf 3342691)) (node (node (lf 1351843) (lf 1008898681950863400) (lf 1351843) (lf 1351843)) (node (lf 128106595131529) (lf 81372987424776) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 972878685588095012) (lf 1957999) (lf 1957999)) (lf 1080950779504255006))) (node (node (node (lf 1543577607) (lf 1080976073842098252) (lf 1543577607) (lf 1543577607)) (node (lf 1433647) (lf 8264961099116549947444) (lf 1433647) (lf 1433647)) (node (lf 122610110881991) (lf 134149814779916) (lf 122610110881991) (lf 122610110881991)) (node (lf 208914994659388) (lf 8560172056890246201400) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 11745222795) (lf 8264961083723387158552) (lf 11745222795) (lf 11745222795)) (node (lf 135801968320663) (lf 8855446079352376918102) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585320401457348688) (lf 91269531746326) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3350935) (lf 1108016364713328750) (lf 3350935) (lf 3350935))) (node (node (lf 18143619768329) (lf 900806792530427934) (lf 18143619768329) (lf 18143619768329)) (node (lf 680003) (lf 2056272) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 891820483057057824) (lf 16040911047) (lf 16040911047)) (lf 3539321)) (node (node (lf 1368103) (lf 7896017206044386557996) (lf 1368103) (lf 1368103)) (node (lf 59928820162629) (lf 882780298318970888) (lf 59928820162629) (lf 59928820162629)) (node (lf 131957436268718) (lf 101166210285606) (lf 131957436268718) (lf 131957436268718)) (lf 878301994438541356))) (node (node (node (lf 11208417415) (lf 6641539518842936737816) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664260750) (lf 963869282075836468) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1008925627905540248) (lf 9530114062) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3383707) (lf 9076897063737167347768) (lf 3383707) (lf 3383707))) (node (node (lf 12013723795) (lf 963853888913047576) (lf 12013723795) (lf 12013723795)) (node (lf 12416639145) (lf 1130538755527983112) (lf 12416639145) (lf 12416639145)) (node (lf 1876131) (lf 9002839852772854530070) (lf 1876131) (lf 1876131)) (lf 3440973)) (node (node (lf 101715094446217) (lf 8855401012569777553438) (lf 101715094446217) (lf 101715094446217)) (node (lf 1026932878448541828) (lf 138001863278660) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108474212521) (lf 129749620490272) (lf 128108474212521) (lf 128108474212521)) (lf 756694357796782104)) (node (node (lf 31338833174565) (lf 7896125292435443646508) (lf 31338833174565) (lf 31338833174565)) (node (lf 1062970472097415308) (lf 14496628744) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1153054011731837160) (lf 12348686392) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 918829986596020270)))) (node (node (node (node (lf 1204359) (lf 963877534855512118) (lf 1204359) (lf 1204359)) (node (lf 1044928033423917192) (lf 7379517380278345973806) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 62128917192781) (lf 1153029265873731592) (lf 62128917192781) (lf 62128917192781)) (node (lf 16443539636) (lf 1769552) (lf 16443539636) (lf 16443539636))) (node (node (lf 80396297311661228071944203) (lf 7527046284777389129752) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 101716973740197) (lf 1080963973643927606) (lf 101716973740197) (lf 101716973740197)) (node (lf 2056403) (lf 90169885884436) (lf 2056403) (lf 2056403)) (node (lf 3490079) (lf 1153049061109858372) (lf 3490079) (lf 3490079))) (node (node (lf 47830836371463) (lf 7895981169550786134046) (lf 47830836371463) (lf 47830836371463)) (node (lf 2056371) (lf 137998775877654) (lf 2056371) (lf 2056371)) (node (lf 6778560549) (lf 1153056754604359702) (lf 6778560549) (lf 6778560549)) (lf 3440987)) (node (node (lf 86441664369572064459407374) (lf 7527172394363048755240) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 44535120437257) (lf 138005085618292) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129722466349) (lf 107763145932836) (lf 62129722466349) (lf 62129722466349)) (lf 783715955963707422))) (node (node (node (lf 4630814725) (lf 1080973869248479299) (lf 4630814725) (lf 4630814725)) (node (lf 11068532865973856059428) (lf 963865983540903982) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 12544308438262509879316) (lf 1062968268442927112) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986913337) (lf 17181769832) (lf 7986913337) (lf 7986913337))) (node (node (lf 13758472325) (lf 7379508360984463310872) (lf 13758472325) (lf 13758472325)) (node (lf 65424633258007) (lf 963882476215369804) (lf 65424633258007) (lf 65424633258007)) (node (lf 794719) (lf 10066591766) (lf 794719) (lf 794719)) (node (lf 3277107) (lf 130856380121168) (lf 3277107) (lf 3277107))) (node (node (lf 118208171532423) (lf 810734799982854174) (lf 118208171532423) (lf 118208171532423)) (node (lf 12819292335) (lf 16845668388) (lf 12819292335) (lf 12819292335)) (node (lf 7047274535) (lf 1769504) (lf 7047274535) (lf 7047274535)) (lf 3342697)) (node (node (lf 1351717) (lf 8855446054063609479208) (lf 1351717) (lf 1351717)) (node (lf 1044945627757707400) (lf 972858892499451912) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584210991) (lf 8560172045895129923620) (lf 7584210991) (lf 7584210991)) (lf 878301994170105896))) (node (node (node (lf 2617368583) (lf 123151745400899) (lf 2617368583) (lf 2617368583)) (node (lf 11142328850567594852366) (lf 900818887158333492) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804250415255) (lf 1153051256375050252) (lf 135804250415255) (lf 135804250415255)) (node (lf 210014640652350) (lf 1044936275599687736) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 783713206178758790) (lf 900803493995544600) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651826838) (lf 1130504670667014152) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 141302345490649) (lf 108861718052886) (lf 141302345490649) (lf 141302345490649)) (node (lf 3227973) (lf 1153055660864077932) (lf 3227973) (lf 3227973))) (node (node (lf 31338296188949) (lf 918821191039942686) (lf 31338296188949) (lf 31338296188949)) (node (lf 1728707) (lf 16846274670) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 1062957271447273504) (lf 15503777959) (lf 15503777959)) (lf 3391869)) (node (node (lf 88859811120682653817520134) (lf 7527091331768779194412) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100344237589254090412032012) (lf 1062924286098145288) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856946281) (lf 127554489745446) (lf 62129856946281) (lf 62129856946281)) (lf 107213927071788))) (node (node (node (lf 1122313) (lf 711652309242986520) (lf 1122313) (lf 1122313)) (node (lf 92487031301390908245950482) (lf 8855446060660679245876) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123159866572952) (lf 828740402130911246) (lf 123159866572952) (lf 123159866572952)) (node (lf 3293449) (lf 8707755023276515573828) (lf 3293449) (lf 3293449))) (node (node (lf 46732801155093) (lf 8855446045267516456984) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622745) (lf 16845471756) (lf 12416622745) (lf 12416622745)) (node (lf 1892515) (lf 8560172038198548529174) (lf 1892515) (lf 1892515)) (lf 3457359)) (node (node (lf 828746454143238280) (lf 8855211866882985787432) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 98531217785703672605851654) (lf 1130533261996294212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1049465172316979368) (lf 127557845188640) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 878297595049787416)) (node (node (lf 57728185999399) (lf 963864884029276204) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535523106831) (lf 134149546344456) (lf 44535523106831) (lf 44535523106831)) (node (lf 140753663525096) (lf 134152767569976) (lf 140753663525096) (lf 140753663525096)) (lf 878301994975412276)))) (node (node (node (node (lf 1597579) (lf 1080963973643681827) (lf 1597579) (lf 1597579)) (node (lf 3154485291) (lf 8264961095818015064110) (lf 3154485291) (lf 3154485291)) (node (lf 12396716465226540220488) (lf 8707754990291166740488) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 974935) (lf 16375513168) (lf 974935) (lf 974935))) (node (node (lf 11476787339) (lf 8264916047727113371672) (lf 11476787339) (lf 11476787339)) (node (lf 101716973625493) (lf 918844280381472840) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510321749) (lf 9932767252) (lf 6510321749) (lf 6510321749)) (node (lf 3195173) (lf 1062958370958999622) (lf 3195173) (lf 3195173))) (node (node (lf 87421443301523) (lf 6715398556030482104350) (lf 87421443301523) (lf 87421443301523)) (node (lf 499765) (lf 2056224) (lf 499765) (lf 499765)) (node (lf 15638241445) (lf 891802890870751264) (lf 15638241445) (lf 15638241445)) (lf 3408225)) (node (node (lf 122058542669966) (lf 8855337967672552390696) (lf 122058542669966) (lf 122058542669966)) (node (lf 119310502125765) (lf 1130537662458789992) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507057823917) (lf 127554355527716) (lf 132507057823917) (lf 132507057823917)) (lf 918821190502998046))) (node (node (node (lf 13221568645) (lf 112163272900684) (lf 13221568645) (lf 13221568645)) (node (lf 11068532865973856010252) (lf 1080959575597416494) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1761367) (lf 9076842994153359736840) (lf 1761367) (lf 1761367)) (node (lf 1693418338862825528) (lf 17181802604) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 11610988677) (lf 7896017195049270280216) (lf 11610988677) (lf 11610988677)) (node (lf 93696104703966975552176150) (lf 8855446073854818779212) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 778319) (lf 1071939182068498454) (lf 778319) (lf 778319)) (node (lf 3424565) (lf 1108013059601662032) (lf 3424565) (lf 3424565))) (node (node (lf 7895918115861830975622) (lf 7527091324072197799966) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1556664) (lf 1130531060959739942) (lf 1556664) (lf 1556664)) (node (lf 7986798663) (lf 16375513120) (lf 7986798663) (lf 7986798663)) (lf 3408241)) (node (node (lf 88255274414891845003001860) (lf 783720898799976492) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15772262603) (lf 7231799291609604079624) (lf 15772262603) (lf 15772262603)) (node (lf 7449927759) (lf 1044953871812460580) (lf 7449927759) (lf 7449927759)) (lf 107213658685480))) (node (node (node (lf 4765048839) (lf 117660831105108) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971407) (lf 918833285667848244) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076770979996205891734) (lf 78070694543374) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17248952545) (lf 1107986671322398776) (lf 17248952545) (lf 17248952545))) (node (node (lf 1163400) (lf 918817892505059352) (lf 1163400) (lf 1163400)) (node (lf 3825655861) (lf 1130512367248523272) (lf 3825655861) (lf 3825655861)) (node (lf 140752589668568) (lf 134150485868566) (lf 140752589668568) (lf 140752589668568)) (lf 3211591)) (node (node (lf 10330428896601853558792) (lf 86867056377886) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 46734412128261) (lf 1130511270958104632) (lf 46734412128261) (lf 46734412128261)) (node (lf 7584161833) (lf 140750642249760) (lf 7584161833) (lf 7584161833)) (lf 3506557)) (node (node (lf 127005338443943) (lf 8264961094718503436332) (lf 127005338443943) (lf 127005338443943)) (node (lf 130305886871693) (lf 8707601867903835865096) (lf 130305886871693) (lf 130305886871693)) (node (lf 1657386792662171752) (lf 828753596270444582) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 1008900880973979692))) (node (node (node (lf 9740205152083657170950) (lf 8855148807692109463576) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 16308953267) (lf 8265042165009354391606) (lf 16308953267) (lf 16308953267)) (node (lf 778323) (lf 1098956382189256718) (lf 778323) (lf 778323)) (node (lf 3244303) (lf 118760409792580) (lf 3244303) (lf 3244303))) (node (node (lf 99516071190675) (lf 7527028273677414498334) (lf 99516071190675) (lf 99516071190675)) (node (lf 516157) (lf 1130537656284774412) (lf 516157) (lf 516157)) (node (lf 1990851) (lf 8707754997987748134934) (lf 1990851) (lf 1990851)) (lf 3260753)) (node (node (lf 253979) (lf 8264925063722461151272) (lf 253979) (lf 253979)) (node (lf 963880284776317062) (lf 138001997496390) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040960235) (lf 17181638688) (lf 16040960235) (lf 16040960235)) (lf 918817891968114712)) (node (node (lf 57727112224777) (lf 1008900880974118956) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929465414) (lf 7305739390291907379208) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577880275) (lf 13153992772) (lf 16577880275) (lf 16577880275)) (lf 98966985932852))))) (node (node (node (node (node (lf 90119) (lf 1008913530995081268) (lf 90119) (lf 90119)) (node (lf 128104447402121) (lf 7379508373079091216430) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412365) (lf 7305793433487435923464) (lf 53331750412365) (lf 53331750412365)) (node (lf 958517) (lf 17181474884) (lf 958517) (lf 958517))) (node (node (lf 10268778629) (lf 7895963151853741735960) (lf 10268778629) (lf 10268778629)) (node (lf 64324987412517) (lf 8265060179407863906358) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827037) (lf 8707538824106122330132) (lf 1827037) (lf 1827037)) (node (lf 3375385) (lf 140750642348100) (lf 3375385) (lf 3375385))) (node (node (lf 810731505810817156) (lf 8855193846986918133790) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 516123) (lf 1130494775867523092) (lf 516123) (lf 516123)) (node (lf 7852597349) (lf 1098997066401480726) (lf 7852597349) (lf 7852597349)) (lf 3490133)) (node (node (lf 1802380) (lf 810740297540993064) (lf 1802380) (lf 1802380)) (node (lf 44535120453701) (lf 138004547862608) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 1099009158747635744) (lf 1941613) (lf 1941613)) (lf 107212584943640))) (node (node (node (lf 1409359877) (lf 109962102161480) (lf 1409359877) (lf 1409359877)) (node (lf 11745452171) (lf 8265042160611307880494) (lf 11745452171) (lf 11745452171)) (node (lf 16309215443) (lf 1044909887320621064) (lf 16309215443) (lf 16309215443)) (node (lf 135805928259798) (lf 15973679214) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 9887797121270128132100) (lf 7527055291976643887128) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1098979476296319140) (lf 1080973869248528456) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 761933) (lf 972878684514353172) (lf 761933) (lf 761933)) (node (lf 3260711) (lf 1108004268877463622) (lf 3260711) (lf 3260711))) (node (node (lf 118208171548823) (lf 7895990176750040891422) (lf 118208171548823) (lf 118208171548823)) (node (lf 516151) (lf 16844980256) (lf 516151) (lf 516151)) (node (lf 16443547813) (lf 1107975676205760544) (lf 16443547813) (lf 16443547813)) (lf 3195235)) (node (node (lf 303139) (lf 963862685006020648) (lf 303139) (lf 303139)) (node (lf 128106595147913) (lf 1130538762373087342) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080994218401956012) (lf 17181212708) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 963857187447791646))) (node (node (node (lf 13221666949) (lf 1008918473160097859) (lf 13221666949) (lf 13221666949)) (node (lf 129753983303844) (lf 819754093462863924) (lf 129753983303844) (lf 129753983303844)) (node (lf 12618104422856248672278) (lf 90169349013516) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056427) (lf 17181884534) (lf 2056427) (lf 2056427))) (node (node (lf 43433863667727) (lf 819738700300075032) (lf 43433863667727) (lf 43433863667727)) (node (lf 101717107859607) (lf 1080987063388209230) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967038111) (lf 8707601875600417259542) (lf 14967038111) (lf 14967038111)) (node (lf 3359035) (lf 1099005866923688040) (lf 3359035) (lf 3359035))) (node (node (lf 1253401) (lf 8855256897381701435422) (lf 1253401) (lf 1253401)) (node (lf 565315) (lf 16845832248) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 118759604289568) (lf 15638257863) (lf 15638257863)) (lf 3408249)) (node (node (lf 8412490009117514285188) (lf 7527082324569524437036) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 59928820162635) (lf 8781325793804024987656) (lf 59928820162635) (lf 59928820162635)) (node (lf 131957436268774) (lf 9003074047650059616292) (lf 131957436268774) (lf 131957436268774)) (lf 810742501865848876))) (node (node (node (lf 10134610055) (lf 1008923977362178134) (lf 10134610055) (lf 10134610055)) (node (lf 855780147877691534) (lf 963869282075787316) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311441666201) (lf 7305649321597894688782) (lf 119311441666201) (lf 119311441666201)) (node (lf 3449251) (lf 1108004267937939512) (lf 3449251) (lf 3449251))) (node (node (lf 10134659219) (lf 963853888912998424) (lf 10134659219) (lf 10134659219)) (node (lf 3825541145) (lf 1130533257969762312) (lf 3825541145) (lf 3825541145)) (node (lf 1925349) (lf 972878684648570902) (lf 1925349) (lf 1925349)) (lf 3457353)) (node (node (lf 101715094462601) (lf 1008893184392724510) (lf 101715094462601) (lf 101715094462601)) (node (lf 918844288368394372) (lf 891820483057057819) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608430249) (lf 140750776483872) (lf 128108608430249) (lf 128108608430249)) (lf 3473791)) (node (node (lf 8486322021408760414342) (lf 8855337969871575646252) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1062962225558880396) (lf 107761266884616) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 141303419363565) (lf 1108004266729979942) (lf 141303419363565) (lf 141303419363565)) (lf 900815587817930787)))) (node (node (node (node (lf 1204357) (lf 100061195821110) (lf 1204357) (lf 1204357)) (node (lf 128105521160329) (lf 7896017207143898185774) (lf 128105521160329) (lf 128105521160329)) (node (lf 62128917192783) (lf 8707745983091911983112) (lf 62128917192783) (lf 62128917192783)) (node (lf 134706416615604) (lf 129755660517446) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 13490135177) (lf 6641602569237720039448) (lf 13490135177) (lf 13490135177)) (node (lf 93091568025198314593337380) (lf 1080963973643878454) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1827027) (lf 118757188173844) (lf 1827027) (lf 1827027)) (node (lf 3408159) (lf 1108004268743245892) (lf 3408159) (lf 3408159))) (node (node (lf 30238650343447) (lf 7527046288075924013086) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564843) (lf 1130533258775068692) (lf 1564843) (lf 1564843)) (node (lf 7315693637) (lf 9076870023447705403414) (lf 7315693637) (lf 7315693637)) (lf 3490135)) (node (node (lf 86441664234464075638292494) (lf 7896026211044618059816) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 44535120453641) (lf 17181925456) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584194661) (lf 91270471270436) (lf 7584194661) (lf 7584194661)) (lf 756694358199435294))) (node (node (node (lf 4630618117) (lf 963880284506996808) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 7896125293534955274286) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327135043605) (lf 1107960283043332104) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805122822326) (lf 129757942218856) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 13758472331) (lf 8264925054926368129048) (lf 13758472331) (lf 13758472331)) (node (lf 1499191) (lf 963882476215320652) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 1062930883168305172) (lf 1826911) (lf 1826911)) (node (lf 3457325) (lf 9076897071433748742214) (lf 3457325) (lf 3457325))) (node (node (lf 118208171532435) (lf 7379508364282998194206) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564855) (lf 138004682096672) (lf 1564855) (lf 1564855)) (node (lf 7449944167) (lf 13153894432) (lf 7449944167) (lf 7449944167)) (lf 3178857)) (node (node (lf 1368227) (lf 1080956277062533160) (lf 1368227) (lf 1368227)) (node (lf 128107668906121) (lf 7231790284410349322248) (lf 128107668906121) (lf 128107668906121)) (node (lf 7584211051) (lf 9002839860469435924516) (lf 7584211051) (lf 7584211051)) (lf 774711505823563816))) (node (node (node (lf 2617319431) (lf 5637783619) (lf 2617319431) (lf 2617319431)) (node (lf 61026049810471) (lf 8855256909476329340980) (lf 61026049810471) (lf 61026049810471)) (node (lf 122610110881943) (lf 17181016076) (lf 122610110881943) (lf 122610110881943)) (node (lf 208914457788476) (lf 9002893914660080746552) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 10671480967) (lf 8855256894083166552088) (lf 10671480967) (lf 10671480967)) (node (lf 9076653869361651925158) (lf 138005084799003) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585320401457348640) (lf 8781397859094644441110) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3547567) (lf 1108019663248212084) (lf 3547567) (lf 3547567))) (node (node (lf 31338296188951) (lf 8265042151815214858270) (lf 31338296188951) (lf 31338296188951)) (node (lf 1614019) (lf 2056408) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 107757508788256) (lf 16040911015) (lf 16040911015)) (lf 3187075)) (node (node (lf 30239724216359) (lf 8264952087519248678956) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388872717) (lf 74772159660040) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957436235950) (lf 107763280150566) (lf 131957436235950) (lf 131957436235950)) (lf 918828887084392492))) (node (node (node (lf 13355901063) (lf 6715326495137909162008) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664227982) (lf 1008905279020630068) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 123159866687640) (lf 129751902421006) (lf 123159866687640) (lf 123159866687640)) (node (lf 3178761) (lf 891820483728162884) (lf 3178761) (lf 3178761))) (node (node (lf 14161207443) (lf 1080947480969510936) (lf 14161207443) (lf 14161207443)) (node (lf 12416639129) (lf 1130484879725854732) (lf 12416639129) (lf 12416639129)) (node (lf 1925351) (lf 9076626829067826954262) (lf 1925351) (lf 1925351)) (lf 3457357)) (node (node (lf 119307280490633) (lf 8855446048566051340318) (lf 119307280490633) (lf 119307280490633)) (node (lf 1630279) (lf 118760409694235) (lf 1630279) (lf 1630279)) (node (lf 132506789159081) (lf 130849266335776) (lf 132506789159081) (lf 132506789159081)) (lf 774702703288090648)) (node (node (lf 22542605918217) (lf 8265060173910305767468) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535523139655) (lf 127552476479496) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507124990184) (lf 14497022008) (lf 132507124990184) (lf 132507124990184)) (lf 95663149309998)))) (node (node (node (node (lf 1335431) (lf 1008906378532012067) (lf 1335431) (lf 1335431)) (node (lf 1044936279962468488) (lf 7527091332868290822190) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 62128917192777) (lf 891787498379329544) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023543) (lf 15570108496) (lf 2023543) (lf 2023543))) (node (node (lf 9597722763) (lf 774702704026288152) (lf 9597722763) (lf 9597722763)) (node (lf 101716973740181) (lf 8265105215404137693238) (lf 101716973740181) (lf 101716973740181)) (node (lf 2056395) (lf 7305649324896429572116) (lf 2056395) (lf 2056395)) (node (lf 3244321) (lf 1153051260133146692) (lf 3244321) (lf 3244321))) (node (node (lf 47832447049751) (lf 8264916051025648255006) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056363) (lf 16845553686) (lf 2056363) (lf 2056363)) (node (lf 15906709733) (lf 11006148640) (lf 15906709733) (lf 15906709733)) (lf 3490139)) (node (node (lf 104464276177038) (lf 900812289685913640) (lf 104464276177038) (lf 104464276177038)) (node (lf 57729259970569) (lf 138005219836022) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693613) (lf 108862657576996) (lf 7315693613) (lf 7315693613)) (lf 810734798842003486))) (node (node (node (lf 9463472261) (lf 1080973874818842696) (lf 9463472261) (lf 9463472261)) (node (lf 11068532857727317475340) (lf 1008901980485697582) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12544308434414017740820) (lf 1071975467697684488) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986815033) (lf 130857722298476) (lf 7986815033) (lf 7986815033))) (node (node (lf 1417357) (lf 7527082313574408159256) (lf 1417357) (lf 1417357)) (node (lf 65424633159703) (lf 1008918473160163404) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510338079) (lf 891795194289324054) (lf 6510338079) (lf 6510338079)) (node (lf 3326259) (lf 134154915053648) (lf 3326259) (lf 3326259))) (node (node (lf 118209782210711) (lf 8264952079822667284510) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292319) (lf 1130534359360454692) (lf 12819292319) (lf 12819292319)) (node (lf 7986864231) (lf 15570108448) (lf 7986864231) (lf 7986864231)) (lf 3211631)) (node (node (lf 29140078370853) (lf 6641611587432091074604) (lf 29140078370853) (lf 29140078370853)) (node (lf 1044953874296258696) (lf 8707529810309797806088) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 62129856700463) (lf 972886382169604132) (lf 62129856700463) (lf 62129856700463)) (lf 918826688060915747))) (node (node (node (lf 4764852231) (lf 123158389325902) (lf 4764852231) (lf 4764852231)) (node (lf 91277957943849737030778894) (lf 8265042163909842763828) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9076798002144061571270) (lf 675618014800035854) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 210014640521278) (lf 1062950674377605176) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 9597722761) (lf 8265042148516679974936) (lf 9597722761) (lf 9597722761)) (node (lf 9076653868811560468630) (lf 882780298318929928) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 141302345474265) (lf 10066984982) (lf 141302345474265) (lf 141302345474265)) (node (lf 3293509) (lf 9076897093423981297774) (lf 3293509) (lf 3293509))) (node (node (lf 31337759285257) (lf 7896125284738862252062) (lf 31337759285257) (lf 31337759285257)) (node (lf 1613893) (lf 16846323828) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 1071964470836232224) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3416479)) (node (node (lf 88859811120685952352403462) (lf 819749695416352812) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939109294114947084) (lf 1071931485487104008) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856946257) (lf 134151559610406) (lf 62129856946257) (lf 62129856946257)) (lf 107213927120940))) (node (node (node (lf 9740061028098481635332) (lf 711652309645639704) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12282405043) (lf 7527172402059630149686) (lf 12282405043) (lf 12282405043)) (node (lf 778333) (lf 1153022669206519822) (lf 778333) (lf 778333)) (node (lf 3326217) (lf 9002902928456405270596) (lf 3326217) (lf 3326217))) (node (node (lf 46732801122309) (lf 6641584558137745408030) (lf 46732801122309) (lf 46732801122309)) (node (lf 101716973658265) (lf 1130504670935449612) (lf 101716973658265) (lf 101716973658265)) (node (lf 1990891) (lf 8707745990788493377558) (lf 1990891) (lf 1990891)) (lf 3178833)) (node (node (lf 972861642219094152) (lf 7379481348182792060968) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 98531217821732469624815622) (lf 1130534361507938372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080992019110232232) (lf 130856380121120) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 878300893584719896)) (node (node (lf 57727112241161) (lf 1008900880974069804) (lf 57727112241161) (lf 57727112241161)) (node (lf 61028331806735) (lf 135249057988616) (lf 61028331806735) (lf 61028331806735)) (node (lf 7986913395) (lf 135252279214136) (lf 7986913395) (lf 7986913395)) (lf 918833290969448500)))) (node (node (node (node (lf 1335443) (lf 1080963977066709046) (lf 1335443) (lf 1335443)) (node (lf 3020251147) (lf 8855256906177794457646) (lf 3020251147) (lf 3020251147)) (node (lf 12396716473473078771784) (lf 9002902895471056437256) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 974903) (lf 16509747280) (lf 974903) (lf 974903))) (node (node (lf 13624270987) (lf 8855211858086892765208) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025317) (lf 918844280784126024) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510321741) (lf 127553281785876) (lf 6510321741) (lf 6510321741)) (node (lf 3260709) (lf 1098987168514834502) (lf 3260709) (lf 3260709))) (node (node (lf 100615582834835) (lf 7379481342685233922078) (lf 100615582834835) (lf 100615582834835)) (node (lf 499757) (lf 107756703186971) (lf 499757) (lf 499757)) (node (lf 16443613413) (lf 118758261948448) (lf 16443613413) (lf 16443613413)) (lf 3440993)) (node (node (lf 53328528793625) (lf 918826688195428392) (lf 53328528793625) (lf 53328528793625)) (node (lf 128106595147973) (lf 1130538761970434152) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507057627309) (lf 129753378816036) (lf 132507057627309) (lf 132507057627309)) (lf 918841536971112478))) (node (node (node (lf 10000375941) (lf 112155823800387) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125925) (lf 8855401021365870575662) (lf 130303739125925) (lf 130303739125925)) (node (lf 65426781003847) (lf 9003074032256896827400) (lf 65426781003847) (lf 65426781003847)) (node (lf 206716105818168) (lf 135255903092846) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 13758472325) (lf 8264952076524132401176) (lf 13758472325) (lf 13758472325)) (node (lf 93696104730989123407757334) (lf 117653516222542) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6375989279) (lf 140747554947094) (lf 6375989279) (lf 6375989279)) (node (lf 3522869) (lf 140753058463824) (lf 3522869) (lf 3522869))) (node (node (lf 7896026205551489900690) (lf 819741998834958366) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 17181425848) (lf 1130533259983028262) (lf 17181425848) (lf 17181425848)) (node (lf 7986798631) (lf 16509747232) (lf 7986798631) (lf 7986798631)) (lf 3457393)) (node (node (lf 99517413531813) (lf 7895990184446622285868) (lf 99517413531813) (lf 99517413531813)) (node (lf 13758980235) (lf 7305586267904576503816) (lf 13758980235) (lf 13758980235)) (node (lf 7449731119) (lf 1098997067341004836) (lf 7449731119) (lf 7449731119)) (lf 963877533915988008))) (node (node (node (lf 9597689991) (lf 123151745450051) (lf 9597689991) (lf 9597689991)) (node (lf 105015105872015) (lf 7896125296833490157620) (lf 105015105872015) (lf 105015105872015)) (node (lf 9076798002144061472918) (lf 1098956382188863502) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248944352) (lf 140749837041720) (lf 17248944352) (lf 17248944352))) (node (node (lf 1147016) (lf 7896125281440327368728) (lf 1147016) (lf 1147016)) (node (lf 3825655849) (lf 137997836746760) (lf 3825655849) (lf 3825655849)) (node (lf 140752589652184) (lf 135249997512726) (lf 140752589652184) (lf 140752589652184)) (lf 3227975)) (node (node (lf 10330428900450345598984) (lf 963857187447881758) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 97926681079912863791333380) (lf 138001057972280) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047028777) (lf 108857020432416) (lf 7047028777) (lf 7047028777)) (lf 3359103)) (node (node (lf 127005875364007) (lf 8855256905078282829868) (lf 127005875364007) (lf 127005875364007)) (node (lf 121509793800333) (lf 9002749773083725561864) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657386792662171728) (lf 118758396526630) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 1008913530458210348))) (node (node (node (lf 9740205152083657170948) (lf 6420223625954293252120) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 16308920467) (lf 8855337975369133785142) (lf 16308920467) (lf 16308920467)) (node (lf 778315) (lf 1098997065864609806) (lf 778315) (lf 778315)) (node (lf 3195157) (lf 1044942872669454404) (lf 3195157) (lf 3195157))) (node (node (lf 12147925139) (lf 756691604051656734) (lf 12147925139) (lf 12147925139)) (node (lf 499763) (lf 1130538755796418572) (lf 499763) (lf 499763)) (node (lf 1990819) (lf 1044917583902015510) (lf 1990819) (lf 1990819)) (lf 3375445)) (node (node (lf 221195) (lf 8855220874082240544808) (lf 221195) (lf 221195)) (node (lf 1035937878814244998) (lf 118760543928347) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906726091) (lf 1099005860212703264) (lf 15906726091) (lf 15906726091)) (lf 918841536568459288)) (node (node (lf 57728185999369) (lf 1080958476085788716) (lf 57728185999369) (lf 57728185999369)) (node (lf 100948774286038799349235726) (lf 828737103596027912) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9224480056519836713138) (lf 14497120324) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 107214463991860))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 918834384642531382) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716168319113) (lf 7527082325669036064814) (lf 101716168319113) (lf 101716168319113)) (node (lf 62127843434573) (lf 882780299124572168) (lf 62127843434573) (lf 62127843434573)) (node (lf 7852433461) (lf 13288210502) (lf 7852433461) (lf 7852433461))) (node (node (lf 11342520453) (lf 8264898033328603856920) (lf 11342520453) (lf 11342520453)) (node (lf 64325255864357) (lf 8855355989767643299894) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810643) (lf 8781325800401094754324) (lf 1810643) (lf 1810643)) (node (lf 3408153) (lf 1044953873959944260) (lf 3408153) (lf 3408153))) (node (node (lf 1237015) (lf 6641602572536254922782) (lf 1237015) (lf 1237015)) (node (lf 417835) (lf 16845537300) (lf 417835) (lf 417835)) (node (lf 7047258181) (lf 1108004265656238102) (lf 7047258181) (lf 7047258181)) (lf 3359063)) (node (node (lf 14765162636) (lf 8264952085320225423400) (lf 14765162636) (lf 14765162636)) (node (lf 57729259987013) (lf 138004682096720) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584194667) (lf 140753461166112) (lf 7584194667) (lf 7584194667)) (lf 963877532842246168))) (node (node (node (lf 2483101701) (lf 109964249645128) (lf 2483101701) (lf 2483101701)) (node (lf 15772016811) (lf 8855337970971087274030) (lf 15772016811) (lf 15772016811)) (node (lf 14430134419) (lf 1062924286098538504) (lf 14430134419) (lf 14430134419)) (node (lf 135805928259766) (lf 16376332404) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1155211) (lf 783709903281045528) (lf 1155211) (lf 1155211)) (node (lf 1098979476296319124) (lf 1008916274136907848) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101305037) (lf 7305793440084505690132) (lf 15101305037) (lf 15101305037)) (node (lf 3309863) (lf 8707908146763358076998) (lf 3309863) (lf 3309863))) (node (node (lf 100615582834823) (lf 8264925058224903012382) (lf 100615582834823) (lf 100615582834823)) (node (lf 4228243487) (lf 14495776795) (lf 4228243487) (lf 4228243487)) (node (lf 15369543845) (lf 140748494503968) (lf 15369543845) (lf 15369543845)) (lf 3260771)) (node (node (lf 319523) (lf 1008898681950814248) (lf 319523) (lf 319523)) (node (lf 128107668906181) (lf 1130538762775740532) (lf 128107668906181) (lf 128107668906181)) (node (lf 1067481769849749676) (lf 7231952429390097743908) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 1008893184392585246))) (node (node (node (lf 13221798021) (lf 1008918479804039244) (lf 13221798021) (lf 13221798021)) (node (lf 129753983303820) (lf 819754093865517108) (lf 129753983303820) (lf 129753983303820)) (node (lf 119311441748167) (lf 107761535320076) (lf 119311441748167) (lf 119311441748167)) (node (lf 208914994790492) (lf 7305793459875714990136) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 9961593105864873598982) (lf 819738700702728216) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 135802102669479) (lf 1080981565829988436) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843297) (lf 8781388851895389683734) (lf 1843297) (lf 1843297)) (node (lf 3440955) (lf 1108013066178445416) (lf 3440955) (lf 3440955))) (node (node (lf 18143619768341) (lf 7527172388865490616350) (lf 18143619768341) (lf 18143619768341)) (node (lf 581699) (lf 16845930564) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 1071957873766367264) (lf 15638257831) (lf 15638257831)) (lf 3424633)) (node (node (lf 8412526037914533249156) (lf 810742496161595436) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535388921869) (lf 9002686722688942260232) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080995317913796782) (lf 1153051257985663012) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 878300894926897196))) (node (node (node (lf 11208351879) (lf 6346391613663047041048) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260774) (lf 1008905279020580916) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 123709622395033) (lf 9002749776382260445198) (lf 123709622395033) (lf 123709622395033)) (node (lf 3482023) (lf 1153049060304551992) (lf 3482023) (lf 3482023))) (node (node (lf 12013707411) (lf 1008889885857792024) (lf 12013707411) (lf 12013707411)) (node (lf 12416639157) (lf 1130534357481406472) (lf 12416639157) (lf 12416639157)) (node (lf 1990885) (lf 8707691947592964833302) (lf 1990885) (lf 1990885)) (lf 3375437)) (node (node (lf 119307280507017) (lf 1080950779504394270) (lf 119307280507017) (lf 119307280507017)) (node (lf 8412634141899923931268) (lf 1130512371275055172) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789388489) (lf 14496170016) (lf 132506789388489) (lf 132506789388489)) (lf 3506559)) (node (node (lf 8486322024707295297670) (lf 918828887218683948) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062970472097464460) (lf 108860778528776) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 141303419363561) (lf 8707908129171172032550) (lf 141303419363561) (lf 141303419363561)) (lf 900815593925050414)))) (node (node (node (node (lf 1335429) (lf 107214598209590) (lf 1335429) (lf 1335429)) (node (lf 828755251310133384) (lf 8264952088618760306734) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 53331750395977) (lf 9002893888271801679880) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443654324) (lf 130855172161606) (lf 16443654324) (lf 16443654324))) (node (node (lf 13490266249) (lf 6715389545532692463640) (lf 13490266249) (lf 13490266249)) (node (lf 93091568025198314593337364) (lf 963870381587464246) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1827019) (lf 1062930883167911956) (lf 1827019) (lf 1827019)) (node (lf 3440927) (lf 8707908145663846449220) (lf 3440927) (lf 3440927))) (node (node (lf 47830836387863) (lf 774706002561171486) (lf 47830836387863) (lf 47830836387863)) (node (lf 2056383) (lf 1130534358286712852) (lf 2056383) (lf 2056383)) (node (lf 7852564549) (lf 1153052356557783062) (lf 7852564549) (lf 7852564549)) (lf 3359067)) (node (node (lf 86441664369572614550798358) (lf 8264961092519480180776) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 57729259986953) (lf 138004280311912) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584194637) (lf 8707610890496253411364) (lf 7584194637) (lf 7584194637)) (lf 774706001822973982))) (node (node (node (lf 2483200005) (lf 1008916280780783688) (lf 2483200005) (lf 2483200005)) (node (lf 59926403964965) (lf 8265060175009817395246) (lf 59926403964965) (lf 59926403964965)) (node (lf 12544308438262509879364) (lf 140746615816200) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1112522164304265398) (lf 130857453863016) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1155205) (lf 8855220865286147522584) (lf 1155205) (lf 1155205)) (node (lf 31339772698647) (lf 1008918473160114252) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510338135) (lf 1098997066267262996) (lf 6510338135) (lf 6510338135)) (node (lf 3457327) (lf 127557845188688) (lf 3457327) (lf 3457327))) (node (node (lf 118209782145171) (lf 7527082316872943042590) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564847) (lf 138005219033120) (lf 1564847) (lf 1564847)) (node (lf 7986815079) (lf 13288128544) (lf 7986815079) (lf 7986815079)) (lf 3211625)) (node (node (lf 1400995) (lf 8265105207707556298792) (lf 1400995) (lf 1400995)) (node (lf 1044953874296258756) (lf 7305577260705321746440) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7584211047) (lf 7305793448880598712356) (lf 7584211047) (lf 7584211047)) (lf 878296496611885096))) (node (node (node (lf 4764803079) (lf 117653516173379) (lf 4764803079) (lf 4764803079)) (node (lf 61026049777679) (lf 7527172400960118521908) (lf 61026049777679) (lf 61026049777679)) (node (lf 135804250415303) (lf 1153029266142167052) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711431637323710524) (lf 891813886658396216) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 11745222791) (lf 7527172385566955733016) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925142) (lf 1130484879457419272) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585320401457250336) (lf 101165136543766) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178821) (lf 140753864687732) (lf 3178821) (lf 3178821))) (node (node (lf 31337759301641) (lf 8855337962174994251806) (lf 31337759301641) (lf 31337759301641)) (node (lf 1630403) (lf 16846225512) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 118760409694240) (lf 16577781959) (lf 16577781959)) (lf 3219847)) (node (node (lf 88859811120685952419553314) (lf 8855247897879028072492) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 59928820162573) (lf 118756382867464) (lf 59928820162573) (lf 59928820162573)) (node (lf 131407344877742) (lf 11140726822) (lf 131407344877742) (lf 131407344877742)) (lf 918841537910636588))) (node (node (node (lf 13356032135) (lf 7379409281792660979736) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 1080962874132299828) (lf 1466419) (lf 1466419)) (node (lf 119311374549144) (lf 134149948997646) (lf 119311374549144) (lf 119311374549144)) (node (lf 3211529) (lf 972886384317087812) (lf 3211529) (lf 3211529))) (node (node (lf 945853788350218387) (lf 8265105198911463276568) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 101717107875993) (lf 137998104789004) (lf 101717107875993) (lf 101717107875993)) (node (lf 1990887) (lf 7305793441184017317910) (lf 1990887) (lf 1990887)) (lf 3490125)) (node (node (lf 119309428007061) (lf 7379472340983537303592) (lf 119309428007061) (lf 119309428007061)) (node (lf 47834058006599) (lf 138003206406212) (lf 47834058006599) (lf 47834058006599)) (node (lf 1080992019110461640) (lf 134148203872288) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 878296495538143256)) (node (node (lf 57727112241189) (lf 8855355984270085161004) (lf 57727112241189) (lf 57727112241189)) (node (lf 52232238784583) (lf 129751499767816) (lf 52232238784583) (lf 52232238784583)) (node (lf 140753663541484) (lf 127555697705016) (lf 140753663541484) (lf 140753663541484)) (lf 1008901980485607470)))) (node (node (node (node (lf 1597575) (lf 1008906383028650038) (lf 1597575) (lf 1597575)) (node (lf 1044936279962452104) (lf 819750794927980590) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 101553901350691461298487368) (lf 972886380290555912) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 974963) (lf 15838576720) (lf 974963) (lf 974963))) (node (node (lf 11476770955) (lf 774702704428941336) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025331) (lf 8855401025763917086774) (lf 134702591025331) (lf 134702591025331)) (node (lf 1126021967398977738) (lf 107762072190996) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3277089) (lf 118760544010310) (lf 3277089) (lf 3277089))) (node (node (lf 84022336846697872777953286) (lf 8855211861385427648542) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 137451705614506) (lf 1130531059885998102) (lf 137451705614506) (lf 137451705614506)) (node (lf 16443580645) (lf 828752495148040224) (lf 16443580645) (lf 16443580645)) (lf 3318163)) (node (node (lf 122056462221454) (lf 900812290088566824) (lf 122056462221454) (lf 122056462221454)) (node (lf 57729796874249) (lf 1130533264412213352) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315497005) (lf 11006509092) (lf 7315497005) (lf 7315497005)) (lf 819744752982736926))) (node (node (node (lf 10000343173) (lf 112155421147171) (lf 10000343173) (lf 10000343173)) (node (lf 11068532865973856059404) (lf 963865983540953134) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 102762974726246480931749908) (lf 8707908112678497615880) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852597305) (lf 134156257230956) (lf 7852597305) (lf 7852597305))) (node (node (lf 1679501) (lf 810731501045317656) (lf 1679501) (lf 1679501)) (node (lf 93696104730989123407855654) (lf 1080976068271833164) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778327) (lf 118757322391574) (lf 778327) (lf 778327)) (node (lf 3375413) (lf 135254426697808) (lf 3375413) (lf 3375413))) (node (node (lf 118209782145159) (lf 8855247890182446678046) (lf 118209782145159) (lf 118209782145159)) (node (lf 12819226783) (lf 16845684774) (lf 12819226783) (lf 12819226783)) (node (lf 7449927751) (lf 15838576672) (lf 7449927751) (lf 7449927751)) (lf 3285391)) (node (node (lf 55528357437477) (lf 7379481350381815316524) (lf 55528357437477) (lf 55528357437477)) (node (lf 1044953874296242312) (lf 8781316786604770230280) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449960527) (lf 8560181053094384680996) (lf 7449960527) (lf 7449960527)) (lf 918841537642201128))) (node (node (node (lf 2617434119) (lf 131954482479182) (lf 2617434119) (lf 2617434119)) (node (lf 96218744414351) (lf 8855337974269622157364) (lf 96218744414351) (lf 96218744414351)) (node (lf 8191327264458147414166) (lf 9529720846) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 210014103650366) (lf 1071957873766563896) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 9530605704) (lf 8855337958876459368472) (lf 9530605704) (lf 9530605704)) (node (lf 1515577) (lf 1130511267736879112) (lf 1515577) (lf 1515577)) (node (lf 123709958095064) (lf 129752439291926) (lf 123709958095064) (lf 123709958095064)) (lf 3342661)) (node (node (lf 31338296188937) (lf 8265060166213724373022) (lf 31338296188937) (lf 31338296188937)) (node (lf 46734412161093) (lf 16846340214) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908841) (lf 1098986069003108384) (lf 1908841) (lf 1908841)) (lf 3441021)) (node (node (lf 100617059377319) (lf 819749695819005996) (lf 100617059377319) (lf 100617059377319)) (node (lf 100344827939107644646129676) (lf 140746615422984) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856913489) (lf 135251071254566) (lf 62129856913489) (lf 62129856913489)) (lf 963877534184423468))) (node (node (node (lf 9740205143286557491204) (lf 7895918115857467949080) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12148170899) (lf 900819986267308086) (lf 12148170899) (lf 12148170899)) (node (lf 761939) (lf 1062927584633421838) (lf 761939) (lf 761939)) (node (lf 3490059) (lf 9076689904751377694788) (lf 3490059) (lf 3490059))) (node (node (lf 83418980840614172431630340) (lf 6715371534432717832222) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416524441) (lf 1130531059214909452) (lf 12416524441) (lf 12416524441)) (node (lf 1925315) (lf 9076680872263355498518) (lf 1925315) (lf 1925315)) (lf 3211601)) (node (node (lf 972878684850667656) (lf 7527055300772736909352) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 118210990497927) (lf 1130537660042870852) (lf 118210990497927) (lf 118210990497927)) (node (lf 1080992018976014504) (lf 134154915053600) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 819744752580083736)) (node (node (lf 31338833158153) (lf 1080958476085739564) (lf 31338833158153) (lf 31338833158153)) (node (lf 61028197556295) (lf 17180983304) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577896691) (lf 17181376568) (lf 16577896691) (lf 16577896691)) (lf 918841538447507508)))) (node (node (node (node (lf 1597587) (lf 1080963973643788342) (lf 1597587) (lf 1597587)) (node (lf 11745468587) (lf 7527172397661583638574) (lf 11745468587) (lf 11745468587)) (node (lf 12396716473473078755400) (lf 9076689871766028861448) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7986667575) (lf 2097232) (lf 7986667575) (lf 7986667575))) (node (node (lf 909820592747806859) (lf 6641611576436974796824) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 134702591025301) (lf 8265060189303468556360) (lf 134702591025301) (lf 134702591025301)) (node (lf 794717) (lf 129752305074196) (lf 794717) (lf 794717)) (node (lf 3309861) (lf 140750776565830) (lf 3309861) (lf 3309861))) (node (node (lf 118207768879251) (lf 7527055295275178770462) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564735) (lf 138001863180320) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 1044925280483049504) (lf 15906676933) (lf 15906676933)) (lf 3490145)) (node (node (lf 158331889238040) (lf 918826688598081576) (lf 158331889238040) (lf 158331889238040)) (node (lf 110514274869385) (lf 1071986461069115419) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080994218402152652) (lf 130852890460196) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 86866653634590))) (node (node (node (lf 11074117765) (lf 112163272949836) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125901) (lf 8855446057362144362542) (lf 130303739125901) (lf 130303739125901)) (node (lf 65426780905495) (lf 9076870015751124008968) (lf 65426780905495) (lf 65426780905495)) (node (lf 206716105719864) (lf 17181818990) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 13758734477) (lf 8855247886883911794712) (lf 13758734477) (lf 13758734477)) (node (lf 101717107957927) (lf 131948912214094) (lf 101717107957927) (lf 101717107957927)) (node (lf 778271) (lf 90170020102166) (lf 778271) (lf 778271)) (node (lf 3359031) (lf 1099008059235991632) (lf 3359031) (lf 3359031))) (node (node (lf 7896026202252887867526) (lf 819741999237611550) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 17181425848) (lf 1130534359494672422) (lf 17181425848) (lf 17181425848)) (node (lf 6912794663) (lf 2097184) (lf 6912794663) (lf 6912794663)) (lf 3482023)) (node (node (lf 99517145063557) (lf 8264925065921484406828) (lf 99517145063557) (lf 99517145063557)) (node (lf 1053954476615417994) (lf 675614716265152520) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 110620845065368920025317422) (lf 140751985213476) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1008898681950502947))) (node (node (node (lf 10134560903) (lf 123158389325908) (lf 10134560903) (lf 10134560903)) (node (lf 131404458746023) (lf 8265060178308352278580) (lf 131404458746023) (lf 131404458746023)) (node (lf 9076798001593970114710) (lf 140747018076174) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3187075) (lf 1044953873154637880) (lf 3187075) (lf 3187075))) (node (node (lf 1204243) (lf 8265060162915189489688) (lf 1204243) (lf 1204243)) (node (lf 3825655833) (lf 118756382826504) (lf 3825655833) (lf 3825655833)) (node (lf 843877) (lf 17181098006) (lf 843877) (lf 843877)) (lf 3293511)) (node (node (lf 10330428900450345582600) (lf 1008893184392675358) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 97926681115941660810297348) (lf 1130533261190987832) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807456308923179341512744) (lf 118760543928352) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3383707)) (node (node (lf 6715398561535624495238) (lf 7527172396562072010796) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 130305886822541) (lf 91268592222216) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657386792662138960) (lf 1062940778772955174) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 1080958476085649452))) (node (node (node (lf 10268778631) (lf 7379454317788934766616) (lf 10268778631) (lf 10268778631)) (node (lf 8929043885775664726162) (lf 918834384776822838) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 778267) (lf 9003074035555431710734) (lf 778267) (lf 778267)) (node (lf 3277077) (lf 1062957271447371844) (lf 3277077) (lf 3277077))) (node (node (lf 10268876933) (lf 756691604454309918) (lf 10268876933) (lf 10268876933)) (node (lf 499755) (lf 140754333827084) (lf 499755) (lf 499755)) (node (lf 8929278100447367282850) (lf 1062931982679932950) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391829)) (node (node (lf 1212556) (lf 7379508369780556333096) (lf 1212556) (lf 1212556)) (node (lf 8486466154191170060422) (lf 138003206422598) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726059) (lf 1071986461069115424) (lf 15906726059) (lf 15906726059)) (lf 83568118751256)) (node (node (lf 101716168335525) (lf 8855401020266358947884) (lf 101716168335525) (lf 101716168335525)) (node (lf 100949364644900102929465358) (lf 972878683709046792) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007157) (lf 127556503011396) (lf 2007157) (lf 2007157)) (lf 963877534721294388))))) (node (node (node (node (node (lf 1106053) (lf 918841538581725238) (lf 1106053) (lf 1106053)) (node (lf 128105521160357) (lf 810743595673223214) (lf 128105521160357) (lf 128105521160357)) (node (lf 53331750412361) (lf 972885280778911752) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852433461) (lf 14497136710) (lf 7852433461) (lf 7852433461))) (node (node (lf 13490004101) (lf 8855193843688383250456) (lf 13490004101) (lf 13490004101)) (node (lf 64325255864341) (lf 963870381587415094) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810635) (lf 9932374036) (lf 1810635) (lf 1810635)) (node (lf 3424537) (lf 1062968272469459012) (lf 3424537) (lf 3424537))) (node (node (lf 17044108140563) (lf 6715389548831227346974) (lf 17044108140563) (lf 17044108140563)) (node (lf 11584834534455200006170) (lf 137998642053140) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 7047258149) (lf 8707908120375079010326) (lf 7047258149) (lf 7047258149)) (lf 3408215)) (node (node (lf 1302559) (lf 7379517376979811090472) (lf 1302559) (lf 1302559)) (node (lf 40136939708425) (lf 138005084799056) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129722712109) (lf 140753863868448) (lf 62129722712109) (lf 62129722712109)) (lf 1008889885857701912))) (node (node (node (lf 4630585349) (lf 109956800512067) (lf 4630585349) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 918829986730311726) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1089988771729391762) (lf 1071931485487497224) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 135805928128694) (lf 16510550134) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 11610988683) (lf 783709903683698712) (lf 11610988683) (lf 11610988683)) (node (lf 1098977826827436180) (lf 1080973869248577608) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1843421) (lf 882786896194338836) (lf 1843421) (lf 1843421)) (node (lf 3326247) (lf 1153049061244076102) (lf 3326247) (lf 3326247))) (node (node (lf 118207768879239) (lf 8855220868584682405918) (lf 118207768879239) (lf 118207768879239)) (node (lf 516143) (lf 138004279394336) (lf 516143) (lf 516143)) (node (lf 9003074085041038983332) (lf 11140382752) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3309923)) (node (node (lf 417827) (lf 1080956277062484008) (lf 417827) (lf 417827)) (node (lf 119310502109321) (lf 8707493781512778776584) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080994217999302828) (lf 7305739405685070168100) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1008913529518686238))) (node (node (node (lf 1006706695) (lf 1080976068271767619) (lf 1006706695) (lf 1006706695)) (node (lf 129753983254668) (lf 7896026217641687826484) (lf 129753983254668) (lf 129753983254668)) (node (lf 119311441748119) (lf 129751768203276) (lf 119311441748119) (lf 119311441748119)) (node (lf 208914994790460) (lf 882806687403638840) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 10671480971) (lf 7896026202248525037592) (lf 10671480971) (lf 10671480971)) (node (lf 135802102669463) (lf 1080987063388209236) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332689952801) (lf 9002749780780306956310) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522875) (lf 140753327816812) (lf 3522875) (lf 3522875))) (node (node (lf 13745439023113) (lf 900806792127774750) (lf 13745439023113) (lf 13745439023113)) (node (lf 614467) (lf 16845946950) (lf 614467) (lf 614467)) (node (lf 16577847527) (lf 1098979471933243424) (lf 16577847527) (lf 16577847527)) (lf 3449251)) (node (node (lf 8412526040113556504708) (lf 810742496564248620) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 59928551710789) (lf 9127067656) (lf 59928551710789) (lf 59928551710789)) (node (lf 1080995317913796782) (lf 9003083054849314373668) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 819749701120606252))) (node (node (node (lf 13355835527) (lf 6420178589958019465240) (lf 13355835527) (lf 13355835527)) (node (lf 1071952929991475342) (lf 1080962874132250676) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 123159866687688) (lf 108861181181966) (lf 123159866687688) (lf 123159866687688)) (node (lf 3547567) (lf 9003074058645175894072) (lf 3547567) (lf 3547567))) (node (node (lf 14161191059) (lf 1080947480969461784) (lf 14161191059) (lf 14161191059)) (node (lf 101717107974313) (lf 1130537656016338952) (lf 101717107974313) (lf 101717107974313)) (node (lf 1876163) (lf 8781478923887937257494) (lf 1876163) (lf 1876163)) (lf 3391821)) (node (node (lf 119309428007063) (lf 8265105202209998159902) (lf 119309428007063) (lf 119309428007063)) (node (lf 1026930679425286276) (lf 107757508788251) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789388457) (lf 127550328799264) (lf 132506789388457) (lf 132506789388457)) (lf 3539327)) (node (node (lf 1384489) (lf 918828887621337132) (lf 1384489) (lf 1384489)) (node (lf 8707854107422429315212) (lf 9127460872) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 141303419347177) (lf 107764488110136) (lf 141303419347177) (lf 141303419347177)) (lf 900815587818102830)))) (node (node (node (node (lf 1597573) (lf 963870386754863158) (lf 1597573) (lf 1597573)) (node (lf 1044936279962468516) (lf 8855247898978539700270) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 62127843418185) (lf 9076680864566774104072) (lf 62127843418185) (lf 62127843418185)) (node (lf 134706416615604) (lf 17181491270) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 7379454317793297612932) (lf 7379472332187444281368) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 93091568025198314593222676) (lf 1008906378532257846) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 2056415) (lf 1071938082556870676) (lf 2056415) (lf 2056415)) (node (lf 3473695) (lf 9076843027138708570180) (lf 3473695) (lf 3473695))) (node (node (lf 47832447000599) (lf 774706002963824670) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466539) (lf 1130537656821645332) (lf 1466539) (lf 1466539)) (node (lf 7852564517) (lf 9076897045045469675542) (lf 7852564517) (lf 7852564517)) (lf 3391835)) (node (node (lf 86441664369572614550798350) (lf 8855256902879259574312) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 57729796874309) (lf 138004548747372) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584194605) (lf 101166076067876) (lf 7584194605) (lf 7584194605)) (lf 878296495940796446))) (node (node (node (lf 4630683653) (lf 1080973872671359048) (lf 4630683653) (lf 4630683653)) (node (lf 59926403915789) (lf 95663149400110) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544200348022960848916) (lf 1044953869933412360) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7986913385) (lf 134155988795496) (lf 7986913385) (lf 7986913385))) (node (node (lf 11610988677) (lf 6715425574329711493144) (lf 11610988677) (lf 11610988677)) (node (lf 65424767508519) (lf 1080976068271784012) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510338127) (lf 9003074038853966594068) (lf 6510338127) (lf 6510338127)) (node (lf 3506479) (lf 129756868477008) (lf 3506479) (lf 3506479))) (node (node (lf 100615985488007) (lf 810734799580200990) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564831) (lf 17181925408) (lf 1564831) (lf 1564831)) (node (lf 7047274567) (lf 655392) (lf 7047274567) (lf 7047274567)) (lf 3309929)) (node (node (lf 1466531) (lf 8855401018067335692328) (lf 1466531) (lf 1466531)) (node (lf 972888033719779464) (lf 666607517010395144) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584211023) (lf 972885282657959972) (lf 7584211023) (lf 7584211023)) (lf 819747502097350696))) (node (node (node (lf 1543626759) (lf 117660831105102) (lf 1543626759) (lf 1543626759)) (node (lf 11142328850567594852390) (lf 900818886755680308) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119311441649815) (lf 1098997065730392076) (lf 119311441649815) (lf 119311441649815)) (node (lf 210014640652382) (lf 118759604486200) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 11745353871) (lf 900803493592891416) (lf 11745353871) (lf 11745353871)) (node (lf 9076626847213796245654) (lf 16845438984) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1585320401323032608) (lf 107762206408726) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3195205) (lf 1153052362329145452) (lf 3195205) (lf 3195205))) (node (node (lf 18143619751945) (lf 918821190637289502) (lf 18143619751945) (lf 18143619751945)) (node (lf 1663171) (lf 16846258284) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 1044942872669356064) (lf 16577781927) (lf 16577781927)) (lf 3375485)) (node (node (lf 88859811084653856798556166) (lf 7379517379178834346028) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928551661581) (lf 1044909887320227848) (lf 59928551661581) (lf 59928551661581)) (node (lf 1974385) (lf 14496874534) (lf 1974385) (lf 1974385)) (lf 94563235029036))) (node (node (node (lf 7305658333200028598407) (lf 7526983234382605828120) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3691421747) (lf 8855401024664405458996) (lf 3691421747) (lf 3691421747)) (node (lf 1008925627905540248) (lf 17181032462) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3227913) (lf 8560181070686570725444) (lf 3227913) (lf 3227913))) (node (node (lf 1220629) (lf 8855401009271242670104) (lf 1220629) (lf 1220629)) (node (lf 12416622761) (lf 1130494775330652172) (lf 12416622761) (lf 12416622761)) (node (lf 1892547) (lf 882787995705966614) (lf 1892547) (lf 1892547)) (lf 3359055)) (node (node (lf 119309428007049) (lf 7527046293573482151976) (lf 119309428007049) (lf 119309428007049)) (node (lf 98531217821735768226848834) (lf 1130531062973005892) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1080992019110461608) (lf 17180524576) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 783715955561054232)) (node (node (lf 31338833174537) (lf 94563637772332) (lf 31338833174537) (lf 31338833174537)) (node (lf 61028331806791) (lf 130851011411976) (lf 61028331806791) (lf 61028331806791)) (node (lf 140753663541480) (lf 129754720993336) (lf 140753663541480) (lf 140753663541480)) (lf 819754099167117364)))) (node (node (node (node (lf 1204363) (lf 1008913531129298998) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 7896026214343152943150) (lf 1400875) (lf 1400875)) (node (lf 12396644407632502292552) (lf 8560181037701221892104) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 974951) (lf 15972810832) (lf 974951) (lf 974951))) (node (node (lf 13624254603) (lf 7895981166252251250712) (lf 13624254603) (lf 13624254603)) (node (lf 99517816152213) (lf 8855446061760190873654) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810525) (lf 108861583835156) (lf 1810525) (lf 1810525)) (node (lf 3178789) (lf 1044943972181082182) (lf 3178789) (lf 3178789))) (node (node (lf 84023517546404981246148614) (lf 6641611579735509680158) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4094074925) (lf 137999849668640) (lf 4094074925) (lf 4094074925)) (node (lf 15638241477) (lf 882795691481792544) (lf 15638241477) (lf 15638241477)) (lf 3375457)) (node (node (lf 122058542669974) (lf 8265042157312772997160) (lf 122058542669974) (lf 122058542669974)) (node (lf 12101532530700077023300) (lf 1130534363923857512) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 132507057873069) (lf 14496858148) (lf 132507057873069) (lf 132507057873069)) (lf 900827138461597726))) (node (node (node (lf 11074084997) (lf 112155421147203) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238057828838834188) (lf 1008901980485746734) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12544308438262509764628) (lf 9003056017858387312648) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 206716105818216) (lf 135255768875116) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 13758734477) (lf 810731501447970840) (lf 13758734477) (lf 13758734477)) (node (lf 93696104730989123407855638) (lf 8855401037858544992332) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6376054815) (lf 1062931982679539734) (lf 6376054815) (lf 6376054815)) (node (lf 3391797) (lf 1062977062656868432) (lf 3391797) (lf 3391797))) (node (node (lf 6715326495144419672198) (lf 7379517371482252951582) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 17248542905) (lf 138003206160422) (lf 17248542905) (lf 17248542905)) (node (lf 7449927719) (lf 15972810784) (lf 7449927719) (lf 7449927719)) (lf 3375473)) (node (node (lf 88255274378863047984037892) (lf 783720898397323308) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302231115) (lf 82472499068936) (lf 5302231115) (lf 5302231115)) (node (lf 7449960495) (lf 9002902910864219226148) (lf 7449960495) (lf 7449960495)) (lf 92369916166184))) (node (node (node (lf 4764917767) (lf 117653516222531) (lf 4764917767) (lf 4764917767)) (node (lf 131403384971431) (lf 918833285265195060) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798002144061571222) (lf 891790796242812942) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1720439936224313406) (lf 1098979471933440056) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 1163404) (lf 918817892102406168) (lf 1163404) (lf 1163404)) (node (lf 31339772813337) (lf 891787497707888648) (lf 31339772813337) (lf 31339772813337)) (node (lf 140752589668572) (lf 130851950936086) (lf 140752589668572) (lf 140752589668572)) (lf 3162439)) (node (node (lf 10330428900450345598996) (lf 8855355976573503766558) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 55531042086981) (lf 2097403) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584161865) (lf 1107993268392067104) (lf 7584161865) (lf 7584161865)) (lf 3473789)) (node (node (lf 96218610196615) (lf 7896026213243641315372) (lf 96218610196615) (lf 96218610196615)) (node (lf 112713566560397) (lf 90169080578056) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722695761) (lf 17181229094) (lf 62129722695761) (lf 62129722695761)) (lf 1008900885470511148))) (node (node (node (lf 9740205152082650513412) (lf 8264852997332330070040) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12282388627) (lf 7896107283534492270646) (lf 12282388627) (lf 12282388627)) (node (lf 761883) (lf 1071934784022380558) (lf 761883) (lf 761883)) (node (lf 3195149) (lf 1153030369411907652) (lf 3195149) (lf 3195149))) (node (node (lf 10268876947) (lf 7379454321087469649950) (lf 10268876947) (lf 10268876947)) (node (lf 833265998702641304) (lf 1130533258238197772) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1925283) (lf 891795194960723990) (lf 1925283) (lf 1925283)) (lf 3244369)) (node (node (lf 972878684850651272) (lf 783718699374067752) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1035945575462789314) (lf 1130538759554515012) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449976939) (lf 135254426697760) (lf 7449976939) (lf 7449976939)) (lf 878301993096364056)) (node (node (lf 57728185999397) (lf 963864884029325356) (lf 57728185999397) (lf 57728185999397)) (node (lf 61028197523471) (lf 7231952413996934955016) (lf 61028197523471) (lf 61028197523471)) (node (lf 16443662547) (lf 108864805060676) (lf 16443662547) (lf 16443662547)) (lf 98961281540148)))) (node (node (node (node (lf 7158066364012550996100) (lf 918844280247222339) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 900815588220796974) (lf 11611234443) (lf 11611234443)) (node (lf 5839167571) (lf 1153030365385375752) (lf 5839167571) (lf 5839167571)) (node (lf 7986896951) (lf 15571026024) (lf 7986896951) (lf 7986896951))) (node (node (lf 1155085) (lf 6715398552731947221016) (lf 1155085) (lf 1155085)) (node (lf 134702322458773) (lf 8855355999663247949896) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241820749) (lf 130851816718356) (lf 6241820749) (lf 6241820749)) (node (lf 3162407) (lf 1044953874094161990) (lf 3162407) (lf 3162407))) (node (node (lf 87421443301511) (lf 783713201815928862) (lf 87421443301511) (lf 87421443301511)) (node (lf 4228309039) (lf 108856349032475) (lf 4228309039) (lf 4228309039)) (node (lf 15906676901) (lf 1071946878649925664) (lf 15906676901) (lf 15906676901)) (lf 3514795)) (node (node (lf 1297089471455674392) (lf 8265060171711282511912) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 128107668906183) (lf 1130537662727225452) (lf 128107668906183) (lf 128107668906183)) (node (lf 1080994218402152620) (lf 134151425392676) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 107212987547678))) (node (node (node (lf 13221601413) (lf 963882476215304259) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 7379517383576880857140) (lf 130303739076749) (lf 130303739076749)) (node (lf 12618104422856248672326) (lf 1153055654153191432) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 206715971502136) (lf 135256305746036) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 1171471) (lf 7379517368183718068248) (lf 1171471) (lf 1171471)) (node (lf 105015777091751) (lf 1008923970718318670) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101321431) (lf 7231862349700968775702) (lf 15101321431) (lf 15101321431)) (node (lf 3424567) (lf 140753326932048) (lf 3424567) (lf 3424567))) (node (node (lf 7896026205551489900678) (lf 7896026205547059920926) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2097342) (lf 1130537658029604902) (lf 2097342) (lf 2097342)) (node (lf 16040927463) (lf 891813885987192864) (lf 16040927463) (lf 16040927463)) (lf 3252619)) (node (node (lf 125906229469349) (lf 6715425585324827770924) (lf 125906229469349) (lf 125906229469349)) (node (lf 1679437) (lf 8559964864919107715080) (lf 1679437) (lf 1679437)) (node (lf 132507192090799) (lf 8707908128071660404772) (lf 132507192090799) (lf 132507192090799)) (lf 1008913530189774888))) (node (node (node (lf 11208302727) (lf 131948912214083) (lf 11208302727) (lf 11208302727)) (node (lf 131403384938639) (lf 8855355988668131672116) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709622509769) (lf 90169483231246) (lf 123709622509769) (lf 123709622509769)) (node (lf 3293443) (lf 1071975470918910008) (lf 3293443) (lf 3293443))) (node (node (lf 1543675923) (lf 8855355973274968883224) (lf 1543675923) (lf 1543675923)) (node (lf 3825639465) (lf 138003205914632) (lf 3825639465) (lf 3825639465)) (node (lf 106994141370981130044981282) (lf 7231952421693516349462) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3342663)) (node (node (lf 84122774184073) (lf 1080950779504345118) (lf 84122774184073) (lf 84122774184073)) (node (lf 97926681115943859833552900) (lf 1130534360702631992) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 132506789404873) (lf 1071965570347876384) (lf 132506789404873) (lf 132506789404873)) (lf 3408255)) (node (node (lf 8486322024707362447522) (lf 900814489111822380) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1062970472097464516) (lf 8707610875103090622472) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1657386792527921232) (lf 1098969576328790054) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 1080971124496269356))) (node (node (node (lf 11342520455) (lf 7527028270378879615000) (lf 11342520455) (lf 11342520455)) (node (lf 1482805) (lf 918834385179476022) (lf 1482805) (lf 1482805)) (node (lf 680011) (lf 82473304375316) (lf 680011) (lf 680011)) (node (lf 3211543) (lf 1098986069003206724) (lf 3211543) (lf 3211543))) (node (node (lf 12147957909) (lf 7895963155152276619294) (lf 12147957909) (lf 12147957909)) (node (lf 499739) (lf 16845488142) (lf 499739) (lf 499739)) (node (lf 1876069) (lf 1107967979624726550) (lf 1876069) (lf 1876069)) (lf 3424597)) (node (node (lf 14765162636) (lf 7527082322370501181480) (lf 14765162636) (lf 14765162636)) (node (lf 1035945575395639430) (lf 16846094416) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943819) (lf 1099008059235991584) (lf 16040943819) (lf 16040943819)) (lf 107212584894488)) (node (node (lf 101716168335497) (lf 8855446056262632734764) (lf 101716168335497) (lf 101716168335497)) (node (lf 100949364644899552838074382) (lf 8560117987306438590472) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7852679221) (lf 129755526299716) (lf 7852679221) (lf 7852679221)) (lf 1008905279020367907))))))
set_option maxRecDepth 524288 in
private def p24434 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x403a391c06b1f8916f62de84df0e661d34391437b869a01841bd4367802a001c1b3416782ce3fca809c01701a140460b5900f806a023a7efc5171fbd1b0e3ae86c3060d40361978192a0170ab47f05009869a150c1d1837aa00f06ac64550058986400e1978198a0030d2c1b34fff9f6e04f47fec3331f713fee2a0856e9ff30c3c1314ff78ae213943114ff586560ce27f4c3a91fd13fce22882c7027501ee0d2807a9fe3037c08b4fc58a860d341cf8fc49fab13c400f4fcf868a0acc7e78fe107b73f5436e43d787b60f5c24a4fef8e9a1c8c26f4fed8356078a7f5c54307363fa628b85709f470694025807b8a763e8a03cc079000201ea7f3c2c503c505860b08f4e9fcb178429f85c69fbf0d2c7ef448b891616727cac22506291b3e7ca86ce9fc7069429d82b303a13f7e0218fde9fc3069429e81d09eab15147aa4fdf874a0d9a7eec345034a14f40e88373055610e43144fdb8a7a06941a28f0d0c4e13cc21c85c506e6092436e8fd5039d3f6621c86269ddf001c00a8eee9faf3cac36c4fd58e2a1a92225c4f30b99111e225844709293dfe7bc872a891713cc304445b869a0e747bf445988b2122c22d4f3580da3cd27e9c5f50a4213f27e8c5211f013f3e29c843d06e53f3638a86709f9705947e4c05d011d0b462a6806106f90b3e167830905a13f1e28a85708cf31cfc33c4fc5889e0df27e1c00b000e04da1bbc34d06ed1a0639a86809f83019c1bd4f29897e1352645c06d1e511846226837682a7350c09fc153191504ee09f8011027518360d4803d0381169e30884e50c19168e2d384e30b453efe3ab86ab8e7a1aaa7dec525038d3eee2bc85c49f7313040cc41e586660cd40f24fb781c604e2398c6c90e6118ae07181028c4f189c276862a8ba3385470b85d11c253cc60d5854f03c91d9e1968f308d97129c26a44db869612941b444d989b6120c26c46c78ece0c1c36586c69f6b0adc7d9c7610d7f1d1c35f4fb1869614841b44faf89c217127d6c34b0a4a0da27d5c32d0b893ea626084d49f4f06b410f801e9f2301347c84fa58a7e170a7d1c2af03a13e8619683389f3f09242e34ecb8a7a0dc61a283709cc73b2c31a8e629f3b0d1402c83729cbb18c472e4f9b8356152c27e4f99834a0524159807303a2172c335442781d6111c213469f87161a7a7cbc1ff0a96017c0f04f958e9a19b23a5c5cb0e551a7e34f874b00ed3e4e7bc86f29f230d141b880770daf1b5c3a5c74b0cd51d6e3ad875d0df53e3e5a98f8d8c5e2d527c5c62f17113e2610e82629f0f18045874f85885a3e0e3aa86ff8e8e1bfa7c0c34b074e3dfe01c83669efb34ec3178d389edb13f432085f909291a7e1a281a50d3e1b5c0e8861d06e50a5628d85e30b3a0a541ee8f6d0b3d1d4629f856e8cc31d44330871909951d163aa863b0cc7198c3a24f7b893a19121adc34306b50dbe1a2836e9ef31d2c36b4f779a2634cc0f68d26836f068c0db4f7584c6171a7b9c45d08d93dc618c86468bef14fc2b642959ee2178c28d859f0b3a178c32d84d309a2146c2fb83e109261724789832d0672087414a45f78a360f642fb86089ee3178c28d859f0b3a196c2528f6d09aa08f424785c91e260cb419c82958c160a5418a4f6f868614141c7835a9edb1724789832d06720874305829b04813dae1db849b07a13bc61998ef09ed305e4190810b03193d9e0bc83250186063a7b2c6190c9d3d8e18d85950c953d8624c84c89ebf06a401b8523053608140e24f5d80860d8a7adc6551eb33b6438b46878e8e1a1a7abc51706c13d560d582c30402078a7a9c5150add09e613c83149ea3010c0814f4f81c604f27a6c21d048119ee3a6867a9e97149402283648da71c5436946998e9a1a627a4c5431e813d1e07283149e8b11343144f438a5614b471d4379869a0de27a0c34d06f53cf62a4855104c93cd61a68f3c8d133cd43444eed8b5209a21fdc3fb0d1f199434746f19dda1bc279fc5790b853cf62a8837a9e77153c0f14f398356079279bc0e3026d3cd63ae87169e6713cc3054f31843a09a2797c54d06ff0d341bf4f2d869a15441bf46ef8eba1bba33ec7350cf91aee2fa86088ccf199c35d4f2b8e9a1b3a794c55103c51c163ae87048ccb199437846a98ea61aa2793cedf0e311c2e38f870a8e13198c3844f258e161c7c3604f238952060a76ac4a91da93c86367874d0e593c7e30183190c913c7616a83389e3715e42cf47379db2194a2edc7370bb53c6635c87470ea917de32085f709293c5e10e82649e2b15042b6457589c218922b9c57309c215d2789c4ed09e6170a788c4e109c6170a787c4b91dc53c362a386248e6f1d6c3ae87368e77199439d4f0b9db21d3a784c4b90b5e193a783c2f506713c1617883389e0706b40d783149e03087412245dd8ab21772334c6690d7a0ada35bc7530d6d3bfe1a7835109293bf6137828c9df7107c2184ef9883e110a77bc273043a0c5277ac0ff03013bce13782b69de304840cb4eef8a420d9a390c6970b971d2c34f45c98b9213ac2e5465d8cba1c8426f4eed8e7a1d8a775c65504a30944774c7630d5b1cf43564ee78b623b9625e86549dc716bc32a4ee181c6007a39cc5db0c961ce476fc7530ea13b763ae86889db71d94348c71f0d213b663ae875a9daf0bbc19c4ed5817a060a267c3b907bd133626784730999) (q (ReplayFast.packedGroup 6 0x892164c4cb0cea1c62112c4190dea1bcc7958f7909b907762ea8d9c822b089427e40c59a260314164902f03fe412402f81150702365c0b78d951b42014c1f8853906e21b6c33c81dd0cf61d1c65e41dd8586077409d824920691d1e0c4843d12b50b26062811505921d1c1d58d1a8e8f345468e86330c6a348c7e28d20859304541ae8d99022a031402f90491ffe36541c0900f07e2014c29783710db619e42a782c903c209243a38cbca01f363c3198da09fff023408a4fdb9f260dc27e9c4eb0b393d3e2c08095812a089a3a3c04f1ffd1c761e086b2818b031462f46d9865e0cfa062cd8b022a03141aec3ab1b2d031608a83812092365481e86db0dee0fc41b5900f1b32365c1d38d9106ba32f402e80c486bb365c1c0871d0ab21d1a062d03d0dbe1a9c36d86f70cf21b64795853d00a60fc4062824d1b3a0d743a3cfd308350d7628285cf0bae15646cd8fdb0af20d741558f4f192103163a380c486bb00bc1ad835d077e10ac80e8d9ea09304546c983a11b2d1d1e0c3874703a5409e29f85130bc215ba807c08b02293ffe0c480c49fa713142354dad87923dba6d4cecb1f26105a6d3c5130add369627f87509a2f256c0858a86997f15241bf45f98bf240a238ec3811b260fc438e8fdb201e3682649cda31b360a546cf4c619f2610623a9c02b1fa51d362fa90288a1b14341ae43658a2e0d9233fc48d09ad045608a874c88df15042b8411598be410408a846f1b2636541f88cbd0cfe40344a3467f8312344a33dc19306660cd40ee428784ea03b208ac14308de36547ff875302d605bc8208da918c232fc0278d17031236946d3820300be15148138fed1f8e0aac154904907e236b46498db701be00bc143842b022a03d433d867ea09323ec16f892e9b4f1d4c0b7904118c202246d383f11b25369e6d48da71fef15047fb4da79b4a32fc6308d1703120b3c824904508cd36966d383831b49412649d82db11f5411e24181809a3317942b64d179a2e0e0c68c502780be15148134fff81ae00cc6da90411ffe36526d9cdb31b1d33062158a9a997f33041c18cbe9b7300ac2978fd31fae0dca6d7c48d09a91b4637b86d08ea71d4c030873d1b5e0e3c6dc504589820652820c06106f136d628b900098c70eec04e44dd86b613741b84c6198c60e0c630446f9b6a0174237800b027a04e41998033006a0664241817e9b6b020c2374db19e42402a6d4cdb11b6a0e3c6d6446f80ba11bc820808f1f96058c6d45043a0161414017872d1e560d72820c0890e9940fe2978370a01714142ae4fff9b260e246cc4fdd9f26106a237c46f1a253f6e76583db87b63f827e9c3cb1edd36c61c483831b6111be2378fcb1b2d3eb67e785729f3317942b94f6b814a007a237c05d1b2a3eb40448f991b2e11bc7b58c9102a2233c1f88c5e8bef3c442fb4f139e2640a27d6cd9500ba02247cc8d9708de3dac7d68c5e9f9f19641a04fad87060fc416a8c911b2205447e882a91b3e0a1c45a4f9986f2364a7b5c0e31ffd3d9625381829cbb129c0bf4db39b3207c46c5475d8a9607823a9cdb3070636ba3a6c46d1b2d1d1e155813a8e7f15441be473d8a860df239ac5471fb51ca602c8fdc8d3f14ec34f472780923e62392c0451f590a562bc82948e3f0d2c7e9471d80b23f3a38ac05920151c4e3178e5c827f055409f4711896a3d92387c4031ed5063e0bc818e8373068c0dc435f86860d7a0c8c179032106360bc818c831705e40c541d3834a074a1b9c34506e5073e0d281ce839b06940e646b18e3e1ac2048c71f01211c0e38f871c8ddb1c7c38146c98e3e1bb2138c6c904e119ce3648672800b1c5400246dd8e2a1b72375c73d0dd51b8e39e86e28dc31d1c37046b98e8e1ae233ac7530ce91b9e3a986e68d671d7435946bd8eba1af232fc7350cbd1a5639a86948def1cfc37b46938e7e1a4a33bc74d0ced137e39484de8e1b1c9c26f46c58e4a137a240c71109011ace38684808d631c4c24046758e1e1202183c6c5060d09c635982708cbf1ac413840918cea0242002c65f000940f629e805907e20dc27f0c0591fc13f061a68fc083cb06ac0f24fbd83523ef2213c351084d3b2e02c8eca9ecf12ec7b34f5d86963d727abc34b1ead17ee32085fa844f06b411341e1835607820efc1ab03bd0ef61a783bc838f06a40e341c5835207120e1c1a9038507760d581dc86c70d2c1b1436986960da21bec34d06f909f60d7827c838306a40e0436586960d921b0c34b06c10b2603482c89eab01a47aa4f4b86963d2a81dc30f06160b2a81cc119003d40de063801ea06b061c062503380c20dfa818c0611f2f15247a042d187420d3422682d09def13b4270860884bb0cc477b41e383fe017c0d58f970a96095c12e81e2a05f017c0ff8fe68d4f1b2435341e383c640b615e8314a057151c2258f0ca053151c311474b8e96157279dc039074e3f2a164c1ab05923cea813c1ab03ca064a7bfcf7f0ab940960d582c50a9e077a7f3c1ab1fcd18462a68610a0471c6437ec7530df93cb60358f2ca04301b4796501f834a09340e7501d8a3616721aec34306b907460d281d0a037146c35d4c8b8356322a80cc29d0b4d322e1618c8aa02f019c1bf5015804e01da807c2ab0c4d3fce29086089fcf153c7f34fc58bea153c31146718e2a19c403b47318ce61cc42ae473382d2) (ReplayFast.packedGroup 6 0x180c1474efd91a2242418d858f217e0b5477e892b05ca0bbc49b88f70c36452433190d50c0225228a4c7610eaa4254239864a9dfb0b542c7831b0c06191c3aa87570d721aac8a288f705ea0ba443689371dfa451e0788948a28b06cc8a1c231060a0a2a89fc0ef02f944e617282e9227224aa85fc8d11212163c18d8339065a0cac49b90bf0ebe3b7c89f864aa17f186c48d90bf0b62194231cc26f0646180c16c861b051618e415a81b10aaa0724107514184de0b64145513f892e128c0c180b5128944f63018f70a2770bc41a04f23816a3c8a89cc1b311ed424e2589092a26f086411a513583660a2a899c59509461932898c4a31ec544be381843707921322896c3b707a544ae300863aa25312fc26b512789ae136425f846c8e930a3431d86678cce1d22892c6ff0861448e002870c8b33169c76645978b32165c27e50f58106036a812c4b521e914e61958538928f390c8128dd691a3234476a894520fe125c253894b129212c489291271256448c3ac8703128e1322893d07d212a24da4a3c9471295449625887650e0613244a3c403128d448e18c86070c9144861748338a23f12c484a511d8c3618ea88dc0b302fa03dc07e807d01123e9c878475b883e1864218875b0ca5446619490f4815f129426a40a7815e029a88bced91dc712ec1948ee2a22b19ec16751138a8a15b2888c5b10ca9029e053801e87830f04216510f87c2443628e9000a2171ac43ac510984de181c87551078e9e3b64882c4bd2129422e250863b211619227d9c4a71de90ade15b8fb30ca5440e05b80daa20312dc089861d1df143fe13790eaa1fb072415a50eb863243aa87dc54b03bd43e630d8653215218e287bc1eb1ba143d630c8652a1e302cc87850f382f2127418c86c30e9e3c7a878c17d048a090407e90eca1df12ec0618190a1db147c0e250eb851a1ae4874c7550c91439e07f82a4954b0224109463d8ec2198c31e48d1a18a234455280b302fa05a406d4aa5a1c612f4194833906563e845018aa50e9e3b6432a909521bf16ec53a4aa59552437c55290c914a5437e86f8f7aa1cb072c15a50e381fe4386059817ca1bf160c0598d1ca1bb09bc30d81cb056a1afc3b0909494ef186430d8a7687fb0edc1fe50db9b5e0f9286ac5590c71280e5018a21142242948644c4f8b6216bc50f4aa98c02180c52848d19552313c46a90c511a612cc83f8ed5092e233446884110b1a180486c8644a19f016c0684c4f9552313c32c833f065622fc7e784bd11a20b548674c4f897a234c76a907f0166233424b817d11a23d7486a833905aa11c430090d7117e41f42d388b1189e3a2478f83cb21b31d6438184c8a1af186c8559094a1ab0c2c1958245117e160c868d0950c0242263af8edf1ef52aa60cd8aa921122a9425e90d106720cac53c90d385ba433a868d0d321a229e2869caa5028641f452985a708e2181c71250d1897a0b5455290cf8c364254866c601215542260a186591f9e0cfc18580b301ae036c120805b040a4222865c59b016e0912864c4a11e3d2aa68628aa8a18f18043224aa9828602cc0be8aa51552196c238860120323b32554caa9097a0ca419c8fa10656288c53c85b1021619543b286910322030c5504f3780d63cda862c0b31ec9176e2ed8654a187130477850c19f7e08c285fc3270652246a848c335212142f6194865321773b6c0c750b989720edc37850b78b7619521fdc4bb02260db41fd8190a16b1d7c859cedf1e3d1bc632a86f107f942c625086010c9142be093801ea15b3c2c32450ab8c7642a63318760a14f3d8c852cf0b21291b263648764a1471bfc21650a1865a0cfa84cd0990d69427e077909d894e060284dc6210ca5426676c9094a12f12e484ac3232127186c3295091819e3ee2847c2f5068142362a281dea117198c3aa5089806e023a843c70b0ec942163aa86630c7d420e195833ea1030ef424a507f8166060a83ec32b05ca0ce283dc99905be29520e0c041038141e6174857292f7030c4bd507780d60de219ec32b05d60cf27dbc15f1f6d41d628c9073806e070a770c0631dc141c629e81ce886b1acc37d84348ebb01943ae506f81a2024c06d501380c6404c0a0506d8eba097c09980d0a0d7019c7cb5069807a036a286c42b0a1919ee032867aa0cf3f5c7654671870219c282ac04120a941962618198a0c701a41618fec853f0104291829f03894186473840311e1417e383843ea0bb00fc1b1505b86563c12398c52f071a00942838730a0b3089c18a45818b02089a398c73100ed415e2928045200111262248445092903d607a81b89eff14ac2ea83ef1efd4156103851920a70a640e2504d850a4132828c06b1e91413e288835aa09b143c0dc504b8a6a00841f78f908cfb09cc16640f58cfa03d2824c517074a15c281ec55103c11b5e29a804d00420fbc1b886d700e940de1958ed69eff3dfc1b8503586b63c842ae42ad80aa0ab40e8501d8dfe120222bc48308ad403e2708f40a01302dc1f14fff823a03b27e2c519038536c61968ed69a3314fc68c4d238a4a071268ec3391a370c2c1224d158a4a070a34dc061201119f633e869a87d312a40c043e387c6121c1f4475d84be152c79c46f381c640dc7db467b84be1d7233ccdb10ea503160628c5e8a730bac19c423d847a15f404a433b86560cea26ec02b0796))) (q (ReplayFast.packedGroup 6 0x22864c38a111e460c6c24e82df043229cc0df8f630b2a03fc3ab82a10d5606c411847e78a7218dc19683370d6e0c2411681bf0e6b03fc873817d054202b429181c28df3265479190d10b2a264235bca79132e288c30d82db039637cc6e486398a9e077a31bc53906723c1416a81bf062e08b453c89970c0612f413781b321320a2a116c3170c0608b44c38f23093a06cc53986490b2a1d543ab86b90d56450a116c60309660c5c190826f0c6e0a2c0d9899521e608b486846378fce1ad22efc49d1e3d119e0de896d13c2277c29c89cf06520b6c849861b219906f617a81bd13c63f3c4f084b30a72277c04489cf0c02434484a861b0b061d8433186370aaa17ac109875d01b106f62ef863905ea14e419c8309037a06fe5298a3f09660c6c24e9095155242b20dec0ff21ce05f415081a9037a06fc30484f9011202940bb817108ce0474857463985ea3f3c7d98a548bbf05e431c908f0cb20ca425e831704fe1a5429c8a030bbe29ea31cc6f90d2a0bd429c8329062e1cd4849875f0ec21adc35f86630c711cd6508849d1e3e1d3c76c90df10f91be60bc8329097a0c5c34a8539144629e42efc2190d8d176625e83290c4222820d0c1670956234439a81a10bbe26d42d8887d0ebe1d843b186b70d7e198c39d86f912da15642ec858d1e46277237cc2f50a72273c37c8fb313811be618c86388bbf12f419485df0d2b0bd47d045df85262704301896d0ab20b7c87c8539139d068639a88cd0ec61cec3af8edf098a050c2c7831b2162192c32381a1094617f430186950df2177c4ca82f506720c2479190e714b1177e2ac85d90bbe16bc20b48cd919a0bac25e8ee3212a29d2466cfa1189e21f2447d1250ea921f61948ee4905f196c1a047358e6a278479189df13ba127c41787170e363b64331887d1f4226d419285392126273a43ec2d505e20bd44e0896d0c0a156431f47358b1e1cd443e888f09663e847918a1d064a08642d886550ec61ab439d824f0bb207242aa8559154a264243ec73505d60bd417882d51e462a6c526899114e6181418b8559036609bc14586670c7d1f9e76c90928e6b1cd43f3809f0636128c7b187570eb21aac3819137105e288c1498a52905f12cc20884c88fcf05f40c180ff092e2944529831b216212cc20890d88e6b0efc2e785a30e691f8e2e7865a8e6b09fc2d385cf0c06176e32d8ed08b8b0c9477345ad862e06cc16f828e8b5703fc0be42b78822176a149c32d1e09059e468882f02ce3c8c141c58f0b1a27720b3c8d1095620bc43e819b119a129c0c084bd0652173c79185a311ee0a4c196833905aa16ac14186551dda1d843b187650d7e1cec34885d90ab2251c1748ecf0c36042c15d8e370322014439a862702ce113467c428385aa173c2d184bd065216bc15b85d51c5615cc83c905505de3b3c1418d9a856f173c2d18e1485070adc87c8283149d16ae3a787551db2198c32a86530c36385416a85cf0baa18fc715857320f20bbc3018a3e85272344255882f10fa066c46684a71eca060479180ef013e12f419482930b6216ac2d689b50fc61f9c50e831b0946192c3a787550eae3b6437f86630d561bac32986151442180421b843106b20d5c23f865d07a61a5c2ea82390c7e0b8417181b885272344255882f10fa066c46684a71eca060479188cf0b9e168c01d84bd065219543af8edf1dda3d3c1498efd1bdd0a4e2e78337214a171432183150526039408150a58b9e168c29f85471c6e186c76782e9128e15647154efd85ba0ce41958ece928f26444a3896c9ddb20bc4688f230b9e168c7194ecf939e29cc4a3c31b1257128c32548f79e46234441785cf0b463882467c5cf2142313c2e485a31d9d23362e789e11e462a742c8865b0b4611c476342b7897a0ca430d810b056d1b1e30d826f0d8e194a447cf23153921f64478f23119a128c25e887c917f18ec85486529143044c32b8edb032120be46884ab117e20bc44788d50cb2428446788a10976030c19485bb0432094432c88cf214242dc450482f91a212ac45f8f65014a3c8c47b89e3153e168c2ca84a3063620bc4198f65094e060401d80ef065212f4325874f0eaa3b6435c90950ca629ec309832b12560b9413980fb059a0b2c034801e92572a9c300831b14aa169c170828f1cce06cc174899891ef129c32c9126917f22fc4f08f23153a12f418d85950946192c3a787550eae3b6435c86ab212a29e4195907d0672294c16a82e90c0645144cb48bf8966066c4478f23119a126c43ec5950636192c3a787550eae3b6435c86ab212a22fc195907d067222c416a82e90c06451443e423782fa027c11b486d817e3bb23a4c09f227d1abe34886ae89573bf44a684ab05aa4292255cefd129a2344484874910da12ac4a58947093a0c6c17882f505d624ac47b893704de06cc3018f1f1e333c6414544ab90da242418d86591f9e0bc417a82eb125623dc49b826f0366180c14586b50d723b643aa9133128a129426b84ab21291d2677e894d0e9242964a38fcf1295251e46889090636127479189450b2a0ce419584b10c96429449b474991a2242418d8749126e42fc35c8755216225223a4cefd129a2344484831b0c361d2449582ef128e19644a5849d1e4612c48538944928f23dc850891b0396251a3a4d1470c0609bc3a450bf86360b9489c892b228e) (q (ReplayFast.packedGroup 6 0x426a8cdc51f006e07128cccf0b204921b6194886c9a4742d48824045808a348a8cbc5150c15465624683e09527186c549518b897a0ca40c64eed86523bb2150d18b006e0a82827c381209d464e18d91918ab242c4300908498c7165455c444388ea110a055c2230156318a8c7c5a9017e099a8c2d1850e9d46367df8646a17721f419484bd2175462e15091770385462628f859e9f2b190c7ca51878a2615bc275859ea30b3b648c285a910f9461619081791dba3b6477682b1017e1b0c10b8268825f04bc094801e85630c8c25e90dd056206322c0c54b1fd9026604c85808beb17d42ba8608a307421c21f5181884a12528bac60122e921064208845003d45fe77f84a9108945f67859156a2f71d3c85851798c36422a8bbc2a10a460a92154c101055200f40be5175863608d47df864c834312e40d05173863642c232bc7650cad45c6031813684970c7c76c86bd04961b0a8b7c47f088545b61e4904e9ba307dc6e8516988f21bf421850f7a2d2366487b8beaa2d345a40f981f91b151bc625c86f0830b08fc0c2516b97ea375c0f58da285230a4411d516997ae07b45ee516789de13d42e1468d85b60b8c464415b82b61a328b2c48903012a4e30c8a9298270e14609514f8652453a0adc68702b508ee11d8314a2c7065c0318198a2c3040405c817ca2bf1d3c76c909aa2bb2b3c5a181fb1699456e30482a2a2b315043125157864e4092561c5bb15850a5e14b8314a2ab017409e514f843a098c78b80bf0b52453c776515384d2098c2a5915180be3fb28a7cedb10f9453625183cd0c95452e23e86528497092c32851498b36091a85bc4b9216d21b643e886d1dd940e608f903884970c1412582b4a117180484551478c120a928a2c0fb0202007a89cc131032d44ce2bc8242822b0c3c08a512f81f2007a3ebc7d70fb613f2893c58f13d5449613a801ea23718042508edf0c994446132911104d10ee61dc83bb044d446601f83b4822b3c0c08a8314a22f00f47e24fe780ca3f9a888c0651fd918a627284e10c5143e601f8368a0670ed481983aca1e70a4418a50e78b1e34d2868c299048d24ae2c6892a8b83087412145bf8b7e170427e43fb86420fea85ed0e3223513761c184dca1270e248494ed18a623b42836c49908613f9625890d080d301a48364f7f87123dfa33cc38f0cf136e61c48db89df30c9c888450f895a3be20f2c06d03c90a262878288949f01347f249dd880627720c5c4b703151cc60118a4e845b0b7c11646d7897a42f2138c38b0dad05ee0fc8730812305ec04841a7834e09c232fc1a70cbd437625e90dca1370c8c84d504f8062413a838c05920e11436017850c9f6f01747db4fb9863644ca308c34d0c21398e1978fb89cc3398c31786331cc10aee28f82ba9a2b011468a5075841241d239fc06d0e7d3ef60228fbca1bf0cbc4b650dd8652194a84dc4b5213543360ec85c11e2d0976059825d0912061285fc30b048542be26090a98cb2135a853c4cb1eb2194a852c19902cd3cc60328f30857700f411f81c685730aec18082b883cb15441bf84c303ca065a0afc05d01c6057c09e5099889a189a245c51b09150a2614481b8a12701647bf503d9e5640f23a5c0071e81073e3a581cea0f7018c068507985ea0832553c53d00b2172c553504b840219da6c6c3ef1b193e461f88f90a07b14141ad4ff1807a3fc233bc5130ced40ee2ad81669fe3147c11f81c281eb143c14480f48e4f14ec39347218e4206da7f2c38706e13e7e21e884e9ed307ac03b4f638a6e17541c781ed0cf13bf6232846106ed3bb625e818e9dcf001c0684ee58da20d6a768c50103e61572767c06501a139ee036903c9be712f48828edb1ed137be1c5904a80070f2c00146778bce15ba051c5791fc9000e1c1802b0832137437a80030cee028a6dfc5450add33e62a28cf89b1b14d47c84cf9840215ba627c4f30b491cc602687309847178c2a38f3e954f3e7c0e74aa5858a1892528c4eb0b49293e024814700e528fe1ad86cf00ed0bf625982fc944301240a38ff0943b15140f04a11811a15ac1d8418b821a062a098c12b0262007a501c34b069e0f7a4eec49b225926d6258911f1eb2132a099c333098604cc0cb499989da13843074997876a0ebc2a1837e82430ccc0908192930f130c091819492db130c09181968d130ccc097819285fb063c11cc689099508ce11c82fd0465251e73d8c23070e3a5a47bc38307222fe2468c4e109d6233e2d285ea919b15ec1de48a197b236fc0f98d8c8fcf022406d426b89361bb4897426784d60c2c13346f9893643647b146b7896e44620eac1d52076099235ac519038d18de25381be89573b7c85844678c323be2183c7610ca5094688b86e4845b180c18d858f0c8e1d543ab86b90d5645120dfc4bf08c213520dec11319b506862dd82510cad059e46884ab02ce06840df81bd094e060407780ff045a0b5417583070cb205b426c430782f2278c4cc8aa714aa29ec19484bd062e18142d6861b04de1ad435c83071db21af410b82190cae0ad451281c98b5207241968264845b129c0c080ff1f9e0ce429c899920f6295418e832d14f612f486e8a02837f119c0de85390c6e0d0419f82d505e20c7419681bf14f2265c5118a53097a43720dfc22d037d18de29c8637065a0cdc35b84b306121f9c45082db0df1) (ReplayFast.packedGroup 6 0x3dcc7a58ad915ab2b541c5838716d12b5656d838315a92b6623783811ee63d2c5ba8ad9247a2d927b9c38120ae0f7a5bec38b16910f7e103849309120f847f883de88df2dd45a38b7d00fa2dd492092271f16017400a8381040e190c320848f092206a4865851909fa13842378f72a1972dbc1c18b8096fb0e041038037011e0c448658b7d24660112865c20707022dd47c5901122c92df61c0820716ea0c4c7c58d151e96432c2b98b7d244a2e327c5cb6d16fa0e0c5bf4b75870249345ba92511f16081c01b8061011e492c916816f05a248aa925cb7524a2149422d52339fa2492a7c5c207006e018404791a116de3454871804496eb491c926839516ea48547c586330c5e48cc8d98b869f17123c1a681a90912190c24985251eda2e225bac64116da2d647c58b7696b318cc3178b5923662dd2928d24d24822b52927c62f15cd4936923838f1691492e808816f054949260d285f30566137c35381d2a48f2d348d0c1a90a3246827a2c6410a9a3d12921c0271b5947d63218641069a47d291fcb5916de18d45ba52238baa2d428c4c6412445081e10381fd245d081e1038b34a13319047c54b41891e0d2c0d485250912190c2498f6d168246cc3178b3ea02b0aec06d4209870a1432103c209040e2b3a7c5c54d089a188a103c2071f16079c80a922e847f190c71b8afb047e462280ac38d009646cc5a9862f248648fc5aa4f8ba132172c39582070a6248bc0f381a9236640541a58525242a3e2c90dc50316a53e2e7c58395243615727c5c6430926123c2448b79170e3db47c55015a1321a947e6820703ce40541ca839316d140565a2804b202942660f3922f040e14c402581d1055619048d98b530c5e2d545a586252132490c5a351b38c8246ca922d215009619045a3924323662d4a921c5030c5e2d542a38b511efe2d227ecc66b1ef23f647ce51b3853646ca103d22f040e2d32920c38120ad48fe32086230c4a10e415583daa47b0e445bc43db87b63e728d0c6430c820d348d0523b8c86124c247848916ee2d941a68f6ca473429458e52378042008c57552358c821822919c62f1dee2d82512c5af144948c61e7835a90231864408522f861a0ce28acc64122b148b65b6838f16fd48ae5bb863316b148a62279076a44f489c1c4838f16c9489e5bc838516d12d6e5c4863316b548961c48b7ea447148c30452218bfa160c322521f968618cc5aa4209840a08245a68b430c6a2d4c29186330d762d5290ecb510baa2d2290dc5d5168e48662a48b50a42f138431152158c8619040d4834b0a4a13f2909c2490b99484631a8b9e9dcb0f242858ee50839483e1c183c90a160dc4000835a839f14c40e74657897a0c9c7b385bb0d22195a906c19702cd482e260832f032d482605a83e2a40f0aac2e58fe09ed300947b44f9d8a7a3e72838c24920e146ae8d58a70a40b27ec2ca8ab4a4071b4c1af520180be078289cc32f22710f1e085832103190bfe30084a3083e12b47b087170e321bf476f842d0c92191417f83c70d65429e2a18376911f4324303888e83230ca40c84291864e429a0c2c291091206128ffc2e9233946fe19091be957f12c455f50b7864e42da144c02d051147f628a8cf88eb700946ca46f3896a1d6a112c3830449018e03186f28d3f016434f50f3853245948794f5b89623d6c26551fb980e0e3c61742758636192207cc0f904e947e65f381eb1b99372e5f18dcb03de379a8fbc06b06f947d62a884fc84730f7411c4185853206128f9c4e106f947c63188e18a3df0c2415151ed8e4a0ec28f5d0f721e62d3456791e983e62cd28f3cbc71a6607cc69351e5872639e28f1c35109f213bc3128452a3c30d4427c84ef0c4a11728efc49b093228a213ac42504e9477619482fca3b747541b151d98c3a34128ebc49b093220f2853c4b1214d4756080803f02f92fa66cb8dcf03d62fa2627c4e5189d474e25483dea3a30e8406c40b18162007a839c4e909ee16927ffc51f20e509d613a8ffe94a3138452851cf811a0362897c03b225d43e674a8ead071a308211cc51d21f1063625982390319473625684caa39714ac2ae51259e06449418a51c980c203628e3c1a9238b06bc8adc4fb09d2456a8e1c31b0d851e3e3cd91310f1d439618f90e4a28f45dc8a351c1895a10fa8dfc4b702260642307c4f909ce183a8dec08901b1110e2218f1ea377091402090ec849f086412751b99df23c2c49551b79e16192a8dac43d1979062e30681c102f9056e0c5810d02b546ce291860aa353180c8d451b18bae387205cc0b921e946be05f8120817712a407e80baa20f441c8645139898644e28d6c1f31bad46ae4d881b313fd46a63008a6aa34b163c8d240bb817605fa125ced9049611f484a4f6d8a9a3db28d3c4a31e3d469630186468c9b0c64326444b89da112a893c009002e040a631cc630b1a449a631cc6313fd468e28f859c9ee31d547b8427b8c8209ec18a486d9dba3b6443650eb8c0e128407890ea957f12d425c8abea243196c8504ac386564482125c26f049517fe2ff8fee841f06a40d5820e94672b0c51e85af14652b0e2d88ac29e0f0cbc78350fd84ee0b32125c61b04951b1e30d832305b209bc0bc84bd21ba1b5c3638761017e085c35f90fd04c546862a184fca33f3b6477c409984b202628cec32f06713ed619186211f6a)))) (q (q (ReplayFast.packedGroup 6 0x8a41e48b53054a45741628f8c854b264431783b521322d52114c1a90a1a07cc8fa8523234248fc28681f3040e401c16282a483e72d14131800308de07c428691a1169a175c9218f2b0e5a3b4459a4003969e07cc13182071fe208a40d4850d0a3e468400184dd16dd07ce5a2850d23422d340f8802700e214348d082630cba0ed41ef846f0a0a3dbc3668f2b0b961cb40f985850596187c2e791ca8b0b07cc28681f10b0a2cec298804b03a20aac30d8f451c6d161628681a923ea148c2c2465d87be11bc103899103e714348d081f103522d345a781f30a3e47d459a41f1800607c48d08b4683e307c4286c003168d07c60f88b4d0a1a2b3a30fc34d0c8619040d4851f243213f2286c0030352143430f9189069a190c249848f091206a45c78b910a3e18bc7b68b928c3f00dc13183df08de081c247830d06220e8416882cd0c3e3f2c906900707962c445398b1705662cb230fc03708de081c247830d07423f2c9068b291fe22bb20f8c46f0c3e19740f88b97171a123c18683a120d6429459341f188de123c18681f116e62db41d0906b247107c601b8207061a0c440f8900716960b3603083a105a2023c7e5816f059907c613183c9006e0d341ef846f040e190c32081a916a2152427e852303e22cdc59f8061074240446608b0283e301843d981f116862d2c1d087b982de023a3d9c5310a92175c28086430aba1cb47958dad0002484c0e7465d8c3e0d34321864103522b84572854909fa148c573862f15d2426456f461f959e11bc13183df0ba616a42c18b450bd60f2454f83a1169516165cf862f213238da2afd0a5163114365b8851f09bb2d6491d426380062de48d08b8104c6000c5bc91a117020d343218493091e12240d485231eda46cc5ad4263970e18bc5c4909916fd000e0018b48847f190c7d240038c86000c11f853f0b8617945ab423f80062d1426e83c9079608fc10382631fe2178c57e4263968a13741e48b4e847f0f7c1658b95047e098a26ecb4d07be1374165800306d611bc103831304c608fc04f82450a1a00dc78881c28a1b2d3c1d885d7153d098e3218313061a170c2e4854b04c513765a6800309ba173c237823f0a1a2bfa11fc2070cf62bc459a823f03e6034c567450d87e2318415744dd80062d1411f850d0b9e137423782070c822d3c5a68aff0a1625f433d86cd166a3de40f981f11f3a2b3c5a184391ebe40a47c7450d8006178c5ab44dd80a60fc426e400396a20f7c5a283ef000614341ef8b4f0597190c8d1400387be2d1416585cf0abe2d141038ff1000608a61e58af080072d141f782071fe20f7c321851f0b4a08a4001850508de187c1ad8f2b0b09000e0018af48c3f081c7f8802b15e116161f7846f0dea10622afc3df168a17ac165c51907de190c165859d169e14361e485d3155d0b2e28c846f0c8619040d485cf05960f241e58b4f040e3fc44bf42cb955e2a6441c855f09f908fe11f8b44855f014c1f8903e854b2d645bb423f87be0d1423782070c8619040d482af005e08fc28582a50a320b2c1e489910f6a1ecc1ad84fd0d9a14a429f85410abe26842e985851746185432e42cb854a146411f82af07be11bc10381a9246a190c3208b87159610ac4cd87b90b1a13f42af89aa854b08fc157802f07be11bc10382a50a460b2c29783ed170e10ac4ce858d20850fb66d68f2115d50b2e5c08b99079210ac4ce42a5847e142c157802f07be0d1423782070c8619040d482a505962e041e487b50f660d6c4d0858509fa1b342e985290b962e5c32e8f9b0a8e2ce45cd861f1fc10b2e152823f07be081c5a483c90bae2682152c23f0a160abc017846f0c82173c5a6852f0aba410c396842b1e5636b4152423f855e0f7c23786430c8208fc5c1851f0b3a173c1f68b810a5e410c21582a58c122e1a11fc2af07be11bc1039189047e0a94566842b132a1ee45a782070c8619040d48ff10a3e2bd427e855f0b390a9610383cb133a10ac5cf82cb204e2e6211fc3df23120abc103823f079626742158b52847f0abc1ef91890a5e03bc237820706222b34286842b0c5e1b344ce90431ef2180c2e78405130608fc76582a5154a2cd2575c52f0bae402a566c207173e3fc457c4acb8c022652157c2af1691266e300899c92fb00ac91843ed8bce2e2a157c20712fa0f7c32182af07920f2c1f68519169e3fc42ce897f8bce2bf21f6c3cb0792081c14f83ed12fe081c14f8ff116ba48445ca497f95e62be431a8af487db081c56d82990a3e07040598af6855f25f41ef820709122674157829920fe0702157c60112fa081c1ef84a108de0a7c3218acb055e2e6429783ed173e3fc428f859d15f2173c33c43ed8a0a14bc2eb855d0e5a1cac7958f791b5a483c00083ed07d60dcc20f901d1df50b2e5d083ef13350abe5b082070f6a190c320830d062206a428c84fd0a8a15041658b3f174a0abc4c4497d87be081c583897f12fa26748d98f8692ff081c1e483cb16163fc4575497d87be2c1c4bf86410c122c1c1b5846f040e190c320831103522c3c152897d038a003c01b803d09fa2b341d88aeb1bde14fc586497f840e0c4428f852322ee2c2c58783c9133a181c4bf43f587ea1aca5b4d20d16312a96320854f154925f64ca860712f92d963178b5295b701048294ad983de3e8a551c5bb0b622a8a237c38108de) (q (ReplayFast.packedGroup 6 0x205c2a4907d0f7e200c42285ad0fb5182627384f90c111e2632d878890ab186c71b47898f1213bc00e801509f21b6419f87a70656189440b81370c36042c68848538166035a427c0b31e010d3e2aa863e817b0d3c1a5859b0179211600e800f108921261a7834b095202d41f04845816620ce081817c9057434468e4829880a44b23fdc539220a205a3e6c65b067d1e5e07787cd03021224241917f10ba180425484f909ce18240be87970f12053c27a80b30d9e16943fd8c3a8f9b03bc27384f90f9a120c24484a922fe2174304860109ea139c0be80b30d9e16946bf47fb81de0fa442284f509ce05f405980d30b4a1b3c429885d09ce0d3427c86090c0231f475e83f11d511f7e17783408f9b03bc0c0433b85ca0cea3cbc0ef0a7213bc27c88170fbe1f34312861b0f2d1f7e78282f109f21b523e6c4ef09ce13e417882eb1006182c40b86030c4a1ece30d8e3e8f2f139c27c88030c16180c16c8e688dab0c248a343e78c020f9a367c5950fb5197620186f887cf180c3fd40bd895202f41f3463d8e323b7c864461f9eb21322001c0030cb2136226ec6190c7a4092001c00309de139c1a6834b0ada13741d745c39daa167a2a7c54f109216543ef454f8b1a163c3e640038a4a13d4273834d09f20d2c1d684d90cb220cc00181671f521294414860910421674300858d1c6914fe1968f888a4b0d2c292834d1c0d0ab629b82ac8a4b38441c18dfa8a4718046bf4351866a0662001c4a70a4a1b3c1a884ef09ce007400a800f09f20d2c29f852308ca117c18880030c12188c596818102060a8c17782e51fda05844088b1705662c4229fc52506a2135425f854e86a3187c27a84ef1066129c29f83510b8620942d78d6a8a7f20cc27a84ef069a170c41285af1abd0d4630f8833069e0d4429f865d09291b3e30f834d069e0d445978d631ade136436784a7092a14fe260853e8d9f0d346b18b2f09ea13bc00e8015069e13e41a8846508be129c24a8623098236242e181391b0a32ec1f78f9e8a4b129c29284d91ade0d346b18b190c3e13bc273801d002a0d3c27c8351092a12fc260853f08ca188c30481391b12361c65d843d0c02216229fc8250f2e0fc41f790ba8a4b2c642928b190a7e148c1a6834b075e0eb486290748aa31294501453f8a46173c30f84c5069a0d2c29f8525075a179c2f28d6b1aa635f468f80311dc91496291861f069e0d442538495097e20ac29286191aed14fe291834d1aba0d3c1a583510aa214fc1f784a7092a12fc292884f0c32355a2a8c61f0d9e15446b246cf869e0d2c1f788250d9e160c1e491d310711b3e1a6834f06960d44253849509a212fc1d68525109e179c30c8e368cbb209427a84ef0b8616bc595461f8d9e187c1a68b21070634ba30fc61f0d9e0d3c1a8865d09a2134c24a465d869a1974697461f8c3e15446bc46cf86962c746ac85231a9919761c18d5c8c3f0d341a58d590706358a2c2c3931825154e76c90b68aa32c8c2918d6e8a9f13bc2738015069640cc26e89968a930d341a58a108a7f0d2c6a5452589de13e4311452389a6134477f450d8c0220f226ec08d0add11be3bd84030efd106620c88390822215220cc40308162122131c3ef04c50d7e215835e87bf00cc88c42a5872a1414013835b0d9e0a9215fc2bf20590b2e02f8732854b011c1ca8076853f141c2ae429b8636163c24e864a83ef34cc0fb8d2884e3384c0fb8de884c70e0c833916c845315e47d7859c83e307c45a44207873a41020f8c0030a4a07c47c08b4a83e309c41528271168e06a4001852523ea0a7c5a08003242a15249118207008a0b2c0d4852523ea1554114848f0696122432184931eda0a7c14d81f10a5211bc025826300ee3f34397921b0ab90a7e138829f054b491c5a3429f84e22d1c00185250696190c249848f091206a47b6921e84e30b2c0019215054a153c321834b0c8214947cd854504e2457420c829f174618cc5af429f8832488c001846f040e0fbc1ef8d8d134e0a7c91b82390bd510660f88207172a2e5c7f88def15e909c610380030a4a2b6c022829b0596190c1a58641054a3e6c90a854f0a8a3e3c0f88207172a2e5c5848b271fe2053c1388af487bf01340f88def1efe140c56642cb83e2081c5718ff101b50a96567804d054a173c0f88003242a081c022846f169e2cd47f882cb15e20efc01083df169a488c11480770cd6172c83885c887bf2cd42e7853f16a20fbc5ab8da9098a196a152c003242a11bc1528b4d166a14fc5a883ef1d961b6c37b841916960efc1d28f4a854b0a94567855506d6000c90a855303e2081c022846f009a08a41ef84dd00ee00845788ff1169d137633592071fb10f7e0f8820716762cf47f88def15dd0a961528b35040e000c0228555045248542a3836b16aa18cc9228b4284c715540018525040e008c1318ff11c6e2c2c3198adb16b9098e0018525040e008491b8adb04c50a9600192150a8e081c0228ae90c662b4414d924e84c72bd457d863315e508a60388313061a47ac8ae41f3816e1c920f8c0030e4a081c68a84930912160c05e83e4800706a428681f323ea13fc0368551000646840f8807104c611bc1148b6f004e0f241ad86d50ce63cd41bf83b5089e2c54024807502922c9a114c1a90a1a07cc8fa8523040e401c00191a103e201c413183df08de) (ReplayFast.packedGroup 6 0x159c13284fd159e2df441187e5047f16ec5a842338416079c5a3800d047e08cc5be8ace84670c4c186826503e208cc5998ae5167a2e8c5c280250d3d0b1e16385bb0b5e28ea163ca310b622b02119caa3144a287a006c48f0922456411982c708aa2d1c0019159058e150432186410a1a1494105800d15a914968248b4507062d22286c48f061a2da2119c6410a82188a006c51709fa003480040b1836608ca054c003015202c227cc003015a3daa27ac6311d7913be85b8edb1ecd139e21e8d5c88df1bfc37444318c320fd625a841f0932132438b8ed90e0a194c327843f06060fd21f3c60109421bca123cd6b0a1a356a121c5bb1eb507162618350801f122424784d680070f9c001824309ea139c0598f230b3a090c273800f1a3a091c17a82f103890f9e121800309ea139c0598f230b3a346c121800309ea139c0598f23067221140be859d21a10d3621e8d2c827b0cac2d0401989623be200ac32d1e2d000e0018243027a13bc29c8015065a087434a9110802b13bc27c80030a72189400a832f21be3c1429f860f07ce38fa00ac243002a00640688852817b02cc120401d8c3e447a001c24309de0d3427c80b30306211483e84830c4a000c8f1853f1c4d000e00184310486211483e80b30306120c0be80ef017a475c09e834d003a0054238846b23c2036c2588105026e01c41d5832f0a9217ac19c858305aa11bc26487170e363b6434381590a4911be8eb846f02b21a0c3428ed91dbe431c2a845a185ca19f22a8d11f101909666d9825903d237422a7cf591ec1090e79182428a93033c8e7832f027a13bc067900d04ce418c19c45258efe42dc3b843e189520f82286c3f718b109f6330864a8487000c2188243104209f470a84f509ce169213ec27d0e22153a13ec243000610c427784e723ae15c413e84b109921c5c38c8ed91dbe425478f87c9206e1f1213ec0030862090c27384ef0ae2475c2ca84b109921c5c38c8ed91dbe425478f8807206e1fd2121c27d0486000c32d424389ea139c13e85a104861ed213ec2430a921c4413e83ab1c2109f6121800f09ce070c6ca800308621544277801501b209f48fc81e11fda3e8420cc255057d09f625887ac8487000c2188419027a13d42738525000610c420c87110bce18b41d580d90aa213d427784f90032182419780cf0672089c16a831504fa1db409986250486100c403850d095e435a121c24310aa20223b6c00308d5182600c8609017e000c21891d7027a13bc1a6801509f2034441691dd033611bc23182930a72188c29f83e71c6e3b4c75583ef04851c4609e84f509ce233a316c4f509ce16941a6813d1c42090c71183ef1c0d154642484f509ce169409e834d169e090c5a48b4707de2d42121c8390b2a1f42001c4f509ce000c316865909a61344121859f0aa2153c5a78efe8487000c31684d109a6196427a84e704863b542ce42439dfe0c4c121462d894e18b236ac389072a300a2e1c5c30b3918b636a8f23218a13d427385a10a9e13bc27c833f061a0cac77f84bf0c5a14fc71b46d5827a13d427390c5109214962d285ec827b13d42779167027a10c432c881686973c2c89842599b9207b46f6413d89ea13bc2e691671092475c12c834b096216a4273832d2142178c3ed8525019e04f2292d1d70f1e132209ecfa1065a12c4273801d002a200c0c99005090604f40c0907d23fe132456d87171b2a3b64388876c84b30d2c8b384f509de173429280cf04b209846978f050daa152404487bf02cd1b5627784e7001e13e487881c51b2a0ce4175827d0c4a1ec418a861b1711149627784f50b9a0cb427784f50b9a036436a808b069634bc0b3852502de0ce236ac335100604844c381930906057c0c0434b909213d427786d50b9a208406787a706951db63dd87fd03661f521a5c8490daa13bc27a91670b9a0cd4067882120ca13141a6834b067e179423583ac8dab1b54201879f0b5221f43b286910ebe3b7c420819b0daa0d3400e80150ef61e0c89890c90eda1dcc059907f20fa035c2418777026e02fc8df91e10f091dee2d4887d0ebe3b7c42086d5081a059c8b3834d0696022c1d885e501b644c405987d32262432489d87c48dab210442485a909f21e6c43e819b0ebe1dec76f883d21921fd41788f0501fe1b52410c8211072103441248218806101c4104841909216a4416832923ae3d6a416c79f08061e6a3dfd167069a0d2c3df85e51d063a741c38c2c902f42842e64811817e42ea1a8c0cf06a1200e06781988ff70c6c3f8d1b710f91ed62a78ebe8f5b1eb437c87b484fb007427c85391e0a09f23edc0b302fa036c1238339040a2b6a29fc61b1021090e0f8824283c714fc0f18fa08f1f1c5c38c8ed91dbe21f43c747b18fe21ec40d987c88f7f0d341a587bf128e0e143ebc38d18091efe1a6834b1cd6161474b47a7811603623cbd0b30e311b3e86c8f1e886310c43cb885d001e007400c80151e46210424f86cf0eaa1bfc3008efb10c6437c3d3874f1db21fea367c85d0c0210c442e800f003a006400a8f23108213d427784e709f23ee43eb90e32192200a218c01d002a003c00c885d09421804791884108623c7c32288030b061b3c3c4c0b3105605f2218c00f003a006400a8f2310821e2442e860109421e5c3a787551db21ae437f8431086e11e41aa9095105a))) (q (q (ReplayFast.packedGroup 6 0x69419585d88ef7127413a45d989e213a427d86250c161eca27bc0890f3d11562dd80c30bb108ce40a819b0ee9083e0d2877f041e3c8c839420f86563c8c27d84f10c4a083c2ca8e370c06186c3f7420f8c061fca0d2c1a509d213ec781860b0ef62d4a0d2ced70672083c3d58f0309e213a42b8856f09ee06ac0d48b3108aa2d5c7f483a30bca069411947ab85ca1eaa107c20f0f6a3c0a107c2ef041d1ed63da907d238e1eae16a87aa8f6b06ac0d48b4d166207b459a47ab8f6e1eac3d7831b22f108be624822f1b3d1dee301877a8f63367c6e981eb17e11eb61c790348f3f06ac0d49078827f04fc5fe8151176104fe09f814f19451e6e0aa814919c51e3e0d98dc48f0b129486d4783820a3ed23bfc6030f851dee30087f887fb10141fe47778a86405a3b9c4c50ee6418446f47738816104446b477182260b6430e83211de51c6e25086748e23187c85b4335866a033c0c946d386aa127c21b40c18e22250c0608a911e462a1424f83290da62a5c253818101de06fc30086f315291b4e26281568b3343247938f608183030425381578cb61662060c8cb0e22250c0c18181013e03bc3698a9703363c8c542849b0182286c19282fd01862a2a060cfa105aa126c0cd84b3103a206426587170e321c6c76e8ed90dce1a1c0ab815d0212041c77690dd10fa185430b8a8b01821c3c4ee85b5004e142c89146d38e22250c194818101de3c8c8628a8513b6128c898874f0eaa3b6437f9025152a12fc54884d50c02117c36984368b331c444a187730b32232c0cd8a972142129c26b8a1b0b9212fc5458a95027616ec0868d0c8b3316641a08a9105e2292c30285a7187e05bc766459986822a441788a4b0c0a0bd44c782d50b3206040be84a921921d54331863f016607e40c587708b330d0454882f1149618140b685988ee71c444a190a1151613bc50d427d8636165413e4771950a276c2d185951b891db61aa8e7c8e233c8c542881b0e422a5c548832f0e221c6476f881b219244c452589db20fe02cc8b0848302fa06640cb80c700051c862538f650e4e0602388ca910e221c82394c4ad0c1d1c4639484990e221322394c4af15150fae1f583ef0cea1d7c3274727a41619f473147219e462a12330c4b109321984864471188062a2a369c35514f51a5601281eb00961c840e84073808e05540394685871210547c9903e8d07009c1c8804b147d19f6049803b000518b603383788c1f12642654609883e12b422045ff8236049405445bf8a8e1b342e58f79154e13cc394457b8af6025c1de400380063b822d0c0032271167e00191248b3b000c897459780064512097c003025d15860019038822b000c08a455f8006165a2a8c0030b7d04c60018130814f000c0534549800642f2031c00300c515060018fa689fb000c27e401f8006007a29fc39122d914967a084eb077914861c48fdd055d09f624e84b104f9143620f83db8942223a1afc03906c50c462a9874e861b0c344e1858d13990c362ca858f14bd0036006922e853f00e480042638a26069211fc31b121508ce1318b46839f15141019150834b179c2cf400d83e20a7c0068507166100360e78b570466003411f81a5053e47a459a830d0e5e3f3402581f11ed22cc2186c531243a15720e7cacf053e06945ab800d046608fc18681f1166a2d245988b5115fe488c28381ed049a01440e7430d861a123c5b481f101a62cd45a48b3116a22bc428381ed1ec6424c5a28b4700720c440b38b188623000c02d80c720823d040958fd4853f00345a641a5801a2d340068b4b169206941c79099168a2d545b286411fe508fe5a68b49047e06941ca838f159e2d2c5a290991fa23e3a11fcb4d03e22cc459a81ed0a622d24320823f168e0c447f083db0b9610e43959029053e2d542eb862f169e0a545a943118c820aac786861b16a908fe247830d20d6157a119c00d0466123c1868b4d16922d2c58c823f214a06941c7839500da2d14567803903fe1ee211fc48f061a41ac3ae81a505864832119c00d046648745a64233801a08cc0f8848f061a2d345a48b3116a208fc5a383ef0622264c0fc8acf205e2d5458c920d0c360b0c53a431183e22cc428381e703fe3dfc0268ace847f07c459881a316a22d342958507169208cc0d591f5047e079c0ff829f159e1cb434c8311004a06e45a285210a3a2d4c5a785eb0aee20c42ff431183e22cc414f872d0d32141c018903507922d3c0dc851b0c062d4a11fc48f061a322c5b442339e6a06965a68b4907122d1a006c00316ae190c320800d035615141008aa509fa15cc33b8fc709fe145c2f281f116922cc45a88b4f168a2d4c5aa81a3006215dc1e483430a6617cc38686d322da0d7c1c88b0505962b3a006cb570c860c4c186800d034a150c83585e51ee906965a581f121321c8c0d281e704162cd45988b5516322c4c56780250e4d069684c85431fd619dc7e3857109fe07c459a8b49169e2cc45a88b55168a2d4c0d285370aee0f2401883430be61c343009202801b2d5c0068b47169608cc2b985e50bce08fc248831104c72cd45a48b4f16a2098c5a2431182de07c418683111fbe3f4479d82a705a60bda248c1f1166108fe11f845583e22cd459881eb159d08fe189830d04ca2b3c5be8973047e264a119c003168e190c1898641061a082c11985e50ac2) (ReplayFast.packedGroup 6 0x1e1c24e87dc8883032c3444307895a0d241a291c10f521c241818306854f11041538f231076126c3ee445b8b2a0f52220c2a7072e216a153c3970e36116c3d28469072e3c8c42184a108de120c24482a7073b205c40042a78e4a0d0c1a491d523b63ec41ce86fb085e03bc153817d06120c3c05291630b3d0e7625a843906920d1438287d308821e8c0a4839c88df12841cb834306920d1c83f87d90b2a06040c180ef013e10bc23783d488d310e423a84690fa2128425a834306921f4c38386fb085e05146a647d188721fd2234c39706860d145b58b6315a60e842344475894212d421c84750f460d0c1a483450292053c3e8844088eb12d41a183490fa61c1c37d881a88b710e41cb8343068a11d422d8b6b16c611a41d0880d15a5116e23a8439072e0d1440f846916f6116c56e880d901a1e8a40fc475093212d41a2839d101a132c1a18349068a1c5c38c87050dfa110440dc147085d203624c834306920d140a4814f0fa218221cec39d16f60e9c56b439d87320e7456e4475893211d222dc06123e6116a3fac39708d51e8e1cb8343068a2c9458f87a316351fbe19785d88fcb12641a1834902fa03bc217902309911e76201879c8f470e6423442b983960ae2246c0f109190e5e3d184a1072d1b8605a8f64872f0e5c3ee87ef0dc11f7623a830310191f4e1a48347096a1aca3d4c349068a1f4a3d1c39710ae1c7c3ed87a08dc31c7c3d1447586920d141a384b508e90e5e1cb871f1e461e6441d81790fc90e5e1cb84bf0fea129c7b28181218a135c04f80ef0cb21b84413840f10bd1b861a18349068e127c21787010dfe1bac3aa83d50b1a44c43ee4397872e3d9404f87f5077e206c38f83430dc619645b38d4b0dc2217c3f287a88dc7129c8944397897e1fd41a1834510421c0437184a71e46207c1cb85572152211a410c8211e4620ea410c4a7030203bc407c3430692128421746e990fa0fcc77646e1868e0d0c25183d10dd21b843fa8167068a203a40ec4bf0d951c1e1a483450e0d12363028432817702ec246481b9eba417472e481986c60d84003900e902f0d0c1a490c9102b181c7c247d38fa6417a408c6ef0df506a615581a8901f155c1cb45218a420d8a0d4c627035120361a483450c32409425a9182900719d44014809880a1bc2383c7d30e0e11023fac7f506860d1c38f84a7218a060c791878d013e1e642518807a26216543ab86eb07a9154e2a986fa8fa31c1c37e842e8e3712dc0bc8349068e1c6c3e848038ebe40923e8c7070fa11ff61a18349068e128421ac60108691fe6359917a8feb1f6c3f787f3894e182a3f7c17910ae1f9625e87d488eb19d423a47d589421f523edc4b706920d1430c843f0e121d8435b47d586860d241a386010903428c24047d186920d14086844088eb1c1c3e84433886611d421b469585661a523e9c347069219d23e8c619087d1f262dd86f08e7b019c39e47c789f2060a3e2c0f709f11f0e24e90b5223d075619882e903a91efe06782668e4f16bc53a467d872a01e2009c0130cf917fe00985fe8e43004c393471f80261c8227cc01309f102a600980a88007004c00145a1802616822cec0130b39165e0098596825f004c0974561802615822afc0130abd154600985508263004c09840a78026029a031c01300c513f6009871e878f004c27e401f8026007a11dc19b078d070e11d81c28f7701547f1448d894a135424680b5221e1e123dccd9f1ba607b471747b78906065a06fc02d01bd1ed61938eea8f6702d406d41a98c3a34ea009c1a900251ebe45087af1bca07ac61a47af83f207b45ef47ab83660a3a0d0c61b03411ce62c7840b093a1ce23cfc31b22621654860479585c2180c73347918c3634ea3c5c6191a751dfe85686b68edf06cc69047698bde15e42f8460b88be3ca22ecd047032d152e2a5825f1f7516167eb82ae8af7145c1b445718872288207ac38b1f21037e06f80f48a43001c1bc44fb893a180c3a28f1e89ef0654241818289e30e4403c44e9808a0f8a138c2711b2912ae2558718847707c411d4459871e1612165c1ff05950abe1c482ae832312f40c84115861604521aec3d90af50c4e16c90aa85470c5c8d241a1864e068208ac313022906b605b9148835306b40d480bc846716a4408420f8a221a0a0f4c3f10a4106be22f84d8835709bc87541a59dda463c43e41379dbe177a00dc4b3093a132a009c4fb034a0cac2788625035e083c196832f0026006c0f482ef05e204dc119861b0356375466d81cb0f22042c3b742338f161da40f7c61b0216336a0f4c1a9238a083a0d7c20f034a0cac0d781a903d21ebc177915a83d30cac0f3832f0f2a13c40d5801309f606bc0d4862503de07a415182a7066e0bc48b58e431a7a1ccc30c82331c52117c40741ef89e2079c27481ab0352362c6d1833704b2363c2b881ef06ba2f5a0fac5e11b3907a619584fb09e218940f3832f0356004c00d81a903ea07ac0f681e909ee45ac6fa8e431c620bc430c8fc7026e203c1d183ab08b113de0f384f109d206ac0d4833704b22f842b883ab1bd507d627881e709d206ac0d48dd7066e09646e4857103ea2f741d58dce841f069419584e909f606a410784f70c1617643e387ef0f5e1dd60d98d9e89ef069419585d90fde083c27484fb0c16390419b8df105c213dc3ba45d9841e)) (q (ReplayFast.packedGroup 6 0x4cc3c683290f9116862d08d2e88af294422b47c981661f222d0c5a10806126c2a08133136a274a2a0c90d1126006c38c87ad1dbe41f42a045a18806126c19380b302fa035c06d80350f92031c2d047c981ae02fc25884cb05fa1c6476f89b50bf717ec83e893a8f830cac3dac4c50f991eb64e9823b11251e3676f813320fa1e323d4c01d12751e963cb8799810a036a2fdcf1f125d15062ef89c48a3f44c444d420f8b5e247a0e1c9570826251204ec5410139054e0f5820e8243147c0e1405580aa048209fc13f02a506a621c81a88037066c00d45e99f42087419687988b7f0e142df43eb89720faa2e0c5050f59048629d812087fb0e2c6c643ed87060fb21acc3fd22610a1e1aa848c800b0d641ab800484f7219c43884af10de0b5c439413189860a1c13d80ad014a11d4098819484f7130c14385c1060e04c423a827a8b8f126c38845c1820205f22afd11f111909ee0cc830b0bf6060a110ce611d8507f611085c683af433410e81fd03ae3d342e080a704f6157a0efc1df21f615142f447a3a23e230a110c22122651e8649787c312751e7630089308f3343cc1204797865e437c09982f7067115d627285748f2726d450a478d8bbe245a3c3c61b14811e0678f8a5883db365c6e781ed1c3d1da66eb8e3103da368a0a9c15317991a562708fd288af17bc3b485cc88a7121422b8f3708a50916122851f0481027600f80a70139193678c864c808700e402181728af70ecc2bd83ae8a2314ec28886948aff15fc04d83bc88af121422b406f80de42341d8429783e20a5a3a4c94708b21f5c73545258a4a12522fdc4870139108e21185fa824f005c2129080823b049c08e447b85b6439208ec11d003d11e6208849b0c0216347bd87550eae1d6437f86eb0e06132423d847907a61d24836477d85ba435a3bcc375075d11be237911e8a9f0c44864445b864a030c22d426b84d61d92234c4af08d10b5e201854f216d06ae16b81aa84f30afc13c855104c907660ec82108ed7004400381028e73005c07290588e4b23bc2d788e28e37181431f470f8c362a52386c61b13150076258801c8bb3046407b85d88e0f119405747018942128c55846fb8c061804534465d9e164322002c0050cb91b9618d839c8d9316342c789e88d8b186c16e8cea84f3190413c468f81da007a344d0b71575048609092488cbb0484386460f82423fba26fc12109bd182609086c4800b048400245bd8c362a1a2cfc9bb216e27c22cbc2dd0c0244ac86b91690e8516262d38d748aa712bc471450986361ce227bc2e109f512ee4f88497934606cc531448982420c6c38b87191db23b7c43e90dd04ea192c2f985330a1216242de448188d634c223bc61b127d11be30d831288d3100c2cc445b8b76100c85c4435a16e100c30f43ffa1620ff6785911e87b712ec2d980c31ece1a3c1fe439da1623c9c30742b1865205e476e8ed905621b0a1cbc1b30316344a1a4c65921410d1e345875f21ba462c309810502790d161728fa0868711d40cc42c9815a11d2091c03f1f6104860908345073a0b241a18123068e43843b5434786860fa4091877909621be4201877c8247048c1cb849d068e0d2425881790d661c5c264874f07d205f405983db0faa20ea1edd13108061f3a1cbc3e9093a05f404f80b30e0d048e091896d130e05f41848396868703bc24e84b106920d1c1a181790cea1ff43af90dd0f02186c24042c9873a12741648343893a0d0c1a38f2307b605f404f80b3015a0ffa1edcf23093a0d0c1a383db013e00ec05983ff814a168434443db81de3c8c0c1848307b61e6441d832f200a07141ff9163018e165a1edc18309620f6c3d0879d0fc90f6e24180ef068e04cc1979005038a458c05f80c70b2e0ffc405884b07b61faa1ffc46f101e1fdc2a987e087a31e5c265439d89623c8c41f8857093a0d0c1a3839d09921c6437386fd07a21d2440743db8646100c3e4439d880621321cbc181015a12140768474868b0e5c0908861072e0e743ec83db0f4a130c802832f017e065c095839710b60cbc8b18345068e0d4427c88510fda05f425c85bb01de0ffc408880e87b70e5c1a18349068e05e425e8f2310860f6c2ca86b30dca0f5404f8434873b0e5c76a839d0f4a05e425e80b3086b44fc21a439d872e130c802832f032e216c0958ed507b60e5c23a9161073910d61cb834306920d1c42d83db086910be257865c85930d241a381790966066c1644287884a04ac07d8286854f046c09284f882430a9c79187db02410f6e1cb848910b6127c42141218242125c2398477093a3bd423441218b3e03dc07e80ef06860d241a38121085e1bec38087050dd60f6c04f80b309ee1e6422d878c89ef029423a856120190f6e07f839707b611bc40043db81fe03dc07e80ef068a182408283db060f11d427b4121872e216c3d0812110161884183459f872e1b243d2817d015a02942cf46c982fa12b404f80ad014a02cc3838561066a1b243e587e9106e0c1c10c85bb0c421ed48d788048d930d0c38d87c10f9e1c3c36490b68e370d0c1a388068e0f0d0c1a386898f1a201c3cc459f8ac21fba244c499093620ea240c539101511a61cb885b08d2200223ac0cb08e90486090844108eb031c00f43db86921e841ed879288df128440b446986860d241a384a10c0e1202153c2a7072e) (ReplayFast.packedGroup 6 0x256a09bc19b04fa04dc06384ab0c4e1314235855f8c32389a266c4030c420fd2255c32f06720b5483e861909ee12ac8ab875f0ec23b7c33191312256271a255ca07085e26ca09bc4ab026d130e087893c826f12b424d819b026e1d9438184c908061d7c76f85fb21a6256209bd09b026d12ae195833905aa41f40cd84ab0ebe1d8476f86630bbe18648958930895718648ab84f7122d09f625580c704fa126c258818d0ebe1d9476f87030986131e20184c8898744c44f8418da23e063213ec4c520fa2b0c0c5846b09861d7c76f827c8987169c2cf86fb085e12ec6dd44ab92461e344ad4489866a1efc1618fa08903110409487c685fb017406c423b803608ea063c32f016641fc0be84832006065c0638003059b00d406d427da262177c4e4423b898a12020ebc6270f15063650b90b7150d04de8ab89188037063413e81d7031a006c00a88910636236430083ff11822b0c83e887f031622cc2d38774803706340e2801b0336063411d84c703ae0054485823f0b2e254200dc1d7031a006c258801511220c6c1ce88d8803706340e2823b0b9e06340eb8249002a04dc24e82cd05fa006a09bc18d002a08ec2e781d7049241f400d849d09620bf4265892d026e1c6217ec3291eb60fcc17e42cd936a24e2121c31b07fd08ee0c681c5031a075c11d886f09660054448831b11b212ac7b0423b83ae08ec0cd849d0962130c12184c8847706342e781d70492005400d84cd0e320b3476f849d098608ec4e8917314fd0b360c6907d1586075c19687170e323b7c16685df12590b3676c8edd031a21b4776887d061e02fc1fb8d5b01ae03646b280ad0599006e4a7883513ca1274244801a8987007449c435985c20c5c3d541d783ae130c1a8818c83af0d640c681d70abe005443291310e9e3b6425887a9212a1e84435455f831a0cb43da818d065a1df40eb855f0806224c898859506361d543ab86b90d561e4c19c907d15860b5445a87a31101157e0c6832d0efa12cc0eb833905aa1e8437c855e8f43126c83e86f90d9e222a3bec01503191dee2ca89148dcb087405e45098192033400f428781e20a1c24685ad20150a5e89889ee84bb097414b80bc811f00cc04741d783ae0d660c6827d865a1ed2122d07d158607c610e827c83af063412284b1002a126c0f881d706b2132420187d122621d3c76c911f1275005610e85e9002a09f21acc7170e323b6476f8359226217a43e841d783e20cb419c827f05ee00543e8842f0f4100561968339067e213c0eb85e3002907c6196833920fa07c42848541920a10bc497450995860cb419c81f105aa126c18c850908d2432430080f10eaa1ae41478541036623ea284c90f085e2562122c18d0652066c259832d0672126c3bd850905de17a42658f5b05fa1c642d480bf1dbe099c8989007048a100c12345e9816617a2284c509033612cc24d82f70efa08ec52286e5137d1df60eb914e8ef7066c259832d0672126c83e85a703e2132c38c8edf226214244e386011a7114260cd84b309360f420f8c0b303e10d6688f8928863f12c413cc4110df109163d6890c83e308747a6824503e209e2135c5b30a11093e18f824e831b063413583591146066c48e81310266281450981ab14510d660958358849f072c127435986b209ac24e877b1122236418d877d21611dee059817d11b21dec3bec74f1db242dc46b477ba19222cc2d0c82b0b06431a1acc26b031a066c1ac894e8b2f1804858877d0eaa24e435c907d158624b447c80f10b590d660cd849d216e1d7c76f835912161dec300895086b302cc0be895101de4324496907d1272186c2cb426b86b204ac2d0826b1112165418d91310e9e1d543ab8ed90d721aac88f889f06562b0c83e833910f6227416a87a38366180c8a1426b896202cc0be88a701de18043d1826b113d1e8e453907d113a11a445245a1831a066c1ac84b1124218043be891920fa245c234891e8abf22342af861b0ec2198c895889486b304ac3d285a10f461f24432835910d51f2622d87928f471e8c22d907d1586126c2a088810f3222d23d2c7c902570cbc26181970256458c801813108ea13e43d247c98f9206342d0819b0f9d1f4625889070efa180448747cf864e12c43e791310e9e3b6485b86530c3624ea3e7c49b121a241c3e5c40300391f260c6819b0b421e8e83e8ac302661e3424d854111f624bc3ccc21903661e7a3c9c89306961e8a2d0c79320fe02cc241817d0b421e64059817d01de1f24439886b0c0212c4135d11f04d63f923e4c0b302fa1f24415858308b6230c7f288e08f93116c46187c311691ea620188708f27063483f80b3090605f42d087930f330cbc09881970f2e1e643154793816605f40cd87931056160c3d4840312763f944ac47a9893612c400e893d05ae1ea23c9c19b0f421e3624d84af08691686059817d026641f4561876b04fa087c06880d688af12c430f864e8523115c2f8427d816602f48dd817c84871c6476f85df20fa24b20c6c27d031a289c257849d099626d438b871914263b7476c8edf0f1a462c86e85df020a184c09e8a04831b09f40c68133064e127412189b514f9063613e8327093a0634121894e831b0c9c24e84ef11ae37cc00d8291031a29f438c8613020a3b7c09e85df14ad09f613e85a11a5e100c4db84030962126c26587930e32))))) (q (q (q (ReplayFast.packedGroup 6 0x187416d811322023c9415c41d580fa007a0dec8a5078a224a0d0c32907cd063e2d787f0827b180c18c877e80df063c03786590dc6063c38f806f031e19641a082d5027a236c43786190d6e1d84331912b11b104f60c790c5031e01bc32c833f037a196484e8349067e03bc195813b0c4e04f41cb81a0837b0c7443a827d10c906864548897118e030c10c81a0827b238c461813d037901be0c7806f0e3e237c475887911ce4314300849f1136147c18d85950e9e1d543f88ed90d7216a42dd90dd212e22b430988cb03aa41f444388bd213e16b2037c18f0e3e063c037886f11ae0e74862889080df063c148806f218a16342d184a30782129c84e860b1eba059c207876c878321cc47083c111290a460c790c5031e1c7c14843c5864e09f2148c18f0522237c448886f11ae0e76771875f1dbe0c6c1ce4291a13a03bc2d18290878316bc3fd4291852223bc1cb88788523128c2c68291112e1c943fd88748523128c25a8619072e38dc432887110e63c4c18d83b70b5e2e74148439da16223621cbc4a306521adc13e875f112a1bf40dd4245a33209121b6c32904f90a4620f87f884fb0d2c8124253a29a0f148854245894644c478f888a838b0edc2d78808831b05e425b841f031906ee3008efa833f16c41db8405033d063e0c780c7031e226446e81bb115607144768abf0c3244c43a78ed904fa193c2d484888377063c472889911ba06ec464834b212d06ee099907d11da22ec301917d1f71063e43b818f00de0a4446e84a3048a2324882875f1dbe3c7c45d81bb072e232444282db10ee44143b186ad0ec21afc30d832903960ae423d8189060a0db41294397802a22aa0ddc1bb05de3b5c85f922123dd091643b907d11763c7c3a78ed910fa23942dd824511550a4646e889907a622ec3018fb90e9e3b6414886031f721d5435c874f1db20c6c2ca84a3072e0c1410c88ab0fe243742d4861303aa221416f9134872f3ee43ab86ab0636165411881b3158622121b6c5bb11c90a4688288c88353027c1ea418fa24223c446e806f11ca0edc202818e833f030c378418f91e222ac47285c909720c9c2d986550de21d8c05f80c30cca1cec43b819f07f2401434988ed0cde18641b685dd11a6221403c808d1586189c61e406f872e4314037413d91861884471406f872e04f41a4806f1146196438f833f11ae21bc195839d0cad01be32c840100de129c38f84d710d612fc0d4887480df10047e783c105ee0ca425e81870cb213642538f65213a0fec14884d7013e3f7c25f8627027611b469d839f075601bc21d84f7017e0c6c2ca818f0d161aa489b44f78c32225a21dc61911510f067e782ef08020ca425e8659094e135c25f82910ad6082c06c84a3017e063c34590b307822272200c65921050fee0c080fb0f8d0f4620f8802878322bc45a88b111720edc061840107f50e5e09e8397002a0e5c06383d0872f237444c8397087622ec83e88c909ee21dc0e283c089ef0c6c19684c3a30a44c221dc397087612060e28596887721dc44c831704fe0cb430186c711922b0c442818b0b4e1dba1cbc89911560e5c43b832f087622ec472907d1dae16ec25c88c9110a093c774909488770e5c43b889911ba22ac3018fb90e9e3b64095915711d90e5e455889911ba0e5c45d83d3a0fa23241a59104872f226418d832502f2086413f86031f721d3c361826f11922b0c1cb888487a322ac43b84ef11c90f060d488ec873b186c46043119e823f048e44229876a150c1d7413d845204f432d4229827a2374478858d214222ac2d88228827b43142d1813d1122439c46f413da18a168c188889b0a3e16543a78edd1db21c7c43c918b220a437408288cb0c2604f447585a70a4508a66c082291b090c4686285a30b1a34d20f1c1e30ecd09f6188909b04fa2322188c8ed212222a213ed091113d066630e84fa8163163c14d8fbf0161006624e81990962006400d827d00361314235907d0c4e157a13ecab121a641f4540419984fa066c00c8311033224b419780c70c320ce44e182d50636422c52c43118036296c4a985970bbe2aac1888a2a84fb006c00c827d239a1c5c76c87191dbe12c481282f9073a1e0213ec4b107a2296a0c6c3c10d6104de31590fd0205006625881370936006c240819b09ee10ec26184110b3e063426487170e323b6437787050dce006413e909b142a274c1a883350b22120c0828183013e0f4c30c916e831b006c27b81370902066c21d818d019e0d4419a84ab890612aa0c6c4c3082212c424d861f0319167e19780b320fe05f42a0c4830672458c0b08196898712c424d80c10986426c310810f0ec21d9438487030a1e13242018abc887712c424d801b098a1504208843b09921c5c76c80192136448448c443b8036126c2a084110875150606089692136188408787610e12143c4b244f7826e1f02218c4030861120609b801b0901130e060849b0f962b02240c4c508d6196c6bc4193819e064a21dc01d127d0c0e19587cc84fb0edc2d78f091e1e0fe421d83030ce9066630c84f683270ccc0cc81930906120211dc49b086904de11d819b0036131409b80151f420b542cb827d0a82189c09d846b0fa2186418d8d052116130a2a0c597033641f430c801509ee15022cbc0cf06a20cd42418481095706040af80d884fb00540cd8911085e) (q (ReplayFast.packedGroup 6 0x2a02079c49d01e60662058cf2301da13142d180b10222296c5588ab70d92181c2d385da82233c8c0768111023e2ad411681991586267208fc4c51e46196c850833d023d04462598f23093a297c52c829b035a1d3c3aa8a4d0e0a1bfc04581bb220203bc520817d05d60a9a058cf230b46127408c814301da24b411f895712a2254c303841f06a214342c78413095a1d54077819d0b321bfc0be8693038610b404f866f011602c427885a7187503ce0bc841f095a181419486b70c321bcc3af87610eca03cc37e87090e0610b4233843f1ec204441f5822487ab29044968a59040a296a115c47f02f244c43ab86eb0eaa1ae43a7859506360c8416c826f22124504361842904560f520cac60505be156c0ca85ac886f205489844358f8624e2218c9c5219227ba209c63d0e51100e30390c91f0610da1a8c0ed053619242a9860712690d3e76e8ed90dd10d2e25784c685af100c367419b8336296a0ccc19914fd0a5e3e18a7e823f43243a78ed92136455c5094119a1be3c8c2588119013a0b5c783834f052e047c4fb4297893a0d2c8ab875f086a3b7c14b434b933a18641a5434f946a28bc51491df08250b5e08c809d21be12c479180ed06a210c41a782d70c0a27c418b82191e0e165424b8488869f0d3c04e443186a2046404e8327233243221a8c119013a3c8c86f8351146211a45154351823202741a884311e0e18641a5897686a3046404e8f231e0e18644ba834b85be13ea08fc68906962ac208cc351066a120c08f81190f8d120684d8a44882712b420187110df226e21a7ca2b0a9e2aaa1a2c7c31519066616c8198822710bc0ea40ed84fe03b4098848101da044c83e8f230036152400c84a8859323d41ff88fc81db0bc413f80ed1f4202720ebc74504e9066e1a59094815702ac20980cd015243d400f411383ae066c0c3827f098a0b24098834506523c8c00d846b0a9204ec31386191a0a044c446827d11810b260c380ed852603b2102c113069d075e13f81d7059212b424e84cb0e2e3b648ab82048b371c5c38c8ed91dbe44c449c909b12a5164636489fc83af0a4c0eb425d9c9a10f472c421d8662087412e44a98952457c435455f8036236c2178896895321bc898886483af41f479180190036075c3138791118d0f462c6882887873cf480b432587163a7a17fcbf5235a38c20ebc43903ad04c616480b9013a04c4254832502f210e4262846b095a3c8c24e907d0276189c2af88c511821adc30083d105fe0f0c84444a9895a21cc24e8327204a107c1f386010ebe1d9407786fd1dbe1c0c0c0842d1ef63d8425483c910dd157e08991d88aa7259414d890e85930274164855321c641f479180b3003205f446388e91056160c7f2455381da41f42a4cf230032225c463824311d1115e23c88e88817241c1ff890e8593102c164441381b2035c03e80a888170bc407cc0f901fe16ac05280ad09f2047403e817083ab243449d824312b1020e04181d487eb004c0ba42c99e46006a15bc5bb0b62257a158c2b10e9d0a8600c88da849f1abc127426b8126007a122c0d7219e036a05cc2051e46281405c91df0a72280400e8403140d08ee04580da840b02e404e90e301d906b624e829b08264362076cf050612416c17880ff01da1cd4150808920260362076c2f101fe05f415080a5015a047205bc61f0d6d027604e81ad01da281c1028a0f093a08ec29c80b714021f2c502423b813a06b40768a07136610bc7918a04840b02740d680ed21be282c30c8a0708160fd450441ad813a02e605c889d02633c8c00c40b9a0fa3c8c00c88a3093a22943e5889e813b08140d681311e46027486f82450b7608ec13580b8847712c411d8a5e850327348988a5e848b0c9c53389c5056e295a102c131035a12c4791801911661dcc2e388b4835b06b4197833908ae176406c82c901b506b61978131048a0ce410281ad003222cc24e88b509d210d20d6c1ad05010816197833900361e5c0d6c1ad040a440a122c1311e4604ac00c88b311720c9c122445782c605a43f741bd8d4e137a098c0ed1e46006424e8f2302620cbc76b80c720fa115c46b81bd11c5148e16e911c88af42dc3b287030ec61ab42dd84af0992100c43f88c1049e224205cc9c91386186424d8456813b438483f80b901ee121c04e40b7816e1f9c14042b7896216c42c882b68a3f189c2878d3a88af100c22b450f8c321c3a274c4ad0aa503b677a85ab015a0294076434f8c42426c843850e850302dc2cd84e9035908de18b80ef050208da145c28b03620d3c10a451b816a035a221c6030c761d043a187051dbe110a27bc32521dd135e2da85b90c1d12de04181690d1d127e2718ffa8193046c87e40ab819202aa244d18d0461002e0058007028111ee8fd8c20872f244c1cb893280130024773443b810e020400f44018a363ccc2d243f980fa118c3bc40a7824a046c053419f8652067a0cac6670e3503b62b084850906065c0ca8309019611d42ce80ec854305c404482a087a718bc6d042bf9bae18e4721425784ae0afa1e2c3c502aa052c5e143c59802052467343c18ea23672189c3130ca50e763138a931a750bee17d8668872f06cc4804075870201d218ecff905a50c1e30c90ab22ad07860f082d285b7156c38d409d816611d4183811f01390ae6059854901b50a9e15381708523) (ReplayFast.packedGroup 6 0xcbc791871f0262189c75a8161015a13e40528003047a089c7a78e3709c613ac76483691e720dfc7458de31d460f241c183ef098d05860be818302c21eda074c46b099a1622001c32f0a1a400c0cb80e90006459418a450d865e120c2478f470301030e22980c3093513ee1f8841689d312248a08296896f145c28e85f082c7058c25b429f87520a7a22ac39109d1104e51c8455018104de09b89350e3e104a00cc019146501be00c806e873b00641ce44f180321a120f4c01903d113a600c8ee489cf00648d544cd803246a2265c01918c5132600c868c898f00646d444c58032204a259c01910ed12c600c8898895f00644de44ad80322492254c0191155105e00c8416893b0064556441d8032107220dc0190835126e00c8a1889330064524449780322a0a244c01914f1120600c8ab288f700644b1447980322a3a237c019146d11a600c896688cf0064564445b8032252a22bc01912a9114e00c8940887f00644994437803225aa21ac0190ffd10be00c89ca8853006452e441f803222ea20ac01914d5104e00c8a7088230064478440d80322762205c0191225101e00c89f2880700644f543ff803227fa1fcc01913f10fd600c87bc87d7006444243d5803226b21e3c01913090e5e00c897886eb00644804351803226321a5c01913510d1600c899e867b00644d8431f80321052182c01915110b7e00c89a485b7006451642d7803228f2164c01915710afe00c8ac6856f00644ae42a780322992150c01915410a6e00c8a9c852f006452942818032288a13ec01913c104de1948f2314be0a5c4e682810e9e09f476c8a6f026e437214bc019218a29c209bc0190c2629c425f8f65213a00ec30d8a4b06560a5c230845f0ed6040c3158137001a09dc7a382e90e660b4c06c842508ba095473d429780322074538428b8aea3c5213dc007002220ca13cc06b00ba0ec2134d09d0cb504562a8811504d1092e3208643078d0326030837c81570cc406480aa8487019c65f423f89ce34ea11bc019139643244fc422b9a06062463d42258c061e72110c2210bfa1c4c7308ec4843b0624102420f88f6083c75683911d09083e1ca91e4840b00641cb41f18c02180c4c141d78cba43720e0c11f138d066e23284d882ff3e0c0dd4171a40a163c2c689e6827b0b64125413180322a4a08ccf490bd5039e073810281db151416740c780ba04e2058c60d038205fa04ed01302e100762709016803702d428d805b01b50066791801d00360064063809d0336115c477409d898a031c32d801d003204c404e90a1023204f40f880b11179031e00e80190036075c06388b9023217a407640c7803a006c00c819b02623c7c3e183190c061d543ab88c70d721aac1958ac30672220c16a80c71152005444b85950b5a06cc3268305046d031e04e801d0036006406341d7813a006400e81d7002a03b4102813c83af027400c801d0232075c09ec131027a22ca0ebc1d7003a046404e8019040b07c41b6888a83e3007400c8131027a02720ebc01d02320064098809d016605f4077813d034222da063c19b08b6238a04ec01d00320274439821d003a083c04ed19d05aa007400c801b018e081404e81d70abe238a0ebc019026207c430c860303ad087600e8019003621d4437822510d203b410e8871099a21aa112c01d003221bc2348870841f006413d4205803a006c2cb41f180360064274813111220b5c449409d823202744344173856e05cc49341d58c321c3200ec2b90039072e250840283870b8438d41bb894206ea0d6c4a12211067686283028337006c1504199896a119a0c6c5e903e104c624e806e817302e4506411984fe04c200cc143003102de24184528163104405b401d8162007407689c70a721f0c4ea401d833206342598499016204647918539003a181423789d10b32198409e840d13ae04740b3401d833202c40c680ed0a723c8c24c89c3137e081400e89c9081a04744e0419981623c8c0cc819b13da11a44fa419b9e46066405884c50c0a11bc32d833d08f227420cccf23016203b44e6847913850636058811901da241418c8539081502de25980b682e70adc107411387ea05da058c0b1023206347918539093a044c259819b062e047430185df0eaa1d6435c86630e06132c2648167080e10340b982f50112066453e41738bbe1d5433187c3052e262416f82da823b022c23187a701b6024c056811d02e61f141fc837506d215941d9419b82263c8c0768539023e1d3c76c90dd223e1e1c2178a42823f0c6c89890b114b1044e29c8f23023203b408f81130869066616c826f05150636058811901da131479191210b46196c847833d03160634259819b033206cc6de84630ae606720ccc1990f86263a0cec1b31a4a40ec6e0419b898a196c2d1811901da0c347638d8108c6059c18d81ad14da0ffc525418d898a196c0c68435062e16543c782c883330a6c13c874f233e25d20c6c935063e24b2088c61b03960afa079cab51342065454f40b181da02c424d818d096614e4088842f0df20db437d834502f203cc1158a86822312cc24d83bf22621be43a787550eb23b6437f81110336291a088c11109010636058849b077e046429c859b0696075208fc931048624a2088c601031903ce898874f0e3a10da058c11901da3c8c05885cf0a720f5421a80f30f86))) (q (ReplayFast.packedGroup 6 0x196416a80e7063203a42a7919102e103a607386030632001485086590aa209a40778f2305d206342d1909105aa41f41988e370c8e18643a787551db21a1c35c828d051e09b41808f951e1e041c074822c820f3d9405680a5094e3c8c0c680d90a120ef425d85a7097e2e7c8c040e98aa20bac791806f0cb20ba40c685a304d23d9416a907d00e2034c07785a702ba05640c48c7c81cf00142a880e70e9e3b64174818d21220b5483e80e9120a23cc18d9191126103a6174818d05aa41f47718981138a464c53040e7800a154479182e9031a424483e80e90652039c05f811f1386071421840e7a0fa0014850855105d206347918659061a168c71b8619212203a413480ef05d601bc25380d900e2039c13382cb0c16047c4e440e9925a44c448240e78b520b5443e87610d0e05740ac810503120c74580825681430ef4048c0e70929001685087e30aa20ba483e8005026e0634791818b0c06139c26585a30b4e370a002c55105d20bac16a907d025a041419a80e9031a3c8c0c5806f099a169c08a831b026a10d421f8429082a047c08381090b2a128c845874f0eaa1d643f886170c2a3b7437f8eed054e05141db85b50866001410d80a1012104d618d806f020a0cd409a83f506ea0d141a585950946422c07881cb0fe2058430b86150a0a0d542ae82df09ae1cb209ac1b318ca34840a4814517b60d6406986b9045e3dc208ac5a7099a0b54198842f07f243ac13682d318da2d4c20c40e98aa2041405f831d057a076c19a82e905d641f4198818d031613342d380e90846045409a80bf08e2159406c83a1074e149c2f181930312081415b8db707ee371a0c9cd6d1ac207a46bd41359b7608746ba40e98b4e1334074846b031208146dd412d8aa20bac83e8193044e02fc0968135099a169c2358d02826b0bac791806f05d2063483e818b0586099c2f280d91f6e13342d3846b03da32b41e380f1069504b605f82fb026a04b427c80d685f741f426682758b4e3362113c55105d241f4113818d1e46062c26682fb040a06443458edf04ea10bc8d3840284eb09d421481b306890bee2d38cc684eb16547dc874f1dba06441028cc30802331a113c2eb1e4601bc174818d05aa41f413a8227087e102c22b860305f63ee42348755026a04b435c84f9227e0d6213acf2303221a2c76f8237899a08dc13a8553a2621284240455186620ce2116c8fb045a24322a4c5490a9f163c2c6896e8a9303cc2ca897083ef07dc68945418bc6168a18ec3310639146e1e5851b0ea514de01583cb07220d6c28dc6d1083914362a188d089f714dc80f44f78ba634da162c211042a0b1479844f39c8e39341c38bfa890f180c14b42298ade08a42b9445988b2269a233c5af0b6225da22cc97b1205104e1c48c2e87ff011c1f88fdb07fd0c961ca832487ff0e2c27d436d9cbe052c680433da21a1e12190c60b20010b26164874908b21b5217eccb717a2051c64642d79972051c64742cd897a46e2164c74905920e441c18c16859330241c58e6e855311d48224291890e19fa127c4871b5d06862529195015d065608582cc82670654099833b0182042c85087df0342119c4d78a3b218a2b0416389fd049e13da0d0c1950676030408590a10342129c16682be834303cc0c1907f013e44a416b82bf09960ffc251821922e906560a181870cb641f40ca82ef034204ec7e184bf094e42747b286cb0c16004c7e580d8834306540c381330cb641f4060810b05de427414e81a10e1e189c56286011a1d068686285a3094e182c0b391db0ae606841668170834333f4679838f1a0d065632d907d0182042c0ca86c50aea17d407982dd19c2431415485a306d233941e48cde832b129c84e8f6507f6004c17e413381e604cc32d8199218a0db44fd413382660cec8508413157904ce19d87df21420304099833d05220b5a099d09d01de0c841f340f38006255c19480f3156e0b2484e80ef07ce2ad2079c0f3156a0684037813312ae12f48698ff5150904ce1648ab5034201bc9058133020a0b3454240f385922ad407981a100de0b9454282cd020a042c905895681e70684037819505920414905895702162a140868ab7026e129c84e80ef218a2b0c30580f313d9065609b82c9034201bc17082fb156e000c4ab84bd213a3d9401d80ef094e180c862860b13da169c55a862b153e435c6748195150a0ba44d041a1859206847d981368343068486f8957156a128469185391509068616484f3150a430c4ab8ab7213a03bc0d08ab489e72adc137850d12ae0b64279450d8ee21b043859101156913ce16487832415131e7d984b59e4601ba197c32f0f9912ae71c91b11c61110e30c85bc888300fc06d42cd85ba0b3217dc4b50c32110a166c61b06461804291908b05f61d02089c0d30225066608686b7210e066211ec6030c02271a0d6c0ef0359089e001837483c316342c7890a832f1dec4ab412b821a043c4a140038256000a0b0d0850c8904be64e8d35029e2fb2067cd3b17e6052466d40cb878a3512001c003025e058480687ef01961f140674161825e02940568561019e12ac80140cf8b3e033c8ce80cb0e3e11ac0b0412f865e05f42a0818280070cbc001817d0306120c7789003032e0b3403140038882064c561832f015a13e405980a5025e000c13b822709e613ac31181e082c3) (q (ReplayFast.packedGroup 6 0x2562183d0c508f5044623d8fcf060e0dbc85087df0676248447e811112790dbe32c847a860f11ec32c82d521422484498847b0c060c1c371896081c3038432f417f82fe42c21add0b7080d0cf62a384fc85bf3a8475982f91d11068619e81a085430b7c150890282d30d6c0b4909c86b705bc17885a7099a38921acc5a7099a1ee203bc38100ed0d561c0855c868f0e0420b43398702107219ac38108350cbe1c0835a864b0e041b94079870201e2191c38106e10c861c0836e82cf0e4c0b3431f8812059a18ec39102cd0c5e1c7816686270e340b3430d8716059a181c38902cd0c061c3816685f70e140b342f98706059a174c39502cd0b7e2ad816680030e2400042db87160ffa151c2a31ae50b661c7851a85af128c1e842c9804e1152028c05109f50a7e28b829e84a7128c129413d887e114c15c840b062e04f416442cb89720ada164c74f216211ea09ec3230c363b648a5813c836306c4239847d0c9204f43a7423f847e32d215fc76b08da03448e741ef8556189c0018143027607ba0f0c6e100dd06ee1f381bb0c02128417c86ff21d1065e0f0819681d3174415f80e883cb136c190406d80da024c0f280d0857f17442ea85d71c6504fe009813e857b081483585ee856b021403f801e80bb01748aa8ffd02710ac616b8bd2854734040a48c328543155c0b341bf837e34ca14dc08d05ed0a5e04d80d6851f26647a042298452083a117c22f02cd005e0b9810d058d004600b801101a1083e10783b502cd0a3623384588507103c0b342818ab20b8c732426f825e09bc2e98d2f17ce09f60a78c9884df34dc5f7814f193d09b62eb8d2e84af14747c04001863e13c437a8001207908c614f87b306d104667cb8118845f13cc47b8bf7071639120ebc3b303ae059a116c4b72001088e0358cbe840b0ec4164816683db0d540b34109a0fa2b0c0f68109095907b62058219040a3c8c3cf8456837f34bc2ea8d3683630c8c1894187864608b20b3cf23030e000c0b341878362061c0df907d046229520dfc1b10446061c00184a7037e07b446a41878446129c32c833f22520cac0c3422383620a6c0ab800302ce116c1178281065a0054084827d04460c6c261422f8006059c14d822f057211c4698422f8006059c13e8219045e0a5c118c6030b4e34e2117c27d06361654251800308b6059c83e8223056209ba0d8c22f0536000c22d8167046208bc14d800302ce06c42c685cf0bd2168c69a423185020f6c15041b1845e0a5c00181670536173c2c6913d0e9e1d5435c8487063208c408484e903621b942d1826c84633b64001845b0b8a0a02117c22f0006059c11885cf04da43142d1422f8006059c11884a71dea01bc117894504ae3b7c141422fa18a08bc2538ef500de3d9404f800302ce427411885cf0b4609bc3ab8edf0d560a0c4a489090c020c6c6bf9137053a3e8448d42839be60d1c111426fa262191430089de84db169c5548d7e84af08bc3228601153508c68628282845f12842518a9a845b0b7430d8523117e1d0c2399168844f0434085898a8447000c0b3848904461964371818684473c8c539848914f6000c49b84a30b1a43144e7831b0e4e1fc20e7c1cf04cd06fe0df8186843f17ac0ab41878c4e29dc69d40bd800612b40c3822309520b84301831904fe3c8c16d84a31e3e348c3aa849b0d722b0c1cb846f0b4e03c414785ad036212bc05e8ca110a6087c3b580d0844714e423791070935072685b82de827b186c19182d904de3b6435e813d0d86194415a84ad042e07220b1c16322a5066e32c819a843b180c09b421b8c3611e20d6c0030815055e10d830302ae06b420881ab057d086e10e8137035a104410d8222843b0874111c32f086d08760d68411060637cc0ab41ad905e06b41788136835b0afc41782d5035a181c25083190606055c137827f105e0b5417a8f2309ce132c32641ad8606055c059817d035a0afa0dac31b036a164c118421b9e4604ca0b1c07d065a0c3c1118339010610940b141ff9936175c64e41ed82ce29ec6f9894c83b7082c2b941d7a1f20c942098c148397021483441c59c6e38ec2e98e1a83830854889820c831b07fc06c417182e205240a38c8882e332cc0a78c8082c30434087893a82bb05245d9415989ca485a09ac1dd1b31047e48181d71355001608f832d0212424400286131e460ce4561818d05aa04d40ac90dd1e1208b20acc60306321d7c3b08edf0cc624ac15190d512dd04d6084909d01de0cb419c82d51e462b0c0c6907d0692047c84880050c2603cc18c8603094619243a787551db21ae414790dd01cd047e83e832d000a3c8c19c8ac3031a0b540ac907d026a042409b9091000a184c86e811e82b3184c3af87611dbe198c89581c0826b0d24084411388ca08ec045811301b1047e784892e8213047c08480050c2641f4791818d000604d421f82050816115c15b83190c06128c8988595097219343a783010e6d04d625e832921ba1d7c76f812d0c0622fa096c42f226210a208fc2e91f4104562f2865a82130cb478e40e99c56174c71640e7826e240c0d98914800b001485086590aa24244174907d031a3c8c13484a70b4603bc073813701e60c6430184a31e3e1d5437f8107032e1dfc07441078b4e38d2074c0f30b2a164430589fb0da6278a073c5511e460ba40c680052142) (ReplayFast.packedGroup 6 0x1b46c94001809e366403a806921ee079c33d80011fce3d0c6ce8bd706de365402683ef06460b6c36d406d80ea013c03490f706de008c22f902080d301d45eb836f0046117c2328d95009e366403c8d8b03ba310c08a8d9307323cb40348d91197a009c03683bf0b8104560ee8c4300f2362c03a8bd700020dbc6ca804f1b320dac297804d040a08e46cd850106aa3dfc39581151b39077603c8d8b00ea2f5c0008d9506de013c6cc802105b236441cc8d930a5e01346f780771b3a19ac08ac67b04be1d747bc82c505860c948da8da080f301d45eb8d9506de013c6cc8531009601e462180210cf201dc6c8866f1f9a0e6437b872f1b260ce41aa8def079a140c34f8d9d1b36367c6d08579067901e603a8bd70096013c6cc853106de01e46c983991b22141401380d586aa19c4397407980ea013c5eb8d990a620dbc1b582050472366c28083550e5e3f3419d807880eb0dbc011845f1b2a013c6cc83a7074203146c88d930a5e01d406a867903f9035603a836f0046117c06283a11b260e9c6c88d95009e36642e781350bae368c6cd808d1b2a034c33d8c431b161d4c2df8295022901d60278d9906de008c22f80c5074e36446ca80d3188600ae2ac82d880030dbc011845f1b2a013c6cc8075074e0e840628d911b2600ac0f3825901a619ec62181dd1b3a0f2c000402b809e36641b780750742364c29783a71b22008c22f80c51b1e36540698c43005619e41f681350c6a324a03acd8f009e085406c804f1b322f5c0fd836f0046117c2328d9500ea0814689815501b618cc31a82391b42367c6cd85d70e9a17ac4434075809e36640fd836f0046117c2328d950732090c6c881dd1b3a07d4013852b0b81008e06a80231b220dbc03a8d9307422f5c013804f1b3236540f1872d0e5e3cac7e68f6f077e087c0a1867c843f0dbc1d08bd700da32f4227846a80db0dcc0374069812614ac2988d9d1b16090c034825f00d9078e0f180d500ea364c0278d99004636442828d9506de087c6d0844d048607746ce852b06a9087e0278d990046364428280d51b2a0dbc29683550c5e04d42eb8c9283c70dbc03a91d11b2503561b780751b260e845eb804f1b3212440f390f703f6363c06c9007083239ea03ac0231b223654027836b040a01d406280d503c607f60698c4280030fbc00041e3809e366416c804f03a315646cc40d59b2a008c6c8804f06d6081403a80c501aa366429783d503a2310c3a986790d9a173c09a85cb0cf6362c7f085bf0c3a36820e8c0750046013c1b5820501a6031206ac08d06dd01d6011804f06d608141b7808d0046013c1b582051b3236446ca807518be03540ee81e881ab008c027836b040a36446ca8d9900ea317c15786db0dee0fc41b7849103d20d1c2e785d7077e368c6cd85410d2a078c0fe407586de10e40278d990a5e034c62187531b721b3402c8f791b160c8433d83ef1b39008e1b7804f1b320e9c5eb80750046363c10a81fb03a20faa011c07506de0e9c5eb83991b2601340278d990a5e087c21c83250dbe1a9c339833501aa008c108825f0eba0b141738da10c5e169c6cf402397ae01341b7804f0cf6362c87b834b1fc20aac17b86011b3e0a74648802300ed03566ca8c5f03d203542eb82391b350cd61b783a717ae0e646c9804d009e36642978439064a1b6c37b8d9503ba36741f78334843f11ac03ac36f074e2f5c1cc8d93009a013c6cc852f1b2a050c231821f02da3244011807501b603643358fcd04723de43978d9b064614042eb83ef06aa36740f3867b21ed087e6ca8d991b1e18cc31a8da11b3e1d3480d81dd043d0dd639f82ce86df0dbc0278d9917ae0ba46ca43738292344a1b7c04f1b32365418b83031b22364c7e882d1022b0f4c6cf404f809e364c08a8bd70756365417c829f1b21045608a8d9483eb0efc03781d182aa344a08ac04f1b260c3408a846503ea158c0f381d1074a3644013804d00e201dc1fe866d1b3a3cac1b7832f077e0cec037436f8a163cfc6cd41159b46013c6c9830d03ea079c1d28d91004e0ff408a8d9c83eb07d4621804f1b260c341d28d91079607441b787510ade367429483ef149e0dc67c9834686df013c6c9830d03ea310c1d28d9103a213fc28985371b36174c7888d9c83eb07d468942db8dee0cd20fac04f1b260c340fa846503a20e946c8836f029205540a78cbd1b1e32447aa80131b16317c29e82db077e0f246cd86951b4d0dbe013830d009a01d4037866d0cde0efc79586f7065e0d1c27f83ef078107d60e8804f1b260c341d28d91004e0134038815701b20cec0fa80750cda19ac7958f79064610141f7832f1b4a36720e8c04f1b260c341d281d11b2107d629a853d1b3a19ec6c541d18b9e0b240e88d9b0a6a07d20e8c5cf061a0b246cd85e11b3a0fbc19a8f93149d013e1cf869b17ae365418e804f1fd63642027c1e70e4632f41cf869b06de08046c581d11b421eec3518681056614ec5eb831d009e364462f8fdf0e7a15c4648436f9e6a08320e8c39f0c21013e3918cbd009e0e7c0f381d10d4a3f341058bd7063a1cc46c88fdf19210cee6898bd701b2036c0a781491922004c65e4307a08218b406c41ab83561202065c3c501962f4c0a68cb8812b0ee404a83e48187030c182411188f604444b28307121e3c8c7b28951013e44c43ab86eb05ae)))) (q (q (ReplayFast.packedGroup 6 0x35d215fcbcb02962fea0ddc10f021a06ec49e420d85c206b2020c20d0426010435a42ad8f36350c0a68cb485530dc419140ed8ae60bb4018828501da15b2145c54306210a162b980311e290a0e60f8e9d04420ba475384411b69094623284b4849b019c102420384720b6a0d4c433085a03bc23f81a902f9080611c820e8327180408841198b9e036462d808d00fe04640c941dd86721b4419741bd9f3200c468c410586da35ca06ac0d50379037e5f08149199901ee0aa814b176d01ce11c820480b315cc018856c80ab17ac074815680a3014402a8ea505f23ada02ac31705f63a62028ce8d1ce20c0c73e4031820a145c2b4803104063cd411e40318a3204146ca80df0a2e144c28a85670ad213840f380551ca639f475e8ddd0062413434b85cb00b20dec7e08c751e22014202ac5671e2214640828d9501be145c28a856909c213fc0f3805906f63f0482881dd00aa01cc0288c7118ee0ab462940739bb2377c6ed861104a101460288c271caa2b6476086111d610156350869903721a947e680731cae376472a8c7119c215dc12680551c9e184472c4073850a30a463c80731ad9016628c81051b2a037c28b851503ce01643508699040237e202cc0df020a079c6f48dcd1c0a016438a8fe11c2201ec66982ab1c36114431442518c62378211ec23d1bf108060188de9209a38620face7918420c0474a41bd83ea39f208ac01301b1037e100820b020a146428b85130a2a159c2b484ff03ce00046fc8e191c2237345f3823d0e46334c06f8c9902da04540d1c1491a5d04563918cd31c2a37e40d181150c22386c2f9853b0a221eec2c381bc81bf10ac0a380de847b2f9c1808e0483eb3a641808c2483c333f46b481491849063e10e804e82ff3f0406c41058a26159c2b484e102fe0414079818f07920be41888e0a831f05fc2b385690a2e07840c78115011207be5f1830d1bed063e2b4851703c207bc10580d901b6063c5f1830d029e0524652801319d907be2b4851703c207bc101818f17c60c340aa8e4483df05fc2b3810501e6146428b81ef0a2e144c6ff83cd188907be6f38d2b041a01fc0a8814b199e325407184f883c315a42708310831f2f241868d48830f0ca426e417f8a2e144c904817e8303174c078417f8ad20c7c14185190a2e144c28a856709c2060424e90c503ea2b0c31b828b00de38dc0bf820b062203520bfc17f0f2a1e1a0c0c569063e0a0c24e85130a2a159c27184e109ca188c0c08e37038a163c7d58e3f1dae431411e41818c32020a0bfd1ef1dad041628b85132411040606a85d31c020c745f740f19c020be470640d581aa0be41868c0a81ab39c418e8c188107129c83f80831e46060c001809f020203c4263907d0c4e173c2d1831b0d921c0471b847703de0352080c9f113d2244412882d681e3020c79185cf094e41fc2d180f10b920b1c3648e3281e3129c83f80830b9e3c8c2d1818101de000c7d0800505aa189c18d86c901e238dc30d817e81e3189c36487010df638dc87f847701ab063c543408383c2020c0a184a701aa03c432c90af02763372078d07d01e1035625380f103023d9405280fb04f204040f08083020a0aa483e81431f9e196426c87df053211b421d80d900ca45ac06a40f183c2020c07882490286129c0c081831f9e196485780a5067e136419582bf05ed03c604181e105be0b9c505865901e2181419f81870656285a173c34903c10b7e1a48a3485b717bc121820483c30784001896883c3129c83f89fd01063c8c0f780f3018241f40028ac3026e28ec3cc89ae810707840418ac50942131c09b8f1f0e9e3b6456090970a72030207ec4650eee0eba041c4c7094e41fc84e80f701fa1bec2d382db016a02943e2808301b20b7c0338465075e075c118c51704610b7e06c81d1009e019c121850d06f90b6e06d823b02d6410405d81d105bd0b461f983ef18ad0b165e48317179d0b0e74983cd1d050a9616182a5063a0c5c5ff42c39c8e2fec0b38e50854b2fdc1748e48853b0c746a7429599f60c746784279894e0fea12cc30119ed088611082f9061a3042110cc1f063a39da027c04f1d3630a41808e7e843f0c5c0b38c2883fb3adc18e8c3483f70c5c0b38c2482ff291c0bf8a4483eb163c2c689e483c70c7474341dd9b2a1d6c0188c04809f013c739830d1819013e18e804e82bb0bf40ae814f028a2f020aec15d190501a60348bca83a341741af80da827f034c09f41b3877609120d8c40d1be612c20d6c499087e37cc20f413d8c36180c18c81b0826b0cb42298fa105aa186c09a84b3022218048458187063603bc87081ac826b3c1409e411f9c06383c1808bf4822b07840ab40f58366000206ac22711fd02f608f813681733bdc11040799a76350c3198d7080eb3c44800406d981e0be460e40699ace059c6a5404f98360be461440478c523c52011c2d106e9008605e80b88003365c0278d990002156403a8bd7009e36646ca80010bae366c01182050472310c0108da31b2614bc09a85cf01ea317c6118da10a961a7c6c540239b2a01d45eb8023009e36640008d13026a0dbc22f84650732090c6c88c5f03a20a941df806f029232f413c8cbe800301d45eb836f0046117c6ca804f1b32000462f804703d2364c1cc8d910a0a009c8108bd706de013c6cc8d8b21ee14c406a40018002) (q (ReplayFast.packedGroup 6 0x1b6036831d061a39d20d0c46d023a0722098c2191c2502ee2708059050602ec61683131d7502ee1818e30817302e405d80b5026202e401c81a082bf04f409a413181b602e416f815f0262075c05a836482bf046482e40b98172384470f83171bf502e60af828b0171085e0f290a6826304c40be830682bf1a6c10b4101847e0b1a075c1010479031e0b28495088e03ac02ec05d08ea031a01acfb702be00d4094c33302520d0a11bc13d01f508d66fc8dfd060637da119c3070409087e5de8bb9062e2efa10dcc37043e303210cce0505f637e20fac35d052e23320b4c5d51c0103ee08885a281773d5c1b0835f06c613843a581d6817307d405c8c0705f2305205cc1f5061a0c7473640af81f634ac1e48d3481170ce4368904e80fb01f404580bb015e05f41bc8218815f022c057821b02d20c442a680b884371a6c057c0af011608660e882179c0e384417c8dfa802b09e400a40fd81fa0052106c2510029066e0cd801483db1fcc00a405d80ba00520d0c1a10029079631b80148227044c00a41c9a25200520e1c6cb002906f60f28014835f06bc00a41b7852200520dac24f002906c63838014835b0d2400a40af815e00520d5c60b002902ee05d801483531c8400a400f801e00520d3d20b002906967318014833f3bf400a419d9f6600520cacf650029064e7d6801483233f3c00a418d9cba00520bec4bf002905e6268801482c7118400a415788be00520a9c4650029050e2608014827b196400a413589b20052098c4d5002904b62698014823b129c00a4119894a0052088d0c5002900de3b482ff006e43b413981208213090c06c40838106005207fcd3504da34ca07dcd131a5e34ac5e381531a4d03e66348e051c260fdc0de8e168187005406d80d903ae02bc1078067097e0f7465f80e8816702cc0618c2b062e30e2061c167063a3ae2059ce8f181e0ba4740409f802a004c07187f300b9027684e80148043018465f4019855a2ff200ac09f013a00847918019002a055c059819d01f20c6416680c30356125a07cc015013a02cc0ab8429033e0a9a059c003013a00540ab843f08ae0c6416591b8813b006400a87cd061602cc120809d053205f2059c0b300330054890801881eb40841024019802a3c8c2d184cb002a172400c8e3281c3175471e40c39e4601bc00a80c301fe09a489d40c3802a3c8c03782b90b46132c2d384cd0bb502fe2c5858f036d02de2be8264813f428400a865a813b0054417405f9fe2445c2f84055a02a084200ac09f00063c8c00a80550326115c05b84a32262191420585830f110156791805f0902017c04e809f002a01540859131220a1d943488191017e214c1fc405f813a027c00a819500ab3c8c24b831f0946469c059849902fa168423c4015813a050c04f8f2300be000c3a787550eae3b6437f86630dd6030c0708453092e11e443e90dd0c0216a430b8615002a01542aa863f099205441a884330ad607b200aced90006114c43e85a91e46125c25184bd065205e423c84c504fe160c0d48357060a42dc1db85b509361acc26f8015065a36c421081a7081a29448888217238503863aa86630e9e3b6404e800305ba441430d912b0221030e04e8143013e1d5433186ff0e9e3b6479185cf016e21f486e91050c2e185426284970932180c070840d0436070c24680c30a0a1cb426b830481c3000c059801502fa449c12240c38cc61bfc35c8287038502de00180c2813b027c791800300de027405b80c3887e04f422940b7813a0ae479182370e9e1d5c3ac8ed90dd61bb405b409d8572027c14982f11e0a0c2404e8734816f027c15c8f2321ba4414098821b081a125c08e84a10c0216540f681a880bf017c001809f08a6186c15b8135032634ec256902b0aea1aec2dd8d8280bf017c04f8003016e03840d6913d0e9e3b7c76e8ed901863bb40d28fa1017e063417b40e1813e3c8c15c80e1099a169c69d8d7f14a2313c31240b7813e0e74791805f016e0ae407082fd0dae13bc05f8021237a03641968162816f160c04f8f2300be000c037820d013e13342d382d71a8e0bdc2b580550466046202fc4bd013e03d4791839d00de02dc05981b100be165424b90d30901017e18d806f01f202fc02f85530c95017e06c874f1dbe3b7476c80c3231606946d8832100be401c12340f99dda1b5c345911b043502de001818302fa035c06d8485090603ec05f91710dae184c05b845d074211c2061c4bd0ebe1a2c77690950006030a07ac09f05e203e41ce40e1813e0e74791811d03a2086c26685a71aaa07b430d8496813f41f4791827b01c22944002802106560cfc561818b0bce04b43a787571db21aac1ad8ed90316160c010831b039244dc04f80db24020d62070c003000a0084193827b05563c8c561818b021205e4096874f0eae3b6435580f5086a10bc21483c7097a21f486e831b0432165429985b70c2a1b0c0da82351c2a1824070825281eb04b43a78ed9039203d41ad412d825a469c20180f5068909ee83e80050572000c059885302fa09ec89380d0840717c406c820301b5064e0018192848f3b641a781a50b02091a179c0b520b902761798089000603e407f809d23790c86001830502160ada18fc40d2262125a17ec4070b2a1272176c3ef01e10b9e6da82df8072110216dc2f917750b5e26685a708e2) (ReplayFast.packedGroup 6 0x9645de404980920c3418e8cec80ef329c5d78301195101d6006844880db3bdc7a9405199ea0f2467f404f9786053c642403f828a2ed201ecbe903a900ae0158f3b01b600fc80084e5084e417401e800d07ae05e401f822d017500f622791f709c200f2015c04f02ca00ac7e4404fa4520812026c21f052a059c1748cee80930b6c5dc404780d20ba414e40338066319a012c025047900d66978d2d05f234aa019c3f301e100a60148130805f036406b8061011d00a611a82f9062e3822011c0350322054c0b18029214e0b9c01180350ae6011c02c8089006601b43188ef7009d00a60a9802902d600bc1f481d0805f054c0b18049060e08d2014c15302c608cc0a982f301b5008e01a8153005e008c044821520ae0132011c02f006a01240b18153005200f4011804d82c6054c119403d85be4002014c02f005200d40b18153007a036c06c81590466074428e85ff222a17aa01ec4e309c200bc01480350092054c0b180c9046a074428e85eb0b9a0564055402f805e05ac04e402f82a6058c853802e805300d40a980290ae603b40188089024a046c0e080db01b200f4135402982a600a40e887b302a600e40e84029806a01240b181530052008e0b28023046900a60b1815301b60364102873f00ce372c109837d0a9a0b3c2ff80a70d2a1524014404b81b20814101906b046e17aa01ac153009607440b780d902c60bd417882eb003a04f401a82bc803b054c0e880d902c615cc102806706fa1a542a6801d0a1e02ca025c16d07d101260a98163060e0c5c17c8e0902a6058c1838353004a054c0b78089032500e60b583e8806b429c110403380660be418e8bf880672fdc1868e44805f0b9c012c1ef05f20c745f2401d801e007401280e901b241ac102800f004a03a42e782df00e90096007801d0b9e17dc02c854305ce03aa00ec5cf001e0074012802f0066076c14280591ca638dc4cc84f4805f009400e800f005e00ce028903101d100be012801d0b9e003c02c85431c160be46ff401d803a009614f80e9001e00e480085cf1e21007600785a7003a03a401285d71bfa0be48188e08804b003c2d3801d004900ae0198194804b03a48188130803b173c0ed82850bee01640e28543030247c46f4400f82a6055c015800f011a0eac00e85a7004a38bc2eb8e18804b07c425a855905c6000c11281870df5007600783ab003a04f42f8401d841a04dc170815302ae003c046820d043a169c1d38081010e00ac00e82f7004a0444195833f240a05e401781970332020a017c129034d0096002832b02320f8c80491d3099e02a404a849304ee0c5200ece4b1cae00bc1e48dab01e640240c5400f82a6003c25a802b02ae036c06c801d004a00d401d8063023a020c08880b5000602c402480010a92065c0f5810d1992334c33d85d319ad012600185a7043a065c0868cd8806b009406d80d90126054c25a81570006012c09d800520f5009604e80d901b6054c00784b50056055c01d8063023a020c08880b5000600942d3821d032e04345e2401d81b2036c007802b02ae054c00e809d0076018c08e80b5004a087401a402597ce174c5678bf500922fba00ec157004a072c06c80db022202d435a81c7003a47b2012c0250139012e0258c7f029e32c2025c1470292321a012c02501b2036c0a9800f096a055c01d8063016a00d40258149029a34bc6948d3901fe47f409180ae8097054c0ab806304e901260bc857f012100d60a98157010612d42d38ac3035204ac28786271a1d00960f380d901b6054c007802b02ae00d40a9800f096a00ac000821d004a03640ab826f0486012402680770cda3cac34c8289193207fc29f83a519290126696814f192d00d60f3803b00c608740008025017e1a747e680770092012c0268cd120423322017c3c90115003e0a9802f0ed6003a017c5cf005600bc5d48c99059232541cc83a5192e326c0bd8001006a47b2017c5cf0056054c09e85f1074a00bc04c82c9096a053c6974099896a053c695402f97ce2f8c1e4850b005e077201ad1031f7900ae01580d4801f036c27c80d9224e04f4088800f0bda1b64068809904c23d1a015c3ab074e00ac1d383ab0742055c0a98e2b1c2a382c63581e90b9e12ac0bc80348057169c04680d31c6a07c46ff8e2b1c2a00ac6234035820e12d40d28117006a020c06e8224822f08746ff8e2b1c2a382c0ff8c6b0b0a082206ac5a702a612d40ab80db17da000c06a8225025e036c01d862b010603760868cd481ab35fc0a78149195e342401d862a8053037401482e701a9037601480dd183230941818c3481bb0374174830d1d49037675b83131d3100a606e802903f607f206ec54302fd00a6791802901ba206474690a720a239f40f18163047e01ba06ec029181630d428b83671e9100a606e8c0b1862091c22780291eba05741224029848e415c5ec8507089e2f042268e37088a05f4571855507ae2e9c79a802917be1ebc3dd86a10d3206e413f862f18763bbc14740dd848202e412380dd05d2113c0f040dd85d23abc174819f048e10e4226844f20ae38dc67e8d950eb63cd4024850703f2377415987bb0d421a8c34c86810372288408b827f195603747a8424786f2091c1bb419f82c6067c1bc824789c20d9a122c06f02c61482120c2e91cf908fe6798d510292302a10cc14b1a75))) (q (q (ReplayFast.packedGroup 6 0x3640498035000600340ab823900b608140688f2f004e0cc4169830f0785009e03880d901b600d411c805b001a055c1028f2f1a76007c8f381d5002a015200fc07101b600d4006801f004e055c11c80f4804f036c00681d7041e0f7c810851d0379007e01580350016151425a801f026a412c156401f8016007c25a80350a2601c406d80d90126000c021802b001a08e41cf8cf91b7e004c69580cb03ce009c1fe8cb3029a34fa00fc545006a144c125807101b6036404980031d9e096c12a804300ca00ac00680690bce04d4106839f002600dc01d8f47003d00de03882b107de05c2015c071005500d6698800d006a00dc07f8013178e34cc1d383a11a5634b416c81e9007b31040698c54806f00d407f800d02ae00dc28f803500e2029c0064037801a41f40074035801a0eac1d28013006a2f1c6958d3509ee0b2201ac00d07562f1c00683ab006a004c1d28d351a56036406d80930006010c164850b015e349c2e786830a32079c3a84035801a0e9469a8013079234aa018c62701e6023c28780511c6d00be2d1800e8053036409f80da802738440098be7005e00340468081006200dc01a803d005200340ab862703aa33fc0a28227034e06ec47f403d8016350400a82f6806b00c40068081002a00341d5808d0016003c17b8034806f0034014808d02ae189c01b82e303a900de10c8cfe806b466c1384031801a007483e813d001e044479185a2805f00340ab800b0056021c02e80e3013900ae05480da802700bc015807101b60364009827d1a5d00ae0158cd2805f00a4708402b83460092014c20d0019009600584b4801b00ac00e800d017204b40128029006e0c1c2228495005e0ad404d803c805f02e4015801d025a00340148307006e0c442758f23024d00ae01480370172002c08e800d01b6036405a8093015a019c00f806f0a4900a6015802900b200c434a85f7004a018c017820b01d6082c02c84ed05de465c0c7402f805e018c01a402f832a0094017807f010a0d0405c812d001a00c4015802900b213ac01b800b008d00be00584b500c600bc06d404787f602940508268806300ac0128029006201642758063016a170c1f1402f805e036201ec09701ad00ce09e801c805704f4015402f845e05540a581510092004c5d6809500ed00ae031801d023d00960158573005e00940ca80d3003a01a42aa80f9005615cc0178025032a034c00e80690bca018c0194025805e018c012402f851600ae01580b9001600a4017806101a640440c6402980c600a2015c0b90056018c005804d008e00f425a814917d602e401581a700c6011c026800b096a05140488149040a036483582a102162f9c031831702d22eac060901905ca087410d403d80c6081406c906b01b602e401e82bd0bd604b411b83d900e9018e79181d0806f002c0be80aa803b04d4035801d006e002c04f809c806f01ac00e8157010e002c03180d6803b01cc03583a70756023466e803701a6083470e8c4b1c6206dc1f0806d1c0614bc02b82d90ea600746dc85cf0d9a19ec08786951f76172c6eb824903a501b62f884ab01e601f41e5806d1d2101f662683c918a100de66e807300d6055c1d5808d041a403403e8e1d006e31bc1f88d3d0e8e390a01bc0b318de0fc403480b1058234f40c488fb12be00dc255407d80d602341d5815700e63374106900d016640bc03e40b3817a02fc1f880b3031234f205fcd6f0296396a05ecc7302963172059c06911f60a044af407d99ba020c21e8e4280e701ac1d08e0e803b007416c406d87c603cc16182d9079e3afa035c00b0341014e029806a80b7016c126406b87e20aa2022c07301b5010e12f8ece808306cc1f0403385da00ca01ec00b08d9008e8418626803b38740708e308017002c011811d033a02740ca907f01ee3c8c0b5816d09f214e400e80d900ca0102005c07d038600f40eb800b00ce0362005c06d0016010c05e853905ea401c17881e506fe0de465f84e1133201b405e82f105ea011429c81e50c4e050c01e80230165002e29c80bd05ea401c03682f1008a07943138143007a008c005806b20ee088c1bf84e1133202ce1b4823b01860f7405940bd828614e401e81e502ee05d4071814100d6075a059c50f017901b6107803d807a0bac059403d807a0bd4059403d819204d40f280230ae601b406787511b7e035478280bf0362050c114804504760f7401e80bc817f02fc0118573019e08a416f857a81ab0cdc08940cf804602fc2b98517075d03260f285390c4d02fe10b839b03ca03f406c40bd838a08743d880bc8177186416340b3822602e2058c1611a2d01a60af813d0046047403481c9041a11b2034c13d0db2008c034833f065604ec313844301060584688406f884a11b2003c007004602ac2b5806f03be04ec0888fc5019e45ac0ea40ab88da02e2054c1150139029e09e81af0405026615d800f041e07cc7de406380c60632044ca51189e188a011c19b0045012e04c8d3a807304f42f740238172054c01c81d1009605bc04481650046058c0ce85a70152429c7fb80a723e2395c670825d0df502a61838028814f3fdc70d40398072012e3d9815303a2058c02590a7004901a608e813d0391011e0348047058902661a68cb0812b0be45d54091854a05340a582c5057d023e0958a95021625a2024c04919de) (ReplayFast.packedGroup 5 0x2740418023065603bc0dd802907de3342014ccc51786332c68581eb03a9009e0278149007d006601080d901b6024c001801f20f6002c25a80011fea01ec00584b500420004001800d0032055c09d80de803300a400c401f8042009c00290a1027a003406c80cd01b6002c08e83fb015a3c8c7d081ab003e0bdc04c857b03b2405a013d0a1027a008406c80cd01b6003408e80ad046206ac00f8996804300840ca80d3004e00140e74027801a00841d581c3091e000c08e81ab013a3edc040819509f20fec1d481b502220234019801d230e474c00584b5002628740138ff5020a189c01885d3017638da013c0e5066e0bdc39c849f05a5008600681ed001a00e4040808d0002000c08e8111032a0fec0c58f23013a007c2d380d30b463edc06280e901ce0874115401f801a04441fd8f23005d006e01081088003009c00f801b001a34bc5e380810002081c81083a3197e34ac69981bf04ce0b640698c40800334c469680011962015c00d8bc71a5e007c01a8003001a083412b83ab1a5634cc01582ab021e02c46dc83f1007900ae696802b001a006c5e383ab1a6614bc00e812d02f200046588057163234bc0138249003e00d40e98d27005a035c62a835d03d2014c24a85cf037e0efc2fc848b1ef900b6006801b178e0eac699803504ae34ac697802701a6097c62081bf05b100ae006801b178e0eac699803504ae34ac69786a10d4a3cac36e8753055e00f2000cd2d001a006c5e380870102023400e8b191a5e009c124801f006a000c0058fb7027604e464382ab066209dc0908001005a34c40bc812d04ae0eac0638d2b1a6607d41ae852f077e035c0458f6f0b9e06fc366854b0b96349c7bb81cc804f00ac00f8003004e3edc04e4027801600d4006802b003a01042f384b5074602342898ffb075600ec013801f02020412020c00d005601041d38d308083004c01a802b003a007c001804301a601040239017027a1a52023c02b0086034c006801d075a04b40c14043808600d4015803b037e0034046802701ae3fc40fb804705a201a44d34047801a00ac04680270102007c1d08f2f00f1010e01a802b1a6e00ee01d801c804f00d40068043027a0cdc0158087008e009c33b92011eee3ffc0c290ec808f010c09e85c90016007c25a82d50036000c69b828d02e6056c1634043803600745ea403b8bc6172201bc00320de0362015c01b178d009e7918694803f07b4006401b801a07b4013807101b21ddc0158035003e044400d80890096020a00fc03500e2036400f80270006036c04980d10a2642840d68111065a3c6c05b8262804f01c406d80350402007c015807101b6)) (q (ReplayFast.packedGroup 3 0x6008802101b2036c0498003003e0344033800903ae0034022800f041a03a42f58001016a04cc0b940118042036406d80930006007c06880670012075c0068045001e083407485eb20f63b3c00083c5004e0a6408880b5042204cc48181970f5d002601080d90006007c06d809320f63b3c0688001001a002c00c802500120a8c013815701de4154041876b05de41f431381bb0051002601080d90006007c0048011001602740818003003e0094009800d023a06ac00b802101b2036c049907b20fa189c05d8cda802700940018111001a008406c80db0126007c0688067002641ec7678069027a15ac0d7805f067e) (ReplayFast.packedGroup 2 0x200340018007000a005404080d9019a1722003cf23000603ea002c195015a3c8c0018001001a04740d5801b0016003c2e48fa1000a0a6c2bd4003801a04740d58001000606b4791813d08960074053833f205200dc051832b000d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24434 : (runProg 6 (evenMask 217) (s24434,get4 s24434 0) p24434).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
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
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h8 h24 h44 h60 h62 h63 h64 h72 h78 h80 h88 h96 h103 h104 h106 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u96 (R u93 (R u78 Z1529 78) 93) 96)
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s24434 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4451,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1024,Z5509,Z1024,Z1024⟩,⟨Z2031,Z6835,Z2031,Z2031⟩,⟨(R u62 (R u60 Z2958 60) 62),(R (R Z7648 u24 24) u88 88),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨(R u72 Z174 72),(R Z4944 u103 103),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1315,Z5674,Z1315,Z1315⟩,⟨(R (R u45 Z2312 45) u61 61),Z7179,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3427,(R Z7746 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z502 78),Z5203,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u29 Z1473 29),Z6152,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2523 49),(R Z7379 u44 44),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3712⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94),(R Z5344 u103 103),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94)⟩,⟨Z1818,(R Z6608 u104 104),Z1818,Z1818⟩,⟨(R u113 Z2720 113),(R (R Z7482 u64 64) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4095 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4556,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1077 93),(R Z5544 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z2090 45),(R (R Z6856 u44 44) u104 104),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u63 Z3018 63),(R (R (R Z7668 u24 24) u44 44) u88 88),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z257,Z4969,Z257,Z257⟩,⟨(R Z1354 u94 94),(R Z5763 u103 103),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7235 u24 24) u88 88),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3500,(R Z7779 u44 44),Z3500,Z3500⟩⟩,⟨⟨Z544,(R Z5228 u106 106),Z544,Z544⟩,⟨(R u29 Z1565 29),(R Z6316 u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2556 113),(R Z7408 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3765⟩,⟨⟨(R (R (R Z803 u8 8) u14 14) u32 32),Z5386,(R (R (R Z803 u8 8) u14 14) u32 32),(R (R (R Z803 u8 8) u14 14) u32 32)⟩,⟨Z1853,Z6692,Z1853,Z1853⟩,⟨Z2783,(R (R Z7510 u24 24) u88 88),Z2783,Z2783⟩,(R Z4227 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4602,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1142 u88 88) u94 94),Z5589,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R Z2211 u44 44),(R (R (R Z6934 u24 24) u80 80) u88 88),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z315,Z4993,Z315,Z315⟩,⟨Z1393,(R Z5824 u103 103),Z1393,Z1393⟩,⟨(R u109 Z2412 109),Z7311,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3578,(R Z7813 u104 104),Z3578,Z3578⟩⟩,⟨⟨Z564,Z5253,Z564,Z564⟩,⟨(R u96 (R (R (R Z1658 u80 80) u88 88) u94 94) 96),Z6444,(R u96 (R (R (R Z1658 u80 80) u88 88) u94 94) 96),(R u96 (R (R (R Z1658 u80 80) u88 88) u94 94) 96)⟩,⟨(R u113 Z2603 113),(R (R Z7436 u80 80) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3858⟩,⟨⟨Z930,Z5433,Z930,Z930⟩,⟨Z1925,Z6774,Z1925,Z1925⟩,⟨Z2820,(R Z7556 u64 64),Z2820,Z2820⟩,Z4315⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4675,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1194,(R (R Z5625 u103 103) u106 106),Z1194,Z1194⟩,⟨Z2275,Z7085,Z2275,Z2275⟩,⟨Z3331,(R Z7715 u44 44),Z3331,Z3331⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5029 u103 103) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u60 Z1429 60),Z6008,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u113 Z2506 113),(R Z7345 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3654⟩,⟨⟨Z594,(R Z5292 u106 106),Z594,Z594⟩,⟨(R Z1759 u106 106),Z6524,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2661,(R Z7458 u80 80),Z2661,Z2661⟩,Z3883⟩,⟨⟨Z985,Z5468,Z985,Z985⟩,⟨(R Z1972 u104 104),(R (R Z6818 u24 24) u88 88),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2867,(R Z7610 u104 104),Z2867,Z2867⟩,Z4371⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4484 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1031,(R Z5514 u106 106),Z1031,Z1031⟩,⟨Z2036,Z6842,Z2036,Z2036⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z7654 u24 24) u88 88),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u72 Z184 72),Z4952,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1327,(R Z5682 u103 103),Z1327,Z1327⟩,⟨(R u109 Z2316 109),(R Z7193 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3460,(R Z7751 u44 44),Z3460,Z3460⟩⟩,⟨⟨Z517,Z5212,Z517,Z517⟩,⟨(R u93 Z1489 93),Z6212,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2527 49),Z7389,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3719⟩,⟨⟨Z729,Z5354,Z729,Z729⟩,⟨Z1824,(R Z6624 u104 104),Z1824,Z1824⟩,⟨(R u62 Z2743 62),(R (R Z7488 u64 64) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩,Z4104⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4564 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,(R Z5552 u106 106),Z1095,Z1095⟩,⟨Z2145,(R Z6860 u104 104),Z2145,Z2145⟩,⟨(R Z3049 u124 124),(R (R (R (R Z7672 u24 24) u44 44) u64 64) u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u72 Z277 72),Z4973,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1359 u94 94),Z5779,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7257 u104 104),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3528,Z7788,Z3528,Z3528⟩⟩,⟨⟨Z550,Z5235,Z550,Z550⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6332 u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2575,(R (R (R Z7423 u24 24) u80 80) u88 88),Z2575,Z2575⟩,Z3774⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5398 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1860,(R (R Z6752 u24 24) u88 88),Z1860,Z1860⟩,⟨Z2787,(R Z7515 u44 44),Z2787,Z2787⟩,Z4239⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4608,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1148,Z5593,Z1148,Z1148⟩,⟨Z2220,(R (R Z6979 u24 24) u88 88),Z2220,Z2220⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7691,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u72 Z329 72),Z4997,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1406,Z5853,Z1406,Z1406⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z7320 u24 24) u88 88),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3613,(R Z7828 u44 44),Z3613,Z3613⟩⟩,⟨⟨Z570,(R Z5270 u106 106),Z570,Z570⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z6464 u24 24) u88 88) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2613 113),(R Z7444 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3864⟩,⟨⟨Z936,Z5437,Z936,Z936⟩,⟨Z1936,(R Z6783 u80 80),Z1936,Z1936⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z7567 u24 24) u88 88),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,Z4324⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4924,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1198 u88 88),(R Z5632 u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2290 u106 106),(R (R (R Z7110 u24 24) u88 88) u104 104),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3341,Z7730,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z446 65),(R Z5036 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 Z1444 96),Z6024,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u113 Z2510 113),Z7350,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3674⟩,⟨⟨Z605,Z5299,Z605,Z605⟩,⟨(R Z1763 u106 106),(R Z6540 u104 104),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2670,(R (R Z7463 u80 80) u104 104),Z2670,Z2670⟩,Z4058⟩,⟨⟨Z991,Z5475,Z991,Z991⟩,⟨(R Z1976 u104 104),(R (R (R Z6822 u24 24) u44 44) u88 88),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2888 u88 88),(R (R (R Z7635 u24 24) u88 88) u104 104),(R Z2888 u88 88),(R Z2888 u88 88)⟩,Z4387⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4492,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1038 u88 88),Z5522,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2044,(R Z6847 u64 64),Z2044,Z2044⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R (R Z7660 u24 24) u44 44) u88 88) u104 104),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z218,Z4957,Z218,Z218⟩,⟨Z1335,(R Z5689 u106 106),Z1335,Z1335⟩,⟨(R u109 Z2323 109),(R (R Z7203 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3465,(R Z7758 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z530,Z5216,Z530,Z530⟩,⟨(R u93 Z1495 93),(R Z6236 u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2532 49),(R Z7397 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3737⟩,⟨⟨Z750,Z5373,Z750,Z750⟩,⟨Z1831,(R Z6644 u44 44),Z1831,Z1831⟩,⟨Z2750,(R (R Z7502 u24 24) u88 88),Z2750,Z2750⟩,Z4198⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4575,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1117 u24 24),(R Z5560 u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z2159 u44 44),(R Z6864 u44 44),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u60 Z3056 60),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u72 Z286 72),Z4981,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1376,(R Z5796 u106 106),Z1376,Z1376⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R (R Z7295 u24 24) u80 80) u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3559,(R (R Z7799 u44 44) u104 104),Z3559,Z3559⟩⟩,⟨⟨Z556,(R Z5240 u106 106),Z556,Z556⟩,⟨(R u93 Z1590 93),(R (R Z6356 u24 24) u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2579 49),(R (R (R (R Z7427 u24 24) u44 44) u80 80) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3800⟩,⟨⟨Z883,Z5408,Z883,Z883⟩,⟨(R Z1867 u104 104),(R Z6757 u44 44),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u63 Z2796 63),Z7525,(R u63 Z2796 63),(R u63 Z2796 63)⟩,Z4268⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4631 u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1172 u24 24),(R Z5610 u106 106),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2225,(R Z7030 u64 64),Z2225,Z2225⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7706 u104 104),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z352 u103 103),(R Z5014 u106 106),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1411,Z5988,Z1411,Z1411⟩,⟨Z2467,(R (R Z7334 u24 24) u88 88),Z2467,Z2467⟩,⟨Z3635,(R Z7847 u64 64),Z3635,Z3635⟩⟩,⟨⟨Z577,(R Z5278 u106 106),Z577,Z577⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6480 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2617 113),(R Z7448 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3874⟩,⟨⟨Z960,Z5445,Z960,Z960⟩,⟨Z1946,(R Z6788 u80 80),Z1946,Z1946⟩,⟨Z2841,(R (R Z7572 u24 24) u88 88),Z2841,Z2841⟩,(R Z4340 u103 103)⟩⟩,⟨⟨⟨Z141,(R Z4929 u103 103),Z141,Z141⟩,⟨Z1278,Z5643,Z1278,Z1278⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z7120 u104 104),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3357,Z7736,Z3357,Z3357⟩⟩,⟨⟨Z475,Z5047,Z475,Z475⟩,⟨(R u96 Z1451 96),(R (R Z6056 u24 24) u88 88),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u113 Z2514 113),Z7356,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3684⟩,⟨⟨(R Z612 u80 80),Z5323,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1788,Z6552,Z1788,Z1788⟩,⟨(R Z2678 u124 124),(R (R Z7468 u44 44) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z4068⟩,⟨⟨Z998,(R Z5482 u103 103),Z998,Z998⟩,⟨Z1984,(R (R Z6826 u24 24) u88 88),Z1984,Z1984⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7640 u24 24) u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩,Z4424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4497,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1044 29),Z5527,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2053 u8 8),Z6851,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R (R Z7664 u24 24) u88 88) u104 104),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4961,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1347,(R Z5753 u103 103),Z1347,Z1347⟩,⟨(R u45 Z2330 45),(R (R (R Z7230 u24 24) u88 88) u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3489,(R Z7771 u104 104),Z3489,Z3489⟩⟩,⟨⟨Z539,Z5223,Z539,Z539⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R (R Z6304 u24 24) u80 80) u88 88),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2552 113),(R Z7402 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3759⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z5378,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1846,Z6664,Z1846,Z1846⟩,⟨Z2773,(R (R Z7506 u24 24) u88 88),Z2773,Z2773⟩,Z4219⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4592 u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1121 u24 24),(R Z5568 u106 106),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2189,Z6872,Z2189,Z2189⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R (R Z7681 u24 24) u64 64) u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u78 Z290 78),Z4985,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1384,Z5807,Z1384,Z1384⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z7303 u80 80),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3566,(R Z7806 u104 104),Z3566,Z3566⟩⟩,⟨⟨Z560,Z5249,Z560,Z560⟩,⟨(R u96 (R (R (R Z1653 u80 80) u88 88) u94 94) 96),Z6428,(R u96 (R (R (R Z1653 u80 80) u88 88) u94 94) 96),(R u96 (R (R (R Z1653 u80 80) u88 88) u94 94) 96)⟩,⟨(R u49 Z2589 49),(R (R (R Z7431 u24 24) u80 80) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3827⟩,⟨⟨Z907,(R Z5424 u106 106),Z907,Z907⟩,⟨(R u109 Z1905 109),Z6769,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u63 Z2804 63),(R Z7546 u44 44),(R u63 Z2804 63),(R u63 Z2804 63)⟩,(R Z4288 u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4652 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1190,(R Z5618 u106 106),Z1190,Z1190⟩,⟨Z2239,(R (R Z7074 u80 80) u104 104),Z2239,Z2239⟩,⟨(R u96 Z3310 96),(R Z7710 u104 104),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R Z5022 u106 106),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨(R u60 Z1417 60),Z5996,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7340 u24 24) u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3644⟩,⟨⟨(R Z589 u44 44),(R (R Z5285 u103 103) u106 106),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1730,Z6496,Z1730,Z1730⟩,⟨(R u60 Z2646 60),(R (R Z7452 u64 64) u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3878⟩,⟨⟨Z969,Z5449,Z969,Z969⟩,⟨Z1960,Z6801,Z1960,Z1960⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7580 u104 104),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,Z4351⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4933,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u93 Z1293 93),Z5667,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2302 45),(R Z7149 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3385,(R (R Z7741 u44 44) u104 104),Z3385,Z3385⟩⟩,⟨⟨Z488,Z5199,Z488,Z488⟩,⟨(R u29 Z1468 29),Z6092,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2518 113),Z7365,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3692⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5335,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1813 u103 103),(R Z6572 u104 104),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2708 113),(R (R (R Z7473 u44 44) u64 64) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4087⟩,⟨⟨Z1005,(R Z5489 u106 106),Z1005,Z1005⟩,⟨Z1998,Z6830,Z1998,Z1998⟩,⟨(R u113 Z2933 113),(R (R (R Z7644 u24 24) u88 88) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4442 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4452,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1025,Z5511,Z1025,Z1025⟩,⟨Z2032,Z6839,Z2032,Z2032⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R (R Z7651 u24 24) u64 64) u88 88),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨(R u72 Z178 72),Z4946,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1316,Z5675,Z1316,Z1316⟩,⟨(R u109 Z2313 109),Z7183,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3432,(R (R Z7747 u64 64) u104 104),Z3432,Z3432⟩⟩,⟨⟨(R Z509 u106 106),Z5204,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u29 Z1475 29),Z6184,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2524 49),(R Z7380 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3713⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u94 94),(R Z5345 u106 106),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u94 94),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u94 94)⟩,⟨Z1819,(R Z6612 u104 104),Z1819,Z1819⟩,⟨Z2734,(R Z7483 u80 80),Z2734,Z2734⟩,(R Z4096 u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4558 u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1082 93),Z5546,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2121 109),(R Z6857 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R (R Z7669 u24 24) u44 44) u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z270 u8 8),Z4970,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1355 u94 94),(R Z5764 u103 103),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7241 u44 44),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3503,(R Z7780 u44 44),Z3503,Z3503⟩⟩,⟨⟨Z545,Z5229,Z545,Z545⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z6320 u80 80) u104 104),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2557 113),(R Z7409 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3767⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5391 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1854,Z6696,Z1854,Z1854⟩,⟨(R Z2784 u126 126),(R (R (R Z7511 u24 24) u64 64) u88 88),(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z4231⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4603,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z5590 u103 103),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R Z2212 u44 44),(R (R Z6947 u24 24) u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z320,(R Z4994 u103 103),Z320,Z320⟩,⟨Z1394,(R Z5828 u103 103),Z1394,Z1394⟩,⟨(R u109 Z2421 109),Z7315,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3589,(R Z7820 u44 44),Z3589,Z3589⟩⟩,⟨⟨Z565,Z5254,Z565,Z565⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6452 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2604 113),(R (R Z7437 u44 44) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3859⟩,⟨⟨Z932,Z5434,Z932,Z932⟩,⟨Z1927,Z6775,Z1927,Z1927⟩,⟨(R (R Z2834 u103 103) u127 127),Z7558,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4676,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1195 u88 88),(R Z5626 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2277,Z7086,Z2277,Z2277⟩,⟨Z3333,(R Z7716 u44 44),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z434 65),(R Z5030 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1433 60),Z6012,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u113 Z2507 113),(R Z7346 u44 44),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3656⟩,⟨⟨Z599,(R Z5293 u106 106),Z599,Z599⟩,⟨(R Z1760 u106 106),Z6533,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2664,(R (R Z7460 u64 64) u80 80),Z2664,Z2664⟩,Z3884⟩,⟨⟨Z986,Z5469,Z986,Z986⟩,⟨(R Z1973 u104 104),(R (R Z6819 u24 24) u88 88),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2868,(R Z7616 u44 44),Z2868,Z2868⟩,Z4381⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4487 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1035,Z5515,Z1035,Z1035⟩,⟨Z2038,Z6843,Z2038,Z2038⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7655 u24 24) u88 88),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u72 Z185 72),Z4953,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1329,(R Z5683 u103 103),Z1329,Z1329⟩,⟨(R u109 Z2318 109),(R (R Z7195 u44 44) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3462,(R Z7752 u44 44),Z3462,Z3462⟩⟩,⟨⟨Z518,Z5213,Z518,Z518⟩,⟨(R u93 Z1490 93),Z6216,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2528 49),Z7393,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3722⟩,⟨⟨Z746,Z5357,Z746,Z746⟩,⟨Z1825,(R (R Z6628 u64 64) u104 104),Z1825,Z1825⟩,⟨(R u62 Z2745 62),(R (R Z7489 u24 24) u88 88),(R u62 Z2745 62),(R u62 Z2745 62)⟩,Z4190⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4568,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1101,Z5553,Z1101,Z1101⟩,⟨Z2156,(R Z6861 u104 104),Z2156,Z2156⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7673 u24 24) u88 88),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u78 Z282 78),Z4974,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1360,(R Z5790 u103 103),Z1360,Z1360⟩,⟨Z2382,(R Z7267 u104 104),Z2382,Z2382⟩,⟨Z3531,Z7794,Z3531,Z3531⟩⟩,⟨⟨Z551,Z5237,Z551,Z551⟩,⟨(R u96 (R u93 Z1580 93) 96),(R Z6336 u80 80),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u49 Z2576 49),(R (R (R Z7424 u24 24) u80 80) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3793⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5399 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1864,Z6754,Z1864,Z1864⟩,⟨(R u63 Z2789 63),Z7519,(R u63 Z2789 63),(R u63 Z2789 63)⟩,Z4254⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4623 u103 103) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1161,Z5594,Z1161,Z1161⟩,⟨Z2222,(R (R (R Z6981 u24 24) u64 64) u88 88),Z2222,Z2222⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7694,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u72 Z331 72),Z4998,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1408,Z5942,Z1408,Z1408⟩,⟨(R (R Z2458 u44 44) u64 64),Z7328,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3620,(R Z7830 u44 44),Z3620,Z3620⟩⟩,⟨⟨Z571,Z5272,Z571,Z571⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z6468 u24 24) u44 44) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2614 113),(R (R Z7445 u80 80) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3866⟩,⟨⟨Z941,Z5438,Z941,Z941⟩,⟨Z1937,(R (R Z6785 u80 80) u104 104),Z1937,Z1937⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z7568 u24 24) u88 88),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,Z4335⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4925,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1199 u88 88),(R Z5633 u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z7113 u24 24) u88 88),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3351,(R Z7733 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z447 65),(R Z5038 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1445 96),Z6036,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u113 Z2511 113),Z7351,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3675⟩,⟨⟨Z606,Z5303,Z606,Z606⟩,⟨Z1765,(R Z6541 u44 44),Z1765,Z1765⟩,⟨Z2673,(R (R Z7464 u80 80) u104 104),Z2673,Z2673⟩,Z4063⟩,⟨⟨Z992,Z5476,Z992,Z992⟩,⟨Z1978,(R (R Z6823 u24 24) u88 88),Z1978,Z1978⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R (R Z7636 u24 24) u44 44) u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩,(R Z4395 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4493,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1040 u88 88),Z5523,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2047,(R Z6848 u104 104),Z2047,Z2047⟩,⟨Z2999,(R (R (R Z7661 u24 24) u88 88) u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z221 65),(R Z4958 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1336,Z5693,Z1336,Z1336⟩,⟨(R u109 Z2325 109),Z7206,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3471,(R Z7762 u64 64),Z3471,Z3471⟩⟩,⟨⟨Z531,Z5217,Z531,Z531⟩,⟨(R u93 Z1497 93),(R (R Z6248 u24 24) u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2549 113),(R (R (R Z7399 u24 24) u80 80) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3739⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z5374 u103 103),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1834,(R Z6648 u44 44),Z1834,Z1834⟩,⟨(R u62 Z2752 62),(R (R Z7503 u24 24) u88 88),(R u62 Z2752 62),(R u62 Z2752 62)⟩,Z4203⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4576,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1118 u24 24),(R Z5561 u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z2160 u44 44),(R Z6865 u44 44),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u60 Z3061 60),(R (R Z7678 u24 24) u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z4982,(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1380,(R Z5797 u106 106),Z1380,Z1380⟩,⟨(R u45 Z2386 45),(R Z7298 u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3561,(R (R Z7800 u44 44) u104 104),Z3561,Z3561⟩⟩,⟨⟨Z557,Z5242,Z557,Z557⟩,⟨(R u93 Z1591 93),Z6388,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2586 49),(R (R (R Z7428 u24 24) u80 80) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3820⟩,⟨⟨Z894,Z5418,Z894,Z894⟩,⟨(R Z1869 u104 104),Z6759,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2797,(R Z7532 u44 44),Z2797,Z2797⟩,Z4277⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4632 u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1174,Z5612,Z1174,Z1174⟩,⟨Z2236,(R Z7060 u104 104),Z2236,Z2236⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7707 u104 104),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u72 Z380 72),Z5016,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1412,Z5989,Z1412,Z1412⟩,⟨Z2473,(R (R (R Z7335 u24 24) u88 88) u104 104),Z2473,Z2473⟩,⟨Z3639,Z7849,Z3639,Z3639⟩⟩,⟨⟨Z579,Z5279,Z579,Z579⟩,⟨Z1712,(R (R Z6484 u24 24) u88 88),Z1712,Z1712⟩,⟨Z2626,(R Z7449 u80 80),Z2626,Z2626⟩,Z3875⟩,⟨⟨Z962,(R Z5446 u103 103),Z962,Z962⟩,⟨Z1948,(R Z6789 u80 80),Z1948,Z1948⟩,⟨Z2843,(R (R Z7575 u24 24) u88 88),Z2843,Z2843⟩,(R Z4344 u106 106)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4930 u106 106),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u93 Z1281 93),Z5663,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2297 45),(R Z7127 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3359,Z7738,Z3359,Z3359⟩⟩,⟨⟨Z479,Z5195,Z479,Z479⟩,⟨Z1453,Z6060,Z1453,Z1453⟩,⟨(R u113 Z2515 113),Z7357,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3689⟩,⟨⟨(R Z613 u80 80),Z5330,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1789,Z6556,Z1789,Z1789⟩,⟨(R Z2679 u124 124),(R (R Z7470 u44 44) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z4072⟩,⟨⟨Z999,(R Z5483 u103 103),Z999,Z999⟩,⟨Z1987,(R (R Z6827 u24 24) u88 88),Z1987,Z1987⟩,⟨(R u49 Z2895 49),(R (R Z7641 u24 24) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4498,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1050 29),Z5528,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z2055 u8 8),Z6853,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R (R Z7665 u24 24) u88 88) u104 104),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4962,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1348,(R Z5754 u106 106),Z1348,Z1348⟩,⟨(R u45 Z2331 45),(R (R Z7232 u24 24) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3493,(R Z7773 u104 104),Z3493,Z3493⟩⟩,⟨⟨Z541,Z5225,Z541,Z541⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z6309 u80 80),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2553 113),(R (R Z7404 u44 44) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3760⟩,⟨⟨Z784,(R Z5382 u103 103),Z784,Z784⟩,⟨Z1847,Z6668,Z1847,Z1847⟩,⟨Z2776,(R (R Z7507 u24 24) u88 88),Z2776,Z2776⟩,Z4220⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4595 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1128,Z5573,Z1128,Z1128⟩,⟨Z2203,Z6875,Z2203,Z2203⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z7683 u24 24) u88 88),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u78 Z291 78),Z4986,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1385,(R (R Z5817 u103 103) u106 106),Z1385,Z1385⟩,⟨(R u45 Z2397 45),(R (R Z7306 u64 64) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3570,(R (R Z7807 u64 64) u104 104),Z3570,Z3570⟩⟩,⟨⟨Z561,(R Z5250 u103 103),Z561,Z561⟩,⟨(R u96 (R (R Z1654 u88 88) u94 94) 96),Z6432,(R u96 (R (R Z1654 u88 88) u94 94) 96),(R u96 (R (R Z1654 u88 88) u94 94) 96)⟩,⟨(R u49 Z2590 49),(R (R (R Z7432 u24 24) u80 80) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3829⟩,⟨⟨Z920,Z5425,Z920,Z920⟩,⟨(R u109 Z1906 109),Z6770,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u63 Z2807 63),(R Z7549 u44 44),(R u63 Z2807 63),(R u63 Z2807 63)⟩,Z4292⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4655 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1191,Z5619,Z1191,Z1191⟩,⟨Z2240,(R Z7079 u80 80),Z2240,Z2240⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R Z7711 u64 64) u104 104),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),Z5023,(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨(R u60 Z1422 60),(R Z6000 u104 104),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z7341 u24 24) u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3645⟩,⟨⟨(R Z590 u44 44),(R Z5286 u103 103),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1735,(R Z6504 u104 104),Z1735,Z1735⟩,⟨(R u60 Z2648 60),(R (R Z7453 u80 80) u104 104),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3880⟩,⟨⟨Z980,Z5450,Z980,Z980⟩,⟨Z1968,Z6803,Z1968,Z1968⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7605 u44 44) u104 104),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z4352⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4938,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u93 Z1299 93),Z5668,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2303 45),(R Z7155 u44 44),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3413,(R Z7742 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z491 78),(R Z5200 u103 103),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u29 Z1469 29),Z6096,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2519 113),(R Z7371 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3707⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5336,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1814 u103 103),(R Z6573 u44 44),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2713 113),(R Z7476 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4088⟩,⟨⟨Z1009,(R Z5490 u106 106),Z1009,Z1009⟩,⟨Z1999,(R Z6831 u104 104),Z1999,Z1999⟩,⟨Z2942,(R (R (R Z7645 u24 24) u44 44) u88 88),Z2942,Z2942⟩,(R Z4444 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4479,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1029,Z5512,Z1029,Z1029⟩,⟨Z2033,(R Z6840 u104 104),Z2033,Z2033⟩,⟨(R u60 Z2962 60),(R (R (R Z7652 u24 24) u88 88) u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u72 Z179 72),Z4947,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1322,Z5676,Z1322,Z1322⟩,⟨(R u109 Z2314 109),Z7184,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3433,(R Z7748 u44 44),Z3433,Z3433⟩⟩,⟨⟨Z512,Z5209,Z512,Z512⟩,⟨(R u29 Z1477 29),(R (R Z6188 u24 24) u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2525 49),(R Z7381 u44 44),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3716⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u94 94),Z5347,(R (R u78 (R Z722 u77 77) 78) u94 94),(R (R u78 (R Z722 u77 77) 78) u94 94)⟩,⟨Z1821,(R Z6616 u104 104),Z1821,Z1821⟩,⟨(R u62 Z2736 62),(R (R Z7485 u64 64) u80 80),(R u62 Z2736 62),(R u62 Z2736 62)⟩,Z4100⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4560 u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1083 93),Z5547,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2122 109),(R Z6858 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R (R Z7670 u24 24) u44 44) u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),(R Z4971 u103 103),(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨(R Z1356 u94 94),(R Z5769 u106 106),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u109 Z2357 109),Z7248,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3505,Z7782,Z3505,Z3505⟩⟩,⟨⟨Z546,Z5230,Z546,Z546⟩,⟨(R u29 Z1567 29),(R (R Z6321 u44 44) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2558 113),(R (R Z7410 u64 64) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3771⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5392 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1858,Z6704,Z1858,Z1858⟩,⟨(R Z2785 u126 126),Z7512,(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z4235⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4604,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z5591 u106 106),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2217,(R (R Z6972 u24 24) u88 88),Z2217,Z2217⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7688,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z325 u8 8),(R Z4995 u106 106),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1395,(R Z5839 u106 106),Z1395,Z1395⟩,⟨Z2435,Z7316,Z2435,Z2435⟩,⟨Z3593,(R Z7821 u44 44),Z3593,Z3593⟩⟩,⟨⟨Z566,Z5268,Z566,Z566⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6456 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2605 113),(R Z7440 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3860⟩,⟨⟨Z933,(R Z5435 u103 103),Z933,Z933⟩,⟨Z1928,Z6776,Z1928,Z1928⟩,⟨(R Z2835 u127 127),(R Z7560 u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩,Z4320⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4922,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1196 u88 88),(R Z5627 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2286,Z7092,Z2286,Z2286⟩,⟨Z3335,(R Z7722 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z440 65),(R Z5031 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 Z1440 96),Z6016,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u113 Z2508 113),Z7348,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3671⟩,⟨⟨Z600,(R Z5294 u106 106),Z600,Z600⟩,⟨Z1761,Z6536,Z1761,Z1761⟩,⟨Z2666,(R (R (R Z7461 u44 44) u80 80) u104 104),Z2666,Z2666⟩,Z3885⟩,⟨⟨Z988,(R Z5473 u103 103),Z988,Z988⟩,⟨(R Z1974 u104 104),(R (R Z6820 u24 24) u88 88),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2871,Z7618,Z2871,Z2871⟩,Z4382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4488 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1036 u88 88),Z5516,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2041,Z6845,Z2041,Z2041⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z7656 u24 24) u88 88),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u72 Z186 72),Z4954,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1330,(R Z5687 u106 106),Z1330,Z1330⟩,⟨(R u109 Z2319 109),(R Z7197 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3463,Z7754,Z3463,Z3463⟩⟩,⟨⟨Z519,(R Z5214 u103 103),Z519,Z519⟩,⟨(R u93 Z1492 93),Z6220,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2530 49),(R Z7394 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3733⟩,⟨⟨Z747,Z5358,Z747,Z747⟩,⟨Z1828,(R Z6632 u44 44),Z1828,Z1828⟩,⟨(R u62 Z2748 62),Z7496,(R u62 Z2748 62),(R u62 Z2748 62)⟩,Z4195⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4572,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1102,Z5554,Z1102,Z1102⟩,⟨(R Z2157 u44 44),(R (R Z6862 u64 64) u104 104),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3051 u127 127),(R (R Z7674 u24 24) u88 88),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z4975,(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1368,(R Z5791 u103 103),Z1368,Z1368⟩,⟨(R u45 Z2383 45),(R Z7275 u44 44),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3540,(R (R Z7797 u44 44) u104 104),Z3540,Z3540⟩⟩,⟨⟨Z554,Z5238,Z554,Z554⟩,⟨(R u96 (R u93 Z1581 93) 96),(R Z6344 u80 80),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u49 Z2577 49),(R (R (R Z7425 u24 24) u80 80) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3794⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5403,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1865 u104 104),Z6755,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u63 Z2792 63),Z7522,(R u63 Z2792 63),(R u63 Z2792 63)⟩,Z4256⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4627 u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1167,Z5608,Z1167,Z1167⟩,⟨Z2223,(R Z7000 u64 64),Z2223,Z2223⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7697 u104 104),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u72 Z332 72),Z5012,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1409,Z5964,Z1409,Z1409⟩,⟨(R (R Z2460 u44 44) u64 64),(R (R Z7332 u24 24) u88 88),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3632,(R (R Z7831 u44 44) u64 64),Z3632,Z3632⟩⟩,⟨⟨Z573,Z5273,Z573,Z573⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6472 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2615 113),(R (R Z7446 u44 44) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3868⟩,⟨⟨Z958,Z5439,Z958,Z958⟩,⟨Z1940,(R (R Z6786 u44 44) u80 80),Z1940,Z1940⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R (R Z7570 u24 24) u88 88) u104 104),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,Z4336⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4927,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1254,(R Z5634 u106 106),Z1254,Z1254⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z7115 u24 24) u88 88),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3352,(R Z7734 u44 44),Z3352,Z3352⟩⟩,⟨⟨(R Z455 u77 77),Z5042,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1447,(R Z6044 u80 80),Z1447,Z1447⟩,⟨(R u113 Z2512 113),Z7353,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3677⟩,⟨⟨Z607,Z5317,Z607,Z607⟩,⟨Z1770,(R Z6544 u44 44),Z1770,Z1770⟩,⟨(R Z2675 u124 124),(R (R Z7465 u80 80) u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z4064⟩,⟨⟨Z993,Z5477,Z993,Z993⟩,⟨Z1982,(R (R Z6824 u24 24) u88 88),Z1982,Z1982⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7637 u24 24) u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩,Z4403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4494,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1041 u88 88),(R Z5524 u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2051,(R Z6849 u44 44),Z2051,Z2051⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R (R Z7662 u24 24) u88 88) u104 104),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4959 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1337,Z5694,Z1337,Z1337⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R Z7228 u24 24) u88 88),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3472,(R (R Z7769 u44 44) u104 104),Z3472,Z3472⟩⟩,⟨⟨Z533,Z5218,Z533,Z533⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u94 94),Z6272,(R (R u93 (R Z1499 u77 77) 93) u94 94),(R (R u93 (R Z1499 u77 77) 93) u94 94)⟩,⟨(R u113 Z2550 113),(R Z7400 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3756⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z5375 u106 106),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1837,Z6656,Z1837,Z1837⟩,⟨(R u62 Z2754 62),(R (R (R Z7504 u24 24) u88 88) u104 104),(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z4206⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4589 u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1119 u24 24),(R Z5566 u106 106),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2161,Z6869,Z2161,Z2161⟩,⟨(R u60 Z3067 60),(R (R Z7679 u24 24) u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),(R Z4983 u103 103),(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1382,(R Z5798 u106 106),Z1382,Z1382⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7300 u44 44) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3563,(R (R Z7801 u44 44) u104 104),Z3563,Z3563⟩⟩,⟨⟨Z558,Z5243,Z558,Z558⟩,⟨(R u93 Z1593 93),(R (R Z6404 u24 24) u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2587 49),(R (R (R Z7429 u24 24) u80 80) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3823⟩,⟨⟨Z896,Z5421,Z896,Z896⟩,⟨(R Z1870 u104 104),Z6760,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u63 Z2801 63),Z7533,(R u63 Z2801 63),(R u63 Z2801 63)⟩,Z4280⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4636 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1186,Z5613,Z1186,Z1186⟩,⟨Z2237,(R (R (R Z7070 u24 24) u80 80) u88 88),Z2237,Z2237⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7708 u104 104),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z5017,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1413,Z5992,Z1413,Z1413⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z7338 u24 24) u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3641⟩,⟨⟨Z582,Z5280,Z582,Z582⟩,⟨Z1723,(R (R Z6488 u24 24) u88 88),Z1723,Z1723⟩,⟨Z2628,(R Z7450 u80 80),Z2628,Z2628⟩,Z3876⟩,⟨⟨Z967,(R Z5447 u106 106),Z967,Z967⟩,⟨Z1949,(R (R Z6792 u64 64) u80 80),Z1949,Z1949⟩,⟨Z2846,(R (R Z7576 u24 24) u88 88),Z2846,Z2846⟩,Z4348⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4931,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u93 Z1286 93),(R Z5664 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2298 45),(R Z7147 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3368,Z7739,Z3368,Z3368⟩⟩,⟨⟨Z483,Z5196,Z483,Z483⟩,⟨(R u96 Z1456 96),Z6080,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u113 Z2516 113),Z7360,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3690⟩,⟨⟨(R Z616 u80 80),Z5331,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1800,Z6560,Z1800,Z1800⟩,⟨(R Z2680 u124 124),(R (R Z7471 u44 44) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z4074⟩,⟨⟨Z1003,(R Z5484 u103 103),Z1003,Z1003⟩,⟨Z1989,(R (R (R Z6828 u24 24) u64 64) u88 88),Z1989,Z1989⟩,⟨(R u113 Z2921 113),(R (R (R Z7642 u24 24) u64 64) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4499,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1070 93),Z5542,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z2056 u8 8),Z6854,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u60 Z3009 60),(R (R (R (R Z7666 u24 24) u64 64) u88 88) u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z244 u77 77),Z4966,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1349,Z5756,Z1349,Z1349⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7233 u24 24) u88 88),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3495,(R (R Z7775 u64 64) u104 104),Z3495,Z3495⟩⟩,⟨⟨Z542,Z5226,Z542,Z542⟩,⟨Z1553,(R Z6312 u80 80),Z1553,Z1553⟩,⟨(R u113 Z2554 113),(R Z7405 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3762⟩,⟨⟨(R (R (R Z798 u8 8) u14 14) u32 32),(R Z5383 u106 106),(R (R (R Z798 u8 8) u14 14) u32 32),(R (R (R Z798 u8 8) u14 14) u32 32)⟩,⟨Z1848,Z6673,Z1848,Z1848⟩,⟨(R Z2781 u126 126),(R (R Z7508 u24 24) u88 88),(R Z2781 u126 126),(R Z2781 u126 126)⟩,(R Z4223 u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4596 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1131,Z5577,Z1131,Z1131⟩,⟨Z2209,Z6879,Z2209,Z2209⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R (R Z7684 u24 24) u64 64) u88 88),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u78 Z293 78),Z4987,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1388,(R (R Z5819 u103 103) u106 106),Z1388,Z1388⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7308 u24 24) u88 88),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3572,(R Z7809 u104 104),Z3572,Z3572⟩⟩,⟨⟨Z562,(R Z5251 u106 106),Z562,Z562⟩,⟨(R u96 (R (R Z1655 u80 80) u94 94) 96),Z6436,(R u96 (R (R Z1655 u80 80) u94 94) 96),(R u96 (R (R Z1655 u80 80) u94 94) 96)⟩,⟨(R u49 Z2591 49),(R (R (R (R Z7433 u24 24) u64 64) u80 80) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3830⟩,⟨⟨Z923,Z5426,Z923,Z923⟩,⟨(R Z1920 u103 103),(R Z6771 u104 104),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2810,(R (R Z7551 u44 44) u64 64),Z2810,Z2810⟩,Z4293⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4656 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1192,Z5620,Z1192,Z1192⟩,⟨Z2241,(R (R Z7081 u64 64) u80 80),Z2241,Z2241⟩,⟨Z3318,(R Z7712 u44 44),Z3318,Z3318⟩⟩,⟨⟨Z406,Z5024,Z406,Z406⟩,⟨(R u60 Z1423 60),(R Z6001 u44 44),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u49 Z2490 49),(R (R (R Z7342 u24 24) u64 64) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3649⟩,⟨⟨(R Z591 u44 44),(R Z5287 u103 103),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1736,Z6516,Z1736,Z1736⟩,⟨Z2651,(R (R Z7454 u44 44) u80 80),Z2651,Z2651⟩,Z3881⟩,⟨⟨Z983,Z5464,Z983,Z983⟩,⟨Z1969,(R (R Z6806 u24 24) u88 88),Z1969,Z1969⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7607 u104 104),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z4355⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4942,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1304,(R Z5672 u103 103),Z1304,Z1304⟩,⟨(R u45 Z2305 45),Z7164,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3417,(R Z7743 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z496 78),(R Z5201 u106 106),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u29 Z1470 29),(R Z6100 u64 64),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2521 113),(R Z7372 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3708⟩,⟨⟨(R (R (R u78 (R Z718 u77 77) 78) u80 80) u94 94),Z5342,(R (R (R u78 (R Z718 u77 77) 78) u80 80) u94 94),(R (R (R u78 (R Z718 u77 77) 78) u80 80) u94 94)⟩,⟨Z1815,(R Z6576 u44 44),Z1815,Z1815⟩,⟨(R u113 Z2714 113),(R Z7479 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4091 u103 103)⟩,⟨⟨Z1017,Z5495,Z1017,Z1017⟩,⟨Z2001,(R Z6832 u44 44),Z2001,Z2001⟩,⟨Z2946,(R (R Z7646 u24 24) u88 88),Z2946,Z2946⟩,Z4448⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4480,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1030,(R Z5513 u103 103),Z1030,Z1030⟩,⟨Z2035,(R Z6841 u44 44),Z2035,Z2035⟩,⟨(R u62 Z2965 62),(R (R (R Z7653 u24 24) u44 44) u88 88),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u72 Z180 72),Z4948,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1323,(R Z5681 u103 103),Z1323,Z1323⟩,⟨(R u109 Z2315 109),(R (R (R Z7190 u24 24) u80 80) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3434,(R Z7749 u44 44),Z3434,Z3434⟩⟩,⟨⟨Z513,Z5210,Z513,Z513⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z6204 u104 104),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2526 49),Z7383,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3718⟩,⟨⟨Z724,Z5353,Z724,Z724⟩,⟨Z1822,(R Z6620 u104 104),Z1822,Z1822⟩,⟨Z2738,(R (R Z7487 u64 64) u80 80),Z2738,Z2738⟩,Z4103⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4563 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1091,(R Z5551 u103 103),Z1091,Z1091⟩,⟨(R Z2133 u106 106),(R Z6859 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R (R Z7671 u24 24) u44 44) u88 88),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4972 u106 106),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1358 u94 94),(R Z5770 u106 106),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7249 u104 104),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3506,(R Z7786 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z547,Z5231,Z547,Z547⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6328 u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2574,(R (R (R Z7411 u24 24) u80 80) u88 88),Z2574,Z2574⟩,Z3773⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5393 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1859,Z6726,Z1859,Z1859⟩,⟨(R Z2786 u126 126),Z7513,(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z4236⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4607,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1147 u88 88) u94 94),Z5592,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2219,(R (R Z6977 u24 24) u88 88),Z2219,Z2219⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7689 u104 104),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u72 Z328 72),Z4996,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1396,(R Z5843 u106 106),Z1396,Z1396⟩,⟨Z2444,Z7317,Z2444,Z2444⟩,⟨Z3596,(R (R Z7826 u44 44) u64 64),Z3596,Z3596⟩⟩,⟨⟨Z567,(R Z5269 u103 103),Z567,Z567⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6460 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2612 113),(R Z7441 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3861⟩,⟨⟨Z934,(R Z5436 u106 106),Z934,Z934⟩,⟨Z1930,(R (R (R Z6781 u24 24) u80 80) u88 88),Z1930,Z1930⟩,⟨(R Z2836 u103 103),Z7561,(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4923,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1197 u88 88),(R Z5628 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z7109 u24 24) u88 88),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3339,Z7724,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z441 65),(R Z5032 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1441,Z6020,Z1441,Z1441⟩,⟨(R u113 Z2509 113),Z7349,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3672⟩,⟨⟨Z601,Z5298,Z601,Z601⟩,⟨(R Z1762 u106 106),(R Z6537 u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2667,(R (R Z7462 u80 80) u104 104),Z2667,Z2667⟩,Z3886⟩,⟨⟨Z989,(R Z5474 u106 106),Z989,Z989⟩,⟨Z1975,(R (R (R Z6821 u24 24) u88 88) u104 104),Z1975,Z1975⟩,⟨Z2877,(R (R Z7633 u24 24) u88 88),Z2877,Z2877⟩,Z4383⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4490,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1037 u88 88),Z5517,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2042,Z6846,Z2042,Z2042⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R (R Z7659 u24 24) u64 64) u88 88),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z191,Z4956,Z191,Z191⟩,⟨Z1333,(R Z5688 u106 106),Z1333,Z1333⟩,⟨(R u109 Z2320 109),(R Z7198 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3464,Z7757,Z3464,Z3464⟩⟩,⟨⟨Z522,(R Z5215 u106 106),Z522,Z522⟩,⟨(R u93 Z1493 93),Z6224,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2531 49),Z7395,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3735⟩,⟨⟨Z748,Z5359,Z748,Z748⟩,⟨Z1830,(R Z6636 u44 44),Z1830,Z1830⟩,⟨(R u62 Z2749 62),(R (R Z7501 u24 24) u88 88),(R u62 Z2749 62),(R u62 Z2749 62)⟩,Z4196⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4574,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,(R (R Z5559 u103 103) u106 106),Z1114,Z1114⟩,⟨(R Z2158 u44 44),(R Z6863 u44 44),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u60 Z3054 60),(R (R Z7675 u24 24) u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u72 Z285 72),Z4979,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1369,(R Z5792 u103 103),Z1369,Z1369⟩,⟨(R u45 Z2384 45),Z7284,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3542,(R (R Z7798 u44 44) u104 104),Z3542,Z3542⟩⟩,⟨⟨Z555,(R Z5239 u103 103),Z555,Z555⟩,⟨(R u96 (R u93 Z1582 93) 96),(R (R Z6348 u64 64) u80 80),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u49 Z2578 49),(R (R (R (R Z7426 u24 24) u80 80) u88 88) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3799⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5404,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1866 u104 104),(R Z6756 u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u63 Z2795 63),(R Z7524 u44 44),(R u63 Z2795 63),(R u63 Z2795 63)⟩,Z4266⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4628 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1170 u24 24),(R Z5609 u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2224,(R Z7019 u44 44),Z2224,Z2224⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7705 u44 44) u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u72 Z334 72),(R Z5013 u103 103),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1410,(R (R Z5984 u24 24) u88 88),Z1410,Z1410⟩,⟨(R (R Z2461 u44 44) u64 64),(R (R Z7333 u24 24) u88 88),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨Z3633,(R Z7845 u64 64),Z3633,Z3633⟩⟩,⟨⟨Z576,(R Z5277 u103 103),Z576,Z576⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6476 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2616 113),(R Z7447 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3873⟩,⟨⟨Z959,Z5444,Z959,Z959⟩,⟨Z1943,(R Z6787 u80 80),Z1943,Z1943⟩,⟨Z2840,(R (R (R Z7571 u24 24) u44 44) u88 88),Z2840,Z2840⟩,(R Z4339 u103 103)⟩⟩,⟨⟨⟨Z139,Z4928,Z139,Z139⟩,⟨(R u29 Z1255 29),Z5639,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2293 u124 124),(R (R (R Z7117 u24 24) u64 64) u88 88),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3353,Z7735,Z3353,Z3353⟩⟩,⟨⟨Z459,Z5043,Z459,Z459⟩,⟨(R u96 Z1450 96),Z6052,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u113 Z2513 113),(R Z7354 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3680⟩,⟨⟨Z611,Z5318,Z611,Z611⟩,⟨Z1786,Z6548,Z1786,Z1786⟩,⟨(R Z2676 u124 124),(R (R (R Z7467 u64 64) u80 80) u104 104),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z4066⟩,⟨⟨Z997,(R (R Z5481 u103 103) u106 106),Z997,Z997⟩,⟨Z1983,(R (R Z6825 u24 24) u88 88),Z1983,Z1983⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z7638 u24 24) u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩,Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4496,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1042,Z5526,Z1042,Z1042⟩,⟨(R Z2052 u8 8),Z6850,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R (R Z7663 u24 24) u88 88) u104 104),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4960,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1341,Z5698,Z1341,Z1341⟩,⟨Z2329,(R (R Z7229 u24 24) u88 88),Z2329,Z2329⟩,⟨Z3488,(R Z7770 u104 104),Z3488,Z3488⟩⟩,⟨⟨Z536,Z5222,Z536,Z536⟩,⟨(R u29 Z1505 29),(R Z6300 u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2551 113),(R Z7401 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3758⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5377,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R Z1839 u44 44),Z6660,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2764,(R (R (R Z7505 u24 24) u44 44) u88 88),Z2764,Z2764⟩,Z4216⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4591 u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1120,(R Z5567 u106 106),Z1120,Z1120⟩,⟨(R Z2162 u44 44),Z6871,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z7680 u24 24) u88 88),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4984 u106 106),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1383,Z5803,Z1383,Z1383⟩,⟨(R u45 Z2395 45),(R Z7302 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3564,(R Z7803 u104 104),Z3564,Z3564⟩⟩,⟨⟨Z559,Z5248,Z559,Z559⟩,⟨(R u96 Z1639 96),(R Z6424 u44 44),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u49 Z2588 49),(R (R (R Z7430 u24 24) u80 80) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3826⟩,⟨⟨Z906,(R Z5423 u103 103),Z906,Z906⟩,⟨(R u45 Z1873 45),(R (R Z6767 u24 24) u88 88),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u63 Z2802 63),Z7536,(R u63 Z2802 63),(R u63 Z2802 63)⟩,(R Z4286 u106 106)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4651 u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1187,(R Z5617 u103 103),Z1187,Z1187⟩,⟨Z2238,(R Z7073 u80 80),Z2238,Z2238⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7709 u104 104),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R Z5021 u103 103),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨Z1416,Z5993,Z1416,Z1416⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7339 u24 24) u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3642⟩,⟨⟨(R Z588 u44 44),Z5281,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1729,(R (R (R Z6492 u24 24) u64 64) u88 88),Z1729,Z1729⟩,⟨(R u60 Z2645 60),(R Z7451 u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3877⟩,⟨⟨Z968,Z5448,Z968,Z968⟩,⟨Z1957,(R (R Z6794 u24 24) u88 88),Z1957,Z1957⟩,⟨Z2852,(R (R (R Z7577 u24 24) u64 64) u88 88),Z2852,Z2852⟩,Z4350⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4932,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u93 Z1292 93),Z5666,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2301 45),(R Z7148 u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3373,(R Z7740 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z486 78),Z5198,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1463 u124 124),Z6084,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u113 Z2517 113),(R Z7362 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3691⟩,⟨⟨(R Z617 u80 80),(R Z5332 u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1812 u103 103),Z6564,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2682 49),(R (R Z7472 u44 44) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4076⟩,⟨⟨Z1004,(R Z5488 u106 106),Z1004,Z1004⟩,⟨Z1996,Z6829,Z1996,Z1996⟩,⟨(R u113 Z2927 113),(R (R Z7643 u24 24) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R Z4439 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4555,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1076 93),(R Z5543 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z2084 45),(R Z6855 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u63 Z3012 63),(R (R (R Z7667 u24 24) u44 44) u88 88),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z247,Z4967,Z247,Z247⟩,⟨Z1353,Z5757,Z1353,Z1353⟩,⟨(R u45 Z2334 45),(R (R Z7234 u24 24) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3498,(R Z7776 u44 44),Z3498,Z3498⟩⟩,⟨⟨Z543,(R Z5227 u103 103),Z543,Z543⟩,⟨(R u29 Z1564 29),(R Z6313 u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2555 113),(R Z7407 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3763⟩,⟨⟨(R (R Z802 u8 8) u32 32),Z5385,(R (R Z802 u8 8) u32 32),(R (R Z802 u8 8) u32 32)⟩,⟨Z1852,Z6680,Z1852,Z1852⟩,⟨(R Z2782 u126 126),(R (R Z7509 u24 24) u88 88),(R Z2782 u126 126),(R Z2782 u126 126)⟩,(R Z4224 u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4599,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1140,Z5588,Z1140,Z1140⟩,⟨(R Z2210 u44 44),(R Z6882 u64 64),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z7685 u24 24) u88 88),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z300,Z4992,Z300,Z300⟩,⟨Z1391,(R Z5823 u103 103),Z1391,Z1391⟩,⟨(R u109 Z2409 109),Z7310,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3575,(R (R Z7811 u64 64) u104 104),Z3575,Z3575⟩⟩,⟨⟨Z563,Z5252,Z563,Z563⟩,⟨(R u96 (R (R (R Z1656 u80 80) u88 88) u94 94) 96),Z6440,(R u96 (R (R (R Z1656 u80 80) u88 88) u94 94) 96),(R u96 (R (R (R Z1656 u80 80) u88 88) u94 94) 96)⟩,⟨(R u113 Z2602 113),(R Z7435 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3854⟩,⟨⟨Z924,Z5431,Z924,Z924⟩,⟨Z1924,Z6773,Z1924,Z1924⟩,⟨Z2817,Z7552,Z2817,Z2817⟩,Z4296⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4659 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1193,Z5621,Z1193,Z1193⟩,⟨Z2273,(R (R Z7083 u24 24) u88 88),Z2273,Z2273⟩,⟨Z3325,(R Z7714 u44 44),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z408 1),Z5025,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1428 60),(R Z6004 u44 44),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u49 Z2505 49),Z7343,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3651⟩,⟨⟨Z593,(R Z5288 u103 103),Z593,Z593⟩,⟨Z1737,Z6520,Z1737,Z1737⟩,⟨Z2660,(R Z7457 u80 80),Z2660,Z2660⟩,Z3882⟩,⟨⟨Z984,(R Z5466 u106 106),Z984,Z984⟩,⟨(R Z1971 u104 104),Z6813,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7609 u104 104),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z4356⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4943,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1307,(R Z5673 u106 106),Z1307,Z1307⟩,⟨(R u45 Z2306 45),(R (R Z7176 u24 24) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3424,(R Z7745 u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z497 78),Z5202,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u29 Z1471 29),(R (R Z6124 u24 24) u88 88),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2522,(R Z7375 u104 104),Z2522,Z2522⟩,Z3710⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z5343,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R Z1817 u103 103),(R (R Z6604 u44 44) u104 104),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2719 113),(R Z7480 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4092 u103 103)⟩,⟨⟨Z1023,Z5499,Z1023,Z1023⟩,⟨Z2003,Z6833,Z2003,Z2003⟩,⟨(R u62 Z2953 62),(R (R Z7647 u24 24) u88 88),(R u62 Z2953 62),(R u62 Z2953 62)⟩,Z4449⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24434 ok24434)
