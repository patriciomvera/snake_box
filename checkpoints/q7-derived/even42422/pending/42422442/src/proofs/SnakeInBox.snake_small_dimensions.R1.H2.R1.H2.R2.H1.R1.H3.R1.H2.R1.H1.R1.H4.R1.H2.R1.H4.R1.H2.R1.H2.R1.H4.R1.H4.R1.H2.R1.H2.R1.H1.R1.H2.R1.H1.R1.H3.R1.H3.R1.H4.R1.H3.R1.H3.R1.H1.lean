import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s33043 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11275534371) (lf 57349) (lf 57349)) (node (lf 127005338443943) (lf 105564391473216) (lf 127005338443943) (lf 127005338443943)) (node (lf 57730333810761) (lf 1130534359360454692) (lf 57730333810761) (lf 57730333810761)) (node (lf 110016382146554406048989228) (lf 1108004263508508704) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 145140366778374) (lf 819754099167117364) (lf 145140366778374) (lf 145140366778374)) (node (lf 1071952929991475342) (lf 7084360467899201519662) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12396716465226540220488) (lf 7969624018563054534664) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7986815033) (lf 7674728331454972461094) (lf 7986815033) (lf 7986815033))) (node (node (lf 13959807116) (lf 1008900884732313644) (lf 13959807116) (lf 13959807116)) (node (lf 135802505322663) (lf 963870383332311094) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765570287955020955674) (lf 1153011673955860492) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3260687) (lf 8781695128555888640080) (lf 3260687) (lf 3260687))) (node (node (lf 119307280507029) (lf 6641602572536254922782) (lf 119307280507029) (lf 119307280507029)) (node (lf 4228309039) (lf 1130538755527983112) (lf 4228309039) (lf 4228309039)) (node (lf 7047258181) (lf 6789140490831622602772) (lf 7047258181) (lf 7047258181)) (lf 3375437))) (node (node (node (lf 1335435) (lf 13087473742) (lf 1335435) (lf 1335435)) (node (lf 128104447385737) (lf 123156577517664) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044949476249731208) (lf 1130531062167699512) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 131407344877742) (lf 7969741127546529169444) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1138699) (lf 1008913531800387648) (lf 1138699) (lf 1138699)) (node (lf 12282388627) (lf 864786793483468846) (lf 12282388627) (lf 12282388627)) (node (lf 14161584277) (lf 8781388844198808289288) (lf 14161584277) (lf 14161584277)) (node (lf 1711436585662906428) (lf 1153055656166457382) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 1243022085866012676) (lf 918833290231250996) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 101717107974297) (lf 1008911876090347584) (lf 101717107974297) (lf 101717107974297)) (node (lf 6376054863) (lf 1153049057351761932) (lf 6376054863) (lf 6376054863)) (node (lf 3244321) (lf 9076861052532334362712) (lf 3244321) (lf 3244321))) (node (node (lf 1212556) (lf 810734799580200990) (lf 1212556) (lf 1212556)) (node (lf 11806208975238779568160) (lf 1130485979371716622) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443547813) (lf 7674584207470803320854) (lf 16443547813) (lf 16443547813)) (lf 3375457))) (node (node (node (lf 10000343173) (lf 109964250382408) (lf 10000343173) (lf 10000343173)) (node (lf 3020251173) (lf 810742498443296812) (lf 3020251173) (lf 3020251173)) (node (lf 100344827939107644646129676) (lf 1130531063778312272) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1990771) (lf 8560172045895129923620) (lf 1990771) (lf 1990771))) (node (node (lf 13758472331) (lf 92369581178910) (lf 13758472331) (lf 13758472331)) (node (lf 103916265447589) (lf 7379562419573154644020) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215151126) (lf 9002893888271801679880) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249042624) (lf 1153051259327840312) (lf 17249042624) (lf 17249042624))) (node (node (lf 1237015) (lf 105563317452864) (lf 1237015) (lf 1237015)) (node (lf 11584834534455200006170) (lf 963880278936961096) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 12986944728738332016672) (lf 8707601871202370748430) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3211569)) (node (node (lf 53330676293663) (lf 963857187447881758) (lf 53330676293663) (lf 53330676293663)) (node (lf 11953940561512800755716) (lf 1130531059751780372) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16040911015) (lf 1153051257046138902) (lf 16040911015) (lf 16040911015)) (lf 3162479))) (node (node (node (lf 122887) (lf 1008913530458210348) (lf 122887) (lf 122887)) (node (lf 1062952877763674252) (lf 8265042159511796252716) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 61028331806735) (lf 1130538761970434152) (lf 61028331806735) (lf 61028331806735)) (node (lf 7986798679) (lf 9002983975657512042532) (lf 7986798679) (lf 7986798679))) (node (node (lf 9961448981879698046982) (lf 105564391800896) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 65424767508519) (lf 1135006070466281524) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101272279) (lf 8781713103371979554824) (lf 15101272279) (lf 15101272279)) (node (lf 3383707) (lf 1153040265016705092) (lf 3383707) (lf 3383707))) (node (node (lf 118209782161559) (lf 117657945423950) (lf 118209782161559) (lf 118209782161559)) (node (lf 8389107765) (lf 1135024762163953750) (lf 8389107765) (lf 8389107765)) (node (lf 1990885) (lf 8560226076996030562318) (lf 1990885) (lf 1990885)) (lf 3375425)) (node (node (lf 88255274414894044026257412) (lf 1008900885806055468) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5436416069) (lf 137999849668640) (lf 5436416069) (lf 5436416069)) (node (lf 7449976939) (lf 140749836845088) (lf 7449976939) (lf 7449976939)) (lf 3375485)))) (node (node (node (node (lf 90119) (lf 107213927677996) (lf 90119) (lf 90119)) (node (lf 8486322024707362447522) (lf 963880282695057480) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 119311039013061) (lf 1130511269750145062) (lf 119311039013061) (lf 119311039013061)) (node (lf 1067481769849749676) (lf 1108013059601661984) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13490004103) (lf 1008905283517022260) (lf 13490004103) (lf 13490004103)) (node (lf 7583686701) (lf 8264952088618760306734) (lf 7583686701) (lf 7583686701)) (node (lf 14027432137) (lf 7231790284410349322248) (lf 14027432137) (lf 14027432137)) (node (lf 7852466233) (lf 8781532975879558823974) (lf 7852466233) (lf 7852466233))) (node (node (lf 1543675923) (lf 819750799894036526) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 7527172407557188288576) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728715) (lf 1153022669072302092) (lf 1728715) (lf 1728715)) (node (lf 3277077) (lf 8781713142954398154832) (lf 3277077) (lf 3277077))) (node (node (lf 101715094446217) (lf 7527046288075924013086) (lf 101715094446217) (lf 101715094446217)) (node (lf 516143) (lf 1130493675819008012) (lf 516143) (lf 516143)) (node (lf 7315693605) (lf 8560172037099036901396) (lf 7315693605) (lf 7315693605)) (lf 3408207))) (node (node (node (lf 1089541) (lf 13087473776) (lf 1089541) (lf 1089541)) (node (lf 1044928033423917192) (lf 7084333445201925619756) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5302231115) (lf 1107986671322202139) (lf 5302231115) (lf 5302231115)) (node (lf 131407344877742) (lf 9002758795676143108132) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 11476770955) (lf 963880284506996808) (lf 11476770955) (lf 11476770955)) (node (lf 29140480991253) (lf 9298059828740921819182) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443449493) (lf 7674593206973476683784) (lf 16443449493) (lf 16443449493)) (node (lf 141304224719037) (lf 8560172056890246201400) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10268876947) (lf 98966247964724) (lf 10268876947) (lf 10268876947)) (node (lf 106115288703145) (lf 963875880890449984) (lf 106115288703145) (lf 106115288703145)) (node (lf 6375989279) (lf 8559955861018387841038) (lf 6375989279) (lf 6375989279)) (node (lf 3227941) (lf 1153051262549065832) (lf 3227941) (lf 3227941))) (node (node (lf 1302559) (lf 7527136360068471586846) (lf 1302559) (lf 1302559)) (node (lf 1153027620231151800) (lf 1130511268139532302) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986815079) (lf 8781388851895389683734) (lf 7986815079) (lf 7986815079)) (lf 3539297))) (node (node (node (lf 11074117765) (lf 13087604848) (lf 11074117765) (lf 11074117765)) (node (lf 7315234853) (lf 7896026213243641315372) (lf 7315234853) (lf 7315234853)) (node (lf 130305886871693) (lf 1130538760359821392) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577880243) (lf 9076680879959936892964) (lf 16577880243) (lf 16577880243))) (node (node (lf 13758472325) (lf 819742003801014302) (lf 13758472325) (lf 13758472325)) (node (lf 134702591025301) (lf 864790092018352180) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108007568621101266) (lf 8781587002582412951560) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 141304157438144) (lf 7969930296323065118788) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 10256777031044682629126) (lf 1135012669415194688) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 2056381) (lf 1008918473160114252) (lf 2056381) (lf 2056381)) (node (lf 141302345490641) (lf 1153011674090078222) (lf 141302345490641) (lf 141302345490641)) (lf 3391797)) (node (node (lf 158336117375009) (lf 963857189192777758) (lf 158336117375009) (lf 158336117375009)) (node (lf 13490495621) (lf 1130538756333289492) (lf 13490495621) (lf 13490495621)) (node (lf 7584161895) (lf 936838887815544864) (lf 7584161895) (lf 7584161895)) (lf 3342703))) (node (node (node (lf 9597689991) (lf 1135014320024813612) (lf 9597689991) (lf 9597689991)) (node (lf 3154436111) (lf 8265060173910305767468) (lf 3154436111) (lf 3154436111)) (node (lf 44535523156041) (lf 1108015258624950299) (lf 44535523156041) (lf 44535523156041)) (node (lf 7986667575) (lf 9003056033251550101540) (lf 7986667575) (lf 7986667575))) (node (node (lf 10671480971) (lf 117659019706454) (lf 10671480971) (lf 10671480971)) (node (lf 93696104730989123407855654) (lf 8265006136212335362102) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622509721) (lf 9076870015751124008968) (lf 123709622509721) (lf 123709622509721)) (node (lf 3260681) (lf 8781713136357328388164) (lf 3260681) (lf 3260681))) (node (node (lf 100615985488007) (lf 1008923974476496982) (lf 100615985488007) (lf 100615985488007)) (node (lf 1581245) (lf 1130485978969063432) (lf 1581245) (lf 1581245)) (node (lf 1990887) (lf 8781623034677966864398) (lf 1990887) (lf 1990887)) (lf 3547567)) (node (node (lf 6641602578041397330052) (lf 819750800967778350) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973352521) (lf 138004279394336) (lf 5973352521) (lf 5973352521)) (node (lf 15906726091) (lf 1062957271447273504) (lf 15906726091) (lf 15906726091)) (lf 3473789)))) (node (node (node (node (lf 1138821) (lf 107214464548916) (lf 1138821) (lf 1138821)) (node (lf 101716168335525) (lf 963882481718313036) (lf 101716168335525) (lf 101716168335525)) (node (lf 119310502109321) (lf 1130533259983028262) (lf 119310502109321) (lf 119310502109321)) (node (lf 1957999) (lf 140753326932000) (lf 1957999) (lf 1957999))) (node (node (lf 11342520453) (lf 963877534855512118) (lf 11342520453) (lf 11342520453)) (node (lf 1369155863667130412) (lf 819750794927980590) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 1728595) (lf 972852292208558088) (lf 1728595) (lf 1728595)) (node (lf 1693418338057388088) (lf 8781587019075087368230) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 14161191059) (lf 95667712802862) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 900825486107148352) (lf 1515577) (lf 1515577)) (node (lf 6510321741) (lf 9002893890470824935436) (lf 6510321741) (lf 6510321741)) (node (lf 3277079) (lf 9076870055333542608976) (lf 3277079) (lf 3277079))) (node (node (lf 828746454143238280) (lf 774706004842872862) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575583) (lf 1130517865075179532) (lf 12953575583) (lf 12953575583)) (node (lf 15906709733) (lf 9003056024455457079316) (lf 15906709733) (lf 15906709733)) (lf 3244369))) (node (node (node (lf 4630585349) (lf 900827138461597726) (lf 4630585349) (lf 4630585349)) (node (lf 3154485291) (lf 783720900679024684) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162629) (lf 1130522266879852612) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856913489) (lf 7969822192339821985828) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 909820592747806859) (lf 112161125695564) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 64324987297813) (lf 1008901980485697582) (lf 64324987297813) (lf 64324987297813)) (node (lf 134154915823764) (lf 7969822176946659196936) (lf 134154915823764) (lf 134154915823764)) (node (lf 1139548161054703804) (lf 1153029269094957112) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10268876933) (lf 918834389742878774) (lf 10268876933) (lf 10268876933)) (node (lf 864792845495992488) (lf 1135012667536048192) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 14967038111) (lf 1044913185855111182) (lf 14967038111) (lf 14967038111)) (node (lf 3162407) (lf 1153052362329145452) (lf 3162407) (lf 3162407))) (node (node (lf 86441664369572064459407374) (lf 9298023791147809767454) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140750441906360) (lf 1130533258372415502) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449927719) (lf 7969876227838769135638) (lf 7449927719) (lf 7449927719)) (lf 3342691))) (node (node (node (lf 13221798021) (lf 819749701120606252) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 7527136367765052981292) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 1130534362850115672) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980549861) (lf 8707800041680603316260) (lf 16980549861) (lf 16980549861))) (node (node (lf 11610988677) (lf 86871619780638) (lf 11610988677) (lf 11610988677)) (node (lf 6936804533563976614036) (lf 900818889037381684) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568621101206) (lf 8560262102494514708488) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3219847) (lf 9002947964452679057476) (lf 3219847) (lf 3219847))) (node (node (lf 87421443301523) (lf 1008916277895102536) (lf 87421443301523) (lf 87421443301523)) (node (lf 1466539) (lf 1008918474234003532) (lf 1466539) (lf 1466539)) (node (lf 140752589668560) (lf 7231952417295469838350) (lf 140752589668560) (lf 140752589668560)) (lf 3424567)) (node (node (lf 1368227) (lf 1134993975838375966) (lf 1368227) (lf 1368227)) (node (lf 6912860233) (lf 1130511268676403222) (lf 6912860233) (lf 6912860233)) (node (lf 128108474212521) (lf 1071946878649925664) (lf 128108474212521) (lf 128108474212521)) (lf 3482023))) (node (node (node (lf 11208351879) (lf 864786796906020910) (lf 11208351879) (lf 11208351879)) (node (lf 61026049777679) (lf 1008900880974069804) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843434569) (lf 1108016358136594459) (lf 62127843434569) (lf 62127843434569)) (node (lf 135805928128694) (lf 1153051257985663012) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 11745353871) (lf 783720903363379244) (lf 11745353871) (lf 11745353871)) (node (lf 101717107957927) (lf 900819986267308086) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564270233) (lf 1152999579327774732) (lf 14564270233) (lf 14564270233)) (node (lf 3178765) (lf 1153052359644790852) (lf 3178765) (lf 3178765))) (node (node (lf 6715326495144419672198) (lf 1135030261601239136) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16980091061) (lf 1130504670667014152) (lf 16980091061) (lf 16980091061)) (node (lf 1925315) (lf 1153051256509267982) (lf 1925315) (lf 1925315)) (lf 3293509)) (node (node (lf 8412526040113556504708) (lf 963869287578779700) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973286921) (lf 17181925408) (lf 5973286921) (lf 5973286921)) (node (lf 68727060930667) (lf 972891874627551264) (lf 68727060930667) (lf 68727060930667)) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 107215269855296) (lf 1204359) (lf 1204359)) (node (lf 128105521160359) (lf 117659019165774) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035209) (lf 140754334040102) (lf 128107132035209) (lf 128107132035209)) (node (lf 61030076637231) (lf 140753998102560) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 13490135177) (lf 1135007172595253302) (lf 13490135177) (lf 13490135177)) (node (lf 1466419) (lf 7379562416274619760686) (lf 1466419) (lf 1466419)) (node (lf 14564352197) (lf 7231862342004387381256) (lf 14564352197) (lf 14564352197)) (node (lf 2056427) (lf 9076861025044543668262) (lf 2056427) (lf 2056427))) (node (node (lf 1220629) (lf 1135002773810544686) (lf 1220629) (lf 1220629)) (node (lf 4362543157) (lf 8265060184905422045248) (lf 4362543157) (lf 4362543157)) (node (lf 6510338135) (lf 8560262104693537964044) (lf 6510338135) (lf 6510338135)) (node (lf 3473695) (lf 8707908156658962727000) (lf 3473695) (lf 3473695))) (node (node (lf 972878684850651272) (lf 783713201815928862) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1581121) (lf 1130534357749841932) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 1107967979624333334) (lf 16443613413) (lf 16443613413)) (lf 3277145))) (node (node (node (lf 2483200005) (lf 95668787241006) (lf 2483200005) (lf 2483200005)) (node (lf 11745452171) (lf 7527082324569524437036) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947140) (lf 1130537660042870852) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584194665) (lf 9076626836764408348708) (lf 7584194665) (lf 7584194665))) (node (node (lf 9887797121270128132100) (lf 13087146062) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 93091568025198314593222676) (lf 1008901981559586862) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7986683991) (lf 7969876220142187741192) (lf 7986683991) (lf 7986683991)) (node (lf 210014103650366) (lf 9076734934150581715000) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 12147957909) (lf 100065759592502) (lf 12147957909) (lf 12147957909)) (node (lf 864792845361676440) (lf 963880277192065096) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 53332287299617) (lf 7231862345302922264590) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309863) (lf 1153056760509939822) (lf 3309863) (lf 3309863))) (node (node (lf 122056462221454) (lf 9298059819944828796958) (lf 122056462221454) (lf 122056462221454)) (node (lf 1613893) (lf 1130504671472320532) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 8560226081394077073430) (lf 16040927463) (lf 16040927463)) (lf 3309929))) (node (node (node (lf 2617319431) (lf 918841537910636588) (lf 2617319431) (lf 2617319431)) (node (lf 130303739076749) (lf 9298023798844391161900) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062962225558880396) (lf 140754334449752) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974963) (lf 1153035864822644772) (lf 974963) (lf 974963))) (node (node (lf 43432789794827) (lf 1134993977717522462) (lf 43432789794827) (lf 43432789794827)) (node (lf 9002857884217955877012) (lf 98963563331636) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288983) (lf 1153040260990173192) (lf 6510288983) (lf 6510288983)) (node (lf 3350935) (lf 8707836088069808390212) (lf 3350935) (lf 3350935))) (node (node (lf 100615985504407) (lf 963882480644571212) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362575925) (lf 123152819290190) (lf 4362575925) (lf 4362575925)) (node (lf 827427) (lf 8560172033800502018062) (lf 827427) (lf 827427)) (lf 3391803)) (node (node (lf 10773132750418740527108) (lf 900814494748966956) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1468229558850879494) (lf 1130537656955863062) (lf 1468229558850879494) (lf 1468229558850879494)) (node (lf 1049465172316979368) (lf 1107976775717404704) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3424633))) (node (node (node (lf 145136138895364) (lf 1008901984982138926) (lf 145136138895364) (lf 145136138895364)) (node (lf 131404458746023) (lf 9298122878036193493036) (lf 131404458746023) (lf 131404458746023)) (node (lf 62128917192781) (lf 140754334679156) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986913385) (lf 1153055656032239652) (lf 7986913385) (lf 7986913385))) (node (node (lf 14026924169) (lf 900814493675225132) (lf 14026924169) (lf 14026924169)) (node (lf 101717107859607) (lf 9298059833138968330294) (lf 101717107859607) (lf 101717107859607)) (node (lf 761931) (lf 7231862344203410636812) (lf 761931) (lf 761931)) (node (lf 3293453) (lf 8707836094666878156880) (lf 3293453) (lf 3293453))) (node (node (lf 7896026205551489900678) (lf 864783498035593246) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564735) (lf 1130531058946473992) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 1044916484389994516) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227975)) (node (node (lf 10847144912192639614982) (lf 900825489865244736) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120437257) (lf 1130517866685792292) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930605) (lf 1107999865461932064) (lf 68727060930605) (lf 68727060930605)) (lf 3506559))))) (node (node (node (node (node (lf 90117) (lf 11275624600) (lf 90117) (lf 90117)) (node (lf 100617059360903) (lf 1135012670488936512) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933703852041) (lf 1130538757407031332) (lf 48933703852041) (lf 48933703852041)) (node (lf 139104127393965) (lf 140751984590880) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 145140366778372) (lf 900827139937992756) (lf 145140366778372) (lf 145140366778372)) (node (lf 1071961176664260750) (lf 7527082325669036064814) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12396716473473078771788) (lf 7231763262812585050120) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 7986683961) (lf 7969876236634862157862) (lf 7986683961) (lf 7986683961))) (node (node (lf 13959807112) (lf 94568201453612) (lf 13959807112) (lf 13959807112)) (node (lf 135801968320663) (lf 9298122883533751631926) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827027) (lf 9002758782482003574796) (lf 1827027) (lf 1827027)) (node (lf 3326223) (lf 9003056057440805912656) (lf 3326223) (lf 3326223))) (node (node (lf 101715094462601) (lf 6715389548831227346974) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228309023) (lf 140754333794312) (lf 4228309023) (lf 4228309023)) (node (lf 7047258149) (lf 7674584206371291693076) (lf 7047258149) (lf 7047258149)) (lf 3391821))) (node (node (node (lf 1335443) (lf 117660831645782) (lf 1335443) (lf 1335443)) (node (lf 128105521160329) (lf 1135030262674980960) (lf 128105521160329) (lf 128105521160329)) (node (lf 1044953874296242312) (lf 1130533261190987832) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 131407344877742) (lf 8560036937906308562980) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1006739467) (lf 105564055928896) (lf 1006739467) (lf 1006739467)) (node (lf 16308953267) (lf 900815588220796974) (lf 16308953267) (lf 16308953267)) (node (lf 16443400341) (lf 9076536749378697986056) (lf 16443400341) (lf 16443400341)) (node (lf 1711436585126035516) (lf 1153056755678101542) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 151736094466052) (lf 98966247686196) (lf 151736094466052) (lf 151736094466052)) (node (lf 106115288719529) (lf 105560633098304) (lf 106115288719529) (lf 106115288719529)) (node (lf 778327) (lf 9076861010750892507148) (lf 778327) (lf 778327)) (node (lf 3277089) (lf 1153051261475323992) (lf 3277089) (lf 3277089))) (node (node (lf 1540244) (lf 7379517371482252951582) (lf 1540244) (lf 1540244)) (node (lf 141300197744825) (lf 137998239006734) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369543845) (lf 7969732112650693017622) (lf 15369543845) (lf 15369543845)) (lf 3408225))) (node (node (node (lf 11074084997) (lf 112161460944931) (lf 11074084997) (lf 11074084997)) (node (lf 7315234859) (lf 9297969755648862617644) (lf 7315234859) (lf 7315234859)) (node (lf 100344827939109294114897932) (lf 1130533262801600592) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7986913395) (lf 8707745998485074772004) (lf 7986913395) (lf 7986913395))) (node (node (lf 13758472331) (lf 774706007527227422) (lf 13758472331) (lf 13758472331)) (node (lf 134702859493557) (lf 7527136372163099492404) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311441748119) (lf 9076680864566774104072) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304157438144) (lf 1153052358839484472) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 47830836371475) (lf 963875883574804544) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564861) (lf 1008916275210747976) (lf 1564861) (lf 1564861)) (node (lf 12986944727638820388896) (lf 8781388847497343172622) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3244337)) (node (node (lf 158333969637406) (lf 1008893184392675358) (lf 158333969637406) (lf 158333969637406)) (node (lf 1459221259681832964) (lf 1130533258775068692) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 16577781927) (lf 747687700647411744) (lf 16577781927) (lf 16577781927)) (lf 3244399))) (node (node (node (lf 2617434119) (lf 94568939651116) (lf 2617434119) (lf 2617434119)) (node (lf 8707709974640019669132) (lf 900814490990870572) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449731087) (lf 140754334580840) (lf 7449731087) (lf 7449731087)) (node (lf 7986667575) (lf 9076770951952484466724) (lf 7986667575) (lf 7986667575))) (node (node (lf 9961593097067773902854) (lf 109962438312008) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 65424767508503) (lf 7379562420672666271798) (lf 65424767508503) (lf 65424767508503)) (node (lf 14564384969) (lf 9003074032256896827400) (lf 14564384969) (lf 14564384969)) (node (lf 3178761) (lf 8707908145663846449220) (lf 3178761) (lf 3178761))) (node (node (lf 100615985488019) (lf 123155503644750) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389107757) (lf 1135030259722092640) (lf 8389107757) (lf 8389107757)) (node (lf 1876163) (lf 8707800029585975410702) (lf 1876163) (lf 1876163)) (lf 3408193)) (node (node (lf 99517413531813) (lf 94569275195436) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973286981) (lf 138001863180320) (lf 5973286981) (lf 5973286981)) (node (lf 7315742795) (lf 936856480001851424) (lf 7315742795) (lf 7315742795)) (lf 3391869)))) (node (node (node (node (lf 155659) (lf 95667712540707) (lf 155659) (lf 155659)) (node (lf 8486285992611741450374) (lf 1008916278968844360) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107132035269) (lf 1130517866820010022) (lf 128107132035269) (lf 128107132035269)) (node (lf 1135037413930401964) (lf 140753058463776) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 92919001325703) (lf 98966986162228) (lf 92919001325703) (lf 92919001325703)) (node (lf 7583834159) (lf 9297969756748374245422) (lf 7583834159) (lf 7583834159)) (node (lf 15101206733) (lf 6124994647185017716744) (lf 15101206733) (lf 15101206733)) (node (lf 7047159865) (lf 9002893904764476096550) (lf 7047159865) (lf 7047159865))) (node (node (lf 3422740499) (lf 864786796167823406) (lf 3422740499) (lf 3422740499)) (node (lf 9076626847213796245654) (lf 900825483825446976) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056403) (lf 7969876222341210996748) (lf 2056403) (lf 2056403)) (node (lf 3162391) (lf 9003074071839315427408) (lf 3162391) (lf 3162391))) (node (node (lf 119307280490633) (lf 774706002561171486) (lf 119307280490633) (lf 119307280490633)) (node (lf 516127) (lf 1130494775330652172) (lf 516127) (lf 516127)) (node (lf 7852564549) (lf 1153029266679037972) (lf 7852564549) (lf 7852564549)) (lf 3457359))) (node (node (node (lf 872488965) (lf 138551552573564) (lf 872488965) (lf 872488965)) (node (lf 1044936279962468488) (lf 7379481350381815316524) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13758980235) (lf 1130538758749208632) (lf 13758980235) (lf 13758980235)) (node (lf 62129856946281) (lf 1153012775078117412) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624254603) (lf 109964249923656) (lf 13624254603) (lf 13624254603)) (node (lf 31339638464533) (lf 8265060175009817395246) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443285653) (lf 8707610875103090622472) (lf 16443285653) (lf 16443285653)) (node (lf 1153060609606975724) (lf 8707746009480191049784) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12147925139) (lf 1135006072345428020) (lf 12147925139) (lf 12147925139)) (node (lf 106115288703129) (lf 9298122889031309770816) (lf 106115288703129) (lf 106115288703129)) (node (lf 778271) (lf 6051207674188580175886) (lf 778271) (lf 778271)) (node (lf 3260709) (lf 1153052362060709992) (lf 3260709) (lf 3260709))) (node (node (lf 18144022421519) (lf 864777995108745246) (lf 18144022421519) (lf 18144022421519)) (node (lf 1153027620231151800) (lf 1130517865209397262) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 860263) (lf 9002749780780306956310) (lf 860263) (lf 860263)) (lf 3162467))) (node (node (node (lf 13221601413) (lf 138551552704636) (lf 13221601413) (lf 13221601413)) (node (lf 7315234829) (lf 8264961094718503436332) (lf 7315234829) (lf 7315234829)) (node (lf 130306155323589) (lf 140754334384208) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007157) (lf 1153029267752779812) (lf 2007157) (lf 2007157))) (node (node (lf 1417357) (lf 864778000074801182) (lf 1417357) (lf 1417357)) (node (lf 103915996881045) (lf 9298023803242437673012) (lf 103915996881045) (lf 103915996881045)) (node (lf 999917878962176150) (lf 9002947931467330224136) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3162371) (lf 8560226106682844512324) (lf 3162371) (lf 3162371))) (node (node (lf 10256777044238822162438) (lf 918844285347528776) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564851) (lf 112157702864972) (lf 1564851) (lf 1564851)) (node (lf 141302345441489) (lf 7674593210272011567118) (lf 141302345441489) (lf 141302345441489)) (lf 3424565)) (node (node (lf 303139) (lf 9298122870339612098590) (lf 303139) (lf 303139)) (node (lf 13758931077) (lf 140754333892628) (lf 13758931077) (lf 13758931077)) (node (lf 7584161865) (lf 972867685371379744) (lf 7584161865) (lf 7584161865)) (lf 3375473))) (node (node (node (lf 10134560903) (lf 810743601377476654) (lf 10134560903) (lf 10134560903)) (node (lf 7449468967) (lf 918828889500385324) (lf 7449468967) (lf 7449468967)) (node (lf 53331750412365) (lf 1130538762238869612) (lf 53331750412365) (lf 53331750412365)) (node (lf 135805189939383) (lf 9076843009546522525732) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 11745222795) (lf 123156577845344) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 864791191529979958) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441666201) (lf 1153052355618258952) (lf 119311441666201) (lf 119311441666201)) (node (lf 3293449) (lf 9003074065242245660740) (lf 3293449) (lf 3293449))) (node (node (lf 118208171532423) (lf 117657945636950) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980123837) (lf 137997836353544) (lf 16980123837) (lf 16980123837)) (node (lf 1892547) (lf 8707908115977032499214) (lf 1892547) (lf 1892547)) (lf 3178821)) (node (node (lf 8412526040113757855906) (lf 900815594260594734) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7047094345) (lf 138004547862560) (lf 7047094345) (lf 7047094345)) (node (lf 15906726059) (lf 1098986069003108384) (lf 15906726059) (lf 15906726059)) (lf 3506557)))) (node (node (node (node (lf 1204357) (lf 100066498117686) (lf 1204357) (lf 1204357)) (node (lf 92919941079177) (lf 1008918477992099916) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595131529) (lf 1130534359494672422) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584211023) (lf 1108016358136594464) (lf 7584211023) (lf 7584211023))) (node (node (lf 13490004101) (lf 1008906383028650038) (lf 13490004101) (lf 13490004101)) (node (lf 167133283991596) (lf 7896026214343152943150) (lf 167133283991596) (lf 167133283991596)) (node (lf 1761491) (lf 1107960283042938888) (lf 1761491) (lf 1761491)) (node (lf 1693417238545760312) (lf 1153035864956862502) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 12013723795) (lf 963865987970154542) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558581) (lf 9298059838636526469184) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389402717) (lf 9076680866765797359628) (lf 8389402717) (lf 8389402717)) (node (lf 3359007) (lf 1153052360450097232) (lf 3359007) (lf 3359007))) (node (node (lf 972861642219094152) (lf 9297933719155262193694) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819292335) (lf 1130522263121756172) (lf 12819292335) (lf 12819292335)) (node (lf 16443580645) (lf 9076861015148939018260) (lf 16443580645) (lf 16443580645)) (lf 3342673))) (node (node (node (lf 1409392645) (lf 1008895937332641822) (lf 1409392645) (lf 1409392645)) (node (lf 11745468587) (lf 6715425585324827770924) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 1130531062973005892) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211049) (lf 8560118002699601379364) (lf 7584211049) (lf 7584211049))) (node (node (lf 1155085) (lf 112163273179212) (lf 1155085) (lf 1155085)) (node (lf 93089501971846011145191444) (lf 95665028448302) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134154513055892) (lf 8707691939896383438856) (lf 134154513055892) (lf 134154513055892)) (node (lf 210014640652382) (lf 7969930289725995352120) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12147957909) (lf 100065759313974) (lf 12147957909) (lf 12147957909)) (node (lf 864792845495992472) (lf 918844280381472840) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123160269340830) (lf 1107963581577822222) (lf 123160269340830) (lf 123160269340830)) (node (lf 3211559) (lf 9076897092324469669996) (lf 3211559) (lf 3211559))) (node (node (lf 105014031999119) (lf 7527172388865490616350) (lf 105014031999119) (lf 105014031999119)) (node (lf 1614019) (lf 1130534357884059662) (lf 1614019) (lf 1614019)) (node (lf 974951) (lf 8560172038198548529174) (lf 974951) (lf 974951)) (lf 3178857))) (node (node (node (lf 1105927) (lf 864785697394393132) (lf 1105927) (lf 1105927)) (node (lf 130303739125901) (lf 7896071249239915102252) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062963875027697860) (lf 1130537661385048152) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16980549813) (lf 8781587017975575740452) (lf 16980549813) (lf 16980549813))) (node (node (lf 13758472325) (lf 963857191877132318) (lf 13758472325) (lf 13758472325)) (node (lf 9002857885867424759972) (lf 9298059832039456702516) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951382) (lf 8707836055084459556872) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3227907) (lf 9076734940747651481668) (lf 3227907) (lf 3227907))) (node (node (lf 100615582834835) (lf 109961364242504) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056371) (lf 9298167931624653324364) (lf 2056371) (lf 2056371)) (node (lf 140752589619408) (lf 8560117990604973473806) (lf 140752589619408) (lf 140752589619408)) (lf 3277113)) (node (node (lf 1400995) (lf 783720904437121068) (lf 1400995) (lf 1400995)) (node (lf 5302198279) (lf 1130517865746268182) (lf 5302198279) (lf 5302198279)) (node (lf 128108541542600) (lf 1098968476816801824) (lf 128108541542600) (lf 128108541542600)) (lf 3252619))) (node (node (node (lf 11208417415) (lf 900827139535339566) (lf 11208417415) (lf 11208417415)) (node (lf 96218744414351) (lf 94565516820524) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192783) (lf 1130538762373087342) (lf 62128917192783) (lf 62128917192783)) (node (lf 1112522164304265398) (lf 9076870031144286797860) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 783713206178758790) (lf 810742501127651372) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802102669491) (lf 7896107283534492270646) (lf 135802102669491) (lf 135802102669491)) (node (lf 1008925627905540248) (lf 1044912086343483404) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3195149) (lf 1153055658179723332) (lf 3195149) (lf 3195149))) (node (node (lf 7895918115861830975622) (lf 138548666663024) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548461) (lf 1130511267736879112) (lf 1548461) (lf 1548461)) (node (lf 1925283) (lf 1153052356020912142) (lf 1925283) (lf 1925283)) (lf 3342661)) (node (node (lf 1368103) (lf 1008905283852566580) (lf 1368103) (lf 1368103)) (node (lf 7047028745) (lf 1130494776941264932) (lf 7047028745) (lf 7047028745)) (node (lf 68726792478797) (lf 1044949469739221024) (lf 68726792478797) (lf 68726792478797)) (lf 3408255)))) (node (node (node (node (lf 1335431) (lf 109964250251336) (lf 1335431) (lf 1335431)) (node (lf 128104447402121) (lf 123156577386574) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906121) (lf 1130511270958104632) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449731119) (lf 6789149506826970382372) (lf 7449731119) (lf 7449731119))) (node (node (lf 13490266249) (lf 900827140743299136) (lf 13490266249) (lf 13490266249)) (node (lf 3691421747) (lf 864786791201767470) (lf 3691421747) (lf 3691421747)) (node (lf 16443449555) (lf 7674584199774221926408) (lf 16443449555) (lf 16443449555)) (node (lf 2072701) (lf 1153051258119880742) (lf 2072701) (lf 2072701))) (node (node (lf 1243022085866012676) (lf 819754098428919860) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1405158271937331252) (lf 918839884616663104) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 6510338127) (lf 8707836057283482812428) (lf 6510338127) (lf 6510338127)) (node (lf 3490079) (lf 8781695132953935151192) (lf 3490079) (lf 3490079))) (node (node (lf 253979) (lf 8264925058224903012382) (lf 253979) (lf 253979)) (node (lf 35738222010401) (lf 1130537656284774412) (lf 35738222010401) (lf 35738222010401)) (node (lf 15906676933) (lf 6125057705276382412822) (lf 15906676933) (lf 15906676933)) (lf 3359067))) (node (node (node (lf 4630683653) (lf 100066833752118) (lf 4630683653) (lf 4630683653)) (node (lf 15772016811) (lf 810742496161595436) (lf 15772016811) (lf 15772016811)) (node (lf 100344237589254090412032012) (lf 1130538759554515012) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584194641) (lf 1153022670682914852) (lf 7584194641) (lf 7584194641))) (node (node (lf 1207006484530044932) (lf 123158389456992) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 134702591025331) (lf 9298167915131978907694) (lf 134702591025331) (lf 134702591025331)) (node (lf 5973401623) (lf 8560172030501967134728) (lf 5973401623) (lf 5973401623)) (node (lf 1720439936224313406) (lf 1153035866164822072) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 12147925125) (lf 1135007171857055798) (lf 12147925125) (lf 12147925125)) (node (lf 516147) (lf 1008916274136858696) (lf 516147) (lf 516147)) (node (lf 12986944728738600517712) (lf 7674584203072756809742) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326247)) (node (node (lf 122058542669974) (lf 7896125284738862252062) (lf 122058542669974) (lf 122058542669974)) (node (lf 42336097181701) (lf 1130511268542185492) (lf 42336097181701) (lf 42336097181701)) (node (lf 16577798375) (lf 8560262110191096102934) (lf 16577798375) (lf 16577798375)) (lf 3342697))) (node (node (node (lf 73735) (lf 107213927071788) (lf 73735) (lf 73735)) (node (lf 846771849111306380) (lf 7527172396562072010796) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062963875027648652) (lf 1130533264412213352) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7986896951) (lf 8560262117887677497380) (lf 7986896951) (lf 7986896951))) (node (node (lf 43433863536651) (lf 94569275523116) (lf 43433863536651) (lf 43433863536651)) (node (lf 9002857885867424645268) (lf 963869283820683316) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401673) (lf 8707908112678497615880) (lf 5973401673) (lf 5973401673)) (node (lf 3449251) (lf 8781623064364780814404) (lf 3449251) (lf 3449251))) (node (node (lf 118208171548823) (lf 1008918476918358092) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362575917) (lf 1135030259721961550) (lf 4362575917) (lf 4362575917)) (node (lf 13060808272824844976162) (lf 8707745986390446866446) (lf 13060808272824844976162) (lf 13060808272824844976162)) (lf 3440955)) (node (node (lf 10773348927599370608674) (lf 918828893258481708) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1468229559387750406) (lf 1130538756467507222) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 128108541313192) (lf 936849882931986464) (lf 128108541313192) (lf 128108541313192)) (lf 3449251))) (node (node (node (lf 1188989884648439812) (lf 95668451278894) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 131403384938639) (lf 1008900882047959084) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192777) (lf 140754334695542) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986913369) (lf 1153056755543883812) (lf 7986913369) (lf 7986913369))) (node (node (lf 14026907785) (lf 918828892184739884) (lf 14026907785) (lf 14026907785)) (node (lf 135802102669479) (lf 918834387058524214) (lf 135802102669479) (lf 135802102669479)) (node (lf 761883) (lf 7674584201973245181964) (lf 761883) (lf 761883)) (node (lf 3162383) (lf 9076770976141740277840) (lf 3162383) (lf 3162383))) (node (node (lf 7896026205551422750854) (lf 900812295054622750) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592311) (lf 1130533257969762312) (lf 4362592311) (lf 4362592311)) (node (lf 1876069) (lf 1062930883167911956) (lf 1876069) (lf 1876069)) (lf 3260743)) (node (node (lf 88859811120685952352403462) (lf 918839888374759488) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745221) (lf 1130522264732368932) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129722466349) (lf 140751447654432) (lf 62129722466349) (lf 62129722466349)) (lf 3539327))))) (node (node (node (node (node (lf 155653) (lf 13087604888) (lf 155653) (lf 155653)) (node (lf 127005875364007) (lf 918844286421270600) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874249) (lf 140754334023716) (lf 57729796874249) (lf 57729796874249)) (node (lf 1135037413930598604) (lf 1062977062656868384) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10268778631) (lf 918833290969448500) (lf 10268778631) (lf 10268778631)) (node (lf 1071961176664227982) (lf 810743595673223214) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12396716473473078771784) (lf 7969633025762309292040) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7852597337) (lf 8560172046994641551398) (lf 7852597337) (lf 7852597337))) (node (node (lf 13959790728) (lf 1135001674298916908) (lf 13959790728) (lf 13959790728)) (node (lf 7010591510958326464662) (lf 1008906379606097974) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827019) (lf 1153012773467504652) (lf 1827019) (lf 1827019)) (node (lf 3178773) (lf 9076843033735778336848) (lf 3178773) (lf 3178773))) (node (node (lf 119307280507017) (lf 7084324430306089467934) (lf 119307280507017) (lf 119307280507017)) (node (lf 516151) (lf 1130484879725854732) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 8560027921910960783380) (lf 7852630117) (lf 7852630117)) (lf 3457357))) (node (node (node (lf 1597587) (lf 123156242301024) (lf 1597587) (lf 1597587)) (node (lf 828755251310133384) (lf 138549740404848) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1044953874766045320) (lf 1130534360702631992) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16040935598) (lf 8707610890496253411364) (lf 16040935598) (lf 16040935598))) (node (node (lf 80396297311661228071944203) (lf 918844288233209928) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8929043885775664726162) (lf 8265042160611307880494) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443449541) (lf 1153011673687425032) (lf 16443449541) (lf 16443449541)) (node (lf 14020088509751603462204) (lf 7674728341350577111096) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10268876947) (lf 963869286505037876) (lf 10268876947) (lf 10268876947)) (node (lf 106115288719513) (lf 1135012667535769664) (lf 106115288719513) (lf 106115288719513)) (node (lf 6376054815) (lf 1153051256375050252) (lf 6376054815) (lf 6376054815)) (node (lf 3178789) (lf 1153052360986968152) (lf 3178789) (lf 3178789))) (node (node (lf 1540236) (lf 819742001116659742) (lf 1540236) (lf 1540236)) (node (lf 141300197728441) (lf 1130493675953225742) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892455) (lf 8560027923010472411158) (lf 1892455) (lf 1892455)) (lf 3490145))) (node (node (node (lf 13221568645) (lf 112163273637964) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964965) (lf 7379517379178834346028) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724082885) (lf 1130534362313244752) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577896691) (lf 8781532974780047196196) (lf 16577896691) (lf 16577896691))) (node (node (lf 1155205) (lf 783713206781984798) (lf 1155205) (lf 1155205)) (node (lf 101716973625493) (lf 864790089736650804) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881943) (lf 1153029265873731592) (lf 122610110881943) (lf 122610110881943)) (node (lf 141304157438144) (lf 1153055657374416952) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 47832447049751) (lf 1008911879848591424) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548467) (lf 9298167929425630068808) (lf 1548467) (lf 1548467)) (node (lf 123710025179345) (lf 9002749776382260445198) (lf 123710025179345) (lf 123710025179345)) (lf 3309873)) (node (node (lf 158336117121054) (lf 86868935426078) (lf 158336117121054) (lf 158336117121054)) (node (lf 1459221259950268420) (lf 1130534358286712852) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 1108016365787996326) (lf 828752495148040224) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3285391))) (node (node (node (lf 188423) (lf 107213927350316) (lf 188423) (lf 188423)) (node (lf 1062952877763625100) (lf 9298059827641410191404) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100949364644900102929465358) (lf 1130534364192292972) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986896951) (lf 8707908128071660404772) (lf 7986896951) (lf 7986896951))) (node (node (lf 9961593105863866925062) (lf 112161461567564) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 65424633258007) (lf 7527136373262611120182) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564384921) (lf 9076861008551869251592) (lf 14564384921) (lf 14564384921)) (node (lf 3211529) (lf 8781695121958818873412) (lf 3211529) (lf 3211529))) (node (node (lf 118208171532435) (lf 10201464910) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953559221) (lf 1130480481410842632) (lf 12953559221) (lf 12953559221)) (node (lf 1876131) (lf 8781587005880947834894) (lf 1876131) (lf 1876131)) (lf 3506497)) (node (node (lf 95119098552453) (lf 1135001675372658732) (lf 95119098552453) (lf 95119098552453)) (node (lf 7047028805) (lf 138002668584992) (lf 7047028805) (lf 7047028805)) (node (lf 7315742763) (lf 972885277557686304) (lf 7315742763) (lf 7315742763)) (lf 3416479)))) (node (node (node (node (lf 9518673074317735018500) (lf 95668451606574) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 8486322021408760414342) (lf 109962437984328) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912455598217) (lf 1130522264866586662) (lf 114912455598217) (lf 114912455598217)) (node (lf 9298226494919463764140) (lf 1099008059235991584) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 110511187370119) (lf 1135006073083625524) (lf 110511187370119) (lf 110511187370119)) (node (lf 7583834157) (lf 7084369475098456277038) (lf 7583834157) (lf 7583834157)) (node (lf 15101206729) (lf 738665108095631368) (lf 15101206729) (lf 15101206729)) (node (lf 1693418338862825528) (lf 1153029267886997542) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10134659219) (lf 900815593186852910) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 7896107289032050409536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056395) (lf 8560172032700990390284) (lf 2056395) (lf 2056395)) (node (lf 3211543) (lf 9076861048134287851600) (lf 3211543) (lf 3211543))) (node (node (lf 119309428007061) (lf 7895981169550786134046) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953575607) (lf 1130504670935449612) (lf 12953575607) (lf 12953575607)) (node (lf 7852564517) (lf 8560226080294565445652) (lf 7852564517) (lf 7852564517)) (lf 3178833))) (node (node (node (lf 1409359877) (lf 92369916772382) (lf 1409359877) (lf 1409359877)) (node (lf 1044936279962452104) (lf 7527055302971760164908) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1053954476615417994) (lf 140754334187576) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 62129856946257) (lf 7231952429390097743908) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11476787339) (lf 1135017070347386952) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864357) (lf 9298077843139431333934) (lf 64325255864357) (lf 64325255864357)) (node (lf 134154915823812) (lf 7231952413996934955016) (lf 134154915823812) (lf 134154915823812)) (node (lf 1153060609606975676) (lf 8781532985775163473976) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1220755) (lf 864791194214334518) (lf 1220755) (lf 1220755)) (node (lf 101716973658265) (lf 1008911877164236864) (lf 101716973658265) (lf 101716973658265)) (node (lf 15101321431) (lf 738668406630514702) (lf 15101321431) (lf 15101321431)) (node (lf 3309861) (lf 1153056760107286632) (lf 3309861) (lf 3309861))) (node (node (lf 86441664369572614550798358) (lf 7896071241543333707806) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 140750441922748) (lf 1130522263255973902) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047274535) (lf 9076536757075279380502) (lf 7047274535) (lf 7047274535)) (lf 3195235))) (node (node (node (lf 11074183301) (lf 783720904101576748) (lf 11074183301) (lf 11074183301)) (node (lf 59926403915789) (lf 819749697698054188) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 1130531064315183192) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389566517) (lf 7969930278730879074340) (lf 8389566517) (lf 8389566517))) (node (node (lf 1679501) (lf 900806797093830686) (lf 1679501) (lf 1679501)) (node (lf 134702859460773) (lf 7527172400960118521908) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798002144061571222) (lf 9076734907762302648328) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3187075) (lf 8707800059272789360708) (lf 3187075) (lf 3187075))) (node (node (lf 10256777044239291965446) (lf 109961363963976) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1564843) (lf 963882477960216652) (lf 1564843) (lf 1564843)) (node (lf 123709958062288) (lf 7969741115451901263886) (lf 123709958062288) (lf 123709958062288)) (lf 3359031)) (node (node (lf 319523) (lf 1008893185466564638) (lf 319523) (lf 319523)) (node (lf 8412634141899923931268) (lf 1130494776001740822) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282160193960349040712) (lf 1044925280483049504) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3408241))) (node (node (node (lf 11208302727) (lf 819750800632234030) (lf 11208302727) (lf 11208302727)) (node (lf 7449468943) (lf 9298077842039919706156) (lf 7449468943) (lf 7449468943)) (node (lf 62127843434573) (lf 140754334613612) (lf 62127843434573) (lf 62127843434573)) (node (lf 135805928259798) (lf 1153049058962374692) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10671480967) (lf 11275534448) (lf 10671480967) (lf 10671480967)) (node (lf 93696104703966975552176150) (lf 9298023804341949300790) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101272265) (lf 7969633027961332547596) (lf 15101272265) (lf 15101272265)) (node (lf 3326217) (lf 9076861041537218084932) (lf 3326217) (lf 3326217))) (node (node (lf 118209782210711) (lf 1135024764043100246) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058221) (lf 1130493675550572552) (lf 12685058221) (lf 12685058221)) (node (lf 1892515) (lf 1153049057485979662) (lf 1892515) (lf 1892515)) (lf 3195205)) (node (node (lf 8412490009117514285188) (lf 963865989043896366) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436416009) (lf 138004682096672) (lf 5436416009) (lf 5436416009)) (node (lf 16040943819) (lf 1107993268392067104) (lf 16040943819) (lf 16040943819)) (lf 3539325)))) (node (node (node (node (lf 1597573) (lf 107214598766646) (lf 1597573) (lf 1597573)) (node (lf 128104447402149) (lf 112161461239884) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668971721) (lf 1130537658029604902) (lf 128107668971721) (lf 128107668971721)) (node (lf 7584210991) (lf 140753461166112) (lf 7584210991) (lf 7584210991))) (node (node (lf 92919001325701) (lf 100063074762787) (lf 92919001325701) (lf 92919001325701)) (node (lf 167133284139054) (lf 8264961095818015064110) (lf 167133284139054) (lf 167133284139054)) (node (lf 1728659) (lf 140746615422984) (lf 1728659) (lf 1728659)) (node (lf 2072827) (lf 8781623047872106397734) (lf 2072827) (lf 2072827))) (node (node (lf 14161207443) (lf 1008901984243941422) (lf 14161207443) (lf 14161207443)) (node (lf 3825655861) (lf 918839882334961728) (lf 3825655861) (lf 3825655861)) (node (lf 8389369933) (lf 1153029266142167052) (lf 8389369933) (lf 8389369933)) (node (lf 3408159) (lf 1153055658985029712) (lf 3408159) (lf 3408159))) (node (node (lf 972878684850667668) (lf 6641611579735509680158) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12819292319) (lf 1130531059214909452) (lf 12819292319) (lf 12819292319)) (node (lf 15638241477) (lf 1153051256911921172) (lf 15638241477) (lf 15638241477)) (lf 3359063))) (node (node (node (lf 2483134469) (lf 1134996726899245086) (lf 2483134469) (lf 2483134469)) (node (lf 11611234443) (lf 7084360466799689891884) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162573) (lf 1130533261996294212) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584211025) (lf 8707691955289546227748) (lf 7584211025) (lf 7584211025))) (node (node (lf 1206988890263601156) (lf 1135019267223158860) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 93091568025198314593337380) (lf 8265105211006091182126) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134154915709076) (lf 1153022668803866632) (lf 134154915709076) (lf 134154915709076)) (node (lf 210014640652350) (lf 8560226100085774745656) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1253525) (lf 963870386016665654) (lf 1253525) (lf 1253525)) (node (lf 833265998702641304) (lf 918844282663174216) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1843297) (lf 6125057700878335901710) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 1153056760375722092) (lf 3227943) (lf 3227943))) (node (node (lf 122606218043535) (lf 900806792127774750) (lf 122606218043535) (lf 122606218043535)) (node (lf 1663171) (lf 140754333843470) (lf 1663171) (lf 1663171)) (node (lf 7986798631) (lf 8707745990788493377558) (lf 7986798631) (lf 7986798631)) (lf 3211625))) (node (node (node (lf 1006706695) (lf 900814494413422636) (lf 1006706695) (lf 1006706695)) (node (lf 103915460010125) (lf 8265006130714777223212) (lf 103915460010125) (lf 103915460010125)) (node (lf 936861435992506508) (lf 1108004263508508699) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1135041812513980596) (lf 9002947946860493013028) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13758734477) (lf 1008893188150919198) (lf 13758734477) (lf 13758734477)) (node (lf 9002857885867424759956) (lf 918833287546896436) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777753) (lf 8781623031379431981064) (lf 1777753) (lf 1777753)) (node (lf 3260675) (lf 1153035866970128452) (lf 3260675) (lf 3260675))) (node (node (lf 118207768879251) (lf 1135017067461705800) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056363) (lf 1135019264605814860) (lf 2056363) (lf 2056363)) (node (lf 843877) (lf 1153022669206519822) (lf 843877) (lf 843877)) (lf 3309881)) (node (node (lf 1466531) (lf 810742502201393196) (lf 1466531) (lf 1466531)) (node (lf 1468229559387799624) (lf 1130531059885998102) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 128108541542568) (lf 1107975676205760544) (lf 128108541542568) (lf 128108541542568)) (lf 3375481))) (node (node (node (lf 747680011046158471) (lf 95668451000366) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 131403384971431) (lf 1135001672419491884) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750395977) (lf 140754334629998) (lf 53331750395977) (lf 53331750395977)) (node (lf 135805122822326) (lf 1153052357497307172) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 9597722761) (lf 819749700382408748) (lf 9597722761) (lf 9597722761)) (node (lf 105015777091751) (lf 8265042165009354391606) (lf 105015777091751) (lf 105015777091751)) (node (lf 778333) (lf 1107962482066194444) (lf 778333) (lf 778333)) (node (lf 3244301) (lf 1153056757691367492) (lf 3244301) (lf 3244301))) (node (node (lf 7896026205551489900690) (lf 774711505488019486) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 16980091053) (lf 1130517864806744072) (lf 16980091053) (lf 16980091053)) (node (lf 1990851) (lf 8559964871516177481748) (lf 1990851) (lf 1990851)) (lf 3162439)) (node (node (lf 10846928735012479320070) (lf 900819992307105846) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852101) (lf 1130511269615927332) (lf 48933703852101) (lf 48933703852101)) (node (lf 68726792478765) (lf 1062963868517138464) (lf 68726792478765) (lf 68726792478765)) (lf 3441023)))) (node (node (node (node (lf 1597575) (lf 112163273506892) (lf 1597575) (lf 1597575)) (node (lf 101716168319113) (lf 1008923975550238806) (lf 101716168319113) (lf 101716168319113)) (node (lf 1044953874766045380) (lf 1130517868027969592) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 110620845065368920025317422) (lf 7231871364596804927524) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 110512261243017) (lf 107215269249088) (lf 110512261243017) (lf 110512261243017)) (node (lf 12282405043) (lf 7896071250339426730030) (lf 12282405043) (lf 12282405043)) (node (lf 14564352149) (lf 7969732104954111623176) (lf 14564352149) (lf 14564352149)) (node (lf 1711436585663037532) (lf 1153052357631524902) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 151734014066692) (lf 864790094702706740) (lf 151734014066692) (lf 151734014066692)) (node (lf 106115288719541) (lf 9298077853035035983936) (lf 106115288719541) (lf 106115288719541)) (node (lf 794719) (lf 9076770938758344933388) (lf 794719) (lf 794719)) (node (lf 3178785) (lf 9076843038133824847960) (lf 3178785) (lf 3178785))) (node (node (lf 12684796045) (lf 7379508364282998194206) (lf 12684796045) (lf 12684796045)) (node (lf 4362575905) (lf 1130538755796418572) (lf 4362575905) (lf 4362575905)) (node (lf 15906676901) (lf 6789140491931134230550) (lf 15906676901) (lf 15906676901)) (lf 3391835))) (node (node (node (lf 4630814725) (lf 105564391891008) (lf 4630814725) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 7896017206044386557996) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827885064449117683724) (lf 140754334285892) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584161873) (lf 7674728330355460833316) (lf 7584161873) (lf 7584161873))) (node (node (lf 1155211) (lf 138549404860528) (lf 1155211) (lf 1155211)) (node (lf 134702322573477) (lf 819754093462863924) (lf 134702322573477) (lf 134702322573477)) (node (lf 7986667603) (lf 8707745983091911983112) (lf 7986667603) (lf 7986667603)) (node (lf 141304224555201) (lf 8560262128882793775160) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1220741) (lf 900825488791502912) (lf 1220741) (lf 1220741)) (node (lf 516123) (lf 109958679609416) (lf 516123) (lf 516123)) (node (lf 12986944728738600517664) (lf 7969732108252646506510) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3457325)) (node (node (lf 122058542669966) (lf 918821192918990878) (lf 122058542669966) (lf 122058542669966)) (node (lf 1459221259950293061) (lf 1130517865612050452) (lf 1459221259950293061) (lf 1459221259950293061)) (node (lf 15638257831) (lf 8707908120375079010326) (lf 15638257831) (lf 15638257831)) (lf 3244397))) (node (node (node (lf 1543626759) (lf 963864889196724268) (lf 1543626759) (lf 1543626759)) (node (lf 1062952877763674276) (lf 900814488709169196) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7449747535) (lf 1130534363923857512) (lf 7449747535) (lf 7449747535)) (node (lf 974935) (lf 8707836070477622345764) (lf 974935) (lf 974935))) (node (node (lf 43432789794823) (lf 95668787150894) (lf 43432789794823) (lf 43432789794823)) (node (lf 1499191) (lf 9298122882434240004148) (lf 1499191) (lf 1499191)) (node (lf 6510288969) (lf 8781695088973470040072) (lf 6510288969) (lf 6510288969)) (node (lf 3482023) (lf 9002983993249698086980) (lf 3482023) (lf 3482023))) (node (node (lf 100615582834823) (lf 112160387498060) (lf 100615582834823) (lf 100615582834823)) (node (lf 8389140541) (lf 138546787516494) (lf 8389140541) (lf 8389140541)) (node (lf 1892581) (lf 9002893891570336563214) (lf 1892581) (lf 1892581)) (lf 3522875)) (node (node (lf 10773348923200854310916) (lf 94569274916908) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1468229559387799558) (lf 140754333909014) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 128108407095464) (lf 1044936275599491104) (lf 128108407095464) (lf 128108407095464)) (lf 3187075))) (node (node (node (lf 1188989884648439812) (lf 107214061568046) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 855780147877691534) (lf 9298167914032467279916) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 101553901350691461298487368) (lf 7231754255613330292744) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 7986913337) (lf 7231952430489609371686) (lf 7986913337) (lf 7986913337))) (node (node (lf 9530605704) (lf 94568201175084) (lf 9530605704) (lf 9530605704)) (node (lf 135802102669463) (lf 100063074959414) (lf 135802102669463) (lf 135802102669463)) (node (lf 778315) (lf 7969732107153134878732) (lf 778315) (lf 778315)) (node (lf 3211535) (lf 1153040265822011472) (lf 3211535) (lf 3211535))) (node (node (lf 84122774184073) (lf 92369580572702) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362592287) (lf 1130534357481406472) (lf 4362592287) (lf 4362592287)) (node (lf 7315726437) (lf 1107966880112705556) (lf 7315726437) (lf 7315726437)) (lf 3293511)) (node (node (lf 100617059377319) (lf 963875884648546368) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933166948361) (lf 1130531060825522212) (lf 48933166948361) (lf 48933166948361)) (node (lf 68726792233005) (lf 1044953867785797664) (lf 68726792233005) (lf 68726792233005)) (lf 89620802109470))))) (node (node (node (node (node (lf 286725) (lf 94568939978796) (lf 286725) (lf 286725)) (node (lf 6715398561535624495238) (lf 109962437705800) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57730333745161) (lf 1130504672680280102) (lf 57730333745161) (lf 57730333745161)) (node (lf 1135037413930598572) (lf 1099005860212703264) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11342520455) (lf 963877534721294388) (lf 11342520455) (lf 11342520455)) (node (lf 4362461229) (lf 7896017207143898185774) (lf 4362461229) (lf 4362461229)) (node (lf 12396716473473078755400) (lf 1152999579059339272) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7852597305) (lf 8707745999584586399782) (lf 7852597305) (lf 7852597305))) (node (node (lf 1204243) (lf 810743600639279150) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 1135007169977909302) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056415) (lf 7231952416195958210572) (lf 2056415) (lf 2056415)) (node (lf 3195157) (lf 1153049061915164752) (lf 3195157) (lf 3195157))) (node (node (lf 119309428007063) (lf 7379472335485979164702) (lf 119309428007063) (lf 119309428007063)) (node (lf 4228243487) (lf 137998104789004) (lf 4228243487) (lf 4228243487)) (node (lf 7315693637) (lf 8560117993903508357140) (lf 7315693637) (lf 7315693637)) (lf 3490125))) (node (node (node (lf 7158066364012550996100) (lf 123158389784672) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044936279962468516) (lf 6641611587432091074604) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1663051) (lf 1130537659237564472) (lf 1663051) (lf 1663051)) (node (lf 16040902830) (lf 8781397866791225835556) (lf 16040902830) (lf 16040902830))) (node (node (lf 9597722763) (lf 109964249645128) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 900815590502498350) (lf 1482805) (lf 1482805)) (node (lf 14564237461) (lf 7231871349203642138632) (lf 14564237461) (lf 14564237461)) (node (lf 141304224719085) (lf 7969876246530466807864) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 99516071190675) (lf 1008905282778824756) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107875993) (lf 8265105220901695832128) (lf 101717107875993) (lf 101717107875993)) (node (lf 778319) (lf 6051198666989325418510) (lf 778319) (lf 778319)) (node (lf 3195173) (lf 9076861061328427384936) (lf 3195173) (lf 3195173))) (node (node (lf 12617678988) (lf 7379562407478526738462) (lf 12617678988) (lf 12617678988)) (node (lf 106115624304824) (lf 1130494775464869902) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449944167) (lf 8707601875600417259542) (lf 7449944167) (lf 7449944167)) (lf 3514795))) (node (node (node (lf 10000375941) (lf 11275624560) (lf 10000375941) (lf 10000375941)) (node (lf 3020201997) (lf 7527091331768779194412) (lf 3020201997) (lf 3020201997)) (node (lf 112713566560397) (lf 1130537660848177232) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443662515) (lf 9002893903664964468772) (lf 16443662515) (lf 16443662515))) (node (node (lf 11610988677) (lf 810734804546256926) (lf 11610988677) (lf 11610988677)) (node (lf 134702591025317) (lf 8265006135112823734324) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415255) (lf 8707800026287440527368) (lf 135804250415255) (lf 135804250415255)) (node (lf 17248813248) (lf 1153056756886061112) (lf 17248813248) (lf 17248813248))) (node (node (lf 10256632915856606773254) (lf 105563317731392) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1548459) (lf 1135017065582559304) (lf 1548459) (lf 1548459)) (node (lf 141302345490649) (lf 9076536752677232869390) (lf 141302345490649) (lf 141302345490649)) (lf 3375413)) (node (node (lf 1297089473536073758) (lf 1134993975838097438) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 13758963909) (lf 1130537656821645332) (lf 13758963909) (lf 13758963909)) (node (lf 1908841) (lf 882795691481792544) (lf 1908841) (lf 1908841)) (lf 3309935))) (node (node (node (lf 319495) (lf 1135001675037114412) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 7896125292435443646508) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 1130537662727225452) (lf 1712209) (lf 1712209)) (node (lf 65428660084791) (lf 8781695104366632828964) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 9961593105864873598982) (lf 11275534414) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 65424633159703) (lf 864791189248278582) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622509769) (lf 1153051256106614792) (lf 123709622509769) (lf 123709622509769)) (node (lf 3227913) (lf 1153049061109858372) (lf 3227913) (lf 3227913))) (node (node (lf 118209782145171) (lf 138548666662990) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559213) (lf 1130481580922486792) (lf 12953559213) (lf 12953559213)) (node (lf 1925351) (lf 8560262105793049591822) (lf 1925351) (lf 1925351)) (lf 3522881)) (node (node (lf 99517145063557) (lf 810743601713020974) (lf 99517145063557) (lf 99517145063557)) (node (lf 4899512329) (lf 138003205521440) (lf 4899512329) (lf 4899512329)) (node (lf 16040960235) (lf 1044942872669356064) (lf 16040960235) (lf 16040960235)) (lf 3441021)))) (node (node (node (node (lf 1106053) (lf 98966986489908) (lf 1106053) (lf 1106053)) (node (lf 8486322024707295297670) (lf 112161460961356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668906181) (lf 1130531060959739942) (lf 128107668906181) (lf 128107668906181)) (node (lf 1135037413527748780) (lf 1108015258624950304) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10268778629) (lf 900827140072210486) (lf 10268778629) (lf 10268778629)) (node (lf 167130062766124) (lf 7379517380278345973806) (lf 167130062766124) (lf 167130062766124)) (node (lf 123159329734856) (lf 882780298318970888) (lf 123159329734856) (lf 123159329734856)) (node (lf 1693418338862694456) (lf 8707800042780114944038) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 12013707411) (lf 918829991696367662) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 8265042170506912530496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 137453853360330) (lf 8707745985290935238668) (lf 137453853360330) (lf 137453853360330)) (node (lf 3227927) (lf 1153051260938453072) (lf 3227927) (lf 3227927))) (node (node (lf 119309428007049) (lf 8264916051025648255006) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953575599) (lf 1130511268005314572) (lf 12953575599) (lf 12953575599)) (node (lf 6778560549) (lf 8560262109091584475156) (lf 6778560549) (lf 6778560549)) (lf 3211601))) (node (node (node (lf 2483101701) (lf 774708756708950046) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 8264925065921484406828) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1130517868833275972) (lf 1679437) (lf 1679437)) (node (lf 7584211053) (lf 7674674287159932289060) (lf 7584211053) (lf 7584211053))) (node (node (lf 13624270987) (lf 112163272900684) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864341) (lf 963865983540903982) (lf 64325255864341) (lf 64325255864341)) (node (lf 118761350267028) (lf 7674674271766769500168) (lf 118761350267028) (lf 118761350267028)) (node (lf 1153060609606910140) (lf 9002893914660080746552) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12147925139) (lf 900819991233364022) (lf 12147925139) (lf 12147925139)) (node (lf 106115288604825) (lf 9298167925027583557696) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101321375) (lf 972855590743441422) (lf 15101321375) (lf 15101321375)) (node (lf 3326245) (lf 9076870070726705397868) (lf 3326245) (lf 3326245))) (node (node (lf 86441664369572614550798350) (lf 8265006123018195828766) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 140750441922744) (lf 1130531059349127182) (lf 140750441922744) (lf 140750441922744)) (node (lf 909415) (lf 8560117995003019984918) (lf 909415) (lf 909415)) (lf 3309923))) (node (node (node (lf 13221666949) (lf 810742501865848876) (lf 13221666949) (lf 13221666949)) (node (lf 90673421238057828838834188) (lf 7379562415175108132908) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323533) (lf 1130533263338471512) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980549875) (lf 8560226089090658467876) (lf 16980549875) (lf 16980549875))) (node (node (lf 13758734477) (lf 918821195603345438) (lf 13758734477) (lf 13758734477)) (node (lf 134702322458773) (lf 8265042163909842763828) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108004270019068054) (lf 1153035862943596552) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3195139) (lf 8781587035567761784900) (lf 3195139) (lf 3195139))) (node (node (lf 84023517546408279781031942) (lf 963880281621315656) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 2056383) (lf 9298122895628379537484) (lf 2056383) (lf 2056383)) (node (lf 140752589668568) (lf 1153012773601722382) (lf 140752589668568) (lf 140752589668568)) (lf 3408183)) (node (node (lf 1351843) (lf 9298167906335885885470) (lf 1351843) (lf 1351843)) (node (lf 5839118409) (lf 1130504671606538262) (lf 5839118409) (lf 5839118409)) (node (lf 128108608430249) (lf 1062939679260966944) (lf 128108608430249) (lf 128108608430249)) (lf 3457393))) (node (node (node (lf 10134610055) (lf 878301994572759086) (lf 10134610055) (lf 10134610055)) (node (lf 61026049810471) (lf 963864884029276204) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750412361) (lf 1130537662861443182) (lf 53331750412361) (lf 53331750412361)) (node (lf 135805928259766) (lf 9076861023945032040484) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 11745222791) (lf 138549740634236) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407757334) (lf 7527172402059630149686) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272217) (lf 9002650696090946486284) (lf 15101272217) (lf 15101272217)) (node (lf 3391755) (lf 1153051260133146692) (lf 3391755) (lf 3391755))) (node (node (lf 118209782145159) (lf 123155503775840) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548469) (lf 1130494775062216712) (lf 1548469) (lf 1548469)) (node (lf 1990891) (lf 9076861011850404134926) (lf 1990891) (lf 1990891)) (lf 3227973)) (node (node (lf 8412526037914533249156) (lf 1008901985317683246) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047159881) (lf 138005219033120) (lf 7047159881) (lf 7047159881)) (node (lf 1941613) (lf 140750642249760) (lf 1941613) (lf 1941613)) (lf 3359103)))) (node (node (node (node (lf 1138823) (lf 105564056256576) (lf 1138823) (lf 1138823)) (node (lf 101716168335497) (lf 1135019267558703180) (lf 101716168335497) (lf 101716168335497)) (node (lf 119311039013001) (lf 1130538757541249062) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129856700463) (lf 1108019656671526944) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 11342651529) (lf 100066497790006) (lf 11342651529) (lf 11342651529)) (node (lf 167133284139052) (lf 819750797209681966) (lf 167133284139052) (lf 167133284139052)) (node (lf 14430134419) (lf 6125057697579801018376) (lf 14430134419) (lf 14430134419)) (node (lf 2056435) (lf 8707908129171172032550) (lf 2056435) (lf 2056435))) (node (node (lf 945853788350218387) (lf 95667713081390) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4362543159) (lf 7896125303430559924288) (lf 4362543159) (lf 4362543159)) (node (lf 1826911) (lf 8707800028486463782924) (lf 1826911) (lf 1826911)) (node (lf 3440927) (lf 1153056758496673872) (lf 3440927) (lf 3440927))) (node (node (lf 972878684850667656) (lf 7379481342685233922078) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12819226783) (lf 1130533258238197772) (lf 12819226783) (lf 12819226783)) (node (lf 15638241445) (lf 738672804677025814) (lf 15638241445) (lf 15638241445)) (lf 3424599))) (node (node (node (lf 4630618117) (lf 94569275613228) (lf 4630618117) (lf 4630618117)) (node (lf 15772000427) (lf 7379508371979579588652) (lf 15772000427) (lf 15772000427)) (node (lf 59928551661581) (lf 1130534361507938372) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722695761) (lf 8781478931584518651940) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1207006482449645572) (lf 1135019269370642508) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 93091568025198314593337364) (lf 963865985285799982) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 7674728314962298044424) (lf 1761367) (lf 1761367)) (node (lf 210014640521278) (lf 8707800052675719594040) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 99516071190661) (lf 1008906382290452534) (lf 99516071190661) (lf 99516071190661)) (node (lf 864792845495894168) (lf 9298077857433082495048) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 53332555800657) (lf 6789140487533087719438) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260711) (lf 9076897093423981297774) (lf 3260711) (lf 3260711))) (node (node (lf 104464276177038) (lf 900806794409476126) (lf 104464276177038) (lf 104464276177038)) (node (lf 1728707) (lf 1130494775867523092) (lf 1728707) (lf 1728707)) (node (lf 843815) (lf 7969930271034297679894) (lf 843815) (lf 843815)) (lf 3228009))) (node (node (node (lf 1543577607) (lf 918828892922937388) (lf 1543577607) (lf 1543577607)) (node (lf 130304812884133) (lf 864785693971841068) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062963875027697804) (lf 1130538760896692312) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023543) (lf 9076734923155465437220) (lf 2023543) (lf 2023543))) (node (node (lf 1171471) (lf 86871620059166) (lf 1171471) (lf 1171471)) (node (lf 9002839869819446395028) (lf 9298077846437966217268) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348809) (lf 9002983960264349253640) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293443) (lf 8560262135479863541828) (lf 3293443) (lf 3293443))) (node (node (lf 87421443301511) (lf 112160387219532) (lf 87421443301511) (lf 87421443301511)) (node (lf 1126004373065187498) (lf 117655261069390) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 876645) (lf 7969876223440722624526) (lf 876645) (lf 876645)) (lf 3359035)) (node (node (lf 1351717) (lf 864785697729937452) (lf 1351717) (lf 1351717)) (node (lf 1468220762757857286) (lf 1130534358420930582) (lf 1468220762757857286) (lf 1468220762757857286)) (node (lf 1049465172316979368) (lf 140748494503968) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3408249))) (node (node (node (lf 1122313) (lf 107214061289518) (lf 1122313) (lf 1122313)) (node (lf 105015105872015) (lf 963864885774172204) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843418185) (lf 1130538762775740532) (lf 62127843418185) (lf 62127843418185)) (node (lf 1112522164304265398) (lf 9076897052742051069988) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14026924173) (lf 864785696656195628) (lf 14026924173) (lf 14026924173)) (node (lf 105015777091735) (lf 900819988549009462) (lf 105015777091735) (lf 105015777091735)) (node (lf 761939) (lf 6789140486433576091660) (lf 761939) (lf 761939)) (node (lf 3260685) (lf 8560262142076933308496) (lf 3260685) (lf 3260685))) (node (node (lf 7896026202252887867526) (lf 810740302507048990) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2072765) (lf 1130522262853320712) (lf 2072765) (lf 2072765)) (node (lf 1990819) (lf 738671705165398036) (lf 1990819) (lf 1990819)) (lf 3211591)) (node (node (lf 10847144907794593103878) (lf 963870387090407478) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874309) (lf 936838887815544859) (lf 57729796874309) (lf 57729796874309)) (node (lf 68727060930637) (lf 1071971067906097184) (lf 68727060930637) (lf 68727060930637)) (lf 3473791)))) (node (node (node (node (lf 1204363) (lf 10939990094) (lf 1204363) (lf 1204363)) (node (lf 128105521160357) (lf 1135024765116842070) (lf 128105521160357) (lf 128105521160357)) (node (lf 972891882211803272) (lf 1130522266074546232) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16040935654) (lf 7674593222366639472676) (lf 16040935654) (lf 16040935654))) (node (node (lf 7379454317793297612932) (lf 963877535526600768) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12148170899) (lf 8265006131814288850990) (lf 12148170899) (lf 12148170899)) (node (lf 16443400389) (lf 8707601867903835865096) (lf 16443400389) (lf 16443400389)) (node (lf 1711436585663037500) (lf 9076897053841562697766) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 151736094466066) (lf 900818891721736244) (lf 151736094466066) (lf 151736094466066)) (node (lf 101717107974313) (lf 963875879145553984) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510338079) (lf 8707908114877520871436) (lf 6510338079) (lf 6510338079)) (node (lf 3211553) (lf 8781713147352444665944) (lf 3211553) (lf 3211553))) (node (node (lf 12617678988) (lf 7527082316872943042590) (lf 12617678988) (lf 12617678988)) (node (lf 4362543137) (lf 140754333827084) (lf 4362543137) (lf 4362543137)) (node (lf 16443547845) (lf 7231862349700968775702) (lf 16443547845) (lf 16443547845)) (lf 3318163))) (node (node (node (lf 9463472261) (lf 109962438402120) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 8264952087519248678956) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 1130522267685158992) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577312605488510992464) (lf 7969876235535350530084) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11610988683) (lf 138551552344176) (lf 11610988683) (lf 11610988683)) (node (lf 134702322573461) (lf 819754095744565300) (lf 134702322573461) (lf 134702322573461)) (node (lf 7986667543) (lf 8781532959386884407304) (lf 7986667543) (lf 7986667543)) (node (lf 17249042656) (lf 9076861034940148318264) (lf 17249042656) (lf 17249042656))) (node (node (lf 1482901) (lf 918839887301017664) (lf 1482901) (lf 1482901)) (node (lf 417835) (lf 1135017065582280776) (lf 417835) (lf 417835)) (node (lf 12986944728738600452128) (lf 8560027918612425900046) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3178801)) (node (node (lf 999903581552427150) (lf 9298077834343338311710) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1459208065542299652) (lf 1130522263658627092) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 16577847527) (lf 9076861016248450646038) (lf 16577847527) (lf 16577847527)) (lf 3309933))) (node (node (node (lf 2617368583) (lf 1008900885470511148) (lf 2617368583) (lf 2617368583)) (node (lf 1062944631225090188) (lf 7896107278036934131756) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436465167) (lf 1130537662458789992) (lf 5436465167) (lf 5436465167)) (node (lf 974903) (lf 8781623046772594769956) (lf 974903) (lf 974903))) (node (node (lf 43433863667727) (lf 98967322034228) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339772698647) (lf 1008905280094470196) (lf 31339772698647) (lf 31339772698647)) (node (lf 1549291054346977352) (lf 1153049057083326472) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3547567) (lf 9076770969544670511172) (lf 3547567) (lf 3547567))) (node (node (lf 118207768879239) (lf 1135019266484961356) (lf 118207768879239) (lf 118207768879239)) (node (lf 4094074925) (lf 1008923971792142422) (lf 4094074925) (lf 4094074925)) (node (lf 1925349) (lf 7969930266636251168782) (lf 1925349) (lf 1925349)) (lf 3350935)) (node (node (lf 10773348927598900822020) (lf 963864889532268588) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1646665) (lf 137999715434528) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 1107986671322202144) (lf 1925227) (lf 1925227)) (lf 3219847))) (node (node (node (lf 1188989884648439812) (lf 1135002774548742190) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1071961176664260774) (lf 1135001672419770412) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12396644407632502292552) (lf 7674476113383164837896) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 7986815065) (lf 1153022670817132582) (lf 7986815065) (lf 7986815065))) (node (node (lf 114358739894408) (lf 963864888458526764) (lf 114358739894408) (lf 114358739894408)) (node (lf 100617327796375) (lf 8265105215404137693238) (lf 100617327796375) (lf 100617327796375)) (node (lf 778267) (lf 9002749775282748817420) (lf 778267) (lf 778267)) (node (lf 3244303) (lf 8707908152260916215888) (lf 3244303) (lf 3244303))) (node (node (lf 101715094462613) (lf 963862689837924382) (lf 101715094462613) (lf 101715094462613)) (node (lf 532543) (lf 1130537656016338952) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 6125057704176870785044) (lf 7852597349) (lf 7852597349)) (lf 3342663)) (node (node (lf 96218610196615) (lf 1008911880922333248) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259970569) (lf 1130533259848810532) (lf 57729259970569) (lf 57729259970569)) (node (lf 110016824881924623630630988) (lf 1098997064119549984) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 107212988153886))))))
set_option maxRecDepth 524288 in
private def p33043 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e8c3bb50a38ebe1dfa832c1cd05be051c83281f8a1431e7c39c509f831e06247268d8309760424840509d839a07e484281f705ba395c13384c58b7e13143f7509b839a16dc1f88d3b01021bb4375875f0f3e1dfc39c83d907b607dc23184b904ce394c72b90998b7e19dc262c56f0c51130e26284c30a1d425e7f587b2800f01cc70f85b700de34ec0018001000e09a483b81f703521cec3af877f07b612dc25c801905fa395a84ac3df0101424e13581f6a1230a54147862f047e394472c86a70c16423e21783bea11b162c1e14201840207f420f842509a30f7c20784d0a1170abc09044d19936016c04086ed0ebe1dfc64d805b1c9a422c1ed85b309a1422e72684b909a3395c33786450d123952267c4cf0a061342844c6450b3e15e2843c06507ca12fc83e82db029542161739068a10700bc0158cfaa1030f6c0a482db85b61dea83fc4bb129d41f62d984bf07b541ee3cf86ea861b0614035809e86170c2c1a5830ca0f3164c2ec4fd983963f62834c1cd20d141de0e6826903ee038483ac73520e71f4c37f50718026003c0b8506f801e05ca836c1cd03ee41ae80a807ea0d316b403181f8a0cf073408482df03f2052c832c73705b71f1438842d785b60d1416b50638a5a1532830c1350961417e20581798b2a174a0bac35d06b20d6c521401982f200640ba505d839e01240f4460f89da1532305c60f0abe182a39ec7d10e79416e3608552a0b3168c0f8505786060bf41135055822e009a250c4a10a1d414e2f38620a0a3191432a504f8b3e1952826c52f0379412e1ca8397041d41261c98304a08f04340b950458aba157c31050438ebe1eea0eec1cb006a09340ee5041827e0b5281fc10d014e009a33ac6950d8519c633885690ce9180e30186be9ed33da4287503d825a068a81dc1d12073170c10747698ff61d761a087690eb940de17587f50ea31f6c3a850358956068a819c55d0c4140c6337866d0606132a817c2fd099540b6297854c846b074c11a8026a0573fec040502980b63ffa813c5b90c3d409617081f8a0470e3c1d3502184ce188a80fc5b707b140762e08622a037019c1ed501983a217042bc501783f2405631386e2a0270fb47fc5011842e1704036820aa01f170430f500d84ce1892805c07d0e4f1c9c804c7df0dc91d0e3e98742a00f17340fb90058c4e1eca801c7dd0e7d3fe67f18ff900f940067f5878c9fff0f647fec07d1ff71dd47fcc7dd0dc53fde623867918913f8e0e687310eea07e433183da9fb7166435386051fc611447ed86069feb103c2e94ff38b7217527f8c4ed0d911f663f3868f0db71b6c3ec4fef86ba1a7a7f6c7251fd71f743ba4fe9839607727f3c3610d3d3f962dc85d29fc7166435386070c0a1a9c36083670b32033c22a850d0c4a3e147a88f790466195415d83569fc316041fb83c09fbf1bd43944fdd9bf237cc33f8df09fb71b041b386251f0a3d447bc82330caa0b1c12d4fd98556160c01c81de887710a4288843a9eb70e547ad4fd7878e11527eac19b070e037c0d746518ca2193c2bc44f986c617f435144438f4a1e9c3b2443d887a13e4221479789821e5c38b43b1839e010c2d082c7043a07ba1d7c3b106860eba7e9c6e50da3003436886ce8bdb17b42164fd18a7e1ae47e7cf450f413f362cb82150bad3f2e0e882f9043208327e4c58303b93c162c985d49d730a8c1ab4eb39e0a3acc75a867f1d713c167e48ef70d063c127e4c68b0d023bea7e3c76d07853f1608681768ea71f143a94fc38766073c02880269f831f7c38347c18fba1f027dfcbb30a1d3ef62d1805107993ebe3cf87709eb31f7c393472f8c8a19ca36cc6d90e5d1e663e287988e273ebc38947198c220a0a36ec6dd0e311e2e7ac878a9f77179c30f4fb98b8608327dbc1d1041d3ed608981709f6704340b84fb186e6150a7d7c7f10f413eb609e812d004d3eae2b786549f5308cc1414fa79f4214fa7d2c36907591bd63e986f48e131f1438447bd8fa61ef2357c6950d5d3e8e3ef876c8f2b1fc43ca46dd8dba1e2a7d0c7e30f451e5e36d87969f3f0da40d24f9d8ee21e7c3964f9b8eda1f7c3da4f9986ee06927cbc64d06c21a827cac3650bb93e4e1b483a69f23179c3034f8f8b7e187a7c6c23304fd3e2e2dd85d29f13164c32a85690ba53e1e2ae866e8bbb04fc0d145db8bb615742ee4f858ad215bc30f4f838aba157c30f4f818a4e3d4a3f7c5bf0cdd1f2e3f787f10f951f3e36e87ce9eff1adc7becf450fc13dee29386130d653de61b383a69eef0cac7a04f7583a607541ab4f738632149c1bf86131e7e0e827b8c23304c13dbe0b081929e7f3cfc35c4f6d8cf619e46fe4f6b9ec20e827b4c11503751d263f287489ecf0ed41db850e9ecb0a6c15b4f63853a08cc1b683569ec31f8c3b14f5f86de04cc0d14f5d85360baa7adc15903751eae2c985d28ecf1c94313c7dd0e61189631285670c4d1b7e36f87668d9b1b343d5855a9eb31f443fb4f578c2a3d5629586b89ea7184c35c4f51871e1b027a7c10d004d3d3624984b08fc71f943f14f4b8ec23d263f887129e8f1fe438dc7a70e353d163f887ee8dc31fbc3fb86e10dba1f843c586a309f211927a1c3291e830d941d34f3f8fde1fc43b040d581aa0dcc0d24f3d88e6146c29f4f3b86ee150e09a81a28a83066c28f837d035913d62a184f50a81) (ReplayFast.packedGroup 6 0x61472686830d12395c72a85bb0c8a19bc0b0866ca1c338bc6e4839f1c3e24f407a8d3b04d2243486fc38f074e436e1a3827ca19f387c2db80671c5e420c16f8e5709a216ec39d87310ebe1f743bf871d07b612dc25d8e4d0836433c2ec85610cd9433e6e4841b1c5e0e7c86750d3871a0c141a283a6a19f025c07a84f31a7614d40d581c6a17f00fc0e8821b0b7a083485f8da10606395c868841b219d434618690cf8d06393285fc5bd04360744106820b072642fc20d8e4d0d123c1472a50bf9b92050407a8d3b036e06ac4bd50b98b7a086c850c41321b5425601d81090786052c3b5870b8fba1c2a848c2df03f11d561d9804b0ea9161625384a90b0a38f2847d0ad1fea40960e690248c03178430045e58bca0f6a841c2e720fa3fe62688ff5a1421df23aac45107991d162638176840316dc16e82fd09a2368439d84bb0ebe1dfc1ed40a59c9e080405245858b1639522accffb0101083e02d90ac8403155402d8ff9040242e402d8585218a01f410785591c3d083e2bd8ff51cae016c862807d0dda1d7c3bf907d1b423f2c71781d10dd61e7c3a286e50fbe1db42c2858b1caa1d54107826721a242447f8cfbb1ca51d5672b805b218a01f4376875f0efe41f46d086eb0f3e1d5437287df0eda16147e58e2f218a15ec2e982dd0b1639542bd8e590d4e3fc42b7908f0c093fc635386551fe20a9c1cc831a840316142bd90cf1c9a080470f90bf1c7a0ecc02d857b0ab201f4014908308a242541e645598ab21554375879f0e7207dc133826b20a6394a85fc05b0062162c03e90bf1ca908060e890d303a2393402d80770401433e02d857b0aaa4314814807d0dca1bb437586e30fbe1d7c3cf87dd0d9e1dfc39c870b07b612dc8678e1f217a191486f50cf8af61754862857b219e437e72a858b1feb3fd471e50cf8ab2191433982dd03fa0c0c6d090cf021212a46c145858aaa016c2c28ff98b7a16ec70f8e57217243147fc458580b639442c38e3d0b0a39542528e4d01021bb43af877f215a395c85fc6450aaa1bb4375875f0f3e1dfc39c83db217a12dc25d90bf1c3d1eb63ef87ad0ab53fc63538ff0a1bb074410650db8b2a17627e3c7df1f8d40962da9024a1af1a0c72b40838bce1822040c0810002020a869ce2f043242d617d820ca16712dc25d8da10c8305fc7e240a59c9e1904052420181021bb43af877f2166083410782010ba542ce8568e570b7a16441818da109760f6c2d78e530bce3fcc857c1fd0c45190602d90d31c5e435c70f81cd0b6e42d426881f705ba190486290b90b7642cc85746418b6e073402d90b503ee099c03e90290dca1bb437187df0ebe1f743d6877f1fc6395c2dd90bd0ade19042ad861921b3188c72950b580b642d439850d78b2243562de82190ba9434e02d90c11c9a431403e86e50dda1bac37187df0ebe1e7c3ee87ad0efe1ce48698e1f039a16dc80f84d103ee3f8c16e8e570b7642f4320855b0c3242cc72950d380b6430472690c500fa1b943ef876d0b7a43142c88ff521a542fe33983031b4142be1358e52a01300c41e14bf784760d5a3c4d0090ed91bbe018908c8bc706ac6e440a59ca2393c02d90af218a01f437686eb0ebe1e7c3bf8739014a0b742688e1f0bc638bc17d82f91cae41f46d045e39c9e016c862807d0dd61e7c39c80a505ba134470f85bd0bc616bc729862503fa3e0c2ea45e5896e19b22f1c05b1c9e431403e86ed0ebe1dfc2f18da120fa1bac3cf8739014a0b742688e1f0eaa1b943ef876d07b612dc72b8e4f0b7a0b742f28e550ccf191433645e58bca434418d45e5855e43546c145e380b6431403e86eb0f3e1ce405282dd09a2387c376875f0efe432c72b85b30cba0f6a268c1cd0b6e07e2052c05b218a01f4376875f0efe01dc0528da120fa395c85f8e1f0b6e4332052c6eb0f3e1d1437287df0eda1b8c3ee84d11c5e061c05286671c3e14862de8fca814b1bac3cf87390dda1d7c3bf86e50fbe1b3c3d68bf70b76432c2638e1f0ce605dc0e685b7203e1904083855b07b607dc00685e10bc61794290826908ca1e2408287e501661bbc05244d1a192395c2d98fe30cfa387c72a859321a216f40e8820f04ce0a5414785fb0ba613441e08e3ca1ab129c869c3c31c7943461cf8dc8a19f051c00681a9014203640798d3aa17f16f485f90cd0b5e3e1472950cda1520f6a865c3032193131c33850c5806200b486246679cae16dc0e686e50dda1bac3ef875f0f3e1eb43bf873907b607e40fb866704ce156c2ef85e11ca6431e2dc8628a18b360c85bc4a71c79405e0e682df202e0202857c05b1ca239348608e2f215e387c0e885bd0432083417d90b6a15f393402d85b7217242ec8608e2f05fa16ec02d90af0101430e13481f6a183016c34186890102395c72a86ed0dd616ec2c986450ebe1e7c3bf8739217a387c85f83031b4212ec1ed85af1ca617540fe8624a17f19cc3f784b71ca616bc1ed50bd839a16dc0fc83db05ba12dc33950bb9b4240ae25d902b07b542be2db81cd0dca1bb437587df0ebe1e7c3d6877f0e720f6c0fb84b704ce42ba85cce4d00b642de72b902b215942d63ee86e3010142ce2db81cd0fde19c42b784b70c420f6c13390b18efa42840fb50af8ce615bc32086230ab6178472950ad8b6612e41ed50ab85ba395c854c4b70ce1429e371807ea14b)) (q (ReplayFast.packedGroup 6 0xf127d9c08b1c3e019c7178da121561cdc3e287110e761d7c3bf83d3193616dc00383df1c9e40ac72b830b097e419c1ee8d83031601047d98d3b08c63f947294fb385be001c1ef8e4f0ba615ac2b685b91ca6052c13581071f662422815c00707be3e2c72743d3800e0f7c7278077044a176a045ce2f000e0f7c72781d10b7a1dd4726808b00b6019403083d31936368469d821b061a17641059079008200fc2c882731caa360c16b8cfb1ca2097c157824b14751dd60038e4f07e20f8c64d90b91c79022e7178e4f0eea393c2de8e2f000e0f7c8158da11c9e16f4717800707be022c64d821b2172176483c8e3d0b223954728908b013e010401f8d8305ae33ec157843708b62482845c56109ca19b2045ce2f0116001a3bad0cb1cae1dd42c990f68eeb393c2de800707be176410d8c9b07ce1dd471e47578fe21d5c1a047758eea38ba815ce572056326c10d907921ed40ae00383e71c7a1dd625290f6814b125408b408b87ce431471e80790dca1f7c38384a7094a360c72a81092115001e0528e4f0116001c0368e1f00d234ec13485b700d636840298dc90eea43e472647759a7637246d081ab04d216dc3ba841b119a430448647758bc6427a003ce4f014a022c64d90cf1c3e16dc815877500de34ec02990bd0e621f74371807d218a001c72650bd839a430a3bad0cf1b42387c2db8053217a393425d83db0eea1f743718081193542f664d90c500a601fc37686eb0ebe1e7c3bf873900a6368483e8e570b76433c70f85b7039a07dc85e82670ade09ac86c502b9936022c029902b030e057c0ae817f1c9a360c016807b0dda1d7c3bf90ad21f540ae8678e1f1936022c0298da121da326c2db902b1c9943b6862807f218a36842db86e50dda1bac3ef875f0f3e1db43bf873920fa0f6c72b84b70b7643b426882dd0e5e19cc72a85610bb2103c8468e3ca1db3684376875f0efe41f472b85b707b612dc1938670a19f01c408150c1872e06da046ce5705f619c2045d0c100da387c2db8e2f00d6368402990cf011601b4034806b0836387c7178da105be34ec497826921da2432045c06d00d6023404590f0a19f393425d90cea1e3387c7178da105be43c287fc4bb21fd430664d91011c9a4304717510180a64404039806f1c3e34ec86285b7221144068628e2f00a636848808e1f1c5e3684862805300e234ec6e481ab00f61b9c3e98721220544362c88082a21716bc23183d8a21309a48365107872206da882c1ab22070e7c0e1510180fe405485550ff8b6e433e86790ab85be1342851c6450cdd423e0be809e9f97019c8474fb381d6009a3b8c1ab1a7505866c18e2f1caa0b5c157891e823b019c26840a59c9e029464d816121d2104c71e841b1c9a088c04c8771023a148470f85b700ce33ec01b8fb3066a0cdc1b2819f059242cc72a83db214a42327d9c06705fa428c72b826b215a394c3bb87df0eda423472a85931fe5047672780a51936058487484131c7a1dc467d80370132106c72682231b42019425d8fb30b6e0f6c3bb87df0eda1c1c8468e55023a360c1648f9f0671047601b810902393ece7268da10976393c0528c9b0446387c0e885bd041a0bec26788e88ee305848748099082638f420d8e4d044603d46e48d3b00c23f2c70f85b704d243e46d0877121460cd419b82a72156360c0868fb302ee43f62988391037942ae030803b211a395485583db0eee1f7c3838122a15712dc25c8e570b761cba851c5b7039a0b7417e81fb1cae1cec85190ac8ee316dc0e68d3b00c21dc43b5879f0fba1ce43ba81fb07b642b485550fb8ce2395a87cc061097606ac1ed90810ef2002c3e986ff01c13f2e69d8dc91c9a07442de8fcb041a368417d82f5097606ac26781b711a543d6020803f034143a611185daa1cb1f7c383811ca19f3fd41ed474589a2409416e87451cad1b3e82381770bcb0e5482641619c5e17942bd81610d9e106c8678e4ca1a303948398778a19f1a0c87c8e568d9f38bc2ec85bd0b76387c72b82e121a243c20b0c09b219e368410d8e1f02c21b3a2f2ce2f0bca43a46d090f521ca434287cc5bb0ba94346868808f11c543de33e8e54a1eb33ec717821b1c3e019c36785cf0836104c7268e3d0d121a0c72a8e570c8a43cc3b8876b0f3e1f7439c8775217943ce01b83c28d9f33ec71780970d9e34ec6e4839f127a43cc1a5834303660e344978fb3062a0b4448f50f39c5e37241cf8f9312791b3e2db8067039a09a405181f720ee1ccc39d81a90fbe1d7c367877f07b612dc82381731b06041c019800ca1d338bc0a08065219e43a470f85b705be43c420d8e4d09763fe67fc83daa1af16ec86b50f19b9238bc1cf90ef93ea434c4fc50eda0920e4c875c35104f943a686785e503a216f410585db217238f420d8e4d19f600dc0808065097609ec72985af21cf0f6c7e38776a19f01940a08e2f0436387c0e685b705be07e439d875f0efe0f6c25d8e4d083638bc04b892f1b92434c1cf893ca17f19f472b45e5807e38bc85f90cf1b42179486890e58836393434186891cae39542dd8f04a1c707dc14a9003a0061cc2868c30d21a2393472b86890b7641e472a45e59c3e16dc03381cd1c5e05842e7841b1c9a1a0c3448e571caa19142f284d103ee0b7413590e18fde394a2f2c6450b6e019c39d875f0efe17920b0ce2f21c2) (ReplayFast.packedGroup 6 0x18cc80345e3a00a1732268ce4d000e16ac2528e3d0b0200ec87384b70bc6134416e866321f5178e72684a51c7a001c2c08ff085770114208830c83f30584003808d00da085c8338e57216602340b0821700da001c0c781f907be0f9404f80451c7907e60468161031e085c03690671cae07446c180070b562fe433c8e55094a38f40fc8da1021212fc840908705ba081c19a833706ca0aec1c783571b9209cc3b841f9800e023410b806d20ce395c33c8e55031e07445fc82f9040e083419a83370b820d9415d838f1ca60d5c1398d3b08c6197c499416182c23f120bfc51d1fa10586717800702c20f9485a8e3c82c338bc6c180070b5602342f18da1030a058471e858102fe387c0e686811cae3fc40fc82dd21913fc601d8fb99f8e1cca0bfc08d0bc63684003806b1c5e05fc7f8876d83a20c0c7dc417f800e3fc400385c7098e415c2e1817e82c30234252841102c1178e7178d83011a1db470f806d0bc6360c0848e2f011a001c3b68e1f03a2440c47184111c7a443c72b85c3041a0c046e4839f1f262382881cd831c5e1db470f8e2f09ca440a2f1cd830212050471780070b560234884876d1c3e37242f18d3b0356420425f8e570b86447404d88cca23b074482581b6a123425c2e645e38bc602323b6c00721221a1c3998e550fbe12943b68e3d2237160401d83c2a21f0b8c8434e519ca21732884c0970119436617184bf15e542ee0e882fb0b860822859c67f1c99419e0e89066a16316041e14fc59f8a393284dc1cd03f142460e685ad212140e60e6910b04e242c264dc30302fd1cbe03981d1060640e20bfc0070d0e19cc3228e54811b326c046817f096e1cba7e2d11b000d1cbe00384070b56016c88746eb805a01fa0bfc0071936023420384d50b8e10942d5805b223a05fc70f8229039a282425d84b91b42395c17e8fc51b0600b403f86ed0dd61d7c3cf87bb0e7207dc1358e530b7e1cba7e2c007080e282425c8e570976368417e817f1c3e016c859806f213505fe02d80070b56101c0bf8d83005a01fc86c86ed215a1d7c72b87bb221105fe003840702fe41fc6d0807305f23f120bfc05b000e16ac203817f2175447e25d83daa23b001c046911b8d1638ba849c1cd2125446672b84a90cf23952888c5ad21793f8e2c085a70c661732046ce4d1936016c00383f30b5644440468e1f1fc6326a88bce55222a19e472b511585fa4322889c03100f93f8e00383f30102016c00383f30b561bac371879f0fba1ce47f184d11cae0b7433850b58d0e129472a408d800e16ac64d83f300b6444404650678b8642d2046d1131c5e326c04690671b4102368898e2f1936016c00383f321b241f404651139936016c00383f30b56440c888c4b7221f43641ed51098b860bec397ce510e5e17342bf8e549fe31a0472b4e51800e18e43198ff11ca1440e00386870d02395472b91018c8a43de2e1866ca1e317a4287506780b6001c1f985ab05f2061c03990d907b612dc0bb8107021a360c0169066a1db1ee43cf86eb00f9410e37690430b99438e82186eca1b3001c1f98558a19f18e42e650c58062430e1e187898f1201fa833c07f21ca1b92815c10902950f4e0c483d2893b12742874e4f80c6419a3e4c3df0bb51f0e13485b7039a118c81587c30f921f4c3af87790e6a1c0c1ee81fb0eeb0514073408b897e0f72003c08b0eea326c043800707be176c727502b88c61784317861c8eeb022c02980071c9e0fc472690c5219e40aa045c00707be393c04590c31c9a0fc41f18775193638f470f8223008a42840e680670b6e027c2dc85bb030606247298e571b42360c25c810905ce052c38887c50e6e09ac0fd46fb8fba1bea86bc7d30f85430e00383df1c9e43a486146018496161c21b8600a187393c64d805b218a430c867c5a50b7a16e470f8e53039a09ac0fb90cb8e621f743718078a187326c815ce4f000e0f7c1f3902aa183400c14950bf84ce0a4a855c01f01e5022e0458e2f1c9a393c86b800707be393c72683e3205705e471e4fb3839a438a3a2c18b07a7010404f414f8c3a1cec3af87c88117022c70f85b700ce07347178e4f07a6326c0a78fb30ac615942c88e510e8a34ec13481f70e661cc439a87df0fba1f4c3b6873f0dfe40ac8558d83021a010401380a101ca118c7c18e52a157165471e857b213f00ec1e2502b9b920e7c14785fb05291d167278fb30b2239442ca8e3d0aca158c04583d31936053c0c28e1f1c5e40ac08680410e8a009c07a8733014233ec3ef8037049610dc37980b8a057393c7d985931caa16542ae8561029e022c1e98c9b1c3e38bc00383df217e061403384c709e619cc29a82dd0966134424a873102e61f740d4871d1b920e7c0e34fb381160f4c64d814f030a387c71785b700ce073400383df1c9e3ecc69d826903ee1cec39a875f0fa61dfc37f85d30b7216ec729846307ba039c25b81a9003205cc08983071b920e341c9839f12153ece04583d31936053c0c2800707be393c5fc8fb3021a01042e9856b0ada009c05780e90986411a3a2c0670e893ece04583d31936178e07a81a0829f022c1e98c9b1c3e38bc2db8067000e393c6d082df21561ccc39a87370fbe1f4c3e2876d0dfe1c447d9857b0b2a164471e8e51205634ec13485e320ee039c00583cf029d422e0058146a05703d467d8037086e))) (q (q (ReplayFast.packedGroup 6 0x18f41ec9077a002121283ac05f04d207dc83a80e69ca718f431a8e669c7b001c71e8e5320ee418c18650879fea0472831c311000e34b4080845f20c60f846e384a5094e161416b8dd31aee373c157863b15b141de0038e3d20ed420e22f8269014616dc7e25081a0ea07d283bce531a5a3f3422f8a0720c7086c83b4e53a03e418c0c28e529fc310cc7f04e539a5a117c729507f87d60f8472050779a5a370c030906d8b6e09a47dacfb517f1419e2cd83cc9ca734b46e680610b5618f472950398d0640e2832c63d0c763992831cdcb0d16373280fc3eb1b993f361f48dca9c7b38f4186901f0bb63f3282cc38f1f253f360038fcd140d412e29c8a0aa0731a2c735501f800e3ef472a81010b0a42e47b1c27707d234f47108f631cb91bf607280b70de61bf271ec0071c7a086c80f8097129a117c818cd3f0c7a254a815c0bd004d407e71e821b000e3ef40c283eb07c234fc720845f094a129c73483111b0a0b5c7f84e3d8622001c1138e3d012e25348038fc8a02709dc6938d7f2023387c2db82691f69401e7c18fe49ca33e147dc4e3d800e01ac04b810107d238f427986cf1ca140161348fb29ca30f8418890071a4e34e4252900505ae35142388e50a00f117c802c96508ee03344ab4ff1855e248a7edc5470a1d1b3e08686ce9fab16e47dd4e3d9a7a0e7c22f8e3c9fa30dbc0d24fcd88be34f43458d3e9f93117c22e8d429f8b039483a81f69f7b0fa41f58e5a9f6b1dfc39881f69ec716dc1cf82691cb318ec7d94e578b82082a72ac3e907c238fa729c3d90ef21e44242853509e5394615789289c9b1c240064e3d9c4209a402f85b71f6607dc31d87350e723974839877d01ca0f6405183e119fa161471f4e2f8b6a404a3f8c5c320611f0e02f87c28fcb16b483247df80be41da3eec05920d91dc62d687708fb715f486747d38b5e40e23e8c3f120fd1f1603390fe8f63179c7ed414b8766052a3d7c0552221180631786008f4f016485e47a5876642223cfc06721051e760e58fc8887711ac21d41af833606ba0edc1cb03b507860e581e083b3072c0ec41df8396077a0d8c19b036106b60cd81ac83f707340fd41f5839a07d20fbc1cd03ed1e6e1fd911a8f0f1e9c3d2475f8f4e1e1a381c75f0e051bb63af86ec8daf1e7c36b477d8f3e1df237cc79f0df11e163e887848e971f6c3a547598fca1d6236ac7e50da91e0e3f287828a031fc4280474d8fe21d32391c7c50e451e463e987908e431f4c39046f38fbe1bca365c7dd0d95156e3d8855a8eb71ebc2ad45018f3614023acc79d0a010d063ad83408dab1d641a0400d8daa0032369c6d300191b2e365800c8daf1b5c0064e1f8b6e019c6e4c45f07b13686030910a9b071384831420f87e2083a69dc1d1209533ee0e790589937074480841dd8b1207725fcc067203d17b61da85ec8f7714a47ea4775871e3de23b6c5bd1f9908f60e9823c84170744105420983a20822216c3b5085915060e0854083e3073c0f841ef839e07ba0f5c1cf03d507b60e781ec840f074410346ad8d2a1ab2355c6950d550a960ea82a483d3073c0f446b18d2a1ac21e6c3b307991d56039876c8a4301cc290470787663ef213bc06100ce34d20a5c44d079902361a8834d060d001e3ba814b00ce387c0e880611a760234383806b17f21d540038e2f05f2081c078827704e63ed41ab8337866a0d9419b40078e0e052c03380071c3d1d560a580671c3e023438382170ea91dd60a580671c3e1c1c04681830eab001c717473b82a2009a388c0e9004d09960d480e684bf097c1a382648e0f052c0328da08dff1c443e28700841b179c3024007800e1a2c1068e4c8b0b166c3aa44d187263d8a0fcc21700da074480885c104ea09e40fc4201847e02d20a5c08d000e052c72683ef0d1619fc3428e2f1cae395432486451c3e0804268414b8296001c2c283e5216d1926036821720cd16160a585850dfe387c3248e2f0e0e3684841873b1cad1cfe0d588c08e77001c2d587ba8e631d7c39d4707811a001c03584a91caa19e472b82fd098e190237fc08d0296001c03686ff1c5e085c83391188dff052c324c0070d0e12a472a420d8d02395c2e184c7193507e6106816185e20d5a0a5c0071b0605840fc8e1f02960fbc33f86851cae395432284d1000e0fbc2d582dd05fa368425d902b05b60f6a268c0070fde394c0e685ab04d607dc39d875f0efe43320a5c1f91c3e05840038e4d09a20f7c1f28e3d0b96001c04684a51caa396433c8e57008a0ecc0c78d8317f244546d081090c920b7417990690e6e1f14388814b028e12dc27984990a8e143c08b8dc9035634ec03480af004e15dc2b6866c8c93360c08480070b5639447e887330e761cc439a87df0ebe1f743e987070efe1cfc37f8fc51b060424046818f000e16ac14a839906660a9c3248e530eea34ec07a8cfb023700cc08d477588c61dd41ee4649894a1fbc338864905b213841b886c29fa307340fb8fc584ce09ac2628e529ca341a439b87c50e2242a40a544d182c239340fc8e1f1b0613447288da09f7316fc3364e51800e16ac8418e571f7239542bf87bb8ee2394c2df87bb0ebe1cec84e47bb800e16ac3dd8e509f73420c72b80070b5612943228e3d0b0200ec7dc82dd21c21dc60e687709f73001c2c08fb920d113466c18e4d000e134488b477184d6) (ReplayFast.packedGroup 6 0x1c17b83df1c5235fc69a8dc31a5a14e48708fc9060234fc2098d39200235042188486860319fc34283009b8718f431d86351a7e35048008d429aff0184003845f202238a417b83df203e370c6bf8e230836104c7108e1d0a723964242878f0f1a3e8c7f583d91b4215547139001077a10c47124e59800e18ec31a8e252002389a6bfcdc300c2117c1ef85ab0c7a0f643bb87791f4641cc3c884850a7238842088e1d0b020f0c001803b01c635fc0d48e592025374631d86351ba240c480081ab1b9d40c68008da69ba337440d58da8a03f0bdc1ef894d000d121e2c384870f1e3e8c1de501181320bda800c5b91f893fc60d580e69fc31a0434383018602351a6d5cdab1b593f366e6868b1b893f162c885d49f371e442434f63868e06926d5cda90bda36aa72cc06b208d38a604d82f6929b017c808477b8b0218f42e687b30c4e43320a1c1430da10c062f68d4485ef001c180877b05ee01b44a68e29043640c272ac5cd216e15fc3458d391a8a129469e4d27a0021202097c12f022d33de01b8fe08bdb19147dc42f78ef60c0417b85ed129a176c1118d351a5634dc16f8d2d073e24bc869893c8bdb1dec18088e3129a17b469a494f9f360ef22f6cd3f000e0bdc3bd830119ee3f2469580071a7e040431e85ad00c6253c25d8d3d09e617b48848d39119a42dc0a287b30c4e426a67bc63d0b5a02445fc87791fd61e443d98481216e173421790b51a7125363bd8301129925f624085cd085e42d24a6c00708be25323cdc951221223323bdc301000e1e6c3bd8d3500da33dc85980450436027a3bdc79b000e42cc2ed82f70f3634ac00383010ef642cc67b84a71a4e12946a285b7044634dc16b82af1c9e0f3c491479b86021e6c4be806d043638a604f803f020125f63bd830105ee001c836901f020206ac84e84f32212235a3cdc79b0bb625f270dc0451b3716541e64d9791824424475479b800e117c003897d04460c043bd879b1c360f8470e84a5094e38a416b8ff11afd1e6e4be822305ee365c71e879a9b2f001c17b897d04461dec0808d9720c60b7c02e81ab04d242040734d979b3a44646cd8d9700c216dc2c28269073e39646d344838c76120a6c2c4a703412af6282855092fb001c4be82f720da407c02e82690b6e07dc39a8721035641d423781c492fb0fac71147c384d23f123bdc301000e1f0c3bd83e91a791f0e72a804500da027c10d8fbc8f2716ec2ec477b8ef6001c17b8fbd044639542ca8d85020216141f48e211cba1f0c72f87038b721762241c0e709061c0c3c9477b800e395487a8fcd020216147b1430185ee25f43bd818b031e2af46938d2d1a6e025c042839f21de0c0469f85bd20f2082c86e82d71a8a0e4c1578f9315810c068778d2d1a6e0e7c6958a09223627e434081451a8e27d41808f92a1df34b469b839f1a5634d416f90eea24f06dc1ca8397040d44961b481a2a23725ec88389f8a22b00ec846477ba22a25f417b8007157a34ac69f877b1a7942d62bd83cca0ff368c25c8dac957b25f400380971343117c503497d82020bdc00389a11caa062c88c8cf7157a06ac83f803f012e021485a845f223233dc55e81ab12fa06e428184b2a16b41e42b5856d08be25f40dc91090a0625f40db834b022e009c0608a0f08ea286a850c34303452af61f08dc693430bdc00389a11a5642cc1f48d3d0316063c25290b91a4e34dc6a282d71a6a0abc16f90a11f922af2850c5b921412a4655781451521199e2dd8666934304042c283b3007e001c4d0818b03123f347de90f50b2a0f34094808501823d8c0e880269343040485a89a0957b2af418585bb2143025c85050b58b2a00fc500c0cd0799268688d84a505ee001c0c782d7216a41b480f81ab134204040db8391000e025c84e839f140126861f589a0a24707442e090dd004e0a8408b511b85ee001c88d8194a2430d0c2a1511ba1d23ef288cc3e11b3d445e85283daa22b025c2ed5111967644244da510f88be12ec59c477b80ca12ec2d583db0ef61e6426f85391a59442e1e6859f0961442629781b8a07340e471c867f1c6543ee2dc90a0a1eb0fa47184d8587d2368a4d0ce691b0a117c15789a0a1cf10ac058506d87d6369282bcda503563732809cd9b0356370a71ecd9d0356371236bc6d70e7136061e0855507b133de1f08d388f3716dc83a42f7a1ea0bda367c76f0dea02da23fcf9b216d0bde0038e3d05ee176c10d82231c3634dc2db805f04d2117c0fb906d20ea1cd41f090730f2238b4072859501460f3467b842f08a238d46e2863b21ce3eca17bc06b1c7a001c17b809f061a060c0be8fbd1c6234dc7198dc51b0214e403085ab08be0f643bb87791f461e443cd848508fe38b431b842f20ce38d217bc06b000e38f417b8097020243ec367821708be34da367c00708be3f2469f863d0b56415c27985ed0d9e34e488190128bdb2e9424c84470a1e151c6a444478156111c2f65103a16e160401d90ff9f8e1ed282bcd3d129e12e482b8d46a1f7025c4a642f780d638f40038fbd030a42d410b80072166117c17b5057a0ae19c217bd0b307d6388c2db826920ea06a400c904712220bdc13e83470345439e0e08482a1c341dc5fc50cf8b560f62866c05f222143262d681f6a16f16042e650b587d638ca859c3eb1a7d427631e906507c2161472050898b56)) (q (ReplayFast.packedGroup 6 0x3694825478d87ea06243c64da5895e368e281854c87eb368c1fa8f0c9b473bb40eb80fb1a46097c12388db0136369447c478d9dda00f42c7878d1e1a03e407d8d6f1a46028c1238fe91b2f1ca43cdc6f501691e367908ebf07ea026404b85db0f190fd67768f2107ea368c6df8da901ea35bc70781ab0a72365c04d879a9b53119c77681d71a46097c22d8247086623ea6d1ceed1e42368c6d48d2301ea03ec6b78e0f1e1a0fd429c8dad1d7e370c38f8daa9b8f00f42c783c3055637163b986d903bd370e01e858f1f8d36b60c18eed1e423c341fa806b129a3a642908217083a027a6d5c39f039136a601e858f048e3fa4394872d0dea3ebc6d283c10866369e78680f9016a028c6b74da587c63c826d1c1d7007e02440478d2304be091c46d4d9f80ce36762db90929b0305f40c18ebf0556364a6bfc3fb1a7d35de02f82690b5a3eca6a3c25503d135167868eed0b2a052a6a1c21b1d311c0610e82210e011cae3958709024134fe2c78fe91f3a0f0a69cc63d1e1934de2de85971a6b437410581ef09a207b2696c5a303dd34ae1b383a71a4f0d341304cf78b4607b24fbc04303d125f63438ebe8f4b129c77647018e023c9a3c6c68b1e4d1dee188830b05be27da3a7c6871e651c8e1b781a28e2318f414a47018d163afa37fc03d078519862d6877a8bbf1a1479945578e9e0baa242c0590dd5120e2db806704d611747da447f80760efa19bc5ab07d60f643bc8feb0f221ecc4be430184f617047db42f7821a1c4482342c384f6395a14ac47f19ed051e084814684ef019488f40e781ce0a5469583011a7a12ec00382f704ee404416188e88603001c17b827701ce404414a82c31a562e9420d8d3f060234dc3248d47097e19e46a28d491a7207e47e489608603039c17b800704ee404414a82c306023f24473430188363f8469f42c39a5601941ef821b042e34fc69b85ab0c7a39543d98feb07b23f847e4429581ce0bdc13b9011052a0b0c69e841b1a7e1d546a3806d0d0234dc17c8641066d0b0e3aa8d47097223a214ac0e71a5a09dc17b83df000e086c10b8d3f1a6e16ac31e839f1caa1edc3a1829504ce1cbc3408d4684a70c941d3423d84a617ac11e4265806e10cc240878f0f1a3e8c7f58d80829b01846d0826d21a1039e13b82f7000e053410b864901ce3754132841b0b7a372c33d855684cb117c03083df0c9237542d983d90eee3e8c6e683010cf2372c6e984111b8e160425483c3007635da073c277029a1924030800708be0bdc1ef826508361484073877907b20f5c330907f0976398a073c06d042e16f410582670a4241cc3c8848301ce14e46e8848484cb001c13b814d0c92085c030845f00da0bdc1ef82c30822063c13285c11936437413382f90bbe0f641eb85ab0cc239aa2efc06108be1ddc3bc8fa320e634d40728da51b3e000c8584265800e018422f85df1ce63684136877920e6099469a8dac8bbf117c32e896084cb0be4103801904ce0992161c007029a018422f827705ee0f7c1618e5b0b560f643bc90730906099c1368c9b1cbd120e69a80e71b4606a40c182f900310b0e0038277029a192410b806108be0bdc1ef853921122ff47358d430cf607e47348e6d05860e9404c8338829b09dc17b814d1b8a120c20d821b0b7a372c34485579e0a374a241cdc51b9a1a043438dd52202374a0a6c00708be09dc03682f707be38a42ab841b0b7a104c10590dd04ce0e4c16e87010cae1d5489385df0c2240040a68e3f1b46397469a84310c761bec3c68480829b018422f8539029a38b471a8e3d0862120a0a6c0610d1236ac0d584bb1a6a1bfc0a645df84ce001c22f8283068e0e9c2ef8e311b460e7c0d589aa8bbf3f142ef470185ee0f7c13b8e290aae106c20985bd000e018422f870120021c8c71f8e631cba16cc218863b1a4e0f62391d0010a721c8c71c8e2d1c6a42b4218863b1f361de2391c6890d063c1473b470185ee09dc7148557083601b42de90dd04160e4c003806108be0a0c1a383a70e0238c4731839f0cba2c7a380c3df0a721c0471c8e37215a18d483b4701873e02644a045df88be14e42ef877920e61e4469a84851b5218b46d345df80c236841eb84bb1b51155e714800700c2117c13b806d05ee177c2ab8e33073e1e9473585c30eaa082c82b826701ce1c0439181c28f4b0bdc2088e41000e018422f83df0b6619f41ec8e691cda1de43c887a50f624194732843109011e96003845f00c20bdc1ef85b307b21de48398e6704da039c32e87a520ad155e17b827700da38a42ef8411000e0f7c2ab47a5830a25822efc00708be0f7c2ef90390a72170c3aa820b04ce1e94719839f1afd1e962d5868b21f236722abc06108be16ac31e83d90ef23fac86b87b3216e173471685570afe1a046e18e471c9217b472245df80c2001c22f81d107be10747188e5b0d021a1c2d5863d1cc639841ec85c30f4a17b43bc85df1cbe435c6e14e1da14a36826e1c26d0c3935fe6d290571a6a071c39187009a87117c7338e5320ee36826a0c5670c0934e616183a506710cde10b818f05f20cdc0d1423d815208f269ac05d1fe10c066e68fcd0cfe19246ea42779afe34d400382f704ee0c0469e83df083634fc31e84111a7216dc85b87b31fd6189c0fb826721360b741ed85810ee2350c33190991a8d121e1c883ac8603) (q (ReplayFast.packedGroup 6 0x364c72bc21f0b2e395616281ee81cb0fd46728f2f01ca348c72b8029005e00c40168e6f1dda364c2cb84a71e423954371808107be100c0a58f0c9caf039469183f519ca3cbc02a8e530dc639567f586cb1b4139161568e4481cb0fd46728f2f04da015401580a31ca61b8c37d846301c9394e1fa807919c939261f38eec9c8f163c1e04e458b1a077a71ec45d205138de14e83088d970fd467286cb07ce012c77647378e121cda71ac595081e1762719c2df13e938a61fa8ce5005200bc0f68e6e9c4f16547764dada02a07da6d4c5970bb1351e20a85da9a8b16f42ec47118b5e016c015845d1ffd1b2e1fa8ce507be0fb41f38d448cc301547fe8da085830b046a343f58e2200fc1fa86611d7e063c36585ab0b6e3c9c74c841b0446369e036809e8d971c4401f83f50cc23afc0c786cb1e4e106c11180fb01ea027c1868f0d1ade383c0368dbf08be06ac83a8e988d971c446d686cb00da01a474c8d6f219a189c3d986cf01f63c32365c711007e0fd43308ebf031e1b2c04f821701f603d474c8f0d1ade36161f5894c8d970fd420b84111e1a1b2c77647118e22198475f82171d32369c6df806304463c9c2d6821d1cde348c01a82470f3a1c9431390bd1ade3d643da8dad1b091c466d38dbf1a461c4478680f91ade383c05181ab1b5201b474c8e238b6e1f7a6d4c7111e1a0fd43308ebf031e105c07c8d6f1b4e36fc69183d3013e364c02180b51cdd1c4669183f50cc23afc0c78da91c46027c1ef841108361c447764e239a4601140218eed1cde097c1238e229b53014c03680691d32420c6b74da79a460fd46d482bb1dda369c1ef841708363c34388cf270b561c426d3cd2307ea36a415d8eed006e0c340218e6f04be091c2c78e250e521bd46d38e2388ce10cc22d89da9b53198475f821d0446085c7378f271d32160c2d68e250e4a3d6431387b5219a35bc6c2c0f91e1a1b3e31e83eb0b9919861fa86610836176c3678f0d0cc2088410d80971cde3a647118d6f01ea36a46c283f49c471b3c78686611c52017c1348e0f073e3ecc71185951dda0f844a647c385ae25da367ce271e5e1b3c74c8e2901f603e46918d6f0146017c23187c29c4f1b3c74c83f50cc2106c71485b90bb6174c11080fb01f215ec7378d231ade389402f876721791b3e1fa86610836389a330c3f51e4e1a1c79984a51dda0f9479386611e1a03e43674d81a1220f62367cd6f1e4e3cd41fa86611e1a152c20b86871e6612947768dad01f6348c01b80a3091e10bc36783c08d970fdc31e82951a4642dc3d98feb1b020f6403086ca8cc30fd43438f33094a3bb471483f70c7a0a54691803f216e1edc3a18e331cde16843308e99042607b4707823f073e0a5a330c3f50d0e3ccc2528eed1c520fdc31e82951a4619843654e339c520fd43438f33094a3bb41fb863d216e1ed47ac8fd91c6312a46c94e299c5216ac7934e2987ea106c2db8e991c4f086c2ed4e25806a091c7f44e2387ea106c31a8fe51e5d388601d8dd38556077a6e8c41b008608841864dcd80c60b7c84d4dad87ea16046d5c57f1dda12947994d8188be1b2e07a8d6e8bbf16840f7453986da3dc2200c155022d0fd620085df0d960fd473780431e4231ac110859703de0db469f8e990b6e019c29c83e307d23bb4786870701f203ec2458d6f1a463dc42eb8269014616e4797846301ca2ac483984d70ef20f7229cc3f51cde177c11080430b2e07bc1b686cb0a7235bc03480f5013e383c130834d1eee360475f839f13f136062ef836d07ea3604737453998d60fd47378d3f1d32177c11080430b2e07bc1b686cb04d214e478680fb1ee227aa6a1c06b0306027a29ccc6b07ea39bc69f8e990442165c3658f2108be383c29c90e10c6a175c2dc8f2e9a7f0884021806d1a6d1c062cb81ec8bbf0fd47378f210e020fd473780431e4207b42cb85a10bbe3c9a3cdc5df1e411b2e1fa8e6f00863c841ef809b01321b2c69f8f0d01f203ec20c8d6f1a463c9c051879b03da16842ef479b9dda348c01b83f51cde010c11f8d4303de1684799908d0f361dba6a1c3f51cde0db4130834d1a863606162819e9a87383c75f83a7073e238269fc6cb1dda026404d808907be0fd4737804318d6119c20e8d371d3225346b780f51a46116c21988e48d97104c200cf2707ea39bc79086851e661a2c1d88ebe87eb3c841fa840101f203d47868d23006a091c1f486cb08263c9c2c1863d0f3a16ac4bacf590f6a1732365cf21080203e478680f503ae097c691824707d2276404b8974880335bc2008f0d01f6348c0518247006a075c12f83f5081a1b2c6df806b008a3c840308d3f1e4e386c21780b90de21be4313872d1fd207642aa8d81217a350c04f4d3f87de276404b88f8880335bc1fa8f21080214e4707440180c2117c69f8f2108023c9c1f4894d1a86281a200cf2108024222365cd6f07ea3c8402e86cb1e1a383c29c8d3f08be0fa429c81ab0282444269fc3df08263c9c22f908892eb3c341f488f88d9705046b783f503ae3c8407d840d1a46097c7078247035602d46c986cb012e062475f839f12ea441c4eb46cb918623e40dc91090a62240426b88fe816b028c123803500ba072c08480b50d961bc23c6c05d0df61c2c84580e087eb3bb479083e31c1e3bb4790878d07ea025c04c803d1a7e091c69180fb1e1a) (ReplayFast.packedGroup 6 0xf7c207840b01023c8478686e30976117c7f583d681c3038413a48018b2a25f4072444d81b63c9c1fa8ce51ade0154072803110023ccc2c5844d1d7e38a473780790dca3e8c7ac81df0562364c0c68f2107fa4232714c2191b93165c7f9444d87ea339401880e51ca61b947ac8e45089920061fa8ce5006235bc02a80e50b82036c793880100f6052c6358ebf0dce1c846df91051c1d31ae2c9897d84323fca400c59307be174a3c6c647054909d61fa8ce5005e015403c86e51eb2391479985930dc63fac0ef81d90aaa163c1238eed1a4638f478685d307ea339402a83df1b91052e06d8f271ade03942e0814b04ea113673782cb8b2e0b2a13ac3f519ca015401780790dca1b8c7ac8feb03be15542bd858f1dda174c20583df1cc5052e1fa8ce501b63c9c2908ebf1ade0154072814b1dda00c403c86e51f4609d46c982af05563ccc7378593059708547f9427587ea339401880e503023c841fe83c30af6163c7f982151cdd052e06d8f270a423afc0398c6b1cee39bc070c2ad0556398206dc3f519ca35bc0708fc901b602043728fa31c1e113413a880102960b2a268c1ab0f19052e13a80e50b82082c1338fc907ea339404086e51eb231ac2688e6f0b06077c80f8d230296167c799868705621a1475f8d93031a3c82400c3f50205052e0258fc901ca17040a584090b563c8434590f91d7e1f446df44d18b46014469a427581ca17041fa8ce518d600a401780311cde3bb42d18e2904ea07ba226cfc907ea33946b780810dc63fac02a800f00e636fc2d5827707b23c8422f8f0d089a00bc018802b1cde3bb469185a30812052a226c5ab1f920fd467280810dc63fac0398dbf04ee3c843728fa3089a0b2e8588eec84eb082c26890dc81b7038407285c118d625f473780db00e61f4410590dd1d7e09e413a82ff06ae0fd470780fd073e012412a88e106ca07a206dcfc907ea33946b780550596364c016807d0dca03840728dbf0212200436888e701b2036c46088dd04f206da4becfc907ea33946b780550596364c016807d0dca3d6407080e50b82160c7ec81df0f3a3afc15387d111da0a2446e83350406410a3e8c07305f24372165cfc901c20fd46728d6f01ca170402a8c6b0fa201cc10590dd04f209d417c82ff06ae3afc1658e6f005e160c03e86e51f463d6437f8e451f363bb2165c04d05960dcc0f447d19f9203841fa8ce50fa225f48318029005e00c47378d2d1dd9418e1fa8ce51ade01540708fc91b7e01f437286e71eb21c848318e6f0f3a383c0d588ed051a070a831cfc907ea33946b7805500fa1b947d180e10fa225f4799857f009a07bc2d1905787863bb24becf330afe0a9c81886e51eb2415c0ef897ca0af3ccc1fa8ce5005e25f673782c512f91f466df85c707ea339425584a91e42133c21187d0a09701342d082cf03dd410e6df80e101ca17046b78e0f223a1cfa81cc96508d625ba070c3f519ca038479090431dda11340178e6f042240e475f444d87ea33941f985ab1ade40a422f8f0d08123cd42a5848f089a03f2821c3f519ca0fcc6b780551f8d1bee7d190b081c30fd467283f30b5635bc02a90310dc63fac13b8dbf00e60f6c25b86fb0dca03942e0868b1d7e084417c8e6f1f6e190401782671b264394083800b01c206a40bd5039894a1d3a818c3f50102339280fc5831c493f1e018858121853cbe2d583f3005e160c7f84e639b923c32713c3f519ca0f7c1f38e270bad36ae31280e59e5e03947938e631a463f1c6d58e6f2027160c2d3863312ea38927bbc02b1ce7015403e4dab9e5e039479386331eee3c84739907b0f7236aa7bbce730dc6189c79783f519ca3ddc74c901180b236727bbcf771ce641ec3dc8fc71e5e039479385a7216e1734776857b0afe1a2c0288f331d7e0b1c10881ee9ce70fd4672805b1f8e0fd46728e631ce54006015807c9fff12947904dab9f8e3cbc0728f270b4e173485b8daa9fe3410c03e4fe1805601f43728fcd9eb238927e4c3f507e633927e3c3f519ca03941f98f269cc7039479383f519ca0fcc731472b8e56077a7d9c3f500fa33927cdc4ab1e65398e79780e51e4e169c1fa8ce500b63e6c8148029006200b47768d931cc63c343188d81066e15fc21284a91e653e6e231845d1ade03dc7864f7781ca3c9c3198f2e9cdb1a147904e6381ca3c9c1fa8ce5005e00c40168e6f1dda364c2d18e6b08121e6e255879a9cc339b47994d818b4e18c422e8d809c7b16542058e6a81cb039479783f519ca31ac02d8e3d07be1b2c1f883e71a463c84776802b094e364c73186e50dc63d643138d9d1d3216f40388e771cde091c71281d90b1a0aac7998e611d7d398e1fa8ce51a4600ac03c4e3d9e5e16bc1fa8ce500b6398c77685951c7a3a64135848303ee3c3439c840b20f639ac739c07d0056348a71ece631dda3cbc2d783f519ca016c0728c6b00e239dc7378e73005e38f47864e7780a234da739c595081639ac69183f519ca39bc017807d0dca3d6412f82471c4a07644ec858d04323ccc75f82ab1cdb12ac6c94e6b8096052a731cf2f07ea339402d803100fa1b943718fa30c4e367474c8e691cc639ba734c5bd042a399e2cb85d49cc7163c1e14e61843241e272fc58d1c491e961fa8ce508060fe43d28f209a6f085469b40e581ca35ba72cc3f519ca00a4017802d1cde))))) (q (q (q (ReplayFast.packedGroup 6 0xa6c18a864d1cda1fcc3a487e3056a1a8434f84fb048a1b526e4cdc906d2150c4b94e618cd21ada6e4ca7f1cc217f428a842908ce0da46e481a49cdb0e14731c65f0d6d39861b4854312c939262968e489cb303c48264e5789de153a729c32f075d3926270854e94ff383c2458a6b149a29cc53f8a410a2a149c1c2865f1efe3e5a718c5bd041138a6021809e9c1f0e347078f929c4f025c07e4e0f864a0c8c4764dc9816634e427c4dbf8ebe1faa6d5c38d1f4936a66b38dfd035636ea6c9c42d0a1d34e63f48785087d348e06581a499cb096c645c2370c0931ae25884ad1017013c833431d871a0c747a047c5809a07a23cdc1410cae0c223a9c1fd04f91b2e19185da8d53165c0f5462380b6019c0328c8a87eb01641f885b706010d062c78e24858705f482342a58b2e052e02181ec81cb164c2ca8eea816f015403c40ad8e4e0202014c0e50d5202b405b8029054a16e41fa8ce500fe1b8c31383410c46157c2e940b781ca02b42dc83f502963392014c0b7015a0b0c1fa8ce5005200bc018802d005639647378eed1b26348c75f81cf042a0ecc25380a70d963a6479087c51b7e1c2e0378f4e8d531aa41ef90308d531b8c3138dab06830a9405b80e504ce09ec74c831b8b6e07da180cffd07b50a961fa805b19c902b61fa8ce500b602b20a1c10f054902b61fa8ce5015a00c40168eed1b263c9c253879a815b0fd46728f2707e616ac1a08e6f058602dc0728fb30dca1b8c37386271fd61c2c3a183db18d6050413b8f21015a432474c807104f608440e28ebf05ba1a1c79985a102860644707804d059e0e7c0f88147847e0a3a0a1c0b7028606a40a38e308287202c07988c50142050a0e2c071060102b613383411cde0fd46728f2707e63ecc3718feb0b5631ac13b8f210dd21d4c3738721058602dc0728e0f038a3a64038830104220b7475f8687073e3ccc18d85a1054e3cd40e181a901e6004405380ad020a07c4130854b0d520d9c36441c59e4e16ac1fa8ce507e63ecc3718feb07b631ac313907b0f721b9c390811d028a0712635ce0f016e3c9c2d583f519ca0fcc7d986e31fd60f6c25b8dbf0c4e31ac74c811d05ba4324133880103521b9c390907b0f720712400c06f215605ea0e2c3f519ca3c9c1f985ab0386071414585cd216e15fc77684d9100131ae05b806f068239bc1fa8ce51e4e0fcc7d986e90ea61b9c39086e50de60b0c072830104f6084475f8c6b003e058c0794c6b868239bc1fa8ce51e4e0fcc3438f330b420b7405b806f039e383c1cf831b054e31ac6918049014e03cc7e1802701ee0564210881a98d70e7c0e181a901e60044050820103e10d0679383411a460fd4672805b18d30fcc4bec02f2016407a1a0c3f519ca016c79380b701ee34e479742c3868236a463580e5016e036c74c85b712fa0fd467282c31cde00bc02c807d0dca1b8c7d18f590c4e3fa40fb82891e5e3c9c2079056868336a407280b701b63a642db897d07ea33941618e6f005e01646348f2100fa1b943718f590c4e3fac7f481df023a07dc13b835f05360e0411883410ea20c541754da9858639bc2c18f2701ca15ec7f94c6b98d6176c7934c6b858639bc2c18da918d63c326d4c97d1adf18f45064c6b92fa0fd467282c31cde00bc07280b701b63a6402c807d01ee1b947e68d2292fb0fd467283f31e4e03942dc8e26858703941fa8ce505860f7c1f98f2711bb16e46d447af80621e2484647a580920412161c0e505863724793473f896e0b747fc42c387ea339407280b701b63a6402c873f0f4a364c026904b058a3ccc0f7857f05851e9607280b701b63a642db83f50f4a339239fc0e5016e036c74c85b71d7e0fd4672873f1b261e96016874fa01a1f7239fd04b0e9d0b0e2d190c51dd903862d184091cd5036e03882c2816f1cfc1fa8ce51ade015405b8eed006201f4371862701b6038474c473f87ea339472480b78e7e02dc2538f20816f02dc691873f11ba3c9c71e8f0d0f4a1eba46ec3f519ca101c3d7d03101b63a641fa8ce51ade1b8c31388dd0f5e3c9a46ec6e31fd602dc691873f01b63a646b78e3d1e1a1e9470f40b78e7e02dc79384ab1e6639b4253873e816f35bc1fa8ce500561cfc06d8e99094e3c842db83f1016e102c786845f205102de39f84a71e420fd467283f10b2a35bc051802b009e0f342178f770dca1bcc05b48019ffe3cca3e4c2ab03b11cfe6c9873f1e4e036c74c83f519ca00b46b7876d80aa433439c907b07e601f239fc3f519ca00b406d8e991ade015407285b90b6e42f439c907b00fa052e1f683e71e1a417c77640e18b6e42f206dc3f519ca35bc02a80e501b63c9c0a58ebf1cb208646358f3301c2364c2268dc91cdd11362c682b100f209e639381de81c3036c793814b1d7e09d40708e6e84eb013472b40e181b63c9c0a58ebf043239641fa8ce51ade0154070872d20f61f2403e40e181ca036c793814b1d7e31ac799858d1cb23fa406d8f2702963afc10c80e101ca23b414488dd04f2036c793814b1d7e14846df821901c235bc70781b70e7d052e06d8f2707ea33940a58e6f005e35bc02a8e530dca3d647228f330b263e8c07285c104ea0aac6c985d307be12ac77682cb8b1e1bfa0a5c0db1e4e0b2c07240e181b63c9c1fa8ce51ade03942e08055029636fc2268eed10023afc0708e6f0eda) (ReplayFast.packedGroup 6 0x2b605681dca2d3015c03c5167814602e27f8c05b0c7215f41f985ab1fe145962a5848ea2c716e482f47419eb21d028b0c2f920e1457e2de820a9f7f09ac7df515d813610828adc37d074145664ba879ca2af07f4193822aa2ab166c2cc84aca2a7144c7b586a2a2a3074c0e8827ca29f02bc053850f229b0d240d2514b9f32011c560416b82ca05ac01342cf859e13e28a4c2390505451e1d983b508a5451628890b2a2870e54298816d037545061ca8159036d44fe298815b037144e6298815b0375424e1ca8169036d415e27291388fff07043ff42b3848e0ae2142c2851a460acc84988f89fcf129c22a4b438bd210b2352c087020517761bb86ac89f70dbc2ee42b58a2a34e435242b3856624f4142c2b309f6348c15a8285038229841468b429f8704cc16b434d868e0d0c0ff8fc2850b3f9c52782850bfa0d3227cc5a103e10a16142834d9e762c4a142cb0f149e415c27c846b16150a06142834d050113e627c85110fd21e1421f80b3215913e628884f89ddb0dbc776513d8a223c9c27c50758a4a41d289dc4371d6144e609a84aea26f023413f51358b2e07c215ac2b3056a150c09a84ef06ee06640d09133007e033428190611f9212ba899c6c10a9d0ad67af8f3b056944c60668f9895830ddc0d149f9a0da1e0215ac2b5064e2b0415989f89fcf42c45844ac1856a0c9c5068d23056a0c9c5604ad189de416a15ac2b309f6348c15a8ad1062213bc82d8467091644c41468a45146e296c52e829b0c9a17dc28a84291fce3dfc3f481190f0a0684059843ea2630a345324ad19a4613ec15982b502ea0df4188819b14c62b445a38af7053644ac59a848b019a416c0c681a0a25f03340d04ac1851a276215aca4f15822b8c14d838316222c4c2fc83630622066c32682b51fcd44b629684e90a9944ae32686a5056b1f843f387570e960ad2894c38f04fd447e2898f96a237049488cc497022d1abe1b586aea2230dac35e83ac933b14ac1c5866913390ace85582b2a20b0da412950e59b7a06ac6b54f5587163d52855c3690a853d9635f83ae9eaf0e1c7ab46e18c261b847c04eed8266067a4cbc59d03d90ace27d8d230566254a48fc6bd0d5d1fee28a86a28ed3197c14d87690d6d1d760ff820306690ace4cb895106d2068c08c88f903360e2c144890d071e0e9c18888e306460ca4497891f21ca0d7c14d87f30ff61d743a482410565265e47c89971dda25524cbd0f51296145429589969ddb0dac35e8b4b051224324cec1450d763d1c0d849978bfa0d8c1b486a30fc23d14736892f071a0e9c19188e28e33035c38c41eb8b3a07aa27dc4fb136d23361c68f9289f7348c4c388cd137242ac4d3899709f63bb44ce44fb862217e41b1864d0d3e1f9c3a5897b0646268c27d8f649ddb0ca44bd4997919a26e469189870bf20d8c85589a71dda0e9c1c7838d1346265c3f987e3220a1a8a4cbc65f132d3bb68558369134d265e4cb8eed0c2a1ad2884c1fd04fd441628a81a5019a26ca880c64d1fcd43e62d0859d0d6143d60668f9ea1df189479548cda156269c1b585431199439628e8e62a1c302cc7cc46a58bfa145435250d386ee1aba861c51509f142d60fe832704490ad619f8241056942ce214843ea157348c8558986a1630334856c135034142ae14689b6a14b14b42a8509d8b32020a849c28d12a5424610190489f67148c7d9508b8cba42261bf86b684a70e341294ff98c9a3fe2841c323074d42067a2907f8a3a39b211ac3730196067c0928131010a025c11a8f94a0ef14947a2907587163eca82bc4291615031e0639056a0db3d147a9c52907163d4a831c6150d71415e05f8026a08f078c11250438fc23d14818c52b1cd910e621484389fff1f2c31f4ff985363dfa7ecc1f305d13dfe1b08f7e9f9b0e0c29281450cc606c417587178ea21c5a7e4c59f079908262e082088ebf197c35b875f0d193f0e077827c9f67197435b4f9581963e527cdc7e11f2d3e560cf826104b604c42ce81ee9eff0adc3a587e70d413dde0f182d29eb70d9c5a54f4f81963e62695c0cb1a553d0612285529e6b197432f8af288cb10a42324f3382720b52793c7eb1e431e1c29d4d2386e6348a714c21d1c513c362978f5a9b9319a414d8dc89ddb0e241c589969d7f0dac5a54e59872e396227ac4d909e93a661c586b71cdf3d1c0d74e0f8a4e10a43c54c718c361ae262ac7f316ab1f8c7cb4245848a0d9c691478b8d721e2c23242459f2a091253fcf7d0d411d7e36d87f48e8f1d7c3fc42459c1e123412286bd0e8e2bf457b8e49079e2c023a3c2450d7a3924707824506d61af435686af0b32122c30485670ade19bc1c28b4b0bce1d1c55b8a7716ae2b6c30d82310a4e0d7c14d865f18e11d1e707824506d61af435686af0b32122c30485670ade19bc1c28b4b0bce192c24685230cd229fc3a38c55079e2b445318aa716aa0d7c14d823118e331c46e4c7690d7531565398ad906be0a6c18a82b70232068a53fc6690a46383c122836b0d7a1ab43578599091618242b3856f0cde0e145a5848d0bd21a547a286bb16aa29fc1e78ab294ff19a429183851e8a1aec30d8a7315b208c41af829b09b61d5c62a854514fd2d5659e861b154d2d2e1c783ac94ff153c24d850e848b383c2458a7f1b922bec5a58ad516aa149c12244fb82324492122c38506be)) (q (ReplayFast.packedGroup 6 0x3eca117c65f070a0c5414d819b0a56475c74c87690fea035c11787511fb209f236bc0670dae0c6a38dc39303fa0c8c3a9871b0ff2475c7aa86570c2244da3a9c323071614ac8d081ad01ae05043a98351209149ce18c83a0a4e30a848244dc9870218542918dc8a4df0e1433490371cc13eae2cc8faaa4db0a841ab526b8b2e07ba3cdcf491e8a1e6c1a887188ad3164c2ea85690ca949a62cb825ea4cf0dec1d0471987161c628f7c38323dd49962ae8654a4c73154818471780a234b2175c1450a4a0bac38b81aca4c3164c32a525f876e0ecc2564aff8cbe2bfa92ec37f1f01496e3388ec6a4b314ac1c581aca4af0dc432986b0a3430e2c8d0525588b214242595253a48a010c16852518c163842927c5fd16a1130627b84c0a1cf08e406190e6a49b184406b8280a4970f1c25752498b32181a923c073050139be7aa838b0a5639ba922c2d1247607b2921c59d0c0d2fde34c8bf6a48316442ea87578ace181a172cf4505ca18447aa42e58706066c7a48f4523420b9406b8757045e0a0a0b4c16902c6009a91fd0dd00e609f2172c3850a56475c17281aca47b124c0bb50dd850609f42e090dc8f3714ac1c58f491e8a1e6a91dc2d10b420b521d5c3ab05a548e62ce8f9084df0e047a2874d04de1d5a91bc4311c8d1c1638281209fa73f4c03f52358a1612ba919c52716411e5e292879685932b0416486b08f17149c3c5509182ba4242918c259034d48be2b585710c3d0eae1a583aaa41f195c0a0920ea43b16ec90e866ea45b184c590520d871614ac9068f54a457184c70a4aff8cba2bfa909c38b242548a60dd806f0379489e3f08f451cc1489630d8e12a44716ec33752218a4a0e2c73081452419487e1c48fb2a43b15842ea521b8c362d6290cc06b02ed0bb63a882eca42708cc13e8f8d01ae184490991a0a42f01b486e5215845a089c036903aa4273d1c7aa52118cd20bb2638c35d0d411ad627f86b684df09bc35a412387260a0a08fc52718e100160918005023d483e8eb920d9e8e06b23cdd1d70f3606b2905c37f24151c667aa87192341482e3f087ed23ab47548f8473b82ae1cea830c15101490ba6272849320c109be19f826f05d148263f186a2a40f04ac09d8026a40b1edc2e6504186de4102901c969028a2352900c5650ac60d441a3823905aa0b4c02691ff824e009a8fec1bb1ed205da8fdc5f914d147e614f8026a3ef01c486e51f583c608a28f9c06d040d3dae1bd8f6aa3e31b7c1d051ef828a14940d647fb8bee1fea8f6c2390ea547ae119825c8ebf0e143af4235a3a208d2226c039089909961f08264a3d30f947e3478d80721e328dcc3eb237146762d6919ca2a70d748a951e780b201fa8f2c3f122d946261f891889aff00f46bf4d8187d63602367c5ab0d9d0a561fb82948fcb018c3f2501780b2405a831c38920c546ee2c691baa0af124c82b46a581de1a928a2c46b228945a601691689d3314ac74c4f7786da3dda242c40709091f2601c87c8a17b017c85e51d78a56475a730c3851cc1391e01e8e468637019c18d40e58b220392377c3fd0ddd0b0e03582c285830124160507d80ca41f28f1c39120994716231862f0b5e09b42f0861c857f16748e2410f857e043a67bc05119ed247e1b5891e854b08841524e1b8826386a67dc05119f5477e1c58f491e8a477a8f0c3912271477e29591d7035a195c0a084cca3bb144423c853ea3b714bc72b51d9834606940538faca3af0e2c35b504983fa4122730c5231cc147562958f491e8a06b417186b6a3a7147429e51d181963bb28e7cb930a1d1e5e3cb81aca39b14f48e5cfcf0d6d1d4e1c98752a39306f414251c786a20d140f1825ca38b012412c81f085df16648bc42ed85de0cec1764d3b9a7606ea3c6c2b10241043e087878ca193016486451c38b3a095c0f651c180d604340be8176a37f1a9c8dec54b0d7d46ee15881dea373019c6c045e38bc607da8dbc44b0c0946c61978224a11b163c8464dc58b1e00f46e24fb580ce3ed2846c03d23611f4e03387d29b8b42341588dc4a2fb16dc033862722f946d601e858f1fd146ce10a91a4a3630f047ce8fe8a2eb102c8ba518d88ba46327dac5b71f6946be13390529c43163c71051ad8b6e1e9a7d3cfa70d4546ae2258706a35317047dd51a5809246928d3c45f167146962ce825903d92a46138846313332a444cc472b8b1a0ac439551a38b1e00f4805d00b1fd1468629581aea33f003c079519d8afa17327a5cf4b0741466e80f91998e820a4a388c3ed0e21430613590c11b3939367268120a32f092c31c8292a32b12ec1fa51938c6622aa814c03d0b1e40a41a0519188c621da8b7c59b008a10348b750c78832176a814cf9d078125d680f858312e9002622e843300111e3e2f390c6890316dc814400987c200dc24082650f1e002437980b8a31f16f42ea50cb84b6182a836c059219636727d5cfab0c0d3cf679e906d0f4146362d790289fbf3f7c05c518b8ece3672167c04d059d462602d8ffd041d461e1338743051d45fe2cd917e9e5f016c797518580ce1dc28c1c0a3029b118c0a651818b7e3eea8bfc44b010545f681081f6a2f7016c1ed51798bce40628bbc3b3084545d62cd916ea2e70bec33751718b3610248b7c44b079945b602d807e8db3159c306455b8db2156a8b5c591082a174a393c72700f1) (ReplayFast.packedGroup 6 0x1a5c5e685ab00ca41f41ed83d9182e12dc33b85bf25f94c4e2d593050c4e4ca4989909b26430b74990532b8cd2406a990d3051fd60d2480d84b72382068a989d32904264c147f583db07b212dc97e932126254bf697e8c13174e117407c8c0aa627084c10e9312a653084c10e932906920d3c1d3932b073e025c04d893ca657019c5f0532980ce301a993c06718154c968e48be0a63b1a0433f8c1ea60b1ecc10e821304420d3c1a993051842303c98e86571f961e7c1708307189a2f540c28c2106920d3c1d38be926470e7c496531d8442084c10e87b3260a303c2db806718c24c740fb87390efa406c25b9323264316fc9905323981e31743e98483175e03e462053218d2e19b298fc55d0cd94c761108c610426303c34c826704d64c5462e531b8d321a5c0e783b30b4615e298cc68118754c466328fe318694c2e3ed868718cd4c1634c9305261616ac312826726324c6c7c79310a6371a5c18d87390efa406c25b931b0d023ee461d531b8d0e1f6c2c0868b0d9e1a04728802918ae312463d91bf18ed4c662d586990d2a306c2c090b70d9e18e47c18c1d185a308c98bc6bf0916181298ac5bf0c414c2e34c8697039e0ecc2d185790b7e4c2a989cc0726231a0460b530ba6164c3e345867f18554c2e9858c1f18561294986c679184d4c2e3439307a60e4c263408c56a60f12943408c76a60b0d541a7827f0b564c1461287db0d0e31946379307186e12943458c50a60f160434586cf18a231148df8c74a60b16ac3198fe30b9a15f42bf92ff25f2306c6048c350d16120c6188c3d237e30ba97fc63325fe120c13593030d164c042088aa6a607308c8b78c1ca603313c8b78c3ea5ff301c60a868b094a30327dac26b1f694bf67f58627219a368460952fb98660f9c5bc52f98b0215fc61c52f78b6e42f43b391b4a2ab0dac8aa52f580ce178a979c2491fd14bc61f283ef1a153d3602f82690bc533f61248cfc8e831d0414b459f8b3e3d3269dc2f91a754bbe2dc85c10451022e032808a8bc716b42f14f3386fe144c799417f8c2a05fa7d3c3630bf23e9a976c1bb0509499e18b92668c8f14bc1c881ba80474adc24a8023004a12cc08b85a10ca2191a975c0310b0e0f0a0f0c0390b1a0782974c2492015423e0358041211d4b9e85e91670dea1cd296dc2dd0239275612489d4a007400c66c83e71dc1400e1f183f119890a46033826b1b3a400c1484efda5b63b841f08efca5b70fa496d52e5819a116a971c2dd0c4e0472970c02f00f9406e2db901aa5bf08848d252dd87c63ac296dc3e31da93e7601e8f9c964b0f3c59252d9855a3b4294dd29b21114b5e1f18e2ca5ab184c4b351cb8a3a472a969c0071e2a0ab475d52d1819e097a8e9c03d1c8a3e767ce83c487570d941d549e58bf627928aac6bd0d593d362708f4ca1e34554302869921e13cce1ae91d3239a1e8c3d487e30dbe31c433e83a086430a741908f32a59f1f6463852cd8a6a1b1a939c35924e54b2e28c84d90a794b26038915ea3d3016c8f451e5805e4792932c32724c941860949060823f0e2408f51bb807246ea963c59321a94b160178006a2570d8c8954769870a1da27cac3731f291dee0a0877a85ef01bc17b4e2f80ce38ba7d3c5131f4d2a361c28a8c9ad33a546a6826b1ad1205e0e08816a413482c861440186ba4822093c12708014b0e25282d4a4630db41629230a5834ad465c83e519a1142628484b0a57f0dc4358529ba5361fe28e5d1cb0a7d4af628e9088a5770d2c1a182d2a5730dfc0bf52b7892a04ba95ac3f307ce3b5a959c3f307ca32e2200c49708014ac62c9859705a54abe19486c2a39b14748e6472f8e5e1322952c1cf25494ab626e8b0c853f0324013412f853e04ba955c5650ae618320a5c59d0295100614f84008db3157436c52a98696045a953c09b02054a960e88224a3ff01048ff809ea54710dc52d52a18a2614444df529f88ea44f294ec5130a222c728fccf7523f20d5a94dc7870a7d3a5613682691d294a6606681a4a52f1f8c86147138a3e0df429f8713035d4a560158ff0856b17f41b182b4a527025c08144c189823e5a84ec5dd213a434a831d0631efa1fea948cf7d0d454a3e14d928ca4eb41743e2819e85e30d5c178827ca407480c49b4f918b223e42098c5a10ca903460688131033d49c60c181ba83cf0754011801b02e60c3a04ec227044a02742e94095865a079c04a822485d70a6c1c182ea9f37081c8f98073032113fe27f8f9a81a704c4069526582a649c23afc64d0ebd37261188dc8a49f0c941d750a3828a49ba3cdc3930f353b1e2fc924e856f0d6415b40d381a6068235aca8906262a52137cf450d6a09ba736c35d0d4513fe1b08f4524ea13fc73646459d8e3b14851864524c908be1b0822ea51b08c41af86d4a49f193434f520f86be08ba824c39303fa0e2c2959049241e0c1a8fdcf910bce40ca243c369090d2d4e8fd8b5314fa17ec5b151fba49e17dc8fd524fa49e29ea945c37506ad4a2612d85e7250f167430246478c8e1952909c1fd0726484a942c1fd25070e4c7c652818ada15cc30f47199e923d1438c4f5b8d7e3d6a93fc3591fb1420e1c69082a4eb0a6c93a527d86c21fea93dc1cf03a2089a90dd21b157249e63098ab0a437185490d527787220d9c1d652758cbe09ba7ecc37f24e53a663b087539e8a))) (q (q (ReplayFast.packedGroup 6 0x168c34c8695058e078c6338b9b08a218325eacbd503e924be1638130841f07d486680591b3a083c3dc907b200224bc5ead00d219124be5d9887d81ee2e62107c0591b3a4c6c2d1805103ea022c10f80630d321a5c34a85cf041e16fc632917108963144306868523ea1e9e0988c6e8b9f18e48ce420fa636432413386250b8907d6045821f00c6073c5bc8c0f10fa24bc2e792fd0766014498d85a50b7e31843cf8bd5041e1ce43d38baf207e07d2107c05920f61df4800820f172a038462652fd8116087c0318b79186600c42e7887d181e07d439c907b23cd07d602c81f518c216d484d932b15e71dfc37691e683eb1a6434b85bf0fde18a416e826703e9173e497887d0116087c0318b79181e016462e8d9d0e7241ec2e78c330062479a2e7cc0f00b231746ce873920f640045ca80490efa16c40e783b301c231345fc846304ee2ebc5ea903f0b9d24be43e808b043e018c5bc8c0f00b231044978c5d1b3a18d439c90c120f608fc03e8031005a30cc5e082c519f524be045821f188221f4607892f043e018c97e931b0e7e2bcc63052fd843e018c5bc8c41039e15ac2df8c610f3e2f5457980511c5e40fe037802b005a2e5481f8bc095e72de46208c33006238ba497cc0f129a2eba43ec08b043e018c97d83df0116087c0318b790692168c1f883ed189a31042538e6b034d21be070917104c1173e607805918ba41ac6ce42e18c5e4302045c08b00c608aa045c08b261a018c1a48507069e0d4c28582e10b76173c183886f125e13246e683a909ca21f2497cdcd125e2bcc843c65d18f524be32f8c7a90fb24bc18b893c90df4bf41f883ed1b9a01441aa834906a6316462584a7094a45d471e82d504c233ea170c1cf0b2e022c98686990d2e4c6c2bc886f07ce421c43e82e1264d223e32f888ea64f373460c42e185c24c0e32e8bc690fb0d541a78c17245e09fc43e8c72a10f21bc1f3869706920d3c34a866d0cde12dc16e8bc717b630625e3d087203521be6e68c3c81174c0c986808b00c6073c5bc8597178e4c6c4374bc796de16dc0338355069e0d4c2dd85b9060e2e0413f8b7d204a0b841358739152e393c3be84b70c260f72437cb6f0d321a5c2bc886f17021cfc5e388a9898e19b239fc5b700ce1a5c336873f0cdd21be5b78699069e0d4c32b830710de22a2991c02b005a2e12990c5bf16f94c7633c931d094a309a986cdcd185946f634a91bd26393ed61358fb52613184c553487d84d63ed4309887c90df0d541a7861104d609fc32f886ea607018c2e3822aa1b310dc1e04bcf8cfa1a0c62f84a5189922a630f8b7c8c470ffc88942e3989a0fcc5bb408b86a60d3c18280630a0e142c1158a29115216942e785b909a6022c6e68c7a8117188c1aa834f04fe0d4c1828bcf01164bf417190d917990b8e170879f15ee393c30a8bd681170d541a7827f01162f3460982e3097e393c30a8b008117409417087390efa022c5eb826b1c9f1974549408b85c212fc0458b011c9e1a0c3098bc5094e31425e7c355069e09fc1a98305180e2f3c61282e7097e4c8297ecdcd17b330f41f38b829153073c1a9834f060a018c115859714521a6434b931b0af2141c28584d306a60d3c1828bd911524bf49818b8107ce30ea981c89105c20b9c5e752fd96de0f9c6044bd986a60d3c18283df17b2373460c85070a16134c63d82e1112319744484dcd86920d3c63bc69517b70e9c3604bd9980e2f3c3cf8c2a9153141c28584d306a60d3c182888f115219a46158c1705be2f6a5e3cbc716ee0f9c6184bc787c60fc45b94a298d2e488a031c213043a018c6e68a2918ee2f1c1a9834f060a141c28584cb0ce12f1e021834906a64bf42d184a5094e0b540f892fd094e12942d58353069e0c141ef835506920fac33884b7178e4c0c60e85ef21092f1e3438c15178e393c5ec52fd8b560d4c1a7830507ca2f446048c1b0d0e19c461c84b71c9e12a45dd4c779b9a018c10e92fd18ee0f949844c77894a4c34615868718ed4c36340930ca64309ac549530998761a0460d5305985a1a0463d4b93a61e4082514cdcd00c6087410985070a162e4c98485a326364c1451484c8a60b2e4c98484c7094e4c12984d099030a131c1f28349069e0e9c1a983071876302460d8be305c24c8a5c9c34f06a62e4c18391c125fa061400c930526124c4e1f583e5185d4c26283834f01f206f2982c3df00860d541a483530b460f3425282d503e2033c13085ef22de0fac624868126054bf61f79021a612307a5c9d02121322e4c98d509987ca0fbc6184b938aba28a62df8355069e09fc1ef834907ca0fbc1f58c0d183e30fc6288c3104d645bc7359301074e2f9c1308b93073e092c514502187be1a5c1f283eb0cda010c0c2834906a615742df84f320424c9c6058c45185e18cc25284a721820b5411f81f0a043152c07c848b20421c1c6048c1b17522f8c1cf8d76a10b39ac13050218c6631d26e6c21d04420d241a783a70d2a1b046314063a10a08849828627043a30841098c0f00c62f54990811c80c71a640318dcd05be36742d281f520423172842d3051fd6189c10e8213069e0d4c989830525fa42145e7909917b60b8408e509980ce0c6c80d8d9d04ce12dc84c8bd6a10b16b434c80631b9a42140fb8d9d184a30ac1339314a5fb084c1a9834f043a4c4c18293051fd6) (ReplayFast.packedGroup 6 0x444e02d9112a3ff41a461951bda3d248ec8de867901c247fa8ded1bd23d149d60218417061948ee5d08c630cae473c3d393048b9f31e461e85cf179539560268e54a3ff1e9c62951f597ae314a8f4cba1189a038463151bd8cae46f498251cf98c6453633c8c7897432e8420a850b095a2f5e031904b24692e861a48ba101ee06925d1c61b0c2a2cf25d0c50700c6165c381834f000a47241aa828317da2e8c136846315451bde37b83ed07ce30ba37bcb7507c22dca002c00507be018c2ed42e187da2ef46058c45005a41b2070c54b01c1073602c82e081c31a5435f40bb80c6143422a91a508a500165d081cd07be018c97d8b7919ee1c5c38383f107da08fc153842f05c6310407084a7172a2f0499180bb000a1c2437b4ba1839a2eb41ef8ba10e0d2eb61f983e516e52e8606a80630692068c09f927493330fac1f98b74839b07340428ffb17424c4c035806d00d2007434c8697039e2eb41528597047e26642bc4ba19ff607340318cf7263608fc034806d00d602144ccc34f06aa09f4312914d13322f345e98ba117ae117c31a8269156526661a7835504fa18944cc8c0b174e304c22f863504da2aca4ccc5070c4a0d3c0df899917562ecc8dbc635233b09ac22e8ab293331894283834f06a6142c134917f18ba31142dd845f061e134c4cc517f84d2118c488514d87d62eac605805f188943de031886f19ed3fee07d914c839b010c1ef8063013e07342b18f9b83da47440f74bad98660f8462041cd87be018c021809f06aa14341a48353039a1b5c5d6917f1ff61c5a5d6c06307be14341aa81cd0dae43dc3a2834903451b5e07d80f901610736031804307be027c34c83550a1a1a5c1a48507069e0d4c28581cf004e041c84d917f01f603e485791ff022e060c0a992532476437413085791f3645bc84c919d189a473c6188bad181a16e474a80370146073436b519d87c62e3c5d48c09177600cc05181cd04d21b5a8bfc3df00c6143487b8cf70e0e033c22b85db0bde45fc1f483ef188145fe62683eb260143de87b83e307c230fa87bcc2f07d230c2857c06306aa0d240f481ef0b3a098284dc30d0e8a045a7fdc4a51ff541a6340867918361e9c61c4c6f98e619e4637503f96ee12945bfc67916fd400661f8c5101f22eb4606805f8c66017c8604ffb8e8a063c16a4dcd8e6207ea615c26d14612d9e6138685183d04c66108c1b177218dc881408b983630cc3438c3880c704c4031808b042237345c1492f8b821a6422f862904f62d9a107c4a7258504c60458211042a018c1a48353041e04c41f883ed25f6313462084a5094e0b544974c1586920d3c2a583a70ce92f4634c900e8263022c10a820f0d321a5c09885a50b6616bc6308c5d215e19ba5e7cffb07ad04c604582150422083c610805b026216842d18c5f186619f40188bd08263022c10a8211041e308402d8bcf186600c40988c5f0cfa2f4663081f5096e0c02098c0310116085434c86970d2a04c40f1807f0dca3e8c97583bf18b610bc3064bcf811608541088c212636170c5e78c60841f022c107931b0b862f44343868b260d2f46045820f2636170c108931d1855083e0458211261a47a41074b698dca15667d18bd4841f0fcc2d5855922f612dc04583f3041e2f4498c86d98d2e170c1818676841f12dc34b907d21ee30ea0fac69721ed022e03181f5041e2dbc04591e91811022e98d805100c6083c5b7808b03ea087c02d8409181a1b642128c0b0c7a0cdc22e8c130b7e19fc60b46d9841e022c0fa806316de102460686d9005a2edc255868518291b66107808b03ea018c5b78409181a4c6c10f86970d2a3fc4608844b0d0a1b6460a91f5026110262d18b691816102473591ab17164a546084b698f4e30542bf83f300b61b3c3dc907b00fa00b42538bb68b9f0f9488a420f8b9e1ecc31380630116083c0fa87a716fe19e45c0900105ba0bf48348b68a0031a5c3f78d9f16f9173e031808b041e07d42d686950b9e2dcc2d18b910f4e2dfc2bf86850b9a2ddc5c183eb16ea152c957892e97231a6434a863d0c722dd48db8b7a8b9f018c045820f03ea173c5bf867917022e0c1f286970d2a3f8c5be86c106461fba2e7c7a70115083e04587a703ea083c31387b307e62e442e7873920f6016480086990d2a4be481f86791736426c633503f83ea083c31387b307e601640458b910ee2173c39c907b20021df480d84b7207e45fc33885bf063e4c4415f8b98a2ff1a6434a8029173a426e12c9242a07f1a6430f873f18e52e4604581f5041e1ce483d86270f660fcc3d3877d203612dc02c90010b9e2e443428b9b207e426a5c8c1f50a1a141c285917f1722313c15f91cea2ff4c6c0fa808b043e0c7c0f1903f0ce215fc33c85c50d9e00a48bf8c48972324bc5c886cf0afe2e6c84dc2bf18cd2e4662182bf17212f562c083ff2011083e0fa83f3041d24be67d886f80a20d541a4886e841f022c34b8695125e07d410792f900b236742d6909b05ba43241338bd50cf246740188bc5a3ce2f14372519d8d2e30ec3f78c3697ab18946374bc59f4640223d3c6970d2a24ba107c05903ea16b40458d9d041e2f54622863d0f4e0b1c1628c6f178a15fc01690e38b9a438c8f347a780b236742d6909b05ba1e9c639808121531b8c7f590a920351e9e02c8d9d0d2e1a5433c87a6a07f)) (q (ReplayFast.packedGroup 6 0x189c806831a8fb7022c2d1806300564c8c72a87da9097022c98d85bf00c61c5c5c0868116e20b1c5bf484980c6022c67b85ef06aa0d24130808b00c6032c67b484587621e9a3e2c7c519ed210e22f845d17651f6e5ca8b9d0d022e323e2c0cf0e0d1e9e72a84b08ccb16b431e90e28c6f09ac3ee462d8e8a12ca2f8c18f013d173e07c91c917d90f0e07c9324877f1a6481341318d320d541a7861f0c4a170413e40bb8c6a22e2045c5cf017600140318699077e30bc0988bbb20960f0c61985ab25f2022c5c791a5186a18dc2e687b30f6e3fac3a185f11caa0b142ae87c5047e0a4c133862d08ba18a461b462d97f2433c6048053041517c65f18349069e1a5460d83a713f517b6030845f219d022e05983c300c60efc0988bbb2096013485782c501150f0e1df85cf01761a6434a85970786181461a4131877e018c1a48119026230d48d281a68263173c1df8c2f000a018c1e18c330c6e28341df83c3186616ac00285cf185e10842f6855d0b4217c461d81310e7e3022098cc39186604643248687026117c61df83c323fd17b61e183bf186617b48348c3a8bdb0efc1e18c330afa173c61786990d2e073c2f685790b8616fc60491b9186d17b62e783c3077e30cc617863700c621221e1c3bf0b9e02ec03186990d2e1a540e78597078630ec2dd8579109621142fb88488787018c00283bf0b2e463c32f865d178e30221dfc5cf0176001403186990d2e1a540e783bf007617b42c386650b2e0f0c2188a17108a210c1e085790ed616942dc85bb142a18b42f88c730cb21b321e1c6650b2e17b42c383bf007604642e7800500c648d41e1876b0ee63fac376916d16ea010c20d830d0f262f4c83e8c488ccb0efc08c850b0cca168425946658bda161c1df803b0b9e02ec00280630d321a5c34a81cf0f4e31042188a17108a210c1e08a150be215e43b5862d0b4a189c62e86cd203216fc6078c610cca04723d3c5ab0bda0efc0028639220517b62e780bb0d321a542f69287188517b61df8119246a0efc08c85cf01760014031850b096616843d385ed0fb6138c2708a05940a282c2358a068fb7001403187db141e197450484ed143a11ac50c4a0f8cba28423edc5a10d321a543028c5b0cce00a22f6c6990d2a16ac88186310c0a31b46118c650d7e1a046c185ed00510efe2e780bb000a018c28587db209612b48048b85006e10cc5028845077e138c276876b1f46284450986270f6a19746339041177a16ac14a8473141d410634c86970d2a073c2cb85790b7618140144c67800a319c8208bbd98c207d433892db181d2e1680480630fb6412c28584ad0b9e02ec0028695177a43145c28431140a0ef42768fa30f6a319c35f8c6298cf16ac31b90b6970b018c8258bbd218a001434c8b851caa0b142ae859d0f8a316c11f863d0d9e1ed43db8fa30e860f0c0008d8118ca42fc3144b8580c6412c5cd8bbd18ce46945c24c6798461a1c62d4b9b80c6319c8d28b9aa18b16042c58c5e977b018c825804d24d604e482090d9177a43148d2858b18cd436600280630836238a862c00500c62ef48d28b7b00b64312820c597000a018c34c86970d2a073c2188a05108a138c2768579142216ec32e86bf18f5402603187db209601342e783532012310413a904124d5402603187db2096173c28584ad01762f2462185ab00c6412c623858b000a18e42e687b51f4640245ba90d9058a348c3e250d99792018c82580050a0e0d3c86c8c41083637449768be4a1b330746218349069e1a542d5930b0c721edc3a183a717ca27ee1cf8a0313f617f414b4c27806e43625e4c6990d2a4a1a5e0c48318c92ef62cb86990d2a18145cb4b85971a2e6c3438b948fb7173c5de8b8501760014031850b096648d42d08bc90fb62f025c2c063086210cc5e191a517092f2650284e31422199c32e8bc88fb71a6434a85ab0fb62e1414a86370c0a2f0a3edc581000a018c8d28bc30862253c3ed4bd78d0a309a2e7c5cf09aa2f5c2e784d50a1612b2728c0fb0349309e3458c26983f12e460b4c1580da0be407c8bcda1ba47ca2e7c5cf179a47a460a8687183d30568f48bcd0b9e39442e78c149ca31a1c6164bcda3d22f342c0857d25f230c461a91bf18791bae02d86ea979b47d400280630a0e0d3c5e6904b01c230f45e5803b07861dcc37686231706105c93a8dcda5da2fc2311c05b0c45173e72887a70b9e2f360708c788b9f39448de85cf01c231ea5dbcff100512e8634b85c322e5173e7288ba1000a1a6434b80e1252a48ec2d585cf0cda19bc25b84c705ba0bec5db8067255e406c310877f04ce37325dbcc09176e2f3488a8065222d173e72880e10b8630642df8e510f4e00145d080e1252a48ec95782dd0ce212dc2e7901aa55f39443d380e12586019c00292af219e173e2e78776a587173c39952af80ce39443d392f90b56038400281fb255e17343da85cf9f46173a957c61718e948ee6198bc1222a1dac3138feb255e16942e185bf181e3174033901b17f212dc91d8670a55f1a5c336866f096e0bec80d8c0ea52b00140318e55058a06342ae833505f61cfc60c4e51a37a2e8400280630d2e141c2858c4d1862315c2d587a718a639445df8e550aba19b4817866e9ca31a5c28585070fe2303403391150ed6189c7f58bf9203612dc728867118a248ee16e861b03f5) (q (ReplayFast.packedGroup 6 0x3bec16bc4bf12fd0af603281cb1b1a358477b803902120f8c25d81491d961c3438785851f821b4486b8eff0f1a02848e28f031e02127c891412382460652071c58925e500360118135013203d401f80fb001a0c340c1848507d20fac1f08ed71b1e3af42c28039073e3c6431d858904921d04979400d8046072c09a809900da03d401f912707d60af40c780e7014202fc1f0800d01c6019416d81ab1bba0b5c6bc42db8396354c69482d7855600e40848e4c81c7075c6ba8daf1b660aac252858505ae27546de400d83ae038c0068daf1b660aac25287c281c7075c6c48d87094a0b5c6c882ad12ed003603281cb0072042436986d1001a41cc3868709029204841e782ab01c6354a15ec3eb004604d407a80fb032a1924242871707d2359c6c78dbb1e3a018422f8109097e16cc0a482db07b9039e03681d1004e125484d912306960d441508283040d008e01183eb004604d404c803f01f6001c073830d0306048e3aa8eb281cf02643e2806d03a200fc07d855f0b4212d40c783e51d4a1a1c7684023826a026403681d101ea00fc07d80231be6001c6c68d610f8a3b2c01d80e7030a063c2af8db91d6a15742d08109242e082c78182dd04ce0abc268870481cf3b2c1f18ef68047026407a80fb01ce008c3e28183007e0264186806d000a04d40e880fb096a177c15e82cd0ca6491405f8251018e47e40a982071ea23bf2011c13500da074401f855f0b46168425a818f00da00fc0e8855f0aba082c2d181350046048a2afc1ed03de4adc063412380da074407a81230466031c14184952551048e036803f03da41742ae92010246485a011c03f000a01b42e08d350abe158490b820b072604d40ca84e503a2008c063905d0cda38da073c0e709ca3ef238bc5c307d20fac6d445c38b4a06ac6b083ef1abd16966dc83ef1b6d121616a842587d20fbc6f94411875e0e9c1b586be85ab34bc6f88dfd05aa0fac84b85ec85ab37f4107c5830d9d033e2db83ed202d022e2f390330c09018e51085cb1415001610780cf000a30fc045931b00c61c5c2088c1d058e311c342867b05a91046341868b05ab31242dd8c40800b018c04585a319ee0d541a4841101160b5421280630e2e0b1c825931b000a103420584850116102c2e184250d2a1afc2d245c380c60014045871705aa412c163842509161c1c205840d26360d241a78695090a2f6c2d24485977230845b8930f0b86301c50784848e2330b42d2c68b18c51096212848b00c60b54825820f177e022c38b82c7263616940028707081a102c5bb8c4d179200b402d8c4f00fe15f483d87b9172617342df862b18a11096107869508490b5610780630116168c28587a705a9109635f8c5885ab083c045842508160b545b38c2085ab022c212840b041e1c4410782d48e231a1c5eb8c5285ab0b5462f442580c6022c1a485a319ee0d54208d1ab21090b563448c4c841f0b54031808b0e2e0d241a9820e85ab033c045931b00c61c5c16382d50b8610447fb90f701151046045931b05aa16f4067806319ee21bc62042d5819e022c0318cf710de0b546208409881e176a16ac2d5019e018c0458cf710de312438b82c70cf2311a16ac06301161c5c163808b263616fc2dd80cf00c633dc002886f188e302c6208c450afe4612067c08b00c61c5c67b805106920d4c2338409084a104425284a70e0e0b540c7809f00d2033c080442581164c6c3a785c30b7e1c442128409109200143ed8c07090630923edc355069e09fc345868725fe31423a7c4250e224c3c21290210e23102404585a300c6142c42245c598e612e462844258812212404580630e2e33dc212841318b648c4204808b084a104c2088c4d263600142e28c20884b1024045931b00c61c5c0288005084a1c4409c809f00d204c44218a068e230d241a982d5094a176c6108c4d0b8b171460785c30d0631822e2cfcb090631842df8c5c884b022c20480630b4601441aa834f0a160ec472a84b1031e027c034806d04fa04c42ed8c0f175e45fc62e440988ce022c98d85a307661a6434b84090b7a40642e2874f084a018c0028d6f0e211d3e2e2808b263610242e1869907661a5c2d190190b7a1f6c388874f18e61a04612474f8e22022c252874e8fb7018c04585a30e2e0b1c2e2869907661a5c2049019263616f43ed87119092018c62d8c5d234a1c445ca47db8b8a022c98d84090b861a641d986970b464064637874f80b621243888d810afe2e6a2e2c4671092018c5bd91a502091026045931b0b4610242e28b910c6a2de42dc8b7c8b8b1024424808b26360014031863d0c6a171462e8c6513f6304a2e2c08b2636169400280630b72316c60791a5172a00ac3a7440981164c6c20485c51092018c42585b90b7e316c6078c61234a1f6c717484b90962124045931b00c600142418c6518ba27ee8d285bb13f631cc0158e2e8b8b0d541a78b6f16f216e413f919d16f9102600284090b8a2dbc2418b7c8b8b171c045931b0b8a2124031800500b6212c507807d005627ec8d28bc0941f1b8c97190a893f7120c5cc484b9092018c6088c13234a1c445c544098b8e2124045931b00c616fc42589fb1822305c8d287db231230342048681180d27ee045931b0b7e2124507800513f6479a507c5c70116168c031802d0fb646940148bc30d02395461149fb8dc6) (ReplayFast.packedGroup 6 0x209a05ad0ab016a041c10080b50976153c2d0c3b5076e143c34a86c0897714b42d0889e85eb113c304420189ba22820a4c1070b860f8c36940b5820e1e9c05a85c30da502d608383ef0f4e0f7c2b58563076602d42e9839f1bcd02d617a80fb01f2041c1f787a70eaa0ecc05a809702921dd410b8c331bce35646868e850d02028c2db87df0382209a0a4c0fb01f20f7c2b583b30e1e341c6a8822104361eac96b8e7d1d5e16dc85e87671cbd02d608383df0ad6158c05a85d70e1d02d600a801d05ea0f7c07d80f9020e0fbc3d3856307661dd46a183d31bce35646868db31b12018405184bb0356042405a80330292390438681ed0de608023d3c3e3020d1dd617a82230f4d1d563ba81070f1a1d543d3c3df05ea00741e9856b076641e425a4775820e0bd43ba82230f1b0ecc3c64775820e1d563aa839f0ee91e361f183ef1dcd1dd608383b307c637ba3aac3b325b91c3e1d983e307de3aa2369c3b307de0fa476541078766041c2e186d2820f170c0834709849246d237ec24925ed041e1d986fd05ea1c3c1f28ed901f6041c31c870904be2192387c70f0dfa359c78c922f1e36118c31788b88e9f14bc2874735872e44e2387c0f905e9053e2d7814e8dfb0bd407d86fd0e9e15c42b585c30c3e3c6a37ec74f0e6a10bc38782f50766184407c86fd0442086c14087551aae33b469e8d4d0682019c8c547558c22118c74a88768dfb0ecc68c8ed71ace00dc03080a308c609b437e474f87ca0bd42b8856b07661d3c30f8eda8e9f0ecc31980f91aae1d0623188b88e6b15c42b187178c123d3c302470f802a1c3c00e856305ea0f7c7cd809e8e1f0f7c2b585630bb20bd41d986d301f603e438783e525e238fc6ab80350146091c6cb901e8e1f0ecc76b8e5b1a32359c01e80a3048e365c1a0470987661c241f292f104963b62384ce5b04923c62382c2471a351b4e3698ec907ca3bda369c3eb07c23b5a17ac3b305ea170c368c3f125691a8e1f183ef197516861e7889c85eb0ecc1ef856b0ac60bd495985d319a10bd61f185630ad60f7c1d98cb907de174c65d42d7872e06f2054c2f5015213b417a85a1015302a42b8856b11560b5c30f88a70c2637da16bc0a911560ed41db86a305ae143a351c52f114e20c422f845d1cdd0bd624680a90ae215ac45582f50d02229c30f922a85eb123405488ab05af229c2b8856b0c3e184c5f640a985ae02a41f285c317d102a617a83b5076e1a047ed85c301511a061da83b70a92143a17ac2d70d020f8c17a8e0285af0b5c1d98be31bde0fa425c8de4829f019c135814f1b391a061d983e11bdd170e1ef85a58ad6158c2e942f585ea2f9425c8dfa8b4315ac2b183b3083a157e257841e85af157c16b83b30a922f8c7b3455f8766378a25cc5471ecd12be04d85d4893f127c45784791171127e235847311650bd62a5854517e23d9a16bc3b31bdd0a5e2c083ff1789094e31990c083d31624974416185ea05820acc55d0ace18220a5c06d07a5051e02b92e0820f16ac021849f020e0f7c1f58ec901f603e46858de51aae051c74182531d4e0e7c0ac814b03d207b476c855d0496485c18e89d684a701b46ab8de51a8619246d891271dbe133c0d582d682b3010c036809f1aae3794188839f02b236c489381ab12f20d9c3ba825323e505663aa86811dbd051e051804304d243343ef873503561d0c6d891971a863b647538997073e051a083c49f0086171c0e781591d92107442084af00d203d404f8de5050a06a4074873b140e009c6d8845d020e3b6c06d8e830fca3a9c1d88edd0afe0a5c77681e8895f171c0ac841d1d92127c4d08d56893f084c741849f1a1603d407d8d571b0a3b2224fc21d1d4e084c741849f07d63b2407c8de51aae0e7c2e58d76893f02cc1098e83043a3a9c04d81591d92120c76d86811dbe460476c845b049615f421a829714b505662d580fb01f2342c6f28d5701460564109809b1d060a140d487de82b303ec68580f91aae460c76d80a300c237942d5804302b2022424f84af1d0609a486687df0e6a1ce40d587430efa36c48cb83db1db212dc8e182c3033d12be61885c11a6a082c2bd859d04ce3b648cb86390e86481224fcd57186206a43ef8f831d06170469a41599aae379414281a90fbe3a0c2e0806d242e027c0ac911c852f171c021823f1d921074367863d0f661edc7f587430bda0a5c6ab80691bca0e7c753821d108208d404f448580b600bc80544258b0617321eec2a70ca90d2e1b48b4a8643194c19042db86c617e428986a285ab10cc81442bd8b0e309a103c6f50ede0f12091c717015310946fe83eb1be1008e25d84b91b31003604c806d01ea03ec09a800d004602a40c19127050a048c16a8dcb0f8a0ec425a412381f6003401180a90c92060c04c806d01ea449c1428fdd099e01b4091806d224e0a146cc910f1a65048e8938285097219fc8d38d308153008c0068135013201b407a803f01f606543aa80a9050a048c6f88df90d06376a054c1d10e7645040548207072e4372091c099004604d40ca800d00da074401f80fb050a25ec09180c1004e054c0aa89f524422822091ca050a9a140c073d10b095d008e09a809901ea00fc073400d826a026407a803f01f6008c006812301cf061405e80e6824701b401f81230c92060c89384850b86133c2d282bd07de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b0c4148613104105b627d816c805700ac0f6416d803a206418c8810805713b40834015803a005427d8338802b00741da801503da1b4c3604015876a0d941ef83b70f8610842448415093e15c42b1801519be00ac7cc860519ce348c25d402b81ee321c3198740802b158c00a83b302da00c4015802d005e34546c58e4b01960b140f8416d80b616bc2b58575076601f437286e31f463fac1ed84b70cda12bc77a866302d912be2b8856325d62f5438b8f28893f48bc1d98f2b19d63bc402d8fc6884348bc2b183b30842435410f84af1e261edc24f44af820a12bc066849e895f333c74992c520d90ede1da848d0a5e15421dac36507be48bc2b8856307660ed41db87c3091a108486a8d230f6e182486984bb1e623c3c2418e9a876f0f7c00e922f07661ffc70a8def192a00c402d807d231a41ec6fd87b9082a3f8c70543b586ca00741da87c30a8e16821dac01d25990d961ef91770432087c083922f076607b41b288291042184c74e8ceb1cea3bc4033828d23450d9600e881883db1b1c00ecd23003905b632b865d02d905fe1c4817e82e33cdc1358e9e8177032c12d40258abe41fa00ec01d07660edc0128843095900961da8f6721ea00740f680bb0f86145c855846709aa2074404913d105500760f683b51ece43d41b485710ac602ec30486b106ca42ac2b58ac109523e7c07b80fb22ee175400e8531095e15ac2ba866f02e1007605d8025003a14cc1c8910708220c8c0bb44af871a0c8c2084171804a00740b884cf0a6510767cb84d91e4d0d9605d848e83db43d405d87c303da208c0f6856b0ac612bc2ec83b3083a169476684af03da15ac2ba836504460c8c663866f07ce223c0144365876610742d28ecd095e07b41b2821b198e0f9c1b48df5074e0e441424365883a16941d98ecd06ca001c2c7922f1e123a3c033864904d636743998f591c4a345c07a8d6305024642324c22506cb48bc20e85a51e120ecc76684af03da158c00a81f1043e085415283651d1e331c13583e7204621ca2d2c5710ac61822257c5710ac6182420e81ed245e0ecc7848ecd1dfe0f948c9441d8b4a17bc25d84af0ac60054324841c8d5f0c8c46645a583da1692257d22f1e0212ec2f78563002a18bc4328249083b001c92b81f083db158c00a83b310b212bc210841d000e026c0f6441d895e2164917841d0d5e3c0412488650c26216a357c41d0c93092431c8864883b0ecc2b885630c122164766858f095e3bfc9178f0908420f7c3248f0b0d5e12bc1b583b3083a12a40d146498d0e19e475b80290c92461474744af90d20ecc20f85630ad612ba434c86f0d5f1abc05d86be8d5f15c42b1860910b221a42b885630c121aba42cc0bb093e1f0a1dac3b50d2a210c92f43b5876a0d241a780e107590ed634a85710ac60ecc1da88590c0e114a42cc0bb10b21f0a443c0050492001a42cc5710d2a158c30688590976310a05dd22f0ae2158c08388870d7a151c2a588ab0c0e451c25d8f6718ca310c22e80ba91570d9c08388870a8e1af42b885631156035430248ab9ece220e1aa8882914f0e34888420184021812443d0f51a4615c42b18609123e12ec2b585751f4a0d3c1c68f670a5a19dc4438028914b3df4861470d908606060c0870c9047208c4578475114d208e235846f1149205625482d082db0edc40a88230a6205b426948a187660edc09a84b285af03c416b489f81e206f244ed2911ea9226e07890dc8f6f0ed41d987b690d33c3c25dc4bb117e21a42fd88b6912317742548ac0910f197c4484883800a097243bc3b31daa0f94783486f8ae2158c1bb8f4f1582182425486b090c30d743fd47ff8ffe206242cc3b50766119c229849e83f70ecc0fd8dee8887110c1d0484b88d614fa424c53b108b2d543d148278c9a3b123e1c7c3114242ac41348438ac615d427d86549083197c0144831800a34d23f2c0cb1ee11f6e11085d88f87348c430828d11750cee18c864d06ba3e5c7bf87ed067647c23dbc0cd08a91e9e23690b28f1b03347e847759efa3d523b3c6bf07591d6e7b0915a8eab0ddc32a461986fe18623a7c377034d18661ac8e991fb1170e34a8f6685a7471c7bb41fb8b860f9470541819ece0d4c1a4800524be07ec169818107660edc2594181800a30141a783b3031606040c68bd9185a2fc415692ed09d61862169c2d9031a0b4a0fdc1fb24bd1c3e336908683f70ecc1db84b3027e07ec30c84e30e1e220a30cc56b0aea19b4843888683f7001460281cb076630f42c585710ad6009400e8575055a30b43a783df09c61bfc336876b1f5e31ec3138feb0b66190c83e875b17ba05dc17c82dd1832019c0fd8bf904ce18643148c748e9f1a54387864d11591c3e1d98c3d06920f845ec8e5118951c361da83b718f2143a2afcfcf0a75041e083856b0ac60ecc2af85d28da71a541da83b70e9d1a0624685d28abf12342af420181aa181a083c10707660804246841c840302d4054c89b115602a41428e59051621ca083c10704020eba25dc4bb116617f443244bb8bee17e442c4201820e080425d83a7069e1a0225dc3490d01080605a83b30401041e05a83b3020e080620e80a9205a0a12083c48d020d052614d90a2820f02d4083832f1081041e40d80b587be15ac2b185d3020e0f8c1d983ef029202d461986810f1902d608380b509ba) (ReplayFast.packedGroup 6 0x15320fac5070a1628a417382fd09960b9c51485db0646138433a41d983ea098c63182df000a3014283850b060616ec5d08a2905ce306416e82fd0b6e0474265873303b23d643c98e350b2230f45ec8c6d07c2077462580fb173d0c0e0fa826318c60b7c1a485070a1631ec2d98303061a13242698c1903b20d0461e8bd907c2423c62580fb034d0d0615d8b8307da351c62541d980ce07d41318c6305be0014602822317062f6401783ed0b2a129c6258e6b17962e7c12381d90e4a189c0fb8d9d04ce189463a41d9800a301434b8695237607641ee8c7886070c0c0fa826318c6176c1318c6305be0014602835506920d4c1118b8317b20fc41f6859518b2312c25284a71cd631e45e582d9173e096c158824714790c0e1318c63096e421c173c6970b7619b20fac2e7096e0c0c60c81f5210d0c0e1318c6305ce0c0c63a85b9096e1a5c38743038c2207cc1aa834f04fe3ed2173c26318c60b7c18182e718ea16bc1a0877f0e620c346cf8c188753186c503430d8a0e142c1864341a0360f6c60c80650a422f72173c0150606098c63182df000a301434c86970a0e142c2dc82e7107e15e42bd8595187a0c1c3bb901b18320c362908ba109a50c1e7d186fe85cf00141738c048607098c63182df000a301450482e78432088c60c8b83203600bc579426384c6316418182df174230641738c7504c631641f78005180a160c8c242e784c6316434b85070a160b9c60c87f104c60c0c62c42e786060fbc1da4263800a30142c182df0d2e098c5d08c1905ce2e0c18383e507d630f4625916f18da18e418687ef05ba04743998f590752129c5e5430d800a3014636824906aa0d2412e8c19069e31d413f826b14610c1e16f8263174230640028c050b061cfc2df918518e90b9e16f8263174230642d58005180a141c1a7802f07e61cfc2ae85bf18ea0b9c8bd84b70ce20bf46e642e7800a301434c86950eee1df47ac87b90f3a109411f862b0c0e31b2131c26317060fcc63d82e718320c1c16e9302860f0fcc0028c05005e16ac2c183072606198c186917b1fda3fa2186c23f0b8e473c1f98005180a00bc2d5858303961a54331865b22f61ddc7ac87ad03be17d41538fab18d90c1e34a865f15f10c1632f8a4485cf00541f985ab000a30142e3869705ce10948e786330c7231d41778c6c85cf0fcc0028c0500b600bc876426398f60b7c1aa834f031e0b9c0358263042e0be418691f3113641c2131cc1900ce001460285830d320d541a483b70ee231d41838c3d060a312c07d8b9f04b6098c8148341085e1c940ac917c876f171c1f283b718790b9e63d8005180a0d541a48507069e0d4c2858bdd09a612fc2108c19061e1e7c17383e507d630f4625916f04ba31b41248a4888430b7c10b806d1412027c1f2804518790ede25291ce8753001460280390d2e1a540ef91bb054e413c63c4307894a4532182c005180a141c1a782d5173e03d48e48bf0860719fc63d42df85be30b41818a2918f619f43418c7909723162181cc2d000a1a5c1a4869506a6318c3888687260a316463c866f0aba11a216fc015060a074416f8c2d000a301434c83550d2e0d241a9830318c616f42bc85930b2a16449588c7917b231b412e82ad049228da181c305185a001460282df170600bc34b8507069e0d4c28583f30b060c0c5ee8309028e1b947ac87f10842077a181c30506064c12182c2dd185a001460282df170600bc1a7835318320c1c182811d0e661ce47ac907b1c8a479463c8c590842131c0ef86670b06318a16fcc2d06aa141c1a783530a160ea4034806d00d62ed413e8c1917ba0c1413482df095e31ec26984bf15250ea61d483b7093e142c25c84bb2172086c31644bb8d2e0d3c1a98307060a16ec45444b9800a1a5c1a4869506a612e224fc3b7075200141a486970d2a0d4c24f84b9902a498224fca2918f630b433e8c78876f30b41d48421076d11a640a90508843001460282ad055631e42548bca876f318c1d48005180a160c1db84a5187a00f41f281df0e5a3ebc37f43b798c630b43438c7887530ea460c86970a0e142c1db87f109910ede62c83b7084230b436c84688843141c1a78dcc876f00540e886990d2e0fbc1f18c63187a16f42ca8578875330b462c83b70e663d640f98349069e0ea41aa849f084231d413f826b09722a641cf8bf08973001460283e907de0f8c6258c63187a38f48b78b9f03ba31b2257c0050d2e27a49119214893f316461684698d0631ea210c5bf0e7e16fc1f483ef07c6312c631905f18790ede34c806706363674812826718ea4c5463d43b58b7e1cfa131cc3d18da001460283550a1a0d245cf826308b2093495143b3822242847b4436589261384256433984660e4c1ab42c580a233dc29c8d2c853f091c8cd41fb802a030414f41ed802a031481541818632237a0b6c0150b3a45e2083c01320dd02d608f8f470f7502a626c91cc805703c48a0401589f600542b185750a861d54450401d8a620b5a00ac01d002a02d43e180a9016a1f0c083816d0d2a12e4015416d816a1f0c083856b002a158c2e9801d0d821c342a28877104211c43db8469116502d600a8563003a15d429a816d016a13cc0fd87ff0a6213ec0f685c30caa06020fdc01d0d8e07ea0b6c015103500ae4488106802b005404d8804802b48bc00a802b02da)) (q (ReplayFast.packedGroup 6 0xd541a782f90306350c8b0889b23e506fe00a8217029601b40e883550a1a0d3c1a9850b008a305436b90548247085c2f8405fa52e1d8a006c05f08a6003205fc00517be2fb45f49013170d003600a805f017e01140fa850d024606fc16c8291042e052c04f818f001a115c25c42d98a0e0d3c0de8015008a04c434c850d0d2e141c1a780f101ea03a422b830703760f3442a8a2b14ba05a42ae816b0c3629143148a5f0cee19a4639429183ea017c05f84210246011409882df05b20a444a68c0f0c7a018422f833685bf0a1428680f508ae0c1c52d8beb17ca10d45c342d9850a2ebc5d38bab1762160c31e824900ce178c4c380b514b906fe09180bf06aa141c1a7806d00d601a497681bf04fa021c18642919882310c60585830c723d32091c1d903ea017c05f8123084201b425d850700d604c4285808705220d0426582de85230214043842106aa01b41a7806904fa01ac09880050d320d241a984a5052218a42df830f094e0b6419a412383b207d402f8131017e10840918217008a12ec148869906aa0d3c173827d07a60402173c0450d32143407a8457079a157430f429186aa0d3c34a827f0d820e64148849f05cd0a466208c5b18ba092431d82908977303c1f58c0a87a718a42ae8a0086830d0412483e9189d048e022850d0a0e0d3c1a9850b1a860f4c04f8117031e49c425c845703f603d4091882c8973142c88542e7897212ec25f8a3115660b9c1248461176112fe28685070a1609a47df44bb868231146158baa893f03d424f84b98c7a18e4621449f8a1a115c1838a6b146209ac6328c45086a2e62210c131000a2ff4002800707d62ffc2be86cf0f663fac2f68ba5084203d41834421800a2ffc003850d01ea115c5c4843514b502fe02f813103ea001405f8453093e001c8328bfd08422db224fc005093e26642c189d9045212e43da87b31eb23fac3ce8001005e2dd46c090cf125e2df225cc20f188618e4257c5ab0849127e6208c5b16f21624242c3ed0909114e09886990d2a114a05fc1310d321a5405f84538b36181a05fc00506820edc2298bff017e316a229c3b7000a09245fe84050afa1b3c3dc907b01010efe13d8628876f00145b6824916f50d064438c42860f0014183834117fd0c1e1248247172d04c600283550692096c2c2888280bf07d4002805f17fa3104619858f026208fc1838b7907f21212183c3550692001412d823f17fa163c01e849f181e3fa43928feb07c2387c07a8bae826307d402f8c3318820f840fa805f186631041db834f0a0e2fa48e48285000a2ff416a8b95007a1a54183813118b90c1e16b91fa826303d48c68b7880bf0edc002805f000e30bc2c78131188a4c4c1834131985e001400386990d2a04c45ba83ff08a608fc30591fb249210bc1338c471c8e1dac31390c9077d114e1ff8005000e00f434c8695211a1e7421787250116181431382670b32432462383bf8cf212ba098c131000a0d5428683490d2a12e202fc3b703ea00141aa850d06921a5402f8453077e04c425cc455219504c607a8130877f0fdc1df84b90a0e0d3c25d8bec877f0efc2d383f70c7a001414a8b89000a141c1a78bdf097703d48e443bf8b4e0fdc31e83be8973001460082d5173111a625c8b7c88a707d402f83f70d32114c23484b9201e2df225cc00516da1604183446983ea017c22980bf07ee001434c850717be0a1416b901d06063002183c3071fc5114e002822907ee35ba02fc63d000a2fd42c1805f048e2e3c2298c0908d22dcc202802f0cc911a6604800517ea160c9898f4d01ea2ea2229c015000a2fd402f8247171e114c5b9803f042e01b42344453800a2fd405fc63d1e5d017e0028bf50c7a017c7978b7280bf0d541a4800508a6096c31e80bf186e127c60480f500be2ea224fc015007e0d4c28581d1042e052c0368d43022e031a05fc01506aa0d24002825b007e142c312849f0b82085c3e8814b00da02fc891449f981200145fa858304ce4c4c97a44538c7a4c4c5314421880a298a1dbc1f5000a0d5428683490d2a097422983b7185e2fd46198c350c7a072c2c48249093e299452d89d90be610d45c7842104522dcc5d0802f18761e742d486590ab5108610b8420893f4c4c619442181ea30247a68ba8876f07d41db850d08a600141aa834904ba127c21085a90b5a4c4c257843114b609246018ba117e512be6248ba11815127e0028355069209740fa8bfd1882092421883e114b510861f286390b0e00141ee800708621082234c00d013d10864a785cc87bb18e42c3803d049245621dbc00518862ffc62d863d0b1e0fdc1db85a90b5a00a45d08c10877f163c1dbd0b7060f0c1c3da41f583ea0ed610c85da8683092c5c4430d92f627ac05a8a0685c309ac2d8826380b236b497041f583b2098c2ed822301c207d41aa834f077e09fc18686f7094e0b845ba8b6f236e2df2186c355069e09fc002830318022df46098c73188a00bc71742638d32409c0ec81f50bb6088c34a850706920d5434c800504c60ed41a7827f0a161324360830306820cbc18643b5800a0d541a4825d0a16141c2648b7d18a2171417383f114bd0d061a0861b0c262ada1a0caaf0c2a2d5a186c3cf122209ac60f8c0c86072e8c9848aa285cf0014600824918c90b7e4ee89d9079e277a131c5910d7e181c302825b089e) (ReplayFast.packedGroup 6 0xca4195880282e3073c1518343013a075409f82d0813b0a8c1c6809d02e220ea04ec2a3071a0e3c0b8886d10a20cdc120869b013a15b42b285770caa0d3c1d18379a4f64a9404d85d2869f0d8c0e881cf1d420ea413587750d3d05c6120869b013a0a8c1c7838d0ae615b42b285770c4219bc32a85730aca1a6c3038171109a21ec2fc884082e3074432f8170866f0a8c1c8833684830a8c1c88241105a0cde19b87fc84830a8c1c78241069e0cdc41c434f871e203219bc097069d090619b82408693186c06f899c866f0cdc855880e866f066c151838d06f20cdc1e98e5306910f4e151838d06f20e8c1a0834990760a6c9468836866f066c409928f100d0906151838d06f215cc2b28241066e0d2444c891f21ea18221a4c7f30a56197c35d861b103d0cde151838d066e1fcc29582a306f2398a19bc8990d7a394c41d4241a1561fcc409907f104908c6136826b1a9d027632582a3068615b42b281d1039e0cdc11888370d5a0e8c04e880684630cdc2bb82a3071a15b4337864b0bba0e441c6838f0c96455411883a30482225c144886c848314740e7865f06920c546148240869321ac144888a8483197c1af83150ed2090471c42319066224c43c823111110cde1518337069243d4955434987220e341c790f50aee15b4337834907a617f4014864d0cbe22021e9c64d11090d264468835113221fc118c35f033614ac118876885470a8c34a83490ece0a8c006850707a50f0e1e1886710c617dc42b43d3891a183a1e1c3c3117a17ec45a43c38bfa17e445843b78496092467f43a9849239e21a9c0f104f90d3e0e881cf23610d0604b92a485fb1a5417e427184e221d219bc84f0c9a219a182c24b048e373a17ec3771ee90a8e1b48f7482db0e4c119828306e60d5c15082a3018e05b2167c46d08c90abe29a82af20722572157c47308f2255a155c145062a198c1c18f5c835b3d2c0d64255802e003c1a040d981b242b449c40d9866e2bac44b80d9134a24e406280cb017a08d45268243050e2a5a121c39701e206da085c10d0345036606c819d225e0dbc55f8373149a0ddc583819d066e2bac1a78b0503820df457d860b0bfa35ec8a982af0556383412a8dce81b3348c0668afb066e2bac526835b03460d3c582851f03820df40cd80b3112a0bf43d087a31e921e0c3f181af035a430c02e8b0715fa0c1423580d908764514358824904860b3c00386d501f6123c0858c8d07be00c47e942fd869e2c14288851f066e2bac0e082fc869f24e46918a4d0a8642b409a84ef21620ddc0598afb160e2bf428a90c30bfa10a43f48785087e110423383b91b490d06297823501da06e219bd0ab12710c1e1b481a5060e068a186c1bd24520812183c647002a478a182c5ef160a144457e851b08d614fc3d187830fc645140598e6d1f322c1a0b6c23302d90c061198fa902db09f47b8816d04b50bf629f846b15f90bde296854e85df193418c92ce85cf12342a942e3805e0fb41804047849602e200ac0a7008e005216fc3fd01010b660de834303490b362978377034606948a5904d0376029c00a41f583ea179c327860c84ab012412a82cd09f10a462c885d6815717a4055842c802b0054385425d802a47e2129c015240d05a600a8168846b005439d4205802a47620fac01505dd05ae00a816a83b300547d640c7802a031a0e2c0150469060e00a82f6826300543284027802a009a070c04d1a6d00361a781d9001a0d2463b40bf80da086c3a2400d83b207d400680bf01c23fec5bc40e182622e8463080e1000a2ff401791888263303c0028bfd005e2fa4098906d18b903860708c4c8263141c1a780e1189a0fc40e240bf801a07d40ec8005017e04c403b822907e6081407086990a0e0d3c30f86250b7e227c1428182840b0d541a7827f13d608141d48c12840b001402c84bf04d630044be887c838b472414280f10c4906fe02c92e08263076400681bf017e00140e283ef05b204c45c08c17180631cc12e806704a504c60ec800d038a06fc05f83ef05b2119c0fa81310ce20a4426382e3040a4002148c5070a160384265413183b200340e281bf017e04c41f782d908ce07d40708355069e09fc1f782e3181a0814628826b0522274a16cc6970a0e142c0708c570fde40bc7dc4291864e23c20e2c1c5037d08160028bfb04920812098c13101c2426212ec46704920384102d301213107161f781d9001a19e40708349213240d462941bf817e0034283834f037e08140e283c2840b2dbc0e2c65d0cbe2f1a0dfc005037e2dbc5b68b810b061cfc8c29320837f00140df8205038a160c2c0857d17ea45bc5ff4205800a1a5c283834f17e62f8497682fd01f61fbc5c5901318250716283834f0e7e46142df85ce837f141c1a78bef01f2472205fc00d03ea07645d080bf040a2e040df8ba1170200145b68507069e2dac97691c905f207145be901316ca0974234858516e509760028355069209741db8304840b0fcc00a8205069e141c9768073239207441a491d8840b07640068ba101c2060a0dfcbad07de40fa0c1cbef0cfe2f9a05fc01506a6085c0a5850b0306045c03680fb037e2e840e8869906aa1434283834f01f21b5c013808f0522081464d84d3017e42642a584f2817f141c1a791c9017d081614182050c3d0a460368355069e2f320c1c06d042e))) (q (q (ReplayFast.packedGroup 6 0x1de467a90d7234a4714014407984261f14080916f058a2aca023c0351926168c0018e091bb2433439987390de61df42638df9081a45bc3838e6b005210bc67a80a3008d00d600180351c11014e2b18e00806b00d41ef876d1bb23fc433080292352384a01ac0b70dc63fac3838ff1098e00a42258df8800700d46998d7d000637e471e840b19ea00cc0298dd9019e386c3838c9300f23752067c0531bb238f467a80a308161654217844b0052011c37886f90f821cb48e28e130e0608540ee8dd480a738f467a840b0b6e002c6ea91ab0e0e00a4217824b25cd000e01a8d3300c216546be845f000616e402980cf0242376400587db1ba904862ca8120819f00d4067405387be104c2078c931c0200b42408dd900f61b943718f591fd60f641eb8555004601cc29083711bbe374c6ea4003806a34cc709805307be104c0a68c9300061982029c03508ce014c2ca80cf0243086c6a240cf88ce040a029cdd90016375408181010442104c3e240359afa04c4037806900e236646498dd900163754016810900a6003c8ca8e01006a377c10f8e3524d616e41538e1302421cdc6ce4035805a033c01a8df8826316546be81311baa0dc46ec81b31c02103c0da8221192600b48368fe51c2500d68368034836b06cc2048e00836704c46ea81bf19260dc46ec8d7d005a016426a859517de46541fa83f11b3212dc03f86e30c4e404418d811d1c26099c16e8801036606d40f48df908161c0c383821f088a066425f41e980b201fc3718627023a0b7418d8267100206d40d9805108ce07a410f8199020a111c25f41e98e0249ac1b6810501d2094412e41bf86e2376411080f91bf20fa423e90fb1c2504c66be800b1bb204c46fc8e3d19ea06fc03cc2470072016c22680791c2e1b947ac87c9258e377a098cd7d0016376423385bd03a200e42ca82e107be104c649810500b646340f4844d1c2600a470b85e708a204c430242e185c238042de85950806324c10d85d68807119c01c80770806041404085850dca00a47ac80e285c3119c20790b9192604142c280290b12092424241f79c0212943438e16837f03e4649417981f237e201ad1631c25002e033857902f2002c64983ed07ce0fc46fc8ded1c0238f467a91631c2636743998f59094a397c70b400b82f2002c6f683e10b65002e0bc85790b6e386c21780351bf20fa470084a5094e385c6be803923761c9439486270dea42f469980f519ea091c05c800b0e5505e60df8c9302f216ca0dfc5790b6e019c01781bf1bf2168467a8fe10fba1624170826700521e3c70941bf805e15e42db80670906384c0df85b90dca1b8c7ac862701c607dc8d780288b4300bc2d086e31ce616a22d0c5b700ce189c6ce81f7201a384a2bcc0671c12160c2dd8579192600bc3328fe10b4237e22bcce090b7616dc0bc8df90b4a407c4ba872d0c723ebc2bc45bb9c120fcc1f58c930b6700d46fc45a59c1216841f980351925168667a80670b42324c2d28627235a16a607b8d328b4b00bc85345a18b0616dc2b5876b0f66173431c8579805245bc1658dec8ad7189c07a90cd1a6505e62db894d1a6605e4704856b0ae905e64a68d3302f215d607a8cf48ae312ac70b41798906384c16a8ded082616dc2b58e090b720b540bc8dec8ad718f44ba40358b6e03ec07c8cf51a66091c01a90bd25ce4bdc399842f1bda3d6470d879d1c1111f624187d31bf203e469943f7899e008c50443d5880a46321dec6871bbd02a621886310b4e0fdc2c083bd08ba17843b5876f1fd61f043de879107aa18742ff847d0712144c05445638d16377a2adc5130c9a1f647cb453986ee1ac2293c3250ce10b1e16385de8a2f0ff43d743758086369a0b6c39322a208cc13e820302da0e4c119827d17a23ea2180c393046609f4101869506ea0c0493680c686030dd434a839304663ae4180450da3a23e52285c51d2115038600280e089a70fc43514371800a39da166c2fd059902fe20d80be86430dc4190414b842e052a263c3eb0bd9078615881e08893001469f40ab889202aa25fd22923f90bc61c982f08977149c37044b986be372224fc1f30ef511960e0871283cf07440f3445786be3b1a221d0770f410f4e221853c846308c46b982691d390dee34a928a84df09bc1a0c1d3039e02ee1b980ba84df09bc41b42a387a6456a137c09d03aa09bc24f809d10a607440e782a310a20b4441781c110be201c04b8f5f0452213c14d8341252644b406b8fcd10b90d062b685650d010a8e4038327068109be22b8807013a214c193832d10a20a8c427809d10a6499c3b08f451e920a6c1bd849f08ca213432f826e88cb07441688464893f0c4422bc341100d0de601a8fdf1fd10b2622b849f107a0d0c2b985651e9e4a64304837905920e4c0ea449f8686115c2b985651e9e4a640ea84690c120e4c164837888d3211c146883688cb0cdc41743798ada15941bc44579e9e0272164c2c90a860cca15bc31305360ada229d0810ec111060e881d303aa4a0413f44218d82476a1e9c7611e923d1419b43a98a2607041ae83190eb63e5a1d1cfa125950d4e1238d7e869f144c6384337a34249347aa432b8a2614f2168c1d103a60e5c1a942a386b20d6c427424186fe3cfc7ec41d583aa2134438828d10f507560b888530516218a0b8c2870512228a04ec09d02e2) (ReplayFast.packedGroup 6 0x16f40018d7d01b6384c0048df908320a4401484370c021efc7d7909e8013091c0008ded0c6a0022011c0fb01ea34cc01f8df90082366402e80011bda11246ea858f0b7a485c16e806d000635f41f080231c02106c0918035013d008e0119094806b11246ea80031afa16f40ca8035083641e470b4041800237b42248dd5000635f42908ddf07c200046e38dec806b00046f683e11b89000e2de81d117de000c25b8035192602fc0369217008238048af8393004604340be82c305fe009c0c181bd047214141ab819d016100d601a8df9000237b401883f900ca366402b80471baa412c70b858b00f61b947d183c1086210cc01491b319e9019603980e11baa011e0008ded006a37e41fc803100b601f46e186e4806b16f40008ded006a324c02384151c02016c28b8f051c2d011e0238d471c01011e01a8c93000237b400183e70b7a0a4401481d1004601cc07080a11baa34cc0568046806b000c05f84191c02423c0114003800609d46ea803500ca324c20c814a80cb00046f6803d0a42366402b80650ee61bb46a38e0107fa01fa032c0011bda351c9638e010dde385a01ac0011bda0194964915f00da324c1f3803480cb37e40008ded000609d46ea85211b3216f40388c9302960f7c03280771a66117c1eb87771f4648dc7e2802880ef00046f680db01ea384c67a863508ba0992038cdf9000237b400182751baa163c2908d990b7a2fbc02b83f900e234cc8fb827302c23f840ce8cf480e301dc06b8102800701c469980790006324c050c5bd052200a40008ded07ce00c473986e50dc63d647f587091b42375446e8e1280e301e40018c930b7a00046f6807101b603847098dd5052200a41f3805b0b5e1c247f683da80f3000c649805b07be00046f680a100e2036c0708e131baa16bc2c782e31fc201e46fc40a180060f7c01a800319260f7c20a8e0100b600046f682df0a2e1b9470b8fa320960b2c6ea40359a66324c02d80011bda00c46fc845f179e01f2001c1d100da01048af82670006423c08683df0832009c0758df9014234cc0308034800701b48af82670b7a485c1c984491baa01040e880011bda366418482a1004e028400183df083237e403280351a66029c16a8cf4806b117c86883d6800702fc70080011bda0f8c2678a088003000c64980351c12000485c8dd88003000401a8e09094e38040018c93082604248478023099e36640058dd504ea127c6ef4109806a38240018c93019f08840294003800200d470484a70006375413a8e011bbe12ac05bc6891c2d000e00080351c12129c70083f100b6000c017800b1bb202dc6cc802300fe1b943718f591fd609dc1eb85af1c260424699845f019e37e2084c27b0f1e038c01440b78016376400080351c12129c70085211bbe02dc2b840038006000401a8e09094e380402784ab1c2e02dc6ef8595079a102c6fc83df043214846cc84cf0046016c0a38a110dc61ba47f5879907ae11ac26f40b78b1a00bc8f282ad04f1014e0058dd480a3366400a8d32808f005467a40358002129c00084ab1c2e00b63428e008007002c6ec4001805a000469980031c1203e46fc863d07d6000c7048047094a385c2bf85ab0b9a00d46ea85a3005a011c0008d3300a235f43da8fc100a607bc15d82a701ea366467a81090235014e0018e09005a011c2528e17006a375410e83bc8073380401c8562808f000c704802d1c0200d46ea804700730ec401c404780a6382201cc6851c2d00b664980391bb2000c7048d7d005a0fcc0238df909061994709857f0afa385c01487b11c31011e0018e0907e600e46ec8d7d005a00d46ea80471c262edc2d180510006382422591710bce380430286851c321a9c70b40478b5a18da01cc0031c1235f40168bb7000234cc01c8e1304f617048294039800638246be802d006a375401c83d51bf100e602891711c021a143458e171bbe08441634035800234cc0018e091afa00e40058dd9006a324c02380290b3602dc3da8f59203e1e748dd8cf5047e385c22880f703ea37e41ea8e12816f324c70483f3041e016c6fc897d00f303dc67a40479926382401c863901c63d643da83f3095d00d670480351eb21ed41078178806b407c2ba4001800638240008dd50b0600d40238c93081a37e426390970d9d011e01a83df000237540058dd9000638246be803900aa39cc4be80790dca41ec67a80291eb21ee42cd84510f3a46ec11f8e1703ea384c2d38633084900d60008dd5001637640018e091afa00e401a826704da384c02380290c72038c7ac87b5016e01e464940b78006382464d8ddf0b5610941f781f680f3000c70480011baa18e47974047800237540058dd9000638246be8039006a09b470985c104ce160c2cd858519ea028c80f824706f21cb4217907b079a003c022820b1f6e324c116916905f2366201ac0471926015401a80290b0a31a467a4047808a01e40238cf480f3160c051829f048e0de431c842f20ce00a2023c585005200d631c803381c609248cc4001800638246be85a3006a0004019802d19ea324c0238dd9219a1ce43be84c71bf2103473540478b46014406b821300da469441880290b8218e4709846304da471403c87c707be1df486740358b46014406b80031c1200d46498047042601b441885c100c2384c231863304da01e41ef90cf2306)) (q (ReplayFast.packedGroup 6 0x6ca0dfc531030606ce0dc81b305b106f6422853c836b448489c413f892606d43299257027e3f442c284b2802b14c487e83911f322b0400a81ba836b124c329813f09c612c20d9c0bd007d05962988076825f125c0b2812e82bb054c0ae8064833b41840c18051036d05ae0d28343030606dc16c815702d601420c1c0ed01d2009a0b1c17d072a06dc0de81630a0a0194058817082fb03b484941798a260e8c7cb4171807606820b5c5050161051e076814680ef0da41c8807682d3136c14241618cae000a0a6c6bd0a9d052e89780cd1fcd051e074803b225d000e2968002826310043f94123801a143a023c2dd008d048632f80d8808f19c4023411b88da1e2a086c0990325042607580ef007503ce1ae8c710cfa456a070c64b0d25036e1c981fd04fe0a8c1a883112091033e1b987e4818f0c5c18a891c817f0d747b58c70816301947b180b0816f049403240ad8a26315483f40a986fe0d74799851307421a0c3448a7f2579029e1d9850e81433d3c898815921a5027e0788280813b11b492e86131ffd01fe3098af080f7084c1ba401b80360c0200ac01b002901e600d825480ef006c186407180360c1a032c01b03d9018600d81fa80af006c1294053803605a2028c01b0469010e00d8204807f006c0b5403b8036076201ac01b018d009e00d80268043144c26e851b08de212200dc01b007e074c0e780bb05a2075200dc03f00a21b042b28573068201443038043007e014c2b681d1003615dc0e7802100ae49ec1148097006a187c03085510a5a19b427d833303ce0d0c1c9929901e60f0c01d406181f60d040d283430881015e021856d0aca174c04d83df00ad017606684890209015e2b2857306820144303803f0ada07442bb81cf04de05c40ea844106860e4c94c866f078600a47388e9b19ce16d41314053807e15cc2b2834100a2181c36081cf1c22375c124826e80a30b2417e40478cc60002021c1d3039e00fc41e80bb08d100fe1a0809c806b00d44198817104900ee0e88f0f1e6235c474d846104e100e60518378806b205c3fe402d8cbe0002011c65d0001002e53f90748007124c27084cc8003000c70480011bda0f940058c93000237b401187b920f6444a011c0231bb2000c70480011bda3f8c70985c1005a00a42f383bf000638240008ded0016324c0188d3316d239ca016c0031c1200046f685810c7216ac2e64023800638240058c93000237b401882968017008c0018e09005a37640058dd5006a37e420b8038806b00b401a8dd8805b000c70485ab0046000c704802d0c6618e431e8e13005237e470c85e7082e38043428e170b321a9c98b402d800237b40018e09005a160487f85cc805b000c70480011bda00dc01d803d19ea35f46ea82132096469470b8029077a0ec470b8bef058207e470980031c12008c01f8df9082e00b201fc0031c1200040548dec8047008c64980011bda000c70485590dca00046f680231926000c3118e08804700046f680031c1216040118dd90b5600fc02180470eee1ed43678fe31bf2384c07d80db1c3234cc2a5806107b612dc85684f2808f00046f6803f0046376403680430e8a35f401d80030df63822021c03f004637640018e090b5600046f682131baa0f7401482171bbe1a1c70b8e191b861ed410791bf1bf100fe0018e0900463764700803f042e158a01fce01007e000c70483f71a86158a01fc0031c1200046f6803f008633d41a98dd480830a8488c4023801637540008ded000638242c08023005216748c28e130bce00d46fc80411a66011c67a825905e9011e2c090cd0e663e8c879404182f200d60018e090b5a00046f685810d9e18f43d982950ad633d2011c0011bda000c70485ad0b02008c2e687b51f460af467a856b0f65008e00186391c1100262b786088007000c6ec8053004600d40048c93000237b42cb80430082380420d80511afa011c0c783b1013e176470b80690b7244546998e1d1c25011e0048c93008238046e88d990836008c01a8003008e3762028c009192601047008dd11b32106c01180350006376413a80479bbe0c2c7194041808e35f413a8040808f00246498035008e431c6fc4047808e16e470980091926008c0018dd9000237b422e8bf90eee3e8c23f8431086600a496f8cf4808f00d473340419bbe00d482580b6804700d40008ded00460f8c70040358012324c00180cf1bb1008e0008ded07c2351c6fc40098006376402c80011bda00c4011906b0011008e00083e71bd900260018dd900b200046f680310f12000c6ec8059000237b40188ffd0006376418d826717f20024014878f2449002600092eb1bd9000e0008ded0006086c64983e7001235f40008ded000608546ea858f0436324c01881d100b63f8467a80350dca3e8c7ac8e4701c646d4011842f005208fc6fc910d231a384a01ac0011bda00c4739814700a1008e0008ded000608546ea858f0436324c02d8fe119ea00c407191b5005208fc227910d01ee384c3308d32801300046f680030436324c10c8ddf042a3754710872d20f60f9c37540038012324c0008ded000635f401d83e700b601ec3728fa3222a385c2c9918e8013000c6be85bd089237540118cf5001234cc0808419052200a412680011bda10dc01d91670df21cb483c81e11c2d00260118cf5000237b42248dd50b1e) (q (ReplayFast.packedGroup 6 0x348c48182a32416235c1438e59122d0db64b9835d06fe348c48182a30fc21fb436f82870742245c1888e590f36235a0b6c9111cb203c40b6890086a70db47308353126d0db64b48e5912250d4e72c890886a314541ae920b03dd0d3e96a89728683198c2ad433d851a299a195c3830cc61e5a0bec239004d014e03281a4808705f40b180e9008605c401d8345018a019402980a4849f1cf4127431f8d7e14e481a84a908450b86078816284cb10a47bd8f81097a0cf43ac41d5a38203f209fc51105c10486078923f048501063fc846b1e41008e3388022804b048418f813f1242009400e88cf03aa099449f927f0ec23d14020907f12610c7e0908265127e09844af80a903ab0484132893f004a070400e88ce81530d741bf851d1e6602a40f387631e8a1f8c0ea92bc85fb114c93342f58bf62cc2090c1210a620b5c01241fb81360412090c12104ca074646581d111860a3446b41d1847e0b520b7c4790a3a144430991450f021e0c7a287a30f9a3dec29d867f0c7d048609081c103f605bc4a38f4f1f3223dc05985fb05fa25020b7c1fb02423e640598f4f004a0abc0b781d10bf60bf417a830083a33d3c01283010d5e23b20b7c38b1e9e147c288890311fa10a47a986130ff207443c5878701ae14ec1f1828502ca05bc18041fb824207040fd89471292348c47b82db061b1f847a282cd9ea625020d9c90303660362090c30d0f4200947a291d70a2201041668f3d02410c3628f8511055e14fa184c04112750c1e53a85f714e5096e1b982330196096a101c233017505be101816f011201d20d3c0eb01de009a070c5ef0c72038429c404187263d247a28719066e0d1c11c8203007601040d34265804a14d415a826503f60c067cc838f1f2604fc19a8049071e3e4c0b2875d010e03bc140827d25de0bfe11d861e83f714d40fd8024856b0e3c7d28f4f0d7d0996012838f02ca080c0b780ef04fa0a041a8823b061e19ac30f416586d23e7c81e8064815b23947a18920807f193415a4025807e243c01f80251e9e23ec144895c804b00fc012895f09f6248405689310d5e239201fc02502ca00fc48b88c504ca3e647a780b311e217ec48882fd9ea61d1c8a24265807e231448b89191a4623c416d87e11e8a07b67a98910807f009413290fd01ae14740f68015007e25944b382fd1245099617f82891a46230c13288fc85ff235c132896485fb0d8483142f58d5e239a176c46b138d0b8e04d828485c311ac11842df8a3a157c35942d9812208a20dfc511037d0b5669188c285770b2c48b426d89f60cd20fac1f504da09ac6a542a39206430c4b942958bee17ec4824263a08a3f920f4c51b03d107d674882691ac9059e027816683db0e240fa410f870a043a0f4c511109501260248262835b146c0f44047896e011a0bfc319225504ee1be81ac81e7144c1ae83d2804b0abc01240a788d62502012c13b02fe00940f680a7057603ca0f7c5f71cd903ce48c88c50a3a0a8c29f87a30f521f8c36f80f283db00940bf813b121e14440f6813f120d0106020806482ff0094053813b03de05fc2888217816a255a0bfc13b004a029c0f7846501be05fa0f7c8cf0a2207bc46841bf842e430c2fe84fd1a7106e6143890282ff05fc4b241b386b6499a053c0a7027614d4361803f052904ee01281c1027623140afcd23050e230a09dc5352286029c01f80c706661b0c75d8531092604bc8a780ed01ee05c2053c53502be029a097c5310366031416c403f8a6204bc09d80c5017a060c01f81b8827714c4097813b03060b62012c025228606fa118c3890c36157c35c41bf927e242c4a08265119504ee1b7813b033d029e298869521a63e648a580ab014e06fa0afc6c306ee452c81e81be804b057c29a893f121624b44a085110c360094214878b04ca135406b88cb092614c40dc872f09921314363823085a3185459142cf83e20134024874e859b41fc49942cb8c262442164c59124d10b1e2b08f8682cf419c25586b08083059c020429784560a5c11242c58a0a1162160c55d1a810afe672825e857b40ec26742618a2614444af425b84c2167412d42bb8a26144455641ed8a3a07b2151c51d25350a7e0ad853109950a5e2cb85d2852b450c19980c71bc10a46022906684f30114027819284ef0df49394273815e10b2063c273018e24b2139c0c70632246a138c37f0f4247543d4426fa0ae3f24174415f87122a320aac15f02aa009a132c38701be07d20a1c25b04be1644645410f8cbe40dc83f4009821e050c29c85610011098e27c82bf0a7109761cb82cc8227044c13e41dd892a077212ac3932211094e32f8b00804b147401242518a222d3a126c2ed0fe908d63098b1e843b13bc2a640d186e6034210bc5130a7e3e8486142158cbe393a109c5f70bf2299a108c117004d083e2e58690840b37bc2a58de483b3076458141fb86d20e3c3b341f9922602d44b041f79b7e45120fac61b08d6383a0bbc5290c2e037c3dd86dd059d044e089807302ed07be235861b257107b629f87a90dbe49fa0f4c4731f4d079e3b087a10fc20e841958689069d078614e831f20910776096924a83b319c401641d58cf61a820e9c5930b2214e20e8c7f30f06438421d419d8a8642b41a28343018a02f40ce416ba25e0334069812502d502fe18980be839f02140c941b38a62) (ReplayFast.packedGroup 6 0x28fc1438a8881c30a2c5178abb05462a5206ec28b13dd014e1b0889c80930c5427f400b8c9a0d840054015809203740298015048a360a00ac04901ba01c4029804901ba0054467895701c2348c47d40e181c2257c7a987f70f9e184c2fc82991b0503862968161123e1af4165890f0bde15447ab87cb0531005606e805300920054691814d052a360c246828501c21234006852d1f3e02cc24984fb0a1e109c15940e1869e259c46c8f530f9603820a6c52d02c2247c35e814d059618940ac855109ce45ac14285cb1e55014e691804901ba01c402480dd002a05b44ae88fb119e255c7a987f30fc60a24487816100a6257a0f0c3630a2a22720b6cf9f01660ad430584fb02da14540f087e10fd23d143c282cd05aa25ac83a88d685ab0a543d342cd91a241d44b0416d82da25cc14a80290ce21abc47742b586d23e7c8aa86bd206a22442a9848d01f6400c142405388ae014a159c515052a11dc21f87850fd2078214cc467091a18fc2e5894a844f22947d941e18a2a430c7cb88f28363360c4b64181a44e430a024cd230091046e21486130235038623b85cb0c7d012606e804901c239640dc891681c3038472c812b8372242a070ce59051a06e4478404980920382085c6151139014e27d89208093012406e81b90256240c46b8917128e17f41ae851521861f9c3f4874b0f0a2594214805308ce10fc05981a503420dbc08c89290c9a0c6415940538d36251c1be90c312ca14a43f08f490336145482d84d511da1a94029892905460bbc0bf89390cae0a641c981fd061e05040d880d7020209f40328347021504ae024812b119623dc18690c28257012428a81ef0fc23d1492e828d11f9012602480e1927e0b544ae4049809202764b982cd1291012606e81b9013a245c5608f99017a038424680fb01ee23b427d803b009207fc14082b5045103867cc80bd158223b4352803a813b037400a809d11ee17ec4a0842908da184c465838b1f021e2c3fb80d70f9e238431f85cb050a1234953409d83720a344788ac11f320ddc1bf88fd1f02184c3fa86db0256123407d828502ce172c04e839f01c2134c1f883e303a63f9465f412b86fe23f47c087f50db611b430984290f16035c11381e1030204ac46d41e18bde14e432580e10c721354346854d0a5a0782113c8fd06fe11b430984290f16035c04e85cb02060b8c46d418186223e640248181018e07f408182270502026c15ac1d31fc906e615a81b9128d0ad6145828911ed072630a842908da0722151c37d03360a6c0bf40dd8546022c15a82a3011625bc4ad801512c610a423680dc8393037c3c540dd92de24544b183670c4a0e2430b83990f16035c06f88d5038e43f439089690dce19741e7895111d6020404d90830ce233a2045c2e505460d2c35f895b12de258c236842905460e6400a81c90e3a3fac31382e5071e3e4c1888267120217ec560808b003a090c17089690ce2190432e80730052027c7c180828117184c46a838b1ea61e2c3fa87f701ba1d443e788eb0c7e1abc18d8353096e022a172c90112de0a2448a42a39a4625144b7828d1201078632e88fe83671974489416d8cba25b2095c6a500a70dbc391812b00a5022e49b89692406484202bc8a52061011e1ad9208802b022c0b68057036600540218969008e24da0d9c05711aa022c0b6895b12de3d3c4b18177122a184c90688eb0d5e0c04901411382260dea0b6c05712de2514045828d1e9e240202bc08b00ae455435e816d224a12a47a0416d82c21af40b641618d7a3afa02bc08b1a46015c4818161122e0a1c4a3416180ae251c1bf825d11ae06cc7a48f4524b23ecc0b041b38ec206cc93f892903c223b202bc05705460d4447b42a380ae0a3414588f080af015c47b8e59119624fc2fd8f9901660e2c470894108da3e0430987f30fee1e0c3e7843d0c7e0ee42e385cb127a12348ae405784ba2b047cc80bd051a230c46d82a30ec249fc479805703c203bc0ff88f50502197c7c287ef00010a8e7a2925d11f908be05a894083db00047b68dff0cfe381a0b6c62505963852056d2c10da21a8a045c08b015a1afa045c0ad12b625c44b785f702da0d2c48a8615011502b60b6836d1a46182c0f688fb12ba17e41b18289121e0e3c11787e108ae02b2117cf451e9225741c78e59119e0dc4172879b126107b60b68d2303da0a8c3f08f491e8a01c446b925920ea05868eb814102c225aa0f6c36d1a46182c038822f06ea430c3f08f45051207b44624375918623c4295906306c213ec479422fa24a046403883690bee14541c79023062208bc86187e11e923d141b888c10d5e3d0c4648ff9118d0dc619b8f550c6a18cc6fa8e05091a0ed2117c0711186236c1c786af1e8623d411788f2811738440458e1485971854165436d9a4624144b9836d051224621b6c38f1cb22364477871b1e8624ec907892a86a717242e583da82db0db40b689491a460b36146890482db0db40b68945127e348c47b90c30fc23d1469188f7059a232c72c83518512242a0b6c36d02da348c16ac28d11f505b61ae837f0ff60a343f087ed05163d1436f925d07420c441b8816d05aa00741a942d586fe0a341ae87fb0fc20a2c7a2925d0fda1b7c1d0831102da348c47a8351118505b61b8816d0f360b521b8cd2311e10db64ae894712de0db406c897306ba))))) (q (q (q (ReplayFast.packedGroup 6 0x1d943c3853f0a7a11d426a813b06e906ce0ec80f389f605d41be81c10a3e290c0f38f49026a06842a08141039e28f40d984d9146603cc052831100ca021416741f794720ea4536413b813204d41598193062204ea05fc0a9216206744c4851109f626040fb898d05c23cec4c982110c9a0cec4c380bf023202642758f6f13050b86054819d03ee263479d8211050a094609a9057039e06841e480bd02a908460ce80a909f626044c98021131507de054819d2162262428884fb1302146479d8993083a11ac4c541d986fa070493941cf826a13942498543034206540c98345017a021410840a9815242c4086c13509ca415c0d0804b017a09bc0aa810c835f02dc56040a9833a14741ad90b109f60b8409a8f3b034207dc1be81af04a202a409a81a11e762b740ec8319014a05741e9806509aa073a0d7c19d21620b8479d8135034207dc27d81af0a26144430c8ad683ef02cc27d92a103ed0946289825085c342c40ce84fb038204d479d81a1254202cc0fbc2e105da26ec0fb89c085db0bbc86185fd0fc21fa47a28785228a0bb2177c99f0cba136417742e1a54214744e584d90a161fe43c382e10a750bb628589c085c30bb44df41538336051417040a582a6029206dcf550c22036a1bcc09722ad07de2fe81f721850dd61d48a648277050409d4313967a02d4553429b85360c4c9374187830e10421b8c2491d6d0c56214803e84a7135c12942e1862a198c170436d94922a4c1448b00821f0c5414d810e869f0d1483041178a06045a1a0c4d9062a0d0209cc139056509361268e6081d72cac0d98aec812b0cb414e81fd24ca424404a802701d647b2195ca77042629e20bec04b1f9101be03792468057090c0ab8151005603c41cb808f012e05f2172c02509b2234a0d7c37d05c900b601281af12b1008e0118671005a24d2180c4891fad0bfe1c78410859717dc3d34075810e07fc03a409f81e20e5c04f827d0b720bfa011c4b7004505f60be90dc837f06fc31786331e3106fe78f86391e3506ce8f781451e921e8427a92cb09ee14dc19541afa44224c20b6c08f02d9042e2fc8363021504fe0d98041132a04fc0e08a8121560d3a09fc13f1f620d3a09fc1b3069e04fc1a781b3144e01044ca851f06fa0d6c1658a8b03ce3d240d790b1215a035c54180b3037e119c94989e685973cec1a7412982ba04a2129c51305b611ec793423188864b2a0d9cf5f069d04b62af9074823f144417240418082047c0968f5f027f42ac540412d823e241c3c68025122e243c16581b3055e0c041b6411f823e04b427d82311a4647841b8861b027e0a24129413f8a3a2b6c56a84d9027d0dc656c8289147504b627d851d0462009449082af124a248c288812c846343d408fc4fb008208c408f8d23146908c627d80411239047e0b58ac3158a047c3f987e321863cec565412d89b208c207fd299225e03341a18043028e04b40db921901fd0db628882de823b405408e435389b24ab2168c61b05a10d46730892c861f23dc16d8946808313ec1878353150614441a8851d036a2a1c54284d90082142a1a9c16b06a30c3c1a7c4fb120d0c3e27d830f069e05ac0da861b050e348c129ca3d1472136432e851104a50d3e691828714750c3e27d835112420c3c4958f4f069d0d4606a834f850e23ca187c51d06ba418c494430189b2244a129c46b05bd04de32e8252824f049c09b812702b6023c0c942e5a5961d4c3d042e38a2602a2170c29b07024a342ab42d58c9a1a3c3ea87d70f2a1f8c26042cfa15a04d41704211811e062410842cd81d6439a097c147025d0ad666e83e5197d045e1a281168323004c007817a809f013c1e640938022467a044c0930112009a06ec9ff01ba2882093d13f024e060a01acf4f006904a60c8809724a5029615081290149022e14389ee806b00d4855808a856702642788198811700d487a808a841f12249534035a26200d20f7c61524f1053604c848901fd04c626d820e824b0c644f94121a1d60c3a070c37721f20b3a01ac015006a3ec458c8b51051a29a201ac015056a00d45968b2f01c21fec3f08f45024226bc9199063153e1cd40158b271cc22ba2090c2b5006a2cbc596801501c217dc28a922d113903861b08363158e474452a4035856a0054070812502422d8c4e685150e6a00ac01a8b5f160a2d4c0988e608243053401a89cf0a2a07bc09087e0806b08cc01a414d829a14540f787e11e8a49741468a70829b0a3453e4125824a05320e4c39f1d85049615a81250a2a07bc3f08f4524ba0a2c558412585162aea070c2b5002a038409280d10c162d4c1598a7a824b0724068c2330a1a0dcc06880cb033e389c09281a683931b143058b53059a3844295828d073e0e7414c8a7d064e0cb428a889d149628fc319875e81c30ad400a80e1029b2ae4691828714f5038607080cb038a14ac1bf80fd020a035c233814d06ba17dc83184bb156105361bf8abb03922d6a070c6c50c162d4c06e82d501c23d7c0a642d58a56384404b83271d820e6c171831905aa418c54442e39dda04cc170c15d03210b5655d828914f90b3614689e0856b3cec00a41219e8a49744e14035848600ac1cb80f102a2055c09080351c4d0ace5b186c91c2228841cf8ec1064e0cb458282a315bd0a667088295873e3b020b6c085004d05862368438829b) (ReplayFast.packedGroup 6 0x23dc0858946804b0b4406d400b80de002c05489488047235c00e896a8043002c054806f09f6008449582e3123900860378009015200940118021003a035403b402180de008c054802500420d641bf927f05fa08443b088d9061225b2010c06f001202a44a4894301122504010893c804702a40bc8022804b031c05380a912260094097809e81b72a843098a9a818f01bc054800901aa06e205ac12f01fd02c60978942814f006c04fc09f014e02a446240a7813e02a4037815f1195027e04f813f0a3e02a4037890b06b20aec120409f813e02d4054828b12c9027e03780a9045d02260668489011102764b588ff0512244a044c3010856138c1e381dd0112107a03bc8ff12da25ac0d6896080df43d400440658b7a0c2a020c06b02e500b60aa911b004d006e00480a9003613ec49490f501aa01da00dc009015243d406a8041128e23dc144890b015212dc00490f5005a090c0a0801b05ae1414166929901aa033402181710602044c1a6810d11c5010600492990686035487a84b70152051c0db814100360a3402181128037010c00d402d801202a487a913101aa0272011c6191291005e46181c111ed002e89880098046005c05480250a6a1afc004896b0696244c1448d2311fd002601180a90366002427d8041001604ec494400b801202a429a80230d7e005c1a58369005a420c0d9800b11dd00b60548009004606cc691802d001624ec0a98904808306cc490800b12bd00b60058918804700b402080090a3e02a40128023039e25ac288838b23ba11e43d091cb1e923d1432f8337126a07f44744023805a0024054806f004500b60548025005a073c4b58f4f1f3223fc05985fb02de2582016c0a9002e0104004802d0d5e19747a784fb01c22b047cc836b20460c4434a81a9004a14d48eb87f50db6027c26c81310d221a3c14285c70c96026c11485390a6602ac0ff850f0222019204fc929029224e2020c04101520094489896b1e9e0a2447f4041813e02a427d800903363d3c020890f1242257449884b911f5010627d80410a22487c07987f508f21d4449482ab1271027e00b836b0152009484188e900df005c1b59083005b02a447280a9005a0022020c5110276245a016c511037a03ca011c09f0059005e00b80a90082008c27d8921004a18644ac4041808202a401184fb004a029c0378924814f0024054802506b201bc4b081e90f4202c44748f4501b624d204fc38b023d01be28882310011010600480a9004600940fc80a9004600240208217121d0106004838b023e008e00481c1002f0024054893f0a22079c05380f2801302a401188cf00120094469851911ae47743d187a11e8a144400b4023801202a401280430045005e13288d0801302a400480170082233c46b847909f6059482c80ef0152233c288802511a60b943ae865d0502184416f40418a6a090c691816506d20d2c892827100de01cc035848f1f06020c04f831e802f002405481d10152090c0a080171a4613ec0218041125201de479828d1239010601282af0226006c16d87e11e8a0a34159401b92d6251c14d80d8802f0b5c282824301e20e5c05480250a6a006c00b8ac1007601bc363909c801302a400488d7118a233c23c8511004a234c172865d0259002605480410a6a031c1cc83911a463e7c0b284871f26070c892827101da1c7c39091071eb21b9c0a080730d7e14d424783df01f601dc283804306d20e4405484fb004a038400483350ce20d5c114823d0102102c095865d021e0db2095c02919461c2466140c78152348c0958025018e094c48940c78152010c27d80250a6a1b1c19980c70cba496a159c35103cd0abe49d8949053625b2089c8ff11ee0a6c47a401b8466006c089427181da441c137c06b0205098614388c484a70a1c47f404189f60104463425182b6064a126c331033108469398f61223d02a669180a883ef19a412641e7804a250a0ecc393226d02c60e08270802f005c058407581de01d20e7c02512b106f615780148367098400a4175827e2a22058c01f016104ee23c80f2825b185416f40a9a15602a2086c51904a503ce28f84d9025903ae075824b19f903ae3828e5c815302a407580f309b213745298251149d03ce05484fb01d628d479d8a59223e1fac3c3819d130a147c8588a510a2214ec23c8a5681d7043405490b10a6a03ac79d80f30c161b2405f8e1081e7136426e8b1704a22c22075d0b1026a068406280eb04a209ba075c4fb033a42c4054810d1e7604ec94e8135034203cc29e87a30fc6430c4d880eb014a019404282cf064e280a09dd29d13522b0c58e851f03790436858810d033a02a409d8175039e026486187e90f0a1f843a685fd0d3642c427d860b0366135409a81a1032602cc0ae914515ce26ac56282ab163d06ce34d85350d9217f40d941cf81e60a141a9929e82eb04ec05490b1033a13ec0ba8285039e094458b41cf813213ec85880a915860d045728135034213c40ae819282eb2b0c0108b14827704ec128813b216204d40d080c504dd04ee0ba90b1015204ec29a8f3b1656182c36480bf09b206ce2788f2282eb067485880a902761444079828506a611d429d87a11e8a3cec4d89075165504ee79d8b1c81e7146428f89ac817f17f417a40a9817e02a485884fb1e7607dc079851109f605d40e0851f0366)) (q (ReplayFast.packedGroup 6 0x49c245834b091a003436585490a960e9472c869b1f3e030c05e80f701f60bc411d842d0a1e128425180ad050a07b2093c34b0d361afa085c125064a0c743ae80ef021504961c98f928243048409289e5142d04962fc85f713b5048601d89e30bfa2892085c393024103c659b85fb14c90186085864d021d017e1ad805f07410076038801d1a46009a015c48903f500760928061003a03c40158d23038249743f987e310c206f4107816e80c300740388d230371007603880f1024a0074121802b051a0984119914102ae05441328181045e01840a6412580e200d4118828d1a46073a08bc6250d8a385200fc01f085903b6295906281b305dc58540b5801243ba01dc015016a00ec03b8b4c80770494896848d142a025c01d40b5a1562c6a03bc0d903ba00542459131016a01dc46b40d981b203b40ce823c81db03641cc84ef033a3cec8588d2309f642b44e289d120b626f44c880db0166119c18a40d99e7601de07680d912e60e64277905b16ba123403b40d981da14940d4839909f6036c18c811701e613bc06c905b028a198c175848d02d20b5208bc399002a122c82d84ed12a60f3c4b240ed83ba3d7c01a83990d9203a606d803505560d741be819b2162348c09a90ad024a0b7c30581b31b2a02cc861817f0fd20cfc154824e818300d4155405189f6036a015c071006a034c362802b03de189401380d500a1023e118828b055d00ae01a86c501e20e5c01a80d3003a348c0b181b7032e44bc06681d4804f009c0154051891e049c789402b859a0a2c0dc402785120a34095401b80360bf4013802b012e023c0c2818b031e03741c89107074e06ec08b8182804f0bf401380510c4a03c4074810280a30bf406081ef072e03c41219149020603f402880c9091d030617e80350d8a034c67580c107ce3bc2060c2fd006a1b1467580d301823cac20286391e263cc4225848e81830bf401a86c50b2a030408280e982d6123a060c5851cd63cc431d8f12804f0bf40698027091e049c082810301e207bc3128cc907ce0fcc7678f010096366a013c2fd006a009c06480c100a203a4883402785fa00d407e802701d3060c1c886bf069e0eb2013c0d305fa03f4078862503de006c1e58105072200d40c381bb058a009c8b582d70c0649da013c2b507e60f9c772401b81a60bf401a801b23c21cd40ad913f053e1b140f7862501da03a424b8f2502da009c675827907fa3bc200dc2fd04a200d435f801a80c70a240b7401b9ca6493c1d7852700c6006a128c0d305fa00d43628d2302d6065e16f860b091e3c3c093c47108ee0a6a00dc01b0bb63cb203cc4e900f1034e17e830c80f3450c72c8079227e056c093829f01d20af424b802702da09440cb804d06620b6406984ce861b0c3469180e0861b01c414682168617348c52743098c763c42180cf990d810bf617e848b033a02d217ec19d00290bd601a81ce85af15743ab4071890e01c414ec0350d7d04ce15980df05ad04a614e8eed026647441b78128859f025c16741e9802a08cc18c878d03d10bbe01a86c885db057c0b7828d02a50b9609685f702610b8e042809704150026004921a83df00240f740dd80120372045c009011500d60048034802b002400a40638012018a170c00924050b7e0048b5285b7002435a42d780122352168c00912010b360048a2e857700244cd42b380122452157c00915750aae0048b62853700245a4429780122a52138c00915e909960048ae884c30024593425380122d7a0e3c009038d090600489ae847b00244e6423380122512118c009165d08be0048b18842f0024587421180122cb20fcc009147d07a6004892683cf002456341dd801225ba0ecc00912e107460048950839f002453e41c38012263a0e0c00914e106f60048a688373002452a41b3801229ea0d6c00911d505f600489f282f300244f7416f801227820afc00913fd05760048a2282ab00245094153801228820a3c009141504fe0048b588277002450d413180122aaa097c009156904b60048ab88257002454f412580122d4208fc0091609044e0048962821f00245a2410d80122cea085c009159d03fe0048aa481c3002453040db80122b7c49480e115b614b427480db0a9d03860048adf12520384079d0ad026a029427780bd02ba05b40c940e19252348c5208abf01c20ddc570818121622b52070c5431251036e06d90ab1591036e1cc86c11e7624a2069c2c71f15031e065928506e602c2061d1250d8102c611992891ee102a60048b2f016202a42708b2a816302c459580a981522c9458940b180122cbc296913281530024597848d09da416a053c2970bb5027e1a18d26813b16e40ec40898132176a03bc3cf168d01be2fd8840807704d417490ad09ca415c0be80d30326068406181548047002409289fe8043489c350401b80122bfa00bc5f90bee2942005cb210013008400480d5003602a400581c1002e00ec00e88ff051a008a01dc0170042002c0e080a900120b34897929900760d3446040178012035400d80a9002e04bc04e40178042002406a80a9001607041cc8261002d006e00480a90042002c0e083990036235c06a828d002d002e03780a900ee002c00e801b1285002e054800901aa232c005830f061a251a03bc06f001201dc054801b016101de00480d50152002c289890b1196) (q (ReplayFast.packedGroup 6 0x61fe800083030ffc000417f87f600020bbc471000105ae1fc800082d30eec000416587e600020b1c3f10001056e1f7800082af0fb4000415387d600020a8c3e9000105361f38000828f0f94000414587c600020a0c3e1000104fe1e88000827b101c000413b8a2a0b2a098c2fd003904b6144828d153904a606d82d314ad047e27780148223184c09d410fa1ea0052086c06b243217940b940ff83320052078c111022a0382056c0010ba602b2070c193002903662e58000815f02bc08040d38826011a03fc3270bb501e601a86bd05cd018623b800080bf106c87440478442176a021c3cf0001008601082ae800702b4000c00321ea000400190b11279000e001800100862c42001c0431a46298c03889b700062cd2021c0430002085c85581d08087010c03084fb008e01e4861927d1a4628da023c7e90f0a1f8403080471f3e02cc038804300fe14543d389b51e8a3d240238071050a41d492c91d70282195c02f407f9e8a011c03889b31ea62cca030c04700e201844dc8b371a46000c532407989f644045664047808e000458480611626010c691860b161600046918a4f21861fa43c287e100fe269c0cd80790a2a14a42368429059610e42808df501660ee4248854b034206941b7813d095a13e4182407f8002047a03cc00100f1018602380010d7a018403cc11f0509018600080470d7a2c240308a99023e03644d34061808e000435e8b0904ba04344d34043808e010c35e8001161217ec18540439a46010a023cd23008e4274069828500023854309830306962c2a023c0d3050a348c3058e11008703c42fb85f914b50006000828d09f6348c0008043146e0d647b98a5c80030184070848b007600044db810f000226dc03080e1091600ec02180ff00290006000895300c20e6403c400180c203842458043008e26dc00a8f0d0001011e5a0806101c2122c01d8043021e2d1c02392210626298c03f92131419043e086806081ff2d1c0238fb114c503860708b4712a601848968b410086000430c832101b5038603083990d362b444a94043850a043c02140618092074414580ff01a20a340704043850a0184021807e80c30a141cc80611a4604a4143842111f104a672c84211219018632f831705ba0a141cc86c3033a13ec19980610c89043e06980351a4609745318287154d043600181a9050a04c40878129054e0432094c0030251043e08781299a4613ec51b410f83520a1427084930a5a477c3b08277061504366918a4f146e186452f40038006043c3f9903100fe043410b828d0091043635781468007043c0d482850e2a49640a087f30a560e2c27d810d0252089c81880470d6e01fc32b8003161a0da48418a0882531d8c38a81a9050a2b4c93f81290f762cfa086c10d025904c635e8e49114e0002097c4930245043e3f190c3021e2d1c087812d9e76254a087c7e32186043c3f190c3051a10bc144812902573cec00a4129955201d4589410f806a043a086c1a9050a49640a0838b1ea6475c7d98657021a017e0018b38808f0dfc02f831121860a1c023828d0fc201fc3cd8aa6823f034c588407f80fe047c571407fa1ea2bbc1388af701a60a144d181290d7a2be428a85f71a4629141b1807f113904a61a58a8f21ea2bbc06989a302ee2bc208fcaf7051a348c52241178b3e0f32000c6711e6a0002074ce590117007402440218c9a0d8434d82a701d204ac045831900860a5c08b81b501be008409741178d860a5c199865f0c8903a603882bb0352022c1b490f5026214549318297210605e2045c2bb0566037c0458d230599037e28a90b10261022e0959263052e022c19382ce8183086c140404983ba030402490ab1a46150c10881b306860d1c13f828702590306312811704a601dc8558210809307cc06f831101d2047c0248253018207dc074811f02820514121823c818304b40948211050e3ec40d94049806a045c09486c5042204b406f80e9023e197c02480db065a42ec10480091e71012606080e9023e012414385150366035401d412981be0cbc0a941178e6a08f40748151023d037e08b8129022e037c12980e9023e05340d98f79027e0e441a4823c829b03a408f80df04a6045c060818121ea00ea08bc14d006a1b1410886250012045a0a6c0df04a6084429180e9023e19a484487f30fc603440a681b281bf03a408f80df025a1cd411e815181a206cc821814d8182430c858803a82530bfc09640df8252035c89f823d01be04fa094c267001200d41338625025208f48f082110d8a045e0e48116825300d473780ef04221b140e440ef806a3d92074c0ef01d20e3420840e9806a03bc10886c9029a08f40ee812901d10536108914300ee094a077c1dd064e054a03ac075018605341c780ef068e0e9c13686a502c9053607783470a8501d607783470a8603bc061838f068e0e9c13680ef069615241aa823b0472122c216850f0926030c72c801900ea0592093c0910f490496014862f061103be0b2838f01de09f427d83691f26150c3ae410b8ac24c7a061c38f01860da47c9912505f60bcc5fb81091f1e0a02061c10b006a030c092832302b9042e093848d02160592093c12501860c941c79111002a25542458967079e06c2085c0ef04de042a061c14d024e0d2c34d80c31cb205946c1810902160b0c081414d824a) (ReplayFast.packedGroup 6 0x15405e811a824b334c3178cd48237053471f4119805e1c9c72240ed81da32440a6820481db058c0ba40e981da03a2085ccb1029a3a9a081c163028a3312076c163028a3302074cedd029a335a06cc48b002902f6017872701c501be05b828e8053164c2ca80e900de03b42a58365017a00a41118cb9198215842ae867b0cda330a05ec0290b2a16442e88163017a3b64074807100dd02f62e8816301d216442ca859700de00a406c80ed0a9638fc0178249039a038c05e8eda81db00d435f80e98052088c2ca8cc50b22165401480e91ddd02f63928627017903a601485970b2a392c2e885910b2a01bc01480d9005e038c39286270636404413390451de1036610c8e871d1a08641118ca702c63a0c2a580490c5e401c74440298ba2053410c82230b2e16442e8857b028a00a40748c97195600f406c40298ed601bc2cb85910ba215ec01480ed007a0f12076c223193e32740769007194103b631780490a963292074c5970446019c313831b1b3a099c8228ca1007a088c2c8857b208a0364670406f8432088c03085970b2a16442e8800702d601e407187250c4e01bc2e8859500c2088c10c8597000e05ac2c8807901c61c94313814d196e3a04808831b016e3b3a06cc0e30e5a3ebc01483c480f301e476640d7829a3b3a037ccb7195201bc05ec31b016f099c8224075a1ea1b22038c54b053901be0a68ca91b3e3322014c5d10b220184111806f005200d42178079086e0b7c0658070805301d4014406f885e00a42ca859306ca17442474033806a152c355402983a600a42ca85910ba200cc36080bd00de1b042e8862f01ae197405b40d78b8e401c08540bd8446060203cc14d198d01c60a68c7e80df10bc16f80cb059100ce217832f002900a611180610b2a164c2e8804900520d94037402980520c9c03b4029809217440b48219044601842cb85950b22171c2ae856100e201e43398137023200a421b8f83050200cc07b854b017901e602480758b2a164c1b240718ba205a403881d30d8101c602490450432088c2cb85950b22164c2e885c703020b1c1b28033826e042c73d8ea304d600ca037c049048a0c8c3388137023101862e8814100c2174403c803b0b2e16542c8859300ea01dc04b806f00e2035c19680db02ae326415881511912063465c40d782ae3264656839f04920ab409480a101b502b6313831a80eb119c77580c5086a088c10d8d111bd63abc74580f5073e16dc03390051ab901be0ab8c8e80c3119c2ca859125ca01bc2e880611a4600b40bb8061051a2c52016c02d14a101be2e8817700c201bc14d8467225a0052037c5d102ee018414d85d108ce16442ae85610cda01bc092807504c501be32e806e81434aec7a1407988ce16542c892e480e305040ab8cbc80df348c0f6818b016e3e7c03880b300f2028427d806e814329bc533898d14f227e409d40799f3e449435e891f22aa02842cc84ab095201e42a980fb015901be0f680b700e2062c691860b01b2035c357867100de084c01482890429036603a80b680df2d3c0378b0281af25fc50889f1143e27b41af80ec816f062c0a581ed1a46294c58b85fb01d226b405b8f99046a04b205bc14b01d226b41c581ed03162c5c06b814b01d226b4295838b03da062c58b8d2314a617ec58f861308da02dc08186b90fee27f43e7809b01b218fa05bc1ed0296348c529818b162e17ec07489ad163e184c09683771582123407d80b7023504b60f080a88237059c869854b000606d48038ce0816f052c6918a5303da062c1448a9d13fa05647dd828103fe02dc4a140e983da052c6918a5301d204b206bc0d702362c7a0c5c48b019a04140a5913121ea44bc82d818b1285052e1cc81f3091644c4360905b157a052a0f9c1ed051a07b400a81f31a4629bc92e87f30fc6218479d8a7883e707b4691833c83db348c27d896b14ee036c0f68b6101e642c40ce90ab160200ec4e482a3165107b679d896a83bb3e64305410b9e563ce40858f8a83af000c83381c8838f06ac268871d038d03160628ccb029a3b420eacedb02c632fa0e8c6a718d507260e4815b02ca334a0e4ccdb02c63c620ddcc95029a37ba0c0cce7029a3bba09ece9b1ae23cc45488dc0800300046698cbd02fe336a000c0011db204f477140018302000478c41b7836a334c0a28cbc836b05340b18ed883670514771416b800e4b1401e8cb6818b03140ab8cc0818b05ac06240178152005c52b85f9017e00ea0d8c027009106a687a80cb0285043e0a68cce80ef043c00a80492262251c24586c100ee42944b541a38686436a04ac095045d027e04f8f8c833731f40a28c8082eb0514647414982c605346ab41199da6053466640c58282332a010c02102e902f668981451a390256691802d802a00b4516828b007500b60de80bd007603a44c480950cbe475c01687f2812b0c5c18c8a47147202544ed402d837a005427d8a390516276c5168131131200b41748a67029202f60798a46805b192c04b81bd0e921f8c0cd8119034606845608345069a02f40628a6d005a3fbc079832b0292291a0cdc359056e0ae452381d7216906661198049051a0b420cbc1451d99062616f925082db3d3c3604045808a039a052c197031202940b680bd0341065e0cb8f5f0661065e0c4912480fb0f7c03e418787be0f6a040c3df0101)))) (q (q (ReplayFast.packedGroup 6 0x14c12c825703ca03f402b81a705420ce2029c0352472490c2f5802b84aa015a004c0ef00ae0b74005878f006a1b140268225005609640f2810522ea002474e8ceb00520474040402b801600d416b860b009a029c066802a809b002c026805301aa01ea029c03503d61e34305404d8016164401a80230c160b5c02e85d6804700d410082370175002e0058225004634ac0b78049051241640bc4031806a057402485f70bf20554968816e8047002c11285db05de008c018813903d100c67608cb51c7639fc02c80bc80470bbc01a815d02fa008c2b488268017002c06a800b0f1a002c2cb86a919f607c402681270192122401a8f8924a9002e01a8f6500a6171c01a82df05de062474d8ce7052a02a411781b90a2a430c3f487850f9e002c024816108da00c4836863e80a7012401a823f01de0bbc04a805302be05742fb829880a703bc823823f012a0bbc024808b006a015c03b80c70a2a17dc0108e9b051609ac120805303cd023e01a924080f700d41608fc480af01dc02b835d00f6022c01a80490d8a023c013862503de037414582bb01be22742f7863905ca4b4405a81e3043e0b6c761408f80ae0124146807b0116023c06881c2811f015c024828d00f601dc04780d10381023e1ae8f530fe61f8c3fd90ad01a203340de405780f6348c858805680f701ec119407d806a1b1417683730196035403680b11d8501ee024828d1a460b4202bc07701160994120822f00ae06e203ccce702ae3c3a03bc03501520764024828d039e0344047404d844a08ac026913480cb01d403285d280eb176c0038f8a80df03dc08481a080db032c1b9820304b639540cf406b82063b840a68cd880c3025c052403d9dce053466f4039807205440cb40399df2050476c402d8072176a00ec01d083200b42dc8039800e174a016d0c7003b03ec03c806101f200b401c803d003a051c6b5401d81f2061400a848b00ee044c00e813303464a6201ec02d030a01f403580fb01f2356c6878e871dc609a486687331eb2407c7218e291d560e7c777854b0566437c119403980c200b40c280fb01f201ec01e81471ab6343c7218583048e00e421791651ddd00f601e854b1e51018607c80750b8201bc016807d00da051c6b58dbd0142018404b80a505c6152c90b829504ce0b740e340a181b200f2036c06d01f2447407d8d5b1a1e36d40d580a100f6390c12f82471185028604b80a505c6485c755826705ba0e7c0e3407d9bd2051c702406f8b8201b404d848d242e082c061806e80eb03ec07c807500f3026c2468f9f00dd01d603a81471c0a347c6b590e51d2e028c71140759ab6343c6f48db51d0e028c2db81ab0fbd00be017807c80df0bb406780dc80c303ec0e2809700c23bb44fb40619a3e399412f824702dd016e0a68ee2807b00d435f8f28805b00b40ad81b2805b3b640a38f1880533bc40a68cea800f00a403085970b2a16442c985d1005a001c02d803d0436031403c806f055a401c03a862f01b64afc95d8f430d8101d606b8cc8807b00a4030802d0b2201d475b85931e16165c00385951d9a00f472287250c4e3a3c033831b1b3a028203ac57b0b2616442ca8061005200b42cb8007049201d439487430e4a189c11280971f0602dc0fa80f508b6005205bc2930c5e0c6c748407580ea076c96c8ea48143099c8228f0880b7018401685950ba2016c10d810f1da9016e016802900c2174402d4075807a46d41b88e4504923c2a037cea5029a32ba02dc597000e16542c9857b1daa3a4c969803d03be1c9431385931e2a16447878597000e072c2bd90071e2616c42f086cd0c863c5c96d82c680ab18bc74e8e751de21bf46b940438c5e3c940a28ef0805b015407d8f9f005a015404b80d905dd00b602a809701f2016c10d80290b2e16541d7802d03d201d4758402d80aa00a41d780fb059203e402d85d10436165c2ca85910b2615ec24586ab00de010c03a802d1c5634046a485b7086e092c01b92e6805b0ab412481db005a0c1c3928437027e189c68290bd19e101d673f8e3b0dfa3552021c48b0d560ebc07d80430492092c67c4043805a0c1c0218365065501be1db802d1de610dc6818cef0dfa33fa02dc5910052015402d848b012e005202dc035012e03bc36481e91d81015601485970b2a16442e8857b00aa123c217806f0142016c659814d1d55016e03a91d300b501d664f814d1c85016e65e805b023101be02a85910b2e174424792d1006a00a42ca8593016e01bc07280751de501be01a80491d6232b471686c9005e038c317824907321ca4756874300dd039601a85970b2a03940e782490d7e392a072c0490052165c2c985f90c9a07e47e181e90d7e0eaa05bc0550b2e1744247842f0af6051405b80e5029a327205bc5d10b2e00a402a804900e202da072cf9d0e1102de317814d196a329464a8ceb073e09243849045230e1ca2050c5910b2603940a68ce280ab0154245811e80ab01542e885950b2603a401485970b22122c07b82c9016e042c07580ed19723274669819b055a10dc51c80a1005903b60da814d1c7e016c05e40b78ba202da02ac5d10b2a03b401485970b22015405bc163005216542e880b7028a32b205bc5d10b26165434480e880ab042c02a8c8519723274669839f04921c2439287290f821d0c8e2828f016e335202ac1b50292) (ReplayFast.packedGroup 6 0x1c401e4045836e18bc036404380863bbc0a28f22807b00f402d8cda807f009c0188074807700c41068f4f0105000601a803b007e00740108000807f18e4003403b800e18e40038035002e01c402281be802f18cc79840159e52002631c862f1e55001e01f8015006a401c00a8053006a009c018803b0012005c0388059003a018c03b800680c7005401a801700e201640c7800a80b3401c0394017802a005c02bc035200d014e00a8031009300647dd400980b200fc00a80090c4900fe00a8031006a00fc7c1804e807f009c0d04033809208a41168d3b1f6d00be02884990245005600a804d0015001e00381471bdd009601a802180e201ca00bc00b006200d401040158062005c01a80148047008c0054017802e00d42ed80970015005e01880690ace009c07e8273006a01640178051007e01c400c85bd024600cc014818100a6009c0188025013e005a019c0310032126c0194053806a00c40138051007e01c400c803b0376060403b81a1031a002a01fc5670aba0f3424c8011001a364a017c0690062157401a803f00de01ac02783cd01c203fc007802f0092019c03f8106807f01640138300805703e40604027806a009c028805301f600ac0354027801603dc03c8035005a16f42dc805700a603ec0318071004e00fc03685e100fa01b4140808102c6355c6b4807a8103320c6538463029d01f602980fb006a01b407b8281028a05346b48c8500f7118c559406d83aa0514036403f81f6014c01a803f03aa05140a6812480f301e4005403d8c7200f203cc05301f601340014073807a051c0b28cc480d300d401640579a4600d40188013005e224430540539c7a0106020800a8097015c0974041806200d40268020807f03ec01880350c5e009c71e804b009a075a013c031006a009c0388013036d009e01a804d00d500160c2850f0986045400281830081004e0098071007e014c006849d004d00fe05580af1685009e6918ac10c15004e009803f1a46182a009c01300e601a4013816d01f60772034c0730006004e383880b20ce166c2c2829100fa0384009800f010201a403c807305b20be403d80212479020601f83a5057e182a034c05d00d2074203ec80b052203fa03dc07100560744878407980e2176c00ac021002901d669181dc80e700640164027804e01d2036c14d19a901160bf86331dd1009e0138151028a3b2a013c15b00e9008609a802300061c1c013822d064e00840ce80030e0e08a4039804500cf06440bd80f101cd0116001806d0096068201cc1c9037e18e4317816319b9009e0118f5f026a42ac033824c8047021404b80990046140c0138d23216201e43058039026a011201cc121007101e60d78f9880ef0e7c89d8d0880eb01d476481531dad01d60a081471ded0016086800480df0bdc002406d822e0012034cda30009019e079800480c7395c00240619c92001202ed05b00090166122800480af14b400240538a8e0012028c545000901362778004809314bc002403f8d7a001201ac48d000900c62458004805f153c002402b8a920012011c023004f03ec8564023843a0012010c19500c2064a00cc1591e9e0b02005c005002a122c89890f520b6001400a912f09160334082810100d2129c22a842b02e10026002848b0076348c52b800901f203ec7cc81a5017e182c1a18347003a0a0a004c009000a122c0954009800a348c52b8b23091600ec2148467166201bc07e80b3007e0142003ce0519e610dc6f340038846000a002cd23000a001c0cc40059a46001c02482ed004e001c002837900ad001e87a90ab00290016002800900ad00160028007043203ba004c007000a07f400486af000f06b400280070016030c0fe80d105d9002e00391050013001473480490016009a003c29d00ae0014729834b1c6100160028021000e00242ed80ef01a6106c1d882750969001e00480210b2e015c0038ff300310086005800680334a0c06e400b806a0dcc06580d50285002600282210136088c00380750016023405d4007800a001c0048223001700d435f83af00ad00260458007000a002c0048019096e176c04782a5009200d403186bf00623a6c2db806706363fd40c34009800a176c20d808f000e002c0458035053a002416f8dc1243a133c1704009a1ea0bb2003c0350d7e00240108005000e088c04d85d300ea0272010cdab05d9002e04b8088801336ac0d84005809200d40028009001600841b48023043e06a4015828905e900ae87a804900561454017402ba1ea0124015802f851206f2015c329005643d401a82df0d3a1fa43c280491f3e02cc144813b038100ae024864d051207e2011c04900c63ec40d64021806a05e41948020801700240d88005005616441b980cb0016008a015c3730196097c005c275033d002600280350012002c10f802b25a247ac063836700ad00ae024803500560bd4017828d015100be14e834a8057002c002802b053a0b44729832700ad00ae002800b043e001c00480490bf20a7473882471a4a339c74d82670056174c2dc828101ee01e2015c059005e02b4371400b800a0c44005829d069601f2004c311006a1644004800b00da080403e8f910bd644a2005c111009100262c8803500123e4430385eb225200aa004c03500123d6c02b40099faa4a12002c00b009a089400280ef0012)) (q (ReplayFast.packedGroup 3 0x1c01880350042003c0088071000618bc0144003806a00c40038021001e0044001802d003201c40c0401180d6004c0224003801e000c012800f8042001c01a800f0b2a166c01c80710029003e010802701fa001c0188035009e0f34008800f04e62d0c2b3801b00e200b400ac0150012005a00dc5090f5600e2007c03500620f34007804f000e012c01780ff01c20104005801b00fe019a010c027006200d40108f83009e0682010c0350066176c0108002806700d4803802701fa00c401a803304f608a4383803d0b3a00ea019c02701fa00c401a9045007600f438383cd25de003c0198092807b001c01a80030002) (q (ReplayFast.packedGroup 2 0xd400380150006017c00685db0056021c048802d0ace0144026806101f200c40078173003e0012007c02d0b7a1574032813c80130004001803100920072000c00301f2000402b8008800317bc01380011a4235b477380a3049610dc01b8587040e02e2004c00301f2001c01a8009005a011c2de80548007) (ReplayFast.packedGroup 1 0x16013400090ab1e760172000c0030062000470d80408003000c00080710045000600380350002002401f80430262)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33043 : (runProg 6 (evenMask 217) (s33043,get4 s33043 0) p33043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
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
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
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
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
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
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h20 h24 h35 h60 h63 h64 h72 h78 h80 h88 h103 h106 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u99 := (R u35 Z1765 35)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s33043 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4057 u12 12) u20 20),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z969,(R (R Z5369 u20 20) u120 120),Z969,Z969⟩,⟨Z1835,Z6388,Z1835,Z1835⟩,⟨Z2757,(R Z7472 u80 80),Z2757,Z2757⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z4422,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R Z1197 u88 88),Z5510,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2053 u8 8),Z6724,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u60 Z3061 60),Z7589,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R Z4961 u12 12),(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1404,(R Z5694 u120 120),Z1404,Z1404⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6958 u64 64),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3386,Z7804,Z3386,Z3386⟩⟩,⟨⟨Z595,Z5209,Z595,Z595⟩,⟨(R u29 Z1564 29),Z6024,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2525 49),Z7204,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4092 u12 12) u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1031,(R (R Z5408 u20 20) u120 120),Z1031,Z1031⟩,⟨(R Z1867 u99 99),Z6512,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R (R Z2835 u120 120) u127 127),Z7494,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z194,Z4536,Z194,Z194⟩,⟨(R u93 Z1292 93),(R Z5538 u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2171 106),Z6802,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7631 u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z4982 u12 12),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1442,(R Z5727 u103 103),Z1442,Z1442⟩,⟨(R u45 Z2393 45),(R Z7026 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3471,Z7825,Z3471,Z3471⟩⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R Z5239 u103 103),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨(R Z1629 u64 64),Z6108,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2557 113),Z7312,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4276 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1096 24),(R Z5439 u120 120),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1949,Z6608,Z1949,Z1949⟩,⟨Z2893,Z7525,Z2893,Z2893⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4921 u12 12) u20 20),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1344,Z5598,Z1344,Z1344⟩,⟨Z2212,Z6845,Z2212,Z2212⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z7726 u64 64),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z512,(R (R Z5004 u12 12) u103 103),Z512,Z512⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5775 u120 120),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2460 u64 64),Z7090,(R Z2460 u64 64),(R Z2460 u64 64)⟩,Z3546⟩,⟨⟨Z787,(R Z5286 u103 103),Z787,Z787⟩,⟨(R Z1735 u33 33),Z6212,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2614 113),(R Z7391 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3818⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z4352,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R Z1145 u88 88),Z5468,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1987,Z6668,Z1987,Z1987⟩,⟨(R u60 Z3007 60),Z7549,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4941 u12 12) u20 20),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1369,(R Z5648 u120 120),Z1369,Z1369⟩,⟨(R u106 Z2269 106),Z6874,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3341,(R Z7753 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z548,(R (R Z5030 u12 12) u103 103),Z548,Z548⟩,⟨(R u29 Z1507 29),(R Z5858 u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2508 113),Z7146,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3614⟩,⟨⟨Z908,(R Z5322 u20 20),Z908,Z908⟩,⟨(R u35 Z1819 35),(R Z6300 u80 80),(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u49 Z2682 49),(R (R Z7443 u64 64) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4064 u12 12),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z984,(R Z5376 u20 20),Z984,Z984⟩,⟨Z1855,Z6412,Z1855,Z1855⟩,⟨(R Z2783 u120 120),(R Z7477 u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u72 Z174 72),Z4450,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u24 Z1205 24),Z5516,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u72 Z2069 72),Z6754,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u60 Z3068 60),Z7593,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4967 u12 12),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1409,Z5708,Z1409,Z1409⟩,⟨(R u109 Z2322 109),(R Z6991 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3417,Z7808,Z3417,Z3417⟩⟩,⟨⟨Z605,Z5213,Z605,Z605⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6048,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2529 49),Z7251,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3682⟩⟩,⟨⟨⟨Z35,(R (R Z4108 u12 12) u120 120),Z35,Z35⟩,⟨(R Z1038 u88 88),Z5420,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u45 Z1873 45),Z6525,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7498,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4568,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1315,Z5549,Z1315,Z1315⟩,⟨(R u106 Z2178 106),Z6810,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3197,Z7691,Z3197,Z3197⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z4987 u12 12) u120 120),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1450,(R Z5739 u120 120),Z1450,Z1450⟩,⟨(R u45 Z2397 45),Z7047,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3491,(R Z7836 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z724,Z5259,Z724,Z724⟩,⟨(R Z1654 u88 88),Z6132,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2577 49),Z7316,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4300 u20 20) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1108 24),Z5448,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1960,Z6624,Z1960,Z1960⟩,⟨(R u113 Z2934 113),Z7529,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4925 u12 12),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1349,(R Z5604 u120 120),Z1349,Z1349⟩,⟨(R Z2236 u99 99),Z6859,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R (R Z3316 u120 120) u124 124),Z7741,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R Z534 u12 12),(R Z5010 u12 12),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1488 93),(R Z5791 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2469,(R Z7094 u64 64),Z2469,Z2469⟩,Z3564⟩,⟨⟨(R (R (R Z803 u8 8) u12 12) u14 14),(R Z5299 u120 120),(R (R (R Z803 u8 8) u12 12) u14 14),(R (R (R Z803 u8 8) u12 12) u14 14)⟩,⟨(R u106 Z1753 106),Z6228,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u60 Z2633 60),(R Z7403 u80 80),(R u60 Z2633 60),(R u60 Z2633 60)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4364,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1154 24),Z5476,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2031,Z6681,Z2031,Z2031⟩,⟨(R u63 Z3018 63),Z7554,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4946 u12 12) u20 20),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1382,Z5658,Z1382,Z1382⟩,⟨Z2275,Z6879,Z2275,Z2275⟩,⟨Z3355,Z7759,Z3355,Z3355⟩⟩,⟨⟨Z555,(R Z5042 u12 12),Z555,Z555⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5968,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u113 Z2512 113),Z7154,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3620⟩,⟨⟨Z930,(R Z5328 u20 20),Z930,Z930⟩,⟨(R u35 Z1823 35),(R Z6328 u80 80),(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨(R u113 Z2713 113),(R Z7448 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4072 u12 12),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1017,(R Z5384 u20 20),Z1017,Z1017⟩,⟨Z1859,Z6432,Z1859,Z1859⟩,⟨Z2787,(R (R Z7482 u64 64) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z179 72),Z4492,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u24 (R Z1223 u20 20) 24),(R Z5524 u103 103),(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨Z2083,(R Z6786 u80 80),Z2083,Z2083⟩,⟨(R (R u60 Z3077 60) u64 64),Z7608,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4971 u12 12) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1413,(R Z5713 u120 120),Z1413,Z1413⟩,⟨(R u45 Z2331 45),Z6998,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3427,Z7813,Z3427,Z3427⟩⟩,⟨⟨(R Z612 u80 80),(R Z5218 u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1582 93),Z6072,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2549 113),Z7280,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4216,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1044 29),(R Z5427 u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1936,Z6544,Z1936,Z1936⟩,⟨Z2846,Z7515,Z2846,Z2846⟩⟩,⟨⟨(R Z244 u77 77),(R Z4606 u120 120),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1327,(R Z5561 u103 103),Z1327,Z1327⟩,⟨(R (R u106 Z2185 106) u110 110),Z6832,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R Z3209 u110 110),(R Z7696 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4993 u12 12),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1461 u124 124),(R Z5748 u120 120),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2421 109),(R Z7076 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3498,(R Z7845 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z750,Z5266,Z750,Z750⟩,⟨(R (R Z1658 u80 80) u88 88),Z6152,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2588 49),Z7355,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4322,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1127,Z5455,Z1127,Z1127⟩,⟨Z1969,Z6640,Z1969,Z1969⟩,⟨(R u106 Z2989 106),Z7541,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4929 u12 12) u103 103),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1354,(R Z5613 u120 120),Z1354,Z1354⟩,⟨(R Z2240 u99 99),Z6863,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3320,Z7745,Z3320,Z3320⟩⟩,⟨⟨Z539,(R Z5016 u12 12),Z539,Z539⟩,⟨(R u93 Z1493 93),(R Z5807 u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2485 u80 80) u110 110),Z7118,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,Z3575⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5308 u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u35 Z1771 35),Z6256,(R u35 Z1771 35),(R u35 Z1771 35)⟩,⟨Z2670,(R Z7407 u80 80),Z2670,Z2670⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4378,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,(R Z5483 u103 103),Z1167,Z1167⟩,⟨Z2036,Z6693,Z2036,Z2036⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7560 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u72 Z334 72),(R Z4952 u12 12),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1388,(R Z5664 u103 103),Z1388,Z1388⟩,⟨(R u106 Z2283 106),(R Z6900 u64 64),(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3372,(R Z7765 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z559,(R Z5049 u12 12),Z559,Z559⟩,⟨(R u93 Z1533 93),Z5988,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2516 113),(R Z7166 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3639⟩,⟨⟨Z934,(R Z5346 u20 20),Z934,Z934⟩,⟨(R u35 Z1827 35),(R (R Z6348 u64 64) u80 80),(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨Z2736,(R Z7461 u80 80),Z2736,Z2736⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4080 u12 12),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1024,(R (R Z5391 u20 20) u103 103),Z1024,Z1024⟩,⟨Z1863,(R Z6448 u64 64),Z1863,Z1863⟩,⟨Z2803,(R (R Z7488 u64 64) u80 80),Z2803,Z2803⟩⟩,⟨⟨(R u72 Z185 72),Z4506,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1254,Z5532,Z1254,Z1254⟩,⟨(R u106 Z2164 106),Z6796,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7625,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z459,(R Z4977 u12 12),Z459,Z459⟩,⟨(R u60 Z1426 60),Z5720,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2383 45),Z7016,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3464,Z7818,Z3464,Z3464⟩⟩,⟨⟨(R Z617 u80 80),(R Z5227 u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1606,Z6088,Z1606,Z1606⟩,⟨(R u113 Z2553 113),(R Z7305 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4258 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1082 93),Z5434,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1945,Z6560,Z1945,Z1945⟩,⟨(R u24 Z2853 24),Z7520,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4636 u103 103) u120 120),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1333,(R Z5577 u120 120),Z1333,Z1333⟩,⟨(R u35 Z2197 35),Z6841,(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7710,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4998 u12 12) u120 120),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R Z1465 u124 124),(R Z5762 u103 103),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2453,Z7085,Z2453,Z2453⟩,⟨Z3505,(R Z7851 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5275,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1712,Z6192,Z1712,Z1712⟩,⟨(R u113 Z2602 113),Z7371,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4336,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1140,Z5462,Z1140,Z1140⟩,⟨(R Z1975 u110 110),(R Z6652 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7545 u64 64),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z315,(R Z4935 u12 12),Z315,Z315⟩,⟨Z1358,(R (R Z5628 u103 103) u120 120),Z1358,Z1358⟩,⟨(R u60 Z2248 60),(R Z6868 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3328,Z7749,Z3328,Z3328⟩⟩,⟨⟨Z544,(R Z5023 u12 12),Z544,Z544⟩,⟨(R u29 Z1501 29),(R (R Z5828 u103 103) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2494 49),Z7131,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3591⟩,⟨⟨(R Z904 u20 20),(R Z5317 u20 20),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u35 (R Z1788 u33 33) 35),Z6284,(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,⟨(R Z2678 u124 124),(R Z7421 u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3860⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z4402,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1192,Z5497,Z1192,Z1192⟩,⟨Z2044,(R Z6708 u64 64),Z2044,Z2044⟩,⟨(R u60 Z3054 60),(R Z7565 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4956 u12 12),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1394,Z5670,Z1394,Z1394⟩,⟨(R u45 Z2299 45),Z6949,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3378,Z7798,Z3378,Z3378⟩⟩,⟨⟨Z563,(R Z5197 u20 20),Z563,Z563⟩,⟨Z1553,Z6008,Z1553,Z1553⟩,⟨(R u113 Z2521 113),(R Z7196 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3645⟩,⟨⟨(R Z960 u20 20),(R Z5363 u20 20),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1831,Z6372,Z1831,Z1831⟩,⟨Z2749,(R Z7466 u80 80),Z2749,Z2749⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4058 u12 12) u20 20),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z979,(R Z5371 u20 20),Z979,Z979⟩,⟨Z1836,Z6396,Z1836,Z1836⟩,⟨Z2780,(R (R Z7473 u64 64) u80 80),Z2780,Z2780⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z4432,(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R Z1198 u88 88),Z5512,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2054 u8 8),Z6738,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u60 Z3062 60),Z7590,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R (R Z4962 u12 12) u120 120),(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1406,Z5696,Z1406,Z1406⟩,⟨(R u109 Z2318 109),Z6968,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3390,Z7805,Z3390,Z3390⟩⟩,⟨⟨Z599,Z5210,Z599,Z599⟩,⟨(R u29 Z1565 29),(R Z6028 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2526 49),Z7207,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4100 u12 12),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1035,(R Z5410 u20 20),Z1035,Z1035⟩,⟨(R Z1868 u99 99),Z6516,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7495,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4538 u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1293 93),(R Z5543 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2172 106),Z6804,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7632 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u42 42),(R (R Z4983 u12 12) u103 103),(R (R (R Z485 u12 12) u14 14) u42 42),(R (R (R Z485 u12 12) u14 14) u42 42)⟩,⟨Z1444,(R (R Z5728 u103 103) u120 120),Z1444,Z1444⟩,⟨(R u63 (R u45 Z2394 45) 63),Z7029,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3472,(R Z7826 u64 64),Z3472,Z3472⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),Z5248,(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨Z1639,(R Z6112 u80 80),Z1639,Z1639⟩,⟨(R u113 Z2558 113),Z7313,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4277 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1099 24),Z5441,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1950,Z6612,Z1950,Z1950⟩,⟨(R u49 Z2895 49),Z7526,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u78 Z282 78),(R Z4922 u12 12),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1346,Z5599,Z1346,Z1346⟩,⟨Z2219,Z6846,Z2219,Z2219⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7729 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z525,(R Z5006 u12 12),Z525,Z525⟩,⟨(R u93 Z1484 93),(R Z5779 u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2461 u64 64),Z7091,(R Z2461 u64 64),(R Z2461 u64 64)⟩,Z3547⟩,⟨⟨(R (R (R Z798 u8 8) u12 12) u14 14),(R Z5287 u103 103),(R (R (R Z798 u8 8) u12 12) u14 14),(R (R (R Z798 u8 8) u12 12) u14 14)⟩,⟨(R (R Z1736 u33 33) u42 42),Z6216,(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,⟨(R u113 Z2616 113),(R Z7398 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4354 u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1146,(R Z5469 u120 120),Z1146,Z1146⟩,⟨(R u35 Z1996 35),(R Z6672 u64 64),(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨(R u60 Z3009 60),Z7550,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z4942 u12 12) u20 20),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1370,Z5653,Z1370,Z1370⟩,⟨(R u106 Z2270 106),Z6875,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3351,Z7754,Z3351,Z3351⟩⟩,⟨⟨Z550,(R (R Z5031 u12 12) u103 103),Z550,Z550⟩,⟨(R u29 Z1509 29),(R Z5864 u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2509 113),Z7147,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3615⟩,⟨⟨Z920,(R (R Z5323 u20 20) u120 120),Z920,Z920⟩,⟨(R u35 Z1820 35),(R Z6312 u80 80),(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u49 Z2687 49),(R Z7445 u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4065 u12 12),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z985,(R Z5377 u20 20),Z985,Z985⟩,⟨Z1856,Z6420,Z1856,Z1856⟩,⟨(R Z2784 u120 120),(R (R Z7478 u64 64) u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z175,(R Z4454 u120 120),Z175,Z175⟩,⟨(R u24 Z1210 24),Z5519,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u72 Z2071 72),Z6766,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u60 Z3072 60),Z7594,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4968 u12 12),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1410,(R Z5709 u103 103),Z1410,Z1410⟩,⟨(R u109 Z2323 109),Z6994,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3422,Z7809,Z3422,Z3422⟩⟩,⟨⟨Z606,(R Z5214 u103 103),Z606,Z606⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6052,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2530 49),(R Z7256 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4116 u12 12),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1040 u88 88),Z5421,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 Z1906 109),Z6528,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2841,(R Z7500 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z227 65),(R Z4576 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1321,Z5554,Z1321,Z1321⟩,⟨(R u106 Z2182 106),Z6813,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3205 u110 110),Z7692,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u78 Z491 78),(R Z4989 u12 12),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1451,Z5741,Z1451,Z1451⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7054,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3493,(R Z7839 u64 64),Z3493,Z3493⟩⟩,⟨⟨Z729,(R Z5260 u103 103),Z729,Z729⟩,⟨(R Z1655 u80 80),Z6140,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 (R u35 Z2578 35) 49),Z7317,(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4308 u20 20),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1111 24),Z5449,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1962,(R Z6628 u64 64),Z1962,Z1962⟩,⟨Z2946,(R Z7530 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R Z4926 u12 12),(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1350,Z5606,Z1350,Z1350⟩,⟨(R Z2237 u99 99),Z6860,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3317,Z7742,Z3317,Z3317⟩⟩,⟨⟨(R Z536 u12 12),(R Z5012 u12 12),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1489 93),(R (R Z5792 u103 103) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2478,Z7099,Z2478,Z2478⟩,Z3566⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5301,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u106 Z1756 106),(R Z6232 u64 64),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u60 Z2645 60),(R Z7404 u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4370,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1155 24),(R Z5477 u120 120),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2032,Z6684,Z2032,Z2032⟩,⟨Z3045,Z7555,Z3045,Z3045⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4947 u12 12) u20 20),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1383,(R Z5659 u120 120),Z1383,Z1383⟩,⟨Z2277,(R Z6880 u64 64),Z2277,Z2277⟩,⟨Z3357,Z7760,Z3357,Z3357⟩⟩,⟨⟨Z556,(R (R Z5043 u12 12) u120 120),Z556,Z556⟩,⟨(R u93 Z1530 93),(R Z5972 u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2513 113),Z7158,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3632⟩,⟨⟨Z931,(R Z5330 u20 20),Z931,Z931⟩,⟨(R u35 Z1824 35),(R Z6332 u80 80),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u113 Z2714 113),(R Z7450 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4074 u12 12),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1018,(R Z5385 u20 20),Z1018,Z1018⟩,⟨Z1860,Z6436,Z1860,Z1860⟩,⟨(R u63 Z2795 63),(R Z7484 u80 80),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u72 Z180 72),Z4494,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u24 (R (R Z1224 u8 8) u20 20) 24),Z5526,(R u24 (R (R Z1224 u8 8) u20 20) 24),(R u24 (R (R Z1224 u8 8) u20 20) 24)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6791 u80 80),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7611 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4973 u12 12),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1414,Z5715,Z1414,Z1414⟩,⟨(R u45 Z2332 45),Z6999,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3460,(R Z7814 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R Z613 u80 80),Z5220,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1590 93),Z6076,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2550 113),Z7285,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4234,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1070 93),Z5431,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1937,Z6548,Z1937,Z1937⟩,⟨(R u24 Z2847 24),Z7516,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z247,(R Z4608 u120 120),Z247,Z247⟩,⟨Z1328,(R (R Z5562 u103 103) u120 120),Z1328,Z1328⟩,⟨(R (R u106 Z2187 106) u110 110),Z6834,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7705,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u78 Z497 78),(R (R Z4994 u12 12) u103 103),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R Z1462 u124 124),(R Z5753 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z7080 u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3500,Z7846,Z3500,Z3500⟩⟩,⟨⟨Z767,Z5268,Z767,Z767⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6156,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 (R u35 Z2589 35) 49),Z7356,(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩,Z3793⟩⟩,⟨⟨⟨Z88,Z4326,Z88,Z88⟩,⟨Z1131,Z5458,Z1131,Z1131⟩,⟨(R Z1971 u110 110),Z6644,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u106 Z2991 106),Z7542,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4931 u12 12),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1355,Z5615,Z1355,Z1355⟩,⟨(R Z2241 u99 99),Z6864,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3321,Z7746,Z3321,Z3321⟩⟩,⟨⟨Z541,(R (R Z5017 u12 12) u120 120),Z541,Z541⟩,⟨(R u93 Z1495 93),Z5809,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2487 u80 80) u110 110),Z7122,(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩,Z3585⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5313 u20 20),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u35 Z1772 35),Z6264,(R u35 Z1772 35),(R u35 Z1772 35)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7408 u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4384,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1186,(R (R Z5484 u103 103) u120 120),Z1186,Z1186⟩,⟨Z2038,Z6696,Z2038,Z2038⟩,⟨(R Z3049 u124 124),Z7562,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4953 u12 12),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1390,Z5666,Z1390,Z1390⟩,⟨(R Z2293 u124 124),(R Z6940 u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3373,(R Z7767 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z560,(R (R Z5052 u12 12) u120 120),Z560,Z560⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5992,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2517 113),(R Z7169 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3641⟩,⟨⟨Z936,(R Z5347 u20 20),Z936,Z936⟩,⟨(R u35 Z1828 35),Z6352,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨Z2742,(R Z7462 u80 80),Z2742,Z2742⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4084 u12 12),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1025,(R (R Z5392 u20 20) u103 103),Z1025,Z1025⟩,⟨Z1864,Z6496,Z1864,Z1864⟩,⟨(R u63 Z2807 63),Z7490,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u72 Z186 72),Z4516,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u29 Z1255 29),(R Z5534 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2165 106),Z6798,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3158,(R Z7626 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R Z4979 u12 12),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R (R Z1434 u12 12) u20 20),(R Z5721 u120 120),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u45 Z2384 45),Z7017,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3465,Z7819,Z3465,Z3465⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5230,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1618,Z6092,Z1618,Z1618⟩,⟨(R u113 Z2554 113),Z7307,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4266 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1083 93),(R Z5435 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1946,Z6564,Z1946,Z1946⟩,⟨(R u24 Z2856 24),(R Z7521 u64 64),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R Z4696 u120 120),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1337,Z5579,Z1337,Z1337⟩,⟨(R u35 Z2198 35),Z6842,(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7711 u64 64),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u78 Z502 78),(R Z5000 u12 12),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u29 Z1473 29),(R Z5763 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2456 u64 64),Z7087,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3506⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5279,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1725,Z6196,Z1725,Z1725⟩,⟨(R u113 Z2603 113),Z7377,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),(R Z4340 u103 103),(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R Z1142 u88 88),Z5464,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1976 u110 110),Z6656,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u60 Z3003 60),Z7546,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z316,(R (R Z4937 u12 12) u20 20),Z316,Z316⟩,⟨Z1359,(R Z5639 u120 120),Z1359,Z1359⟩,⟨(R u60 Z2250 60),Z6869,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3333,Z7750,Z3333,Z3333⟩⟩,⟨⟨Z545,(R Z5024 u12 12),Z545,Z545⟩,⟨(R u29 Z1502 29),(R Z5830 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z7132,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,Z3593⟩,⟨⟨(R Z905 u20 20),(R Z5318 u20 20),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u35 (R Z1789 u33 33) 35),Z6288,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7436 u80 80),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4406 u120 120),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1193,(R Z5499 u120 120),Z1193,Z1193⟩,⟨Z2047,(R Z6712 u64 64),Z2047,Z2047⟩,⟨(R u60 Z3055 60),(R Z7566 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u72 Z392 72),(R Z4957 u12 12),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1395,(R Z5676 u120 120),Z1395,Z1395⟩,⟨(R u45 Z2301 45),Z6951,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3382,Z7801,Z3382,Z3382⟩⟩,⟨⟨Z564,(R Z5198 u20 20),Z564,Z564⟩,⟨(R u29 Z1554 29),Z6012,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2522,(R Z7197 u80 80),Z2522,Z2522⟩,Z3647⟩,⟨⟨Z962,(R Z5364 u20 20),Z962,Z962⟩,⟨Z1832,Z6376,Z1832,Z1832⟩,⟨Z2750,(R (R Z7467 u64 64) u80 80),Z2750,Z2750⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4060 u12 12) u20 20),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z980,(R Z5373 u20 20),Z980,Z980⟩,⟨Z1837,(R Z6400 u64 64),Z1837,Z1837⟩,⟨(R Z2781 u120 120),(R Z7474 u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u72 Z172 72),Z4434,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z1199 u88 88),(R Z5513 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2055 u8 8),Z6741,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u60 Z3066 60),Z7591,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R Z4964 u12 12),(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1407,(R Z5698 u120 120),Z1407,Z1407⟩,⟨(R u109 Z2319 109),(R Z6970 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3412,Z7806,Z3412,Z3412⟩⟩,⟨⟨Z600,Z5211,Z600,Z600⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6036,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2527 49),Z7209,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4102 u12 12),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1036 u88 88),(R (R Z5413 u20 20) u120 120),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1869 u99 99),Z6520,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z7496,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z218,Z4556,Z218,Z218⟩,⟨Z1304,Z5546,Z1304,Z1304⟩,⟨(R u106 Z2176 106),(R Z6805 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z3183 u61 61),Z7689,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4985 u12 12),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1445,(R Z5730 u103 103),Z1445,Z1445⟩,⟨(R u45 Z2395 45),(R Z7030 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3488,(R Z7829 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R Z5254 u120 120),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨Z1645,Z6116,Z1645,Z1645⟩,⟨Z2575,Z7314,Z2575,Z2575⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4280 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1102,Z5444,Z1102,Z1102⟩,⟨Z1951,Z6616,Z1951,Z1951⟩,⟨(R u113 Z2921 113),Z7527,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R Z4923 u12 12),(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1347,(R Z5600 u103 103),Z1347,Z1347⟩,⟨Z2222,(R Z6847 u64 64),Z2222,Z2222⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z7731 u64 64),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z531,(R Z5007 u12 12),Z531,Z531⟩,⟨(R u93 Z1485 93),Z5781,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2466,Z7092,Z2466,Z2466⟩,Z3550⟩,⟨⟨(R (R (R Z799 u8 8) u12 12) u14 14),(R (R Z5288 u103 103) u120 120),(R (R (R Z799 u8 8) u12 12) u14 14),(R (R (R Z799 u8 8) u12 12) u14 14)⟩,⟨(R (R Z1737 u33 33) u42 42),Z6220,(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,⟨(R Z2626 u99 99),(R Z7400 u80 80),(R Z2626 u99 99),(R Z2626 u99 99)⟩,Z3823⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),(R Z4356 u120 120),(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R Z1147 u88 88),Z5471,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2001,Z6676,Z2001,Z2001⟩,⟨(R u63 Z3012 63),Z7552,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4943 u12 12) u20 20),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1376,Z5654,Z1376,Z1376⟩,⟨(R u106 Z2272 106),Z6876,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3352,Z7755,Z3352,Z3352⟩⟩,⟨⟨Z551,(R (R (R Z5032 u12 12) u103 103) u120 120),Z551,Z551⟩,⟨(R u93 Z1527 93),Z5956,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2510 113),Z7148,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3618⟩,⟨⟨Z921,(R Z5325 u20 20),Z921,Z921⟩,⟨(R u35 Z1821 35),(R Z6320 u80 80),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u49 Z2688 49),(R Z7446 u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R Z4066 u12 12),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z986,(R (R Z5378 u20 20) u120 120),Z986,Z986⟩,⟨Z1857,Z6424,Z1857,Z1857⟩,⟨Z2785,(R Z7480 u80 80),Z2785,Z2785⟩⟩,⟨⟨Z176,Z4462,Z176,Z176⟩,⟨(R u24 Z1216 24),Z5521,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u72 Z2074 72),(R Z6779 u80 80),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7596 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4969 u12 12),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1411,Z5711,Z1411,Z1411⟩,⟨(R u109 Z2325 109),Z6995,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3424,Z7810,Z3424,Z3424⟩⟩,⟨⟨Z607,Z5216,Z607,Z607⟩,⟨(R u93 Z1580 93),Z6060,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2531 49),Z7266,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4190 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1041 u88 88),Z5422,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1920 u103 103),(R Z6532 u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2843,Z7512,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z232 65),Z4584,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1322,Z5557,Z1322,Z1322⟩,⟨(R (R u106 Z2183 106) u110 110),Z6829,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R Z3207 u110 110),Z7693,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),(R Z4991 u12 12),(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨Z1453,(R Z5743 u120 120),Z1453,Z1453⟩,⟨(R u109 Z2409 109),(R Z7068 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3495,(R Z7842 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z747,Z5262,Z747,Z747⟩,⟨(R (R Z1656 u80 80) u88 88),Z6144,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2579 49),Z7318,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4314,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,(R Z5450 u120 120),Z1114,Z1114⟩,⟨Z1963,Z6632,Z1963,Z1963⟩,⟨(R u60 Z2959 60),Z7539,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),(R Z4927 u12 12),(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1351,Z5608,Z1351,Z1351⟩,⟨Z2238,Z6861,Z2238,Z2238⟩,⟨Z3318,Z7743,Z3318,Z3318⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z5013 u12 12) u103 103),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1490 93),(R Z5803 u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2483 u80 80) u110 110),Z7100,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,Z3572⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5303 u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1761,Z6244,Z1761,Z1761⟩,⟨(R Z2651 u20 20),(R Z7405 u80 80),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4374,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1158 24),Z5479,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2033,(R Z6688 u64 64),Z2033,Z2033⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7556 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u72 Z331 72),(R (R (R Z4948 u12 12) u20 20) u120 120),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1384,Z5661,Z1384,Z1384⟩,⟨(R u106 Z2279 106),Z6894,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3359,Z7761,Z3359,Z3359⟩⟩,⟨⟨Z557,(R Z5045 u12 12),Z557,Z557⟩,⟨(R u93 Z1531 93),Z5976,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2514 113),(R Z7162 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3633⟩,⟨⟨Z932,(R Z5334 u20 20),Z932,Z932⟩,⟨(R u35 Z1825 35),(R Z6336 u80 80),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u113 Z2719 113),(R Z7451 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4076 u12 12),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1019,(R (R Z5386 u20 20) u120 120),Z1019,Z1019⟩,⟨Z1861,Z6440,Z1861,Z1861⟩,⟨(R u63 Z2796 63),(R (R Z7485 u64 64) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z181,(R Z4497 u120 120),Z181,Z181⟩,⟨(R u24 (R (R Z1226 u8 8) u20 20) 24),Z5527,(R u24 (R (R Z1226 u8 8) u20 20) 24),(R u24 (R (R Z1226 u8 8) u20 20) 24)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z6792 u64 64) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7614,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4974 u12 12),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1417 60),(R Z5717 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2337 45),(R Z7000 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3462,(R Z7816 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R Z614 u80 80),Z5222,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1591 93),Z6080,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2551 113),(R Z7286 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4246,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1076 93),Z5432,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1940,Z6552,Z1940,Z1940⟩,⟨(R u24 Z2850 24),Z7517,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4614,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1329,Z5572,Z1329,Z1329⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z6838 u64 64),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7706,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u106 (R u78 Z498 78) 106),(R Z4996 u12 12),(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,⟨(R Z1463 u124 124),(R Z5757 u120 120),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2435,Z7082,Z2435,Z2435⟩,⟨Z3501,(R Z7848 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z768,(R Z5269 u103 103),Z768,Z768⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6168 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2590 49),Z7357,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4330,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1138,Z5459,Z1138,Z1138⟩,⟨(R Z1972 u110 110),Z6645,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2994 u124 124),Z7543,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4932 u12 12),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1356,(R Z5621 u120 120),Z1356,Z1356⟩,⟨Z2242,Z6865,Z2242,Z2242⟩,⟨Z3323,(R Z7747 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z542,(R Z5019 u12 12),Z542,Z542⟩,⟨(R u93 Z1497 93),(R Z5812 u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2490 49),(R Z7127 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3586⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5314 u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u35 (R Z1786 u33 33) 35),Z6272,(R u35 (R Z1786 u33 33) 35),(R u35 (R Z1786 u33 33) 35)⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7409 u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,Z3858⟩⟩,⟨⟨⟨(R Z139 u99 99),(R Z4390 u103 103),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1187,(R Z5486 u103 103),Z1187,Z1187⟩,⟨Z2041,(R Z6700 u64 64),Z2041,Z2041⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7563 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4954 u12 12),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1391,Z5667,Z1391,Z1391⟩,⟨(R u45 Z2297 45),(R Z6944 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3375,(R Z7768 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z561,(R Z5193 u20 20),Z561,Z561⟩,⟨(R u93 Z1535 93),Z6000,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2518 113),Z7182,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3642⟩,⟨⟨(R Z957 u20 20),(R Z5353 u20 20),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1829,Z6364,Z1829,Z1829⟩,⟨Z2743,(R Z7463 u80 80),Z2743,Z2743⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4088 u12 12),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1029,(R Z5403 u20 20),Z1029,Z1029⟩,⟨(R Z1865 u99 99),Z6504,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2810,Z7491,Z2810,Z2810⟩⟩,⟨⟨Z187,(R Z4524 u103 103),Z187,Z187⟩,⟨(R u93 Z1281 93),Z5536,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2166 106),Z6799,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7629 u64 64),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z481 u12 12) u14 14) u42 42),(R Z4980 u12 12),(R (R (R Z481 u12 12) u14 14) u42 42),(R (R (R Z481 u12 12) u14 14) u42 42)⟩,⟨Z1440,Z5723,Z1440,Z1440⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7020,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3469,Z7821,Z3469,Z3469⟩⟩,⟨⟨(R u78 Z714 78),Z5237,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u24 Z1620 24),Z6096,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u113 Z2555 113),Z7309,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4270 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1091,Z5437,Z1091,Z1091⟩,⟨Z1947,(R Z6568 u64 64),Z1947,Z1947⟩,⟨(R u24 Z2859 24),Z7523,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),(R Z4714 u120 120),(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1342,(R Z5590 u103 103),Z1342,Z1342⟩,⟨(R u35 Z2203 35),Z6843,(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨Z3306,Z7712,Z3306,Z3306⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),(R Z5002 u12 12),(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨(R u29 Z1475 29),(R (R Z5764 u103 103) u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2458 u64 64),Z7088,(R Z2458 u64 64),(R Z2458 u64 64)⟩,Z3531⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z5281 u120 120),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R (R Z1733 u33 33) u42 42),Z6204,(R (R Z1733 u33 33) u42 42),(R (R Z1733 u33 33) u42 42)⟩,⟨(R u113 Z2605 113),Z7383,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4346,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1143 u88 88),(R Z5465 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u35 Z1983 35),Z6660,(R u35 Z1983 35),(R u35 Z1983 35)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7547,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z318,(R (R Z4938 u12 12) u20 20),Z318,Z318⟩,⟨Z1360,Z5641,Z1360,Z1360⟩,⟨(R u60 Z2259 60),Z6870,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3335,Z7751,Z3335,Z3335⟩⟩,⟨⟨Z546,(R (R Z5025 u12 12) u120 120),Z546,Z546⟩,⟨(R u29 Z1504 29),(R (R Z5833 u103 103) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2506 113),Z7134,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3596⟩,⟨⟨(R Z906 u20 20),(R (R Z5319 u20 20) u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u35 (R Z1791 u33 33) 35),(R Z6292 u64 64),(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7438 u80 80),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4408 u120 120),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1195 u88 88),Z5501,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2051,Z6721,Z2051,Z2051⟩,⟨(R u60 Z3056 60),Z7578,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R (R Z4958 u12 12) u103 103),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1396,(R (R Z5683 u103 103) u120 120),Z1396,Z1396⟩,⟨(R u45 Z2303 45),Z6952,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3384,(R Z7802 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z593,(R (R Z5200 u20 20) u103 103),Z593,Z593⟩,⟨(R u29 Z1556 29),Z6016,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2523 49),(R Z7200 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3649⟩,⟨⟨Z967,(R Z5367 u20 20),Z967,Z967⟩,⟨Z1833,Z6380,Z1833,Z1833⟩,⟨Z2754,(R Z7468 u80 80),Z2754,Z2754⟩,(R Z4054 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4062 u12 12),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z983,(R (R Z5374 u20 20) u103 103),Z983,Z983⟩,⟨Z1838,Z6408,Z1838,Z1838⟩,⟨(R Z2782 u120 120),(R Z7476 u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u72 Z173 72),Z4448,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u24 Z1203 24),Z5515,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2056 u8 8),(R Z6747 u64 64),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u60 Z3067 60),Z7592,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z406,(R Z4966 u12 12),Z406,Z406⟩,⟨Z1408,(R Z5703 u120 120),Z1408,Z1408⟩,⟨(R u109 Z2320 109),Z6982,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3413,(R Z7807 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z601,Z5212,Z601,Z601⟩,⟨(R u29 Z1567 29),(R Z6044 u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2528 49),Z7242,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4104 u12 12),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1037 u88 88),Z5418,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1871,Z6524,Z1871,Z1871⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z7497,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4560 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1307,(R Z5547 u120 120),Z1307,Z1307⟩,⟨(R u106 Z2177 106),Z6808,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3195,Z7690,Z3195,Z3195⟩⟩,⟨⟨Z488,(R Z4986 u12 12),Z488,Z488⟩,⟨Z1447,Z5738,Z1447,Z1447⟩,⟨(R u63 (R u45 Z2396 45) 63),Z7039,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3489,Z7835,Z3489,Z3489⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),Z5258,(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6120,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),Z7315,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4298 u20 20) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1107 24),Z5445,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1957,Z6620,Z1957,Z1957⟩,⟨(R u113 Z2928 113),Z7528,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4924 u12 12),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1348,Z5603,Z1348,Z1348⟩,⟨Z2225,Z6858,Z2225,Z2225⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z7732 u64 64),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z5008 u12 12) u120 120),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1486 93),(R Z5784 u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2467,Z7093,Z2467,Z2467⟩,Z3563⟩,⟨⟨(R (R Z802 u8 8) u12 12),(R Z5290 u103 103),(R (R Z802 u8 8) u12 12),(R (R Z802 u8 8) u12 12)⟩,⟨(R u106 Z1749 106),Z6224,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2628,(R Z7401 u80 80),Z2628,Z2628⟩,Z3824⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z4362,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨Z1148,Z5475,Z1148,Z1148⟩,⟨Z2030,Z6680,Z2030,Z2030⟩,⟨Z3015,Z7553,Z3015,Z3015⟩⟩,⟨⟨(R Z325 u8 8),(R (R (R Z4944 u12 12) u20 20) u103 103),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1380,(R Z5655 u103 103),Z1380,Z1380⟩,⟨Z2273,(R Z6877 u64 64),Z2273,Z2273⟩,⟨Z3353,(R Z7758 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z554,(R (R Z5034 u12 12) u103 103),Z554,Z554⟩,⟨(R u93 Z1528 93),Z5960,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2511 113),Z7152,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3619⟩,⟨⟨Z923,(R Z5327 u20 20),Z923,Z923⟩,⟨(R u35 Z1822 35),(R Z6324 u80 80),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u113 Z2708 113),(R Z7447 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4070 u12 12),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z988,(R (R Z5382 u20 20) u103 103),Z988,Z988⟩,⟨Z1858,Z6428,Z1858,Z1858⟩,⟨(R Z2786 u120 120),(R Z7481 u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u72 Z178 72),Z4476,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),Z5522,(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6783 u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7607,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4970 u12 12),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,Z5712,Z1412,Z1412⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z6996,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z3425,(R Z7811 u64 64),Z3425,Z3425⟩⟩,⟨⟨Z611,Z5217,Z611,Z611⟩,⟨(R u93 Z1581 93),Z6064,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2532 49),Z7272,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4194,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1042,Z5426,Z1042,Z1042⟩,⟨Z1924,Z6540,Z1924,Z1924⟩,⟨(R u24 Z2844 24),Z7514,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4592 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1323,(R Z5560 u103 103),Z1323,Z1323⟩,⟨(R (R u106 Z2184 106) u110 110),Z6831,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R Z3208 u110 110),Z7694,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4992 u12 12),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1456,Z5745,Z1456,Z1456⟩,⟨(R u109 Z2412 109),(R Z7075 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3496,Z7844,Z3496,Z3496⟩⟩,⟨⟨Z748,Z5263,Z748,Z748⟩,⟨(R (R Z1657 u80 80) u88 88),Z6148,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 (R u35 Z2587 35) 49),Z7347,(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4318,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1120,Z5454,Z1120,Z1120⟩,⟨Z1966,Z6636,Z1966,Z1966⟩,⟨(R u106 Z2978 106),Z7540,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4928 u12 12),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1353,Z5612,Z1353,Z1353⟩,⟨(R Z2239 u99 99),(R Z6862 u64 64),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3319,Z7744,Z3319,Z3319⟩⟩,⟨⟨Z538,(R Z5015 u12 12),Z538,Z538⟩,⟨(R u93 Z1492 93),Z5805,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2484 u80 80) u110 110),(R Z7106 u64 64),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3574⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5305,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u35 Z1770 35),Z6252,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨Z2664,(R Z7406 u80 80),Z2664,Z2664⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4376,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1161,(R Z5482 u103 103),Z1161,Z1161⟩,⟨Z2035,Z6692,Z2035,Z2035⟩,⟨(R (R Z3047 u124 124) u127 127),Z7559,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4950 u12 12) u20 20),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1385,Z5663,Z1385,Z1385⟩,⟨(R u106 Z2281 106),Z6898,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3363,(R Z7762 u64 64),Z3363,Z3363⟩⟩,⟨⟨Z558,(R (R Z5047 u12 12) u120 120),Z558,Z558⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5980,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2515 113),Z7165,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3635⟩,⟨⟨Z933,(R Z5335 u20 20),Z933,Z933⟩,⟨(R u35 Z1826 35),(R Z6344 u80 80),(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨Z2734,(R (R Z7452 u64 64) u80 80),Z2734,Z2734⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4078 u12 12),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,(R Z5388 u20 20),Z1023,Z1023⟩,⟨Z1862,Z6444,Z1862,Z1862⟩,⟨Z2797,(R Z7486 u80 80),Z2797,Z2797⟩⟩,⟨⟨(R u72 Z184 72),(R Z4498 u120 120),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u24 (R (R Z1227 u8 8) u20 20) 24),(R Z5528 u120 120),(R u24 (R (R Z1227 u8 8) u20 20) 24),(R u24 (R (R Z1227 u8 8) u20 20) 24)⟩,⟨(R u109 Z2122 109),Z6793,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7618,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4975 u12 12) u120 120),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u60 Z1420 60),Z5719,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2382,Z7011,Z2382,Z2382⟩,⟨Z3463,(R Z7817 u64 64),Z3463,Z3463⟩⟩,⟨⟨(R Z616 u80 80),Z5225,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1593 93),Z6084,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2552 113),(R Z7293 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4254 u20 20),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1077 93),Z5433,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1943,Z6556,Z1943,Z1943⟩,⟨Z2852,Z7518,Z2852,Z2852⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4616,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1330,(R Z5573 u120 120),Z1330,Z1330⟩,⟨Z2189,Z6840,Z2189,Z2189⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7707,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z499,(R Z4997 u12 12),Z499,Z499⟩,⟨(R Z1464 u124 124),Z5759,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2446,Z7084,Z2446,Z2446⟩,⟨Z3503,Z7849,Z3503,Z3503⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z5273 u120 120),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6184,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 (R u35 Z2591 35) 49),Z7370,(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4334,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1139,(R Z5460 u120 120),Z1139,Z1139⟩,⟨(R Z1974 u110 110),Z6648,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2999,Z7544,Z2999,Z2999⟩⟩,⟨⟨Z300,(R (R Z4933 u12 12) u120 120),Z300,Z300⟩,⟨Z1357,Z5623,Z1357,Z1357⟩,⟨Z2247,Z6866,Z2247,Z2247⟩,⟨Z3325,Z7748,Z3325,Z3325⟩⟩,⟨⟨Z543,(R (R Z5021 u12 12) u103 103),Z543,Z543⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5824 u103 103) u120 120),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2491 49),Z7130,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3589⟩,⟨⟨Z883,(R Z5316 u20 20),Z883,Z883⟩,⟨(R u35 (R Z1787 u33 33) 35),Z6280,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,⟨(R Z2677 u120 120),(R (R Z7410 u64 64) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3859⟩⟩,⟨⟨⟨Z141,(R Z4392 u103 103),Z141,Z141⟩,⟨Z1191,(R Z5495 u120 120),Z1191,Z1191⟩,⟨Z2042,Z6704,Z2042,Z2042⟩,⟨(R Z3051 u127 127),Z7564,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4955 u12 12),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1392,(R Z5668 u120 120),Z1392,Z1392⟩,⟨(R u45 Z2298 45),Z6948,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3376,Z7797,Z3376,Z3376⟩⟩,⟨⟨Z562,(R Z5195 u20 20),Z562,Z562⟩,⟨(R u93 (R u78 Z1536 78) 93),Z6004,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2519 113),(R Z7188 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3644⟩,⟨⟨(R Z959 u20 20),(R Z5357 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1830,Z6369,Z1830,Z1830⟩,⟨Z2748,(R Z7464 u80 80),Z2748,Z2748⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4090 u12 12) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1030,(R Z5406 u20 20),Z1030,Z1030⟩,⟨(R Z1866 u99 99),Z6508,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z7493,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z191,Z4532,Z191,Z191⟩,⟨(R u93 Z1286 93),Z5537,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2170 106),Z6801,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7630,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z482 u12 12) u14 14) u42 42),(R Z4981 u12 12),(R (R (R Z482 u12 12) u14 14) u42 42),(R (R (R Z482 u12 12) u14 14) u42 42)⟩,⟨Z1441,(R Z5726 u103 103),Z1441,Z1441⟩,⟨(R u45 Z2386 45),Z7022,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3470,Z7823,Z3470,Z3470⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z5238,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u24 Z1623 24),(R Z6100 u64 64),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2556 113),Z7310,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4274 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,Z5438,Z1095,Z1095⟩,⟨Z1948,Z6604,Z1948,Z1948⟩,⟨(R Z2861 u64 64),Z7524,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4716 u120 120),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1343,(R Z5594 u120 120),Z1343,Z1343⟩,⟨(R u35 Z2209 35),Z6844,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z7725,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),(R Z5003 u12 12),(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨(R u29 Z1477 29),(R Z5766 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2459 u64 64),Z7089,(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3545⟩,⟨⟨(R Z776 u77 77),Z5283,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R (R Z1734 u33 33) u42 42),Z6208,(R (R Z1734 u33 33) u42 42),(R (R Z1734 u33 33) u42 42)⟩,⟨(R u113 Z2612 113),Z7390,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4350,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1144 u88 88),Z5467,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u35 Z1984 35),Z6664,(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7548,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z320,(R (R Z4939 u12 12) u20 20),Z320,Z320⟩,⟨Z1368,(R Z5643 u120 120),Z1368,Z1368⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z6873 u64 64),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3339,Z7752,Z3339,Z3339⟩⟩,⟨⟨Z547,(R Z5027 u12 12),Z547,Z547⟩,⟨(R u29 Z1505 29),(R Z5853 u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2507 113),Z7145,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3613⟩,⟨⟨(R Z907 u20 20),(R Z5321 u20 20),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1818,(R Z6296 u80 80),Z1818,Z1818⟩,⟨Z2681,(R Z7442 u80 80),Z2681,Z2681⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4414,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1196 u88 88),(R Z5504 u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2052 u8 8),Z6723,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u60 Z3060 60),(R Z7587 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z4960 u12 12),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1400,Z5693,Z1400,Z1400⟩,⟨(R u45 Z2305 45),Z6956,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3385,Z7803,Z3385,Z3385⟩⟩,⟨⟨Z594,(R Z5202 u20 20),Z594,Z594⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6020,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2524 49),Z7202,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3651⟩,⟨⟨Z968,(R Z5368 u20 20),Z968,Z968⟩,⟨Z1834,Z6384,Z1834,Z1834⟩,⟨Z2755,(R Z7471 u80 80),Z2755,Z2755⟩,(R Z4056 u12 12)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33043 ok33043)
