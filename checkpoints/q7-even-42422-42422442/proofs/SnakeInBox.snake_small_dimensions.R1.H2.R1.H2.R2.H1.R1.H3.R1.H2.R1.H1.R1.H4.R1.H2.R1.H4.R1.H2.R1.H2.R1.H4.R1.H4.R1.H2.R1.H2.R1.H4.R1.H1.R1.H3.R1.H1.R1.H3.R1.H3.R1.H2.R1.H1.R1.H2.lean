import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s29451 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 57349) (lf 57349)) (node (lf 128105521160357) (lf 8855211860285916020764) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874249) (lf 138001058529300) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792233005) (lf 134152768061556) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1140924423) (lf 900827138327379996) (lf 1140924423) (lf 1140924423)) (node (lf 131403519221927) (lf 8855337967672552390696) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843418129) (lf 1130537660177088582) (lf 62127843418129) (lf 62127843418129)) (lf 16577896691)) (node (node (lf 10035389073414974177288) (lf 10939433024) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11437512784544503578662) (lf 9298077843139431333934) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510321749) (lf 1107960283043332104) (lf 6510321749) (lf 6510321749)) (lf 210014640521278)) (node (node (lf 319523) (lf 1008900880973791248) (lf 319523) (lf 319523)) (node (lf 16980091061) (lf 1135024762163740736) (lf 16980091061) (lf 16980091061)) (node (lf 15906676901) (lf 1062930883168305172) (lf 15906676901) (lf 15906676901)) (lf 3391797))) (node (node (node (lf 1597579) (lf 3424633) (lf 1597579) (lf 1597579)) (node (lf 11611234443) (lf 8264961085922410414108) (lf 11611234443) (lf 11611234443)) (node (lf 8560262138234951729288) (lf 138001058676774) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104127590605) (lf 118760410644548) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1006739467) (lf 900827139132686376) (lf 1006739467) (lf 1006739467)) (node (lf 97318457409704) (lf 7527082324569524437036) (lf 97318457409704) (lf 97318457409704)) (node (lf 12544200348022960848916) (lf 1130538761970434152) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 68727329169461)) (node (node (lf 5704491029) (lf 112161125466188) (lf 5704491029) (lf 5704491029)) (node (lf 105015642742935) (lf 9298059832039456702516) (lf 105015642742935) (lf 105015642742935)) (node (lf 794719) (lf 738667310071709708) (lf 794719) (lf 794719)) (lf 3416479)) (node (node (lf 99517413499013) (lf 918834384642424848) (lf 99517413499013) (lf 99517413499013)) (node (lf 175926223028284) (lf 8265105227498765598796) (lf 175926223028284) (lf 175926223028284)) (node (lf 16577798375) (lf 1108004265656238102) (lf 16577798375) (lf 16577798375)) (lf 3178821))) (node (node (node (lf 11074084997) (lf 3441023) (lf 11074084997) (lf 11074084997)) (node (lf 95119232770189) (lf 7896125283639350624284) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 138004279984232) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192090799) (lf 972886384317087812) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 81000833945388945089052676) (lf 918828892922937388) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1482805) (lf 8265042159511796252716) (lf 1482805) (lf 1482805)) (node (lf 135804116164807) (lf 972859992011096072) (lf 135804116164807) (lf 135804116164807)) (lf 7986896951)) (node (node (lf 12282159251) (lf 138546787287107) (lf 12282159251) (lf 12282159251)) (node (lf 499763) (lf 900819986669961270) (lf 499763) (lf 499763)) (node (lf 1892581) (lf 118756651696140) (lf 1892581) (lf 1892581)) (lf 3440913)) (node (node (lf 127005338443943) (lf 1135017065582231568) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681079912863791333380) (lf 1130485978969063432) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789404873) (lf 882795692287361060) (lf 132506789404873) (lf 132506789404873)) (lf 3244369))) (node (node (node (lf 4764852231) (lf 10939432976) (lf 4764852231) (lf 4764852231)) (node (lf 1433647) (lf 810740296198815784) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 1130512371275055172) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192107241) (lf 127557845188688) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 25839664226311) (lf 918833290969448500) (lf 25839664226311) (lf 25839664226311)) (node (lf 134702591025317) (lf 8264961095818015064110) (lf 134702591025317) (lf 134702591025317)) (node (lf 778333) (lf 101164197216264) (lf 778333) (lf 778333)) (lf 2056435)) (node (node (lf 10478164998020038606860) (lf 1134992876326060048) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056371) (lf 109956800512064) (lf 2056371) (lf 2056371)) (node (lf 7315726437) (lf 118759604994062) (lf 7315726437) (lf 7315726437)) (lf 3522845)) (node (node (lf 57727112241161) (lf 756690503600504860) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490512007) (lf 1130538755527983112) (lf 13490512007) (lf 13490512007)) (node (lf 16040960235) (lf 882806693175001126) (lf 16040960235) (lf 16040960235)) (lf 3375457)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104984289417) (lf 7379481341585722294300) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595147973) (lf 1130534358286712852) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104396091627) (lf 14496956496) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 4899086345) (lf 85767544659996) (lf 4899086345) (lf 4899086345)) (node (lf 131403384971407) (lf 8265060171711282511912) (lf 131403384971407) (lf 131403384971407)) (node (lf 62128917192721) (lf 138004279394384) (lf 62128917192721) (lf 62128917192721)) (lf 16577880243)) (node (node (lf 1543675923) (lf 123156241842240) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957927) (lf 819754092523339828) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241820749) (lf 1098997065461956616) (lf 6241820749) (lf 6241820749)) (lf 16913400032)) (node (node (lf 1466531) (lf 918829986595848208) (lf 1466531) (lf 1466531)) (node (lf 1135011022027194524) (lf 918844280784126024) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 1892455) (lf 1108004265522020372) (lf 1892455) (lf 1892455)) (lf 3408183))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 8633859947400709554314) (lf 918820090991345692) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7181279307) (lf 138003206160422) (lf 7181279307) (lf 7181279307)) (node (lf 9298240007368016167116) (lf 14497022032) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11476787339) (lf 92369916166184) (lf 11476787339) (lf 11476787339)) (node (lf 131953275027624) (lf 7527091331768779194412) (lf 131953275027624) (lf 131953275027624)) (node (lf 1761367) (lf 1130538762238869612) (lf 1761367) (lf 1761367)) (lf 138554908754148)) (node (node (lf 99516339626117) (lf 1008918473160097859) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 1080962874132299828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585320401457348688) (lf 96766419140620) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3547567)) (node (node (lf 8412490009117514285188) (lf 1080963973643681808) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 21475369020) (lf 9298167931624653324364) (lf 21475369020) (lf 21475369020)) (node (lf 16040911047) (lf 828753601907441700) (lf 16040911047) (lf 16040911047)) (lf 3342661))) (node (node (node (lf 13221601413) (lf 107213658325027) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577765) (lf 1080949679992766492) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939107644646129676) (lf 138005085290612) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943791) (lf 1062957271447371844) (lf 16040943791) (lf 16040943791))) (node (node (lf 95118293049477) (lf 1008900880973791267) (lf 95118293049477) (lf 95118293049477)) (node (lf 11363716799950764785684) (lf 8265060173910305767468) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1108004270019068102) (lf 972867688592605192) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 135805928259798)) (node (node (lf 14429642887) (lf 756690501989793808) (lf 14429642887) (lf 14429642887)) (node (lf 516139) (lf 9298059833138968330294) (lf 516139) (lf 516139)) (node (lf 1876131) (lf 1062968268711362572) (lf 1876131) (lf 1876131)) (lf 3162391)) (node (node (lf 100617059360903) (lf 1080976068271767568) (lf 100617059360903) (lf 100617059360903)) (node (lf 125907571875973) (lf 138001058430984) (lf 125907571875973) (lf 125907571875973)) (node (lf 132506789388457) (lf 1062939679261327396) (lf 132506789388457) (lf 132506789388457)) (lf 3490133))) (node (node (node (lf 9597689991) (lf 123158389325840) (lf 9597689991) (lf 9597689991)) (node (lf 61027123585063) (lf 819747495453573160) (lf 61027123585063) (lf 61027123585063)) (node (lf 16040681615) (lf 138003206406212) (lf 16040681615) (lf 16040681615)) (node (lf 132507192074417) (lf 135254426697808) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1215997189231337478) (lf 1008913530995081268) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 6936804533563976614036) (lf 95663149285422) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 778323) (lf 1107986672530669576) (lf 778323) (lf 778323)) (lf 1711436585663037500)) (node (node (lf 14832345237) (lf 900812289282998288) (lf 14832345237) (lf 14832345237)) (node (lf 4362575925) (lf 1135017065582231616) (lf 4362575925) (lf 4362575925)) (node (lf 7852630117) (lf 1044953870336065550) (lf 7852630117) (lf 7852630117)) (lf 3309861)) (node (node (lf 1333122667058069512) (lf 7895963154052764991516) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 15503777927) (lf 138001058463756) (lf 15503777927) (lf 15503777927)) (node (lf 16040943787) (lf 1062950678270148646) (lf 16040943787) (lf 16040943787)) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3441009) (lf 1335429) (lf 1335429)) (node (lf 8560081976655523119240) (lf 7379508363183486566428) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128106595147913) (lf 138000521789476) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127639725) (lf 127557845778536) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 110512261111941) (lf 1008913529384468508) (lf 110512261111941) (lf 110512261111941)) (node (lf 8781442908838841073806) (lf 1080956277062533160) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5839167571) (lf 138005219033168) (lf 5839167571) (lf 5839167571)) (lf 8389566579)) (node (node (lf 12013723795) (lf 131948912074816) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 98961684168756) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241755165) (lf 792711609138135052) (lf 6241755165) (lf 6241755165)) (lf 1966304)) (node (node (lf 88255274414894044227608610) (lf 1135002771930857488) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 532543) (lf 1008916274136907848) (lf 532543) (lf 532543)) (node (lf 7047274535) (lf 101166882144278) (lf 7047274535) (lf 7047274535)) (lf 3350935))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 11068316684945203691532) (lf 1134992876326354972) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1925323) (lf 1130537658029604902) (lf 1925323) (lf 1925323)) (node (lf 9298240007367613317292) (lf 127557845844072) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1155085) (lf 1080971124227833896) (lf 1155085) (lf 1155085)) (node (lf 3557187603) (lf 918828887084367916) (lf 3557187603) (lf 3557187603)) (node (lf 12618104422856248672278) (lf 828739306377019400) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1135041812513980596)) (node (node (lf 98966046916740) (lf 1135019267223158860) (lf 98966046916740) (lf 98966046916740)) (node (lf 9076653868811560468630) (lf 900819985864589366) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 193520556802128) (lf 891813890684928012) (lf 193520556802128) (lf 193520556802128)) (lf 3293449)) (node (node (lf 30239724216359) (lf 117653516058640) (lf 30239724216359) (lf 30239724216359)) (node (lf 680003) (lf 1135030259721961556) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 96768029753380) (lf 15503777959) (lf 15503777959)) (lf 3260743))) (node (node (node (lf 7231862348606289805445) (lf 107212852920336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915460010125) (lf 774711499179786280) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871693) (lf 16845832272) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856946281) (lf 1108004268743245892) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 774704907278172292) (lf 1135001675037114412) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702591025331) (lf 1080958476085788716) (lf 134702591025331) (lf 134702591025331)) (node (lf 1108003719927611542) (lf 101166882029576) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 135805122822326)) (node (node (lf 18790662164) (lf 819740897712504848) (lf 18790662164) (lf 18790662164)) (node (lf 1564861) (lf 963870381587464246) (lf 1564861) (lf 1564861)) (node (lf 1892515) (lf 9076870017950147264524) (lf 1892515) (lf 1892515)) (lf 3424537)) (node (node (lf 6715398561535624495238) (lf 131948912214032) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1026930679425286276) (lf 1130512367248523272) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1080992019110461608) (lf 1044953871812460580) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3424599))) (node (node (node (lf 10134610055) (lf 756694358065217564) (lf 10134610055) (lf 10134610055)) (node (lf 11142328842320922066958) (lf 92364614402088) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15973564558) (lf 1130537660042870852) (lf 15973564558) (lf 15973564558)) (node (lf 16175177905) (lf 1108013066178445416) (lf 16175177905) (lf 16175177905))) (node (node (lf 1171591) (lf 100066497560630) (lf 1171591) (lf 1171591)) (node (lf 9002857884217955877012) (lf 1135002771931004974) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810643) (lf 8560172030501967134728) (lf 1810643) (lf 1810643)) (lf 16980549869)) (node (node (lf 1237135) (lf 783720896249823248) (lf 1237135) (lf 1237135)) (node (lf 4094074925) (lf 1080976068271767616) (lf 4094074925) (lf 4094074925)) (node (lf 7852564517) (lf 118759068172308) (lf 7852564517) (lf 7852564517)) (lf 3309863)) (node (node (lf 97318121824393) (lf 6641602571436743295004) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259987013) (lf 1130531059214909452) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727060930667) (lf 1044953871946678310) (lf 68727060930667) (lf 68727060930667)) (lf 3195235)))) (node (node (node (node (lf 1335431) (lf 3195253) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 819740898383806492) (lf 1400875) (lf 1400875)) (node (lf 128107668906121) (lf 1130534359360454692) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057823917) (lf 1108015262517346412) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 900812293645844612) (lf 1134992876326379548) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 97318524526761) (lf 783720897457799212) (lf 97318524526761) (lf 97318524526761)) (node (lf 16309182611) (lf 138005219836022) (lf 16309182611) (lf 16309182611)) (lf 8389566549)) (node (node (lf 1220629) (lf 109956800512067) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 1135006070465888308) (lf 135802102669463) (lf 135802102669463)) (node (lf 16980353229) (lf 792714907673067532) (lf 16980353229) (lf 16980353229)) (lf 3195139)) (node (node (lf 95119098552453) (lf 1008905279020367888) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819292335) (lf 9298239987019668127816) (lf 12819292335) (lf 12819292335)) (node (lf 7986798663) (lf 118759605059606) (lf 7986798663) (lf 7986798663)) (lf 3473729))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (node (lf 11068532865973856010252) (lf 8265042150715703230492) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 59928551710733) (lf 138001864065092) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449960495) (lf 1108013064030961768) (lf 7449960495) (lf 7449960495))) (node (node (lf 42333143965709) (lf 810742501865848876) (lf 42333143965709) (lf 42333143965709)) (node (lf 12282388627) (lf 1080958476085624876) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748119) (lf 828740405888663560) (lf 119311441748119) (lf 119311441748119)) (lf 974935)) (node (node (lf 5838659603) (lf 123158389325908) (lf 5838659603) (lf 5838659603)) (node (lf 101717040857256) (lf 1008906378532094006) (lf 101717040857256) (lf 101717040857256)) (node (lf 843877) (lf 1062950676525318156) (lf 843877) (lf 843877)) (lf 3211535)) (node (node (lf 88859811120682653817520134) (lf 918844280247222288) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728707) (lf 137997836312584) (lf 1728707) (lf 1728707)) (node (lf 7584161865) (lf 101166076264484) (lf 7584161865) (lf 7584161865)) (lf 3457353))) (node (node (node (lf 2617319431) (lf 100066497314832) (lf 2617319431) (lf 2617319431)) (node (lf 8707655931444491223180) (lf 7379481348182792060968) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062970472097464516) (lf 138004682702958) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1657386792662171752) (lf 1062958370958999622) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 7527046286980775231620) (lf 1008901980485435427) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103916265447589) (lf 9298239971626505338924) (lf 103916265447589) (lf 103916265447589)) (node (lf 15034163414) (lf 1044931879700856840) (lf 15034163414) (lf 15034163414)) (lf 25233899636)) (node (node (lf 1286173) (lf 85767544340496) (lf 1286173) (lf 1286173)) (node (lf 1564851) (lf 8855446061760190873654) (lf 1564851) (lf 1564851)) (node (lf 1990851) (lf 96766553358350) (lf 1990851) (lf 1990851)) (lf 3391773)) (node (node (lf 8486322024707295297670) (lf 1135024762163740688) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736542807803314182) (lf 1130531058946473992) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1080992018976014504) (lf 101166882275366) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3391835))) (node (node (node (lf 13355901063) (lf 89620667170844) (lf 13355901063) (lf 13355901063)) (node (lf 97318524510351) (lf 1134999473396121640) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843418185) (lf 118760543928347) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986913395) (lf 9076897092324469669996) (lf 7986913395) (lf 7986913395))) (node (node (lf 44531361898509) (lf 109955995164736) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424633258023) (lf 9298059828740921819182) (lf 65424633258023) (lf 65424633258023)) (node (lf 2056403) (lf 8560181037701221892104) (lf 2056403) (lf 2056403)) (lf 9335178535360133824700)) (node (node (lf 1843357) (lf 900814488306286608) (lf 1843357) (lf 1843357)) (node (lf 8389107757) (lf 131948912214080) (lf 8389107757) (lf 8389107757)) (node (lf 15638241477) (lf 118759605043220) (lf 15638241477) (lf 15638241477)) (lf 3391789)) (node (node (lf 101716705222821) (lf 7527046286976412385308) (lf 101716705222821) (lf 101716705222821)) (node (lf 57729259986953) (lf 138001058480142) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930637) (lf 12349472848) (lf 68727060930637) (lf 68727060930637)) (lf 3178857))))) (node (node (node (node (node (lf 90117) (lf 3195245) (lf 90117) (lf 90117)) (node (lf 128104447385737) (lf 9297933718055750565916) (lf 128104447385737) (lf 128104447385737)) (node (lf 12101424440460528091144) (lf 1130511268542185492) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 110016824881924623630630988) (lf 135252279689334) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 2751537159) (lf 918823944650850332) (lf 2751537159) (lf 2751537159)) (node (lf 131404458762415) (lf 9298059825442386935848) (lf 131404458762415) (lf 131404458762415)) (node (lf 62128917192777) (lf 1130538759688732742) (lf 62128917192777) (lf 62128917192777)) (lf 16443662547)) (node (node (lf 1225023080250851340) (lf 5637693504) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 11437512784544503578646) (lf 963865983540953134) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510321741) (lf 1044953869933412360) (lf 6510321741) (lf 6510321741)) (lf 210014103650366)) (node (node (lf 1351843) (lf 1080958476085461008) (lf 1351843) (lf 1351843)) (node (lf 12684992669) (lf 1080987063388209216) (lf 12684992669) (lf 12684992669)) (node (lf 16443547845) (lf 1044953870738718740) (lf 16443547845) (lf 16443547845)) (lf 3424565))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 15772000427) (lf 8855256896282189807644) (lf 15772000427) (lf 15772000427)) (node (lf 1044953874296258696) (lf 1130511269750145062) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139104127590573) (lf 108863999836230) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9597722763) (lf 918826688060915747) (lf 9597722763) (lf 9597722763)) (node (lf 1080961229026328744) (lf 8264952087519248678956) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12544308438262509879316) (lf 1130534364192292972) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 112434676543674628493180980)) (node (node (lf 5704687637) (lf 112155823800387) (lf 5704687637) (lf 5704687637)) (node (lf 135802505322663) (lf 918833285667848244) (lf 135802505322663) (lf 135802505322663)) (node (lf 778327) (lf 828753600296828940) (lf 778327) (lf 778327)) (lf 3449251)) (node (node (lf 125906229502117) (lf 100061195714576) (lf 125906229502117) (lf 125906229502117)) (node (lf 175926223028284) (lf 8855401037858544992332) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638257863) (lf 8707908120375079010326) (lf 15638257863) (lf 15638257863)) (lf 3195205))) (node (node (node (lf 13221568645) (lf 3473791) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125925) (lf 8855355975473992138780) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344237589254090412032012) (lf 138004548419692) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175194343) (lf 8560181070686570725444) (lf 16175194343) (lf 16175194343))) (node (node (lf 95118293049483) (lf 94568939421740) (lf 95118293049483) (lf 95118293049483)) (node (lf 29140480991253) (lf 8855337969871575646252) (lf 29140480991253) (lf 29140480991253)) (node (lf 118211661586583) (lf 792723703497785352) (lf 118211661586583) (lf 118211661586583)) (lf 7986667575)) (node (node (lf 14429642899) (lf 138551552344148) (lf 14429642899) (lf 14429642899)) (node (lf 499755) (lf 7896107283534492270646) (lf 499755) (lf 499755)) (node (lf 1925349) (lf 1062926485121794060) (lf 1925349) (lf 1925349)) (lf 3457297)) (node (node (lf 100616656707719) (lf 112155823800336) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681115941660810297348) (lf 1130493675550572552) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789404841) (lf 891802891542118436) (lf 132506789404841) (lf 132506789404841)) (lf 3375445))) (node (node (node (lf 2617434119) (lf 5637693456) (lf 2617434119) (lf 2617434119)) (node (lf 25841409253391) (lf 7379508369780556333096) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062970472097415308) (lf 107757508788251) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194349) (lf 129756868477008) (lf 16175194349) (lf 16175194349))) (node (node (lf 1215980696489771014) (lf 98966985932852) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 134702591025301) (lf 8855256906177794457646) (lf 134702591025301) (lf 134702591025301)) (node (lf 761939) (lf 118759604944904) (lf 761939) (lf 761939)) (lf 2056427)) (node (node (lf 85837127663780156267462668) (lf 774711497837576208) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056363) (lf 963880277192015936) (lf 2056363) (lf 2056363)) (node (lf 7852597349) (lf 972886380693209102) (lf 7852597349) (lf 7852597349)) (lf 3178789)) (node (node (lf 57727112224777) (lf 7379454319987958022172) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023060679) (lf 1130484879725854732) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726091) (lf 101166210482214) (lf 15906726091) (lf 15906726091)) (lf 3408225)))) (node (node (node (node (lf 1106053) (lf 3342703) (lf 1106053) (lf 1106053)) (node (lf 128105521160329) (lf 783712102706954268) (lf 128105521160329) (lf 128105521160329)) (node (lf 110514274869385) (lf 1130537656821645332) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057873101) (lf 127555160834128) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 4899282953) (lf 963859940924637212) (lf 4899282953) (lf 4899282953)) (node (lf 131403384938639) (lf 8855355982071061905448) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396644407632368042000) (lf 138004547862608) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 16309182643)) (node (node (lf 10134659219) (lf 123151745310784) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 8264961099116549947444) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369941) (lf 1108004264716713992) (lf 8389369941) (lf 8389369941)) (lf 2064624)) (node (node (lf 1351717) (lf 95663149137936) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 8265060189303468556360) (lf 1564735) (lf 1564735)) (node (lf 7449944167) (lf 8707908119275567382548) (lf 7449944167) (lf 7449944167)) (lf 3424567))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 85767544635420) (lf 1417261) (lf 1417261)) (node (lf 1679563) (lf 1130531060959739942) (lf 1679563) (lf 1679563)) (node (lf 9298240007368016167084) (lf 127555697705040) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13624270987) (lf 107213658685480) (lf 13624270987) (lf 13624270987)) (node (lf 131953275011240) (lf 8264961094718503436332) (lf 131953275011240) (lf 131953275011240)) (node (lf 65426780905495) (lf 1130537662861443182) (lf 65426780905495) (lf 65426780905495)) (lf 1135041812513980596)) (node (node (lf 810733704834072708) (lf 1008918479804039244) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925142) (lf 8265105214304626065460) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 193520556818524) (lf 118759068106764) (lf 193520556818524) (lf 193520556818524)) (lf 3383707)) (node (node (lf 8412526037914533249156) (lf 109955995140112) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 565315) (lf 1008923970718318676) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 747687703466000420) (lf 16040911015) (lf 16040911015)) (lf 3162439))) (node (node (node (lf 11074183301) (lf 112161125400643) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511117) (lf 8265105201110486532124) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939109294114897932) (lf 138005219508342) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911023) (lf 1044953873959944260) (lf 16040911023) (lf 16040911023))) (node (node (lf 112710479093893) (lf 1008900885470511148) (lf 112710479093893) (lf 112710479093893)) (node (lf 11363716799950764670996) (lf 9298077842039919706156) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 972895731106496662) (lf 792724803009429512) (lf 972895731106496662) (lf 972895731106496662)) (lf 135805928259766)) (node (node (lf 14429905047) (lf 774704900767711248) (lf 14429905047) (lf 14429905047)) (node (lf 516123) (lf 918834385179476022) (lf 516123) (lf 516123)) (node (lf 1925351) (lf 1071975467966119948) (lf 1925351) (lf 1925351)) (lf 3277079)) (node (node (lf 127005875364007) (lf 1135019264605519888) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026932878649893058) (lf 882780298318929928) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 128108474212521) (lf 1071946878650286116) (lf 128108474212521) (lf 128108474212521)) (lf 3539285))) (node (node (node (lf 10134560903) (lf 131952334995472) (lf 10134560903) (lf 10134560903)) (node (lf 61026049777679) (lf 8264961092519480180776) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040648847) (lf 1130531062973005892) (lf 16040648847) (lf 16040648847)) (node (lf 16175194289) (lf 1108015258624950352) (lf 16175194289) (lf 16175194289))) (node (node (lf 1171595) (lf 1135006073083625524) (lf 1171595) (lf 1171595)) (node (lf 9002857885867424759972) (lf 963865983540789294) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778315) (lf 7305793433487435923464) (lf 778315) (lf 778315)) (lf 1711436585662906428)) (node (node (lf 12684861581) (lf 918826688060915728) (lf 12684861581) (lf 12684861581)) (node (lf 4362575917) (lf 112155823800384) (lf 4362575917) (lf 4362575917)) (node (lf 7315693637) (lf 9076861011850404134926) (lf 7315693637) (lf 7315693637)) (lf 3162407)) (node (node (lf 97318121824421) (lf 8855193845887406506012) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486466154191170060422) (lf 1130511268005314572) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15772246187) (lf 1107986674543935526) (lf 15772246187) (lf 15772246187)) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 1597573) (lf 1597573)) (node (lf 8560118005452542083208) (lf 7527082315773431414812) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107668906181) (lf 1130512369127571492) (lf 128107668906181) (lf 128107668906181)) (node (lf 130307900154029) (lf 129756869034092) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 92368171745412) (lf 1080953531236483100) (lf 92368171745412) (lf 92368171745412)) (node (lf 8781505959783715651726) (lf 1134999473396285480) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5704933395) (lf 138004280311912) (lf 5704933395) (lf 5704933395)) (lf 7852679253)) (node (node (lf 14161207443) (lf 138549404860480) (lf 14161207443) (lf 14161207443)) (node (lf 135802505339063) (lf 963869282075672628) (lf 135802505339063) (lf 135802505339063)) (node (lf 8389369885) (lf 828740406157099020) (lf 8389369885) (lf 8389369885)) (lf 16913400032)) (node (node (lf 88255274378863047984037892) (lf 98960341893136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228309039) (lf 1080973869248577608) (lf 4228309039) (lf 4228309039)) (node (lf 7986864231) (lf 118759068188694) (lf 7986864231) (lf 7986864231)) (lf 3375425))) (node (node (node (lf 2483134469) (lf 3441021) (lf 2483134469) (lf 2483134469)) (node (lf 11068532865973856059428) (lf 7527172387765978988572) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1663115) (lf 1130538757541249062) (lf 1663115) (lf 1663115)) (node (lf 1957999) (lf 129756869099628) (lf 1957999) (lf 1957999))) (node (node (lf 24740152582155) (lf 1134999476013858856) (lf 24740152582155) (lf 24740152582155)) (node (lf 12282405043) (lf 94563637657644) (lf 12282405043) (lf 12282405043)) (node (lf 12618104419007622332438) (lf 972854494452875272) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 138554908639412)) (node (node (lf 98966516703364) (lf 117653516222531) (lf 98966516703364) (lf 98966516703364)) (node (lf 101717107974313) (lf 918834384642506806) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101305049) (lf 101164465651724) (lf 15101305049) (lf 15101305049)) (lf 3326217)) (node (node (lf 88858040197222780681601030) (lf 123151745286160) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1614019) (lf 1135039055815114836) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 118759068303396) (lf 1908841) (lf 1908841)) (lf 3293511))) (node (node (node (lf 1105927) (lf 92369915805712) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 7379472340983537303592) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629957) (lf 16846094520) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856946257) (lf 9076861041537218084932) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 918820095354028164) (lf 95668450885678) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 99517816152213) (lf 8265105209906579554348) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622509769) (lf 882802293115224072) (lf 123709622509769) (lf 123709622509769)) (lf 1112522164304265398)) (node (node (lf 18790662152) (lf 85766202163216) (lf 18790662152) (lf 18790662152)) (node (lf 1548467) (lf 1080963973643927606) (lf 1548467) (lf 1548467)) (node (lf 1990891) (lf 738668409583337486) (lf 1990891) (lf 1990891)) (lf 3490073)) (node (node (lf 8486322024707362447522) (lf 138546787287056) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1026932878448541828) (lf 137997836746760) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8855486620552901755048) (lf 1062968270321975332) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3490135))) (node (node (node (lf 11208351879) (lf 774708756574732316) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594852366) (lf 963862685005905960) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15973531790) (lf 1130538759554515012) (lf 15973531790) (lf 15973531790)) (node (lf 16175145137) (lf 1108015265201700972) (lf 16175145137) (lf 16175145137))) (node (node (lf 11745222791) (lf 1008906383028650038) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424645268) (lf 7527172397661583638574) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810635) (lf 8707745983091911983112) (lf 1810635) (lf 1810635)) (lf 16980549853)) (node (node (lf 1564823) (lf 810742494416699408) (lf 1564823) (lf 1564823)) (node (lf 4094074909) (lf 1135019264605519936) (lf 4094074909) (lf 4094074909)) (node (lf 6778560549) (lf 1062946279015677972) (lf 6778560549) (lf 6778560549)) (lf 3326247)) (node (node (lf 128104984289447) (lf 6715389547731715719196) (lf 128104984289447) (lf 128104984289447)) (node (lf 40136939708425) (lf 1130533258238197772) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129722712141) (lf 9076861025044543668262) (lf 62129722712141) (lf 62129722712141)) (lf 3228003)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 3154485291) (lf 7379517370382741323804) (lf 3154485291) (lf 3154485291)) (node (lf 1044953874296258756) (lf 1130537657895387172) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 139104396091597) (lf 1099009162774216814) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 109962438189190) (lf 810740302842593320) (lf 109962438189190) (lf 109962438189190)) (node (lf 132503030849709) (lf 7379481350381815316524) (lf 132503030849709) (lf 132503030849709)) (node (lf 1089988771729391762) (lf 1130533264412213352) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 8389566517)) (node (node (lf 5704425491) (lf 109964249694280) (lf 5704425491) (lf 5704425491)) (node (lf 100617327796375) (lf 7527172400960118521908) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832738461) (lf 972858892767887372) (lf 14832738461) (lf 14832738461)) (lf 3219847)) (node (node (lf 125905692598437) (lf 1135006070465789968) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564855) (lf 963882476215369804) (lf 1564855) (lf 1564855)) (node (lf 7986798631) (lf 118757322784790) (lf 7986798631) (lf 7986798631)) (lf 3506497))) (node (node (node (lf 4630814725) (lf 3359103) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292645) (lf 8855337961075482624028) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162629) (lf 138001998282822) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927727) (lf 1108015263054217324) (lf 7449927727) (lf 7449927727))) (node (node (lf 42334217707533) (lf 819749701120606252) (lf 42334217707533) (lf 42334217707533)) (node (lf 16308953267) (lf 1135001672419377196) (lf 16308953267) (lf 16308953267)) (node (lf 135804250415303) (lf 972855593964519432) (lf 135804250415303) (lf 135804250415303)) (lf 974903)) (node (node (lf 3691175943) (lf 131948912214083) (lf 3691175943) (lf 3691175943)) (node (lf 12416630952) (lf 1080963973643763766) (lf 12416630952) (lf 12416630952)) (node (lf 876645) (lf 1107986672799105036) (lf 876645) (lf 876645)) (lf 3244303)) (node (node (lf 88859811120685952352403462) (lf 109956800512016) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613893) (lf 1130480481410842632) (lf 1613893) (lf 1613893)) (node (lf 7584161833) (lf 118759605174308) (lf 7584161833) (lf 7584161833)) (lf 3391821))) (node (node (node (lf 4764803079) (lf 10939269136) (lf 4764803079) (lf 4764803079)) (node (lf 8707709976289488486540) (lf 783718699776720936) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 990904631520952460) (lf 138005085356148) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1657386792662171728) (lf 1044953874094161990) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 918828892453707908) (lf 1008901984982138926) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 103916265447573) (lf 810743594733699118) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564376776) (lf 1062946278210371592) (lf 14564376776) (lf 14564376776)) (lf 25233899624)) (node (node (lf 10478020865789331144716) (lf 963856087935844368) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564843) (lf 9298167919530025418806) (lf 1564843) (lf 1564843)) (node (lf 1990819) (lf 118759068123150) (lf 1990819) (lf 1990819)) (lf 3440925)) (node (node (lf 1384489) (lf 1080987063388209168) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 1130533257969762312) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925227) (lf 118759068319782) (lf 1925227) (lf 1925227)) (lf 3440987))) (node (node (node (lf 13356032135) (lf 85766403784732) (lf 13356032135) (lf 13356032135)) (node (lf 131403519221931) (lf 7527172394363048755240) (lf 131403519221931) (lf 131403519221931)) (node (lf 44535388905489) (lf 1130531063107223622) (lf 44535388905489) (lf 44535388905489)) (lf 7852679219)) (node (node (lf 44531361898505) (lf 109964249595968) (lf 44531361898505) (lf 44531361898505)) (node (lf 65425170161703) (lf 918829987132964910) (lf 65425170161703) (lf 65425170161703)) (node (lf 2056395) (lf 118756383260680) (lf 2056395) (lf 2056395)) (lf 7986864191)) (node (node (lf 1835164) (lf 918828887084204048) (lf 1835164) (lf 1835164)) (node (lf 8389107741) (lf 138546787287104) (lf 8389107741) (lf 8389107741)) (node (lf 15638241445) (lf 1098979474081218580) (lf 15638241445) (lf 15638241445)) (lf 3457325)) (node (node (lf 97318121808009) (lf 774704903452196892) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729796874309) (lf 1130511268139532302) (lf 57729796874309) (lf 57729796874309)) (node (lf 68727060930605) (lf 14497022128) (lf 68727060930605) (lf 68727060930605)) (lf 3211625))))) (node (node (node (node (node (lf 90119) (lf 3244397) (lf 90119) (lf 90119)) (node (lf 101716705222793) (lf 6715398554930970476572) (lf 101716705222793) (lf 101716705222793)) (node (lf 12101532530700077006856) (lf 137998642053140) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 110016824881924623630630956) (lf 118760410579012) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1140924421) (lf 918820090991370268) (lf 1140924421) (lf 1140924421)) (node (lf 131403519221903) (lf 918826688598081576) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750363153) (lf 14496170011) (lf 53331750363153) (lf 53331750363153)) (lf 16443662515)) (node (node (lf 1225023080250851336) (lf 117653516058659) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 11437512780695877238806) (lf 8265105211006091182126) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8389402717) (lf 1062968268442927112) (lf 8389402717) (lf 8389402717)) (lf 1720439936224313406)) (node (node (lf 1368227) (lf 1135001672419213328) (lf 1368227) (lf 1368227)) (node (lf 16980091053) (lf 1135030259721961536) (lf 16980091053) (lf 16980091053)) (node (lf 16443547813) (lf 1062968269248233492) (lf 16443547813) (lf 16443547813)) (lf 3522869))) (node (node (node (lf 1597587) (lf 3473785) (lf 1597587) (lf 1597587)) (node (lf 11745452171) (lf 9297978754052024352796) (lf 11745452171) (lf 11745452171)) (node (lf 1044953874296242312) (lf 1130512369261789222) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 130307497500845) (lf 1044943977549987910) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11476770955) (lf 918826693899681832) (lf 11476770955) (lf 11476770955)) (node (lf 1080961229026328744) (lf 819749694476828716) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12544308434414017740820) (lf 1130537662727225452) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 139104664576181)) (node (node (lf 46732801187861) (lf 112163272949836) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968320663) (lf 8265060178308352278580) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843297) (lf 972868788372684812) (lf 1843297) (lf 1843297)) (lf 3482023)) (node (node (lf 6641602578041397330052) (lf 963870381587218448) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 175926223028284) (lf 9298122895628379537484) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638257831) (lf 9076861016248450646038) (lf 15638257831) (lf 15638257831)) (lf 3227973))) (node (node (node (lf 10000375941) (lf 3506559) (lf 10000375941) (lf 10000375941)) (node (lf 103915728511141) (lf 9298077833243826683932) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827885064449117683724) (lf 138004682637422) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507192058031) (lf 118760409792580) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112710479093899) (lf 94563637682220) (lf 112710479093899) (lf 112710479093899)) (node (lf 64324987412517) (lf 918828887621337132) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164759) (lf 828752500516749320) (lf 135804116164759) (lf 135804116164759)) (lf 135805995245751)) (node (node (lf 118209782145171) (lf 1135030262339436640) (lf 118209782145171) (lf 118209782145171)) (node (lf 499739) (lf 8265042165009354391606) (lf 499739) (lf 499739)) (node (lf 1990885) (lf 1107962482066587660) (lf 1990885) (lf 1990885)) (lf 3490065)) (node (node (lf 127005875314855) (lf 963882476215304208) (lf 127005875314855) (lf 127005875314855)) (node (lf 125907840344261) (lf 1130494775062216712) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608430249) (lf 118758262308900) (lf 128108608430249) (lf 128108608430249)) (lf 3391829))) (node (node (node (lf 4764917767) (lf 123156241842192) (lf 4764917767) (lf 4764917767)) (node (lf 61026049810471) (lf 7527082322370501181480) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040681671) (lf 138001863278660) (lf 16040681671) (lf 16040681671)) (node (lf 132507192107185) (lf 130856380121168) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 9961448974183116652550) (lf 1008905283517022260) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 103915996881045) (lf 900815587818078254) (lf 103915996881045) (lf 103915996881045)) (node (lf 761931) (lf 1044936277747367944) (lf 761931) (lf 761931)) (lf 2072701)) (node (node (lf 10537312397) (lf 783718697226534928) (lf 10537312397) (lf 10537312397)) (node (lf 1126004373065187498) (lf 1008916274136809536) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 7047258181) (lf 118756785913870) (lf 7047258181) (lf 7047258181)) (lf 3195173)) (node (node (lf 1333088032240467976) (lf 7527028272577902870556) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 15503909063) (lf 138000521592844) (lf 15503909063) (lf 15503909063)) (node (lf 15906726059) (lf 118759605190694) (lf 15906726059) (lf 15906726059)) (lf 3440993)))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 1138821) (lf 1138821)) (node (lf 6789194545579406164104) (lf 7895990175650529263644) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107668906183) (lf 138001058545686) (lf 128107668906183) (lf 128107668906183)) (node (lf 132507057873069) (lf 134152230699088) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 79791760605864921497911300) (lf 963856087936163868) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7010555477762724118670) (lf 9298077839840896450600) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396716465226405969936) (lf 138004682096720) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 9224480056519836713138)) (node (node (lf 12013707411) (lf 123158389325888) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669491) (lf 900818886352961588) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241820701) (lf 8707908112678497615880) (lf 6241820701) (lf 6241820701)) (lf 2064608)) (node (node (lf 29140078370853) (lf 963865983540641808) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592311) (lf 8855355999663247949896) (lf 4362592311) (lf 4362592311)) (node (lf 7986815079) (lf 9076861015148939018260) (lf 7986815079) (lf 7986815079)) (lf 3359035))) (node (node (node (lf 1409359877) (lf 3375485) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 963856087936139292) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772262603) (lf 1130533259983028262) (lf 15772262603) (lf 15772262603)) (node (lf 9298240007368015970476) (lf 129754720993360) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 13624500363) (lf 1008898686447255592) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 8855256905078282829868) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672326) (lf 1130538762373087342) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 138554908754100)) (node (node (lf 85771907383428) (lf 1080976071694614604) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076626847213796245654) (lf 8855446060660679245876) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1585320401457348688) (lf 1098975075497836556) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178761)) (node (node (lf 8412526040113556504708) (lf 112155286831120) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581699) (lf 1080981565829988436) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 972868789983297572) (lf 16577781959) (lf 16577781959)) (lf 3211591))) (node (node (node (lf 13221666949) (lf 89620666875920) (lf 13221666949) (lf 13221666949)) (node (lf 130304812916909) (lf 8855401011470265925660) (lf 130304812916909) (lf 130304812916909)) (node (lf 130305886871749) (lf 138001864130628) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080995317913796782) (lf 1062968272469459012) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 112711552835717) (lf 1008900880973979692) (lf 112711552835717) (lf 112711552835717)) (node (lf 101716973740197) (lf 963864884029325356) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108004270019068054) (lf 828753600028393480) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 135805928128694)) (node (node (lf 963870385950048390) (lf 783712100156669968) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 417835) (lf 8265060179407863906358) (lf 417835) (lf 417835)) (node (lf 1990887) (lf 1108004264985149452) (lf 1990887) (lf 1990887)) (lf 3375385)) (node (node (lf 127005338427527) (lf 117653516222480) (lf 127005338427527) (lf 127005338427527)) (node (lf 918844288368394372) (lf 1130511267736879112) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 132506789159081) (lf 1098968476817162276) (lf 132506789159081) (lf 132506789159081)) (lf 3359063))) (node (node (node (lf 11208302727) (lf 138549404860432) (lf 11208302727) (lf 11208302727)) (node (lf 11142112669538808283150) (lf 900812289283194920) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15973564614) (lf 1130533261996294212) (lf 15973564614) (lf 15973564614)) (node (lf 16175177961) (lf 1062977069904658536) (lf 16175177961) (lf 16175177961))) (node (node (lf 11745222795) (lf 100066497396790) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424759956) (lf 1008901980485582894) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778267) (lf 882780299124572168) (lf 778267) (lf 778267)) (lf 1711436585126035516)) (node (node (lf 14832345229) (lf 92364614205456) (lf 14832345229) (lf 14832345229)) (node (lf 4362575901) (lf 963882476215304256) (lf 4362575901) (lf 4362575901)) (node (lf 7315693605) (lf 792723704303091732) (lf 7315693605) (lf 7315693605)) (lf 3211559)) (node (node (lf 101716168335525) (lf 9297915703657241051164) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646665) (lf 1130512367516958732) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234301610) (lf 891803991053746214) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539297)))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (node (lf 8560118009301034123400) (lf 7896017197248293535772) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 119310502109321) (lf 137999715794980) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104396091621) (lf 135254427172982) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 109960357789828) (lf 1080949679992627228) (lf 109960357789828) (lf 109960357789828)) (node (lf 8781505959783715618958) (lf 8265105207707556298792) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16309215443) (lf 138004548747372) (lf 16309215443) (lf 16309215443)) (lf 7852679221)) (node (node (lf 14161436819) (lf 138546787147840) (lf 14161436819) (lf 14161436819)) (node (lf 101717107859607) (lf 1008905279020466228) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305037) (lf 972855594232954892) (lf 15101305037) (lf 15101305037)) (lf 3162371)) (node (node (lf 88255274414891845003001860) (lf 918833285130780688) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 516151) (lf 1135017065582329928) (lf 516151) (lf 516151)) (node (lf 7449927751) (lf 1107982275423682582) (lf 7449927751) (lf 7449927751)) (lf 3408193))) (node (node (node (lf 4630618117) (lf 3473789) (lf 4630618117) (lf 4630618117)) (node (lf 11068532857727317475340) (lf 900805693018800156) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1679437) (lf 12349472795) (lf 1679437) (lf 1679437)) (node (lf 7584211047) (lf 134154915610740) (lf 7584211047) (lf 7584211047))) (node (node (lf 42332338626565) (lf 1135014319756378152) (lf 42332338626565) (lf 42332338626565)) (node (lf 12148170899) (lf 963864884029161516) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248573974) (lf 9076428662987640897544) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2023543)) (node (node (lf 1237015) (lf 123156241842260) (lf 1237015) (lf 1237015)) (node (lf 101717040857256) (lf 100061195796534) (lf 101717040857256) (lf 101717040857256)) (node (lf 1843421) (lf 118759604977676) (lf 1843421) (lf 1843421)) (lf 3195149)) (node (node (lf 88859811120685952419553314) (lf 131948912050192) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1630403) (lf 9298167937122211463254) (lf 1630403) (lf 1630403)) (node (lf 7584161895) (lf 1044931881579905060) (lf 7584161895) (lf 7584161895)) (lf 3342663))) (node (node (node (lf 1006706695) (lf 94568939094032) (lf 1006706695) (lf 1006706695)) (node (lf 6936768500368374268044) (lf 7527046293573482151976) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793800333) (lf 138004280049768) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856913489) (lf 118760544010310) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 918828891447050372) (lf 900827139535339566) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322573477) (lf 9298122878036193493036) (lf 134702322573477) (lf 134702322573477)) (node (lf 123159866687688) (lf 96766150705160) (lf 123159866687688) (lf 123159866687688)) (lf 7986913385)) (node (node (lf 18790645768) (lf 900805692213133328) (lf 18790645768) (lf 18790645768)) (node (lf 1548459) (lf 8265105215404137693238) (lf 1548459) (lf 1548459)) (node (lf 1925315) (lf 972867688995258382) (lf 1925315) (lf 1925315)) (lf 3522841)) (node (node (lf 8486285992611741450374) (lf 1008923970718318608) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 118756382826504) (lf 1630279) (lf 1630279)) (node (lf 1049465172316979368) (lf 1071975469576732708) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3539287))) (node (node (node (lf 13355835527) (lf 810737553593761820) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 1008898681950699560) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130855441318030) (lf 108857020432411) (lf 130855441318030) (lf 130855441318030)) (node (lf 1085498367919587504) (lf 9076861061328427384936) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1433743) (lf 1008913531129298998) (lf 1433743) (lf 1433743)) (node (lf 1499191) (lf 900815588623450158) (lf 1499191) (lf 1499191)) (node (lf 2056413) (lf 891787498379329544) (lf 2056413) (lf 2056413)) (lf 16980484317)) (node (node (lf 1564815) (lf 819749693805658128) (lf 1564815) (lf 1564815)) (node (lf 8389107765) (lf 117653516222528) (lf 8389107765) (lf 8389107765)) (node (lf 15906709733) (lf 1098975076034707476) (lf 15906709733) (lf 15906709733)) (lf 3457321)) (node (node (lf 101716168335497) (lf 774704902110019612) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874311) (lf 1130537656284774412) (lf 57729796874311) (lf 57729796874311)) (node (lf 68726792478797) (lf 107764488994884) (lf 68726792478797) (lf 68726792478797)) (lf 3309923)))) (node (node (node (node (lf 1204363) (lf 3375481) (lf 1204363) (lf 1204363)) (node (lf 3020251147) (lf 819740899725983772) (lf 3020251147) (lf 3020251147)) (node (lf 972888033719779464) (lf 1130538757407031332) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 139104396091565) (lf 1108016362028974190) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 109962438189188) (lf 819747502097350696) (lf 109962438189188) (lf 109962438189188)) (node (lf 132503030849705) (lf 8264925065921484406828) (lf 132503030849705) (lf 132503030849705)) (node (lf 64327135043605) (lf 1130534363923857512) (lf 64327135043605) (lf 64327135043605)) (lf 7852564533)) (node (node (lf 46732801122323) (lf 1080973869248479299) (lf 46732801122323) (lf 46732801122323)) (node (lf 135801968418983) (lf 900818887158333492) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353181) (lf 828744804203675660) (lf 16980353181) (lf 16980353181)) (lf 3293443)) (node (node (lf 99517145063557) (lf 100059853537296) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564847) (lf 1080976068271833164) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 1062931982679932950) (lf 6912794663) (lf 6912794663)) (lf 3522881))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292621) (lf 9298059818845317169180) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 16845766736) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503521126143666995246) (lf 1108016362565845102) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 42334217805837) (lf 94568939257900) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308920467) (lf 7527172396562072010796) (lf 16308920467) (lf 16308920467)) (node (lf 119311441649815) (lf 9076437670186895654920) (lf 119311441649815) (lf 119311441649815)) (lf 7986798679)) (node (node (lf 5838921751) (lf 131954482479188) (lf 5838921751) (lf 5838921751)) (node (lf 12416614568) (lf 1135007169977516086) (lf 12416614568) (lf 12416614568)) (node (lf 827459) (lf 972885281047347212) (lf 827459) (lf 827459)) (lf 3375377)) (node (node (lf 100617059377319) (lf 1008916274136809488) (lf 100617059377319) (lf 100617059377319)) (node (lf 46734412161093) (lf 1130481580922486792) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047028777) (lf 1044936279626416164) (lf 7047028777) (lf 7047028777)) (lf 3457357))) (node (node (node (lf 1543626759) (lf 4496818192) (lf 1543626759) (lf 1543626759)) (node (lf 8707709974640019669132) (lf 8264925063722461151272) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062962225558880396) (lf 138005219573878) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1657386792662138960) (lf 1062968272603676742) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1171471) (lf 1008901980485607470) (lf 1171471) (lf 1171471)) (node (lf 134702859493557) (lf 7527082325669036064814) (lf 134702859493557) (lf 134702859493557)) (node (lf 123159866687688) (lf 882806691161735176) (lf 123159866687688) (lf 123159866687688)) (lf 25233883240)) (node (node (lf 10478164980977407000588) (lf 1008892084880637968) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056383) (lf 9298239977124063477814) (lf 2056383) (lf 2056383)) (node (lf 8929278100447367282850) (lf 1107982274886811662) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473693)) (node (node (lf 22542605918217) (lf 1135030259721961488) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430052551) (lf 1130534357481406472) (lf 14430052551) (lf 14430052551)) (node (lf 7449976939) (lf 1044931881714122790) (lf 7449976939) (lf 7449976939)) (lf 3490139))) (node (node (node (lf 7305658333200028598407) (lf 107212853215260) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 105015240155303) (lf 900812290088566824) (lf 105015240155303) (lf 105015240155303)) (node (lf 62128917192781) (lf 1130533262130511942) (lf 62128917192781) (lf 62128917192781)) (lf 7986896979)) (node (node (lf 44531361882121) (lf 112161125400640) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424633159703) (lf 7896125293534955274286) (lf 65424633159703) (lf 65424633159703)) (node (lf 137453719142602) (lf 1044909887320621064) (lf 137453719142602) (lf 137453719142602)) (lf 210014640652382)) (node (node (lf 1335331) (lf 94563637493776) (lf 1335331) (lf 1335331)) (node (lf 12685058221) (lf 1008923970718318656) (lf 12685058221) (lf 12685058221)) (node (lf 16443613413) (lf 1107986673335975956) (lf 16443613413) (lf 16443613413)) (lf 3359023)) (node (node (lf 128104984289445) (lf 7895981168451274506268) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535120437257) (lf 1130531059349127182) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129722466349) (lf 127555698294888) (lf 62129722466349) (lf 62129722466349)) (lf 3309929))))) (node (node (node (node (node (lf 548871) (lf 3285391) (lf 548871) (lf 548871)) (node (lf 128105521225897) (lf 783712101364776988) (lf 128105521225897) (lf 128105521225897)) (node (lf 119310502125765) (lf 1130533258775068692) (lf 119310502125765) (lf 119310502125765)) (node (lf 110016382146554406048989228) (lf 118760544796742) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 2751602697) (lf 89620667334684) (lf 2751602697) (lf 2751602697)) (node (lf 96218744414351) (lf 7896125290236420390952) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843385361) (lf 16846094416) (lf 62127843385361) (lf 62127843385361)) (lf 16577880275)) (node (node (lf 1225023080250834952) (lf 117653516083264) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 11437512784544503480342) (lf 8855401021365870575662) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510321693) (lf 1071975467697684488) (lf 6510321693) (lf 6510321693)) (lf 16980517089)) (node (node (lf 1400995) (lf 95661806960656) (lf 1400995) (lf 1400995)) (node (lf 16980091037) (lf 1135039055815114816) (lf 16980091037) (lf 16980091037)) (node (lf 15369543845) (lf 1098997066267262996) (lf 15369543845) (lf 15369543845)) (lf 3359031))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772016811) (lf 900805692213428252) (lf 15772016811) (lf 15772016811)) (node (lf 1663051) (lf 137999850012710) (lf 1663051) (lf 1663051)) (node (lf 139104127393965) (lf 1107994372333289542) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13624254603) (lf 918841537642201128) (lf 13624254603) (lf 13624254603)) (node (lf 131953275027628) (lf 7379517379178834346028) (lf 131953275027628) (lf 131953275027628)) (node (lf 12544308438262509764628) (lf 1108015258624950299) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 139104664461493)) (node (node (lf 99516339626131) (lf 1008918477656555596) (lf 99516339626131) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 1008905279020630068) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401457348688) (lf 101166882062348) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3514795)) (node (node (lf 8412526040113757855906) (lf 1008906378532012048) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 21475369022) (lf 8855446073854818779212) (lf 21475369022) (lf 21475369022)) (node (lf 16577847527) (lf 792724804888477732) (lf 16577847527) (lf 16577847527)) (lf 3293509))) (node (node (node (lf 11074117765) (lf 3539327) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 963856087936303132) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947084) (lf 134152230699035) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175194287) (lf 1044942872669454404) (lf 16175194287) (lf 16175194287))) (node (node (lf 112711552835723) (lf 963864889196724268) (lf 112711552835723) (lf 112711552835723)) (node (lf 64324987297813) (lf 7896125292435443646508) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 738665111048454152) (lf 135804116066455) (lf 135804116066455)) (lf 135805189939383)) (node (node (lf 12282159239) (lf 1135030264486920288) (lf 12282159239) (lf 12282159239)) (node (lf 516147) (lf 8855337975369133785142) (lf 516147) (lf 516147)) (node (lf 1876163) (lf 1044953870201847820) (lf 1876163) (lf 1876163)) (lf 3522833)) (node (node (lf 127004935774343) (lf 1008918473160097808) (lf 127004935774343) (lf 127004935774343)) (node (lf 112713432342661) (lf 138000521560072) (lf 112713432342661) (lf 112713432342661)) (node (lf 132506789388489) (lf 1044925280483409956) (lf 132506789388489) (lf 132506789388489)) (lf 3424597))) (node (node (node (lf 4765048839) (lf 123151745310736) (lf 4765048839) (lf 4765048839)) (node (lf 34637770711055) (lf 8264952085320225423400) (lf 34637770711055) (lf 34637770711055)) (node (lf 13624729743) (lf 118760409694235) (lf 13624729743) (lf 13624729743)) (node (lf 16175194345) (lf 134154915053648) (lf 16175194345) (lf 16175194345))) (node (node (lf 1215997189231337482) (lf 1008905279020490804) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 134702322458773) (lf 918829986595995694) (lf 134702322458773) (lf 134702322458773)) (node (lf 761883) (lf 1062950676256882696) (lf 761883) (lf 761883)) (lf 1711436585663037532)) (node (node (lf 12684861589) (lf 92363272028176) (lf 12684861589) (lf 12684861589)) (node (lf 1548349) (lf 1080973869248479296) (lf 1548349) (lf 1548349)) (node (lf 7047258149) (lf 1107963581578215438) (lf 7047258149) (lf 7047258149)) (lf 3227941)) (node (node (lf 1333122667058085896) (lf 756690504942682140) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 14430036103) (lf 101164465217548) (lf 14430036103) (lf 14430036103)) (node (lf 16040943819) (lf 1044936279760633894) (lf 16040943819) (lf 16040943819)) (lf 3473761)))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034123428) (lf 810733699129049116) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 119310502125705) (lf 1130494776941264932) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104127639757) (lf 135251742343248) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 110512261111943) (lf 1008892084880957468) (lf 110512261111943) (lf 110512261111943)) (node (lf 8781505959783715651750) (lf 1008898681950863400) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 138005084799056) (lf 1728595) (lf 1728595)) (lf 2007157)) (node (node (lf 14161191059) (lf 131952334995520) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 918833285130879028) (lf 105015777091751) (lf 105015777091751)) (node (lf 8389369933) (lf 9076861008551869251592) (lf 8389369933) (lf 8389369933)) (lf 16913400032)) (node (node (lf 88253503491431971867082756) (lf 1008901980485435408) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592303) (lf 9298077857433082495048) (lf 4362592303) (lf 4362592303)) (node (lf 7047274567) (lf 738672807629848598) (lf 7047274567) (lf 7047274567)) (lf 3391803))) (node (node (node (lf 2483101701) (lf 3391869) (lf 2483101701) (lf 2483101701)) (node (lf 59926403915789) (lf 1080949679992602652) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 1130534359494672422) (lf 13758980235) (lf 13758980235)) (node (lf 9298226494919463764140) (lf 135252279214160) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 909820592747806859) (lf 1008913530189774888) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 3691421747) (lf 900814488306450476) (lf 3691421747) (lf 3691421747)) (node (lf 12617996332616565440534) (lf 792710509358055432) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 134706416615604)) (node (node (lf 98966516703378) (lf 1080976073842098252) (lf 98966516703378) (lf 98966516703378)) (node (lf 9076653869361651826838) (lf 9298167918430513791028) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 193520556818512) (lf 882806691430170636) (lf 193520556818512) (lf 193520556818512)) (lf 3211529)) (node (node (lf 1368103) (lf 5637668880) (lf 1368103) (lf 1368103)) (node (lf 614467) (lf 1135024762163740756) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 101166882258980) (lf 16577781927) (lf 16577781927)) (lf 3227975))) (node (node (node (lf 13221798021) (lf 85766403489808) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577741) (lf 9298122869240100470812) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713566560397) (lf 138001998348358) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 1098997069488488516) (lf 1974385) (lf 1974385))) (node (node (lf 112711552966797) (lf 1008913530458210348) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716973740181) (lf 1008900880974118956) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108004270018969750) (lf 972868788104249352) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 1112522164304265398)) (node (node (lf 1543675913) (lf 810733698323546128) (lf 1543675913) (lf 1543675913)) (node (lf 11584834534455200006170) (lf 8855355989767643299894) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1892547) (lf 9076861010750892507148) (lf 1892547) (lf 1892547)) (lf 3408153)) (node (node (lf 127005875298439) (lf 123151745450000) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412634141899923931268) (lf 891787497707888648) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1080992019110461640) (lf 1107975676206120996) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3408215))) (node (node (node (lf 13355786375) (lf 138551552344080) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594852390) (lf 918826688061112360) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 13557612686) (lf 1130534361507938372) (lf 13557612686) (lf 13557612686)) (node (lf 132507057856689) (lf 1099005866923688040) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11745222791) (lf 918834390481076278) (lf 11745222791) (lf 11745222791)) (node (lf 9002839869819446395028) (lf 1080959575597252654) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12765570287955020955674) (lf 972885280778911752) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 14020088509751603462204)) (node (node (lf 990895282651824268) (lf 1008898681950502928) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 8389140541) (lf 1008918473160097856) (lf 8389140541) (lf 8389140541)) (node (lf 7852564549) (lf 738671708118220820) (lf 7852564549) (lf 7852564549)) (lf 3227943)) (node (node (lf 101716705222823) (lf 6420241642551826022428) (lf 101716705222823) (lf 101716705222823)) (node (lf 44535120453701) (lf 137998105182220) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 118758396526630) (lf 1941613) (lf 1941613)) (lf 3162467)))) (node (node (node (node (lf 1204359) (lf 3539313) (lf 1204359) (lf 1204359)) (node (lf 8560118009301034107016) (lf 8855247889082935050268) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128106595131529) (lf 1130533259848810532) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057823949) (lf 1099008063262589036) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 900812293645844612) (lf 1134996726765027356) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8781505959233624260750) (lf 9298239969427482083368) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 138005085618292) (lf 14430134419) (lf 14430134419)) (lf 68727329415221)) (node (node (lf 945853788350218387) (lf 918844280247222307) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 135802102669479) (lf 1080962874132135988) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980386013) (lf 9076437672385918910476) (lf 16980386013) (lf 16980386013)) (lf 3187075)) (node (node (lf 99517413531813) (lf 98961684070416) (lf 99517413531813) (lf 99517413531813)) (node (lf 516143) (lf 8265105225299742343240) (lf 516143) (lf 516143)) (node (lf 7449927719) (lf 101165136740374) (lf 7449927719) (lf 7449927719)) (lf 3440961))) (node (node (node (lf 2483200005) (lf 3506557) (lf 2483200005) (lf 2483200005)) (node (lf 11068532865973856059404) (lf 7896107269240841109532) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928551710789) (lf 16845832368) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584210991) (lf 135254427238518) (lf 7584210991) (lf 7584210991))) (node (node (lf 24740957921293) (lf 783720904101576748) (lf 24740957921293) (lf 24740957921293)) (node (lf 16308936883) (lf 1008900880973955116) (lf 16308936883) (lf 16308936883)) (node (lf 119311441748167) (lf 792711608869699592) (lf 119311441748167) (lf 119311441748167)) (lf 974963)) (node (node (lf 3691175955) (lf 123151745450051) (lf 3691175955) (lf 3691175955)) (node (lf 12416630964) (lf 963870381587300406) (lf 12416630964) (lf 12416630964)) (node (lf 1843417) (lf 1044936278015803404) (lf 1843417) (lf 1843417)) (lf 3162383)) (node (node (lf 88859811084653856798556166) (lf 138546787123216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663171) (lf 9298239994716249522262) (lf 1663171) (lf 1663171)) (node (lf 7047258185) (lf 1098975077108449316) (lf 7047258185) (lf 7047258185)) (lf 3424585))) (node (node (node (lf 1543577607) (lf 98966985670672) (lf 1543577607) (lf 1543577607)) (node (lf 8707709976289488486564) (lf 783718698434543656) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886822541) (lf 138004548485228) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722695761) (lf 1044943972181082182) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 918828892453707914) (lf 918829992434565166) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702322573461) (lf 8855446056262632734764) (lf 134702322573461) (lf 134702322573461)) (node (lf 123159866687688) (lf 118759068073992) (lf 123159866687688) (lf 123159866687688)) (lf 206716105818216)) (node (node (lf 237595) (lf 918820090991050768) (lf 237595) (lf 237595)) (node (lf 2056381) (lf 8855401025763917086774) (lf 2056381) (lf 2056381)) (node (lf 1925283) (lf 101166882078734) (lf 1925283) (lf 1925283)) (lf 3375389)) (node (node (lf 8486322021408760414342) (lf 1080981565829988368) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12027736550504451858498) (lf 138003205914632) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1080992019110232232) (lf 9076861023945032040484) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3359067))) (node (node (node (lf 11208417415) (lf 819744752848519196) (lf 11208417415) (lf 11208417415)) (node (lf 97318524510375) (lf 1080956277062369320) (lf 97318524510375) (lf 97318524510375)) (node (lf 53331750395977) (lf 138001997496390) (lf 53331750395977) (lf 53331750395977)) (node (lf 1990771) (lf 9076870070726705397868) (lf 1990771) (lf 1990771))) (node (node (lf 9346855575561) (lf 1080963977066709046) (lf 9346855575561) (lf 9346855575561)) (node (lf 30239992635415) (lf 8855337970971087274030) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728715) (lf 972886380290555912) (lf 1728715) (lf 1728715)) (lf 16980484285)) (node (node (lf 12751913102) (lf 94562295316496) (lf 12751913102) (lf 12751913102)) (node (lf 4094009373) (lf 123151745450048) (lf 4094009373) (lf 4094009373)) (node (lf 16443580645) (lf 101165002522644) (lf 16443580645) (lf 16443580645)) (lf 3375405)) (node (node (lf 128105521160359) (lf 7379472334386467536924) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120453641) (lf 138000521609230) (lf 44535120453641) (lf 44535120453641)) (node (lf 68726792478765) (lf 108864000622662) (lf 68726792478765) (lf 68726792478765)) (lf 3342691)))) (node (node (node (node (lf 1335435) (lf 3408249) (lf 1335435) (lf 1335435)) (node (lf 11745468587) (lf 7896026204447548293148) (lf 11745468587) (lf 11745468587)) (node (lf 1044945627757707400) (lf 138000521805862) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507057627309) (lf 107764488208452) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1138699) (lf 92369916002344) (lf 1138699) (lf 1138699)) (node (lf 132503030833321) (lf 810742495222071340) (lf 132503030833321) (lf 132503030833321)) (node (lf 12544308438262509879364) (lf 1130537662458789992) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 7852433461)) (node (node (lf 3557007381) (lf 112155823800355) (lf 3557007381) (lf 3557007381)) (node (lf 135801968418967) (lf 8265042163909842763828) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510338135) (lf 828752500785184780) (lf 6510338135) (lf 6510338135)) (lf 3326211)) (node (node (lf 125906229469349) (lf 900819985864507408) (lf 125906229469349) (lf 125906229469349)) (node (lf 175926223028284) (lf 1135019264605585484) (lf 175926223028284) (lf 175926223028284)) (node (lf 16040927463) (lf 1044953870872936470) (lf 16040927463) (lf 16040927463)) (lf 3547567))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577771) (lf 918820091528314908) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928820162573) (lf 16846094512) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194347) (lf 891820483728162884) (lf 16175194347) (lf 16175194347))) (node (node (lf 80999653353768227677749252) (lf 94562496806956) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8929043885775664726162) (lf 900814489111822380) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804250415255) (lf 972858892499451912) (lf 135804250415255) (lf 135804250415255)) (lf 7986667575)) (node (node (lf 10256777044238822162438) (lf 138549404860500) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 516157) (lf 7527172402059630149686) (lf 516157) (lf 516157)) (node (lf 106994141370981130044981282) (lf 972886380558991372) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408145)) (node (node (lf 96218610196615) (lf 1080973869248479248) (lf 96218610196615) (lf 96218610196615)) (node (lf 97926090784102505085681668) (lf 1130484879457419272) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108807456308923179341512744) (lf 1107986674409717796) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178833))) (node (node (node (lf 2617368583) (lf 112161125400592) (lf 2617368583) (lf 2617368583)) (node (lf 8707709976289488437388) (lf 9297942731852075089960) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062970472097464460) (lf 891820483057057819) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1657386792527921232) (lf 9076861042636729712710) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 25839664226315) (lf 98966985769012) (lf 25839664226315) (lf 25839664226315)) (node (lf 101716973625493) (lf 819750793988456494) (lf 101716973625493) (lf 101716973625493)) (node (lf 15034163400) (lf 891813890416492552) (lf 15034163400) (lf 15034163400)) (lf 2072827)) (node (node (lf 10478164998020038606868) (lf 1080949679992307728) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1466539) (lf 918844280247222336) (lf 1466539) (lf 1466539)) (node (lf 1876069) (lf 101164599869454) (lf 1876069) (lf 1876069)) (lf 3490077)) (node (node (lf 57727112241189) (lf 6346436651858344083484) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503794375) (lf 1130537656016338952) (lf 15503794375) (lf 15503794375)) (node (lf 7449960491) (lf 1098975077242667046) (lf 7449960491) (lf 7449960491)) (lf 3318163))) (node (node (node (lf 1122313) (lf 900805692213452828) (lf 1122313) (lf 1122313)) (node (lf 97318524477583) (lf 8265042157312772997160) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750395921) (lf 1130534361642156102) (lf 53331750395921) (lf 53331750395921)) (lf 7986896947)) (node (node (lf 1224988445433233416) (lf 112155286855744) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11437260579116744491030) (lf 8265060175009817395246) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1810525) (lf 1062924286098538504) (lf 1810525) (lf 1810525)) (lf 210014640652350)) (node (node (lf 303139) (lf 963864884028997648) (lf 303139) (lf 303139)) (node (lf 12685058205) (lf 1080981565829988416) (lf 12685058205) (lf 12685058205)) (node (lf 15906676933) (lf 118757188567060) (lf 15906676933) (lf 15906676933)) (lf 3457327)) (node (node (lf 101716168319113) (lf 8264916049926136627228) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259970569) (lf 1130533258372415502) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792429645) (lf 129754721550444) (lf 68726792429645) (lf 68726792429645)) (lf 3342697))))))
set_option maxRecDepth 524288 in
private def p29451 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ecc7d681b69f931ccc7e3c7910f6a3d1206dc165008a036a7e2c2811e053f06102809a8be717cc7e08fc5198d3d961cd8f649f8b371420a809b1b7208146d84fc3829e35ba7e0cdb91b8a3f046b7814f1b1e14dc0a484d89f8330547d88f9f02d2059c37c8fb98a6e1c327d8c00b002e04b22f9c5f3198e3ee403c80751f62363a7dfc53702f53ef629b84d89f77092c11e83649f7316cc2f9841f1b8a3ede29b84de9f6b12fc7d9c53709b93ec66a980f71a42053c6e28d6f0a6e3ebe0b2817a9bdb107c26f45f39b8217cc01c80351ade37b46904f9f8016005c7bac2e3026137b600580171f3d17ce6e0806f1b8601b46d5806b1b1e37b46e480530be6076c7ba8db89f5b1f7c3b84f5b87823d6c3d04f7586760e6c33bc06900d605da2f9c3f11eea06041f883ab0b7e193c3288dcb1f5a1db43b9882b0f221fc43d187b507820f6c7c785f30952373c29f85a70cee1b227d6c18103720bcc0db82f51b9e09847d5c5a710263ea62a9864c897312e427e4fa7901618f27d2c3d91f473c9c3fc4fa182e60d927cfc16502593e762a986a89f371e443da83d89e670ed42058f329f331a042c1855c9f2f137c1ee84d89f2b160c79a4e9787663a5a7c9c04502ca3832179c2fd05e53e46017802b1a413e3e2cc84ab07b53e363ef87309f1701ac04c432f8b5a01bc1f5432d865a0d641974f89807a3d5a7c3c05d014200227c2c6a9056e18c2179c18105e53e0e28a84de9f03010403780988edf1dbc39dc81b0e753dfe25e83ea85e7164403181b885df0bcc1a982ee9efb0f742644edb80f63b6a7bdc03d0126005406a46b38306011c0d246ad885611ba318c6b30a8a1ab2316c6310a8618b27bcc50f01763c643008237106a1dee40a877a9eef1a6c34f8b7a9eeb1fe47b9c8290f563d127b8c21b04e53dbe2c381ac9edb17843264f6b814603427b4c6810d553d9e0a081111ecb0bc419b4d438bfa120405d8d4283b30e6c1ce81d89ec70e641934f618a823d7e2a1864c9ebb399473086511cc51ffe3c887fe9eb720a43d583d89bdb163c2c88dec832705fc019822f03253d6634088129eaf028c06a46d18dbe1c32366c6cd0a9a1b427aac1851ea716bc0ec4f51860621043c5c8230f153d3e1d9858707a53d3612b825f0442034a706c0a301a520663d6882b1031382e7068e0a9e970b3c0954f49830e0884013483b80b620ea7a3c0190ab93d162ce83d9875a0f627a1c2830c993d061d6806707b53cfe026812c9e7b06142d5855c9e771dac396499b9e76266c34c89969e771a6c34f89d29e731dac3fc47bf9e4e1efa41dc3ad07b202343d588290e591f0e41d883d0f853cde20083f517a1383e24f88330f8f208c3e34e0d9c1a1b547074f3587661054799c04307a13cc62ae86e10d0e13f2797c59f0ba11c56004876310521c52796c34f0f2620f43c6482f871e0e82390c82f0e421f8c29548218db21c8e39188209e5714143734f2987560f021ebc3ad07ad3c9e41487aa9e4b05fc0c94f2380d60252374c3750dd13c7e3708f1e9e430eac2b283fb07813c7e34184fc81b7042c09640d781ae003406d4f1d89ca14aa77ec38f1df93c6e35c86fc9e330de430086ec89cb0e94225c7e90fd61e6a222c44509ca112a097c12f001e04ca04ec1830082161417081ff0355026e04e800b01353c5e02683cc8e37002438d87189e2b14b4789c7031e233a2c3f04f0f90461d42786c57907953c2e0c2831503ee075a784c56703253c1e0c281ef062a075a782c4bb07d53c0e0c285a503e60752780c2bb06c93bfe15983289dfb0dbc1d24efb8216053277cc3b30306013c0134ef78afe114c1e94ef58eca1fea779c587009e0f3a3d3c7df0f4d1d9641587649de30b0419b4eef821a0d9213ec04b05ce04c213bc27d04ee0d92776c5151dd710ac22d4ee98b5e075a773c18503b13b9610f829905253b8e07a82929dc303d410f82929dbf06142d881d8900b206c40247858d021aa2394c7290f093b7641587a29db716c40eb4ed9900a206c3d247cd907a1f3276bc7590fc51de641887789dab3a343f147d38fd61f4a769c7230fa13b463c188230eb53b3e3d1882b0ff53a1e1c8839715c9200629f8e8710013b3634d83750dd52036406865a9d971e0c41188329d93087c1474ec78b42173a2ecc5410d95175e2eb85410bb11d7e3af88369027169c365480d907620f440647258e4a204a754c3771d513ae61b98eb89d8b0d7c14b4ec3830e06241b24ec1843e096a75fc42f09f93af636f83850c4e1be275dc5bb0cb93ae6289869b0dd53ade1c68e9a9d6b1e543acc8310eb11d1674f83a08e4f1c9c3a24eb3832e0df412a4eb18f2a1e0641887809d5f0edc1dc84fc9d5b12442514eab892212c2754c5130bf61bb2753c2b31d453a961b7836d14793a8e10f837d06c93a860ab851302bd3a7e74687949d3b126c27e472b8e561f342584e9b855e0c0a74cc5130dd53a5e2c183d09d2b1d8c3b5c8290ed53a4e74183a88fdf0e843cec7290f391c5e38b87ef0a7d3a4613988430eff20543bf477d907a1df2747c19d04253a36418882e9d1720f441d4e8986fa095a743c8290fdd3a161d28e83907620f43c94e81871e39fe1b68157074a02dc3cd81610ebf1c9c3af45318eb220c439f43a987520cfc1d3452f8a6213842974e7d871a0e9a73dc43108d9) (q (ReplayFast.packedGroup 6 0xc5403b8f0703a216ac13f8472a01f07bc806c31506753f2e0c08fd704d63f2a800cd211f223fc607b808c9ea701dc0c283251ea53f4e2be8fd29fd7163c1ec4fd1830a3f4274ec0ed004d1f6e28a83eb002e10ac74e47d189de1f4441187da9fcf036436a8dcd1fab0b8c19e4fd1862a3b6a7e3c58f1f493ed62d78fea8fff3ed46e747338e661ffc2df4f7f80f23dfa7cfc3b500f2131c1f54f158a423c526e3c42b09f91cde4148736901735bc0a78d8e81b303646e2463d8c7a1dcc3c8880a81b303641f68fb68f1b20f43c6834e81b3371c7e380d89e6b168c7ea40d99b8e36e480080d8874f3cd46e040d99b8a371c6638fd101b236e47cf8dab1b8616747f38db1040e01c46a981350302014c60a833d06760acc17a83111fe2046416d815106ca1d4441188110f2e1f941d381bb0ee61e443da8fd71b9619a413d82a8874f36c46e3826704d6372c33485370cba0e9c2978b829fe316740c083ad1ade40340dd876d0ee620ac3c887a30f6a3f5c6e5859f0cd217442af85791b823fc41e1500d84c209ac6e5859f0cd2174415185771fe70df41784fe79fe63e7c03e8fe71b610c360c082f5061a06ec13082a09fcf03bc7f3500b8d021b227f8c5790aee3fc46e04f9f998e3e7c6e24ffb9ff63f5a7cfc0771b1e36e40058017029e35bc7cf8c15025a05a40b385370e221c3433686f8a013076c04d500787020ba2802c1851db53ff601f809481b303646638ffd1b8d4006800820b0135400e1d983d09ffb3ff404d9001883237127ffc03f01253ff61048db09ff7039439d87ae9f9f16842e847498f4620ac0338fce8e6300f4049453b807a0252191c8290e9103666e380d90a7636e42d183230abe36c410387309f9305c42378fa789ee1322404c3b300923f2229dcdc31b7236c4103808700b60c8c29c853b06760bd47d38d21101236ac7cd8fda9f4f081c19e833b05660bd402d8c151fee35bc0a78d8f062a0c446d58fbb1fb60a84155877304c2193c33487911f4e372a7fcc2db06793fde785833d06760e6c167c2db059e0d927fac42b08e13fb62ee86069fcf19cc154430d861a0c4c7dd4323810e0c8c6e18fc79b6237146dc840d040e3e0a7bfc5a3076a10347bf480981ee36c46a9859984fe3c0a191c8090b3215d42d283231b6116666e48599101320246d54fad875a0bf47c78fdb1e0b3eb43d948099b62016c6dc820706760bd47e38fda8b333c146e7859900b60f5403f85a51b623c0c0f98fc504c23f9c6e587b30bba1f7c404863d0c9e17442eb85790e2214dc20e4f059b62168478285750cde3fcc2e84fc988ae0f3a782cfc91e0a370a227c455089e13f2782cf051b893f562bc8fec9f9337147ea8dab1b9236c47f985a11b723f2419d4ff39b62081c6dc4fc79f8e1dca7f8c49d1b993c161da85a1081a3c127f3cfc51b963f5e2ca83d883ef059402280d281b3371c0fb80d88e63200c2e88dc10cde15ac6e441f783ee36c40ed8fd71fce15346e281db1b623f5c33785d70abe104c6e0856f0e6237327cdcf9b0ee53f8e13c823f015208a27ebcdc90ad637046e284131f0719cc2eb453d8de21c2a0fbc55f03ee14f47c18dc4864707cc33785d0863b0c7419183649f07168c2068fe28a7b370c6e285391fad07de2af8dc90ad637040fb8dc508120ecc1e88f0d009210ac7c1845e83ef370c6e4856b1b8214f429c8dc500b63f44209808d0e661e443da83db0952136a06ccdc703ee03646e28db10cde3fba3f8c82b0fe214fa7f7c5370e213f9e2ba81db1fc13f760c281d681b303646e24f7386320cea401c5a3081218162bc85d481b303640ed840d0bae19cc6d840d99b86016c6e481db1b7203646d58db11ee60cec6e4859f1b9617742d08dcf0a8215342ce8181075a0bd47a287ad0f6620ac3ef88030fe21dc429f81bb0cf209846e686a90dca0aa4150864f045618127b9c1db1b62371419d8dc91fa203646d5805b1f923f742a385490a8615e42bb8dc11ee6373c6e686791b5616740c083ad1b920f041e18441093a34846b78fef0a7e3f9c3f84fef9b9230542ee8dcb0cd201147a1833d05660b6c1988365021602940134fe790563f3e3d68f449f933f4402d83ad182a0c6418683131b1e053c6b7833d05b60d947858d211fba15e46e0844107823dce7b987a09e1701140b280a5047a034206cc05b075a06142d28f0b03ae07546c78317061e373c7c787ad10561e8c6e283ad1fa2053c6b780d91b8204ce2bc8fce81b330541e08435088234840228165026604b4753801d01b107de6e381f71fce3f227f6c4090b9d3fae18b81d69fcf3f9c6e24fe9875600c41e14fe78b4610347f2c5751fc719b42e74fcf87663f3a7f0c66d0ba13e767ce86289df712fc77d4fd38d021cc637886a883ef371c6e48fc91b8a168c1da840d07d612f425d8d8f1b9e015c7e987330e621e443ef880b0ee207dc6d581810b360bf40dc41f78b460ed420683eb0976373c0c28db903ee07542eb82610c9e191c6e585dd0b2618f27e4cdc31b8a3f246e34fcf809a3f3a7efc5a503e63f7633985d09fb706042ce81b89fb316947854fc99fa23f246e7859910753f267e48dab1fab3f5418b8db89faf3f4441d4fd58b4a06140eb81f31b613f2602d8fd11f9202327e9c08d1fa300a40188dc1076615e47e7c41307a13f36016883a9f97) (ReplayFast.packedGroup 6 0x5fc0c7419582fe06520b0c15702c1058e0ab816282b7055c0ad415d82ae05721dfc3ab077d06ee0c081ba836706040d943db875a0f6a0dbc181036d06d60c081b48ec31e7c3b047558f3e1d523a3c79f0e8d1e3e3f5878e8fbb1fac3f447c98fd61f223a9c7eb0ea500263ef80088f671f7c3d947bd902a1ef23dcc8150f711dd640a87748e8720543a147b790461eda3c1c8230f051c76418871c869f20c41a747bb90621eea277c83d09dd1e1e41e87868f83206c3e0473590561cd229fc7f70a7d1f663fa853e8faf1fcc29f44ef8fae13ba3c7c7dd09dd1c763ec84ee869f1e3c1a740098e3a00223ffc0611fad1ec60338fda865f0ed419741d9830a07623d4c1831edd064e2b681928f47019c7a2479187663c5a3b9c3b31ded1d461d98f0c8e9701dc783468d8dc21a32114c187045107560c281d483a706140e941ad830606b20d5c1830355069e0c181a68353060c0d441d1830a07421e6c3b307990f4e1d983d28bdb1b8c2f643eb876a0faa15fc189057d126e1dc849a834b060c0d246f98dbe1be238fc37b1d310f3e1d983ce87970ecc1e5432580ee0c922f9c5ad1f3d166603b8fd8895701cc2cc43d180f63b7a1e0c3b31de5042628c8ebc81b30f046e180d900c2354c0b8810887830f440848dc5081e3eca1d3c1f51fa104260848db886330b040ac812e84bf01b40c281f104fe075212cc25906aa097a189c4f308e10c36323867482130f4408481f51b8a0c4c18680d886270f446e2810903ea363c0328dc3061b103c04d41099b1e36ac03181091b890b76021840b0131046e0b2812b003a0342084c3d101b2103c7db40d987a203646e1810902360fb41f88dc51b823e546e686d50ffd046e6e28db901b204246d883c11b9e1b546e683d1040a0cf416e833b06160c441898dab03020c646b78fe71b8200e41d3806b1b860eb460a809320560c3401e866b1aa634846e58fd701421eb4415811a87830f441028f72862704246dc83d103ea4032084c0d91b860f442f98db91b8a04241f683f11b82010c7ca809500d205dc1ac83511ec904266dc83d11b62081419d833d056612ac084839b066104262f98d6f1b7237146d883c107a23f0420a8dc10072081419e833b05660e9c1898109061a354a1e0c3d1040a0cf41bf8fbe861b03646e1858f075a30541b28ec31fc637247748f5a821330546c785f31ade36e41e88db1040a0cf419d82b3062640ac2558dab030237147e084151b8200e41d3810901b2370c2c783ad07821e4438f87731f0e0c3469043c19b860eb43da87a91fae0f046e58ee9204512ae6c785f31ade36e41e88db1040a0cec17a81091b863e3c7ea87b11b9e201c255874b027d17ce6e183d101b237143a883f11b823e546e686d50be51d466c78dc3204236ac6dc8efb0be7373c6d883d11b7208141d3803f023201fc06c8c1502aa024c19d833d0ea20acc189882320561e5c3f2852f075214dc33885f313651c66036901e878715fc404411b80721e8c38c83c302360022815c2a91d460aaa814c2a905563a9e1cc8ea69f4b010c0494f8f87a23f546e781f500da03646e1858f075a0f6c7c784a91b1e0c547d24fd580da07d425f4f758f221dca77dc0d90daa3eb46e681db1fa90c661e8803f01b201ac0858f751b9a1b546e783191df540861e8806d007e4082813c03f1e454096217845ea04719946e450219b62407e0f88092874f0f4406c855f0aca0e9a80ec2050125406e215845ea033010c80bc06901293ba61e88c15086a11047748d20a023169c3644f399e7216fa7f3c043082a3e2a7cdc58f1f353e961e88fa3829a003c0494ee99f763dea192c185064a3ba2663cfa50b7d1f6e7d185be8f5713dc26843d1998e03641e88db91b6230540ed81e11b561f6c03d85b103ae3f446c7814f0f551f6e66380d907a236e43ed8d6f03c236ac0ed90171b9e0f446dc81db1fcd1f6e66380d907a207846d581851b72076c6d887db2022363a80bc31706753ed60c283170b5e074a405c42b08d9075e0c281d703aa0c2413b47db829e331a25fc1851f690f4666380d9097e0ffc6e083b31b8a0fe46e183ed182a202c0268f1707a215142a085831b9a1f6c25d86d51b9d1f6e3ed84d69017331c06c84bf1b8a0fe46e183ed10163ece25e8fb29017202c6635015893e40063f187c590621f127dec1ef1fa13e4675a839e897f12fc6e24edb9e3e13f4089849a897f03646638fbd097e12ec6e784bd1b1e36e46d88c150daa373476d8dab05e61db441587a3029e35bc29b82e309be18c409784070de205946e08dc91a423e441d5856508820f0276dc18500f616c40f78edb03aa0c2413b82dd06793fbe0c0826b036d3f0e1bf817a90530eac1e147ab9ade059c16d812e837306040dc44bf998e370c02d8db901b2163c1d68fbd09520f6c3d588290e5a1ecc3ef87711b6230547e184bf1b9e1b546e6900f1b5606040dc81b705ea098419b82dd05a205c40b98d5306ca09ac800823d1b9619ac1534fc3998e370c02d8db901b236c46c78fef1b9e1b547d68dcd1b5607bc19e82e31f853fbe6c78cc71b86016c6dc80d90b1e0eb47de84a907b61ecc3ef87fd0ee240546d5818103720bd40a78d6f066e0b8c6e685630b7e193c7f74fe38bca3f8a80acdb1030a07bc18b85af03ae074c039828108e5404e1c08364a023))) (q (q (ReplayFast.packedGroup 6 0x3692359c0651a1e00a401781a91bad075e03d81d6895715e472943bf8b2e016407d826b011a3cec0db40839cee019468781db01061acc73a84ab077e353c0238dd703ba411a255c1db01c50efe70c86b31cea00a400581db00ca343c2558df303ba375c71d804f0096394c6c6873b1cbe39ac21e87a30f5a3b741df833d093a0b8473c47ff8f660f6239dc0651a1e053c39d8da48957019468784ab1e0635ac1308055014203dc7fd8e5f0b4a01946878ca90e7636940a78e3b1b1a3fe40eb473b9efe39ca359c00b03b6019468781e103c637cc71d8e191bae013c02580471ca636346a783ff0d66397c02d873b1b4a0c540e8826104fe35ac05080f71ff51cee032814f1a1d1ace0328d0f1c7607846f981db1fa20c460a78da4810739dc3598d4f0622020a071c0651a1e038c8208e5e862301940458d0e81c7019468788031ca602fe1fe8e6a8107019468781db1952020c04380bf1cea0c446eb81dd1be6386471d85a5095616646b58da50142053c6c6833d05b6075c03d8e5f0ffe1ebc39d80e28623076c2bd81ab03520df471d8e19047609dc6d28ca9059a0d94188833a84ef0194687814f1c760b7c6c640bf80ca343c043802b03b632a40f081e31be638ec70c8dd704ee005c03d807700e6397c6d28d6b029e02843ff8d8d0f5a0b7c39a81a5025608ac0ac80be84ef09140eb8541035606a4166823b04ee0d9418781d0848b091416c81a4a09b16c40ea504b835606a416c904984760d92359c1db00ca343c3598dd703c6077473a90479be6386471d90458b3236947fbc0651a1e32a40a78ff71b19410e0328d0f20830fdc735503f8ce60aaa359c1db00ca343c71d86b31be6078470c8e75048e40c2359c1db19523864128c251048e06a435985410a860b340eb8277002a074c114830f06c9094616c825086470c8c3b150399e523b3c2df50379eb637ca81ac585035540ce1be8ec0a06315ec0d4406580ca38627b2cf650b7d094612881a49dd3167c7745009808202527b3c04104b107c67ee81d503563a9c0d4409f8b0e06aa032c09f1be6019476d81f108e5206e2c381a883e3027c6f981f10136103c73947b5848e06a208ec4110135027e7398f6700ca35ac02f81810f6a363440d8415081e10647298e5f1cd639d41d580390aca1e8c3d68edd0eca3c846dc8829086a353c01e8f9501aa027c38d811d1ef6076c0fd8fa5832a375a7cac22b048e375c0ef87de9ecf39ac1f6809b07da082473a83f507f6397c7838e528f6b1ed472f806f1ce6103c7fe47b5807e1c646f987b510373f0471d47b59ce6105472984191cea39ac0328d6b00c2163c1f683d90f5a3b746dc8d4f007e3d9c0478e3b0f6a077c6eb824705be06923dac0610b1e0f643da8f75036e206c1308f951ced3d9e73984151ca6106473a8e6b00ca35ac030858f07da0f643d68edd1b7240d46a7425f8eca065204bc06f0822025a032c0691ece076c0328fa51ca501960348e3b203a01946f990091ece01046eb81df1cea106473940659c7640241f68f6703b601a4255825f04fe39d42c485b103a240dc72f83151a9e369403283d90f5a3b746dc8e6aa03301040495009a0123d9e81f82091cea40647298f6707f639aa7b3d0191ca640fc1048e7520723d9c8188e6aa03340cc80c503f80d239cc81f8e530086105404b503f9ce640fc04d83ed081e106472f8e751cd6163c818503f80d2025c1f68f66a07b010c20b8096a07701a47d250398b12164412f8df29ecf01a40498095041207c473a8df3206e353c739840f1cd63d9c72f503780d240d601e901d1c7540ce20a8e72a06300f46a78dcf0caa39dc70c82851c7608147ca502f87da101c7298e6b0caa3722816c31501ea0f42814c59103c206da231c72f0e5a1d943b581951e4a06dc0dc83710586086c1c9834f0f120c0a22ec45d09e6118a690c61f0ce90a2e1458d20a04705040134dcf9b9e36e2810c39b0655407e2f28fd8a02314ac38e87e2a01b115c1e94fe782ca0bba7f1c2270ab903a627b847081cf07640bb400581d200140734fdb8bd23f6605282289faf167c2ba86610ba13f2e19d902906793efe03780929f6710ec79047bf8f461efc2454fad8cd23cba7cfc42b08b13e66753833a9f2b19ac154445588aa0f4a7c7c06b01253e1e1d28e830e053de60ac817a8e6f02846dc87a10e6e038a7b7c68720211f6e1ec86550fb53d9e3a48db89ecb1fe47adcf270f453d3e343849a9e97093c1534f458ac2195c2df4db9806a36e22b7c56f10510f6e09e83da9e870e6c0bb4f1b80863c5e2bc83ce9e1b191c2394f098412026a783c0431e0b01bc04a4efb88e210ac77bc0a701a53bce15a81169dd3199c2e74edf8b42402a76dc1f100da354a75ec06f10793a6621780ae9b9f3b3c6e44dcd9b92159401c87fb1dba20a26e5c43308e137262b285be9b8b16a41f54dc38f46370678287b09b7310f47904d6f9ade1e8a6d8c57f079d36ae27b846e9b1f15e48014d6f8f6a3dd40db4d53850234862d581d4982b16c41f5483d8b460faa418c4f308dd20ae0858f6690473abc76d41d783de075a08dc0450235206e2ca8fca902b0de47bc4809809e3d3a403c06920391fde1d98f988feb019c7d647f3821a3d2a3f5c6d51c611fa63358f428fbf05fc784479f8a463c6a0afc15702bd06460bf8190831f) (ReplayFast.packedGroup 6 0x375c19c8573058206520d9ce3b017e01946878d6b00aa0284729803102660234397876508aa014c6f985390b2239d473b8dd7032a0b040d98339040e38620d9c0651a1e02847298031017e35ac02a8133011a1cbc3b28e3b00a637cc2c88e750b121cb43b5800305ea06cc1308e190cd2081c15185d08267099c6b540bf8142394c03280bf1a1d028622a80531be601946878d6b00aa329c02680a1018239cc0998e75061e375c017826305ca099e03286b31a1d098e2b3802f0b220154397872d0eca1dac3ef8195205206e4157837104c6099c18cc78d0eee08da187c0531be611540268e730142353c0328d0f1ad6161c404830f200610d472f83ed1cd603ec3df85251f5d030622a80531be6019468781dd03c2375c71d903f1ce902863b48e7508aa01344148e971cf2158c0298df300ca343c0f08d6b01ee0284015805520060f342c384351bae030439782e585ca0232060c0651a1e00ac39a876501820c640ca482980a637cc0328d0f0ed239d40f08d6b07da3fc43968f271ce6101c817476988aa04cc739445588aa38ea39dc047035111566c684551ce51cde778819488ab01946878d6b0d661152231c7491e5111560328d0f029e35ac39d8e751c320194687802d00aa014c6f981e108aa0234396876b0b2206e47e68e5f1cd6000c17a872f0eca3b746538da500f212f40a68dc5001e101c72987370aca20a46a78463093a3e546eb8e790b0a07e40d4473b9c320194687873b1cbe014c6f98fc51bae07740168d6b00aa081c8218769000619a47fd83ed0bad3fee00186690e5a3c9c0298df31ff640be3d18e5e9ff739cc20685d69f8b000c2bd82011f5a386273bc04b207d32a61b286858d0a0afa0f8c587009e07c23ffc077062a3f723b7c04b0b0a0b9c0d544ab80920f32187c4072005014e0298e188613160c1e942459f2e1092071c22906c9014e00185ab00ca343c654828100a6076c0ea81d3002a002c07186691cea078c71d8dd7061e0c241228365047609462f4822881c7000c14085ab1ebe000c14085ab03b6075400581d300ca343c65480e31cea078c71d8dd7061e0c2482540e383b63cbc001405380060a042d58d6b00a639d47e281f30cd201ec72f825101c61cbc3b28f2f0547000c33480651a1e157c2bd8dd7005e3c9411582a284a3019468783ed07e612ac2e940539ad60194687805305ca038e0328d0f00aa3fc46a780e31bae00bc3b440e3995207ac023825080a701946878d6b00aa014c71d40838aa6150c357405380ca343c3968f2700060a042d581ef03aa01ec72f83f91fd5000e73b808301c639d43b78ffb1bae000c2b3858b209d000e3ff8da50ede000c6a78e7701c639d42c5808300ca343c3fe8f8d00a53fc601580551fe13fee73b80e31cea411c73990531f1a1ff43b780031a9e39dc0718e750b16020c0328d0f1b9216fc729855f1cd6013c7fd902f1cbd41560f68fd0a0a71ffc6d2876f0006353c73b80e31cea162c04180651a1e014e829805300b2016c6f98e5f1cd619546e78e531ce612f42038c14a0a71dbc0328d0f0006353c0158083011a03f473547ff8ffe375c13b8e3b1c3207e419e502fa05e400a77cc587009e400a3ffc0e31cea39dc041876f0ace019468780031a9e015c735802b0b1603f432a87338e6602323b7c0e31cea115603282e51a1d0c4625b84fc8007038c73a80651a1e000c172c4011cd5000e0718e7505ca375c2b380031cee162c04180651a1e1154188872f0e5a3e343b2876b0ffa1f7c0ca85bf04560b043278e191c760a9c82d833c88ab0194687805700aa36940b88d6a8623000c04180651a1e02340718e7505ca375c2b380031cee162c04180651a1e39ac32a80fb0b7e35ac3fd876502371f7c0ca822b0582046c1888d8c85cb000c04180651a1e0b946b5805508aa1da604686b381f639aa22ac2e51ad6115470c431180ca343c0a78f0285cb011c3b48e5f076a060c03a80a3004e0b946c680651a1e32a470c82471eae3dac28d904102260c42172ce191952091c785811b05ca0b4c13b836502e6369222ac0651a1e015402380e31cea39dc396876b20ae37cc072c26b2051000e3b48e5f01c639d473b80651a1e32a40008029000600bc018802d1bae394c6c685871cd61ffc22a8d6b1c32091c35981eb1be609ac072876f205111562c380a300ea3be4087845520811ffe0328d0f01f641546b5476980ca343c02d8e7701c639d42c5808320a600a402480471ca6375c2b28cc71cee038c73a80651a1e016c2c587ff01c639d470c864f0106019468787710ed21f7c71d822b05560a9c82dc1ef04c240a46f9505983de0aaa82bcca903d609461288e3aa0ab05947b582471c31414e73580651a1e016c73b80e31cea020c3ed855f0ace375c70c8247035241460fc8e3a8fb7162c3ed504f8b7e411e32a8e6a81c7038c70c5045809a3a5a820c46709f940fe100857b1f070b7c0d540e39efe038a204c5731e51038e73584091ca6019468780e31a9e020c07e843d08ba25aa204cf8301c6353c0418e7700ca343c73580fd12d2102472f85958b2a3fee01580fd10753e0e1f68f829ff310b42f64ff785660caa071c0e31eff081c71d40e381c638ea79dc0491b1d038e07190451be5038e0328d0f1cd6038c81f82471bae00bc0418e77077e35ac7fb8f0382e2)) (q (ReplayFast.packedGroup 6 0x39ca869c29b21a541a628c90688e6b0dcc39a4d8d86fa3632072c05901c943961bb908486730e5419c50c586f64312871c5152035102601d8408a15b169c85641a78b0a069a1bac50b06e904ce01c8132a1c338dc36a8e34a177160c85d481b809e206a02dc20300b53c6e20b8f1a982b01ec60a47a9809e1ea2842c511210941f628383730a563b5c83e50df8a1604841bd815e9ec706f47b143398a460ce2821c52307221ae482183a8a1bb0dac1cf505f8796146c82f50db8a1a391a229c51108a543661ce80f502ed435e2d684c107d54356290852aa1a707043228ec8a1a3052c7a142f99d161c0c37f84ed05f21e32867c42b0a32189c22f50cd8a563c467888700817f0e6405f50cb889614b2864c35f06a6065c12b45d386fa174c17550c786de15ba862c51302c1430e51380b916bd43060b090bf8ec220e437650bd80e63d52229c0b902c10c1e226845309f90c161838347060940a602c9028a17701341e950b989761b327cec57d1f3942de03387da9e733ce40db50b580d211ba6b7c0671add42ce01d85731e493d1e00d8f469adf16746b750b1824604844a7500d8afe012480650af8aca3ca2856c5e10cc61932855ced50dd9429602390a4a15316942e850a7809e3f12852c58104a606a27e2c2491f89428e01f812c94ab425c52a80b713c942862b081e10b7d427e289837b0dd9413603d904ca13b1dec3cc459587ee165284dc3b508d942664dc8955017a25e284bc94912d602f44b1429580960a5284ac5530c5d424e331862aa123178479e508f81fa214a7f0c5751fc142362a5862ea11711041ff8f28a11316940ea5087876a11d20f8c5b100f607c20d3c2e1034d421605e81608c17182c30b855c9e1b0f7407a8f0ca1070e3417f908187461e2c3cb45e78dc6179c27e507f830e0614146507d8a0e1cd283dc1430292009a83cc4df099d0a561738294a0ef0894149507587660edc22c50738c2a18242ae50718d4a1a9c2ae506f8a420b14788852aa0db021c083506b8a9a150435750698c361182162c3950589419e215905f08b141962838e471dae14aa831c52f020641863a387eca0bf160c822900320bb032c0b7423989ee133211ac239068608d272bc29d20b91eae3d584749c8f0ddc05b816099fb391c67e83f31cad41760de8290a0b70c44237505786d63e5214ac58503590a4614a835b0521414e30d8458a0a33c7c24d504f8d723aaa825c8410e01411e1d090439d061c0281fc69b0d3e2e520e9c5af03a540de10d8814a05f125c08b501380e607427fdd00508e53b2e76588329fe337fc3788e009f9b10cc0574fc58b0206a27d4c54d1f513ebe28786ec8ddf1b6422a87008a4f1bbc3af8162888f111c27585269f5b18dc37f4fa58b0a160437c42c58a420b127cac21b046d1bbe300850f0ddd3dfe03f82129e33143c78c4f6587d211ca781c6330e053bc627484a29d971f1c2514ebd83923d8a004c0090fb1183630c860d0ab9375e2918dd6901f0e44380480d907214e21bac3750d421baa258c26709611f4e406865b09d61f4c4074e7989221ae425187c30e0139d60cb82e89ce718dc3814e6b8afe400a3e5c7450dd51ca639487ca8387070c19342778a161b6413b86ea9cbf0e84729ce9f0dd938ee27b845e8e5b0dd439686ea8f5b1fc43d64ddd83ba377270cc7610f9537ce3ce88269baf1ae43804da58b76197a6c6c19705d535ae34f86d89a9f0f942ae4d0f83620c025a1c6bb1685329e1ac82ec907718dc40648298fba149a406c80d0e051f4e3dd84468f1f1dfc13747699e3e1aba39ac11f02bd1cb676582c88d670bc42e9c35f04ad15be28586990dd514e634c871e88c71b6422ac723108110463c7884486731b0c380430f827a0c0a172c395058b1aec38042a5858a1e32151c12502c50a2e2d281d284ef1c8c41942678fa62112131c7230db906ce3ac874e8237012c0d240c18d6a0caa05fc1bd051901962bd81a680b715ec02081a880ab104475e40538d5e1aa41599012800738640018f7f017d000e0018dd71c32414405f400380ca343c73a80031cbe0fe42c7805b0ace00bc02a805310760f6473587ad01fa1d9408d8d4e8007014c2358002817f014c001846b00ca343c05f8dd7005e000c02980551cbe06cc06087631e4a08ac70c8285054103060608e5e836706cc05f8dd70ae6159c7298e75082639ca0d9c00304c639d433382631cea39ac001859f00a602846f9859d0366019468780bf1bae00bc02a85d31502157c2bc8e53107612042314263817e375c2b380651a1e00bc02a80530006098c06087631e4a08ac70c8285054903060d980c084c702fc6eb85670006014c0508df30b3a06cc02a864f1ec906ce029800308d6410c72f4133893a15ba060c00300a6028481b40bf9c76014c19e82771e050156029800300ca343c0ed80a11be6077402a8dd6814301cc145405583b6000c0328d0f03c239d470c857b1f59014e0328d0f00a637cc22a805503ba03040258dd680ab38ec05f80651a1e35ac02a80a11ca600c4099808d0e5a1dac0298df3036606e417a82631cea159419b8e3b017e01946878d6b00aa0284729803102660234397876508aa0b0416f8fa484c7014c6f980651a1e35ac02a80bf0142394c0188133011a1cb43b581b303720bd470c8e3b0e5e1d9422a8e77040e) (ReplayFast.packedGroup 6 0x468c6698cdb087633520e9c50d06da0746090815e839f450c57041cd839a073c14d8710839f1c3436f837d03a63b0c0bd851d039a0aa430e86f90d4a1a9c0e882b300a647f417c91c90442049c7579071004e073c0a391e483a31c341be817b0a3a0734154861d0df21b7c0e98ec303a20ea43cb8f0f03ca29ac47a808702a6055409a811902ee47f40b780f105aa46e20f2c3a90f2e1c8c12141d182f629d459c8aed03a2021c0d891c71bd2378c6f2809b082a46746f0843b16dd074e386817b0a3a073436f837d06b20d6c1cd839d02ea47241548eaf0c3a1be4335868f0d4a1a9c0e983a90f261e5c7458723228623cc57091cf03ca2d52121c68f228507968f883e508e5074e53a8b3915da021c0d886bb03a6024c037847283a733a40e98ccc839b079438686df06fa46340bd8ea31d86147412182d705aa05bc75786df0a3a43cc308821f23fe457c74e91b920e20734146518d873a07960f2870d0dbe05ec28e82430de243ce1be82d321e6441e1af82d504ad0b4e1be825904a70b9c0b742438a3a1b7c1be86f904860d7c12991e705dd094e1be82d304a5090e1be836504860baa0f2c39b06b61c44386817b0a3a0df430e918d04ae441c37c818b03461a3c1d48dff240a1e5c6fa872303ca29ac8a1c6bb0db107961d487990eea450c0d7808703c9450e8a1843b1bf1463653a8b3915da06c48c6425384a605ba887c6df221d3eb61c98faca3c30b8c0b751a39f1e468c0494ccb86fa0b348f04cc39986077c665520782423ab2902c3d31012012412a52038606480609a90d8a3ff0df40d091a8a3fb0df41b2823b05d147ee2d5864ca3f302e40ae51f7818602ba8fac37b08a53a861bd8ea0a3e70f7c23951f18c1a44e42ae51ef8856476a8f6c2b70d9547ae07a8296a3d31ae45aa51e782ca095267ac3f119e947961598326a3c702240a950c186f6144c86051e184860d92688d14502ed32de65b8d1101fa35628efc66708e532be65b8caf01f233528eec08719a1476e1ee846ca0270d7c12a41d183a201dc8098176a3b30d9427d80aea3af144c86f812123a120361bd8ea10ec220328eac4870b7219728e9d0c50a6203fa8e8ce191d59473e1cb8dd6a39b45148e5c2b506c947261be81a102520ba28e3c1b1199947160938129228946e606491b8a38702245b251c18f160c128dfcead0f8a1d3a7d1c06b1f4546f6007814ca377072c14751b986fa0594061913705d146de00a80d2a36b085c107806d1ea9070e0a381c2a3671ad431986fea3631e1c3a651af8a4639ca8d6c29b043e3b8a8d5c39d1d4543be30c90ee9dc70e7477151a9819209528d3c14b065546960448154a34701a40bb51a18b7a467e681867319ad4676067851b2035466e6d584caa333074c1e881d100ee133a53fc087011229fa8cbc38d073d465609e86c30609464e1af82f0a3230dbc375518f89da1c02879d0f306c93b8e3238ee2a31b376435d81d31c05462e7c8815a9f5b1aec7d651618c3a45828c4c3010dfd45768ae8230a30f065c14f8258a30b17bc11b516ba0ae0dac3bc916a9ecb192c0138e9d1ec9460e37c9071044f089c89c5181a25a132a8bfc3dd083945f67c884528de71bcc7579070a2f70674174517983160baa8bbc50d1d0145d61b68452a2e70f7423951718f320e7a8b7c473200a0a5a8b6c64722d145ae3ca83a4a2d303d47fa5167831244da70fc4411c3d0be6371822306c909be17c826ea2cb1c9c0825131819e44c28a2c0f12289458e28986eca2c30a7c8644301869a0994180515f856a3a8a8adc51306f6456c0af4e9d81de3a7213bc69904ed4176094905ca2bb062c174515b8ebe1c7a8acd05722af1dec3ae51559cf6444423950f386fa0904879515384ba19c412a515186fa18640d1825ca29710948a5841aa29f1aa41764ed99db2181a8a6c1270252009a8a5c3e11ffd452624e8dcca28f126c27e514581d6009a8a1cb4d15fe2a240d88dd89fc70d7c1aa8fe2a2830d7c1aa82eaa10f0edc843513f856e1a3289ec2eb05da012c0d447538ea61e6a89dc0dd020944e621885eca26f0ad4013513586fa3a8c7619133856e157285fc3790a2642fc87d51318a3605ba897cf0f02a506fe0df80ef05211c9e393879a8d9f1a1c367512d89ee11b2895c04908493f8e7618fe306c9449e1c79126a2533ad41d44fd381d603c47aa82110122009c15a81271fa60bc2893c38d15c1449615b8364a2470adc1785121a1f20bc288fc8050ecd44761b28ec30446157284dc3b72135443e1be910ea2373abc7a4504986fa0b34824511980920f4a88bc01d02993a5674a8194a22b1a1c2ae511380da0742888c0a90451443e12b910d859a0d92885c37d0a36033c0b782df04b13fe61118ff8a2130e343a251078706033c12d481586de3c6440a883906921fba882c39b06c9440e11185ec8f6b011c3da510186fa065c14f90c905e13ebe2fc8faea1ff02c480d50fd833e085a87dc5131c8d3aa675485130ebe391a87cc35f04b943de12c825d043e0aa287ac1b11bc943ce0b282e8a1e318fc321855ca0430acc81050ef86fa0a6c0d190ed843e095a836c0bb20d943ae1ee84ce8c831904322855c90770e5c41d50b787ea42da874c6710a7942862c890a0a1cf140425141d78b62075a3edc3f50fb5373e1fd8dcea0bf160c82f4e73872e)))) (q (q (q (ReplayFast.packedGroup 6 0x1aec484890d0a3a0e0434786a50d4e0b8c90790f102de02c436c88250e8603fc06e8d4e827702ac19d8137072e1c340bd851d039a0e0446788cb156e2aac1d490430d761e4c3cc879715a63a2c3a18f0f0e461bfc7d692130c662b5c37c91c70cda19c4564813b01122b0411ac3dd23b6481423984f7059a05c47e984d08277073409d821d81621eb40b7413b820e03fc23d80dd22e62b0209bc1cd153a2bb41b5870d02f614741c086df01560e441cf87990e8604dc1598333073629741b2808720862c146da80dd015203fc11480b1017617ac2f2845f15fd04de0e68a9d15da0dac1c8839f0f2e1c8c3ca87bb0ef21e4c3c38e8b11ba2364386817b0a3a0e041608ae1159e076c35d82430e021be427584e10e2217bc30d8aff017608dc11a8449069a087401d85730606065409d81370e292b3e19d80aa91eb048468c46938d221c5a33bc51b06fe4172187c3dd24090b567ff873102dd073e33b873081831a042ec86a8815b1afc18740ab8e2207340bd870d0a3a1b7c1bf80c1039e0b54159839b06ca02ac37c91c70bde19c4304901f045202a46da84d9015a0e3c1b590dd213a479a056cb6f017634aa055c17b06fe1c3436f82d50566030428e81cd039e086c35286a711ea0e3c1b590dd0f2a1de48ae816f0252049c34982a103860e6c76183651d5e009c0558d11015a208a47ac37f07363b0c15983650e2224345bb839721e223246fd82a107ae481405583d516fa148c35c8dd70922233613384ac91933e5c8aa40ab87363b0c6da80ab228a207624b84fc87af0dfc094917a85ab03040bd837f0e1a14740e7821b0e220e5c1eb836b21ba1e543cb8f0f05aa1be48798671016237e40b780fd0f5b04640aa42d58e1a1a9c35281cd01820e5c0bd837f0a3a073c1eb90dd0f321d0c3ca87790f261df41b5821b0e221a4c15086730cd61eb447988f520860b545aa47ad8e2207340bd870d06fe147406081cf04360e5c1eb836b21ba1e54349866b0ce60a8437887790f263a2c19c86bb0e0213b41a782ad22ba48140b7901b07a204a414a821300de02541ee86cd174202ec69d42d59a9e037413681af05aa47140b742d58162457407f82d51efd1a4e34787790a3a0dfc61a8ff1069e0ab48ae816f1a4e0a541178dae87af0e5c1bf851d039e1c440e6890d12122ce435d83d70df2471c3388b6f1c0602ec3668d272416059465343d796721aec484890d0e2214741bf868f0d4a1a9c3788b77241e43c436c881d103e209474587c50e861c0427084e90946127c08c83bb02de02c41eb86731a9e037407f807f23860f7420f43d79c061b2c2d08674839f1c440e68ab720860ea456987930f2e3a2c39181cf0d6a1aec55582b30736469a0e7cad3072e232446686ff0c7218ec90986f9238e19c43368ac91bf238046fe847b0ac62b041ee8df7159e0f5c34987ac818305ec38881cd0e1a2a74576839121ba410c3ca8797160a1de43918fe70d1e073c159839b0296030436c4fe78a3a0dfc37c91c70bde19c457f80bb1a4e3f9c11a51e78566479a90acf0f02a1484e34786d8a4231a3c08c8eac9a9f11c423984311a9d24ae493892b004d483e5bb8b7d241b148c3618339092204f4258473ba4121cec174520b86fe05b40b282ed05de0d8415a8047228a344406a80a709fa130c6d5520985d21614176520588e611b40ba80aaa3cf0e6c8f350f38ef20dfc879823117ce3f9e0c58fe6a3fb01e40a6515d86fe02c40b2915c83870e6c0e1510585664412879c77921e60d3a8f3c2eb06ca062c10c82328cb31b5432c4cd9885633628f0c10f0259471e28c861b0df146de00e812ca347455c11b518d8b9a1092137c3970efa09ba8c4c391074945e60438154a2370e4c745878723121e32885c21b046143ce156917904613ed635a86fe9f3301a40494ef1a0361164748c0491ed537a674f871e9bc718dc1cb8e911ce5102621d84089bc30e5c31b82729bbb1d5c3ad8e8b0f8e3bc4381480d824220326dac14b02ed336e2d686ca815713ec055843101c533662c18458997303f465c41cd8e1a0df40bd851d039a204437c4ccb89d21f1425141cd8e221c3435386a502f614740e681970dbe0df430e829f04ae061c1118eaf0aba170c32186749987087c14c8256902f205c32e47d389020e5c31b87d28a6314c408341b3836605520e8c50d03a10796398803d236d07360e6870d0dbe3e64386817b0a3a073436f837d03ca0aa430e86f906760b8c16888af87363eec0b741e58e1a0794408c61d0e2110866618db51bba33620f2c70d03ca05ec28e81cd0dbe0df437c910b05a61a3c35286a705c20b44064833b04ae061c1118b8307521e5c391839b084222bc2ae90430db22a5468886b507ca125c268442187521e5c39187990eea0e6c1e98ccb0b6616f466d904d1f6a20446f684209b4f03740814421899e10848218b9699b70cc466ac6b50db1330e66181e103c6369a665c6d70d6a0cc40d7808703cd2e0e0a38141223520467c7873100da0cc20f2c1cd0e1a1b7c7cc81cd0e1a1b7c1be81e50552187419d817b056614741cd8fbb23c21be20f2ca75039a1c3436f837d06760acc1cd808703ca17bc30e862719961bc45c18b6f05e212046d281191022334e787815483cb1c340e6817b06760e6c28e837d22161be41698b6f0d4e03241e98a75010e) (ReplayFast.packedGroup 6 0x445a916d0e524573ad486e5229872246f67428dd68eef1ddc7ca4dff873a37fa705c0bd0bfa382a768d04d06611dde76887769ebf3cbc2cf8f5ea2c70dec3ac8e8d218a458c05891bc94bb1a7c52e522786ea273a5d8c5850d552c9e5938bb1165d2c9e34d8b26a44b05b422c8f56a35306648d44dc387da370a6aec38d1ab9488e01e8e0ca22b3abc88a84fca44311ac20d42a386e61434151521f86de0dd474f882ea43b115436d5131870644c290dc3e5099d13ae1ca84eaa407480c7ff42c986d20b2290cc4e11e052a8e1b4836b1545463e0a590d8a2373a2c8c7911aa42f05241f3807ca0bb0da41d244ed9d16417427682e4a42b125427e4ae195c214ea909cd1102ca125c08b836109f93cc62d68f30a41f06f414e88dca41711ec0834ead82463ab21a7c21b06e20d3a901c017026147a6064816ea3cf0e141b251d98b061aba8e2c5810c5129761b98a5d1a75470e34f8eaca37b17bc12c4b278d322c9a5d8c69f17612bfe1bd8afe9bff465c6ff8792857f1a2c24b82be86530aec1944ec9853206f41cc8ec8a34f0e447c351a189321a32841c2af210545f600e800f01a51cb6350850b02461cb28bdc787240545be07a80bea2d70da48c444eb8a4613aa82ec2af20b945761ee8422a2af1ae436c515586da45f28a9ceb51a7544f67c887348d2f1a5c3f85125830606141074a5d824a2972879c03d01a542f62a0864ca10b04f46da50818162454a82ec6bb2235407e215828108e13fee41f8dd69fe31a043654fe78d2a1a7429f4fdb824a1a7c1644fd38b4615727d7c4e11ce53dfe28c861b20353bc628c861b08563bc27b2c49109413b467458e729d7b03748684eb98d3e128a705cf9522ae4212344c6891025357e340906b0d950a2690a875a846b0a2411a4d599abe35626ffc7870f1a086486c80f5026a0a346f4c1af05fd36d61ca86c31ea20ce26cac0470af606aa13ac1e31bf909c613a834904e1357e3b088391d7135768408eb69ab3144c39a4d3b86e61434092815e95ff47d43af8fae813f013c04f4a7f9bd20e7a52eced105911cf600780170125156612d8257008e40d22a3c01f0022034a119c047008a0ba20e6c6bb23d107066998ce101ee357a0a0c36b046502ae055871082772b848de80d4815704ec0bd870d07021b7c055839d1d8614740e6829d0282471c37c86150c12198c0df873d0a8e05bc094812714ba15640e0454782ca151a39ec39d06be0ad4149873d00262bfa2a3c36505e208940ce80d482831c34055813b02f61b7c28e86a50d4e070209dc7110e1a05ec28e83810156073407a90d90c8e04ec37c86710522236418a8546827705ec38686df0a3a3abc05590d9026a191c8b680f5039a0e041ce8ec30d4a1a9c37891831a76014c86881470282089426c8027025205bc8f98f7b02760ea43cb8f0f14fe054a09dc13b14ea46845b24d3b867634ec1af82250e7605bc09481271ec934ee32380f5073a45ba0e0ceaf038134a61b5823683830a741ce8ee311ba07047f14cb79aca350407b8cfa995f0bb402582ea994f137c6fd4aff9d5e3a7239dc1650e752b8600a800b01a92b5e06e91f2959f17041ef841e8fab1d843ea4ac187c6108a55bc225018a3a62555c0d502dd2a761ee919a91bb03d4323829091b33fec148454791ba0acc46c839906fe0bb4094812702d2059452e8547227a3d8c0b880bf06c63aba52ec0271d3a08948ec48dd8732061483f817123c923660a38ebc919f08947e648c9830e061414748259bfe36bc1178d2688c3160c23047ad85d248240d4473d86fe0b3414781c10ab91c562c0862a8daf070414844eb8d861c12224c6490c961572187c14720450b36370912484a3011402382ee848716ac7ee42358152094209dc08714e904de398803d002a0342055c70d02f614740e683810dbe02ac09b82b306660e6c150836502761be480f85e502de08a400a80a91ffe08766578cb701ee03ec694413b815604dc0e6870d02f61b7c159838107360d9438883330542147434786f105c605bc7ed813b07521e5c39186750b661b720e7c2630f2d04ee7ed82a114ea021c46481cf19ad04de388821d00fe04dc09d821b01560cec1cb870d02f614740e68381046a0dac86e87950ef2090c37c85ef0ce219b48b5823301fa03dc0c58e0b1ab242f41084243827604dc1cb80ab039a1c340bd821d046a43743ca877906d6086c19d81db0a3a0e0436f82c10d1e1a9435382e305a205bc058916b046215b401781950eca1fec04490dd0f2e1c8c3c9836b0c9e086c757824311e62d148789043061e2d52121c26f0c7616fc35d86d6846b0cec28e8381121a242459c91c30d76173412186f90ce2198c11a8b7d0d9a04f47058d9501f605c46ae4243921224341c086a50d4e0b4490790f1061d087609d8137072e1c340bd851d070202ac12190dd0f2e3c3c16686f90bde08748b542cd827604dc1cb80ab0e1a07340bd824321ba1e643a1879306d61c4410d851d07020b8c0b780b101fe037435386a50dbe3abc16688f321e2353c8218b54859b0374137863304d63fd4239847107a23e5c21980d5007a333a121c711072e14741c08b3904861be48e385ef0cc62dbc05d86bb16ee483c28482cd0e7a1cfc3a08e8b0f763c3c391870102aa1b64275849d08910b3608380ff08f603748b98b648487)) (q (ReplayFast.packedGroup 6 0x14647789067238d0b4e169820c8e7737c4920896882d30e0436f817b0a3a03ac0b4816e8deb0f041e587910b060bba0b4c1691d5e4532106c525041a05ea119c47720de2682106c52501e6083433b842b0a363b4433a861b0e1908363678233211a0dfc936851d01ea03ac078909b229a05bc7ab819d07ae085c10682b30b863b9a119c6cf01e608cc1bf86770856146c76886750c36185c7358f8502ca3baa119c37f0a4a1b3c07984df01ba08cc36f851d01d603c40ba909b1d8638248a6816f01621cec159910c84670dfc119920522321bd2902c6750ea21bd2119c2331ead1bd67048e052492335c695843d01fa26e2367c52501e61bd40ed83330e1a1b4482886710ce60a740f781f90702149426f80dd058205ec0b8851d01d603c40ba8eaf0df23b0c8a6906705a205bc90280b11eae1b3c0149231a21a37bc06c8e691b36398417985671d294436886913308ee268486589c2a267267c4dd89b90a1241ba886d231090a2cfc5c490cb8a0241ba847c3a90a42432a828c5250e1a0e0436880f309be05ec0b8851d01d603c40ba8eaf1d8645346c946f585a61bd2768c66d1b1e116237ac5250e1a1b4437a833b0a4a05ec15983810a3a05c493a80f502ea130476846f586761494368870d01e61bd25a8c70d07021474828800f024e423a37ac2b30a4a05ec1c092750a3a01d441e90410cea494c087800f221903ce29280f30dea1c341c0867116a2492c37c86a70b9a108c20f84d923b610ac89983d2a4b7148492bc3911e39441e1c887ca96a314947cb80f30dea173421283bb07ba0f7c03a8467076a19c4292870d070205c40bd905124d214740758175001e0ad4093848f09321be4364868f24ae0ba492d81eb220e14045a88de59b3238dc17e8de4a4af0ccc883850116a20b1442088470e461e741d4915716e92d4659a904316a1441e290852b0fc21f8c3f68e8b0f8a1e7424f83a916ea0ce459a47c98f921e6a37ac0f30b9a1bd420f86750a4a1c3489992248deb149407985cd0cea119c1ee86f50e1a489412247ad8a0e140c2808a3e8deb067410b821124ae1c3402683810dea1bc48a382f08ee7013c92e42d381ea0a82120c6bb143d03ce079837d24e21dcc92585250e1a187437c86a704820b4c20f42418a4a1c341be861d24961be435286a70da219cc2e0910704820b4c3d680a31f3e034a3d6c37d04b60d6c7578e2c85a7202c1e9424186fa492c37c82d30d4a1a9c3d68240a20f0df488349258a061404492424181e205d484d82408f5b0b440ba909b1c5903ce92892710ee6149493d841f07660dfc925870d244a19d437c82a124f249dc07980ed0f5949ee33692710ee60dfc92585250e1a1be493c816f10163d5a93cc37f05ae49d293bc37f05a249d607a9204a4e719d430e870ca4e314943b99133a26605ea937c011002649ae1c09183a0e21be2899c0110026492c1bf812902de03240248acf083e19b42e3913323061c32899c0110026481473d91328ee71dcc92850cd8a4243323d6d1670f591dce1bf87730ce20f741ef8467076a1494936851d20a21be40119071230617b411182a09f0b06a47c241dd9b66376c0ee8cd6a21f146422c46b380220684887822320e21aca8a3c2b5228d42562a29094a44b185430d83d28ee71dcc928514786c20adc8a3510d8a3a187430d908f9eae05ba3b9c5251f2e1dca6d4c37f22ce0bb4175818322991dce886837f00ea489433a84250ee615fc1e98d2108ae36a40b7812702e20ed40ba80f51a224134761842117ca2f1c8478c3ca44b44341ee83df08ce0ed4292866d100648927c2c7ad1f0a0bba912c37f0e1a414428e86f90046049c0b7907122064892886c5251f2e04a41bf867724d619d4212910d02de1474936c5250e1949ae292846707ba0dfc007866d20a31c34934851d20a21be2934c70d0da2147427e526583060614109508d8306499252ac5412119277e52a80b90176277a88ec47f16bd38b61be911c9c3f387c716526786760bba932c1850419498e72a8e6107f233ea359c37d0d6549867d3846c8d9f41042d684c10d9d44662bf83caa21b15fc88c4de786b20d4417842d985b244326dec51f0a5536a640d9019084933360b88116998b36f466281df03c63332662ccc503c236a26decdbd1bce07746724df1890a11dc4b54dd19ba237c40ef81e3199d37c666481e11b5937466e88d0303ba37c28e6c37d1d8608ec0d091cca4bf160c354525d86fa01240269120a4b7060c0f5902323c949662c585bea4af07d492ac4d9084937f66ec8cd103c237f2929c3eb0a9a126a8c9cf4d04b2095c02291928983130482052518a4a05ea8c8c0b913e9094628291908483030c1bf8ec304a209048dc5137890a2e3a128c37f1d8644dc1b24233846609447c2857d0aee19d2927c54d0a821aa2926c61f2339492e279846c8f970dbc3e552499c12335c1fe8e04a48f431c1b78744a48b3a3478c4e139c2634ac1178db2a487379471881df03c236ec0208ce295e7121423f8af2a48311fc53d4d0f8726343a91fc5050a0614045cf523d82de009c278811688eb13dc23a523b85da1a048a74d939b26335c0a78d70a4731f742974821875220843cb523786d60dbc4c2523581121214201523386de09da8b2d1650751453e904914ea46311fc831522f95320de45785117802a) (ReplayFast.packedGroup 6 0x31dc1f88c64a21b0fb477c4bf982e22fe287ec1ff03f630da844cc450caa30f2843c655187641fe2d48c44a0471b8c37081830766161c2ae4f538aca158c6384f4d83fe026a7a0c6530bba08bc3034f398b223ce2789c121051207426fec3910a0a37f2788c50121a93bc6123881a9d9716747a04e958a4220a44074d9ba2a60e7a4e4cd9b137e11dc4e44d9b890a11fc5c649b98a42366a241c483091226e273cc37d032e4482729c2af210937f61b784e589ca43522fdc36f0bf6394c86e4deda4721e6a6edc3750d423b2a66cc07321112b7e35c84b4919f0e5c86646f38a2247e2324c36d0de503b607688ce857b0af48d042278c92089a555c5231cf101c6038902294b33e5c6f648af872a2b7a359c36d0d6522762908f130a5512f625e84d48ee7153c2a8914c8ebf33bc1fd8d028e770ddc0b046f386ee48f2359cf9102c1174e3af8f1889e713ec23844d580f20faa1e7c01500160342122c5b10ab905a602483ce81e70c9426440e7848a039c29280f302d219ac1be866320ea18fc32186d10e1a22741dccf97106105a60b482450cd6039c1be866320ea18fc32186470cce03cc29286d10e1a336444e86f30a3a20c47a685d5032e174a0b4c2450cce19ac29280e70cc6190c31f8425084611941dc837d20ea1b44386889d0de614640b443b986fa41d438683b90d650a463b983cc84a7157411191f0848b149412284df01e611cc0798ff5048a0a4437a80e70a4a1c3430e86d109aa22bc14f829b08e217542798dd102f6094c662873b1cca39846b28cfb1bde391413583ff14b1094e1be824704a522be1488dfa89ab18741be86730b4611c483a84f308622272148c0f3052211ca173c2c516950a4607385250da21c340798471086218742798dd105220a7c16882e306fa0cec457817a852318741be867520ea168c37942458a4a03cc0738ff523e611cc23884f309f610c41be870d0c3a374444e926f0d4e41d41e986730489075e2a083ea81cf03cc29280e705ce075c07386711bf5075e07980e70cc614940eb8471086610c427d84f308e619c4336870d0de249441c08ff5210e1354771829121b20e7483f835f20aa01ec8a682f089ab175411491050676084416f819d1555075e331847108623fd4843866d23e6075c21282e78cc63e5c23941d78afe18bc3788381244a2024008804d224641ca073c0f301ce19ac238843109f613cc843867303ae149438683811ba21a9c35282e71bb61bcc6a791f309a9376e9328ec3073a0a82173c0f301ce19ac7fa81d70ce61494173817a9ba30e0437c42e788e210cc21884fb09e611cc843837f0e1a1be435386a51ba20b9c86c839d0be601e4761914d1a9e05bc60a8eff02750b9e1bf82a10baa084c74782e71555374621291f324de0f4a414c8291089366e788852c92d714844074965886611ba4b1c35906a20baa2eac3d121a23052073c1d701e614942ea908d12c6199c32386430c7e085487e870d0da21bcc44e84f110620ed403d8f3d01ce3d4c89f496383ae175484680f30a4a11c4239867509e613ec21885a30e1a22761c08d9a8bab175431f86430c8e199c0eb80f30a4a1c3444e851d0a3220c406b904d043a37f44a4896512ce258c4b5839724592276292870d07021b4475786f90d4e1a943798f3d030e37f4882889c8bab03cc23884730cea13cc2d181d70a4a1c341c086f90d4e17542068dfa99b30e0431f8643085614648e3910f19b249bc8014d9b8de61be20ebc1d724a1174e7048cd71c22376c0f0873a83af0dfc07982c10a4a1c34368851d0df23abc35386a505c60b840b780b10ba619ac3398ff508e211cc778843108663e5c0eb80d5002200a493780491a9e47cc2d68dd11d2a0a7419991fd2462366c3679133046647347304d9ba21a03ec6cd510d99f6341c667826b15e540a622583a89d2b3744150873b04c203647308def1cc633ec814856d1d29174e1bf85250e1a147437c82e10d4a1a9c3688eaf0ba6199c321863f0de63cf40c38211220a0cea2e9c0f306fe1494386851d0df20b8c0b785d30ce93bc600e800f01a9174e7fa847108e610c421985a324de03520b4c8090ba503ce29280f30cc611a4321863f02d20df43358ef120eb060c8864f4d86fa464a359c37d07661acc8e382e1221a41c2359c3b306fa202412b8f4d06b601343594ef182f60ee61dc870c96a3147437c48a99bfa1cea44ec8a9219622721dcd2690a3a0ee48c141698a4a1c341c086d101e608d431f864308d2198c0ba817106ca3b0c0b485191de219dc80d90752426451a0b4c52502f61b44386838102ea3b0c0b880f124d22d4428e8169077249bc90942d988420b646208bc703c2307a920c4fb08d948f61bd8abaa40b44448824233846641bc4cf51cd99f646e61ff8e44a0a3012480142d38a4214b2079c0f320a21494386861d0da20df4078817521364734761817b02d208f416991b8a2cf0db40b0512d99f6366e6cd814f1afd44360c38256a0cf419c67783f119ed419e1fc83ff1c813e16281850116d53b468378b309be30dbc8c449a19df211724b4c37f229a459c91e46cf8a0614044e142d387021b7c28e836505a21be2106d12d09a103ce07985250d9e083433882d30e1a1b441c089690a4a05ec1c0852509be037407881751d8605a40588f5707ae0acc8868e2892d3))) (q (q (ReplayFast.packedGroup 6 0x3ca420f87a5008220140d4822b1fda43c464e4a658ad6163c2df87fb1dba3ecc01a8bee8ccb06ac22c853f0dc61b8436f866519161604314864f0cda32242c78dcd093a27963548c8e8ccb06ac22c853f033e1ea433289e514ca127453e88ab18b6302464d4c5b833e1b8c37086df030642942c08bf10aba170431449e58232067c1ab84f5016210f40b78a8502422792332c4590f5206ac0cf858f18b610f46e78a850caa12746248cab0cca329262dc1ab08b21ea42c7853f033e299424e8a851b9a12044b64bf59e7a4902543c6b9150d2efe2c786571b9129960cf8ca5214a2fd22cac5c10e1106ae0cf81ab009611641ea853f0b2a2efc73b8bef18b6107c53d844114ca322a62dc19f0ede323c36f90b518b6322a85ac57b0dc61b7c33686289cef067c8528c8b1cee30f27bdc6df14fa1a645414e7788b20f5429f819f0dbe1ed4123857b083e2a0c53d860114a52efe2ca8459033e30f45df8bef048e3dea5dfc59508b206ac5df8c8b033e1dbc64786df18b71104605ca8d0d322a1201ac03522a52efe0cf804b14cb3f1461e45958356165421d843d177e2992604c57b033e30245f94bbf8096067c2bd8bbf214a30263da8c42977f067c5f98fc517c9299621e843b14ca2fa40cf90a518ad29960cf876f07aa14fc36f8f8305be16046528a6514c516560d5845907aa14fc0cf8a7b150a165473b8a65a1fa107a2cac459033e1b7c54686990b291a8627d90b5012516560d5819f0ede316a1b0c3d5248106ae22c819f180a0d840d58a85033e1b7c5468bb10d32302a1b0c19f087610f460390a517c506ae22c8c050d421b8436f86a9180a0f5429f819f0dc61b841ab86df06c2060c60582ed14c606ac0098041008e15745df841f17c616542cf8c088d43067c1ab86df06c216042c29209180e302c21d8a85151a1a8453251239e4e1b8c37088a10aba16bc3d18c22a21b1b842d783170d95298e5418a7d0d42298a87ec04105be480a85cc6c10fe10a06371828123f53e0e0258f828a7f0fb485c90fd078214fc88683f707e63192886cbd307de2f3229fd0b907da43f41e0853f17a231841fe8c76a1fb0fb477c8459833e13ec27a845b214a116279bcf3717a60fe463b50b987da067c04d508798f631ac1f78c888a7f14fc84583ed210e3be463550afa1163102778c19f09f613d48538ef108bd421e29f83ed1df212ee3708c69189a12ec6394c4d8daa31345d88c709f03177432886068a7f421c1fd83ff07da067c7c08bd28377060433c82fd0a7e3dd40dd5087833e422c8438bd907da3e02845c1830af62fe2843c3fd1911315637085ad2245300662a8c4d18b6300432b91489f3700c47d942458dc61b841da82449e8b1954622419f833e07b40f58c368e2b16bc364419f833e07e438a8c1e99b71b8425d4cc78dc2336a38ad0fd033e07e438a8bc6897716b425d86c88e2b1c546638f4507f201647cd4fe9a046422c8434fc78aca0ffc7f44f458e2a067c0fc818317623f1c1d985871e89422e2b18c48a10f30f420090870b7d3f1e0cf8bb1198e1dac3fc87711f1a1db476e871503f2076c7a98fc708023f4e1ff8c649f8f30e42c885bf00b200c4857808d090230f27a2c6e309f613d461d8c491e62370636a8c4a998f076c0cf81f90e2a164402c81b905ea1b845d88c490daa312c61f86cb2172331c61d4bb18dc21b7c5d84c5da046016461d8cc718ba3122663c5630daa312c2d38c450fb630f262ec5870dc21b7c358c2e10d612ec61708bb08e2b067c10081f918811996332871498b31b8436486cb09520bd4606cdc11d952fe637186e1076a3f4a3fac047048e3d5a3d4c58505291b4e1da8f308b3714dc36843db805600b45f142958dc21b7c354419f852a43f45e48c21033e313481183db189e168c2d4821518aa31643d490230b5231642d18c550da6408c2d18c55221a1fd21edc59b07b631522cdd0fd1792308402c85b307f208542cd8fc70feb42842cecc570ce21c520cfcc2121fa067c62783db042a31542b290fd17920fcc2ce805903b6331c2cdc64f0e2a315c32b8c5087b707f461b419f8dc61b840c183b5033e31542bd8fd2833f308414a90fd17920f6c62e859b076a076c2d983ff042a067c2d48c590da637243d4c64f0ca21c5462b46d38ff21dac0728bf8833f1b8c37081830aba067c84543db8dc2131c2d686c8852b43f40ed86e106ba0d841938c3703fa2f246108c55181a16443fa8c5d1e8a0a5462687a907b6313c2d686d30976314a3d4c6e11b92193c38a88132306315a1edc59100b21fe43b58f2707b61ec214ad0230b4e31640c183b309ea1b8c27d85871e62313c0fe8c5503b61b8436f87a918b60a540cb8bb08f53158c85b8c50852b1ea41ab86df06c20a5491d4f4587fe0fe46268c4f0b5a408a3fad0fd1792303461b81fd18aa1fd436a8c5b052a053c60047f5986e07f462a8c2103b63034179876b0ff2164487e8bc904921fd462b84011e89422e37086df0daa2ec462d47f5986e07f462a8c2103b63034179876d1dba43f45e48249048e315c5f4908b189a44342b08c21181a0bcc3b587f90d6a16443fa85bf2266460e3288c58a11700ac2b0908aa2a7110479447158dc61b7c38a51338b52408c632471584921c52891c4bb0da51fd66108c0d189e1fd462e5121a2420fd41fd8c60a243) (ReplayFast.packedGroup 6 0x162c349405b806a00e46308031013a116429f819f030615ec02d8c7d0ad610ec79487a5100a019411581a318fe02643278f2e8347194c7f640658072318404e805b18fa10ec01a80310a7e15ac79487a10af60eac0cf86e30dc2060c0329031002615740d18c8105c2313a04cc6e30dc2167c2ae8667125d016e22c90b4806b00e404c908b1876026401c908b17a2016c1158c610af6027422c853f033e1b8c27d818303561ed463e8bed0ad610ec01a87a5100a069c32786530bea31fa0d3c6e30dc23fb463f859f0cd224bc2ae40998072067c04c8bd100821a8204cc459034e17dc04c8bdb03562f1a332c3b508b21b8c37081830b0206ac83f855c8ca331b4301c1ab1871026604c87a9076a1b8c27d84f50306325464b85810daa3cc464c409980de01040cf80988bef069c22c825b993606ac62041a7833e069c12d45c19aa6169613f84f28b2b01bc04cc40f0131096e12d83b50dc61b840c18bd917ba16a42ae858506c32f7c36a8be119b62f5a12dc09d0a7e067c2ee865303522f645e685610b1610ec5e3825b177636e43d087a5100a1f043018361177a16545e2827f209916565e683ab03021c5c5e4869117622f7a1b0c6530b29096e31984590fea13ca0d4c19f034f01047df41a38b12167c2d085a518fe320c61285dd0cf2060438b411ba142307a04ec03918ee422c64480610dc21b7c2c286b118a1018664786d51922336c643403988b2068c01c8bef187a0f5427d86c08073116401c81a903460d8464483d5013a069c0308c8b0b1e0eb429f819f04b6046c16f8c5084b7159401a87a70882323c36f8c05093a2b1448f8b9f0bee1a443ec41a7835630f2030c22b0352068c1b08c890aca14fc6458061191a177432881a717de110476c8034834f068c0d34061834601845f781a7848e30f2030c1a306c2322401c83d5033e0d8c27d835706ba02c412d85f1184e07845e98c51008201847c78176813b159429f819f09f6161461e81ab0f6a322c5f78441006a1e9440281a704563e0464685f1184e078404e41a7833e069c628409d97a60274628436187aa49040d183d50cce1b8c2cf84fb0c9a11bc1428c3c83470f5437184fb06c2068c2cf86670c9a03d423741a38352067c2e0843b087a068c64d90a517e1068e3d883610352170421d843d0cd611641ea84fb0c5e326c5f986c1034517061b081a908b21dbc4038c410c5e326c2b5853f050230ac2e087f50cca2fc2403c76f08b20f5429f819f100e2e3420f80411f321702403c3610ede1ec414084590c5e00e41ea84fb0cae30b40f08bdb18ae018423747b183460d823b7c3610cd631041b0866b03470f5427d846f033e028460f8039033e07840d146c1808e091c7ab846e8ccb1d2401a41a383462f1a317c6e30dbe47122fac59f0c9a0a1423745c187aa13ec2374595887e03e424641ab8dc61b7c2c082490c5d06a62cd8c68834701a480c40618082201a01cc4590a7e067c01c8c650346300c3b781a918d6163c7a981ab17d6429463686570b7e1fe479380611f262fea030c0611fd506ae01c81a918d6067c0d18c030096319422c83d518723f14636843f0cae2a2c3359240835300e422c86e30dbe15ec0d48c6d035618a20d1c03908b21b8c36f81a318da1604314866306c1068e01c8c6508b214fc0cf86e30dc21b7c0c185ef035231ac2c785610cae16fc3fc859511422a0c53d8a810c0210fc5298beb048e19d40d191231e7a31cc2e08c22834714fc0cf86df0b0a068c5318c708b2b00e40d48c6b0b1e14fc63283d5083e16542a085850bea31cc3328c591845199608c8fd5180117d601c81a918d615842c7853f18ca195c2df87f907aa067c27d85c106c2308c2f8c0a108dd16560d4803918d616546268c728b833c9c3b587b10d863b2a2cac039035231ac2b08c650dc61b840c185950aba16bc2d38c23216e31ba2cac1a9007231ac2b0858f0a7e319432b85bf0ff211641d6819f0dc21b7c45a8849114e17d438b86910d5231c20d4c03908b214fc0cf86e30dc21b7c0c1857b0b2a06ac0d48c730b42157445a88a70bf222c22cac3d50dc61b84450855d052b167c92041a98306067c01c857b18ca11641ea81a9087e2fac3da8c3883570f54333924083531ad437186e10dbe13e44538a870aba13242698594807311641d6853f033e1b8c37086df030606ac01c86650ad606a42bd8295087629ec54688a711463ca42ae87a10b12167c2d085c11516194c2f88cad0d6e1c5a14ac1a90af619940d584590a7e067c0c182950dc61b8436f8c8f1ef612746058a93115617e42ae85c1152106a633281ab0072116429f819f0dbe06a42c286c10b1e2794647849d15262a142fc8dcc93cb3ecc7678bbe8d83322464f843b093a2a120d4c6650ad606ac01c8459075a14fc0cf86e30dc21b7c0c181a913ca322421d8a8d114e228c7948a8b0be215743d086530b121dac64e87171e7a169c6158ca10d821ec24f2c1a90cca11640cf89e50876195c54549e58b1e19942b581ab007211641d6853f033e1b8c37086df030630f43da8a6517de19442208035191a2a3445388a30f4217c42ae87170b4e1adc64841a98cca15ac0d580390a7e1b8436f864f0352163c2df8dcd0ff6127476e8fb313c906a632786650ad606ac01c845907aa14fc0cf86e10306322421d8a7b114e)) (q (ReplayFast.packedGroup 6 0x31ea2d2c5a5209916566208c3d0e1210045e38c3f008607d42ca406d808601b480e4709988230f41fa8c3a8d83144c35946b18b361332350d0170d591a4e2cd86930bae19cc61f46938b36081c61f469180de14ea334c5410d910576090815c8a4f0dec05e852686ab0d7c1aa82e88c5b18b42bf845a8ccb40348ec86f88ca72dbc59283b5174119463408328887b10f43288d41087634f2328c43f0882391221ece631a9210f472645f5872243721aec36d232d096e35c880e8027004c93685f504b60d7443e462f8a4a1c42301c3a9091237b22fbd0290a5d096e2fb8dfd20523c4486a852f12862494244825b127917de2fa88511bfa0d74437444b8a0e435422585f08beb14947bc45f186da46222e9c087020917062908e7285b3148416c459d90520b12294d0610a5116261bb81d08b0f42ac86a456586c615922c0c3f5080233aa2b5c50b0922048c6ed411b87221aca009c0130a6e046a25dc51d097515960018256891b0484379448386ee382a22cc4372021104e4e4847d09050ede1fc8cec8767074409081b2833f14a43de87e6804b04f478940218ce21be200dc50d2385004e012801b00260084246819f10d224341b491890f2a1d641ae88910766114c49543b3912224341b6848d08b2104c1db83b320d202c42aac15b0eb21e548c4425b8a32096a2a7cd3b1c32128a246c48d033d14fe0aa8f0f0f2e0e8a25dc13102dd1236486894707521e54746837512711166384845906ba224222cc90d075211643ca88e90eb234ec49c448b8c3a43b222cc2c1033d0ed61c883b4882724e4091819e87b70e1c0b743bf8d321f2a1dac36923790d7636f851d1d5d0c5e75a815e85c30dbc8cb42df8722433216cc47f0a59040609a814f02ee0374080425b876e0ecc829411b84b6046c333909a84b7426c1da83b708de15542a780f50c99046e1da83b30836096c47d817904b60ed41db846f11020db40b890d911aa046c1c78f908237046c12dc01307da006c04a825a852b4004250425b876a0ecc12d8cef19ee0fbc67d425b876a0ecc12d83f707fa390212dc3b5076639141f98e54848f0ffc67a41f785660df473a41ab8ba643920d4c29b2065069e08c8ea0834b1d6c3e384a0833f21a405588e882671a3c08c915a8237074448d409d807a44aa04cd1b701a102368db81f680cb159c2df405b8afa1bc47b4404f80863a5a01cc3ef0e92102201ac5e1217a18a2015c1f1000700ac00188091de230f2016c37b0e8a427a015c039006a000c0cf802d0056013c84590af214e326a027c003033e013a015c19f000600b401a802b009f31f48538c3a8057000c03281830006161c1228c1f0006408c0cf809f013a060c2c382450b66016c027809905c200b401a85890a7e0164015808d1f1a1ff47f4409d833e000c01a8bdb214e2f1a04ccc37006a1672016c00300ca0f54371800307661b842c38bf5178e013c016864f006a14fc621862f086a307c32786df0f7e1494384402d8006408c29f802d0132013c6208c1f0f461ebc3e0848d187e10d420983c081330f5414a8bd8809f00d40cf80fd188642945f2402d978e307c0cf8003013e16cc02d83d518ba30da015c0030b0e067c016802b214a301c7c18c568057000c2c3819f00560f6c7c18be8806b00d404e8bc7007306a4001819f009e1a8201ac03900fe000c8118099013a42bc14a8423006902760328002813300e403f8003204616cc01a83df084500e6001803900cb3bc440440398006408c01c85ab006a101c2098589033e027c29f80650cae158402d85bf0ff23c9c61d87a3183d019600180350826310202dc07f06c60d7416c8c368073000c01a8407248100d677c8003833e00e4001904d00f6170401c908b1882060c01c8003048a16140cf9005189230dc18b8dc08007016c61c809d000614fc01a80392116016c62086571f363b743fd811a80b7000c01c908b006a027429f805b18d600c42b5843b1e521e943e080650dbe122c24685250c9e1c3a032c039211600d404e845901f603f45fe87f517e1016e02d84bb0071016e04e80030cae00e401a853f1f363b743fd90a118422ec461886d51852336c61940038072422c1da8035013a116429f819f0dc61b840c1800300b631b464d8031087a2fcc0238065194616a42ae8585194a026461681e100b2310c3fa824717fe069407d808d0e5e3b740998c0705be315a04cc05b00720194651819f00f6354c621406580b6310c02d803900ca30b40cf904d0c661692032c05b013a000c636843d17e600e48458c9b006a00c422c853f03c20efc5ff87f51885016e001809d08b2067c85281ab00b610f45f2405b88b2180a001c4590ca200e4845845904b600d4018807f0072422c04e8065084a116429f85651e421e8476e876b0ff6016c001862f0cca193c92c400380b600e401a8099185a164402c81b905ea1aec62a8002813300e40c182450b0a026202dc03908b2016c0d58c571762026666d8ca50daa000a032c039211600d422c853f033e13ec53d805b0356326c0f08c2d209a01ec6a9827f08e1016e01c908b006a060c6208c4303c216041228c1e8073116401c805b18fa06ac61d405b8072318402d8c7b0aca027401a807f083e0eac22c853f033e13ec36f843b1f362e3c48b8a7b0f4207846278c25176217c46408c7f0bba) (ReplayFast.packedGroup 6 0xa3e865890084d3059c19b88aa82cf22ac2a48185030e156c1998389117a237c434839b0fea244c355869b02ce234c1478269030e06240c18c49116a1ff2134c5570a92424a0b3c7f506e2155c2a48185030e06240c1821b1bbe36dc6238c4906ca05ac0b388910ffa35d4374862b0cc60b0c4168e1b04d21e32434c8df117a0044011801f01a221e409580b711611ff64488e168713232445583330ffa0e241cd8011030e008c0c48183003e1c4438581790dbe034409583650dee21446b68d19045e35ca428c85110d10e261cd85490022008c2ad801f116e05e438380d102561aac1c48ec31146220462448b782f61fd438647fd91720da41cd88b7071e0e7c3c98e8b030a062482188c702960cc435a896b101e232c27081790ffa21ca46ac7f502f523260c3916e916b05ac1b248b1823e3462455d08d224a004400c8095083237ea1edc51d07b5229e1d18df30db512ee00880230975228e36f88eb10da225c05b811f17c522862a4855b0d5d2246696822f1b6d220634d869911c521f6313838520e918a6314907490eb37c4437c7950c831d6474686408ff31fe41ba4869910e047c47148518242048c43a484990e602ec4414829891e1282403c3691b3624823fec37322791fe641c879d20b9122e14d848a8feb1b7c1c38ec28fbf06f477f47d98d76269a3e0cd971aee053c670428185260a0414645298a5204123dfc0ab13791ed603086930b3e106a3d8c29311920c6200ac0150016034a3d3c3dd0d591d263ac81d28e6f26a459d817916b21d245ae8737169e11fc1c8817916b22cec1b78ded07491cde0bc8b590e922d742828b3b0e6e146c1c8876f0f4b17bc80d47498f4a1e6c3ee8b3b02f22d64297847f0e922d3a39bc7a70f6226a40b2817916b22cec47b873708fe2d3c89880cb018a2ab40f5836b16ae147c92b47b1935205940bc8b5916764364571838f0f4e1cdc23f8b4f22622ab43d7d0dd0f531e6c3ee90d48f4f2cec0bc85f716b11e961d48b3a8f47418408247a1892e050c2664013803a005c009477f8722375c74185f08edf0dbc72f47498a3a1b7c47b8b5308560ea43cd87dd0cfe14bc28f848509fa2d5c5a3849707ba116c1b086ac8e8b147431380cf20351cde2808b528e5f0f74265431786da0c5c2f847278e4e041a38bc3910e130da4289913c8df70db47c881d08a9f1434092854e8d6336ac7be4697a252391a2aac11f0aa91a4e2f085a900c119fe280852a8c5b144c359862d0059116e1e380cb08b51906862909f0c5b02c42f790e28c1b0dbc2b78e9f05c1182e024900d07a6177e2c186f88027004c6d445a5802638b2129c01304a5166e009926a8b0f004c4b4455d80264532187c013061d11260098448897f004c6a74409802643c21d0c0131a210d8600991448633004c74e42fb802644d2179c0131fc50a060099090848b004c30641f1802619020f5c01320f507860099072836b004c3054071802641c2032c0131e910186009855c804f004c0134059871e1dfc8b8403b83d607c2017c5050b0d00067db8000800f010c1e6400198a6000c14080010ace158425f8c1121d2305a000c00100760184140806500b206d417a800300e2001c3fd87f90eca3c9c0f0802f183907860018cc70d9a12a47658c13005f00bc39b40078b221b7c00385be83733cb41d0407180760a0400080650d760162032c00303c2078c607405980020a04030803b048a000c36f8071183230bc2c8805903721dac38587f90c9e0192038c0010502018400186df0b160bcc02c81b900e21dac60880d90ff21954850870b0ce2305a179c03b036b166c61440718b1606e43b587f90dbe0194003c64f0e15000600983610502018401d824500062f1c5e98bc517ba2f0c5dc81810b2219542b381df00ca42dc3fd87f917a23b743b2876b0b2a2ef403a85a50162028c17980070002018c0ca87df17820dc411585f317c20bec0da826506320984153814b0ce20fac5ed8551081201c40248bcc86332cc437d863907421fc43c9867f0f190bee1b8800703020bec15790b90bbe177418c42f380062f0c0ef859100ca1fe43b581b905ea331c5f082f302e22f022d2c00317861b8c27d84f50dbe2eec01981930fbe2f6c11586710c5a18aa1b0c28100c200ec12283611f82000c60f8c3d182231145fb8f450ace077c2cac26b00be3ce21b0cfc100d2000c60f8c3d182216447a281df00ca02543fd8043007a3b7461c8db917c90a06349828080c31a4c03082818b36324a030c69300c20a0461f40618b4a3f04030859506c210041fd8bcc86c33f4c5e940619e6e0d8420080608b4b30f438483fb19b630e462585950daa3122140cfc10501165637086df24bd0d3e1a78794848b091436f866b0e1512fe00185670ac6306a140cbd70802321a01dc03b048a19ac14042458b3630fa01dc693007609148448c4080771a4c01d82458b4a4902036d2450f2900ee9208003182205fc6228c410b16159c61e806d030a1b7c12284bf03b607d40328bc70ff61d9401d802f032a30e42c1857f1892310c33a85dd1732247434b403b8006304403287fb0eca159c36f803b207210ec62181950afa40fc62444bf80f6305427c8fd1097e1ac2036c06d0b2a16946208c3d07f630e22d2c1ef0b491656890908680db16540f785a500da3cdc6448bd907ee))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18e44008fec83130e0c6f8879b0fba1e5474681890306143c883876f0d1e17bc426816505e20b6444888e48f4b18ac436888b1bfa2192396c011003e1cb4449888710b622f44698909206e05e447e887901a214543d290be912718ac489472d910e18ac445872d10ca236c0558efd11ca1e54746889186ea24d2445c17903551cb639681791289221e29288809107152480d845d1016146c79982f70dd12206315870c90c31a6c3e548578bf2143c1c8876e909b061c0c1838304b918ae01c885710b60ea43c98e8b10b20e2c315884d0df6218242cc39b058a216242bc0390fea2134440838110b6215c1d487950eb234ec43048818dbe3b0a43bc39d0975066e0cd8cc281e7401407948738a321be2438c6b9243a375a190c32106360d92434c6f11f39215615c902e90a30a6c7604849870e2d42416c00f001605320c9c43f0ada064c88f8f40900f14848d347df861e436239bcd79029e338a22dc52315bd00ee28d845a8007000c01d415d8a1a0572293c5110a4d096e290825a8037049400d45618ac23e02123c3fb048d004e007801285e70d6c17945658e6e288a1abc3570ac91f063098ff88e930e346ff413ba22e04ea148d1190521094e20482528dd70da46ae468d86d2420a13fc27f203d19be001904886030e4c180455181e2485a179c36305e514c615d868c82db0e140b644bb8dbe479a245c0b921810d3e05880cf218221e217ec5510a921742169c2af059105b630e907482d70e1412e40d5870a122a01cc6df00720e14761839d073605cc0ba838b05a605ac01c8385030a00440c380190306187412e9075053e19ac339816d01aa0594049833b198a229423f87c082db3fd42a3416b8fbe242405588e506d2236c479839f0f260abc0b3c6bb223503561c281870306189c067825c807300e4008801f01a2035416982fd02ce186c0b68f9f02d61fd40b2855b07360cec416866485fb004400f803901aa03440b587f502da19ac0ba861b1f3e1f7c2a4855b08e63ccc33282f781ce02aa01cc03905a71f7c38840399efe0b4c01c8807030a060c29887f5070e0f6c1ce82a70ce6084c01082e3097500861c3851d00410b4e3ef817b100e0a841ce87f48073201c3ef818500220064011807f203a19bc01c82d30156232c472812b01761fd41c58909073605cc1ce8d1d1a462f9c86e88f311b60bdc1a742d38a0611fc17e81070e861f9c16942fd88fe140c05d908f117900e6337811900fe230401c86eb0fea0e2c47e836b0a7d00e646087df124e00e40088019100e407403f82fd0e92041c3a187e70a5d0bf63ef8185053a05ec47e88d70fea0dac1cd838f02e623bc68e8d2321ba0bf417b911b0f2519be1ed85318fbe05ea04bc37308a500e60088019100e407403f87df1ffe20b41ed86eb007221c445688a51136141c1b9847f0a6100e60088019203a0614008801903060aac6918d1f03be34dc3378097207a34e46998d31007234ba403c0110032059c0498806905b06240c19006900f1f7c0bd87f502ea08723fec4d321d51ac61ee86b08fbf05e43ef46eb8dd621223fcc38122091f7e29b87070dbe004401187fd0fbe1fe47618367070a0e0437b812b100e224c6a18872900f114c3ac87950752243c45e88df090217f408f8d808ff3155c2a8855b07160e741cd817502e6193436584710472201c05c91550ff223b435d8d50900f21e4821888a8ffb1b7c2ab85510022061c0c4801f01a2034c1c2887d06ca1fa40ba8ff48fbf1c1c36f8807110623f41c887df1d860e043fe47df873a0e6c3ef48078e0e1b7c2ab8551030e062487186f706ca0e740ba864d1fe91ff64708391100d15561b685548ff3243c31b88d28fbf0db41d287930f2a3a2c3ac917511ae24b47d688ee8e9311fc244892c8e5b06ac4a246e98e5a1ba41b841ab86e21cb41c8836d074629fc3ca868f0eb23a8408c86e90c1a437c31681aa8e5b0dc41c886fb127d06ae49081ab118514c6375853102c11bae05b80b911811ba6440885122b518360c481831fe50e2619987de82670bac09982e886e30e441c442a586de4424375428f9daa36f2116c7f9068e1cb2096c16710b604b442685f10f2a1d24430412d82ce216c455812d066621641c6885506d60e7c3c98e8b058a18aa096c8a102ce0044011801f06e21834315812d051e03444268857023e04ac1c8815710aa060c1cf8d191ada35d43c9822d054904b60b3860d0c560dc4455833310b20e3400880230312060c096886105e2491c1c0886c8c5705e4432460d82ce22ac306833310b2432c430460d91560cdc306852507362352306c37102ce37f44364389910e491c44b437182ce216a147c36906d622e2134c21b0c6e09ba0b3c8ab04d20a3c0b383890022008c1b8415b816e056a1c4c17b02ca02ac0c383a90f2e1e6c78787dd02320554297807f01fa08745f28175059d059e1c486df04d20e04761838b051e059c30688bb11e243743ca879b0eb21f740e9887702f23c44055460d871209a41c0818903060bc4347828f0d7620821c4c28f04d2059c2a4855b0312060c35482f106fe0e2445d88d10c1a230a1c4d1290712436c43b860d112d0e2644390fb127d0b0e20e820b08350a3e0b388ed051e2424008802305860dc60bc812c858723b41478909117a004400f890102f2034443c80b711e9) (ReplayFast.packedGroup 6 0xec41d78f1d069640420cfc3ab075e140c23f819e89af437446241d783ae0efc396890a895f0e1c28e860b07b6013485d83d30afe2122207c3690fed075e29184a9077e0eac1d685010dd6075c6338c5f09ae103c2578bca83af1bac280852309520efc1d6874109ae31e40eb84af17a91d0637585010a460eb420a84af8a560eac1d883ad0fc21f8c3e687c5095e053c25044158e8231e420a8bce8e83101c2058bd483af01bc0eb8f328dd7140429183b1075e40420cfc19f08851ba61df80ab10cd164e3f187c50b25192e091864a8a4f1a64293459387560ec42c943bf8a6e0efa33cc53b1ffa0f6a2f1c3e701290efe2f183bf12221c1c33c43bf8bc60efc47c885d090e178c42e83bf109a23e2252c7c90949192e34f84a48c6b048c3fa45e382f2178c1df864a8bc714dc2f181790fbd178e0bc87410e0e1bac2f187a50dd218d23a0c3ab075a1edc2dc84870f69192e3a0891889ab10ac28a90d901ea3fd4356864b09aa130c429c00109f921361d583ad1c8a395478388068f6f1edc44a484b879a0f2c00581d68feb022429f47df8fbe213a3dbc7f512751d063fa887e880702241d583ad020e100c3db87408dd71c1c3754807811233ea3a9c3a90ea6478a3fbc1230a7d1ed67308e551e6a3912375c8990fea25022cdc13d0dd50efe1df87b50fee212c403859b075a05e442788850e0e225424090430c563952425c1791131201e3fb859b02f20e441d490430f2618ac4468e8b0d5a202c0b886331f6a1ff2400c207040a1092396c3910e591fde2cd87f510c61ed41df859b0fea0eac1d689410dbe145c1c8872d12664554491842b07ba1e9c27e8e4102e205d424b83c703051ed62cd84d30f6a0e4439687f51265153e34f854e8feb0eac1d887be8fbf0eac1d888630f7f143409081a503a51ed62cd839109a61cb40bc888c8e5b0ec41d685230d7223346eb43bf877e1cb21e4c3dd099646048cd8495092e199c9108185079205f21dfc59b07221ed43df83bf0c6b046c2f880b90c691efe2cd92470f491ed6289850b0f4b05e4444472d8e5a05e4427472d8b36218c0e987611072431a374c5130a1a2502369c7cf095d166e2cd885c8d2738640e8459b8b3619e648a81790cf221ea2cdc6930da61d6c3e3890307560ec4286859a8da7240c369848d11fd1b4e28b90db117e0574355c62721fd1a4e0bc887a8cf32034481463590de248a315c3dd111918a62fc909e8bc70eac1d886990a16383c863459b824212822c9c6990a16127a253cf8f0305129625284e3094d161e0b681768ae302ac4ee456985660ccc1eb81c3003d06e61c8821b06d606e22aec21f06a60ae412b8851008e007a2add13717510b6628782d88aaf138c27085498d7212b22a3c60f0045105e03a883c83d3145c37c41bb8086105c6c7408d808a023205fc299017d01762dd80871b4a19740a9810503d2079c36e86db0bba18d402e8571037512fe28182d8889320b47c544098f7e2c7a1d0c21f052d0dc61ac8ec486c30d8408f812314690d86508812116390d3e0fd9018863315f42f18022802300443ef430f80221a4a17ec0110f69094e0088bf8848b004412941f18022166a0f5c0110b0d0786008911483bb00442ae41b580221b4a0d5c011061d06260088448830f004425f4185802210220c1c011074105f6008836082db004418c412d80220912095c01103e1024e00881ea80e300440f04061802206d201cc01100e1009e00887f680470044030401f8022009a00cc0110bc2169c88a4011803e076c0c1818502fa004400c809308420bf444087070022006400f81db01263ee400f817d030a060c0ee401f8046007c0bd4023803e1c340be8183030e18ac096838304aa033c00f803902da1fd4432885f10d611f429787e11d16216200fc17902fa060c0c3862b025a007c1c2825510fa151a00fc5490ab6007c355888b1226237c1a7817902fa004401183710256047c6ba401f831205f4315812d0022061c0c1801f1d123acc30f817901a506260be862b025a06ac0c4817d0aae15241c180cf0c5106260c4862a835705f4315812d030e060c7598255070615a20c4c1ab03110d3e34d88de8313216c01c88790312243c42d8039122621e40be81870306164c57f8eb31d1223f42f7834e83130624489462b8c56227c44588ad1bfa22ca315c03910a5183605e915921c90dc61b8887882fb05f43068647030a061c1ce91ea8c1b18ac3854569835615a22c9c1ab10f222f4487885b1d52244a0bec62b02fa1c2a2b4c91311be356443c41899ab2237a0bec62b0e5a0a7c0c3818302fa216c489889f0ad20e0c0c488fd0a1e05e4484847f05b2021c3f387432102041a2b4c62b122615a443c837b0a26216c0c3818311fa151c22980b90ec2430441c85ef04ba0df476688de8ad30a7c30f8879113e18ac489885b24a2242487180b1010e474c06e866b1fe905f6315872d07221e940be888b128a14842b4837106da455428383a512621e4c3ca861f1d161d6438191670c6602c44414569911625140c4893104a3140c81482d882fb18ac4458df10f2a3a343ac862b0e5a05f41b88ea10e3e0464347860d0dd105f6396839102fa0626067861f109905f66f887951d1a1e4c745836f0f4a1cb4327822b02fa062446b8927109614144b58251100e1dbc2c986790ad2)) (q (ReplayFast.packedGroup 6 0x13643918f0f0246469436e815516c616cc093c07f0849041600487110c3a21241c286df0642039c09386a50d4e0bdc04d824515ae04123dec0c9003d1ede1b6836914291ec609181508e431a1c110c1130935079e31186110045070e04385bb03ce4592093c333032e0acc8828355038647241108127003d0b2634f8123059118e635d8b368bff470442045fb813a38322c9c80308e509461bc8592833f067c05d80b913f9067e56380b7148100260cf8b81001205e4527839106da0e943ca875903a62eba0cfc009033e1c842ff8251064218e40bc83a90f261e54745875921f645b41c88a4d0bf648648b4463982f221d44fe419f84a21c84004832102f2067c31c47218642002412885ff0e421ec40bc821f01ea436405f813510ea27a404383a9225e1e5a3d8c7b1001217fc39085150856135407a90d90d5a47f408984fd0dc2062431283c51f3d1ec62ff91690e411eae3708f008e83455450f47218bfe087c390829b1dc51c860048251064205e439083911be2455428247219482215c526460d89c213ba2ffc0090bfe0944306817910ea2832306c2510bfe0024306886f1df91836004817904a20e3c9238a46833f18343ac87951be101760cf805c8e37067c7f34713833e1f5a33ec19f0fe118ee0cf871a8bff00242ff82508c73290440a89fc8bff17fc190860315fa0e3c9238b9a8c070e448aa45ff8c06143c2ff87cb02f21a64523460382f229022ffc38f02f22832282c7950eb2074c5cd4493a1c639ac7764451873a187c1be821f053643bc0d482cd06ae0334095915f0f61111e2f7837588563e7c27e83bb10510d8e044920a84a30944516880d16e90b661dd849e84a305e4004c00906422ed45be80ab165608b45d5400984a237f400440df873605dc22881ab09f60d8c8fb40098642094428280090e1e45b48d68b6d156a11fc78c8601017620d441b87bd0fba111a05ac3931d3500263898aeb04a205ec19085050a420e5c0048379206e2db428d80df090a2d8c16c8b130e4202d216cc51b05b217bc01742d98a0a3e7c1e2889d0c6603864058f3301cd037e282852d1e2a1f8c3f386331d1a1d0c7fa86ed01ba17bc87f810280132ad49268b6d05b21f8c7468009162602d61ba8b748013067c1cb8521156a49345b682d90fc23a2c380850508fe3c5431d86390fce1d0c3f18e8d0f8a241417b8105020e037c07080b516ea1a6479585ff0882127c33e849300110bde03f82f6856b0a6c10f8383073a43bc16691ff02560a4c3d8812722be0ad427c8ccc84a30c840bd8b8104a2180c5db445183562e0c21991f684a32e04128845115a909469268251174911461c8852121ba1e6c3ee84508e5b457c753814c8c1b43ec8fa8ac683cf079c1358eba88a319fc5d74403825a15721d8c6010c190ebe0918eb886430c8429089d502f2256c4d883910df62732099c37d032e0acc0994321875e27541d889b107220db420189d709de2634190897f21ba48b43c989c501ea3a2c7818ff4864311444d8836d0806275c277898d073a087c1c286df0be21e4c8d38e8b0c66203c35d80f521b22694190829689df0e447428e72880711441d7840288a30ebc4ea83b108a2276218dc39d1dc1044618d811109dd0ebe4d883af075118ae72b814d0276042c1ed43af8f361f741d745938ade3b5433f44ef80ee053226bc61d021214647bf842b221e3c7c2c180cd030a091480183df1015114640689cc88071c1c4ea42e585ca3a0c8cb43bf87d6005c24d43b182f2256a1d7c67f13990eb62c183ca833f0efc290819f0a0e0ec41d7815720210eae11281aa86970abc52e4345871e455201dc42b0f4e13f401d849702f90b4e0498176852b3ac41694239847211c2065c3870806417c3fb83da818b0314065801e83af15dc2ba8848833f0efc0cf81d70a0a14842c9852a83af37f4481419f83ae067c1df852107620ebc499850120220d2c1a28f1d120d067e1df819f122a0e44290894107620ebc280867f20221fb41a287ee833f0efc290862b033e04641d583ad052a218c3a287aa880701348228e6b10910eb608c8521075a0a5449143ad8a06148427743ab833e04641df8521052a240a0cfc62b077e14841ed80b1109a0eac488819f11fe2174244840320c61edc47c43ab8c560efc396913107220f6c28e86df0a420eac1d883af0e8214ac80887e30fda1f143ce83ad10921a3c24f84d6875b0eac1d6845708a2319c1888c5e8e5b0efc290872d09dd213631583bf109a148427787418a021d02426c3db01620e1c290819f11fe471c347884d0a02240a426c3ab076214ac3f187c5093e240a0cfc19f10b91d06431874122621eae462836b072214841d287930f363a2c3ee87030a5e18cc24291ef12310a561d583b10a020a5433f46e987ce1eaa227c44f0c150efe1df890b07221ba447383bf126e048c1d584a48fef403442447f5a0821342252c3690d3e12941d147df8c9e1c423e4c68f10411ede06e87a68f6b125c0a181271de518ae1df888f0f6a213c1df888f0a42075c1d583b1075a0ebc808852b06961f9c44e87b90c6648d443f862b101631d423f88848f6b140444447a5a3be107a3a0c3bf0e5a24dc28489288e5b140428189228dd7140480a852a89df0ec41d7852b0dd61f841a284ee83af075c3968902851f14141478ecc8dd7) (ReplayFast.packedGroup 6 0xe3c0a4817305ae1c3201ac64d006a08c225dc391072e22ba057c1490126019405742d787b604a40d8806505ae12ea1c7c0c3071d160e0be84972082132a282c39d0b0d016e292805b09cf1d1424fd24d0e1d111e0a48171012609960328e9880b7148402d84ff09ce14042818f85247e2c8c1c8836920ba469c3c986331d1625ac2238135029605cc0b88b4b055e1a343c681af0432099414b8afa888f1ad436f86bb0bee2d2c24290d1171204c43fa438f8192024a1c5c48522390d8e10f829906c50ae601f83da8463088c12e405b80b649b2098c4f723b5016e1ba85250362035402d82b921a2357c1c5823102610e2e005838a85730cf40d8906b01aa147436f817502e203c40ea838b02fa125c82084d11abe0ae4193438b836241ac0ea833d095e03241ed8fff00961c4437882590ce6331452c843d14dd016e29281b100b643446af838b0463125c0a182310f410e2e29281b100b643446af838f026304c424f83db0c66030c44e838b05a5016e0d8851d0dbe05c4223849709fa410423484d10996016c26f87110b9a0a7c33a44d789a21ad416f449f82620f6c061801f01261ba2223c17d071f1c440ccc61d053e03240cc825886eb1ea41d44363870646a206ac21f073a06c406a84bb0d0a050c86c42ff81861ef206ac383043e0e643d587110c3a035442485850d5d0b1630e885084633e5c26841b190222122086c1b105fd040e35d8f510589038e240883a80bb007408680e280130024081870700b906367488f9e80bb040c02e818d02f229345d68221a252074a08bc60d1c8d01760c683210012040c02e8117072208c421585170dbe13f4247822122d2436407a839d0c6604d408986ad0752126c8fe87930f2a1e5c3438e8b0eb21f14787870309c20d8c7238a47075e054c50a8087071227a2110c321031a045c004810300ba08c421585170dbe13f41c883a90f261e54745877d0eb20d8c1b582210df6391c3068b028443283410d8fad1bc2287c06e839b1fea05dc7d4822086c727f437d8acc846310ac28b86df09fa123c0848627219e1a3c7cf80b10776208c86c83a90f261e5474587590f8a08c45238b031f5e046a118c1d3141a3ebc24f41c38d3e1b720c6c05d020600241908117145a06340e18aea831b145c0c68ab506ee436409a8f1316e9070e28b818d156a02dc36f8b7506ee0484286815d0eba1d6c3bd87c7088e3e520c6c6df0c4e433c0588b75024214340ae8e1906e9025e1a38a5c80bb025c190805d17460e4408b823080bb040c04b817900ba29041b68391038501760818097031a05e419081030722455424083a90f321e5c86c80f50e861dd43928f0f0e4614dc09a82610642054c02e8d651c1203dc4f48d410532035a0c6c09702060c840c68ba3160e0e3c0bc8231a2aa29320c6c097031a045c520836d15fa0e3c0e1c5050749063619080970012040c08b839122aa283431b84810a2e0ea43c987991d161dd43928fad0386196c32e874113d217bc2fe85b913fa28dc1c286f90a6e38247148e65066620047d491d8812f06345bf90d90642040c5b68179145a02e42408537012e035c6a04097826a0c845b68103073a05e451682311626025c144c11f051108c61908b6d145a02e400486df1d4e1cb459b86cd002a1aec6a2418d96fe2bac004810316da0c8408b8a2d09062ad41c28511017218dc1cb87d30bde07a43478b75024237740ae411782f2040e08b87110012040c19080ab16fa45b426b8b0515a606345258e8109c21baa0c6c61b0a323e7c21588491e3e476208bc17b02062df4388832101562cac1c88117235a4364569813521ba1e5c78787b11755045e004839117420c840558b2b06d22c1408b8ad30176086c86e87950f321de43a1905704620d8c0c68b97152a17342c1843b1756129609184a48b07041c03f84af24a9045e1908b0500120e4428e8387174202ac59583690c3a1be41d287930f2a1e643cb87810e863c3c2c180b106c62e5c2768b55018603240d580b10a3a0e1c0b280df01ba05f407f82b9022e126403f84d90cca1abc0eb84248b0700241c3851d0c3a1be4347832101562cac1ed811909b242ec16591a503162e5c12c829f0ce6452a082c39d06c9040e2c1862b0e22041408185210dd70e44004861b0a32406c7cf80491ed63fd431986430c7e1c0c0f888470f6e1fba2c1c0090e220414070c61b10920e1c28c901b08563e7c78f8583030a0384332462b8e22002426b81048a0f1f0401142f786d63c72082c103064214842fb847f07521e6c3ee867f1735040e1908521020a2ad408190651459040e00483870e22040c8e3868f0c3614747cf83bb085614849348b75091e1baa081c32116da11fc0828ab5097e1f9c3a1906d14e61c4400481030c8e0a740df80f50c564362081c32108fe041455a84bf0fce1d0c8368a730fc61eec05d85030e222bac1b1810702060e5c5b1807f01ba3c542e6863308e2109c22183bb24a90416290871100120c8430e8105145a141c83e852b16261f8c3f287591e1e2dd4090815d22f202c48c38a72820b00243a287110012187442483850dbe2db4281906f166e041406a821f10a20e6475380470b0a40d43d5812b1d9104161908b6d097e1f943f387430e220024281906f166e11fc30e88490d1e2bac1cb889d0c6604145898b75095e))) (q (q (ReplayFast.packedGroup 6 0x2b9c5b885210b8221143ee867f16d514a623e89b488b3198c424444785e217bc87c4131826249b2128cb73156209445b541318bee04c457385030a4214b43f38743004e2a644c38447007d04c6292803f029643440bd8f850a4a1c4428e80dd0dbe11644d68521072e3c544dc85290c661ad404487f502622d7a22cc51d0dbe14841cb8f15137218cc35a87f5095e125427b848f08da0f9425b8071190a391422c8e6289af02f44bb44d18242047c5884489a0de2cca223c0bb091107ae1cd814b03d50c4e0908b10857f0dac417425d8a4216720fdca9901762b9a0d0c2b91e0900fe0d080270a4a00fc07580f10c5e039c3868f8902f607c60ee83da807f068401f83dd0a4a18bc23988310e1a190c331863f03e1068601f85250da2009c0d0862f0e1a05ec1ee817102ea12bc0d6841f0cda0c4a0d6c51d070e0ae47c4817d07b62074218805c834300fc1ee8525034205ec386871108e636ac331825d09a1068601f83dd0a4a1b4401381430e2211cc23786630c7e10cc15f870c809706b4025804707b500fe317852503f600fc073870d034203c404a82b902f506860bd84df0572068404a42b9807a0ae2189c51d1092075c3b484f708ce111c268403f807e0cdc2928ca684bb3d6442441fb82e20524317852503f6039c3868095204e00f41ed817a83f7149401f862f0e1a05240a186d1004e09740fd86670cda11c42198431057f08a40bd838710921a147d0425d87a23b9c321847283f70cdc12e81fb013622a212ec3371bf108567b0830e83f7083c8048214807f009c29282a7054219c4335831304ba039c3868f8903f601a4102803f1cf6492c23681f1086605ec3b983da807f0f741f28095007e0bbc1aa91390071097601382a70cd6097423684f70626492c26b852502f605c43fa926d1abe008212ec31308ce009c153852502f605d412e8021070e49a40419111057d09762928f9707ba18c42ad899b04b9156e19b855b1c510c4e01382a70cd61494074847306260f940bd81730e1a00847f88f9709990c4e01382a70cd611cc1f2847108620c4c33885250c4a07c43864625804e0a9c3358471086210cc11485250cd6135c0bb817b02861c3401083871951156e292847f090a0e2c579855b1636487c5c441c9843e07222d2c6bb12a113262d184c889eb4384737440380860f4a1afc3dd0b4a45cc6d584f48577356c07d8cd684ab0d7c267406580ca09520e4c1c906ca0aec0e58402815f05dc0a182d3086602ba1f1c3e30b42133a309c423083a18362bc8f2e860f125418345d98a8a17620d0c06f093e12540d0435f892a1b2a111c35f04460cac2f1c6c5004514c624a85308b4b0f744184585883a108c02485cb07a505160a288548aa311cc2378fa708621542298c6c50a6115462d3864c8a33106c28c84228a370f942cf846c8a33010c184450587a23d5426744fb802a14ea27ac5e70c990afe27c82bf06c9135e27d91db0001127e39785e3099512266d390d088eb106c0218422888f16847f843b987ba46021bac5a3099d0d8e28c81f086b3087c43b42ff853e172433a42e387ba0f2404980eb12c90b5e0218db0852305f403e4027804e494203ec07d018e007a13ed0b112b2047c4cb4265884610742bc83d284bb0cdc71a403b8a3600ea122c763216503566a28d0101ee359a02dcf7716321a645884035891211fc5b84027806a009c02d86cf06e901ce9008150806b009c01a8993135e016c4d685030a4249b428e86df0a4a0354837867f019e26743f186b521a2052c3e287f5091e0eba01ac02700b626b4281926d0f6a1b7c29281b10d4a1a9c837899d21a20e6c0a580351fee071c171807305fe0f6a0f5c3331fed071e1598330819f0b7c467898681831894309802280fb099400f405b8e8a149424f40278706016c3da8027019e44c433b8447018205dc1ad8e9903ba071c1f3807c838f189c084827d04b901f6013913100b6033c06085250f6a19dc223817706b63a640ee90d10a0a0e0c0e3819703d6137c04d919900f907ae01380c10f4d071e0bb835b04ba095430f86250c260aa40e3807d011e3f0483c878512c5071e0e381ef1e8e258c24a868109a1030602d80270cee1ed40be40278a4a016c3da838305ae009c0b280c30192007c0be818307ce0d6406081b10d4a1a9c388818508e5068626f90790996204c23a40c1a1a20f9c0d0833b032e03020d0d14f2476125426840c1a1a20f9c17880c100a336ac268403585661b1c2d2402785ae149402d87b5070615441ed816f247e13c41b183b901ba05d40be80eb034207ac7cb84d12496169c01a863f048a0d7c178802700a201fc148847f09a21ad426b88cf15cd0a463d1852e848b0e0c1669151048907ae0d0838302de13c43da84cb099a1cbc1f2829100a2026c2b491ed03d50ee61c1816f21a205dc1ac835b1f9a0ee40f5c38302de13c41ed84cb099a0f9c06081eb03420bc21b1c38302de13d41ed82b50a0a0d8c75381a10b0a43da2a8c2d70a4a016c3da81290a0a183426f818306b61c343da812902fa3f340ee8383036209f4352825504ba18740f382a9011e071c2a8460d80b61ed4094817d05ae016c868817706b63f340ee83e7099e132c23a84951025161e1f185c508350a461c1905f05210ede67e8247076e38fa2c2cf9d24cd0b5e02d85250f6a) (ReplayFast.packedGroup 6 0x38431743ab840e0cf21c9c75f19f50e2e0a78d808217042c79f436383e2099c275435f824214348e842d98a4612446eb823b107e109c3e282d9221d07c629181f086af1244256403f823e054401f808486ab46cc35842e98b7621c201fc03f0e990b163c788428037006c39482c485bf18841b1404b870e14747d2804a858f1ae423191ce858b0dcc7ed42a38546386400d42b58922153a147c1670f250a366eb87c31ec9089624082248513142411d425b882e11c211dc4910822375a0dcc2af0371089641d84e10fa507ee269917e838b05c43fe4039838a00e20cdc3850c4615dc37c4139870a188c0cd408585121cd201fc4e30e55009e157838d075204e43c940138c5e009c009803f010a07ec00485010a4a12bc26c8f8504b60e44420884510e23b4c3ee85b30aae14bc1ea83f508362e220fdd23f0109040e19c813d020506a68d88412810b07ec04281a883f714840098027001236f43f08e8b0f9a1ae48e78b6b1d56480457341a9804e00220cfc8411da63aaa01fc7ad007e004c013819f010a29020cfc44b007f1eb401f416183f61d5a01fc013033e05840d486df1b7a1f847458489239e0acc57391ab007d06a60b08dbd0fc21f8c74587591d1a28a45b991cf218a427c57380b10bde06a455890fb135905861128dbd0fc23a2c6eb833f239e1f8c3e287590a3e0e2c0b08a13035628fa0b0c73502c2419456e80b1058a2a82112cdbd0fc61d641128735161d0896522828f1425067e01380131482148429587e30eb22e6c190835f033e05720fdc7cd1d5507c609e86c31d55030e14d839b0706087c06140c986664792006c00d001603240f840b5827a1afc05a41c992b243944be410d872604320dfc23b06a906ae34f8eac82731e1c056410185660ccc0cb82e924223632059c3ab2209004e0098503004e02cc23f80090d723a52067c0f5073a3b92059c0130a06009c19080858d720b7a009c62f056a009c29080090a064944067847f097e1f843f38e8b0e860ce4042926d0dbe004c1ce80b30d72102c37e906d0c6629a414e81bf01ea436483b813b03e102ce1bf84bf0fce1d0c3f087cd08fe4414112810120da04e40598a7082730acc19983d703563d8a080cab301671ae49008eaa80270ad492880cf010a12fc3f387430fc61f143f087cd1d1611fc01380090a42140c23b839b056602cc05d906d02722ba452b86b91d56124419983d7026a04040c190e70d1e004a09cc4bf0fc23a2c8e740b3a39e2a62042c0270012033c25f87e11d160ce43f3874308fe494415a926d039202145848a9f20da483c5304085897e1f943918f0f0fc61eec3f08e8b08fe193c28186b90f3e1b6436d868f0d3a1a5434f858b1092185402580d902fe0b1c8bc91a502aa05442df8085010204e43fd8edd0eca19f431d8fc71e4a10a40598442839312fc3f287230fc61de43f08e8b0d72473c6eb81fb15320d2419f86d90d1e461442440cf804e002429085030a561f843e689af0d723aac90080ce81df25dc87289528187030c3d58619025a04ac8dd40c38536087c1cd838310a20d5c06181c906ca0a34077855c856b0ad425f87e50e46494401380090a4a10d493644778d7212ec866443583621a3c8ab42b5a4a2140c01380090a42149438886b90a4a14ac06787e30fca0ad4746872313263b344db86d90d1e06c2173d179216508ce21f8cb282071b0c258402f9e322582013c23308ee10d4013802f21b204d4173834106d6040c55442e7a4b6462428087931d160b9a23ecde9052d11de119802f231e3e14244403f94522ac45b58521007d104e04381528717255c39a8994871303d41c5425d8bfa0e22119c02f004e097423b847d08fe08cc209898301ea14841b591730c66469a119c23308ef17dc12ec62f04ba08ce23f8503005e463c786823284bb140c0138435005e102c12e85030a4214b43f28f0f00e6140c290852d0fce1d0c05d87e51e1e0e7408091e31e1a3b4212ec25d133910d68c7802e88170974552438986d648b41a4838887330a7432286d68397072c038438b8c8e23621c4d0e5017a468a11ac2351cf6444201fc67f1dae162201ac14b028a060a017c03f005e00d491f90d50fda1e746fe8b01057e009c5654103872a040a01ac435006908567d4821485ff186417f42c5870a0b121afc02700110bf62058f0685ef01a439840bf843e02fa128c3990711059e1c98166835b178417e4131870a187437c403f826200bc01a803f0722009c29081ad090a25ec36782f6835b2e2455e850105ed039e51986fb171100fe3179251095e0e1c28e80e7004e0f7436f803f073643440d68acf083e17342e386670cda0cf466c8e7b0df21944011420da2e60d7c2d386b0806b04c423f802f006a140c0138391246e139201ac503026211fc23b802f041a009c01a8978841b00bc1c8802707ba1b7c281813108fe00bc290889d20de3c74319836706d60da48b98e7b12ea48144b940e7804e1b7c01f80e7073606b4868403587221eba017c0350262009c290825108fe26dc4bb83790c0200ba01ac20d135a14840138ab120ca28a4098838b006a1b7c292803f0736052c86883c9035a3e1486a8b6b095e039c3f28a59161e1c8c2d981c2841b04c423b847f0a06261c4d5839720de0f7444e80cf133a18cc35a814b041900d609880350a52)) (q (ReplayFast.packedGroup 6 0x160c0cc82b922221eac029836503ae0ab41c980130ca21a741d48eb1059100ee0bd80bb0da200ea05dc42b02f61c44386861b0196443a02bc0b90176049a018c7df0db20e44006864506d21a548b581230d3e12943ca87970a7e1e04787872300620b2c0a881c31ad615cc02b858d03c503861ce80ed05a5003600690d902f6463c21a8135029202ac36c86e90dae0e44070812901620e3c31c836b02821b841d185fd0f261e543c38779046e0d34394830282830034055817b0db210d436b918f072243640a480e102520e3c31c806d0bc21a54257836b1e1a1674570872909be0ef44538e51098e419a036c36b00da0e8a094c0ab0dae0dfc0b783db09fe14041b783a30f2a3a343768f190bde17e4428863881c3059407681dc801b00340bd404789c209ca006c00d01561b641c881190f6a04a40be869521a2491c37487290bc2011c3e481b0808f1b64371863907520dac10d87930f2a229c139853f04de1f1427084e90c6612848b983ff0b3900360a090d102f60acc0a2803501ba03ac1bf80ab0ad21a5436c86e3072217b492383a90bc21e4c3cb86df07b600343be8723220a02c4023863904320bc4070826d0d1e077c36e41419f8602ac36c86e30dd21ca40a082ad031617840b387931cf9059e1568e8b0f0e059c7d68d0f06d61b842f691610c71062e170836f051d050634a87290dd21b641c886e30df648cc30085e10a3a0ea441087930f2a1a3c74587870ef21be417881b10dfe17bc0c5863906020502310cb6b017228aa2a3c6210a8d1dbe7048e6119f6082415447698156190a0fbc33303ed15ae2b58684888f0df43e5876f0d1e111a3afcd65197610046b4458187ea340a221c40108850bbe17782f105660cea1dbc5170335091e3af83b7048e16023afc3b70ebe0ff41f78cf88ebf33c41fb8e4284630e1430882308ebb39ac1e68e9710e517065b885c10ea605e4521475387221bec5ce426784ce375a3a6c56f0d3220cc3e384e48e8b10240918a4882030df408046e193a21b840bc895f044226d2139c391208d00fe01f84e1010901661a6834100b209ca3a0c0491e2d1cee50d81d316811a8e40c86a28a4f04842934635a086002230cc179024f27d439d8127076a27f2093c61913f61cec4fa916b0f2e1c8c78783690722252c09184a5038646941dd853f0b66049c4fb46198e7618644fa83690722252c26989fb0c6a27da39dc9f5072227c430c87450a6e252c39d8a030dbe1c1c5009043075227f43c987991d161c943a6842b05be371c24a875313de18dc7d686ff23aa27cc35a87408ea703d40c484708e9b252c50089f901ae12047048e2905560a9c10280f5196d1d1629a86188e83052c3fe89f68e7727ec4fa87338722491a0cfc523033e203a133c26709c516ee2dd81cf075111fe199847e88fb08641a6847c84f309e48e5816c8e5b10ac356821508e1063628a818d21c50f3e1e78dc50d591cae28a8f9e8c7f1a6c16345f98dc217842fc86d68bd7148c41d435386a6404a2a5c6df10463742195c6df070244141cd85170566154c2a585e50bd61b246e884fd1046126c19581c7002e0ccc0ea4409962e18fc0bc8a1707221bec594401380261022394c0130fb1194e00986528e2b004c59346fd8026449a375c01316a91ba600989a68dc7004c4c746e18026276a36cc01313651b5e00989c68d9f004c58546c580262d32360c01316891afe0098b388d4f004c5ad469d80262e4234ac013139d1a160098b768cff004c5cb467d80262df233bc013176919760098b848cb7004c5b7465180262d92322c0131331190e0098b148c7f004c596463b80262cba31cc013130118be0098ac88c57004c5334625802629aa311c01314e9186600989fe8c2b004c51c4601802625722ffc013151d17de0098a888bdb004c4b745e1802627722e3c01315d917060098ba68b57004c5c5459d802626f22b8c013163d056e1bb815a838b004c5108707002625445108537143215c400983910aca28841d487930f323a2c39285ab0dfe1ad42ce91d514360714106459da1b203d409a86b10b3916ae3198637140a436407a813522e616763a98a1a8ae3410c50f455d946202e45b9455b8a6a13f205fc0f5017d124e1c886c085e71e440268492852704ac17982928aaf1b8437180228a5f01bc1f5452d88ce0c4227ac4f50d1e1fac8708e7087270e4c2968e6107fa392a296c401237114ae0098b150d3e2dda294ccd11bf203f4693452580262a8a290c0131332489c4ee451fa206008a14ac3690529140e1c88dd68a03004c2b840ab802602aa0e6c013039913c68c88ab084831ae412041a9879e14ea086c1a902190c4e18984eb823e048c51544ad8d8612b2081c52302051396286920689c7148c8274035873600d2111c35b0445078e1ff81e30e650a5614a9196897f03a410a8daa864f1c54193401b855e006a258c2f30bd912b62ff833889131aec36d40e1857e4274070448581ae03b223fc2b31ec511de34c8a2a88c73e9c2d5846c839307244e140ef81de26b2225c37723461cea16fc5410a860b7a221c3f71cb50aee15d8e08886f13c471d425584aa132a21ac39d0f6a19dc0b68ab705a500be872802e88531c548f24411886e1c72205c427228d05860b081d087af1ae431c42d98d1e0b62070c36b2215004e936801324a2) (ReplayFast.packedGroup 6 0x3a2c1c0839103861a3c0f485ef03b218cc31b8a09073a463c86c80f509aa01b409a847d012614dc07940939466289c09380931a5107661c886590dfd070e51383a90f2e1c8c0d08821228616ec35a806d03d6278a0d0ca270722284482e87930f2a3a2c3e281c314760684036918f141239cc27084e9075e28d20e1c61501c21c1c51e41a1944e0e4482e87930f0e0da435d84ed1d6e480450440e1944e1b9475283a90f2a3a342b78a34819b21bc55e406d966201b45a48391248e2d02036c99f0d8201b45538391019a2cfc8aa81791435033636083850a2e189c87180779f3e03343ae406d8bea1e543ac873b02f21b02002c1dd034216648ae8004808f0e440364005834200340ee8599008e06841c9831500ee08d47ee81ed03b63b9c130874b01ea13543af81c3043a038400280290e721d9488c83370582384c0c78db2838713542554047846a1d2c18a80771dce07740d08047098600340bc84d503b20e440e1899f1436455459f41d989aa03d44d5821d01ae0c6c23280010ab5070e18a80771dce13540bc874b03ba03d40e191ad01ae08740fa41c3862a01dc773817909aa0e540e186e1147645543a941c3862a077403b8ee70e9605e426a81d9035e04d40e18243046e28ca0e1c68d072a03d40ab836d0e920ab40fa8001043a455406b8ea31635011e0d08fc9062a01dc11a8ee703b2070c0d781350d6a011c18287890f161d6442087970d6a44341ae83370d9617644d5855305f60e54557870109c2391a122c15906c23a845904047862a08d40e1874b133e0c5435a81dd02e2087459880b106da011c08d41c383861674121c17912a9070e03b823503421d2c18a8ee7035e04d40e18179006a03d43568647146628ec11bc4811c11070e05581c2846b06842d885af08c507d64cf89bb12aa0e5437d41dd862a01dc0fa8243074e06847ea926083871b04328868d0ae106860e181dd074e166460a8425062a415403b81a10dbe0534416833702260e040ea8309105506860e181dd074e166460a84250e160c541e88fd10b320664383857f062a0f447de8fd1205a45b48d690950341077618a81dd004e1b9438641dd83863ef418a8c15074e16642128077035e193c00481dd029a40b4089821d0e1e05ec36f83870a3a113a0eec135095a1ba20e1c599062a077411a842303861b348078e14846b0c540fa8fa283bb166418a83ed041e07d422441c38d722d0a0d0c39d07320a4a03ec16d00f904e68e782368263087c1be8197053204e41408cc281ff0e5c162870481bf07742044031a2da0a82013c711004e00c40bd86d90dd20e3428e804b0e521bbc407868f108e04c43ce90dd0c71012e29182368063009c388803102f6147402581310d1e037c1d480ab0f321e5c19b87430e4609140d0811907b602c407f8087029e070c14f91430c49070e6ab81711b21037e28e81310c3a0e1c35f86bb01be0a6c10f839d0156156419b90d31fe2380a06fc51d02621a3c2e382c70371012e02581c30ed1012e12280df0156149491482348063009c388804b0062091605581cd8c86410c0dc403182f6091408c803101be0ed411a40df801a00240e6859a8063147401880dd01bd091630e88490d1e06840e1c1c30d7d06861c8905d052a1e5c39191570469012e013817b048a1c4433580ab009619cc19b800d039a1b346df8e391c5e159c07d8ce905721c646f5805f03be38f42ca87db07da06847134245801a02ac0e686cd066e380a013c6a70cba140431d8027001a19da11bc00d064108d600686ea81bf003406f867d1ca61afa107d2630886160467b41e38a8a19a20eec69b0d3e2eca0eac5151b8d070e72981b9801a00220ccc29d061903ce01a84c321a2087c18d829901e60a5a0c5c5971fdd05be4aa816793761bec4d5414580ae13c405b8a2882830c4c2758a0e8253254c4d7880d136d032e92389608177102408f87448127015c84c4071879644642ef405d8d762872028c53b1ecd00ee318812f04fa266c6bd4035801a11cc0b88537230100c61c191e8801b00ec0bd800d0e221c3436f83870a3a12bc03883dd1e1a01740288031066e0cf41cd85cd083e0ae4102817d006a2074777843108d249cc888405d81760f740bd851d0dbe05c425c843301260ae43d24031806205ec38880711e1a0f741f6803b0e1a12bc00684a900a203c402e8acf083e19cc2e681d5186a37d46fb852919a237646ca80871ade3d6c6d786230c5630340dc824480bb01440bd87110e1a00ec257807101763c341ee851d070e1b7c00682b9083205f47cc8497103a1fd421884690196357c340839b006a1abc17f805c819714741c386df026200840258235041e0c748da405182f61c4403883dd0e1a0034868805122e6357c22c40bb87ba05ec28e838722fe106c15c85cd05aa3e640a48a9c80e3137c0bd870d0a3a0e1c388800d0176212409880210c12198c6fd83370736463c868814b222246043d583e500e102ee26f817b00761c342578031001a1bc483580bb1c4238cc0658d5f1c6e04a40a48141011219e467141418d761b02094c17b0062436412a81a107a2338c6f280890d81032e0bd851d0dbe00ec01890d10296160c6cc82b919c61cdc04481650b56110469a40bb801a020c26f817b00761c34257851d070e1b7c3888337067a0e6c8c790d10296)))) (q (q (q (ReplayFast.packedGroup 6 0x18ea096c12d0a3d05b60b681d502de202a176c4570cda0452170cd651ac607d46b442d985b2371477d42d98d5a3bdc237425f8b463f920bfc17f0b2e062c2ee876d1eea1c6c12f426b8bba062c2cb826b0c790b560bc804a85a701bc39842c59b660afe29b800d09b10a6e025800d0ca50a5e2da86bd0db50a5656283910c5e0a4e37d8618839f175c0e7808b19c90a3e1b6918a85130a244c8428d822a01340924289931625344c4852712e10a1e17691e1227d0a0e19991408503073c8cf426d8bfa09b2137c1cf0db509b608881cb0cbd077e1bd8379024d027e054826d0836398432781df013e3822136cdef1db638220efce5501523824327826d00ce39842c78261036e1dc43d98242813f076c0ef8e2901b2027c40d82a9050619ba136ce29040a0aa2134c11103963982133c7270751091e1c281e721ed09161f685be84870fb41ec4013880a004a11dc47b002508de2438012846b0ff4009422d87f6004a112c3f90025083e1fb801283eb0fd400941ed87e6004a0f5c3f1002507861f7801283bb100400941d98b6e004a0e7c5bd0025072e2dc801283870cac02541c18aba26da0d8c39104cd062e02f818a8343131439040e781ce37420cfc523051106262ab81e08307004c04d847b100d0226044801282df12640c44167886e117c266842d0bc500ae24c846b0a0d000e77c8407005607b40018dfa828f14cc29640ab838202ac65c8d128273073c8b541258e6e366208ac393084a004a088c4790025039e28b804a819b1ae419040c58c2e01842ab921481870c1c03040ab81f603e4658408b8116004a054c423041e004a039c4af002f1b943278027073601cc00b800b028e060a041c41f048e004a039c42b0c360e1c8e3851d00961b7c039881d1e3e031423086ae80e7012c1c391c7010641ac372864f004e402c1c391c70736147436f882302ee13f478f849b021e04541ed913106ca0cc41438fd8809702ac00d4025877a004a00dc6d907221a5400d92470bc1006e36c839100361a3c03981b8803700940bd801b06fe1b7c882851d0736012c36c82b30362374431c85e50e220dac13992290d6a0024868814b0a6244440e58330812706bc07f406d896a13a425940258dd21b640dc86c3027a067c34a401b82f61b6432280250d2a01b4388822d004e030c371801b22d501b636c864506d20e441d1804b0db20e4401287930f2a3a2c746870300da148431986e3001a436407a835902220dc2039c5230d721bba012c6d90c8a0da41c8802507461e5c7878695024601ca012c0250c7101b60258e72804b1b6437182bf00371e4c745813880270334049801300362da40738b6316c21a648eb401b8026039c5b18b61019a024c054806d00362abc1bb80248037004c0928ae506b21944054806d072a145c0738b630a4603340498b610a1a055c00d8b0d081608ea092c0130ca21c1c5b380e716c602a40368b610c6e0d8a054c6df00262d840738b630922148c06680930a1a26ac328815702420ad458680a9155e1c1c7538b6715ca3a1c0928e73051a2d7c861883f08220892092c1090c4e0b62054c013019a024c5b0865101ce2d8c15a8b0d0dbe0e0488282b302420e6c28689ab0456391c3ab875b0f9a3c3c2719179026a29b40bb83331ec602a4195822881cf004c328853701ce004c36f86510a2e1c1c5b38125070205bc03690d1220a059c00986510a2e033426a8077222217940c6416f81ce004c36f86510a2e1c1c5b38125070203340498b610a1a26ac1ca812103421a3c0f481670c4e2abc1bb8e471e261d5c134813521b22b920b3c0cd0126004c5b0812113562d7c86184811a8202346bf412580262d845868167019a024c09289ab025e35fc2a78481091e371c5af4167802614dc3284117872a0682073c01316d2004c5b080cd101a024a066c1790ca2004e0f5816f02ce039c1c880130a2639fc08b8a9b1dfa0d14066411781ce059c0b783910a2639fc08b8ac322da455455e41678722059c009817903862e52079c6330069039e00980f302ce039c0ec81dd02ce039c59081171732004c28a81790c3e11440498ea515f220bc3ca8759203602c48b3850d1729039e00980f303ea01b41ae816f01ce1e54320801283eb05bc0fa837d056617c43ca87591d1a4314750909f0e3e02c408c85ef0d1e0bc44d080e683eb0dbc0ee816707220e943ca8759048904ce199813283bb004c0ee80f30722059c37d8b9483bb004c1c881790e12024a0b7c39103ba05ba0f5c1dd0125059e009817902ce004c04981170e0e26fc301875282cf024c0098517022e135403b8707137e2bdc56191771725057e0c6901b079e3fd208bc3910026059c28a815f03ba024c1b683a50f2a1d6408b80778c4e0e1403b90ce82bf059c1c8801309aa07740498ea5074a1e4c3ca8e8b0eb2190457c815f1ce5059e00981eb01e60e440b341eb802605e40738092822f004c1b684d503a20db44dd8abf022e2bd20afc4e102be04845ca41dd82f2004a0ecc391138245545c741c38df6024a009c013076a003433f41a18d76450c377881f09c2332a079c1790125039e1c8836d02b20e943ca8759012645d407340e180ae28fc05b8ac48127024c51b9043144d024e0708a3d0c2a024c3838a3a812718540708a3d0342289c1d487990e4a1e543bc87930f0e) (ReplayFast.packedGroup 6 0x38e15f80a9045e044433980e2845f006c15f808919f5036678d83c1057e08cc1c98d4101b2398c117839904b219cc2eb82071c510e6604480bc87270c74107843f1a7d0c060f0806d013608240f54235804a39120f6c021101507860f6823519de078467b423583da083c11a8e408257008c09584b0818f206c40480c706010e3e22e843d0036382407c8d2a82f709640bd438b887a006a1c3c4cf0b4209521c1cab9016e28ba1bfc14501dd0de614c848486eb0c348c4437184863afa1b5c369027a13dc28d4369827a05bc2644361a20e28a219ace671cde08b472742178426085c14e83d0863f38a4710823519c50c2e09e816f06e90c1606b80a51d1107ae7038e0903c23812036c06d1c8a39040fa8e4a80db01b472a81eb1cc101b60f0822d1cb50036036800c86030dac00642f38e560032178c3b700190bbe1b0800c82db05b40064147828e00320afc15f001907560ea800c831b063400642d585e600320fdc1fb00190ae6320800c855f135400641e983d2003214dc7fd00190a5e316800c8527438c006428f89a60032145c707001905e60bc800c84cf14d400642638a2e0032121c515001908a61ee841a8223098c088801a843f3bb400641cf801a14dc054413d8bae075c2e74131822a206c21040e399ae083c70340b588560312042c28b07a2444c054406d82f2134c1ee87a701e203d40b8830103561cac871818d00920a42033c0850d0a1c1c1c286df0dca04c4033839b00da0f74269814b006a06447d48f611eda19340f485e900a501b60988ae9072e2dd435c852300da1a3c377406d82622ba4342870716f226bc1c285170df204242f780e316d5019e574839716f21a1459a8fad0d7621043c58ed30e46073c5ba82c7016a04f414b908510e24654036867b0ac6019c3518242839f0f742698551006a05c47d587fc82631a14042835901ea43641568537026a04c459a8db516ea45cc34486b082631a140bc8a2b21b20d6410f83850dbe463c882830b063e2dd4268812f0d7235f2042c08504522de2042c64f135e1a14000826716d60a3c1ce821f02f203d486c8a2b026a14440428aff16222dec1c082cd220a04c419d809b039e29c2147c68502f22ba40e582370112188408387470c6e205a133c1cb0c9e00044d7823701121a1428a81790856135403b8a2b16f61dbc32084db0e7e44ec82d42298d0a1c1c5bd8001045214540bc861f1f3e438c0ea8a2b1df2012474b91e11ab22c441be910105dd08a64d7868516d608ec11481790c4108a64d780890d0a08a434281070e7e1d64862870716f508a60bc8a2a839b04d409e817707362cd20dcc4910f7d06ae24b84ca805f02f4017801a822304441b441918d8e486a0bdce13087a0d320b7c5d703ae3b1a09dc3950dfd006e00d89ad02f2255c11089c282733ec47fe4123a30e02c4862876110720a7c0cb837d1986432409985390e3e1a3c178811909760a3c4d7410d87221a7c252840f02720eec03f85b3022902f64bb839100360a4c4be40739396258405e89848097159c0c840319c0a38441168e08801b00343884013893a004a006c04b039a05ec08680310d0a196c284800d0062012c2958685024600248df8017003613640aa870d00fe0224039918c80630ed40dc4027845244446e54021860a075c774401782f2012c0108031004e00840bc8379002e0cf431887151c01043600b870c806305e42738020804f00c4155402185aa0dc40bc801b021a021c19e80270042026c26e8ce2804f05e414d4021804205e43868179021a0cf4388801b010e01cc0138df904ce19c470f402782f2043419e871100e6006c0438027073605bc6688cdd0ce210ec673402182f2043419e87110036021c004802707361ae409d807302de47746748acf201600820b7c73d0572129a09dc6430ad61972086c1790c4600241d487950f8a17dc31581ab02f217fa013c17906f2193c013810d0c4618ac2fb8625071a0dfa086c179001a05e41bc800900360cd409d801b070605bc32186bf0b8e0abc08643838c9e009c09a813d21b21afc36786c50dfa0dfe2878860827746b486c80f51f4604ec055416f8c9e009c37286fd02de1e5c787841286f305e4388437182f200321b5c5152049098e11b823b0b81075e1b881d704c615d429b8e6283af172c7db81d70b921c2a0ebc5750af20dc4395857b04c603640eb83b701ae39141b58d4086e31724388436b88820d8e117834c86130e2c18441ed9c8a33ec0f68e5484c7098c2e485cb06c60da62e0823b0dc10d8e2ba85790b921cac3884361846a14dc682434d852a2ac2131c3630b9615e42ba85b306c2044411b801b069a270c34c90c704c620ca1b0c5cb046e0d8400d43638b9608dc00d85cb022208dc2bc8575069a15d42bb83611396145c0cd80e703ae25ec4ca89570bea1e543ac8d3b03910d862bc85750e550d3639589ac86630774198434596d6143451443319b06053c6cf432b861a48a2049c6370126084a18ecd05041e397218dc2351c99058e09081f10faa058a0d5c50903550c4e559874d15690c361b6836b024d0c267318e59097a3672119ccfb04663412183c53500950c1633385d684a33814704823519ad06f6044815281670acc12881bd016632bc0488edf1d1d0c0621591db215a1ff217dc57f080505be82e839f06de)) (q (ReplayFast.packedGroup 6 0x22e00b80a10722022c4a486fb12d9028614581288117005c145839101960e4400b803b057e0a2c37d836d07461e543ac904313a60e64004851309263a84058811922fe000c4048447051100ee00082bf0076026c00b81dd0cce08cc00480a1011633dc14380f88467026c11990d1067609d418f4233813633641198277070e200c18f4277865a1b1c302831e8467026c19d833d07360c1c0e386c70c0a13040f041dd8076026c054904d03ea0774868839b04ce160c26082d70519077604d833b1c6238a40ee8ce283eb026c0548115002e002404580cd01f3006c07180150465033607c81d48077026c00b82bf00760024050808b19ee17cc0668d0a8077026c15f814b06760c7c0b8827503ea130c04d831f0516005c01d81d50de909d6333859284b70afc67d4227851e2a7207cc0f909f239ac19740f9801e002c929409585b203e4704405180a20252112c091011e007a009c3a90f321e5c3dc8f0f0e46022411b81cb02aa004c36e4185a4561622098c3a503a904ae8f084ca823b0c4c55d406186da018205ac567062102662d1824305e610ac33080b504b501160228098821f0eec10f40d98d26139206ac39b08524082051c2bf00d9028606a80a107aa036426d806d23be01a429d80a281b3035400380a081ab02841ea80c78d5a01a480b8043044902861ea80a1018e090c405842b0cc2117c79d82f2818f031c1ea83be818f1d4405040a387aa038c06c40a187aa073a03ec6b904ed01d615f8e2880c30dec5c3402381aa0c2468b80fb1969000e050811d000601d47fa800b07c2008c01583e900f60f9c197402b8afe0c3a011c5452005000e0ed80a1023a200c2158243058a0f7c1e283c70056000c15482ab0046154c0c48f1f057a01f2011c0230182089a001c11d03b6028440182c507be01ec0ea8003021e044c20382751b25000e08e80a103b6200c16283c7080e000c13a829103b604c2015c11d0142076c40182c5080e09d4001802b00c2187c098406183b6028408e8803058a000c13a802b078e10ac12183df078a018478f807b03aa1a1c15e801f018e1082030c061030a19d2015c11d0142076c40182c507be01ec12183c7078a10ac338866b20363fd4051801f03aa1264015812b05410b1600081db0142047413a800303aa3be466282c5065e494c0078e6a858b435c261833b07360b5a13fc3af1c2109d603782dc823b028412181db1dd60b4c1de81db05e602842d18fe08143076c405811d05e63f5c050411d857e1ab40ed903b1016076c05486670c19028635682431dd60bdc041407b8aae0f14000400383b602842d88003209a1ffc86c400383b60284001880303b6000c12182f31dd60afc2ba807b05da42a203dc11d0141000e0ed800304fe028403d824304ea0b743988eea8007028400183a684ff028413f904c84eb09d416240a18d5a0284405427584ea33421dfc2bf03c310740f043bd857e04521dbc2bf19ad0ed66c186571b090ec608a884b01510ebe66b81dd1c110e9e17990a5043d04f62d1813c84af3be412b407980f202a21d2c10f23c23cfc022821e804b0094710439987322562039c073074a015c05b8a44874b01cc02b8aca8337098c0cd82aa8743167c09e8f2f0af207ea1cfca55212a1b22144c9af003602f414489d3076225621ccc9af13a61c5c4cb439389ae254a167c2cf025d0d8e12c8362866b090c80d866310150b6619a8d4082d307843a080a8802b00541f5883d0a8205a408a9223007a0b621b1ce130179032e0658958863b27b492389e68637277c84b4311832a3bd4122430981aa03e407e8cbc834b1244090815d0a1a0692143c42b04b6202a112c53b043d083e6578286837325240dc896c83eb07d41078e2303ba3892107c225041e38aa180c2ab07420aa20a9c44d2231022e045808902a507d66708cdf03ea3392129c43f06c508be1178301041e0afc731422f845e094c72c4301845e33fc129c2bf063908be12982bf045d094e180825306120a4c17980490622363c736431185e610ac1218311065d094e64d8c6d0af2094a184c3090726392415f831a8727212c184830107ca0e4c25e87910ea2362c0a78da287271d447364309860233cc6868579079615e4828829286030c0415f8d0486030774180839906120e4c425430983ba0f5425b830919160752184c79107961504184439983ba398a1c9cc8b065f0a4c0ea8049200615142a083be8603077472442ef843e038a16bc33d038e0cea12fc391005908be1778e62845b35546ea8dad04d6374a0a9c9490efe259a071c2bf02a6038c3a8830082a708bc378815307320e7a0a9c25f057e0cbc16b807f072608bc378857d0d1e0afc08886710d521e1434184cd026a054c3aa88270dba08b4702439f84be0afc197439980de493c1f54393857e0e4c3388e08872721a411743359a7a08b46a3422f857e097c1178671065e0b5c018422f84be0afc117832fa2320452170c171225908be088822f065e0afc263806f21ae127c0208ffd04ce000426090d102ee379c19b8e28845f097c15f82fd066a39a436a8e6081c70afc03682d7039d036615f80e3087a036400381ce83d70afc70440e383d6038c15f8e09057e3f0471441eb81c6006c15f81eb00da010c11780f9202e0b82117cd3f03ea351a0f5c11101c60afc78d867303d5) (ReplayFast.packedGroup 6 0x9610e801b00160014008802904020092028c0050346002c0db8557028e0942014c21d01c60d8a013c00b01320012005c00503461d446c78f3b0486002c01383eb0856031480d4027800a1d440dd808a800b00140bc80270052087c179861f035100a600280270146001403782bf02f2001427d802705160b6400281790052063c0718050805301cc3998144804f001c17e80430d41001600081cf077a0afc00280cd076100160e782bf04ce0ef4000801107ca0f9c00290d9004e1754282846b0b06013402480290afe19d40f7812480530f2c0618166804f0ef477c8179002208440c7866b0ce2009c1e5818d1fe9009e00883bd1df20844338822f0cd6063c1098179000a436415f80010a86009c01481751d220b3c8968331032500a686885d9047100160e782bf04ce0ef477c80010022076c32784c302e2052c42981d5042e054c23283cd07960eb42558005066e08bc014855f05fe0b0411681950ec61dac0bf82531a2a351c6928cb301ca352a0bfc01103b639946b28def02fe399a0c9c3bd1df200440ed8cc91966064c683427986f60c4a059c333016505ee22e817a82cf090c0b3417f8ada05fa0b1c50d02c5083e15b820e82db05b435642778022184a0b4c58502d109d6131866484df00441d04217842e0042135c28f05c501c61318070849b0a3c560424980223d7a122c28f0b0d0906131860a847f02d4690406d883601b2114c28f045108ee0088fce846b0a3c1f14233851e1cba10dd187002108561478f7c840b00442e841f980222a5a0fac01113d507760088a7683b3004454841c980220aaa0e0c011055106de2e480108347170c008418f853e00420c5c011205506261ce827880b30d1c02c4187857e08d20c0c1ed00d90596333828682470dbc00889590732465c12f87950bde1d6415c81230391008e1458023017905160a283930035041614e801081831ae473440b58b9a0042031d22900120a3c0c1403781c628a42f7801b1562051401b837716d60d140e8844b0eae0d247458dd700120a3c07a818280bf006c02f80d7028a0afc695405f9452065c02f80e704b22dac347808d0242045c0fb8b3280bf065c14585c101c61bc4308804b16661aec02f81e7056e0d64573864d0c6e387436683dd0069017e0cb86f100962ccc07185c516d64834004828f15820bec2c3404b87021b7c1419104806f17bc5148ae71562006c10d8145068a112a019c9a3166a2d2c3018a1c80570afc5eb802b054e0aac82c826103b6081c0fc8ccf1a0633242b38591066e0b0402581b70eda1d940ca8029006e00cc65f8cb302ca1fcc78582db0209012e031805f198205c465d402b857e012c1248cc9049e32cc019823f049a08ac67d833706760b040ed820703de0a640c780a9022a340c66787630b221dac29e8d0903020b340158d070caa02d436a81111a1616b40604181857e05d410a8cbb0316341a025c22b057e33ec5eb8d05066e0cec160819703b6081c0f78299199202a46818ccf0ada012c32b85910ece1d9437088050ff60914088823b0346181c68385db1f5616a43f48d0b05261b547dd82d11a1103c61028fca80ab202c215824300aa169c2f381888117202c15f8021015102160b8846e80ab3dbc405404782ca0e9201dc9af0efe2562011c01b00e6011c1c94017803602f44d7804713a5004615f803b0c8e005c8b691ad01ea035c2398085002219cc4018389231e015410e838a8023021401d916d235a005c06b80111e1a463c04d833b1c52045440d808a802300ec32380f508e60f548b690d9026a46b400b800900223dcc06b832b08b61ae43e78d4d0eb20dfa008c0090046004480586b91c6d022e6dd8d3504a638ca008c03b22da46b400b80d701da436427a8d35064a1b3418d92430021021601d864701ea11c48d6916d21b2008c14580e30cda19c484a8f0d0712237418c86c9062a13d2011c5410a9a00ec323801722da46b407a80d709e611cc8f981870b4616b404d800903ea1ae4011403b810a022c0e082bf010a022c01d818101e2203453841c194ae088452d41818076022c04282bf051629e452f80f18be23a0c0e0403b81160afc01d80010112026c3278cd719f6099c15086710ce619ac11d822b045e073c6818d07209a162c0ec85610bba333c402818104d61c4c65d86b701e2410486b8d0a81170afc01d80870116026c140408b810a00ec04582bf07521e5c7878413026a0f24050c77f0011022e042803b002e022c01d808503ba20fc3ac8003014247d45b541dd857e2ba40e0c3971bae00241e4817103070d548b9408583060e6c04283a90f2e1c8c3c98e8b002e0e4415f828b063a410c004814b01e61ad426781c1209a0b5a0e0c32d209a133a0c1c08507521e5c39187931d16005c1c882bf05160cec07c831d01e6017435d9247144903ce13786ff07ba03ca07cc6cd048238da042c0171456005c50389e100760afc1458a310a161a641638009010a052c00183610792060a042c017140e278419d808521ea2862050c28b16f5022e090880d22f21d3c3ac815d0516000c0e0403b802e00ec045807f01420a3c004904312a6261c4d783971bae048466988408143005c1458129002e0a2c1c880cb072200ec37d80170516022c39e90a313a625b482183990a26124c00480b100060a24223804105c5))) (q (q (ReplayFast.packedGroup 6 0x4440c38791000e0f2c2bc912d098602a200bc00500020afc3708017022200c200bc03b002e00441ee8215006a1ad40a5899d0c6604ea01dc00500020afc13386e104661334265811101c6214c0b784651eb9005e00288410e461e2c41f8e8d0eb20afc008800100361b8409a8179029605c44a980ef133a18a41ca89b7002e1aec181820d055a0d62018c00503960da47304011800a000400d86e10082001400086e1003600c400880bd04ba05e44ac4011800a00c400889a30dbe0004370801b02f200ec4ac80090a2217c418b879304fa43443be800b1d4e037410c8de11315010642b804080230014018838d0dc205e44ac836d06ba1e4c3cb8e8b0e463eb4008898b01ea018a020c9d3006305e401880bd008200141cd86e107221bec023817701ba03d44a6863700b20ea43c987951d161df43c086ff04e20b2435a81af038e253a023c135029606c4190404180820e4437d80cb0b4a25441ac82ad07220ea48bd87928083001437083910df625444a68e931f5900c60bc80050dc2000400d825d04560e4419590dd00121e4c3cc8e8b0efa1c94136828f07ba060c01a80dd01ea18cc7b8894c80030014018800d055e0afc00083910dc2090c02086fb052e274c03b81cb054e0dac7084041800a05e4018800d055e00041c886e1129a18dc1d487931d161bfc385803104860afc006842b10a612540bc807700521692018c0050642000437083910a4605e4018830d09de010407a8ff50c663e1a020c971131606144a64031800a1c2c12181790856000c19080010dbe04243138385219e075478f82f3008e123c13a83bb0372040c0fb877f038900b6002870a80470a9401686b30f2a1a3c2f780b10eb2069c73c4001857e26bc00280230006259c38586df03aa0004190817912a60e6c35c8121056a0e944c98d8905660ccc34381a1064d00060068000805f26bc090850d132634ec34f8a5d068e3772000c0050046000412182bf03aa125438580770053052c86881790322151c0c64023800a008c4ce86e1055e261c00b84551f59009e0ea848f0205008e4ce8179001a254c1908339107e21043ac8723000a1c2c8a1868f021202f42c489ae802300140084017800a2674008c6e103961222002c005004618d2002c02300120a2c0088027002e00144db91cf072e20fc42087590f1605e45188029163200bc5b984530de60d0408c80ad03ee2cf2017c005051600a458c8023001205e45188027239e20fc3ac80170c3e086c058815d16f500a614580230012009c7bb82c6800b005c014861f233a005c0c78005005208fc319802704c2008c008802f032e00c4099916309760f5c41f86fe806311dc0118009058e009a017c02700460024017863f141d00be145805b09a2456a014c017031e009c011800902f20e5c31f802f13262c3c0148a0e805f05e400b818f057e001405a8011032e00c42fd802f014e0c143318470806305e400b80230012009c8e7883f031e00440cb91631452143c1be88410f163a341cb825906a617bc37686e706821a3c05682eb06662862017c2bf000a02d404e80d28053008c0048523000a02d41bd845309161d5c2f78e8b1e0619d200bc023051600a40bc8017023a049a014c179004600241458017005228c403e8a2a805300a4013802300120a2c8e7883f0eb243ec2c48b7a80530a2c0bc8128804f008c004828b0022009c0148a9915e2063c0bc8a071ab22b6c0cb813322c612ec7fd4029804e008c1458029157605e413c81268053041401182bf00521b341eb8e14805302fc0084027800a02d40088027020a06648b6822b0046002435c82bf05160e7c70a40278456008c004828b245e2bc403e8ae88047008c00280b5004b0afc8ae4023800a0044048826a802f0a2c32481df061a28c2005c6df0ff1001601180050516274c0bc89591ab2265c28989af00160044091811b04be268c05885ef02660ccc05e801713422092011c00b004a008c013802907863cec33a846b039d00a60bc82bf04ce00041de81e1036e068c3368667082e0bcc820846701ae1254096402782f2008c0b882bf04ce000400580111b2604bc16a83bd03c2009c20b819d0b05009e15f800b00de0ef2011c00b00d2405c29d80430082008c051846b05de19d2012c179057e002c008802502ee0d441ad839b004e04e4014802f1bf6082c19b8de7009e00c2017c00b0022080c77c8f4d012a3582014c00b035213ec348861f04ae0602013c2bf00160aea012c2bf00160aec15f800b00d63c8c29d80430082008c04a8d5a804714ec15f800b00dd0056348821e8017063c0bc80150016090c215802307ca03140c6866b08e1008e0058179031e090c338815e80170a2c0bc818f000a002c0a283a90f2a1d6474680e1005d002e0bc818f01ae002c08280050512022415f8cb2801705e400a869105fa002a00ac2bf002a19cc054401582f2063c0088209035201b419a80068017063c00282bf0ce219cc16c845d01c2008a002c015001600140bc8011057e07b40f08209040613ec0374015800a009c0b28673004e0afc0028417034614bc0bc80150049009e0058179004e00a406b84fb031e0afc1284029800a19cc00280110052080c00581a3036e155c028814700df19b40bd405180220014014820b00160afc6b0866d071d00a60138051057e) (ReplayFast.packedGroup 6 0x56427d81291e12080c071811504b20102010c00f004604a40118113004200d2011c025051e008c0168159006200ac0b981710296050c19b833b009607fc11280470702035c12080a5060a091416681e68097008c1478025006200ac0b8814b0676014405b402b804a0a3c025802b1b2501461ee81688057012c0ac828f0055012e1ee803102b200941478023005a132c267849500960cec0f28f430d8e34ac0348041203203f2025c02300620a3c0d58025005a07fc0478091009634ac020838500c9012e01181592446089a023c0ed019900c6012828f1bf500ae0fd83dd00f500961478023005a05640188025046a0474104820703fa0494046802b21b2005a015c28f046200aa012c025006208cc86c822701d6125c11281c080630a3c01181590062011c8ae817102e6050c0258225012202bc1bc801680973e3c0218228808f00b40b88173029200c4023838505e23f7c025834f041203147eb8106809700b40188171008e0bc47ef8173009609bc083404b851e00c40b8804705320332023c1c90412081c055404182b2026404e8295028900c6016802302b2035c127824b03d21b7c131824103f60a3c87981e5014e082427e84c30a31008e0068022805f011474888010249008e00780a90251003e018800f004600bc028805b0a2602fa017c50d03a61d8441c90c7017e00ba007c03100c620340074023808200c40ac8023007618c409780df017635640918051056a361c14780088047010401880610046011c0ec83a90f2a1d6405a80030021011e0e981210ec2030441c90c703f1008e018822100c20144289813300b20e340119196808300c4030874f1e1e1d643cb81d10752018a018c0310082018c2868121008e1d3c3ac80010e6a0744008803b067e04243478aab0006045c00481dd007201b2023c0410062018c13180470eb600040ae86ab0021011e0208063024203040ee80310a1a1f1c769804701020024091815502a201fc09a806a8073065c1c2839b0566052c064804b05f200e2040c1f1020201b2035c031032e1c8c020806302421434147806b0d1e012c03686bb024e1b6a035c28f0e461f1c251848f19aa1332023c7c70f0601040318121006208ac01d815502a20dcc52e82b506961a7c325808105620b2c09f832301c10106018822104c61dfc1c88047017a00440068076806300c41b680410076088402d80bf09c214443bf827305ca004402386b500b2052c810800306660762020c06b00b6025c37d403182b2018c0888031024205741bb875b1e1e0ecc789812300fe04d40208009051e436409cc0171b260114695404180c604840ae875b1e1e03040ee87571d160a8c0b191cf007601b423f8040816702cc86c412b825633ea096c2bf1b0d04ae07b81291e123822094c0f703960afc730411d823a0812093c5b322b9048e0448154822b040c063c2bf1a8102a608981ec802b031c17e801481170a6c0b880cc810f0254093805706ea17f43ca87990f761d0c39284450116197c1dd807f0b660ef203dc10b009a04aa00fc143003d01e60338ab280d702742aa402b844e0ee41428086803f00ac08a80a9049a0f1c261807b06e2007a015c06b00f100062468000800b001401540f1800a03c2009c01300010476002819a80c30014030411b837a0002089c0050279044600283830001041e0028300820b00141854103800a044207ec005048d03ee0ad800081ef08dc00040898112000202bc0570001037e00280de8177001405d40ef800a1cb2072c2bb00010386173800081a7174c00040cd800a0832055c0ab0001032e65b8000818b001487b40c3800a3d2a060d179000102fe34b8000817b455400040b9a2ca000205bc21d000102d622980008147001479a409d816e000204cc0b90001025624080008117041c0004087800a1932042c0f700010206040800080fb021c000407381f60002038c0fd000101be002856480db001459d4063800a2de202dc00515a101660028b5280a300145d9404f800a2922023c005175901060028aee807700142044031800a2ae2017c00515b1006e0028a2e802f00141534011800a1702007c005170d001e0388186800300140038321057e000400d86e1001e0444134816f0181003e002800f000e0c8429182670022000400d86e102f2254c0ab8511005e005c41f402f800a00bc1ea80070642004437091af130e03d423986330f3d00be002800706420044370802f107e1f3c8d7898721b204d422d402f800a000400d801102f2254c2888157001e001c190852304ce1b8400bce8d0c5226dc36f84fd084e1c7424889ae801f003c1ea8017091e001400383210a46004437090d9130e00668d786b91199005e002800f09f213dc00382670022000400d86e1022605c48fe817912a6144400b87591d1a1cd40778629132626dc2a58ea7097d005e00383210a46123c00783d5026a1b4a007c4f7010a001427b82bf0002006c0078dab08da05e407590d921e63d847d48403035a10f2007c005057e13dc003800104ca003c24d854d0aa611b486c864c800f001415f82670022000400d86e1002e13dc27c8497000e0f748ed8dab0c6605e407a817102fa03ac4a989871ec20a6c23a84830032169c102897704aa1c2c0178333032e08940b4822302d5001e0028011002e26bc00082bf0036)) (q (ReplayFast.packedGroup 6 0x86435c85230dbe090406380571d4e281c1cb86370bd6378c07f82e9087202146e18415033d003e000800d000628a4002801b012a28ac1c0800f000e0a3c1ee8035013e075c0088f1b04820f4c026802a80230f7414782c300e9003e000800d0036000c51480950dbe278403e825b01360a3c70480f100e9003600180010026003403a800f067607d4821807d00123af405c400d8722040c749800c801f000c0098011000a000400a838100ea0ccc037920d0012001c147800e80270ea43c98e8b002a004c1c8800da0860024147800c802b00140018001147e013c04a83910752410c3c987990f2e002474587430e46021c00a90d10072037406989e6802b0004027803300ba3eb437f80f3141618cc06789e6800b05e40018001000a0afc00a804f021a00ea00ac01d000a410c004800f87220ea43c98e8b001b0f740c180f5006a46cc0454005825e000400d81411452025415f8d7e800705e400082bf001e006c5158015003a0014001800d13c200249068a19066637ea002c2bf02f20004007801b003a00541c086df003203c400f810901ce005c0e48333100200141e3900d0312012200cc2bf02f20004007801b003a005436f802107360acc00c818a8043000400680f880330e0436f8019001a1a940598109002d0076044801c8033002c1c086df001a02cc06a8017003206fa00fc00102f2003c00a800313c21bc4347801b057e1b7c0108119004601d40788333040e44b4018801f0251008e000801b04c603dc215800d0a96002486c82c7140d00860008a2b022e286419981311af100560008179001e006c51582bf141e0504097869f1af235fc6b8812d07561bc41da400f801e02241d487930f2e3a2c787850302aa046c0048119026a0afc08280890dbe098c0ea801500ee1254092827f0052001200ec0f70255006608580db043d003e00686348003008c00c807f004200240168001004e047c15a81550e9e1d6407d80788003000400c8021001200b436f8263001e05641c082df004a00bc00e803701ce17bc01e810f034900f655983770a46087c3bb82fd008605b4574403782b200b413186df004200640008381005e00743788292805f00b401080090002009408480670d1e0d7c0ae401d807a04dc02280d1003a10bc1b880a5228e3d3c24d83651e3e083c0ff8de6804b0274058802d00420024007802f1566148c012920d026a2a947a1800b01ba08646f190d9153100be0298000804f000401380b1013a014c54f4027803201fc0ac8b11028206cc0ae4001801e056400080d70082009c04a80c6804f008c5b58001069a0ddc0118021001200b40ac82b501b22c3c3478381006e07a2011c0210141000601080090efe00b400c807f00ce048401181b30001008e0108009005a019c15a86df001e2c3c2918025241a04d45998f4300163a9c06e82191bc62b9a00cc0210012011c91480470042002401680190046042434780d900cd008e00c80470042002401686df004e026401140278032003c0138095018e0afc016815900ce02340908d7e804f00640238021001200b436f802380ce0ad40e8920d161e1d5c5998ea71d16473c5734019801e056401380d700820064063809516d500660138041008e00640118021001212440e881a50eae0eec3e6802f083d009e023801900420024013850d024212440e887570eb61f343e38f650776020c017c3d50a461522013c023004200240ac8ab300a2009c35c809d025e2c440a0803f026a073415f8d1b005e35c2013c02d0702008c01086df004e002c0258051839229c403e83b6804f0084004802d0dbe009c59a404786da0064023805100a602c41de8021001200b41dd81a500cd014e867802c80a3008c1bb836d06e60d9c1a0833f0042002401686df001e2a7c6eb82e9108229443c580ad154a002c025c0b303863f6400b9111016d011e0078159008e026404a804b01ae031a025c0210012011c1b6833f005a375c41f87590002019a023c37706da0dcc1a0833f068600640108009005a003c0ac834d161e148c35c8dd705d22104537878b00be065c056829916662b9c199809280631b341eb82bf1cd1009635c85231d560584769833f2095006601080090efe008c0108019004a0afc00481e119ee00c435c8d0a806315e4366823b05ea076c6e18ccf1fbe335a012c00f0042002400c825b012a008c016826302b2055c1ea840d0b46028c01885230d72342c0f186c90aa606d41a28b6b084e12443e883568033008c0108009005a1b7c131800f004a0f5420685a307c2028c018804701ea4104247804b012a2b9c2918018809738a470488010239011e01681590046008436f80e5023a20040eb81f3008e0e1414c804922fa030c046823d03d2049476f8173029a0ca40294049819601cc0388d14808f056406b80411a2a01cc6a04031805a1b7c0ea821f05e602c4313860f0a8e1bdc345803101d20394077827b0fd20d92018c15901ea05c409c402580fa009401886ad101603d412440318046003c0ac8a6f0132025415f81e104ee350423980491c19009601080090d72075c15f8021005a1b7c0ac80250d5a01540ea83a502e236240a78da0804b07841dd802304ca05a4026802500570b84065402580420024007809500e206945b54023801e03dc044825b001e04a400780a90136) (ReplayFast.packedGroup 2 0x2d02f20014000800d1456003c004920d1432002c0018a290036025436f80070022031c06b823d03d5004600d809500ae3a9c50383970bd610e42208c63033d001e0018005070200040068a2b1452006c04a8007001e00249068a190016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29451 : (runProg 6 (evenMask 217) (s29451,get4 s29451 0) p29451).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h28 h44 h60 h63 h64 h72 h76 h79 h80 h96 h103 h104 h106 h124 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s29451 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1030,Z5098,Z1030,Z1030⟩,⟨Z1837,(R Z6192 u28 28),Z1837,Z1837⟩,⟨Z2754,(R (R Z7640 u24 24) u28 28),Z2754,Z2754⟩⟩,⟨⟨(R u12 Z146 12),Z4152,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1181,Z5378,Z1181,Z1181⟩,⟨Z2046,Z6592,Z2046,Z2046⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z375 u16 16),(R (R Z4526 u96 96) u106 106),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1382 u28 28),Z5557,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2330 45),(R Z6861 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4808 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1533 93),(R Z5741 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2555 113),(R Z7267 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1076 93),Z5133,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1868,(R Z6408 u28 28),Z1868,Z1868⟩,⟨Z2777,(R (R Z7690 u28 28) u44 44),Z2777,Z2777⟩⟩,⟨⟨(R u1 Z195 1),Z4276,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1248 u72 72) u96 96),Z5434,(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨(R Z2158 u44 44),Z6668,(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z2965⟩,⟨⟨(R u12 Z472 12),(R Z4594 u106 106),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1403,Z5615,Z1403,Z1403⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6951 u104 104),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3331⟩,⟨⟨Z926,(R Z4840 u72 72),Z926,Z926⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5802,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2603 113),(R Z7381 u44 44),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1127,Z5159,Z1127,Z1127⟩,⟨Z1943,(R Z6472 u24 24),Z1943,Z1943⟩,⟨Z2817,(R Z7734 u44 44),Z2817,Z2817⟩⟩,⟨⟨Z269,Z4334,Z269,Z269⟩,⟨Z1307,Z5468,Z1307,Z1307⟩,⟨Z2229,(R Z6772 u44 44),Z2229,Z2229⟩,(R u63 Z3012 63)⟩,⟨⟨(R u79 Z550 79),(R Z4667 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1469 29),(R Z5665 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2506 113),(R (R Z7009 u44 44) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3394⟩,⟨⟨Z969,(R Z4866 u72 72),Z969,Z969⟩,⟨Z1735,Z5968,Z1735,Z1735⟩,⟨Z2660,(R Z7523 u104 104),Z2660,Z2660⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4022 u72 72) u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1148,(R Z5341 u96 96),Z1148,Z1148⟩,⟨Z1975,Z6536,Z1975,Z1975⟩,⟨Z2867,(R (R Z7797 u44 44) u104 104),Z2867,Z2867⟩⟩,⟨⟨Z306,Z4434,Z306,Z306⟩,⟨Z1348,Z5527,Z1348,Z1348⟩,⟨(R u45 Z2297 45),(R (R Z6831 u28 28) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z695 u16 16),(R Z4766 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1495 93),(R (R Z5710 u96 96) u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2523 49),(R (R Z7121 u28 28) u44 44),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3458⟩,⟨⟨Z999,(R Z5077 u96 96),Z999,Z999⟩,⟨(R u103 Z1798 103),Z6024,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2708 113),(R Z7578 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3824,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1034,Z5105,Z1034,Z1034⟩,⟨Z1847,Z6220,Z1847,Z1847⟩,⟨Z2762,(R (R (R Z7660 u24 24) u44 44) u104 104),Z2762,Z2762⟩⟩,⟨⟨(R u12 Z159 12),(R Z4163 u106 106),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1190,Z5385,Z1190,Z1190⟩,⟨Z2050,(R Z6608 u104 104),Z2050,Z2050⟩,(R u113 Z2934 113)⟩,⟨⟨(R u1 Z408 1),(R Z4534 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1388,(R Z5587 u96 96),Z1388,Z1388⟩,⟨(R u45 Z2334 45),(R Z6866 u44 44),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4817 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1552 u96 96),(R Z5754 u106 106),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨Z2575,(R Z7276 u44 44),Z2575,Z2575⟩,Z3574⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨Z1091,(R Z5139 u96 96),Z1091,Z1091⟩,⟨(R u45 Z1879 45),(R Z6424 u44 44),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2781,(R (R (R Z7705 u28 28) u44 44) u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z232 65),(R Z4286 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1252 u72 72) u96 96),Z5445,(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,⟨Z2189,Z6684,Z2189,Z2189⟩,(R (R Z2993 u106 106) u124 124)⟩,⟨⟨Z502,Z4603,Z502,Z502⟩,⟨Z1408,(R Z5634 u106 106),Z1408,Z1408⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z6974 u24 24) u104 104),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3339⟩,⟨⟨Z932,(R Z4845 u72 72),Z932,Z932⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5809,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2613 113),(R Z7490 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3910,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1134,(R Z5174 u106 106),Z1134,Z1134⟩,⟨Z1949,(R Z6484 u24 24),Z1949,Z1949⟩,⟨(R u103 Z2829 103),(R Z7743 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z290,Z4349,Z290,Z290⟩,⟨(R Z1330 u28 28),Z5476,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2236 u111 111),(R Z6799 u44 44),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u79 Z556 79),(R Z4752 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1474 29),Z5670,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2510 113),(R Z7017 u44 44),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3422⟩,⟨⟨Z979,(R Z4872 u72 72),Z979,Z979⟩,⟨Z1754,(R Z5988 u28 28),Z1754,Z1754⟩,⟨Z2667,(R Z7541 u104 104),Z2667,Z2667⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4032 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1166,(R Z5352 u96 96),Z1166,Z1166⟩,⟨(R u103 Z2019 103),(R Z6544 u44 44),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2873,(R (R Z7801 u44 44) u104 104),Z2873,Z2873⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z4452,(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1354,(R (R Z5535 u96 96) u106 106),Z1354,Z1354⟩,⟨(R u45 Z2302 45),(R Z6837 u28 28),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u80 Z710 80),(R Z4789 u72 72),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1501 29),(R Z5715 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2527 49),(R Z7152 u44 44),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3495⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z5082,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨(R u103 Z1810 103),(R Z6060 u28 28),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2720 113),(R Z7583 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3828,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1038,Z5117,Z1038,Z1038⟩,⟨Z1854,(R Z6356 u24 24),Z1854,Z1854⟩,⟨Z2769,(R (R Z7667 u24 24) u44 44),Z2769,Z2769⟩⟩,⟨⟨Z183,Z4172,Z183,Z183⟩,⟨Z1197,(R Z5399 u106 106),Z1197,Z1197⟩,⟨(R u45 Z2084 45),(R Z6624 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u60 Z2947 60)⟩,⟨⟨(R u65 Z446 65),(R Z4539 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1392,(R (R Z5601 u96 96) u106 106),Z1392,Z1392⟩,⟨(R u45 Z2338 45),(R Z6889 u24 24),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128)⟩,⟨⟨Z905,(R Z4824 u72 72),Z905,Z905⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5769 u106 106),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2579 49),(R (R Z7332 u24 24) u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1116 u24 24),(R Z5146 u96 96),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6440,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2786,(R (R Z7712 u28 28) u44 44),Z2786,Z2786⟩⟩,⟨⟨Z247,Z4300,Z247,Z247⟩,⟨(R u29 Z1260 29),(R Z5455 u96 96),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2212 u44 44),(R Z6720 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z2997 u106 106)⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4614,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1412,(R Z5653 u96 96),Z1412,Z1412⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z6983 u28 28),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3357⟩,⟨⟨Z941,(R (R Z4853 u72 72) u96 96),Z941,Z941⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5845 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2617 113),(R (R Z7504 u24 24) u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3647⟩⟩,⟨⟨⟨Z87,(R Z3980 u72 72),Z87,Z87⟩,⟨Z1138,(R Z5316 u96 96),Z1138,Z1138⟩,⟨Z1960,(R (R Z6504 u28 28) u104 104),Z1960,Z1960⟩,⟨Z2841,(R Z7752 u44 44),Z2841,Z2841⟩⟩,⟨⟨(R Z294 u72 72),Z4362,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1337,(R Z5490 u106 106),Z1337,Z1337⟩,⟨(R Z2241 u111 111),(R (R Z6818 u24 24) u28 28),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R Z4756 u72 72),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1484 93),(R Z5687 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2514 113),Z7032,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3434⟩,⟨⟨Z983,(R (R Z4885 u72 72) u106 106),Z983,Z983⟩,⟨(R Z1762 u106 106),Z5996,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2676 u124 124),(R Z7546 u44 44),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4126,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1171 u24 24),(R (R Z5366 u96 96) u106 106),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),Z6560,(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨(R u128 Z2881 128),(R Z7821 u44 44),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R Z4486 u106 106),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1358,(R Z5540 u96 96),Z1358,Z1358⟩,⟨(R u109 Z2314 109),Z6842,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u128 Z3195 128)⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z4799 u72 72),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u29 Z1505 29),(R Z5721 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2531 49),(R (R Z7231 u24 24) u44 44),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3505⟩,⟨⟨Z1021,Z5089,Z1021,Z1021⟩,⟨Z1821,Z6080,Z1821,Z1821⟩,⟨Z2736,(R Z7612 u44 44),Z2736,Z2736⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3843,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1042,(R Z5127 u96 96),Z1042,Z1042⟩,⟨Z1864,Z6388,Z1864,Z1864⟩,⟨Z2773,(R Z7680 u24 24),Z2773,Z2773⟩⟩,⟨⟨(R Z191 u76 76),Z4183,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1228,(R Z5420 u96 96),Z1228,Z1228⟩,⟨(R u109 Z2128 109),(R Z6648 u44 44),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u60 Z2958 60)⟩,⟨⟨Z459,(R Z4563 u106 106),Z459,Z459⟩,⟨Z1396,(R Z5606 u96 96),Z1396,Z1396⟩,⟨(R u109 Z2363 109),(R Z6905 u24 24),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3319⟩,⟨⟨Z921,(R Z4833 u72 72),Z921,Z921⟩,⟨(R u93 Z1590 93),Z5784,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2589 49),(R (R Z7346 u28 28) u44 44),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1121 u24 24),Z5152,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1934,(R Z6456 u24 24),Z1934,Z1934⟩,⟨(R u63 Z2802 63),(R Z7721 u28 28),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z262,Z4318,Z262,Z262⟩,⟨(R u93 Z1292 93),(R Z5460 u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2219,(R Z6737 u28 28),Z2219,Z2219⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨(R u12 Z516 12),(R Z4656 u106 106),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5658 u96 96),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u49 Z2490 49),(R Z6987 u28 28),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3384⟩,⟨⟨Z960,(R Z4859 u72 72),Z960,Z960⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5874,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u60 Z2645 60),(R (R Z7514 u28 28) u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4002 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1144,Z5330,Z1144,Z1144⟩,⟨(R Z1971 u104 104),(R Z6520 u28 28),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7771 u104 104),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z298,Z4401,Z298,Z298⟩,⟨Z1344,Z5504,Z1344,Z1344⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z6823 u24 24),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64)⟩,⟨⟨Z671,(R (R Z4761 u72 72) u106 106),Z671,Z671⟩,⟨(R u93 Z1489 93),Z5698,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2518 113),(R (R Z7110 u24 24) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3452⟩,⟨⟨Z988,(R Z4892 u72 72),Z988,Z988⟩,⟨(R Z1788 u39 39),Z6008,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2680 u124 124),(R (R Z7567 u24 24) u28 28),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4146 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1177,(R Z5371 u96 96),Z1177,Z1177⟩,⟨Z2042,(R Z6573 u44 44),Z2042,Z2042⟩,⟨(R u49 Z2895 49),Z7846,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z357,(R Z4515 u96 96),Z357,Z357⟩,⟨Z1375,Z5549,Z1375,Z1375⟩,⟨(R u109 Z2323 109),Z6850,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3209⟩,⟨⟨(R u80 (R u79 Z807 79) 80),(R Z4803 u72 72),(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨(R u29 Z1509 29),(R (R Z5734 u96 96) u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2551 113),(R (R Z7241 u28 28) u44 44),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3528⟩,⟨⟨Z1026,Z5093,Z1026,Z1026⟩,⟨Z1828,(R Z6128 u28 28),Z1828,Z1828⟩,⟨Z2748,(R (R (R Z7635 u24 24) u28 28) u104 104),Z2748,Z2748⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3811,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1031,Z5100,Z1031,Z1031⟩,⟨(R Z1840 u44 44),Z6196,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2755,(R (R Z7641 u24 24) u28 28),Z2755,Z2755⟩⟩,⟨⟨(R u12 Z149 12),Z4154,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1183,Z5380,Z1183,Z1183⟩,⟨Z2047,Z6596,Z2047,Z2047⟩,(R u113 Z2927 113)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4527 u96 96) u106 106),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1383 u28 28),(R Z5566 u106 106),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2331 45),(R Z6863 u44 44),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4809 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1534 93),(R Z5743 u96 96),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2556 113),(R Z7272 u44 44),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1077 93),Z5134,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1869 u104 104),Z6412,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2778,(R (R Z7697 u28 28) u104 104),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z221 65),Z4277,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1249 u96 96),Z5438,(R Z1249 u96 96),(R Z1249 u96 96)⟩,⟨(R Z2159 u44 44),Z6676,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z2971⟩,⟨⟨(R u12 Z475 12),(R Z4595 u106 106),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1404,(R Z5618 u106 106),Z1404,Z1404⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6960 u28 28),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3333⟩,⟨⟨Z927,(R (R Z4842 u72 72) u106 106),Z927,Z927⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5803,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2604 113),Z7383,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1128,Z5161,Z1128,Z1128⟩,⟨Z1946,(R Z6476 u24 24),Z1946,Z1946⟩,⟨(R u103 Z2819 103),Z7735,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z281,(R Z4342 u106 106),Z281,Z281⟩,⟨Z1315,Z5469,Z1315,Z1315⟩,⟨Z2230,(R Z6794 u24 24),Z2230,Z2230⟩,(R u63 Z3018 63)⟩,⟨⟨(R u79 Z551 79),(R Z4668 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1470 29),Z5666,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2507 113),(R Z7011 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3395⟩,⟨⟨Z970,(R (R Z4869 u72 72) u106 106),Z970,Z970⟩,⟨Z1736,Z5976,Z1736,Z1736⟩,⟨Z2661,(R Z7531 u104 104),Z2661,Z2661⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4023 u72 72) u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1160,Z5342,Z1160,Z1160⟩,⟨(R Z1976 u104 104),(R Z6537 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u128 Z2868 128),(R (R Z7798 u44 44) u104 104),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),(R Z4442 u106 106),(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1349,Z5528,Z1349,Z1349⟩,⟨(R u45 Z2298 45),(R (R Z6832 u28 28) u44 44),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z696,(R Z4784 u72 72),Z696,Z696⟩,⟨(R u93 Z1497 93),(R Z5711 u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2524 49),(R Z7138 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3488⟩,⟨⟨Z1005,Z5078,Z1005,Z1005⟩,⟨Z1799,Z6036,Z1799,Z1799⟩,⟨(R u113 Z2713 113),(R (R Z7580 u28 28) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1035,(R Z5108 u106 106),Z1035,Z1035⟩,⟨Z1848,Z6224,Z1848,Z1848⟩,⟨Z2763,(R (R Z7661 u24 24) u104 104),Z2763,Z2763⟩⟩,⟨⟨(R u12 Z161 12),Z4166,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1193,Z5386,Z1193,Z1193⟩,⟨(R Z2052 u39 39),(R Z6612 u104 104),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u65 Z434 65),(R Z4535 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1389,Z5593,Z1389,Z1389⟩,⟨(R u45 Z2335 45),(R Z6867 u44 44),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u128 (R (R (R Z3312 u96 96) u124 124) u127 127) 128)⟩,⟨⟨Z883,(R (R Z4819 u72 72) u106 106),Z883,Z883⟩,⟨Z1553,Z5756,Z1553,Z1553⟩,⟨(R u49 Z2576 49),Z7278,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,(R (R Z5141 u96 96) u106 106),Z1095,Z1095⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6428,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2782,(R (R Z7706 u28 28) u104 104),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z233 65),(R Z4288 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1253 u72 72) u96 96),Z5449,(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨Z2209,Z6692,Z2209,Z2209⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z506 u76 76),Z4604,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1409,Z5638,Z1409,Z1409⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z6975 u24 24) u44 44),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3341⟩,⟨⟨Z933,(R (R Z4849 u72 72) u96 96),Z933,Z933⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5838 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2614 113),(R Z7493 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3939,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1135,Z5178,Z1135,Z1135⟩,⟨Z1950,(R Z6488 u24 24),Z1950,Z1950⟩,⟨(R u103 Z2832 103),(R Z7748 u44 44),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z291,Z4350,Z291,Z291⟩,⟨(R Z1333 u28 28),Z5479,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R Z2237 u111 111),(R Z6806 u24 24),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u79 Z557 79),(R Z4753 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1475 29),(R Z5673 u106 106),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2511 113),(R Z7018 u44 44),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3427⟩,⟨⟨Z980,(R Z4874 u72 72),Z980,Z980⟩,⟨(R Z1759 u106 106),Z5989,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2670,(R Z7542 u104 104),Z2670,Z2670⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4034 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1167,Z5358,Z1167,Z1167⟩,⟨(R u103 Z2022 103),Z6548,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u128 Z2875 128),(R Z7810 u104 104),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z4462,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1355,(R Z5536 u96 96),Z1355,Z1355⟩,⟨(R u45 Z2303 45),Z6839,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u80 Z711 80),(R Z4790 u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1502 29),(R (R Z5718 u96 96) u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2528 49),Z7165,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3498⟩,⟨⟨Z1016,Z5084,Z1016,Z1016⟩,⟨Z1815,Z6064,Z1815,Z1815⟩,⟨(R u113 Z2726 113),(R Z7586 u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1039,Z5118,Z1039,Z1039⟩,⟨Z1858,Z6368,Z1858,Z1858⟩,⟨Z2770,(R (R Z7668 u24 24) u44 44),Z2770,Z2770⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z4174,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1198,(R Z5401 u106 106),Z1198,Z1198⟩,⟨(R u45 Z2090 45),(R Z6632 u44 44),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u60 Z2949 60)⟩,⟨⟨(R u65 Z447 65),(R Z4546 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1393,(R Z5602 u96 96),Z1393,Z1393⟩,⟨(R u45 Z2339 45),(R Z6890 u28 28),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u128 (R (R Z3316 u96 96) u124 124) 128)⟩,⟨⟨Z906,(R (R Z4827 u72 72) u96 96),Z906,Z906⟩,⟨(R u29 Z1564 29),(R Z5770 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2586 49),(R (R Z7336 u24 24) u44 44),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1117 u24 24),Z5148,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6444,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2787,(R (R Z7713 u28 28) u44 44),Z2787,Z2787⟩⟩,⟨⟨Z250,Z4306,Z250,Z250⟩,⟨(R u93 Z1281 93),(R (R Z5457 u96 96) u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2213 u44 44),(R Z6724 u44 44),(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4651 u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1441,(R Z5654 u96 96),Z1441,Z1441⟩,⟨(R u80 Z2474 80),(R (R Z6984 u28 28) u104 104),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3359⟩,⟨⟨Z957,(R (R Z4854 u72 72) u96 96),Z957,Z957⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5848 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2628,(R (R Z7505 u24 24) u44 44),Z2628,Z2628⟩,Z3649⟩⟩,⟨⟨⟨Z88,(R Z3986 u72 72),Z88,Z88⟩,⟨Z1140,Z5317,Z1140,Z1140⟩,⟨Z1967,(R (R Z6508 u28 28) u44 44),Z1967,Z1967⟩,⟨Z2843,Z7761,Z2843,Z2843⟩⟩,⟨⟨(R Z295 u72 72),(R Z4378 u96 96),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1341,Z5494,Z1341,Z1341⟩,⟨Z2273,(R Z6819 u24 24),Z2273,Z2273⟩,(R Z3051 u127 127)⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R Z4757 u72 72) u96 96),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1485 93),(R Z5689 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2515 113),(R Z7087 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3437⟩,⟨⟨Z984,(R (R Z4887 u72 72) u106 106),Z984,Z984⟩,⟨(R Z1763 u106 106),(R Z6000 u104 104),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2677,(R Z7547 u44 44),Z2677,Z2677⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4130,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1172 u24 24),(R Z5367 u96 96),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),Z6564,(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,⟨(R u128 Z2884 128),(R Z7825 u44 44),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R u103 Z345 103),Z4494,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1359,Z5542,Z1359,Z1359⟩,⟨(R u109 Z2315 109),Z6843,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 Z3196 128)⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R Z4800 u72 72),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u29 Z1506 29),(R Z5723 u96 96),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2532 49),(R Z7233 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3506⟩,⟨⟨Z1022,Z5090,Z1022,Z1022⟩,⟨Z1822,Z6084,Z1822,Z1822⟩,⟨Z2737,Z7625,Z2737,Z2737⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1044 29),Z5128,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1865 u104 104),Z6392,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2774,(R Z7682 u24 24),Z2774,Z2774⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z4262,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1231,Z5421,Z1231,Z1231⟩,⟨(R Z2133 u106 106),Z6656,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u60 Z2959 60)⟩,⟨⟨(R u12 Z463 12),(R Z4564 u106 106),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1400,Z5608,Z1400,Z1400⟩,⟨(R u109 Z2364 109),(R Z6910 u44 44),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3320⟩,⟨⟨Z922,(R Z4836 u72 72),Z922,Z922⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5796 u106 106),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2590 49),(R (R Z7370 u44 44) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1122,Z5153,Z1122,Z1122⟩,⟨Z1936,(R Z6460 u24 24),Z1936,Z1936⟩,⟨(R u63 Z2805 63),(R Z7725 u28 28),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z263,Z4322,Z263,Z263⟩,⟨(R u93 Z1293 93),(R Z5462 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2223,(R Z6741 u44 44),Z2223,Z2223⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨(R u12 Z520 12),(R Z4659 u106 106),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R (R (R Z1464 u76 76) u96 96) u124 124),(R Z5659 u96 96),(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124)⟩,⟨(R u49 Z2491 49),(R Z6990 u28 28),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3385⟩,⟨⟨Z962,(R (R Z4861 u72 72) u106 106),Z962,Z962⟩,⟨Z1712,Z5956,Z1712,Z1712⟩,⟨(R u60 Z2646 60),(R (R Z7515 u28 28) u44 44),(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4006 u72 72) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1145,(R Z5333 u106 106),Z1145,Z1145⟩,⟨(R Z1972 u104 104),(R Z6524 u28 28),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7776 u44 44),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z299 u72 72),Z4402,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1345,(R Z5510 u96 96),Z1345,Z1345⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z6824 u24 24),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64)⟩,⟨⟨(R Z692 u16 16),(R Z4762 u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1490 93),Z5700,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2519 113),(R (R Z7111 u24 24) u44 44),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3454⟩,⟨⟨Z989,(R Z4894 u72 72),Z989,Z989⟩,⟨Z1789,Z6012,Z1789,Z1789⟩,⟨Z2681,(R (R Z7571 u24 24) u44 44),Z2681,Z2681⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4147 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1178,Z5373,Z1178,Z1178⟩,⟨Z2043,Z6580,Z2043,Z2043⟩,(R u49 Z2902 49)⟩,⟨⟨Z360,(R Z4516 u96 96),Z360,Z360⟩,⟨Z1378,(R Z5552 u106 106),Z1378,Z1378⟩,⟨(R u109 Z2325 109),(R (R Z6856 u44 44) u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u63 Z3229 63)⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R Z4804 u72 72),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨(R u29 Z1510 29),(R (R Z5736 u96 96) u106 106),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2552 113),(R Z7245 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3531⟩,⟨⟨Z1027,(R Z5095 u106 106),Z1027,Z1027⟩,⟨Z1830,Z6132,Z1830,Z1830⟩,⟨Z2749,(R (R (R Z7636 u24 24) u28 28) u44 44),Z2749,Z2749⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3813,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1032,Z5103,Z1032,Z1032⟩,⟨(R Z1844 u44 44),(R Z6204 u104 104),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2756,(R (R Z7645 u24 24) u44 44),Z2756,Z2756⟩⟩,⟨⟨(R u12 Z152 12),Z4155,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1184,(R Z5383 u106 106),Z1184,Z1184⟩,⟨Z2048,(R (R Z6601 u44 44) u104 104),Z2048,Z2048⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4529 u96 96),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1384 u28 28),Z5572,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2332 45),(R Z6864 u44 44),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4811 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1535 93),(R Z5745 u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2557 113),(R Z7273 u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3862,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1082 93),Z5136,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1870 u104 104),Z6416,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2779,(R Z7699 u28 28),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z226 65),Z4278,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1250 u72 72),(R Z5443 u96 96),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2160 u44 44),Z6680,(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z2979⟩,⟨⟨Z478,(R Z4596 u106 106),Z478,Z478⟩,⟨Z1406,Z5620,Z1406,Z1406⟩,⟨Z2435,(R Z6964 u44 44),Z2435,Z2435⟩,Z3335⟩,⟨⟨Z930,(R Z4843 u72 72),Z930,Z930⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5805,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2605 113),Z7390,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1132,Z5163,Z1132,Z1132⟩,⟨Z1947,(R Z6480 u24 24),Z1947,Z1947⟩,⟨Z2820,(R (R Z7741 u44 44) u104 104),Z2820,Z2820⟩⟩,⟨⟨Z282,(R Z4343 u106 106),Z282,Z282⟩,⟨Z1316,(R Z5474 u106 106),Z1316,Z1316⟩,⟨Z2231,(R Z6795 u28 28),Z2231,Z2231⟩,Z3041⟩,⟨⟨Z554,Z4702,Z554,Z554⟩,⟨(R u29 Z1471 29),Z5667,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2508 113),(R Z7014 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3397⟩,⟨⟨Z971,(R Z4870 u72 72),Z971,Z971⟩,⟨Z1750,Z5980,Z1750,Z1750⟩,⟨Z2664,(R (R Z7539 u44 44) u104 104),Z2664,Z2664⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4030 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1161,Z5343,Z1161,Z1161⟩,⟨(R u103 Z2015 103),(R Z6540 u104 104),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2870,(R (R Z7799 u44 44) u104 104),Z2870,Z2870⟩⟩,⟨⟨(R Z323 u39 39),Z4450,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1350,(R Z5532 u96 96),Z1350,Z1350⟩,⟨(R u45 Z2299 45),(R Z6833 u28 28),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3158⟩,⟨⟨(R u80 Z708 80),(R Z4785 u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5712 u96 96),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2525 49),(R (R Z7145 u44 44) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3489⟩,⟨⟨(R (R Z1010 u24 24) u28 28),Z5079,(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨(R u103 Z1808 103),(R Z6056 u24 24),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2714 113),(R (R Z7581 u28 28) u44 44),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1036,Z5109,Z1036,Z1036⟩,⟨Z1852,(R Z6252 u28 28),Z1852,Z1852⟩,⟨Z2764,(R (R Z7664 u24 24) u104 104),Z2764,Z2764⟩⟩,⟨⟨Z164,Z4167,Z164,Z164⟩,⟨Z1195,Z5388,Z1195,Z1195⟩,⟨(R Z2053 u39 39),(R Z6616 u104 104),(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z2942⟩,⟨⟨(R u65 Z440 65),(R Z4536 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1390,(R Z5598 u96 96),Z1390,Z1390⟩,⟨(R u45 Z2336 45),Z6869,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u128 (R (R (R Z3313 u96 96) u124 124) u127 127) 128)⟩,⟨⟨Z894,(R Z4820 u72 72),Z894,Z894⟩,⟨(R u29 Z1554 29),Z5757,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2577 49),Z7285,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1101,(R Z5142 u96 96),Z1101,Z1101⟩,⟨(R u109 Z1905 109),Z6432,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2784,(R (R Z7707 u28 28) u104 104),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z239 65),Z4294,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1254,Z5450,Z1254,Z1254⟩,⟨(R Z2210 u44 44),Z6696,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R (R Z2995 u106 106) u124 124)⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4606,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1410,Z5643,Z1410,Z1410⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6979 u24 24),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3351⟩,⟨⟨Z934,(R (R Z4850 u72 72) u96 96),Z934,Z934⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5839 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2615 113),(R Z7494 u44 44),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3978 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1136,Z5179,Z1136,Z1136⟩,⟨Z1956,(R Z6496 u28 28),Z1956,Z1956⟩,⟨(R Z2835 u127 127),(R Z7749 u44 44),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z292,Z4351,Z292,Z292⟩,⟨Z1335,(R Z5488 u106 106),Z1335,Z1335⟩,⟨(R Z2238 u111 111),(R Z6807 u28 28),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R Z562 u76 76),(R Z4754 u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1477 29),Z5675,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2512 113),(R Z7020 u44 44),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3432⟩,⟨⟨Z981,(R (R Z4883 u72 72) u106 106),Z981,Z981⟩,⟨(R Z1760 u106 106),Z5992,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2673,(R Z7543 u104 104),Z2673,Z2673⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4042 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1169 u24 24),(R Z5363 u96 96),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),Z6552,(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨(R u128 Z2877 128),(R Z7818 u44 44),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4470 u96 96),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1356,(R Z5537 u96 96),Z1356,Z1356⟩,⟨(R u45 Z2305 45),(R Z6840 u104 104),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u80 Z712 80),(R (R Z4792 u72 72) u106 106),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1503 29),(R Z5719 u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2529 49),(R Z7203 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3500⟩,⟨⟨Z1017,Z5086,Z1017,Z1017⟩,⟨Z1818,Z6068,Z1818,Z1818⟩,⟨Z2731,(R Z7597 u104 104),Z2731,Z2731⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1040,Z5121,Z1040,Z1040⟩,⟨Z1859,(R Z6372 u104 104),Z1859,Z1859⟩,⟨Z2771,(R (R Z7671 u24 24) u44 44),Z2771,Z2771⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4175,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1199,Z5403,Z1199,Z1199⟩,⟨(R u109 Z2121 109),(R Z6636 u44 44),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 Z2950 60)⟩,⟨⟨(R u65 Z452 65),(R Z4547 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1394,(R Z5603 u96 96),Z1394,Z1394⟩,⟨(R u109 Z2357 109),(R Z6894 u44 44),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3317⟩,⟨⟨Z907,(R Z4829 u72 72),Z907,Z907⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5772 u106 106),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2587 49),(R Z7341 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3877,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1118 u24 24),(R Z5150 u106 106),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1924,(R (R Z6449 u24 24) u28 28),Z1924,Z1924⟩,⟨(R u63 Z2792 63),(R (R Z7715 u28 28) u44 44),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z260,Z4308,Z260,Z260⟩,⟨(R u93 Z1286 93),(R Z5458 u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2214 u44 44),Z6729,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z2999⟩,⟨⟨Z512,(R Z4654 u106 106),Z512,Z512⟩,⟨(R (R Z1460 u76 76) u96 96),(R (R Z5656 u96 96) u106 106),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R (R Z6985 u28 28) u44 44),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3373⟩,⟨⟨Z958,(R (R Z4855 u72 72) u96 96),Z958,Z958⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5855,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u60 Z2633 60),(R Z7506 u24 24),(R u60 Z2633 60),(R u60 Z2633 60)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3990 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1142,Z5318,Z1142,Z1142⟩,⟨Z1968,(R Z6512 u28 28),Z1968,Z1968⟩,⟨Z2846,(R (R Z7769 u44 44) u104 104),Z2846,Z2846⟩⟩,⟨⟨(R Z296 u72 72),Z4384,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1342,Z5497,Z1342,Z1342⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z6821 u24 24) u104 104),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,(R u60 Z3054 60)⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R Z4758 u72 72),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1486 93),Z5693,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2516 113),(R Z7088 u44 44),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3439⟩,⟨⟨Z985,(R Z4889 u72 72),Z985,Z985⟩,⟨Z1765,(R Z6001 u44 44),Z1765,Z1765⟩,⟨(R Z2678 u124 124),(R Z7548 u44 44),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4138,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1173 u24 24),(R Z5368 u96 96),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z6569 u104 104),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R Z2889 u104 104),Z7835,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z4496,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1360,(R Z5544 u106 106),Z1360,Z1360⟩,⟨(R u109 Z2316 109),(R Z6848 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u128 Z3198 128)⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R Z4801 u72 72),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u29 Z1507 29),(R (R Z5732 u96 96) u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2549 113),(R Z7235 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3512⟩,⟨⟨Z1023,(R Z5091 u96 96),Z1023,Z1023⟩,⟨Z1824,Z6092,Z1824,Z1824⟩,⟨Z2742,(R (R Z7633 u24 24) u28 28),Z2742,Z2742⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3858,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1050 29),(R Z5131 u106 106),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1866 u104 104),Z6396,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2775,(R Z7683 u24 24),Z2775,Z2775⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z4266,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1234,Z5426,Z1234,Z1234⟩,⟨Z2156,Z6660,Z2156,Z2156⟩,(R u60 Z2961 60)⟩,⟨⟨Z469,Z4575,Z469,Z469⟩,⟨Z1401,(R Z5610 u106 106),Z1401,Z1401⟩,⟨(R u109 Z2365 109),(R Z6921 u28 28),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3325⟩,⟨⟨Z923,(R (R Z4838 u72 72) u96 96),Z923,Z923⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5798 u106 106),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2591 49),(R Z7372 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1124,Z5155,Z1124,Z1124⟩,⟨Z1937,(R (R Z6464 u24 24) u104 104),Z1937,Z1937⟩,⟨(R Z2810 u39 39),(R Z7728 u28 28),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z267,(R Z4326 u96 96),Z267,Z267⟩,⟨(R u93 Z1299 93),Z5464,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2224,Z6746,Z2224,Z2224⟩,(R u60 Z3007 60)⟩,⟨⟨(R u12 Z522 12),(R Z4660 u106 106),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R (R Z1465 u76 76) u96 96) u124 124),(R Z5661 u96 96),(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124)⟩,⟨(R u49 Z2493 49),(R Z6994 u44 44),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3392⟩,⟨⟨Z967,(R Z4863 u72 72),Z967,Z967⟩,⟨Z1723,Z5960,Z1723,Z1723⟩,⟨(R u60 Z2648 60),(R Z7516 u28 28),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4007 u72 72) u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1146,Z5335,Z1146,Z1146⟩,⟨(R Z1973 u104 104),(R Z6528 u28 28),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7777 u44 44),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z300,Z4403,Z300,Z300⟩,⟨Z1346,Z5512,Z1346,Z1346⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6829 u28 28),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64)⟩,⟨⟨(R Z693 u16 16),(R Z4763 u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1492 93),Z5703,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2521 113),(R Z7116 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3455⟩,⟨⟨Z992,(R Z4896 u72 72),Z992,Z992⟩,⟨(R u103 Z1796 103),Z6016,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2682 49),(R Z7572 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3739⟩⟩,⟨⟨⟨Z139,(R Z4148 u96 96),Z139,Z139⟩,⟨Z1179,(R Z5375 u106 106),Z1179,Z1179⟩,⟨Z2044,Z6584,Z2044,Z2044⟩,(R u49 Z2907 49)⟩,⟨⟨Z366,(R Z4518 u96 96),Z366,Z366⟩,⟨Z1380,Z5553,Z1380,Z1380⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R Z6857 u104 104),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z830,(R (R Z4806 u72 72) u106 106),Z830,Z830⟩,⟨(R u93 Z1531 93),(R Z5738 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2553 113),(R Z7246 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3536⟩,⟨⟨Z1028,Z5096,Z1028,Z1028⟩,⟨Z1831,Z6148,Z1831,Z1831⟩,⟨Z2750,(R (R Z7637 u24 24) u28 28),Z2750,Z2750⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3823,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1033,(R Z5104 u96 96),Z1033,Z1033⟩,⟨Z1846,Z6216,Z1846,Z1846⟩,⟨Z2757,(R (R Z7653 u24 24) u44 44),Z2757,Z2757⟩⟩,⟨⟨(R u12 Z158 12),(R Z4162 u106 106),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1186,Z5384,Z1186,Z1186⟩,⟨Z2049,(R (R Z6604 u44 44) u104 104),Z2049,Z2049⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4531 u96 96),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1385 u28 28),Z5573,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2333 45),(R Z6865 u44 44),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u128 Z3304 128)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4815 u72 72) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1536 93),(R Z5748 u96 96),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2558 113),(R Z7275 u44 44),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1083 93),(R Z5138 u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1871,(R Z6420 u104 104),Z1871,Z1871⟩,⟨Z2780,(R Z7703 u28 28),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z227 65),Z4280,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1251 u72 72) u96 96),Z5444,(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R Z2162 u44 44),Z6681,(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z2990⟩,⟨⟨Z491,Z4602,Z491,Z491⟩,⟨Z1407,(R Z5633 u106 106),Z1407,Z1407⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z6971 u24 24) u28 28),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3337⟩,⟨⟨Z931,(R Z4844 u72 72),Z931,Z931⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5807,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2612 113),(R Z7489 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1133,(R Z5172 u106 106),Z1133,Z1133⟩,⟨Z1948,(R Z6481 u24 24),Z1948,Z1948⟩,⟨(R u103 Z2823 103),(R Z7742 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z283,Z4346,Z283,Z283⟩,⟨Z1327,Z5475,Z1327,Z1327⟩,⟨Z2235,(R Z6798 u104 104),Z2235,Z2235⟩,Z3045⟩,⟨⟨(R u79 Z555 79),Z4704,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1473 29),Z5668,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2509 113),(R Z7016 u44 44),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3399⟩,⟨⟨Z972,(R Z4871 u72 72),Z972,Z972⟩,⟨Z1751,(R Z5984 u24 24),Z1751,Z1751⟩,⟨Z2666,(R Z7540 u104 104),Z2666,Z2666⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4031 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1165,Z5347,Z1165,Z1165⟩,⟨(R u103 Z2016 103),(R Z6541 u44 44),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u128 Z2871 128),(R (R Z7800 u44 44) u104 104),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R (R Z324 u15 15) u39 39),Z4451,(R (R Z324 u15 15) u39 39),(R (R Z324 u15 15) u39 39)⟩,⟨Z1353,(R Z5533 u96 96),Z1353,Z1353⟩,⟨(R u45 Z2301 45),(R Z6834 u28 28),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R u80 Z709 80),(R (R Z4788 u72 72) u96 96),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1500,(R Z5713 u96 96),Z1500,Z1500⟩,⟨(R u49 Z2526 49),(R Z7150 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3491⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R Z5081 u106 106),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨(R u103 Z1809 103),(R Z6057 u28 28),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2719 113),(R Z7582 u28 28),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1037,(R Z5116 u96 96),Z1037,Z1037⟩,⟨Z1853,Z6352,Z1853,Z1853⟩,⟨Z2768,(R (R Z7665 u24 24) u104 104),Z2768,Z2768⟩⟩,⟨⟨Z177,Z4171,Z177,Z177⟩,⟨Z1196,(R Z5398 u106 106),Z1196,Z1196⟩,⟨Z2083,(R Z6620 u104 104),Z2083,Z2083⟩,Z2946⟩,⟨⟨(R u65 Z441 65),(R Z4538 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1391,(R Z5599 u96 96),Z1391,Z1391⟩,⟨(R u45 Z2337 45),Z6876,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 (R (R Z3314 u96 96) u127 127) 128)⟩,⟨⟨Z904,(R Z4821 u72 72),Z904,Z904⟩,⟨(R u29 Z1555 29),Z5759,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2578 49),(R Z7312 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,(R Z5144 u96 96),Z1114,Z1114⟩,⟨(R u109 Z1906 109),Z6436,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2785,(R (R Z7710 u28 28) u104 104),Z2785,Z2785⟩⟩,⟨⟨(R Z244 u77 77),Z4296,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u29 Z1255 29),(R Z5454 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2211 u44 44),(R Z6719 u24 24),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4608,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1411,Z5645,Z1411,Z1411⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z6982 u28 28),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3352⟩,⟨⟨Z936,(R (R (R Z4852 u72 72) u96 96) u106 106),Z936,Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5841 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2616 113),(R (R Z7501 u24 24) u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3979 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1137,Z5181,Z1137,Z1137⟩,⟨Z1957,(R Z6500 u28 28),Z1957,Z1957⟩,⟨Z2840,(R Z7751 u44 44),Z2840,Z2840⟩⟩,⟨⟨Z293,Z4352,Z293,Z293⟩,⟨Z1336,(R Z5489 u106 106),Z1336,Z1336⟩,⟨(R Z2240 u111 111),(R Z6811 u44 44),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u12 Z567 12),(R Z4755 u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5676,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2513 113),Z7029,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3433⟩,⟨⟨Z982,(R (R Z4884 u72 72) u106 106),Z982,Z982⟩,⟨Z1761,Z5993,Z1761,Z1761⟩,⟨(R Z2675 u124 124),(R Z7544 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4044 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1170 u24 24),(R Z5364 u96 96),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),Z6556,(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨Z2879,(R Z7820 u44 44),Z2879,Z2879⟩⟩,⟨⟨(R u79 Z343 79),Z4478,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1357,(R Z5538 u96 96),Z1357,Z1357⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6841 u44 44),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,(R Z3183 u61 61)⟩,⟨⟨(R Z722 u77 77),(R Z4794 u72 72),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1504 29),(R Z5720 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2530 49),(R Z7207 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3501⟩,⟨⟨Z1020,Z5088,Z1020,Z1020⟩,⟨Z1819,(R Z6072 u104 104),Z1819,Z1819⟩,⟨Z2734,(R (R Z7605 u44 44) u104 104),Z2734,Z2734⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3832,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1041,Z5123,Z1041,Z1041⟩,⟨Z1860,Z6384,Z1860,Z1860⟩,⟨Z2772,(R Z7679 u24 24),Z2772,Z2772⟩⟩,⟨⟨(R Z190 u72 72),Z4182,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1200,Z5413,Z1200,Z1200⟩,⟨(R u109 Z2122 109),(R Z6644 u44 44),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2953⟩,⟨⟨(R Z455 u77 77),Z4553,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1395,(R Z5604 u96 96),Z1395,Z1395⟩,⟨(R u109 Z2358 109),Z6899,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3318⟩,⟨⟨Z920,(R (R Z4831 u72 72) u106 106),Z920,Z920⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5774,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2588 49),(R (R Z7345 u28 28) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1119 u24 24),Z5151,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1930,(R (R Z6452 u24 24) u28 28),Z1930,Z1930⟩,⟨(R u63 Z2796 63),(R (R Z7716 u28 28) u44 44),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z261,Z4314,Z261,Z261⟩,⟨(R u93 Z1287 93),(R Z5459 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2217,(R Z6736 u24 24),Z2217,Z2217⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨(R u12 Z515 12),(R Z4655 u106 106),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),(R Z5657 u96 96),(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z6986 u28 28),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3382⟩,⟨⟨Z959,(R (R Z4857 u72 72) u96 96),Z959,Z959⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5858,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u60 Z2642 60),(R Z7509 u24 24),(R u60 Z2642 60),(R u60 Z2642 60)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3998 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1143,(R Z5329 u96 96),Z1143,Z1143⟩,⟨Z1969,(R Z6516 u28 28),Z1969,Z1969⟩,⟨Z2852,(R Z7770 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R Z297 u72 72),Z4386,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1343,Z5499,Z1343,Z1343⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z6822 u24 24) u44 44),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4759 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1488 93),Z5694,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2517 113),(R (R Z7107 u24 24) u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3451⟩,⟨⟨Z986,(R Z4890 u72 72),Z986,Z986⟩,⟨(R Z1786 u39 39),(R Z6004 u44 44),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2679 u124 124),Z7559,(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4142,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1175,(R Z5369 u96 96),Z1175,Z1175⟩,⟨Z2041,(R Z6572 u104 104),Z2041,Z2041⟩,⟨Z2893,Z7844,Z2893,Z2893⟩⟩,⟨⟨Z354,Z4498,Z354,Z354⟩,⟨Z1374,Z5547,Z1374,Z1374⟩,⟨(R u109 Z2322 109),(R Z6849 u44 44),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 Z3199 128)⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R Z4802 u72 72) u96 96),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u29 Z1508 29),(R (R Z5733 u96 96) u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2550 113),(R (R Z7240 u28 28) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3527⟩,⟨⟨Z1024,Z5092,Z1024,Z1024⟩,⟨Z1825,(R Z6124 u24 24),Z1825,Z1825⟩,⟨Z2743,(R (R Z7634 u24 24) u28 28),Z2743,Z2743⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3859,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1070 93),Z5132,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1867 u104 104),(R Z6404 u24 24),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2776,(R (R Z7689 u28 28) u104 104),Z2776,Z2776⟩⟩,⟨⟨Z194,(R Z4270 u96 96),Z194,Z194⟩,⟨Z1240,(R Z5432 u96 96),Z1240,Z1240⟩,⟨(R Z2157 u44 44),Z6664,(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u60 Z2962 60)⟩,⟨⟨(R u12 Z471 12),(R Z4593 u106 106),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1402,Z5612,Z1402,Z1402⟩,⟨(R u45 Z2383 45),(R Z6948 u28 28),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3327⟩,⟨⟨Z924,(R Z4839 u72 72),Z924,Z924⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R Z5800 u106 106),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u113 Z2602 113),(R Z7377 u44 44),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1125,(R Z5158 u106 106),Z1125,Z1125⟩,⟨Z1940,(R (R Z6468 u24 24) u44 44),Z1940,Z1940⟩,⟨(R u103 Z2816 103),(R Z7733 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z268,(R Z4327 u96 96),Z268,Z268⟩,⟨Z1304,(R Z5466 u106 106),Z1304,Z1304⟩,⟨Z2225,(R Z6757 u44 44),Z2225,Z2225⟩,(R u60 Z3009 60)⟩,⟨⟨(R Z538 u15 15),(R Z4666 u106 106),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u29 Z1468 29),Z5663,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2505 49),(R Z7002 u44 44),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3393⟩,⟨⟨Z968,(R Z4864 u72 72),Z968,Z968⟩,⟨Z1734,Z5964,Z1734,Z1734⟩,⟨Z2651,(R Z7520 u28 28),Z2651,Z2651⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4014 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1147,Z5338,Z1147,Z1147⟩,⟨(R Z1974 u104 104),Z6533,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7789,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z303,(R Z4426 u96 96),Z303,Z303⟩,⟨Z1347,(R Z5521 u96 96),Z1347,Z1347⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z6830 u28 28),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z694 u16 16),(R Z4764 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1493 93),(R Z5708 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2522,(R (R Z7120 u28 28) u104 104),Z2522,Z2522⟩,Z3456⟩,⟨⟨Z993,Z5073,Z993,Z993⟩,⟨(R u103 Z1797 103),Z6020,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2694 49),(R Z7575 u24 24),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3756⟩⟩,⟨⟨⟨Z141,Z4151,Z141,Z141⟩,⟨Z1180,Z5377,Z1180,Z1180⟩,⟨Z2045,Z6588,Z2045,Z2045⟩,(R u49 Z2908 49)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4519 u96 96),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1381 u28 28),Z5554,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2329,(R Z6858 u104 104),Z2329,Z2329⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4807 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1532 93),(R Z5739 u96 96),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2554 113),(R (R Z7265 u44 44) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3540⟩,⟨⟨Z1029,Z5097,Z1029,Z1029⟩,⟨Z1834,Z6152,Z1834,Z1834⟩,⟨Z2751,(R (R Z7638 u24 24) u28 28),Z2751,Z2751⟩,Z3800⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29451 ok29451)
