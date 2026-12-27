import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s35627 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178761) (lf 1153055654958497812) (lf 57349)) (node (lf 1302683) (lf 864780749256523806) (lf 1302683) (lf 1302683)) (node (lf 1007679) (lf 1008893184392282140) (lf 1007679) (lf 1007679)) (node (lf 1827019) (lf 1135023662652096590) (lf 1827019) (lf 1827019))) (node (node (lf 13355901063) (lf 3473723) (lf 8781713129760258621496) (lf 13355901063)) (node (lf 88859811120685952352403462) (lf 112163272900684) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1153027620231119024) (lf 1008923970718318620) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892515) (lf 698140415546802196) (lf 1892515) (lf 1892515))) (node (node (lf 96217938911371) (lf 3285391) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524477583) (lf 94567664304172) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132458639373) (lf 98967723868206) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104127639757) (lf 882806692436803640) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 47832447000599) (lf 10201096216) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973625493) (lf 100065759117336) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135043605) (lf 9297978763947629002798) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781943) (lf 8781325793804024987656) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1335431) (lf 3277077) (lf 936838888352776228) (lf 1335431)) (node (lf 86441664369572064459407374) (lf 11678277678) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362575917) (lf 864785690750451740) (lf 4362575917) (lf 4362575917)) (node (lf 8389369885) (lf 698139315229851656) (lf 8389369885) (lf 8389369885))) (node (node (lf 10268844169) (lf 3342661) (lf 1098992666073038928) (lf 10268844169)) (node (lf 8633859947400709554314) (lf 783709907710230552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758931077) (lf 7527046288075924013086) (lf 13758931077) (lf 13758931077)) (node (lf 6778560549) (lf 747682760361295894) (lf 6778560549) (lf 6778560549))) (node (node (lf 114910844559501) (lf 3375485) (lf 114910844559501) (lf 114910844559501)) (node (lf 1450033) (lf 864791193677463606) (lf 1450033) (lf 1450033)) (node (lf 130306960629957) (lf 117660629778496) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943791) (lf 140750642962500) (lf 16040943791) (lf 16040943791))) (node (node (lf 100615582834823) (lf 954852741401444376) (lf 100615582834823) (lf 100615582834823)) (node (lf 65424767508519) (lf 6715398552731947221016) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106587207) (lf 8264961099116549947444) (lf 48934106587207) (lf 48934106587207)) (node (lf 1693418338057388088) (lf 747674509863337996) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 4630683653) (lf 3309861) (lf 9003074048749571244070) (lf 4630683653)) (node (lf 6510092317) (lf 16912769148) (lf 6510092317) (lf 6510092317)) (node (lf 1564735) (lf 819754091852234780) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 698136016963354636) (lf 1843423) (lf 1843423))) (node (node (lf 42333143932933) (lf 3539279) (lf 140753863868504) (lf 42333143932933)) (node (lf 130303739125901) (lf 105562780467228) (lf 130303739125901) (lf 130303739125901)) (node (lf 15637995717) (lf 7822230222052832739358) (lf 15637995717) (lf 15637995717)) (node (lf 7449927719) (lf 936838887815544859) (lf 7449927719) (lf 7449927719))) (node (node (lf 14161207443) (lf 107212988088350) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 117657408553038) (lf 1466419) (lf 1466419)) (node (lf 43435743043599) (lf 7527082324569524437036) (lf 43435743043599) (lf 43435743043599)) (node (lf 1990771) (lf 127553751547992) (lf 1990771) (lf 1990771))) (node (node (lf 1253401) (lf 94562496643100) (lf 1253401) (lf 1253401)) (node (lf 7010591510958326464662) (lf 8264961083723387158552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999917328870719638) (lf 7527136373262611120182) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153060609204125884) (lf 1062926485121859596) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 2617319431) (lf 3309873) (lf 1153051258790969392) (lf 2617319431)) (node (lf 10773348927598900822020) (lf 864790095440904244) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1564831) (lf 954868679756480540) (lf 1564831) (lf 1564831)) (node (lf 140752589668560) (lf 140747891376140) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 918828891447050372) (lf 3473755) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1433647) (lf 963857191340261406) (lf 1433647) (lf 1433647)) (node (lf 5302231115) (lf 8265060166213724373022) (lf 5302231115) (lf 5302231115)) (node (lf 15638249700) (lf 1062940781927301158) (lf 15638249700) (lf 15638249700))) (node (node (lf 117108257235091) (lf 116557896908867) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339638464533) (lf 1134990677302804504) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027432081) (lf 1008900880974069804) (lf 14027432081) (lf 14027432081)) (node (lf 134706483601589) (lf 1108015258960576620) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 5973155865) (lf 116561319460892) (lf 5973155865) (lf 5973155865)) (node (lf 4362543129) (lf 7896161310237346398232) (lf 4362543129) (lf 4362543129)) (node (lf 761939) (lf 918839882334961728) (lf 761939) (lf 761939)) (node (lf 141304224555201) (lf 1153018271562596372) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 548869) (lf 3293449) (lf 8707800033984021921814) (lf 548869)) (node (lf 4093878293) (lf 918821190502998046) (lf 4093878293) (lf 4093878293)) (node (lf 1548467) (lf 12080021532) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 9298122900026426048596) (lf 1663131) (lf 1663131))) (node (node (lf 1188963496369373188) (lf 3375425) (lf 9076897063737167347768) (lf 1188963496369373188)) (node (lf 1035927981531652258) (lf 117653516173347) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 614467) (lf 95668115193886) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 882790749048438804) (lf 1990851) (lf 1990851))) (node (node (lf 783705509597364358) (lf 3457393) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 96218744414351) (lf 819750799357165614) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947084) (lf 123156980039726) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590573) (lf 1071957876786708536) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 47832447049751) (lf 783715955561054232) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702859460773) (lf 116558433779736) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762974726246480931749908) (lf 7896071250339426730030) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986913369) (lf 828737104132898824) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 1335443) (lf 3440925) (lf 9002947946860493013028) (lf 1335443)) (node (lf 999886538786652302) (lf 12214255651) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094074909) (lf 963864884028997660) (lf 4094074909) (lf 4094074909)) (node (lf 14832804045) (lf 792718755695558664) (lf 14832804045) (lf 14832804045))) (node (node (lf 2885804043) (lf 3260743) (lf 9003056057440805912656) (lf 2885804043)) (node (lf 59926672416805) (lf 918817896531591192) (lf 59926672416805) (lf 59926672416805)) (node (lf 117111747289221) (lf 6641611579735509680158) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 936833944711200790) (lf 15638241445) (lf 15638241445))) (node (node (lf 7674638247921714299016) (lf 3473789) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 4362477613) (lf 1008906381753581622) (lf 4362477613) (lf 4362477613)) (node (lf 8707854109071898132676) (lf 116561923440716) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976913) (lf 1062958374113345606) (lf 7449976913) (lf 7449976913))) (node (node (lf 118208171532435) (lf 963853888912908312) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407855638) (lf 7822203197156533583896) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106488855) (lf 8265006135112823734324) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007723) (lf 828739303156154380) (lf 1007723) (lf 1007723)))) (node (node (node (lf 11074084997) (lf 3309863) (lf 9002839867066505691184) (lf 11074084997)) (node (lf 1297089473536049176) (lf 918828892922937388) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 4228309039) (lf 954862082686615580) (lf 4228309039) (lf 4228309039)) (node (lf 1826975) (lf 747682759690207244) (lf 1826975) (lf 1826975))) (node (node (lf 9887797121270128132100) (lf 3539285) (lf 9076897090125446414440) (lf 9887797121270128132100)) (node (lf 103915728511117) (lf 117657408552988) (lf 103915728511117) (lf 103915728511117)) (node (lf 15637995657) (lf 7527091324072197799966) (lf 15637995657) (lf 15637995657)) (node (lf 16040927463) (lf 1044925283906158628) (lf 16040927463) (lf 16040927463))) (node (node (lf 15944596496403) (lf 94567664214060) (lf 15944596496403) (lf 15944596496403)) (node (lf 7717969971) (lf 711652306021744664) (lf 7717969971) (lf 7717969971)) (node (lf 100949364644900102929465414) (lf 9297969755648862617644) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16443662515) (lf 134150821412952) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677910025) (lf 107214463729692) (lf 1677910025) (lf 1677910025)) (node (lf 9076653869361651826838) (lf 7822284261949826400280) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 8265006136212335362102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249001663) (lf 9076861010750892507148) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 4764852231) (lf 3506485) (lf 8707800052675719594040) (lf 4764852231)) (node (lf 125906229436549) (lf 918839882200670272) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362543153) (lf 112155421147164) (lf 4362543153) (lf 4362543153)) (node (lf 827427) (lf 747682759824424974) (lf 827427) (lf 827427))) (node (node (lf 43432789794827) (lf 3318163) (lf 43432789794827) (lf 43432789794827)) (node (lf 61026184060967) (lf 11678122030) (lf 61026184060967) (lf 61026184060967)) (node (lf 13758980235) (lf 1008893184392675358) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 140748629696550) (lf 15906726091) (lf 15906726091))) (node (node (lf 117110136316053) (lf 123156242235488) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568025198314593337380) (lf 6641539518842936737816) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728595) (lf 9298167914032467279916) (lf 1728595) (lf 1728595)) (node (lf 134705544077493) (lf 140753461534830) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 101715094462601) (lf 123158389325852) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719513) (lf 9298122867041077215256) (lf 106115288719513) (lf 106115288719513)) (node (lf 778315) (lf 954868679756595264) (lf 778315) (lf 778315)) (node (lf 3195139) (lf 882786896731209748) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195149) (lf 7674593222366639472676) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 954852741804097566) (lf 1302559) (lf 1302559)) (node (lf 1564843) (lf 639004) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 85221681618958) (lf 6510321741) (lf 6510321741))) (node (node (lf 145137145552902) (lf 3506497) (lf 8781695121958818873412) (lf 145137145552902)) (node (lf 1400875) (lf 963886874261880899) (lf 1400875) (lf 1400875)) (node (lf 1663171) (lf 112160789856286) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 1044920335634071572) (lf 7852597349) (lf 7852597349))) (node (node (lf 79724190736521) (lf 3375481) (lf 79724190736521) (lf 79724190736521)) (node (lf 131404458746023) (lf 1008901983707070510) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886871749) (lf 123157382692916) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413930598572) (lf 891820488761327684) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 84023517546408279848181766) (lf 864780748853870616) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9002857885867424759972) (lf 6420241640352802766872) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 7896161322331974303790) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986683961) (lf 8781587002582412951560) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 872488965) (lf 3440927) (lf 8781695104366632828964) (lf 872488965)) (node (lf 2080612377) (lf 13691543628) (lf 2080612377) (lf 2080612377)) (node (lf 8389107741) (lf 819750793317302300) (lf 8389107741) (lf 8389107741)) (node (lf 6510338135) (lf 936833943771676680) (lf 6510338135) (lf 6510338135))) (node (node (lf 11476770955) (lf 3391821) (lf 9076861048134287851600) (lf 11476770955)) (node (lf 90673421238059478307651620) (lf 1008889889079164952) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 47834057990151) (lf 783713201815928862) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443547845) (lf 1098963531296833558) (lf 16443547845) (lf 16443547845))) (node (node (lf 1204243) (lf 89620399390744) (lf 1204243) (lf 1204243)) (node (lf 106114751783057) (lf 954868683783176256) (lf 106114751783057) (lf 106114751783057)) (node (lf 8707854107422429315212) (lf 15033172046) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449747505) (lf 140750777180230) (lf 7449747505) (lf 7449747505))) (node (node (lf 118209782210711) (lf 1135014318682636312) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015777091735) (lf 6715425574329711493144) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426780905495) (lf 963869282075787316) (lf 65426780905495) (lf 65426780905495)) (node (lf 14020088513050675216444) (lf 882782498684698636) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13221601413) (lf 3457325) (lf 8560226095687728234544) (lf 13221601413)) (node (lf 1351843) (lf 864786796906020910) (lf 1351843) (lf 1351843)) (node (lf 12953575599) (lf 864791188308672540) (lf 12953575599) (lf 12953575599)) (node (lf 6510321745) (lf 891797947766325260) (lf 6510321745) (lf 6510321745))) (node (node (lf 95117487743109) (lf 3473751) (lf 1153052362329145452) (lf 95117487743109)) (node (lf 130303739076749) (lf 774706006990356510) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638077577) (lf 7527136360068471586846) (lf 15638077577) (lf 15638077577)) (node (lf 16577847527) (lf 1107975678689460260) (lf 16577847527) (lf 16577847527))) (node (node (lf 46731190542357) (lf 100066498052150) (lf 46731190542357) (lf 46731190542357)) (node (lf 16308953267) (lf 810731499300290584) (lf 16308953267) (lf 16308953267)) (node (lf 100949364644899552838074382) (lf 7822284272944942678060) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1108019665060905138) (lf 1071984265065775208) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 48929945346057) (lf 107215269134364) (lf 48929945346057) (lf 48929945346057)) (node (lf 31339772813337) (lf 918817892102406168) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288983) (lf 9298077847537477845046) (lf 6510288983) (lf 6510288983)) (node (lf 16577847487) (lf 8707655914397899292686) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 9597689991) (lf 3424567) (lf 1044936275599753272) (lf 9597689991)) (node (lf 1026919682161262724) (lf 107215269249088) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 141300197744817) (lf 1135019264605519900) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892581) (lf 936833944174329870) (lf 1892581) (lf 1892581))) (node (node (lf 9961593097067773902854) (lf 3473761) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 61026049777679) (lf 13691387980) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388921925) (lf 8265105202209998159902) (lf 44535388921925) (lf 44535388921925)) (node (lf 15772246187) (lf 936845489918836784) (lf 15772246187) (lf 15772246187))) (node (node (lf 954862087250813074) (lf 83565232750616) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 101716973740181) (lf 711652309242986520) (lf 101716973740181) (lf 101716973740181)) (node (lf 14295916691) (lf 7822230230848925761582) (lf 14295916691) (lf 14295916691)) (node (lf 1103514964915290292) (lf 8781280757807751200776) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 101165338640532) (lf 10940039198) (lf 101165338640532) (lf 101165338640532)) (node (lf 101717040857240) (lf 783713199668314140) (lf 101717040857240) (lf 101717040857240)) (node (lf 1007691) (lf 9298167925027583557696) (lf 1007691) (lf 1007691)) (node (lf 3326211) (lf 8707800032884510294036) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335429) (lf 3244303) (lf 8781478931584518651940) (lf 1335429)) (node (lf 6375596047) (lf 1134996726899245086) (lf 6375596047) (lf 6375596047)) (node (lf 1400987) (lf 16912449564) (lf 1400987) (lf 1400987)) (node (lf 8389369941) (lf 129752774959212) (lf 8389369941) (lf 8389369941))) (node (node (lf 10268778631) (lf 3195205) (lf 9076861042636729712710) (lf 10268778631)) (node (lf 11611234443) (lf 83572547616792) (lf 11611234443) (lf 11611234443)) (node (lf 11953868503918561476612) (lf 123155906297886) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7315693637) (lf 1098963531162615828) (lf 7315693637) (lf 7315693637))) (node (node (lf 114908697059465) (lf 3506553) (lf 114908697059465) (lf 114908697059465)) (node (lf 8781442908838841073806) (lf 98965710815284) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724033677) (lf 123157516910646) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 1062957274601717828) (lf 1957999) (lf 1957999))) (node (node (lf 118207768879251) (lf 918841536568459288) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424645268) (lf 7822194189957278826520) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098995421161226388) (lf 9298122879135705120814) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7047159865) (lf 666609716570521612) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 1409392645) (lf 3244321) (lf 8781478932684030279718) (lf 1409392645)) (node (lf 6509813785) (lf 14362632278) (lf 6509813785) (lf 6509813785)) (node (lf 12685058221) (lf 954858784151683100) (lf 12685058221) (lf 12685058221)) (node (lf 6376054815) (lf 1071941932593037320) (lf 6376054815) (lf 6376054815))) (node (node (lf 1155085) (lf 3408207) (lf 140753058463832) (lf 1155085)) (node (lf 97318390292621) (lf 94567664025628) (lf 97318390292621) (lf 97318390292621)) (node (lf 15503909063) (lf 9297942726354516951070) (lf 15503909063) (lf 15503909063)) (node (lf 7449944167) (lf 792723704772952100) (lf 7449944167) (lf 7449944167))) (node (node (lf 82814444134824463330082835) (lf 9664225308) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 97318457409680) (lf 954875280852942924) (lf 97318457409680) (lf 97318457409680)) (node (lf 44535523106831) (lf 123159664394326) (lf 44535523106831) (lf 44535523106831)) (node (lf 7047094321) (lf 1062963871671484496) (lf 7047094321) (lf 7047094321))) (node (node (lf 7896026205551489900690) (lf 1335324) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 100617327796375) (lf 9297969744653746339864) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038389123694614) (lf 8265096207105371308084) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304224719037) (lf 8707800028486463782924) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 7231862348606289805445) (lf 3457327) (lf 1062946276331159600) (lf 7231862348606289805445)) (node (lf 1351717) (lf 107214061289518) (lf 1351717) (lf 1351717)) (node (lf 12819292319) (lf 963870381587218460) (lf 12819292319) (lf 12819292319)) (node (lf 141302345474257) (lf 1062934733606715404) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 774698310208405636) (lf 3277145) (lf 1153056760912593012) (lf 774698310208405636)) (node (lf 8707655931444491223180) (lf 864777999537930270) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 127556637982856) (lf 9298023791147809767454) (lf 127556637982856) (lf 127556637982856)) (node (lf 16577781927) (lf 891803996086911014) (lf 16577781927) (lf 16577781927))) (node (node (lf 83418980732527781374738436) (lf 112159850332227) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 64325255864371) (lf 83568118431768) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510223439) (lf 7896125292435443646508) (lf 6510223439) (lf 6510223439)) (node (lf 7852433461) (lf 1071986464089030764) (lf 7852433461) (lf 7852433461))) (node (node (lf 31337759285257) (lf 5235040284) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825655833) (lf 954846689524039704) (lf 3825655833) (lf 3825655833)) (node (lf 5973385241) (lf 7896161326730020814902) (lf 5973385241) (lf 5973385241)) (node (lf 135255903944894) (lf 7674584206371291693076) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 10134610055) (lf 3277113) (lf 8707908139066776682552) (lf 10134610055)) (node (lf 56628540203047) (lf 1008913531800387648) (lf 56628540203047) (lf 56628540203047)) (node (lf 141300197695665) (lf 138546787237916) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876131) (lf 1071941932995690510) (lf 1876131) (lf 1876131))) (node (node (lf 96216999387275) (lf 3162467) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318524510375) (lf 15033565280) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928820162629) (lf 112161729380396) (lf 59928820162629) (lf 59928820162629)) (node (lf 8389501005) (lf 1071953478740197424) (lf 8389501005) (lf 8389501005))) (node (node (lf 1237015) (lf 734173610880778264) (lf 1237015) (lf 1237015)) (node (lf 134702322573461) (lf 9297870665461944008728) (lf 134702322573461) (lf 134702322573461)) (node (lf 48933972369477) (lf 7084369475098456277038) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986667575) (lf 8707529810309797806088) (lf 7986667575) (lf 7986667575))) (node (node (lf 237595) (lf 878296495940796446) (lf 237595) (lf 237595)) (node (lf 499763) (lf 918821190502694940) (lf 499763) (lf 499763)) (node (lf 1810643) (lf 9298113888429124780108) (lf 1810643) (lf 1810643)) (node (lf 3482023) (lf 1062930883168370708) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 90117) (lf 3211529) (lf 7674584207470803320854) (lf 90117)) (node (lf 1269907) (lf 864777994370547742) (lf 1269907) (lf 1269907)) (node (lf 417835) (lf 1134993975837704220) (lf 417835) (lf 417835)) (node (lf 1826971) (lf 1008923970718318670) (lf 1826971) (lf 1826971))) (node (node (lf 13356032135) (lf 3506491) (lf 9003074058645175894072) (lf 13356032135)) (node (lf 100617059360903) (lf 954875276826345539) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620096901296) (lf 1135024762163740700) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1990891) (lf 738675560972320788) (lf 1990891) (lf 1990891))) (node (node (lf 96217938911367) (lf 3375473) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403519221927) (lf 954857688666898476) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928551661581) (lf 11677581358) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639725) (lf 891813891691561016) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 30238650327059) (lf 13087473688) (lf 30238650327059) (lf 30238650327059)) (node (lf 134702591025317) (lf 105563317338136) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632900) (lf 7527136368864564609070) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577650871) (lf 7674584199774221926408) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1597575) (lf 3162391) (lf 8560226089090658467876) (lf 1597575)) (node (lf 105014031999119) (lf 13087653934) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362575901) (lf 918828887084204060) (lf 4362575901) (lf 4362575901)) (node (lf 15101305045) (lf 698140414741495816) (lf 15101305045) (lf 15101305045))) (node (node (lf 684626317392527492) (lf 3162439) (lf 1107999865461997648) (lf 684626317392527492)) (node (lf 1417261) (lf 810731505474502680) (lf 1417261) (lf 1417261)) (node (lf 14295801989) (lf 7822194193255813709854) (lf 14295801989) (lf 14295801989)) (node (lf 15906709733) (lf 792718756635082774) (lf 15906709733) (lf 15906709733))) (node (node (lf 114910844559497) (lf 3391869) (lf 114910844559497) (lf 114910844559497)) (node (lf 35737416622125) (lf 918834389206007862) (lf 35737416622125) (lf 35737416622125)) (node (lf 121509793800333) (lf 123158187999296) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 936857584546742342) (lf 16040911023) (lf 16040911023))) (node (node (lf 118207768879239) (lf 954846689523949592) (lf 118207768879239) (lf 118207768879239)) (node (lf 30239992635415) (lf 7084333434206809341976) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106587159) (lf 9297978767246163886132) (lf 48934106587159) (lf 48934106587159)) (node (lf 1693417238545760312) (lf 792710506137124876) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 4630814725) (lf 3326245) (lf 9076861025044543668262) (lf 4630814725)) (node (lf 6510092313) (lf 783720904101576748) (lf 6510092313) (lf 6510092313)) (node (lf 4362592311) (lf 864790088797028380) (lf 4362592311) (lf 4362592311)) (node (lf 15101321375) (lf 698139315498287116) (lf 15101321375) (lf 15101321375))) (node (node (lf 42334217805837) (lf 3244369) (lf 140753998102616) (lf 42334217805837)) (node (lf 103915728511141) (lf 112159850332188) (lf 103915728511141) (lf 103915728511141)) (node (lf 13356277897) (lf 7896017198347805163550) (lf 13356277897) (lf 13356277897)) (node (lf 7986798663) (lf 936838892849070116) (lf 7986798663) (lf 7986798663))) (node (node (lf 14161436819) (lf 1335440) (lf 14161436819) (lf 14161436819)) (node (lf 3691421747) (lf 138548129792078) (lf 3691421747) (lf 3691421747)) (node (lf 61029271330887) (lf 810742496161595436) (lf 61029271330887) (lf 61029271330887)) (node (lf 111830139851395719213236274) (lf 127551604064344) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1677910037) (lf 107213926793244) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651925158) (lf 9297978751853001097240) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553951382) (lf 864791189248278582) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153060608667254972) (lf 1098955282677694476) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 4764803079) (lf 3375413) (lf 8781532985775163473976) (lf 4764803079)) (node (lf 99517413499013) (lf 954862087988478004) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 963875879145439260) (lf 1581121) (lf 1581121)) (node (lf 140752589652176) (lf 698139315632504846) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 918828891648401540) (lf 3490139) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941189349415) (lf 1008893187614048286) (lf 26941189349415) (lf 26941189349415)) (node (lf 7181279307) (lf 9298077834343338311710) (lf 7181279307) (lf 7181279307)) (node (lf 7449976939) (lf 1071947981182058534) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136283283) (lf 116561319952468) (lf 117110136283283) (lf 117110136283283)) (node (lf 64325255864357) (lf 86871619387416) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085556881) (lf 7896161321232462676012) (lf 123709085556881) (lf 123709085556881)) (node (lf 139104664461525) (lf 140753327317100) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 48932092846089) (lf 117653516083228) (lf 48932092846089) (lf 48932092846089)) (node (lf 11511056563710617616408) (lf 8265096191712208519192) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 761931) (lf 7822338327135587500096) (lf 761931) (lf 761931)) (node (lf 141304157438144) (lf 828743701202665492) (lf 141304157438144) (lf 141304157438144))))) (node (node (node (node (lf 90119) (lf 3326217) (lf 8781587010278994346006) (lf 90119)) (node (lf 6241361941) (lf 918841536971112478) (lf 6241361941) (lf 6241361941)) (node (lf 1548459) (lf 12214255644) (lf 1548459) (lf 1548459)) (node (lf 999920077649821850) (lf 9298167936022699835476) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 1188963496369373188) (lf 3408193) (lf 936856480538820676) (lf 1188963496369373188)) (node (lf 1035923583015338118) (lf 117653516173379) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 680003) (lf 98966650126366) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 891797948303196180) (lf 1990819) (lf 1990819))) (node (node (lf 783713206245908618) (lf 3482023) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 131403384971431) (lf 864786795630952494) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939107644646129676) (lf 100067638165556) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307497500845) (lf 1098979474550980664) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 84022336846697872777953286) (lf 783709902542848024) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 134702859460757) (lf 117657945423896) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762974726248130400518164) (lf 8265006131814288850990) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986913337) (lf 8781478916191355863048) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1597587) (lf 3490077) (lf 9076734923155465437220) (lf 1597587)) (node (lf 999903581552459926) (lf 12215148598) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8389107765) (lf 1008900880973791260) (lf 8389107765) (lf 8389107765)) (node (lf 16980353237) (lf 828747552714588168) (lf 16980353237) (lf 16980353237))) (node (node (lf 5033287691) (lf 3293511) (lf 9076843033735778336848) (lf 5033287691)) (node (lf 59926672416781) (lf 83572548026392) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412670172895966150788) (lf 6715398556030482104350) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443613413) (lf 1044920335768289302) (lf 16443613413) (lf 16443613413))) (node (node (lf 936845489248256140) (lf 3506557) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1369129474381430828) (lf 1135007171320184886) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8117504253868195217548) (lf 123158993305676) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976881) (lf 1071965573368102982) (lf 7449976881) (lf 7449976881))) (node (node (lf 118209782145171) (lf 1008895936929988632) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107957927) (lf 7895990173451506008088) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426915254295) (lf 918833285265195060) (lf 65426915254295) (lf 65426915254295)) (node (lf 2072701) (lf 8560117989505461846028) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221568645) (lf 3326247) (lf 1153022671488221232) (lf 13221568645)) (node (lf 1297089473536032792) (lf 918841537910636588) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 4228309023) (lf 963869282075574300) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 792718755963994124) (lf 1843297) (lf 1843297))) (node (node (lf 9887797121271134789636) (lf 3359063) (lf 1153055660595642472) (lf 9887797121271134789636)) (node (lf 130304007577741) (lf 123154966773788) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638077637) (lf 819741998834958366) (lf 15638077637) (lf 15638077637)) (node (lf 16577798375) (lf 1062939682415673380) (lf 16577798375) (lf 16577798375))) (node (node (lf 46731190509587) (lf 95668451541038) (lf 46731190509587) (lf 46731190509587)) (node (lf 12282405043) (lf 10200776728) (lf 12282405043) (lf 12282405043)) (node (lf 100948774286038799349235726) (lf 7527091331768779194412) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577880275) (lf 135250333057112) (lf 16577880275) (lf 16577880275))) (node (node (lf 3825410071) (lf 107214597963804) (lf 3825410071) (lf 3825410071)) (node (lf 9076653868811560468630) (lf 7896071238244798824472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 7822338321638029361206) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248936159) (lf 1153051256375050252) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 2617434119) (lf 3522869) (lf 8781587028970692018232) (lf 2617434119)) (node (lf 810742502000967812) (lf 918841539252813888) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 11806208975238779568176) (lf 954875276826345500) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843843) (lf 792718756098211854) (lf 843843) (lf 843843))) (node (node (lf 43433863536651) (lf 3375457) (lf 43433863536651) (lf 43433863536651)) (node (lf 61026184060943) (lf 12080775220) (lf 61026184060943) (lf 61026184060943)) (node (lf 15772246155) (lf 1134993975838097438) (lf 15772246155) (lf 15772246155)) (node (lf 15906726059) (lf 828759098861748272) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136283269) (lf 138549405024380) (lf 117110136283269) (lf 117110136283269)) (node (lf 93091568025198314593337364) (lf 6715326495137909162008) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 6715425586424339398702) (lf 5839167571) (lf 5839167571)) (node (lf 1135041812513980628) (lf 1108019659154571380) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 101715094446217) (lf 138549404860444) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288703129) (lf 9298167903037351002136) (lf 106115288703129) (lf 106115288703129)) (node (lf 778267) (lf 963875879145553984) (lf 778267) (lf 778267)) (node (lf 3219847) (lf 8781532965983954173972) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1106053) (lf 3244301) (lf 7674638258362913259556) (lf 1106053)) (node (lf 2080563215) (lf 954849988058832926) (lf 2080563215) (lf 2080563215)) (node (lf 1564827) (lf 14227767324) (lf 1564827) (lf 1564827)) (node (lf 8389402717) (lf 90170356359204) (lf 8389402717) (lf 8389402717))) (node (node (lf 145137145552900) (lf 3522881) (lf 9003074065242245660740) (lf 145137145552900)) (node (lf 3154485291) (lf 1008922875703066708) (lf 3154485291) (lf 3154485291)) (node (lf 1728707) (lf 10603839518) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 1062934734143586324) (lf 7047258181) (lf 7047258181))) (node (node (lf 97316511015053) (lf 3408249) (lf 97316511015053) (lf 97316511015053)) (node (lf 131403384938639) (lf 1135002773273673774) (lf 131403384938639) (lf 131403384938639)) (node (lf 112713566560397) (lf 138550545711156) (lf 112713566560397) (lf 112713566560397)) (node (lf 1067481769849749676) (lf 936856485035114564) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 84023517546408279781031942) (lf 864774695835664408) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002857885867424759956) (lf 7084324427007554584600) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653364932) (lf 8265096203806836424750) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852597337) (lf 1062924286098604040) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 1409359877) (lf 3473695) (lf 9003074047650059616292) (lf 1409359877)) (node (lf 4362330141) (lf 13691805772) (lf 4362330141) (lf 4362330141)) (node (lf 12953559221) (lf 864786790262095900) (lf 12953559221) (lf 12953559221)) (node (lf 6510338127) (lf 85221278679048) (lf 6510338127) (lf 6510338127))) (node (node (lf 11476787339) (lf 3457357) (lf 1153051260938453072) (lf 11476787339)) (node (lf 90673421238059478307651596) (lf 1134990678645768216) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12027664488512300269574) (lf 7822203200455068467230) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16443547813) (lf 1107970730551590934) (lf 16443547813) (lf 16443547813))) (node (node (lf 1543675923) (lf 83572547936280) (lf 1543675923) (lf 1543675923)) (node (lf 106114751766673) (lf 1008911879311720512) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854109071898083468) (lf 16912449614) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315726417) (lf 114359611883600) (lf 7315726417) (lf 7315726417))) (node (node (lf 118209782145159) (lf 89620801110044) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107859607) (lf 7084360455804573614104) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151174) (lf 1008905279020580916) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14020088513050138345532) (lf 9076680866765797359628) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 11074183301) (lf 3506477) (lf 8707800048277673082928) (lf 11074183301)) (node (lf 1368227) (lf 918829992434565166) (lf 1368227) (lf 1368227)) (node (lf 12953575583) (lf 918834384642424860) (lf 12953575583) (lf 12953575583)) (node (lf 6510288977) (lf 936833944040112140) (lf 6510288977) (lf 6510288977))) (node (node (lf 112709673787525) (lf 3490135) (lf 9076897092324469669996) (lf 112709673787525)) (node (lf 130304812884109) (lf 783713206245113886) (lf 130304812884109) (lf 130304812884109)) (node (lf 127557309087940) (lf 864777995108745246) (lf 127557309087940) (lf 127557309087940)) (node (lf 16040911047) (lf 140748495478820) (lf 16040911047) (lf 16040911047))) (node (node (lf 46732801155093) (lf 105564056191040) (lf 46732801155093) (lf 46732801155093)) (node (lf 8929043885775664726162) (lf 819738698689249304) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712209) (lf 7896071249239915102252) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 1099005862830047336) (lf 2007157) (lf 2007157))) (node (node (lf 1677893641) (lf 112155286855708) (lf 1677893641) (lf 1677893641)) (node (lf 3825655861) (lf 7822338305145354944536) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348761) (lf 954863182198456374) (lf 53332287348761) (lf 53332287348761)) (node (lf 140753999085758) (lf 9076861011850404134926) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 10134560903) (lf 3506487) (lf 1062950674377670712) (lf 10134560903)) (node (lf 8412526040113556504708) (lf 954868679756505152) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557171377) (lf 116553870327836) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925349) (lf 85221681332238) (lf 1925349) (lf 1925349))) (node (node (lf 9961593105863866925062) (lf 3490145) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 91277957943850287122169894) (lf 1179726) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535388921869) (lf 9298122870339612098590) (lf 44535388921869) (lf 44535388921869)) (node (lf 1071986469458493610) (lf 96767425839152) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7822230218758660702340) (lf 89620398440472) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702591025331) (lf 7822131139562495524888) (lf 134702591025331) (lf 134702591025331)) (node (lf 14430134419) (lf 7896017207143898185774) (lf 14430134419) (lf 14430134419)) (node (lf 1135041811574325428) (lf 5534689829625983565832) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 101165338640520) (lf 10603749406) (lf 101165338640520) (lf 101165338640520)) (node (lf 105565532897432) (lf 810734797835190300) (lf 105565532897432) (lf 105565532897432)) (node (lf 614427) (lf 1008918473160114252) (lf 614427) (lf 614427)) (node (lf 3350935) (lf 8781587009179482718228) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3424531) (lf 7674728330355460833316) (lf 1597573)) (node (lf 34636696838159) (lf 1134993975838007326) (lf 34636696838159) (lf 34636696838159)) (node (lf 855787295240175770) (lf 783720896249823260) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6241820701) (lf 130852286586990) (lf 6241820701) (lf 6241820701))) (node (node (lf 84122371432581) (lf 3227973) (lf 1044949469739286608) (lf 84122371432581)) (node (lf 15772000427) (lf 711652313672171544) (lf 15772000427) (lf 15772000427)) (node (lf 11953940561512599404548) (lf 138549069316126) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315693605) (lf 1098959681194197012) (lf 7315693605) (lf 7315693605))) (node (node (lf 114910844559503) (lf 3539321) (lf 114910844559503) (lf 114910844559503)) (node (lf 8781505959783715651726) (lf 954862086713409588) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306960662733) (lf 112163071557696) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449960527) (lf 1071964473856475204) (lf 7449960527) (lf 7449960527))) (node (node (lf 87421443301511) (lf 89620398850072) (lf 87421443301511) (lf 87421443301511)) (node (lf 1499191) (lf 7895981166252251250712) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 9298167915131978907694) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693418338862825560) (lf 8707529812508821061644) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 2483134469) (lf 3178789) (lf 8560181054193896308774) (lf 2483134469)) (node (lf 6510092319) (lf 15033720928) (lf 6510092319) (lf 6510092319)) (node (lf 16980091061) (lf 963865983540641820) (lf 16980091061) (lf 16980091061)) (node (lf 6375989279) (lf 1098963530357309448) (lf 6375989279) (lf 6375989279))) (node (node (lf 24740957888523) (lf 3440975) (lf 1099008059235991640) (lf 24740957888523)) (node (lf 130304007577771) (lf 95667175669788) (lf 130304007577771) (lf 130304007577771)) (node (lf 14430036103) (lf 7084360459103108497438) (lf 14430036103) (lf 14430036103)) (node (lf 7047274567) (lf 828752501791981604) (lf 7047274567) (lf 7047274567))) (node (node (lf 10134659219) (lf 13087408156) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544912) (lf 1008918476381487180) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232238784527) (lf 138553498501216) (lf 52232238784527) (lf 52232238784527)) (node (lf 1657385143260479568) (lf 1071971070926241872) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 7896026202252887867526) (lf 548892) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135801968418983) (lf 7084369463003828371480) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164759) (lf 8265105214304626065460) (lf 135804116164759) (lf 135804116164759)) (node (lf 141304224653533) (lf 8781587004781436207116) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1105927) (lf 3506479) (lf 8781713125362212110384) (lf 1105927)) (node (lf 10773132750418740527108) (lf 963865983540813870) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1564855) (lf 1135007169977434140) (lf 1564855) (lf 1564855)) (node (lf 123709958095056) (lf 1071941932861472780) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 918813498284261508) (lf 3359067) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8707709976289488486540) (lf 918821195066474526) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 127557309087880) (lf 918821190637289502) (lf 127557309087880) (lf 127557309087880)) (node (lf 15503777959) (lf 936839992360697894) (lf 15503777959) (lf 15503777959))) (node (node (lf 83418980840614172431630340) (lf 10939924558) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 29140480991253) (lf 954846689523630104) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510223437) (lf 8265060173910305767468) (lf 6510223437) (lf 6510223437)) (node (lf 68727329169461) (lf 1099008061853302892) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 48929945329673) (lf 13086867484) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953542169) (lf 963853888912998424) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510288921) (lf 9298113876334496874550) (lf 6510288921) (lf 6510288921)) (node (lf 17249050849) (lf 738671708655091732) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 8781695115361749106744) (lf 11208351879)) (node (lf 10846928735012479320070) (lf 1135012670153392192) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 869299194305118384) (lf 963886874261880860) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925351) (lf 1098963530759962638) (lf 1925351) (lf 1925351))) (node (node (lf 87420906365063) (lf 3195235) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318524510351) (lf 16912613500) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535388872717) (lf 11543363628) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389500973) (lf 1098975076504469552) (lf 8389500973) (lf 8389500973))) (node (node (lf 17044108140563) (lf 878288798956634136) (lf 17044108140563) (lf 17044108140563)) (node (lf 103916265447589) (lf 94568200896536) (lf 103916265447589) (lf 103916265447589)) (node (lf 46734814781461) (lf 7822239238048180518958) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880279) (lf 8781316786604770230280) (lf 16577880279) (lf 16577880279))) (node (node (lf 253979) (lf 783715955963707422) (lf 253979) (lf 253979)) (node (lf 499755) (lf 86866653331484) (lf 499755) (lf 499755)) (node (lf 1810635) (lf 8265105227498765598796) (lf 1810635) (lf 1810635)) (node (lf 3514795) (lf 1098959680724205588) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3227913) (lf 8781478923887937257494) (lf 155653)) (node (lf 1269899) (lf 878307491057238046) (lf 1269899) (lf 1269899)) (node (lf 94905178124558540946620442) (lf 11543085084) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728715) (lf 1135030259721961550) (lf 1728715) (lf 1728715))) (node (node (lf 7305658333200028598407) (lf 3522875) (lf 9076861034940148318264) (lf 7305658333200028598407)) (node (lf 127005875364007) (lf 1135019264605519939) (lf 127005875364007) (lf 127005875364007)) (node (lf 565315) (lf 1135030259721961500) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 747682760227078164) (lf 1925315) (lf 1925315))) (node (node (lf 6420178585566483398790) (lf 3408241) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015240155279) (lf 1008900884195442732) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939109294114947140) (lf 116559910174766) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307900154029) (lf 1044936279022436408) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47830836371475) (lf 774708756306296856) (lf 47830836371475) (lf 47830836371475)) (node (lf 134702591025301) (lf 112160387203096) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762089264516544363790356) (lf 864786791201767470) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1112522164304265398) (lf 8781388844198808289288) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1204363) (lf 3277079) (lf 8707800041680603316260) (lf 1204363)) (node (lf 122606218043535) (lf 12080021539) (lf 122606218043535) (lf 122606218043535)) (node (lf 8389140541) (lf 94563234840604) (lf 8389140541) (lf 8389140541)) (node (lf 15101305037) (lf 738675560167014408) (lf 15101305037) (lf 15101305037))) (node (node (lf 1138699) (lf 3211591) (lf 8707908152260916215888) (lf 1138699)) (node (lf 24741897609229) (lf 819738704729260056) (lf 24741897609229) (lf 24741897609229)) (node (lf 15369543813) (lf 8264916051025648255006) (lf 15369543813) (lf 15369543813)) (node (lf 16443580645) (lf 828747553654112278) (lf 16443580645) (lf 16443580645))) (node (node (lf 792713258540826760) (lf 3416479) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 3288719405) (lf 100065222443062) (lf 3288719405) (lf 3288719405)) (node (lf 130305886822541) (lf 138551351017536) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407344877742) (lf 108862053744710) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118209782161559) (lf 954870333587488792) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638307581975) (lf 7527055291976643887128) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775720983) (lf 864790089736650804) (lf 52232775720983) (lf 52232775720983)) (node (lf 1024123) (lf 8707655913298387664908) (lf 1024123) (lf 1024123)))) (node (node (node (lf 9463472261) (lf 3162407) (lf 8707691961886615994416) (lf 9463472261)) (node (lf 1297071879068287000) (lf 878297596391964716) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 4362592303) (lf 918833285130780700) (lf 4362592303) (lf 4362592303)) (node (lf 1827031) (lf 698140415009931276) (lf 1827031) (lf 1827031))) (node (node (lf 9887652997285959254020) (lf 3391829) (lf 8781713156148537688168) (lf 9887652997285959254020)) (node (lf 97318390243469) (lf 9664315420) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638077639) (lf 8264952079822667284510) (lf 15638077639) (lf 15638077639)) (node (lf 7986798631) (lf 936838890701586468) (lf 7986798631) (lf 7986798631))) (node (node (lf 7748434236364146507923) (lf 1597584) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187603) (lf 1135023663994601556) (lf 3557187603) (lf 3557187603)) (node (lf 52232104501263) (lf 7896017206044386557996) (lf 52232104501263) (lf 52232104501263)) (node (lf 16577896691) (lf 129752774836312) (lf 16577896691) (lf 16577896691))) (node (node (lf 13745439023113) (lf 95668450738204) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 7527136356769936703512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108003719927611542) (lf 7822284278442500816950) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1139544861982818492) (lf 9003056020057410568204) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1543626759) (lf 3391797) (lf 936849883469054008) (lf 1543626759)) (node (lf 125906229502117) (lf 1135006073083625524) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592313) (lf 1008911876090232860) (lf 4362592313) (lf 4362592313)) (node (lf 843877) (lf 698140415144149006) (lf 843877) (lf 843877))) (node (node (lf 1171471) (lf 3539291) (lf 1171471) (lf 1171471)) (node (lf 34637904994343) (lf 1134993977180651550) (lf 34637904994343) (lf 34637904994343)) (node (lf 5302214667) (lf 954849988058923038) (lf 5302214667) (lf 5302214667)) (node (lf 109412288176133265261412394) (lf 1098969578946330662) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 99516071190661) (lf 117658684096598) (lf 99516071190661) (lf 99516071190661)) (node (lf 64325255864341) (lf 6346391613663047041048) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101206673) (lf 8265105209906579554348) (lf 15101206673) (lf 15101206673)) (node (lf 139104664461493) (lf 1099009161364930670) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 84122774184073) (lf 117660831105052) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288719541) (lf 9298113859841822457880) (lf 106115288719541) (lf 106115288719541)) (node (lf 761883) (lf 7896125303430559924288) (lf 761883) (lf 761883)) (node (lf 3162371) (lf 8781478922788425629716) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 155655) (lf 3490059) (lf 9076861016248450646038) (lf 155655)) (node (lf 33537050976269) (lf 89620801503262) (lf 33537050976269) (lf 33537050976269)) (node (lf 1548443) (lf 12885426204) (lf 1548443) (lf 1548443)) (node (lf 1810525) (lf 9298167937122211463254) (lf 1810525) (lf 1810525))) (node (node (lf 145136138895364) (lf 3440961) (lf 8781587035567761784900) (lf 145136138895364)) (node (lf 1035927981061849222) (lf 123156241842254) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1614019) (lf 100066161770526) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 936833944576983060) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 783713206245908614) (lf 3359091) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 131403384971407) (lf 95667175931950) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114897932) (lf 105565196386356) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127393965) (lf 1107986673805738040) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 84023517438318590189256710) (lf 810737553325326360) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 134702322458773) (lf 123155503644696) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470319301) (lf 8265060175009817395246) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986815065) (lf 8781532959386884407304) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 7158066364012550996100) (lf 3522845) (lf 1153035864822644772) (lf 7158066364012550996100)) (node (lf 999903581552459918) (lf 12886237248) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4094009373) (lf 1135001672419213340) (lf 4094009373) (lf 4094009373)) (node (lf 16980353229) (lf 882790748243132424) (lf 16980353229) (lf 16980353229))) (node (node (lf 80396297311661228071944203) (lf 3342663) (lf 8781713142954398154832) (lf 80396297311661228071944203)) (node (lf 33538124849165) (lf 954846693550620696) (lf 33538124849165) (lf 33538124849165)) (node (lf 1630279) (lf 7084333437505344225310) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 1062934734277804054) (lf 15906676933) (lf 15906676933))) (node (node (lf 936845489248256136) (lf 3539325) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 106114751783085) (lf 918839886764146752) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707800064226900869260) (lf 138552156323916) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449944145) (lf 1098987171132375110) (lf 7449944145) (lf 7449944145))) (node (node (lf 100615985488007) (lf 1134996726496591896) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107957911) (lf 8264925054926368129048) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426781003847) (lf 7896125296833490157620) (lf 65426781003847) (lf 65426781003847)) (node (lf 14020088513050675347548) (lf 8781478918390379118604) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 10000375941) (lf 3375405) (lf 9002893910262034235440) (lf 10000375941)) (node (lf 303139) (lf 94568939372588) (lf 303139) (lf 303139)) (node (lf 4228243487) (lf 1008905279020367900) (lf 4228243487) (lf 4228243487)) (node (lf 6510338129) (lf 828747552983023628) (lf 6510338129) (lf 6510338129))) (node (node (lf 95117487743115) (lf 3408215) (lf 1153056760107286632) (lf 95117487743115)) (node (lf 103915460010125) (lf 138548129792028) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027366537) (lf 8264961087021922041886) (lf 14027366537) (lf 14027366537)) (node (lf 15638257863) (lf 1071946881670430756) (lf 15638257863) (lf 15638257863))) (node (node (lf 46732801122323) (lf 107214061830190) (lf 46732801122323) (lf 46732801122323)) (node (lf 12148170899) (lf 774702701744455704) (lf 12148170899) (lf 12148170899)) (node (lf 100949364581849158054887438) (lf 8264961094718503436332) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16577880243) (lf 17180876888) (lf 16577880243) (lf 16577880243))) (node (node (lf 5972893719) (lf 105564055535644) (lf 5972893719) (lf 5972893719)) (node (lf 1515577) (lf 8265006119719660945432) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 7896125297933001785398) (lf 5973401685) (lf 5973401685)) (node (lf 17248936127) (lf 6125057700878335901710) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 4764917767) (lf 3359031) (lf 9002947957855609290808) (lf 4764917767)) (node (lf 1026919682631049378) (lf 105564055650368) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 106115691389105) (lf 963882476215304220) (lf 106115691389105) (lf 106115691389105)) (node (lf 843811) (lf 882790748645785614) (lf 843811) (lf 843811))) (node (node (lf 43433863667727) (lf 3408225) (lf 43433863667727) (lf 43433863667727)) (node (lf 25841409253391) (lf 12214992950) (lf 25841409253391) (lf 25841409253391)) (node (lf 1053954476615417994) (lf 8265096195010743402526) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943819) (lf 882802294390292528) (lf 16040943819) (lf 16040943819))) (node (node (lf 810731505810817156) (lf 138548129792067) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93091568025198314593222676) (lf 7084261376612771282968) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430150867) (lf 7084360467899201519662) (lf 14430150867) (lf 14430150867)) (node (lf 1135041812513980596) (lf 140753864188020) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 828746454143238280) (lf 138546787147804) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105565532897460) (lf 10603446300) (lf 105565532897460) (lf 105565532897460)) (node (lf 680011) (lf 1008911876090347584) (lf 680011) (lf 680011)) (node (lf 3252619) (lf 936830092259754004) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 3162383) (lf 792723700276658212) (lf 1138821)) (node (lf 6375596055) (lf 963859941058854942) (lf 6375596055) (lf 6375596055)) (node (lf 1466539) (lf 14362001436) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 91269867986982) (lf 6510321693) (lf 6510321693))) (node (node (lf 84122371432583) (lf 3547567) (lf 9076861041537218084932) (lf 84122371432583)) (node (lf 7181033515) (lf 1135023665269669972) (lf 7181033515) (lf 7181033515)) (node (lf 1613893) (lf 116558836432926) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 1071941933398343700) (lf 7047258149) (lf 7047258149))) (node (node (lf 114908697059469) (lf 3424633) (lf 114908697059469) (lf 114908697059469)) (node (lf 7010555477762724118670) (lf 864790094165835828) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130305886871693) (lf 105565330604086) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135037413930401964) (lf 107762542116932) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 87421443301523) (lf 878307490654584856) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002839869819446395028) (lf 7527046284777389129752) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 990909030104334484) (lf 9298113871936450363438) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7852597305) (lf 9003074032256896827400) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 2483101701) (lf 3490079) (lf 9076861023945032040484) (lf 2483101701)) (node (lf 6509813789) (lf 1335374) (lf 6509813789) (lf 6509813789)) (node (lf 12953559213) (lf 918829986595848220) (lf 12953559213) (lf 12953559213)) (node (lf 6510338079) (lf 1044920334828765192) (lf 6510338079) (lf 6510338079))) (node (node (lf 13624270987) (lf 3490125) (lf 1099005860212703320) (lf 13624270987)) (node (lf 90673421238057828838834188) (lf 86871082516508) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12027736546106338197510) (lf 7895990176750040891422) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369543845) (lf 140747891458070) (lf 15369543845) (lf 15369543845))) (node (node (lf 5570207763) (lf 107212585435160) (lf 5570207763) (lf 5570207763)) (node (lf 864788446912544912) (lf 1135012668878323776) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232238784583) (lf 123159530176596) (lf 52232238784583) (lf 52232238784583)) (node (lf 7315726385) (lf 114357464399952) (lf 7315726385) (lf 7315726385))) (node (node (lf 6715326495144419672198) (lf 86865915133980) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802102669479) (lf 7527082313574408159256) (lf 135802102669479) (lf 135802102669479)) (node (lf 103366625961301253300994070) (lf 1135006070466002996) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 114852565098911132447113276) (lf 936825694213242892) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13221666949) (lf 3359023) (lf 8781587024572645507120) (lf 13221666949)) (node (lf 1400995) (lf 918841538044854318) (lf 1400995) (lf 1400995)) (node (lf 1581247) (lf 100060793061404) (lf 1581247) (lf 1581247)) (node (lf 12986944728738600517712) (lf 85221547114508) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112711552868493) (lf 3539287) (lf 1153055660864077932) (lf 112711552868493)) (node (lf 6936768500368374268044) (lf 810734804009386014) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114362498449544) (lf 7896071241543333707806) (lf 114362498449544) (lf 114362498449544)) (node (lf 16040911015) (lf 792724804284579878) (lf 16040911015) (lf 16040911015))) (node (node (lf 46732801187861) (lf 105562780491840) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 864774695634042904) (lf 1482805) (lf 1482805)) (node (lf 53331750412365) (lf 8265006130714777223212) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389566549) (lf 1108013062084804712) (lf 8389566549) (lf 8389566549))) (node (node (lf 3825410069) (lf 112163272884252) (lf 3825410069) (lf 3825410069)) (node (lf 35737953558553) (lf 7896125281440327368728) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973401625) (lf 1008906378532208694) (lf 5973401625) (lf 5973401625)) (node (lf 140753998954686) (lf 675621313871790100) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 11208302727) (lf 3522871) (lf 1098979471933505592) (lf 11208302727)) (node (lf 1368103) (lf 963875879145463872) (lf 1368103) (lf 1368103)) (node (lf 141300197728441) (lf 117653516173340) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990885) (lf 1044920335231418382) (lf 1990885) (lf 1990885))) (node (node (lf 9961593105864873598982) (lf 3514795) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 91277957943850287122169870) (lf 14228258900) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 42336231399437) (lf 9298167906335885885470) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 1044931880975925296) (lf 1941613) (lf 1941613))) (node (node (lf 954862087049461892) (lf 83567380234264) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 99517816152213) (lf 7895918115857467949080) (lf 99517816152213) (lf 99517816152213)) (node (lf 8929188018558074372242) (lf 8264952088618760306734) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 6789068426640514777096) (lf 2023543) (lf 2023543))) (node (node (lf 101165338624136) (lf 13087522846) (lf 101165338624136) (lf 101165338624136)) (node (lf 105565532881048) (lf 819741997224149020) (lf 105565532881048) (lf 105565532881048)) (node (lf 104576584825608356753915930) (lf 7896161338824648720460) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3416479) (lf 9076734914359372414996) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138823) (lf 3522835) (lf 882795692824231972) (lf 1138823)) (node (lf 52228882882575) (lf 11544059948) (lf 52228882882575) (lf 52228882882575)) (node (lf 1548349) (lf 810742494416699420) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 698134917183275016) (lf 8389369933) (lf 8389369933))) (node (node (lf 9731907717) (lf 3260741) (lf 1062963868517204048) (lf 9731907717)) (node (lf 11745452171) (lf 10201727000) (lf 11745452171) (lf 11745452171)) (node (lf 11953940565910645915652) (lf 6641602572536254922782) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852564549) (lf 1107970730417373204) (lf 7852564549) (lf 7852564549))) (node (node (lf 97316510998665) (lf 3187075) (lf 97316510998665) (lf 97316510998665)) (node (lf 8781505959783715618958) (lf 1008905282241953844) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510062301325) (lf 12885540928) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449960495) (lf 1098986071620747332) (lf 7449960495) (lf 7449960495))) (node (node (lf 100615985504407) (lf 83568118751256) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339772796967) (lf 8264916047727113371672) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269653250196) (lf 7084369478396991160372) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1693418338862825528) (lf 7674584201973245181964) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 4630618117) (lf 3195173) (lf 936839987864404006) (lf 4630618117)) (node (lf 4362313753) (lf 15033172035) (lf 4362313753) (lf 4362313753)) (node (lf 16980091053) (lf 1008901980485435420) (lf 16980091053) (lf 16980091053)) (node (lf 12913153249393488019486) (lf 1107970729612066824) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 42333143932939) (lf 3457359) (lf 1108015258624950360) (lf 42333143932939)) (node (lf 95119232770189) (lf 98965710602268) (lf 95119232770189) (lf 95119232770189)) (node (lf 1035945575395639430) (lf 7527082316872943042590) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274535) (lf 882795697320525860) (lf 7047274535) (lf 7047274535))) (node (node (lf 12013707411) (lf 89620802043934) (lf 12013707411) (lf 12013707411)) (node (lf 105564995960976) (lf 1135019265948090444) (lf 105564995960976) (lf 105564995960976)) (node (lf 61028331806735) (lf 783720898397323308) (lf 61028331806735) (lf 61028331806735)) (node (lf 1657385143260282928) (lf 1107999867945271376) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 7896026205551489900678) (lf 1597468) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135801968418967) (lf 7527091320773662916632) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116066455) (lf 9298122882434240004148) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224653501) (lf 9076734909961325903884) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1006706695) (lf 3522863) (lf 9003074054247129382960) (lf 1006706695)) (node (lf 10773348927599370608674) (lf 1135002771931029550) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12819226783) (lf 918839882200645660) (lf 12819226783) (lf 12819226783)) (node (lf 140752589668572) (lf 1098963530625744908) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 7527046280383705464964) (lf 3391835) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 86871082909726) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 127557309071496) (lf 7822338308443889827870) (lf 127557309071496) (lf 127557309071496)) (node (lf 1908841) (lf 91269867700262) (lf 1908841) (lf 1908841))) (node (node (lf 83418980840616371656237060) (lf 9664315459) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 64324987412517) (lf 963853888912588824) (lf 64324987412517) (lf 64324987412517)) (node (lf 1513262256791076940) (lf 9298077842039919706156) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 139104664576213) (lf 1108015258624950299) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3825410057) (lf 116559171977244) (lf 3825410057) (lf 3825410057)) (node (lf 4362543157) (lf 1008889885857792024) (lf 4362543157) (lf 4362543157)) (node (lf 12691792317210438565912) (lf 9298122883533751631926) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 17249050817) (lf 747678907909849108) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 9003056044246666379320) (lf 13355835527)) (node (lf 10847144907794593103878) (lf 1135012667535679552) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1153027620231151800) (lf 1008922871206674460) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 1107970730014720014) (lf 1990887) (lf 1990887))) (node (node (lf 96216999387271) (lf 3309923) (lf 96216999387271) (lf 96216999387271)) (node (lf 131403519221931) (lf 810742500590780460) (lf 131403519221931) (lf 131403519221931)) (node (lf 51132727140365) (lf 123156845821996) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315497005) (lf 1107982275759226928) (lf 7315497005) (lf 7315497005))) (node (node (lf 30238650343447) (lf 10200834072) (lf 30238650343447) (lf 30238650343447)) (node (lf 103916265447573) (lf 95667712540696) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327403610181) (lf 7896026214343152943150) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880247) (lf 675614716802023432) (lf 16577880247) (lf 16577880247))) (node (node (lf 221203) (lf 810737553727979550) (lf 221203) (lf 221203)) (node (lf 516147) (lf 954849988058529820) (lf 516147) (lf 516147)) (node (lf 1810587) (lf 9298122895628379537484) (lf 1810587) (lf 1810587)) (node (lf 3547567) (lf 9003074038853966594068) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286725) (lf 3260681) (lf 8781532967083465801750) (lf 286725)) (node (lf 1946329101) (lf 918823944785068062) (lf 1946329101) (lf 1946329101)) (node (lf 1564861) (lf 11677319196) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 8265105231896812109908) (lf 1728667) (lf 1728667))) (node (node (lf 1122313) (lf 3350935) (lf 1153051259327840312) (lf 1122313)) (node (lf 819750800901554310) (lf 116553870327875) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 581699) (lf 94568603549726) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 792718756500865044) (lf 1925283) (lf 1925283))) (node (node (lf 711647915559436422) (lf 3441009) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 131403519221903) (lf 1135001673762045996) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827885064449117683724) (lf 117659421818926) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127590605) (lf 1062950677531951160) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 47832446984211) (lf 878296495538143256) (lf 47832446984211) (lf 47832446984211)) (node (lf 103915996881045) (lf 10201186328) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400632852) (lf 7822284274044454305838) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986913385) (lf 9002803816279254106120) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1335435) (lf 3391773) (lf 8781587017975575740452) (lf 1335435)) (node (lf 855771350710796430) (lf 12080930868) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094074925) (lf 954857684640038940) (lf 4094074925) (lf 4094074925)) (node (lf 16980386013) (lf 747682759421771784) (lf 16980386013) (lf 16980386013))) (node (node (lf 1006739467) (lf 3227975) (lf 8781695128555888640080) (lf 1006739467)) (node (lf 26941055082509) (lf 864774701003046936) (lf 26941055082509) (lf 26941055082509)) (node (lf 125908377247941) (lf 9297933719155262193694) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 891797948437413910) (lf 15638241477) (lf 15638241477))) (node (node (lf 936828446616682632) (lf 3441021) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362477615) (lf 954863186225037366) (lf 4362477615) (lf 4362477615)) (node (lf 130306960629901) (lf 13690847308) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449976937) (lf 1044943975603830854) (lf 7449976937) (lf 7449976937))) (node (node (lf 100615985488019) (lf 963859940656201752) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424633159703) (lf 783709903281045528) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254343) (lf 7896071253637961613364) (lf 65426915254343) (lf 65426915254343)) (node (lf 1007731) (lf 1153018271025725452) (lf 1007731) (lf 1007731)))) (node (node (node (lf 10000343173) (lf 3227943) (lf 8781478938181588418608) (lf 10000343173)) (node (lf 1297089471254331416) (lf 864785697394393132) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 4362592287) (lf 98961281417244) (lf 4362592287) (lf 4362592287)) (node (lf 14967038111) (lf 738675560435449868) (lf 14967038111) (lf 14967038111))) (node (node (lf 9887797112474035109892) (lf 3424597) (lf 9076861061328427384936) (lf 9887797112474035109892)) (node (lf 130304007577765) (lf 116557896908828) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027382921) (lf 9297969747952281223198) (lf 14027382921) (lf 14027382921)) (node (lf 6912794663) (lf 90170356072484) (lf 6912794663) (lf 6912794663))) (node (node (lf 1220629) (lf 94568939913260) (lf 1220629) (lf 1220629)) (node (lf 3691405331) (lf 1008923973939626070) (lf 3691405331) (lf 3691405331)) (node (lf 61028197523471) (lf 8264952087519248678956) (lf 61028197523471) (lf 61028197523471)) (node (lf 16443662547) (lf 130852286480472) (lf 16443662547) (lf 16443662547))) (node (node (lf 48929945346069) (lf 98966985670684) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076626847213796245654) (lf 864774696573861912) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553853078) (lf 7896071254737473241142) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17249001711) (lf 9003074034455920082956) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 2617368583) (lf 3424565) (lf 8560226100085774745656) (lf 2617368583)) (node (lf 125905692565637) (lf 864791194952532022) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362575921) (lf 1135012667535654940) (lf 4362575921) (lf 4362575921)) (node (lf 827459) (lf 738675560569667598) (lf 827459) (lf 827459))) (node (node (lf 25840603750411) (lf 3162463) (lf 25840603750411) (lf 25840603750411)) (node (lf 26941189316623) (lf 11543904300) (lf 26941189316623) (lf 26941189316623)) (node (lf 15772262603) (lf 963857187447881758) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 1107976778201088038) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108257235077) (lf 117657408553027) (lf 117108257235077) (lf 117108257235077)) (node (lf 64324987297813) (lf 6420178589958019465240) (lf 64324987297813) (lf 64324987297813)) (node (lf 123159329734800) (lf 9298122878036193493036) (lf 123159329734800) (lf 123159329734800)) (node (lf 139104664330421) (lf 1108016360619688046) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 101715094462613) (lf 123156241842204) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107974297) (lf 8265105198911463276568) (lf 101717107974297) (lf 101717107974297)) (node (lf 778323) (lf 8265060184905422045248) (lf 778323) (lf 778323)) (node (lf 3187075) (lf 9002839851673342902292) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 155659) (lf 3522827) (lf 1153051257046138902) (lf 155659)) (node (lf 85837127663780156267462668) (lf 107212987547678) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564851) (lf 13690830876) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 85221547401228) (lf 6510321749) (lf 6510321749))) (node (node (lf 1188963496369373188) (lf 3473729) (lf 9076734940747651481668) (lf 1188963496369373188)) (node (lf 8486322024707295297670) (lf 138546787237955) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630403) (lf 105563719991326) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 85222083985428) (lf 1876069) (lf 1876069))) (node (node (lf 783713206178758790) (lf 3252619) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105015105872015) (lf 954858788178526254) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323595) (lf 116560312827956) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135037413930598604) (lf 140749837656120) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 84023517546404981246148614) (lf 819744752580083736) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 6936804533563976614036) (lf 138548666662936) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134705007206597) (lf 1008901980485697582) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986815033) (lf 8707800026287440527368) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1089541) (lf 3359007) (lf 1062939679261392932) (lf 1089541)) (node (lf 8191210140077751713934) (lf 13087801408) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107757) (lf 810743593928343580) (lf 8389107757) (lf 8389107757)) (node (lf 1135030266232471756) (lf 891797947497889800) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 9597722763) (lf 3375437) (lf 9003074071839315427408) (lf 9597722763)) (node (lf 59926403915789) (lf 963853892805378072) (lf 59926403915789) (lf 59926403915789)) (node (lf 56630687948871) (lf 7527055295275178770462) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906676901) (lf 1071941933532561430) (lf 15906676901) (lf 15906676901))) (node (node (lf 936845489248239752) (lf 3383707) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 97318524526737) (lf 105562780581952) (lf 97318524526737) (lf 97318524526737)) (node (lf 8707854109071898132620) (lf 14362001486) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449944113) (lf 1107994370387132486) (lf 7449944113) (lf 7449944113))) (node (node (lf 118208171532423) (lf 1134990677303123992) (lf 118208171532423) (lf 118208171532423)) (node (lf 105015777091751) (lf 9297942723055982067736) (lf 105015777091751) (lf 105015777091751)) (node (lf 47834326425623) (lf 9298077846437966217268) (lf 47834326425623) (lf 47834326425623)) (node (lf 14020088513050675347516) (lf 9002839847275296391180) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11074117765) (lf 3391789) (lf 936845485422542896) (lf 11074117765)) (node (lf 319523) (lf 107213927071788) (lf 319523) (lf 319523)) (node (lf 12953575607) (lf 1135006070465789980) (lf 12953575607) (lf 12953575607)) (node (lf 6510321753) (lf 882790748511567884) (lf 6510321753) (lf 6510321753))) (node (node (lf 112709673787531) (lf 3424599) (lf 9076870070726705397868) (lf 112709673787531)) (node (lf 130304812884133) (lf 10604380190) (lf 130304812884133) (lf 130304812884133)) (node (lf 15637979273) (lf 9297978755151535980574) (lf 15637979273) (lf 15637979273)) (node (lf 15638257831) (lf 1098968479434702884) (lf 15638257831) (lf 15638257831))) (node (node (lf 29139004497941) (lf 98966986424372) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388627) (lf 783709901133414424) (lf 12282388627) (lf 12282388627)) (node (lf 100949364644900102929465358) (lf 7527136367765052981292) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16309182643) (lf 1062977065811017832) (lf 16309182643) (lf 16309182643))) (node (node (lf 31337759301641) (lf 105557613084700) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558581) (lf 9298023787849274884120) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106603545) (lf 8265060179407863906358) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577847519) (lf 7674584203072756809742) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 4765048839) (lf 3408183) (lf 9076734934150581715000) (lf 4765048839)) (node (lf 1026915284114751620) (lf 105558351306816) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 141300197744825) (lf 1008918473160097820) (lf 141300197744825) (lf 141300197744825)) (node (lf 106994141370981130044981282) (lf 891797947900542990) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9961448981879698046982) (lf 3440993) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 34637770711055) (lf 12886081600) (lf 34637770711055) (lf 34637770711055)) (node (lf 1679437) (lf 9298113863140357341214) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 891809493645049904) (lf 16040943787) (lf 16040943787))) (node (node (lf 954846693886673028) (lf 138551552508028) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101716973740197) (lf 7526983234382605828120) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309199059) (lf 810743595673223214) (lf 16309199059) (lf 16309199059)) (node (lf 1135041812513849524) (lf 140753998405750) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 84122707067016) (lf 138551552344092) (lf 84122707067016) (lf 84122707067016)) (node (lf 864792845495992472) (lf 774706000279355420) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1007699) (lf 7896161332227578953792) (lf 1007699) (lf 1007699)) (node (lf 3293443) (lf 8560226080294565445652) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3211535) (lf 7674674287159932289060) (lf 1204357)) (node (lf 4228112399) (lf 1008913529518686238) (lf 4228112399) (lf 4228112399)) (node (lf 1466523) (lf 15033171996) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 107762542403652) (lf 6241820749) (lf 6241820749))) (node (node (lf 9731907719) (lf 3178821) (lf 140750776631366) (lf 9731907719)) (node (lf 11745468587) (lf 1135024762163740739) (lf 11745468587) (lf 11745468587)) (node (lf 55531042086981) (lf 117658348077086) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852630117) (lf 1098959680723705876) (lf 7852630117) (lf 7852630117))) (node (node (lf 97316511015049) (lf 3449251) (lf 97316511015049) (lf 97316511015049)) (node (lf 8781505959783715651750) (lf 918833289694380084) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323589) (lf 117659958689846) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413527748780) (lf 1044942876092203076) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 100615582834835) (lf 918817891968114712) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857884217955877012) (lf 774702704026288152) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653364884) (lf 8265105211006091182126) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852466233) (lf 9076861008551869251592) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 4630585349) (lf 3211553) (lf 8707655927592038826022) (lf 4630585349)) (node (lf 4362330137) (lf 14228414548) (lf 4362330137) (lf 4362330137)) (node (lf 16980123837) (lf 95662746484764) (lf 16980123837) (lf 16980123837)) (node (lf 6376054863) (lf 1062934733338279944) (lf 6376054863) (lf 6376054863))) (node (node (lf 7453250302387237781643) (lf 3359055) (lf 1108013059601662040) (lf 7453250302387237781643)) (node (lf 97318390292645) (lf 1179676) (lf 97318390292645) (lf 97318390292645)) (node (lf 12027736550504384708614) (lf 8264925058224903012382) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892455) (lf 747687708499165220) (lf 1892455) (lf 1892455))) (node (node (lf 3422740499) (lf 10939924508) (lf 3422740499) (lf 3422740499)) (node (lf 105564995961004) (lf 112159850348620) (lf 105564995961004) (lf 105564995961004)) (node (lf 61028331806791) (lf 138552693194836) (lf 61028331806791) (lf 61028331806791)) (node (lf 7315529777) (lf 1044949473161969744) (lf 7315529777) (lf 7315529777))) (node (node (lf 7895918115861830975622) (lf 107212987154460) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802102669463) (lf 8264952076524132401176) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151126) (lf 7896161325630509187124) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141304224719085) (lf 8560226075896518934540) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221798021) (lf 3408175) (lf 9002947953457562779696) (lf 13221798021)) (node (lf 1466531) (lf 95662746656814) (lf 1466531) (lf 1466531)) (node (lf 12819292335) (lf 954863182198259740) (lf 12819292335) (lf 12819292335)) (node (lf 141302345490641) (lf 1044920335097200652) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 112711552835717) (lf 3178841) (lf 1153056760375722092) (lf 112711552835717)) (node (lf 8707709976289488486564) (lf 819742003264143390) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1044949476048404616) (lf 8265006123018195828766) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16577781959) (lf 882796796832153638) (lf 16577781959) (lf 16577781959))) (node (node (lf 83417800140907063963435012) (lf 112161125957708) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339638579237) (lf 918817891967795224) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436465229) (lf 7822338316140471222316) (lf 5436465229) (lf 5436465229)) (node (lf 8389566517) (lf 140753058881640) (lf 8389566517) (lf 8389566517))) (node (node (lf 5972893717) (lf 10939383836) (lf 5972893717) (lf 5972893717)) (node (lf 4362543159) (lf 9298077831044803428376) (lf 4362543159) (lf 4362543159)) (node (lf 6510288981) (lf 1135007169977630774) (lf 6510288981) (lf 6510288981)) (node (lf 140753462083774) (lf 8707538824106122330132) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 13355786375) (lf 3211577) (lf 1107986671322464312) (lf 13355786375)) (node (lf 30239724199943) (lf 1008911880586788928) (lf 30239724199943) (lf 30239724199943)) (node (lf 141300197728433) (lf 123151745400860) (lf 141300197728433) (lf 141300197728433)) (node (lf 1876163) (lf 1062934733740933134) (lf 1876163) (lf 1876163))) (node (node (lf 87420906365067) (lf 3539297) (lf 87420906365067) (lf 87420906365067)) (node (lf 91277957943849737030778894) (lf 14362476630) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132727140421) (lf 105564659515436) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315742797) (lf 1062946279485440048) (lf 7315742797) (lf 7315742797))) (node (node (lf 954862087250813060) (lf 107212584484888) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 134702322573477) (lf 8264852997332330070040) (lf 134702322573477) (lf 134702322573477)) (node (lf 1744981) (lf 9297969756748374245422) (lf 1744981) (lf 1744981)) (node (lf 7986896983) (lf 666607517547266056) (lf 7986896983) (lf 7986896983))) (node (node (lf 1269787) (lf 774708756708950046) (lf 1269787) (lf 1269787)) (node (lf 516157) (lf 864777994168942620) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 8265096220299510841420) (lf 1827037) (lf 1827037)) (node (lf 3449251) (lf 1044916484390453268) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204359) (lf 3195157) (lf 7674737337554715590692) (lf 1204359)) (node (lf 52231030431767) (lf 13087637548) (lf 52231030431767) (lf 52231030431767)) (node (lf 4362575925) (lf 819749693805658140) (lf 4362575925) (lf 4362575925)) (node (lf 6241755165) (lf 698136016694919176) (lf 6241755165) (lf 6241755165))) (node (node (lf 10268778629) (lf 3293509) (lf 1071971067906162768) (lf 10268778629)) (node (lf 15771984011) (lf 774702708455473176) (lf 15771984011) (lf 15771984011)) (node (lf 14295867589) (lf 7084324430306089467934) (lf 14295867589) (lf 14295867589)) (node (lf 7852564517) (lf 738675561106538518) (lf 7852564517) (lf 7852564517))) (node (node (lf 114908697043081) (lf 3219847) (lf 114908697043081) (lf 114908697043081)) (node (lf 8781505959233624260750) (lf 1135006071808557108) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323533) (lf 116561118134336) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449731119) (lf 1107993270875504708) (lf 7449731119) (lf 7449731119))) (node (node (lf 118208171548823) (lf 107212584894488) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772698647) (lf 9297933715856727310360) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 7896026217641687826484) (lf 1761367) (lf 1761367)) (node (lf 1693418338862694456) (lf 738667310608580620) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 2483200005) (lf 3227941) (lf 8781587019075087368230) (lf 2483200005)) (node (lf 6509797401) (lf 15033983072) (lf 6509797401) (lf 6509797401)) (node (lf 1135012671898681516) (lf 1135002771930857500) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15101321431) (lf 140747891343368) (lf 15101321431) (lf 15101321431))) (node (node (lf 42334217674763) (lf 3490127) (lf 1108019656671527000) (lf 42334217674763)) (node (lf 130303739125925) (lf 100065222246428) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027382981) (lf 810734799580200990) (lf 14027382981) (lf 14027382981)) (node (lf 7449927751) (lf 891802896575283236) (lf 7449927751) (lf 7449927751))) (node (node (lf 12013723795) (lf 86871082819614) (lf 12013723795) (lf 12013723795)) (node (lf 105564995944592) (lf 116557896908878) (lf 105564995944592) (lf 105564995944592)) (node (lf 61028197556295) (lf 8264925065921484406828) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657385142991847472) (lf 140751448268880) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 7896026205551422750854) (lf 94568939094044) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135801968320663) (lf 819738700300075032) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553951430) (lf 9298167918430513791028) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153060609204256956) (lf 1044912086343942156) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 1543577607) (lf 3244337) (lf 9076861030542101807152) (lf 1543577607)) (node (lf 10773348923200854310916) (lf 819754099167117364) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1564847) (lf 105558351282204) (lf 1564847) (lf 1564847)) (node (lf 1153045214564942032) (lf 1107970729880502284) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 918828891648401546) (lf 3440987) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8707709976289488437388) (lf 954849992085504030) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1663051) (lf 7896125284738862252062) (lf 1663051) (lf 1663051)) (node (lf 860261) (lf 1044926383417786406) (lf 860261) (lf 860261))) (node (node (lf 99516071190675) (lf 13087408206) (lf 99516071190675) (lf 99516071190675)) (node (lf 33538930286629) (lf 1008889885857382424) (lf 33538930286629) (lf 33538930286629)) (node (lf 15101206733) (lf 963864884029276204) (lf 15101206733) (lf 15101206733)) (node (lf 139104664576181) (lf 1108015261108060268) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5972893705) (lf 116553870237724) (lf 5972893705) (lf 5972893705)) (node (lf 3825639449) (lf 1134990677303214104) (lf 3825639449) (lf 3825639449)) (node (lf 778333) (lf 9298167919530025418806) (lf 778333) (lf 778333)) (node (lf 17248821441) (lf 9076590799171296296980) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11208417415) (lf 3440955) (lf 9076843020541638803512) (lf 11208417415)) (node (lf 10847144912192639614982) (lf 112161125417036) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1153027620231151792) (lf 1135023662652096540) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892547) (lf 140747891392526) (lf 1892547) (lf 1892547))) (node (node (lf 96217938927759) (lf 3359083) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015240155303) (lf 918828891647868972) (lf 105015240155303) (lf 105015240155303)) (node (lf 59928820162573) (lf 138550008840236) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792233005) (lf 140749300785200) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47830836387863) (lf 10939990040) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702859493557) (lf 98966247473176) (lf 134702859493557) (lf 134702859493557)) (node (lf 48933972254741) (lf 8264961095818015064110) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781975) (lf 8707538817509052563464) (lf 16577781975) (lf 16577781975))) (node (node (lf 221195) (lf 819744752982736926) (lf 221195) (lf 221195)) (node (lf 516139) (lf 963857187447488540) (lf 516139) (lf 516139)) (node (lf 1827027) (lf 9298167931624653324364) (lf 1827027) (lf 1827027)) (node (lf 3383707) (lf 9076861015148939018260) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p35627 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x160c7f6c927118f245c4634fdf8f4a43823a5c68d0e96182a2c6c64b0fc5032e35587b70e1e032c29087cb0cb616327eec32f1f632adc5778233159d163635587b70e1e1c4406585250f9a16342068419082e1f8c7f68fdd1fbe11ec163838f0b223ec27f6c49f0ee53fa636486e09fbf10d41c1847905a93f7621a832d236e464a7edcc110ab2305a7dec92f10f53ed6222846a922b249c3cf87f78fee24527d9c4250f5d149e30985269f631dac33e87249f43121424d4f99923a228a7a1c23516cd204e2fe86090a551fd6126825e8f5f1e943d747ed840e2ada3d6ca99153608cc553474784262b3a293c7a50f5914563d2842b0f5d09761b9841a81971aac3db870f0e221f2c3e387cd0196080c20685fd0c0e182432d852b0fc60b2c06b847b04ba1db43b9867d0b2a05b40f582d38dc2137212ec40d08f6181c2fe9123070a16543b5867d0dc217f4303859504ba0b4c79b878d1e790b4e32982d31e2e3fd474842d38ca61e347ef8ff51e3d09767998ef30e723d02065c7cd0f961aac3db87110e1e032c16585150a4e0b04169865b0c16106c3f1874708f60dcc3b640cb8f9a1f1c3e586ab0f6e1c3c38882a309de1d4c37a91b90cfa1a2c3a491bd0c1a189431487e30ee610d41aa90fd08360aec15f847b22460f341c283e50dc20a247d98fb501963fa47fb8f991fba3f6c349803d04b9032e06587a31e863efc48982070fea306449187ac8197032c1038fb11f423e7c349804104bb3edc127913704b9032e06587391f45032e01c80cb10261fb441f889b1f6e407412dc24d04b53ede242869309353ed67f6903d1f6a422c810824f007a081c12d80cb229620fa7d9cfb31f7a194c2eb85db1f6e3fbc847c20716b53ef65c685d91a693ece3c68fbd0ca63f7c0eb8ff516be081c7d94fdf8e723f7a7fac1d70afe2f8a7decfbd1fea423c10381d70afe2d6a8dec7cd0f96196c3f1843523771c9414b841aa3731edc355876b0eda18a421c865b0a561f8c3028595070a0de423d82bb083516363db86ab0a2214843e5860b0e8e16343b551b787060b528dac7470c1546ce1b08695007e09828d8c7670f8146be09d816ea35b118411551ab833e191c11740e38c9211843eb40df81be005407150ed88b243b28d4c629093e14aa8d3c6450f061f528d2c7630eba1a328d1c42f0dfe1eca8d0c8f311ea2242115c2010455467622a86410fbe1f5436884370c4e1f0c37381768a1b19048ce45078a0e178c286519f8c3a1be4870519d8fbe466e22a87d6906344f441851998c5a1f0a0bbc7c10f861d14355868c82e305c400b8176a32f003c00284fb018d120e12880490d660e0c13844818906101c24047eb80221fac3f451958b76182a8c8c0812321464e1969124a323123c2de84bd8dae12f28c7c45f0fb1463634a825ea2a3094c8c6410da2a21b6c247810d036212f28c6c3b30519163e2c6858f0c15462e12986cf0515462635286e0a30f1b5c3a283b70f090d461a8841aa30b18a429750ab86960f0a851c0550b2205ca837d0a320ca419c3c6906ea147428c84d87912155428e3cc878f2145460e09d81ba90f3240443c5181891a094402b802ca2ff15b4305438986ee0e2420d517d8d5a1484255517b923e207a8bcce790c1545de474889ea2eb247c41e48438e8a1e123f9c13d08350bfe3f98842816f081405b42f985fe0be420d48d9920223628b9c6d30db60c5a8b8c253051a1b3c36d84d8a2df188430a8d68a2db18d431d8d60a2d700940df48338ff220ca8b4d1471241459e36c828ca2cb094c1475163827e06d28b0c13b0369457e2af865a916f22dc49788eaa2bb05840b3802ca2b71a0c3b651598c5216528abc6d722ab123c25e5153891e1b6c25e515184a61b6c147514f8c4a157c295514d9136452e4878812a29321348a3c92f116d451644e8901104121ae3a2876a8ffb1ff44355143923e22628a0c6db0519232e47588bd925e232a3fcc7f91179213e492884ea27f437c47648d391ea234a89ec7f7119d44ee46988f510e544e64388917117544de44f88e9108144d621a911e9053219c48b8828a26708041028106a2631d5c21587b0a25f1b9c388512d90ce245c493512b852e0c5a894c7fb1255449e39e89098ff22422880c42d2201449621a847aa23310a488c512387d620aa890c25504ae106a88fc29705b5447621e870d0f8943c63d290f0a23707bc1b881f28fff1ffc43683a8a2331e9431087570f61445e22190f2904f24944135115a1f211aa889c141045521964928864a2231244249860aa21f0d0c1b5510d8b9a15ac2c3510b8ef2173431b91098ad616da883c4a900594416212844706521bec87d51038df60aca880c6210df61eca87fc34b21fb0a5c21c841aa1f71e941ee875708d61ebc87cd0df111524163d2842f0df61cf448189050ffe1fd445b89230f66177c86e50f78ef243d6235885591121ffc42a886d08070bd420183a8a1e70d0c1d450f18c421ec2877c16903e943b6100819d045543ae41d88f9923a2112085c10b003a0432449c7fd112521763fe885c8fcf1f9c47c866e90b3242c42c50e9925e2152873c13b00594396100822ca1c715b42cb50e18e7a1ecc48290df924a248a417c92f105d20d647a8834a1bb178c2a7482b886611ea3fdc7fb1055436e341867b040208ac0cf819d0f09) (ReplayFast.packedGroup 6 0x49e61db83f286e30df41b8841a8743093c1d051e785c208448f352778e9a106a93ac6e10d4e1352939c301231549c633f8681005949be1d6841aa4c30b840845231890e0e9c9079251246222aa34bc6c7090e0e6c1db92512006212c2d48887115a12da24dd0230d2e126a15dc2fb057602cc150522b8d1e494a371c06324851a5e34b92610dc61a3c3704697a04a1a6480d84c1203e1a5c371c6cb24551a5e03190250d2e40a481092471016221c456924320561d14371524783be0002371c6670cca202c404888711d222b442484b7248e167c2d486e3202149ae0e8805f24d549b636686e0a4d700dc934c7bd24cf46e404552658b220e143b8521980c6121c2d484b7114622a448e89011002209490c5235a46a0fca931c0af0226042292bc6750dc1126e811849b24ae498636686c58d461b821d0c6c50741024e37387128123117c20d400181220004049525f876a0a3292ec6e70e49496e2cf85a92006460e0f39182a4af408c24d86a32456495636586e0a447488c387524b8d46494a82ac7450f6e1daa371c785077e400a24dd023204a1b8c810925520220184925901724b6200c48f889924ae130480d8485006e127424d87bd0afe41542bb850320523f648158f9d070a0e9c026900303ce47aa82ac48520a9496e046803724b5495e030824f1006202448f88e91132212413f866b0d8a40ac260901b20ab00dc24e87bd0afe415481483851fb1492e810806103c60244401891f11322024474884900c21e44816902b24960e6c1cf925d0b7a400a925c24f04fe1b049255255a0421b341299255202e0a341da902b0d9a1e2492b525d8d9a1e14260874520364964814525b8982406a8dcd1b91131496601b87bca0ab00dc24e87bd0aee40a43529054a4ab40843cb925520511b8e3719022a4af462481452558d4a494e36786e0a4a3093c363827ea49f1b3c8a8524984a60a328e9c4610c921f528e2c24f039e0e7c8e280908dc7407c03190252042492480b86e32022094c3679151051a400c1da81d12056024481e92428dc7408480f8063090e1b1c91591d32492405c1db86cb00c6077c3718090a49b0b9c13e524980c6121c0f187910f2e0244816902b2052202c40486cb0e8a221c47488ad1092491c8089249077e400c2d484b70d7e492e3e39026a493121c3c287c70b3e409c35f84b6a48f121c12786c704fe12dc1cd859f0f09474e80185a903a2474c25b48fb85c2043a371c6c7049e121c401880b1012247c44388e911f622b442484b704fa167c17086e2a457407c81080632056490c451891d100248aa3a0c8ab246209f2371c7850d061d04392866f0dc6409a922d0270f8e40b2921c4870d86169c25b524188c248fe324822a80130744047902d101223a442487270012409a91ec2c90572106a91dd143114948e61789026a46f221c456523588f240b2919c7850da21432918c8e9109148be0e081eb20423f642d48133242148163008528801348543e3902a800f01fc8088081203e1b1c03c8fcf00060004003800905ce481413e82111096221c45684b70b3e169c0dc922d876e40aa915c1df012148a6164909aa44f0ba413e52258e22488e341876a8f7b121434e857d0939171e3de841a8b8b17142ff85c6a44315b42e1521f8e8a1ac4346521d8afe127290dd20f0732063a90cc18f000a023a90bc1c9011d48561d39208a4271e643c99017070a40a2908c487096e06341ccc3991151483e36185b1096d0f264748808878f0f1c20783c881bb011408880dca41b0194109818ca41715b42cc51b3849a46ca904c24f23ed481e22a9122a40b093c173827d01de480e4239201921e20628ffc017002606d28fec013036d47ee127827d23f3470c04751f78d7a01ac13f4399920220921cac39908120e528fac62323e718fc32d5141810645020dec5f708b61f520dcc1bd003e06e28f8c251009e09aa3b9c13b02d91dbe311865a8e2f1dcc33a876e8e2b1c5c3398714a3df24a4428c90b10a147b614982f4a1531ad4139492385ea248c4928856a13702bc06c506d8e8a1db2834c7450d621db27dfd1e11f5d0a3e22c845d051d3ebe320865a9f57115c1e04fa99f7e3ea47d78faaa0cf419c835872720d13f16356912e9f7f3f147e187951f7d3f163cc87971f893ebe3c98faea0cb4194854909b0f2e419a12fc24d00760abc12f5065a0da42843ca9064a0db1e643c9906ca3d704ec0b951e9815e04228f3c0af0209037605780dca0ab1d143b85051a0a6415439390509f7b10147de8920a2270804889860aa3cb1f7c33051e382120a6405782dca3c3123431186250955198e21a845508fd198633185f70cc122162028895110921c648b8870a3bf190c32d51dd815e036a8edc20501b547660578106a3af095414c802ca3ab1f1c3a851d3a07a0242870c06321c10e861d0827ea3a3114423d51cf85c21c9285fc6c72113121c25a5077a1121e543c99076a11342243cc90be9fbb0cb47ee51cd8696106a838c78b0f1241c28e5c40d08320b528e4c05502dd471e12986d50d1940ee03080632075471613f91c391f220028e0c2e7161946fe8df8b1f0eaa2c6a8dfc7570eb22d128dec08d107b20f48dcc91f1005217e487885ea36f1f2c30550e1890e12d4845c08d207b228c80ec91d10013fde55b8235159d3fd62ac8af29fdf)) (q (ReplayFast.packedGroup 6 0x226440f90271012406c0ad87272049056e35890550f6e15dc834835502b5202624286932439127693a84b50b3e40847c18007203e121c35d8063096e2294451891f123a2264400879320524a447ec80070f1a40ac92b901b0d2600dc04785d9093912d693a90211f06001c3c68793205640a481692ab2022093c35e8061255a400c1db88430f8e1b5c813901f0e82121c7e7807923063f64948880b1012221c47488ad109212d438f827ca55b001c3c6902b0f2640a4955901100c207449569291011e3f6401b925720354ab600392ab20221af44058809110e23a4456884924120e6c42186d7203e4a062439280a5571b641da8842a4eb49d481051e9860247a2954c02502e94a9e0419152a54b1604375c485093909fe127827e85771bac15d52a38876106a950c47907e51d06127914505e21d0294fc6d124b94a76443880b00014a6e3559054a52b4a540035297a4324a5293ad275000d49ae129926aa283001c1299141076a4a563c6902aa52300cc0ed808ea50316a425b52758f32405a913c24f244d233e2fa88cf122e237a935c3b32281499635e924ca4bf0134016525b80fa455292bc74524731ac493252358db2497a90cd219000d48be374860aa03b074c0474815a03a2052916c6e70f6e1c3a90cd02d0f8e1cbc813520b90020002811c133038e063a454c91d10292096012810e8fd3003c0c5422d925e21ec2024007a04608b400380771f06020480186cd20421fa43704191849e0b9c00091c304f5001e116805b2046407c2439281000e01cc03a8071200640447e786c706fa482c81085a9096e22a44808825042607340c8839b2469482e03a901100e23f3c80982e70d8e01cc801902123f3073494a48458266071c3e8c57f0082056a1bec213245d001e811822d25023e0c9169011203e1b1c9059219000e404c3e8807900b6004c00f81d31fb20df491a43b18cf61b821bec39b07620eb41be83e502d90df67e786c7049e3b0c1fa837d08362114140884b110e22b48a290270d920bf43778724908b3b0c170833d066e48f4093400780f23f3c02d924d108a2474400808d000e40823e8d21900f23f3c905901f245a40443638f832502016c81091f92026495c451891d100240847c1901f011600dc80d86a7205a11e41f98fe924721f4292bd021203e490c92b51f980f23f3c02d800723f24936127924ca4333e0c80181c9245a400c808901f0d8e408490c8f82a417070480f8f832502016c92d807903ce3f3c8108fd90066022c4058887115a490c905525ba45a40448018f83203e1b1c81081c1243348641d39257a05649163659274a4771b2c92b52378a8e4a348a2522d8d9e49d290dc7250d061e12905d145248a40aa8e7c6a30125451635f85472111206634187248fd31a9c352901b24d640a23e7c6c72389126e8a29292845b126c7c19023099208b22cec253228116662cc85f90b3908b680f849b1f06408c94087cf03821fa4801924f2022133c810901b045a028c02381d71fb108b6363806f0382121c04e81d71fb204ec40c84b7114a247c44c822d1f3a00f43de9029070a1dca116c06f1d86047408890131f9e0b9c3e883f3045a06d23f4c1cd20411f3e811849b1f064a0480f84cf2042406c3e787e903d2028c00b80471fb215fc5568819155e482c2b686a50b2a17dc46bd2550b7d20662cf85a7245a06ea3f4d02109363e0c80f8487200601b42d48819049e1b1c25b88a5123e22643f4881f11ae028c0178047008a3f647ce81330afe00440ac80bd0931235e2d4848700da12dc451891d11ae229448f881f03d648bc7ec8133008215fc0ac82350bb9206680f9021200616a4036902309363e0c2439011246e094c367828d03d60e6c1da8fd9205604cc90d47cfa046126c7c1901f2502133c80d9021014220647ce803d252e493c80886c72476404c08b9291204e1b2437086730d4a40a43de91cf0f9d48ee92790110d8e01bc7ce803d090e4a6c1f8929d070a496c81484b724761ef294ecf9d1fb2081c5a5529b80de0edc3e8902b05d2490c81388a5123e22643de902925331a947f45297a046126c7c1901f2502133c80d88191f3a00f404e80a12042121c801806d0b5248dc36384b7114a22a448f89011132207c41287bd20524a4c7ec838507e20e6c0c7813102d94a4e01e81330afe081c0ac5237a03e408480185a92046404412986cf051a0ed42e28b8a9033407c94080a1099e406c8108ec3023a04448098fcf00d24a4c80886c705ce4a5480187cf0fa20fc41f9835510323f6409d9161045b06ec3238453045920660348487008215fc3de9029246e12dc45288a3114e247c48e890f103e235c40c815b02ba1774007823501dd48de2cf85a720561b2c42147d18d8e093c1cd83b7050240ac425923724851f3e363824f1f9e01a42438ec3113e225c474891d1092228c14090bf096e490c1cd85470b3e40ac81381b90fa21f3c116529580d2121c2d48213096e4844453800f121e206407752939f9e408480f8ec304a61b3c8a8828d20060ed41d785a9042617141138b74a52301bc08e81171f3a3f3c053854705e24a3e844928d81e64a2e90088a6a5034a0480b52898dc24a1e3398724a50b181430085bea4af495c3c2528385c20ce2940d0210f221e5c815902924ff1b2c8c4527d923a208a93dc2fb0835) (ReplayFast.packedGroup 6 0xd2c1c751938f721c5a8c6c5910955461e1758b0ca2fb19ec38740f580ca03d28b3c6c924b9453634c80a7007a0aac064914d1f411d1e3a38fd915f1458e3518fe881eb084c07a51518afe12628a2c5a9168145063478fe8a263116c20d4f9d890a019c1278f9ca23b11e419f511795623f6454d5103875a06ea880c3850b2543fe02391aea1e31b4c8aa502d8ca640b285fc6230b292dde0338b76955f176c2e88aaea15306143f5507188c241a632490e491d31b9c4744f9d814e00f47ce4ec1807a3b0282ac69d0dd540b65b18fd9171940ae173892496d7084c5b5502988a6089a7cecf9d1d814086844901fa51603c280dc6651f41405e31485950c0a14aa809c64904514046300865aa00701d448e4fd98c8608a27e7cebf0c153f3627d8fa09f3b004444b4ec580ce4992761c6bd04f93b0627d8fb6923f247c40f4b7790f61b1c173891e925f190c872492581e6480c13e491f915a0dfc13e491d8606245e36a828a921f2f345bb823316bd24360369210921701848fd49018f4a467a147c201051d1d0635f874081971b9c06548ff885e440a140c0450501062e038818a91fb017493248f580c24932479c113245123a6246921e91cf01bc91848e5890e483a471c78720e12386126918c91bf1e948d148dda33a14323dac7a50f6909861268260841f07e41074499890a126246dc3cf222d08860fd822084f7093c13d44b7890e12da13ec24f04f9230e3d29100912b1e9489847b18f4a1ec2259c48709651ece3d287b28273225409c40ad912a02b243ac89510e920b644a882c90ff23d443f47e591ea1f9245fc8f511e522d647a88be910f23d445a47f1910e1fc2405c88710151fbe47487ee915723a445548b3921622ca406c9171019219e48b886690fb249443e480f924a203a458c92511611d0e49787428dcb24bc3724881925e2202436c92f10d9228e48788c29073243c41c4811923e204231ec91d0c79004648e80108e8724343a146e591fe1b92337c8fd0cdd18f6473863c8beb23942fa489f91be17d2441c8e10be9220646d85f490ff238c2fa487d91ba17d2202c8830809207643f840490372204202480f90fa101209cc81d0271203640d8138815b203c05647e5901a02b2008c7e500211fbe3f780108fe31fc4008489d8f6e1aac912487b8d8e01bc425c539211121160349144904701bc928482184a242a212fc69b04bd207e03790be8b4b08048d545a388a2464a2bac48d22f913b603f9150828b080c0a242a184aa0a82145c25305150a261298288897b1244276427384a209ca138c25104e109b6128826c84df0944137428784a60a1a255c48d09550d4e12b83528937124c2ba426b84a209aa114c201045108be100822e844f080411343a5886243c2187c07f103d0c2603f924e8577095415d430580f649ca16fc45b234d0896316911c82b301a40378fcc800f0b7c003901f060a01bc808825300d23f3c004815900e63b0c11288a3202e0ecc14380ff061e0c248b1841b07e210cc1f9437d805a19fc1454225800e407c182806f202200240ac8073103e0b7c0348fcf014600540838109044a0c4c8c742df82b200240f4927485b306540164007800e4082140c11d0145001e0ac80070f321e343c99017205640a42de918684170de420d415982b249d2104c2d908160b7a0acd02100120564425929482b3400c81081cd2042001c0ac929720250566801901124ea05647ec820906f9062e08b80a282b301ac18280090986406c2429021079a001c35e824f1d8a3b04099857f204e010444f8897113a23a448e890110921f944118821002221140ac820b1f9e02a41d2828101ce062a1d2c42907460e94202887b125e218c3c98368841701ac18280090986406c12780072042409c44f88e9109247dc0358305001240841048077074e40ac10592192025082e00481170936028a104c00700d60c1400484c3203612148108077091e1af41278ec51d8207ac0508fd9026615fc8138041113e225c44e88e9123a240442487e510462084008929302b202947ce820b0412168c7e785a5205a0e9c25e902aa05b01ac127828123ce062a2d2c59f031a084408345a380d6084c90680ab0152062c2d285a307460e947c1c5f5080a3e0c471449b8012012c022902d2036126c7ce502d8012001c017804b1012406a813c04110114096373870e86fb408400387992426405c1be902c9147228c003502388ae43fa7c1c8f511051a5e1aa8172860b407c0048007060a40843cc878d202e40ac81681eb1096404434b8f82909701d424e439984262d8a1bfc88710950df623c83f4860b001c80f86bb00123b0c7ec927520421e343c9902b205240b41cc87c71f06409c0f4872f2006404c1be84791f9e0fb408b837f06e60cf4182927a8733001c35d848707360edc80185a920460e6425b4f83800e1f1c813872f2542404a063c207018d055e1038156918b045c08348a38f32408244cc6d10dce1a3240fc253077e459a147c253051e089a25ac253076a1b64144428d84a60a3414583ab05f11276129923482b7249446240099f06207c8088061103e404424e9275096a40847c180070f1a1e4c8159029205a16f43a2900302b63f649099257203600dc00490250d561edc3b6481f893a49d48a0902082b707440038033252204cc401891f0f8e))) (q (q (ReplayFast.packedGroup 6 0x425412c905f1f92082429682a709f62e5241bd095007e42f4002905f00e6228c8018fc90222047c7e990b10ca6407c842846903c2408441b8877049208448f58fff03ca45828f5c0430d4248d41b082ff91420bfc13051618ee645841aa839b07c5408602186a1228645d491a86eb04c23ffc2bb8355243247aa80fd0b1203e410c935830909a5407e002905f0e722ddc80f90c6a007001482f88a300861a8485e82a70fea21048bb92350dd63ffc2bb81e5235d228e12c803f217a001482f8047008a026c7ff8fc904120a9c0eb8b7a807f42f4002905f204240d490890bd2006408445190c7206a00fc350921e807f228c863903500e600fc267921d212a04ec0218fff245648d201fc8a3218e40d41aa923103ca3ffc01f8261108245dc90f92358afe1baa918c0730145487603984cf212a010c90e922b91420bfc13080a3243307940f49218a43f133c84a521d80861bac2bb857f1ffe07940b95219a10a0d847ff48a3a06a228c002905f242300bc0258047008a42547ff8fc90afe483e1539116a043400c85e80492042431c451c79911464212810c0492006408484c8073000a417c7af8b410d52410c26890b123ce3fa48675021800a408482f520d859a09aa8f4c071098613242639095218e484485851a78e5e431a8cbc72f20bd445e35087f5226e1baa801c00520be400c84c90218992131c7ec90c6a00742f480684ad234d3f6639c90b096831b3c3549249051609c4811826e83171ad413840dd886a11ec20882da8073131484c400581ba3f4c01c90432006433c0c59099108a22948a180051ffe2d0426884cd218e42f48139094968300e48219003219e42c45a084cf0e8d3e7635a826e9683062c06e80392086400c7e990cf213221144529143000a3ffc84a8041217a134c2bf922b0dd51d1e39690c6831700e48219003219e01d40028fff01ba3f4c36d859d05160b8426184c9098e425485e90c72162409c29e889711521e6484283b301ea403201cc0051ffe03747e990bd0e8e048c08e90b11f92075c103865300722d0484c807703152d06053806710f614e445288a71022480441c80c501e6092c15182e108c60cda3a3d0bd000a3ffc06e8fd30e8e431c2679095008215fc26884c92162426443d88a522861bac24c868f0d4213ec81a8fc900922436162826e914701cc0f480a28e8f42f445187468fdb3f243f68ffe914703747e980051ffe228c81a920d2179228e85e8067007e228c8d988e1210a0a8c2e2833e91471af441d88f904fa0b843cc833d210a171623c90d68abb098481a437f85460b14470903480d31e548424005a17a011c002900d00e6079405180dd1fa6011c002900d03ca157484c806900e6048c08e90b11f9214e4053837f2086400c8678845114e480407982e10e5a462c863437f814e14e4034813b03ca01cc363887b114e22b4900837f01e208440da839b04fd157603980a3024604748588fc90ca6062e85880dd1fa6130c2649095218e3b0427d82811136410c45190030aba14f48674005831642c400284d1218d00165a090990b5205e42e2818b2162048c06e8fd30426073435d806d121a22940029143099a42543498fa109de159c7ec921d16e92d060c584c72161062e06e8fd31682431c7ce818b203d3e7606e8fd3042604747e480a71f3a407e26490989f3b019429c85a9203e12ca5a0c0dd1fa6084c0328b41023a3f240538f9d213214e435d90209f3b154c06e8f9d2086400c39690ce9f3b01dc26182809683194c06e8fd3042607340bc921d222d062e0bc84ad0a7216a42e28b4081bb045c85e818b1ffe3e7486383052086133c84a80410afe037400a8049206a1a8403884c90dd6483c84c4f9da17a045c9099085232e40347ce9095098642648d3c5c5234d3e760c58fff23d23f2401c81170d26409c06e88a100920bfc86b8f9d2069465e0c58fff23d23f2401c811700e207a4051804b0092425481a8693204e228417f90d71f3b1fd468bc47905460cfa0c5c11700e2011c05181eb01ba421484a84cf0f32431a06ec11700e2062c8cb90c7060a410c26484d1213242f47ce80af2356225c06e8fff03ca40342e285a924320f341e3839f1a2d0376020857f09321bac27786a101ba0b1481a4f9da16212547ce5197a17a47a490f91972161487e90f84c72131487e0c586bb243e3e64036900d03d21d1a907d1ab112d47a68f4920f216148a63ca90d2a44b0b1406c51e9815e045c0388045098e133484c9095217a487c8d591e92085487e08b8071112e409c7ff80a3243b1e6490cc1eb2109484e3cc90bca41f01c49075211a32e483e39c905f0e5a433c1839262a32f154c24a8fc90a5a13ec39c905f022e2bc27cecfc90a5a13ec5784281a16242f439c905f05021d1e3cc90848d2f010c37582610aee1a5a140cfd3217a42c414081e90142194c3a3900c8503425485e90b105023f2429686531f3a13ec7608b851a56226c330914b08f2465c11e8d1aa41b120c901c79321a547ee39690b0a3ef200c400917511f209843fa827d04fe109c1ad82930892203c437c86f075114ce03092908a5b14b42fd8532a3cf1b1c03782e90a6e247a8a8c04122a146ae363806f11f2498413e516586261b548b249178626245a036c06d2501469e2d48af6a3470fa423d519f80d22114175928ca33b) (ReplayFast.packedGroup 6 0x49ec07a52afa416421495280051f2e0174956c80101194a960028f97005e00d401990351ffe4a863549295870209c2905c0051f2e433c94a8037212a42f40f1920b1f32211494bc4c121314a560028f97219e017493a88011f3221149469098a5271b0447a51c586c64712946c0ab20be433c2628731216149ee29e8547007242c293ac005011a3e5a92fc4ef241b1a847d051e38d8200c494951c58d3e0982055d20d206a497c0028f9701563f2401891c5219e0234401914324e6478c84a52738d423f32906d1f10d9a483292fd0b1098a483684c90cf0d7e00147cb80ab1f9200c48e2808d21c220042a388f91fa60c1490651f18d521b828f1c4c12132247e35f80312515227e27386f285930d2c1e240ab800a3e5c055802f006a47c481a40ab851a47140028f9724be410c0558801011d02ae86786c1123e42140558121238a23e444f827d201a0b8417883391fa60b14164807923c5497e055828d238a433c0028f97060a3f4c04788011f32211401c51c5800a3e5c030805d20860c147e9491f81560a340028f97217a247c0178051009e013484a90351ffe1a8491a88a11016023c0318038923f02ac85e828d219e00147cb891f1ffe00cc8e284cb098a425484c857f00c61afc5c4808f0b32200435288f91f321b8484486cf241b1c7c93d51c5923e00147cb8fff006602ac1468121219e07bc26283092132410c0318741011e3f4c40080af00f246aa8b8c57f222d247e05590bd051a04840028f97153a079c806891f058a40d401a80051f2e017c055828d219e131484c86bf011e40f4036491f824249d419c909b01b2037c23683e9003a02c428c9171063d0a360028f9703be42f2055d0b1219e00147cb80ab210a0a3482186cf060a3f4c02e853d217a078c00088031002450c7cc88a9108a4264041918b05c203cc001918921a61ef440ac4c121290a3686780051f2e0184360828d1fa614f4178827d108e4804079800325290a3686786c105190cd6170891e851b044c84280051f2e077454e8945128602bc0028f9700c242148e28001201a200403c88f904fa0b8408281f5032a497a055c5c52162433c0028f971ebe02ac16282c9206a00d419a90430d9e0c14184828d1fa6403484c920322c10cd60028f97216202ac1629035006a0a8c86780610d8202340028f9700c200d4401880122ea23e412d827f06aa49ca055c0ab102a48c49068335208548c60028f97005e00d41379034866b433c36080051f2e018494a8fd302260cd490fc2e1031d23ce42483c90119205605590cf000a3e5c7af86710d5240d401a928d21320a3482192951fa6044c19f428d81060a32055d0cf000a3e5c055921f206a00d4946909911e6410c182830901063f4c806918b2462017429e82e1011e205407a48f3a19e00147cb929511e63f4a94ac6c100c24a4e178818f811a470c13e40ab883a101c20483cd219e00147cb8f5d1ec2004c0178051009e013484a90351ffe1a8494690990d9a4994055904300c21b04047880323ee45d40bc826107960d541f640ab8d42093424280051f2e3d747b08305231649241848fd305c20e6c806805d0266023c4018801228645d43f5927d00ca3e843758261015602a40c78639043613dc2bd835b1f054a3686780051f2e1afc945c53721c149ee13e9042a4eb048419f527387360fb2932c0051f2e076c85e5231800a3e5c91880051f2e0c24930d08503c642f2928d2a521a5493e2659094a4630724806522b800a3e5c0e781c5210a0e047ff521f85860dec135521d8f7a42f290cc6db0515484615b841aa05b1afc03180310a6e40b4844520d8612403418286cf219e3d7c14680832132480c7e980051f2e458602e9160a40700140e48f96a3e30b1441b51e98d52494a801d003058a09bc8f886710ce60dbc14682f9003a0a2415083af08354586422902da07a022a801c37b2419228e01d82a70fe90106020836104c1227e035839f04fd1fa6463889e85031acc13840059ebe42f43f490350092001403b902d218e0a04821859d11461b6c14590232005228e81690c70fd240d402490bd114609c2140c005098e130c81690c700ee47a4140508f8bee170a816c4c90009408606a852ca03f05a48714b858332051241bc6a904dd00fe90190bc800b42643f49035009200fc85e80a1106e2e148588119023e13447e98fc9218e029c002900384de228e3599202800b1aec84a8fc9007a1fa481a8049217a0a8c00282710d66434c3de889711363e648a5806d018a403410387731ffd00167e490950fd240d485e800508720b6c208900309060e048698fff0b3216044515003a0be421423d81e108d22e0a5c2d099106e425401f80a1012e1fa481a8049217a001482f8f5f0aa6134c5a086a9208609c4801908516ee3f4c0888fc90a5a078427d8b84a00720dc84a803f01421fa481a90bd09060e048698fff0b32160434e8041246a225c7cc887b1fa604447e488a383ae423a41bc4cf218e1fa481a90bd0f26434c3cc848321091fa641b87e92162001482f84cf0e72431a3f4c4cd106d019603288a924fa1fa40774837807e028441b48778bfe196a41bc837201a42f445190b1039a21da451c837201a096401f90bd000a417c08f8fc904120a9c0e68b7a90ef42f441b900d007e001443b81111fa6084c81648778aa6)) (q (ReplayFast.packedGroup 6 0x3a40758b6316fa0c44113428f800a3e5c7e9805d026e417c0348fff00660234401917501561b5434a91b304c22384842835509da40340e2832516fa0fc4141828e80d300147cb813720be3f4c05586d500ba3d7c034807f02760a2c924831106160ecc1dc841b210a0e1c81a80350d2a345c0468803228645d434b91c504c24254869835521450e1e02983870ee501a60028f971fa601748068fd900d21a440178035006e40d40c590948d2300147cb8fd300ba04dc82f900d1fb201a434890351a2e0a3c00f816c8d2300147cb8fd300ba02344019143201a3f6403490d30d22014c13886b5212a1bac2bb8b4102e501a6869869106aa400c4019175203a0984034501da1a600147cb803500d340d41c08068a00700147cb808d000200d491590349fb340340028f971fa601743a19035006a1a547ec8355070a09848428841039e0f240444fd99fa604dc82f8743206a345c5a086dd000a05cc14785910106136268bc0051f2e01347e4866d10820f2431e4b41803e0a3e80680051f2e02ac36a8fd3051e07241cc4523826e3f6482f45138d6248e42c884ab0a26148c3e591b48cdb1a5445143af8d6a015c25543ab8dde0a82161cfe901550a3684484b301e219b4854413781560c0c36a8137218e3fa4144d287015504de7e98137000a3e5c02e863d1f920a2481a803501190a2605583030daa00147cb8f5f058a013c145826f200601fc35a9085201a42540e78037011d04de05583030daa3d7c09b903505160a24009872508b619cc377826f04e20b0c8e64137826e150a0c6c6830ce61dc209bc80322ea00147cb803511c20a8c05583030daa3d7c14483af07561c9419b86ef021b11cc20d40ab800a3e5c86780ab218e03d47e48137201a1cbc82f818d208604347e9863d223a20048428f9924d64072086c10d0156431c867828d206a435c39690b101ea3f24397905f000a3e5c018811b1682200c8ba90bd11c21e6468b410d826e403486780ab218e1cbc82f818d208601fc39690b1000a3e5c02e80631fa64264180811b021906360028f97219e018407a8fc923c63f4c05590c7051a40d434a872d2162046c01890d71682200c400917511f2238413082a3031944760559213218d18f6018805d01190a3685e863d051940764229098851b00147cb828d00012d060028f9701ea3f24431c031011904de0028f9701ea3f24018805f242e04dc81a90bd0c7b218c31e909490c7200c8a180051f2e03d47e480310156431c34992350f7a3ffc869874380a60e34140463d8156431c35a80570f321e4c84290d3043f0e0c1384137a19e02ac86386b90e5a42c409b9099043e14fe4008f990a0301b485e421f800a3e5c07a8fc900be00c490b41378156431c34a824d000a3e5c02f80f51f9200c486786b91eba3d8485e81d1011e200c400914322ea238413082a5055a1e643c98137097e425209bc485246a3e8437584f50a0202fc2bc85d70b9a004409b836b10c622043a1822d0fce087c38d863c81eb02ac86390cf232e00147cb80f500ba3f4c030904300b60c0493140f5851a02ac86380f5206a14fc86780051f2e023c401917511c20a8c397872d20be42c486b8121223a150e9099084832713bc7d0418da19e02ac86386b91d8609fc17083d3067611e484240f58a7e00147cb80f51fa6017404680f51fa6433c05590c71682465a07ac1931ffe013c128853f01ea426424780ab218e00147cb80af00fa00b4098901d23b2084493291a7011e200447c927d0a86167c0d4818d2019469e0028f9700be018480690430352454a80ed0cf0156469c8634193a19e02ac863901d1fa6064c8d3c11523f5064e0028f97009e03d484c848f04a240747e9807d015e00b409d900d00be14fc046880124fa23e409880ab218e4764084854304220b842cf8ec30326410c1cd859c8a8701f4084915505c21b6c2a1501da34e407482f51a7a19e02ac8d3501d800a3e5c02e853f011a2d060028f9700ba013c05590c7219e200447c8b4120860bc4761453f81ea426405590c7219e00147cb8037212a12fc8fd40f5a19e02ac86386b9000a3e5c07a901d21c200bc29f501d8a8e14dc7e98115216103d607a802f00a2013c0269095206a3ffc0028f9700c646ac1e4901ca35702ac86390cf21ae1cbc82f8693108201044708d179a2e42122a1cec3208503d60028f97219e02ac86386b901ea3f4c2a3854321c12d0605590c71ebe0b1413790030d6648a48424543a19e02ac863853f8a7e47ea07ac0051f2e03d48588543006e425428c91dc8a87150c05790bd000a3e5c03190cf0156431c35c81df00da023c806880100f204248d590430602465a3a3c7932179150e07a90b1000a3e5c03188ad1016023429fc0ab218e00147cb8035006e00cc81a90951ffe1ad428c84ab0b2200fa07ad0cf0e8e02ae867928d213202ac82f853f212a03d482191e7099642c207ac53f212a433c94690990d7e00147cb80f51ebe01ec2a19035099600d494590b08a87015c5a0453fa19e4a3484c86bf000a3e5c03180ab20be3d747b0803721c2023429f85430a6e200c400914322ea23e47cc920b096e410c8f490350d42228c93dc6eb1f42185c2b585091166220a913d2732129482e360922681eb02ac82f90cf000a3e5c7e982eb2416421495788f911524a4c8218309201a) (q (ReplayFast.packedGroup 6 0x450c926827d04fe417c17682ef073a13f4863820d212a121403490b1217a47ac91a9151206a1a3c27d81351f92013c1374069815600147cb81d9006604847e4820700d216041b2815c841b3ffc0329043000a3e5c0198fd30586421409b805d03b2022440088f9249a417c27e90c7041a40d44008f9906fe0c2a106c0051f2e00cc02e81d9011220047cc830b000a3e5c019805d03b20224401881102423f2410380a7018a0a8c1dc41379ffe00147cb82c3210a0764032904300663f4c02e820d0112200447c8137249a09f4941905e826f3f4c0028f9700ba3ffc01982c3210a076404488032286199485e813709fa431c0028f971ffe00cc0329043058642147e9805d03b212cc858808910023e6429dc87b252d13f6161854289673ffc10680051f2e0b0c84281d900663f4c02e80891006450c1bf90350772425405584b309e70a3c86344b3800a3e5c019880921790ee635a805704dd0dfe4019175000a3e5c01983612366098486386a1249d0836151820d08c63ffc0028f97058642140ec8065208600cc7e9805d0112201442f837f20be0b9c195437f9ffe00147cb8033058642141518fd300ba0764044880322ea1a5c81a82c50fd908367ff80051f2e0b0c84281d900ca410c0198fd300ba12cc332866706fe42c40448803100245d447c924d04fa09fc82f82e105da0bbc1ce833b054604d434b9034826b00147cb8fff0066019482182c3210a3f4c02e81d90112201c46c88011152200c408824f1eba3d8415182c51f92029c06480c50fd613cc27e820d026a052c44285f50a7603c431c86350bba42f21bfc4b30cca3ffc0028f97058642140ec8065208600cc1dc905f06fe242a34bc36104b512ce7ff80051f2e0b0c84281d900663f4c02e808b00ca410c34b90c70d7a12cc85883b920be3ffc0028f97058642140198fd300ba02ac38c8f5d1ec2200c400881122ea23e48d98ec304fe40d417082ed05de0e7419d82a3058a3f2405380c5041a449c40d4697896642c41dc905f1ffe00147cb80331fa61a5c40088f9067a0b8401c4697800a3e5c02e92748073019482180051f2e3f4c02e803904f90ee67ff80051f2e0b0c84281d900ca410c0198fd300ba0ee404490c7100223e492680398d8e00e2259c2c3210a019482180051f2e3ffc0198fd300ba07640448801100612cc8638f99228621ec84c90bd246a2052259c0051f2e3ffc019806520860b0c8428fd300ba0764044880111f20ee4761905f06ff0b8419e42c3800a3e5c7ff806520863f4c02e82c3218e0ee482f90bd0a66200447c8ec305c2435c23c833d1ffe0b0c86383b920be435c23c84b300ca410c0028f971fa601747ff82c3218e42f4299880111f23b0c170880322ea0ee482f8033024e0dfc19b44b3800a3e5c7ff80330586431c1dc905f00ca410c85e853310063f4c02e880111f23b0c170881109660cf40908fc9014e081c06282a3066d12ce16190c70772171482f43e3a27616da1dcc065208600147cb80331fa60174166c8f31d890b0e0028f9700663f4c02e808d1006450c85e80051f2e00cc161868f0d4e04de91a909480cb00147cb8fd300ba02ac03290c70772421495283092532403486981371ffe071416683998d3e0d9c044883d04c104de03290c707724214188813720690c4602992a0826f019486383b9210a4a940028f971fa601748de80ab00ca431c1dc90852532434c34f8309201a4a940028f970fea07243a4813720be02ac1928b7d0622019486383b9210a0c2480687491fa6089c1cc43b98e92019486380051f2e3f4c02e8773206a00d493a880322860f8c80681cf09660ee484a835506c21a847ff869102e10f8e0028f9703ba019486380051f2e04dc82f8773206a00d47e9805d24ea200c8ba91c521a6450c3a483b906aa0d847ff813b07c63f2410488a3054e2a7c350924f02510f8e1f1804d212a1a8434b484b8c8e43923b9c065218e0a3c055474980ca431c3a48773212912ce0028f9700ba00d493a88011f3242f426084cb213242c42d4853909651dce35382c28e9307040028f971fa6017401b874921a60224401914324391d2603290c7253202aa348c0051f2e00dc2bb86ea8a471d241a943e3809a16440ba43b9800a3e5c01a805d0112200c8ba88011f32098433286a1212a132c185d0b1000a3e5c02e84c110964262166d035051f1aa47f4413381561d64034cfe90d4a434a032c0051f2e3f4c09b905f01561b547af8069038200044018801100e450c43c828f05164924170831106160e6c0998523059a425434986eb0aee019480684ed0772421420d846907c60d543ac90d72326434a280c04d02e901961098064859b02ac36a828b05c202ac36a84bf21321aec85e879923f24214276900c826702ac36a80051f2e3d7c0178035006e40d484a86b5246204cc138428f800a3e5c03481c1000220047cc808300fe426480686bb0a0104ce1459023249103ae8a180051f2e00c4074881104da09c41518057018a425424286930dd605540a58a250fd503a634786b50d66494484a4069800a3e5c09b80ab0daa3d7c0348fff051e40d4074807f09da0a2c924908506220c2c1dc81d90836001482f8a9d024a11a402782cd170610cc13540e9800a3e5c7e9805d00d23ffc019808d100602ac80681c5026625f44c087eb170e) (ReplayFast.packedGroup 6 0xc1c761827d20be431c33288a309821fd47e490bd212a0a8c05781351f423ffc277804d01c1055e84c8157015600e403490430d8e00147cb800f206a00d403080e50e323d747b0808d100620048ba88f90fea0984411827d084e0d0c2248293101e215c19282f482af003c81a8695218e450405540eb8c821f52007c0eb1ffe1d0c86980051f2e02ac01c806920860184007909902ae1d1c863415780a600147cb84c12542425485e9085006e078c93440eb801e426405586d301d642540ab91f1218d055e0028f97015600e4034904300c242f4098c033252246e440440eb801e426402b86b5098209c486390bd0f26434c1c1854281d304bc578400f8156003c279403f8b024152007c00f1ffe1d0c01f400f848a09ac055803900d2410c3638487049600147cb80611ebe00cc0478803100245ec47c8f9904fa207c25b82e1001e0d541b7837b21ae1f3420d86ef01660a843928263057a19fc8eb8fc90262055a007c637000a3e5c019914301d202ac01c80692086018407287191eba3d841388057009e42547e486930dd63b04075856b001e05ca122c0ab007201a482186c7210a00147cb826b00c20a247ff8033011e1e5486988011f32207c47c88231006450c07488051072242c170824b1ebe0f5c86b87cd05da04240878211049209142ac8207216204547e442ed802a02cc1c4827085131d0c914426b800a3e5c93080051f2e09ac1c081d31ffd09ae0e09203201a09ac9328ffe84d7092c128803900a604ec1c3827104d619dc01691d7015e0b6c2e283f4849700147cb803900f240340e480051f2e00e403e9099015601a482186c700f2403429f800082e7450c030824f006e1a4c3f586eb1f42139430b854f026f1fe4441406980f6245a01cc0051f2e04dc84a803700d201948218fd300ba02ac7ae8f61011a200c8a19175007205cc0e081e7217a40343de821321a612cc3758fa10e8640d43fa824b2532431a125c80510720b0c2eb80c3048d05ce01c80051f2e3f4c02e8137212a00dc046880111f201948218173249a09fc82f839b0496431c34982890b8a0fba144c039000a3e5c7e9805d026e425401b808d100645d4034835507021572125c065208600147cb8fd300ba04dc84a8037011a200447c817304fe0e6c01c880322ea01a4188903507e21a841aa826082e700e40028f971fa6017409b9095006e0234401917500d2019482186650d7a431c188903504c20d541f880051f2e04dc84a80371fa60174046806520861af486386b7100223e41cd827b05c20a243704039800a3e5c7e9805d026e425401b808d100223e4401917522861214034814700ca410c1278f5d1ec242141bf824b07360f1c1e1834f04fe09ec01c817906820d2c33282ed05de1bac2bb8173217a140402985791f9240d4053826106be0ee2125c37f073e092c1b290e50c920d92125c39f210a070485e8039000a3e5c7e9805d026e425401b808d100a20e440191430f7a434c25986eb00d204ec348830b073a175c1eb824a807301a40028f971fa6017409b9095006e02344019143217a1ef486984b30d220c2c0e0813b0072421440088f900ca410c411827b03221e6484c82e120be431c19e8501098a049a1cfc00503e642140329043201a0e7c0028f97039e0dfc7e9822716d50e76034839d02e90dfe05587cd21ad00e622a803886cb01a409d80051f2e3f4c02e8137212a00dc04688011f32019482181b5037202042cf90990d8e12da185c4b3000a3e5c7e9805d026e425401b808d100645d41bf8068807300147cb908503ba118c7e9805d026e425401b808d100a20e44019175228601a401c830b06ca04ec325824b217a1ef486984b30d220e740ba837f86aa0dfa1cec0051f2e04dc84a80371fa60174046880322863e848ba806900a6013481a8fc901861fd201cc0051f2e3f4c02e8137212a00dc046880111f20194821839d20be04b41738ec50072431a1ced08508c600147cb81dd00ca410c7e98331073a40341e38227073e084c646439d800a3e5c7e9805d026e425401b808d100a20e44019175228601a409d90bd0f7a434c25987431f421a4481a87f504c20d540ba804d1f92030c1228c0701da30421b2c0051f2e42140ee8a9d061600147cb90851fa6017409b9095006e02344019143217a1ef486984b30dd60e741b244b3826e425403486a10e8640d21dcc81d101a1faa1cec0051f2e04dc84a80371fa60174046880322861ef4869917500d2175c1e98b1d06ff09841c6903486cb175c2e68b29034a2d1a185d08500ca410c7e9900d078e089c1cf821315ad04de09b90bc85871a5401a86bd00ba200c400917511f2238413088fd1d8609fc1a1842705da0bbc106c22d109a0aca09bc137000a491c7cb4137841a04dc863420d90023e6403290431fa6132c29d90b0826f04dc7e4806900aa02ac7af87990f264214869851321ad04de85e8065208600147cb8137218e1af47e9863d100223e402e827d05c201a40558799210a1e4c869923902bb19f440c41379fa600147cb803100ca410c26090990d8e132c858853921c101a60329043000a3e5c7e9805d1ffe00cc161908503b20224401914300d2199436386bd2132431c85e8815026b00cc91a40699fa600147cb805d00ca410c7ff8033058642140ec81370112200447c880322f6))))) (q (q (q (ReplayFast.packedGroup 6 0x12340168253062e3b5452282f1021e39aa525c40d08320b6c30482030bfa08145258ef71c964b3c75c82af25a24b1429852d19d720abc10182051492140c9628eeca59f103420c82db25794b3676b82e71cd94b267248e411c8e0b9c1548a44a57b080c10292c894974af4206841905b6080c1028a4b05520aac9648e46a5971cdc729521f840a080490f810ea59309bc12886770059292e206841905b64b1a524c203040a2924525802c949f293c27f84f91c9d293e72985031e2527e61008a4f149627e40768e6d0a063902963c203040a287450f802ca58b123450e802ca587046489952bd881a106416d8203040a396495e802d04a23b2c1538a1ca57b103420c82db257a3b8472c8205040212342478f191e5200f4363806f258a3b2c15386a10fea4b0c41d52c58cee09ba961c8f9249a23ee13e88fb1ced4af6101820504a600b433b92bd1cb24b041378ecaa5830a9c50f52bd8bfa18242468531257a0aa452592c1257619dc7f452c18cee123428187351fd23c5a95ec677091a4af41558a4b0a0609bc75e52bf8e6a3c5a95ec26f1c8d4aee39a8e56948b080c1028a45148600b295cc2a91c8d46c6315843b2361124e249848f0b814ade35686ab0b254ad6438888ca56709541298314a56309041218a98835f06a40d7802ca55f15b42ca5261871a4982952c29d06354a8e24684910a514a8630890888ebf1d7c3b2868ca52f116432381b104554a3633e86710ee14a2e26e84d50d9a4552941c459033a089a93ec647033e08a293ac7f911a149ae323819f045549a622c81ad044d4996560823515b13d763d28f5c8b9f15ac2e78586a4a3222c235512d88420c8c928436da25a0db2930c6b304e50c7632287d486330c74208831891bf184440a88dea4a30a4c159524f8ad622027aecf5d0f6546ce3c191b2a47303941105231912617d2915c421065211aa914c6270c821f6c32f522788aa1f7c8f451418c4e450290ec6131129485e21b84550fba11fa909c75b06d5480e1a0841aa3f710dc3f0830aa3f310dc3e151e988660fac23e51c5864a0a4c37e80c3056546d614980ed05e9415682a8926a36706941e251ab8c8219728d3c4550fba11f28d1c7dd0f81465e228833108f5464e357826ea14703b4202c2f5080a153a84ac451214520b621684fd0eb620b44969094a2831f843e1513b8c3a1eca894c3850ed9449e149820ca23b030c84450e7922a0e9286bc7190a19434e116884d056120d641a885aa19f0d6c1074369a25a0da2863d0952252083a2f4c6230a25142628485e90ca942f61a183d306d142c630785d70ca942a621b87dd0a85428e1989122a1330a4c19282b2a12b1bfc30e87b4a127187446f508989c21422842c56b0b9a16da82fc6ab0ee21a0c3895055918e161a821c2831f5540f63f7866ea06b113c8d1501d8ac60e22806c92b117e400e2ad86549fff158c312865a9fa703447e94fd9852e0cbc22f831a9fa703340164fc981720e027cbc34b07253d8627885829ebb21fc4954d178ef2236a5b5d1150f6123263fe88c8968f1d6c41243c78c321e7c1e387b0968311ac87c87b295af189c56b4b298f6614161dc8504963b13842824ad78c821f6c32e4a258df214124c0c343104b10ac412497d8c8212ca497c07b0635245e2b8814492170a0c43cc0fd062921a641688c890bb18ec076822090670b54415c6af04e120961b58867124e1ec229fc435065a14fa40fc56d0b812076270854e903705a41c94819886a1a4240ac92b101b22fc32a480981aa0b6a3f6c61911291f96419854e8f9b190c87647bd886e150a272c45d09c91dce215875b02aa0dac43488670ff6249c10787b501721bd416d4749a25a0daa3a3c3970ddf105416b46978172083a348c4550fbe11fa333c6190eaa1ec22e2c7550749160691986d11031157622a847c8a870cc429fc45108fd06060c083a88a770d0c11645138c7e197227ec4270c2e030c279c155041d139607f892e8967188c32e446790660882202c85d11810f1e3fb89268773221c495439f8d6609b21cec75521750e2625e860a870f24a41c0c8b30a110dfe16a829b0e1d0d96355876d0d061c3a1afc44f07ca20aa185c44f07d211f2177c0610d8e0bb6047903d096d0ab635088a285131a94353909280830764020826b907a0002124c07921cd0916363827c83c71dc43b5834b2545055e8de88a2826704f41a940ad89ca02b43f288c10bea10142a7865108ce0922055c079104a06fa007c695006a200c400917511f223841308ec3084e0a4c0074039806a46f4336400f8d7a0184761826b04fd001601c80e501561c640028f971eba3d84034904300c2003c81a803502ae01f40468803100245d447c81e30266417c9318fc9048a431c35e869511c23b0c13f8261055a0a94135c3430892092e17a885910350916055803902ae078c03e813320be498c7e480051f2e01a48218061001e40d401a808d1006450c26284c1244e42c2099c0051f2e02ac01c8069208601840079035006a0234401917502ae04cc7e488a30cda1a8440a90c68267078c0028f97015600e4034904300c2003c81a8035011a200c8ba914302ae01f40578109022a42c439c90c70982425435086eb026609820f1c0051f2e02ac01c8069208601840079035006a023440088f9100645d48a1815705c2) (ReplayFast.packedGroup 6 0x1ac01d81eb1d0e081c4dc802d091e27942d48eee8077022477a8ef3205a392c0e38d291dfa0bb47518203040a38a402f8493007600b2249c48d091e1362035ce4b01123bd40e38ef3205a34a477e82ed1d46080c3018607040a124c2e0802d04a63b540358251081a106416a86870cf2002c01d84c3098e1a6a01dc0891dea094c76a86bd04a23ae4725803b1c52487c092894285db0704101820103d20edc71481bf0062167c2de8eef0d76018c1764d298f1a3bd20e3cef301123bd41018201038e06d41db8d28838f3bcc751902d229a080c2fe8607040a3bb48808e870b2a15fc0e389a5134200b2880c2030bfa181c0b7910102d9453675180891dea3bcc8168203040a1234016878d1dfa25fc0e38e8724ae1e4c77d502d9de6022477a800b083210342fe86070f1a3bf43c98efb1dfe1aac3a287b725361db40b583830b2a0b5425487149a531e3477e4a4f8cf61c4a522c6930d2a3bb402b8eb891f71edc20c840d113a1c5c13182d48fa3030c4a1856114611a6e30485fd06f90226044825b0a071b14005437d8a561c4a12dc203040a49c2044c00b1c96022471486a30dc2106420986c90d9e1b3477c8ed5062e3bbc03092cf1cd6029c1789236811302247798eed008e3a1c72585fd0c0e15fc2ca84d11de2204c27d809d1671031e2ca857f1a5102260058e4b0832103402b82d500aa3a1c0258e291de6076c0258e290d46128426584c11de23bbc81680931df1002e1be800d1dee392c0058eed009638a402a8e871de6076c02b8eb904d6097a005c00d1c963bdc1be86990a0602241578eb900a63a1c0248e29005e3e8444d88a12296202c12d808b0016031a12dc0531d0e01240e98e28811317f430484950a6200347258ef7081a106416d92c4801b0df4017808904b63c640068e370092011c95c8ecb1d2645c47a244ff89f62bfa083c20504020274083400d8112103420c82db06fa096c78c8e59005e29147658053001a3d3c27f869b0e5e3d6234dd2cf06264b4c77044ff8112103420c82db06fa096c78c802f1cb229147658053001a3d3c7498e7700ba04c47a2400d9e32291476586a91d2613fc4018801228645ec47c800d0d363ca43e892531dc11f4610282010d8e23d447d469b9d263c647a2915109f61a6a006c6a9001a018c030805f1e523b8475686cd09da09b47838f4506aa07643e84a45855a21041e48a4f1e9e291479480630119293e1568841079218f4046872f1cee01847ac92cf06263b82522c2ad108245dc939869b898a3ce212dce5900ae4ae40258e3700ae3b2c02a8e93005e129425184ff100620048ba8f990fea096c336869f06aa3d3c7ad84c11e523d1437187710e8a3d7a27fc00103b63d12044c37d081a106416d86090bfa022434d82ab09fe012c298809d148a45345278afea29b134495f4a458556140c57f483f814e032227fc37d0112103420c82db0d3613fc30485fd148a12542818531107d291671684cb0e6a38d241fc37d0112103420c82db0d3613fc155883f024a2bfa41fc2011942308c10281070aca4b8227fc2ab081a106416d86090bfa14bc71884ff25911a6e30485fd1c3a012c02480470a624ae439a8e5709a2293c7218e4f0bfa181c72a85950afe355a044c0892576022434d8e51098a4b2a34dc08906fa00bc031808d1006450c8ba8a451c8e1a6c41f4a45840608148c080531c9e390c34c81351ca920fe95c87f51c8d0a3e03182050402043c189883f1c910226522837d005e103420c82db051e4b6496d806301121cd473a92cf06263b7c41fc6c7243d02260318487055600bc0538735229a3c5c02b80551d923a44126825f107620fc420801122960f24062814901114b6e01792db0e6a3c9a96dc2ab0c1217f41028201097e14c496e92db021e44cc189856525be140c6118ca125c308d46ad52df9e2e4b4c76b52dda29a4afa430c3c910c14b6e39a8e74a5b30a3c96c84ff0e6a3cda96cc6090bfa14bc1558087081a106416d92c8a5a7018435e921ea59304bc57f428f86fa00bc147869b25a64b24017869b114620fc8a582ab02ae002c06484ff149e130479152d3851e1a6c4518841079229141be802f040a080426281570c7a018c0308e6f25a63b6296bcfa1253346e4046428f85562914206841905b60a3c5739299081a17f43e28cff0e6e1be4003856119f10a3e1478a44a5ab081410092d38626043a8a6c50322994b260318156a5830ecc8ff4a4586fa103420c82db148a1cac95c8e5b0c1217f460292c11d2a01542988f1b258b140c67c52c1840e396a525c10f22f129161be840d08320b6c30482030bfa08148c080530a621cac78d8e5b1d2a140c15589f9840e308a1bec40d08320b6c95e8a4b081a106416d82030826081496292c9257229241be831704a600b44fc8a450e56396a522c50325a527e672c92c11d950df695c8203040a29144fc8f5905d23b84129837c93f329141028201021e080c10292d104a600b424689f8a5a712343958f1aa5734b4c95c8e58a5934b14525840d08320b6c3048203082617f41028531091a00b41298317259e4b4452292d325923962969c2a705563b2a968d2d105d60b9c77152d18c12180c2fe86071cd20ba48bc52cf840a080408752c59496103420c82db0c12080c20985fd040a080477b8e4b1df23ae496882af0a62)) (q (ReplayFast.packedGroup 6 0x200c8a191511db923ee00081db1db9218601888611db63b5c75b82ad855a44dc9394861806201840468803100245d447c920b1d9a0ab478d43b1898209b60a4806b00761064101840d040a395c71a8f371dbe00c4030826d1e2e460416a8ec9054e2b9c09481570cca487a136c061006213ec04688031002450c47c8fa10cca23d413e8f1f1ce90526035803b04da0ec472b8f511c6a00c40a4886111f63b7c0308a2391e6482a47dc48f04060814129802d00aa014c78b8ec9055a21041e4800103be3d02430c14900d60ec44308e349147049457448619d2217f430384bf0b2a00ec72b84bf1e2e3d042bf88611d92076c01880011006450c01f8f53040a080c2478251005a002c47d8f5690c300c4907414980d60ec471a803b1cae00c4136800b0832080c2068413040a3c9c45182e1062e0c6c1298861091a460428b802d05aa01540a48f411cf63d54251929b1ead21861298f271c6a018c0188203040a3c5c787808d1006450c8ba82ad1d921abc7ab8a231e0a0774234886105461c5438987b70d0a3d4c016803f00a63a42511c603082612743ec48a380d60ec41368f510076395c10282011cfa043c73a41499d223b24153824d00c6121c018840d082e3d4c1cb869f06ce0e644518d41183a052441d80bd00210ec6136803b0016106420686a307620b5451186e11c72081410191810832104c36786cd0d96096c713831700a60ba47108e3d1c5e38b430185fd0c0e38cc2df85950afe169c6c84a2384da104c3018a2316231b2c3ec4a2380762c4420c826d08260c6c1028203081a0ec416a9181207609442fe8607098a0a2c9688a23005a098c029859521d601846038d01011a3414400815511f23a549498e62a1d739247718ed91cfa39a2511d2d11445422e18b92cea07700c401b8e4e9623002c351826d040a10642098201021e494c18b48618002218419543b184da2c441d8502d9aaa308411a8c9e9623132c304914f0ac23c3c01d841908260c6c588918b25a13dbe8ad8710962308045888f3395a608d455d43b180161a8c1d887129e1f15848994f01a1d609f2136c00b22c609b2694c0350062391a136c00b1a5209ac035803b1cae38d478b803104da3b2415686a110820f240ab863d00c239d496a8ede84db38d413686b70da61b5481d8edf011a200490f8e1084db1b9c357826d0e213b9602992609c2323e447a8e7484db094420685fd082e181c95e826d00361d7c34691d50f8134a6005806b0832103416a8e111a52395c37386af040a080c8c0803104a23b9426c86d1091e45543bd868c9dcb3d04102820323023c5c35782510dce180c20985fd082e181c7aa8e7b1e4e123c369802d0d1a014c3a887d50b2a3a443db857f0e1e158457a4e7b80c6422c3714e158f8e3d5a694c6c90016103420c8d2905a93846035800b081a106416a8e350d9234a635786e0876b34a471e40c58e5e3c6a035c0c5007601ac3978f46826f1cbc79540c5801601ac78080c5026e081410191810dba0ed209bc6e70d5e094430184131e4a123c369868d22aa1dec3ea40c580d63c04102820323023c5473d803b00d63c3c7808e5500621aec8708063011a20047cc8f6d0c6e201442f88a911f2200c408914300161b9c38c86af0aa61a4c3758fa10c2e15ac27784f50e261c3c1518e15026e029c47e80c51c221b5439282e1065608cc0774e119dd21f1c3db8ee70f0e3b9209bc1f70a9e384409b4e158e3207dc102820101ca043c90f854f062622e470a887c9e0301ac7808e549e43393c135c6ad04d53c0673d806b00763c047634f0f807601ac7874f1f85c24b3a787c7391e653c2e39c872f1e753c0601c872f00c201747a38edd25aa39ca769c12f22653a063978e389cfb029c2a3919e9cf701ac71941c7894200b2035c03b00161064101840d040a01ac0e38e2d0d5a460416a872f1c721b9c3c98e3b1c7e1edc38843b580161abc12886e7040617f420b8607040a124c26c802d0da6014c34687c70b2a23ec3a8426b8a2e024a0e3c03b00161064101840d040a1e643c9878d1e02460416a826b038e39747858ecf00721cbc030805d1eca3b9473d83b522c909ae72f8ed100721cbc030805d1ece3b9c96a8e7c838f08141019181091a09ac94d8e611da600e43978061038d09ae10282032302164478f8f0f1cc23b4c740826b0cd93c7e3db8f1e9d03080c10081c103a2076c74083b703693c7e356848d0406081438887150d0e441a780c5fd0c0e3c0478e8f211ede3c7a035c00b092a1e643c9878d00d617f43038e2b1c7638fc71e8f6f8d564a6c3a287b722521652035c00b007601ac9234f699ed21b543688ee69ed33d9c36c8ee28d370184046406b806e1e343c986931006450c375872f0b9a3da435d86bd006e1a4c375857700d6123c34d4f698e5e00dc349880322861bac2bb8f6910023e647b68f6f00d53da67b38f6925363d927b7c48f0e5e200447c880322861a4c34d88fd00c209f417092cf1cff39fc3e38e7c9edb018c25b4f6b8f8e3c3a775c38d02e934a63e38e3e8d3700dc92c8fa10dd613bc2bb82ed85da3d947b587c71ed90bb635581c71ece48b47b741c78d561d1494d8f691dd2022637391c680d73cbc798929b1e5900ee0448ef51de600ec3cc8eea80773bcc0448ef51c96080c10281c7205a34a477e82ed1d46) (q (ReplayFast.packedGroup 6 0xa9c0034159820e1b3c2814149846a29e2083c37d226605642068419051e0b54035803b020e130c2678a1e820f0df4035814902b218242fe852b04da080c10281070d6e00b2336c2010d39133e30486030bfa181c72882a71f9d0df62068419051e0b540a4806b0076002c209831506fa133c9689167138a0a9c505866d108245dc50f8ec12599287e02592c6941739d41738ede938b3adc1738e66899f00ec1be841308320c540ac840d051e0b5403584cf1486271415380c31d7e294c2618812907f3adc7628ec8899f01ac26786db84060814246804b0059133e0a4837d08320564206828f05aa01ac30482030bfa0814295826d130600b21bec41308320c540ac806b007639447248e4105ce123c101820506fa2884016437d813a2ba20acc1490076106420984cf062a05647248e410a720b9c68141598826106426783150c120df4206828f05aa0524035803b0bfa282c29586db09f620fc0ac82a709ff027427f41599d6e056473386c70a72029c173928e907f080c102802d149220fc53f4a0b8826106418a8203040a012c12d802d0d0e288439292d0907f0a9c29c8e668db73af47368ed7054e14e41738d3c899f0df42068419051e0b540a4806b0076002c30485fd099e20fc29586db13070274431cab715e2030c57346db8406081436d483f8406081402586db805a44cc35bc20101421a764bf89b9046227c2334c4190826422a267ce490cd2204c39c84cf1cad19a68f38e5b239e126639c8e5686fb103420c828f05aa002c30485fd091a19dc342837c851f0524035803b0016182420c8203082617f4102825123020124295825b005a09b41478315093219a492e92d08cd3295452c84fb0a7239b224cce491c820ec629c82e714b10a3e102820304a201ac024802d040244cc05089bd13ea08c44c1426d891e01ac20684130402394478884fb13aa282c103823104663a2c4cc8a6b03d611ea0a4c06b0016080c20982050402031c12886af009200b413889bd13ea08c41198983224628ba063ce5300d600ec20c840d05aa001c15392c7008e3a3405dc207180901ae01d8419082608141008149018e02ec791828f1e7601ac18b8edb021e0ba40948e710a8e2c32035c03b029201ac063826d0d9e0a3c20c841305163b4c18d428f801600ec0358149018e458c13640bb81760ec424c8557051d071e0e38e508933080c1028d29230240ea147c3b1018e1264728803b029202ec277800b00d609b4351840d0bfa438435b86bf0d8e1b0c72d8e491cbe1b9c14782530f8e1c3c094895f02ed126601d806b0292031c13680bb09f61264005803b0e62458c78d4499876200c401d8149017613bc03580c704da002c20c8203081a08148c082d5239e1cc47668f2b00c643843328156876302ec277803b00d60524063826d00161064101840d040a387427d8e2d23020b548e788608177002c01d806b0292031c13680bb22c62182074ce3f0f6e38ea05dc03b029201ac063826d017603a472841c78a6e396a074c0630076080c10280e91c8e460481d8e4f011a200c8a18fa10e62199472d90e10a720a3c72040e980c6002c01d8419081a096401a82d5011a200c40091431f32483472787311cb6473c1d88e4910f61b1c90f8e408177052405d80e9081a106412c82d50406081450e8cf9143e071c40940e98076052403580c704da002c3048419081a180c2fe860709320b547e780630062247c0468ecd1002473c7cc8813076203a224cc149018e0814101918109a907669298ed88297182420c8603082617f4303820504020c5c52540e980c6126205dc1d910023e64401803b054e0a8c0188149001601ac063826d01d2052c48f80bb1d9a473c40983b109333adc43d86c7243e399a1d8c48d0406081412981c68177247c2439143054600c430482030bfa08148c0852b239e3c6c7d086690d3a3d9477280bb1d29052e8a182a70546182410185fd040a3afc8c0852b1e2212147d086690d3a3cb47728e8b0177303c05d814a81d305240638609040617f410280631d7e460429580e883b300ec15382a3029201ac063826d10c6018c030805f1db23afc75392bd0612014c7818e8b03b20002136c203040a395c13682a70761052e8a187eb02961262136ce571c6a3cdc7938203040a09b41d8cec92302135a136c26d00c600c41028201123e02340ab8f5110061994408883f1cea487c08783131dbd09b603180310406081427d8f1723023b240ab86650aae4382063c14900d600ec1368f37018e1cc47a840c780760524035826d1e6e395c1028203091e031c129802d005e18242fe83b10a563c5c27d82ad1d92014c74880690252081c56143b180161b9c1028203091e031c129802d08321034356918105aa1284389426d80161a8c06386db0dc1031e0a483b11c6238742478609040617f4303820504da09448c0802d0a5638b402984fb1c42031c719426d801609b468086e702921a8c3048419081a17f416a84c106f934061d881491c6200ec430c7311c710ec601d826d001621847248061076240ec046880111f2482c8b18e5a91f71cc4789486180760524136800b0762458c018848f040608144308251005a014c47d8061011a200c400914311f2482c79d8f1b1d2a13ec8a88f4691f721841028203091e094401680531db63b5c74284fb11f6) (ReplayFast.packedGroup 6 0x38dc030803100ca39dc046880111f23e64055c20109823ca47a286c710464a0425b827d07363ab42cf82e1015509fe0e78e370062019473b82ad24e63bdc450830510161a6c77041cf80ca39dc05c8205040201c4462800a80cb154c30485fd017214bc1018205014e019471b81cf0a723ca4247807709863c64264803d09f63d3c760889b229603241518983005a1adc4ab41cf80ca38dc3018607039e01dc0398f291d5a025c2e091451e89073e0328e370aa618242fe80b90a5e080c102827f1e3213ec53f81ce84ff02e420c8203081a081436d918113ae29fc16e80c31499073e5408c69005a011c0bdc2071d25019607285530c1217f405c852f08321034043827f00ca00ec16d812901061f44794406584fe154c30485fd017214bc0328f590a7a05ec2a986090bfa02e42978203040a349c27d8f192302020c48f8f2882f702e420c840d05ba349c60880c319f503ce3968f4e80cb0194783827f0062029c078c30300ba247441b807f1e523ab42438539039e022c40188011f3222a4146406584fe00c405380f300ca0c0c1d38837090e3ca2032c27f0062029c7ac872d1e9e03c4794848700c903c618486cf0c06181c041849d0b864552032c53d00ba03947949161246e211417088a7096a480403280f102f63ab4143c07f07660a1a0bdc6030c0e05e42d8817b0b922a243f543a780ba0394301860704021b5418184ed106e12d475685c91e52019429c88e50b6222b46738a8910161fc40bd808a81e7017407288a501e63d6436a830309da20dc25a8ead1e52239403240f3914a205c02e853d01e60b8441b88451e5109fe31e91c3014e0174770827b1eb209fc75680310c7a200c40091431f3221ec79483a7241219ac7a743a7874e00143e38f628cd71b4c26086e11e321a3c7e6427f9dc200c402e863d100620048a18f9910f63ca449288f904fe0e6c33549258cca1af47a784c11f9a3c62335c8011f3201742a982030c0617f4100887b1e5202040df81b50b7a00141d08f0703ce196c74982071fb509ee17886c10a7a24920c1c24f115223e413e827b01de19ac0c1801094db29b46698231178d29b611e823316e11f4629c87d094d701f49674a598026043a52ac233181d294e11a8cd094970814100807b021d29261008a2f9a46305c136c233193102ee100826d040202ea50fcae304622b2a506cef11e76482c76d4a0b9e5601ae7578ee300d63d1a500c62108621eca4fccef10a6e3bba47dc69d0a7a14e47954847941a29b411d8a8c907726441188a00906f020c90c47d1958a2c040618b368f9f104c30187d68d3b182430185fd0c0e39c48bc85371cdd09b61368ab504762b2a136c24104662b8a12fc201159e182420c8603082617f4303831b15e62ba40768e6b1ce245e49688537010639ba0accee11d5a3ca43e78f06818f00ec0098e29018e387c03d8159081a106413682db00b638dc70e82ab00fa38bc71386c700f2388c1008c87106e389412f883b11f23e644118189096d09b60ac803b018e387c03e807b1c4e01e4714841908261a8c34e8e39062e0ba492a826c8d3b458c0ac45038f8e05da0acc03b018e387c03d8e271c5238740ac82e91c720b8471a80791c4601f428187351c6d140e71786e711ce1c943688e3c82b3387c71481591c6909b67118e271c5e180c20984170c0e38f41e585c90b620e9c6be415980f6389c02d807d1c5e1b1c13e884710be1cd471b801304020564195826d01fa13fe5678233156d09b61008c890466301a063c03b018e38bc0408e231c52020c71382e70826039420c831504d90bbe369925c82b30a8c0ac426d81ca0804092821315a5031e71980e500760494136807f018e389a136c4ad0c06181c1008e230b82084c2d48ae082b30a9c8c98e24818f00ec71486c71c3a029c02d924d205621242a388ab1c72490c1da406b83a216a4177403b80d6031c266803a81774994599403b818e01ac01d8419081a02ec12882d5143a056415392c304a6392420992b31c820b9c5104159937209443e88e46817701ac0ac8049008e02ec7238e83040e027455b40bb80d60564206841900920b541368047007602ec1538e428177103420c806b02b2012416a8047007602ec04f8e4f0bfa181c2ca8e5503ae15fc5c4426d8402321c602823116f6026c57340bb854e02ea0acc203040a00b40638945040227d44de8565020f08d451f40c78016056413680c722c63cda063c06b020e094c36d8203040a1b740638049005a123c26940c784da031a1bec6a1051f1fd489b8fa084db00ec39c800b020e18242fe806b04a61b6c295815922c601a401d826d0832080c20682051e2e13ec147848f005a012402382d51d923a4415389f8851f39d410182051e4e14e45408b37013a00b2136c159001609b48b18e5684db1ce401d41c78e5e396a0acc1590076071c79d872f1e6d071e035810704a61b6c0058203040a080413686af009209c412d802d2492123c1af828f06fa13ec0e384fe86fb123c100837d09ff276c24cca0f046629c2147c6090bfa14ac519426d807601ac083815904da18242fe82530db614ac0058419081a0b54147849909fe23ec78d437d9e2214dc78d428f8406081401686770d0a1c4a136c2a306fa0a3c136437d80924af2147c28f1cae1cb472d428f854e1cc4766426d9ca6)))) (q (q (ReplayFast.packedGroup 6 0x3ce410282011cb2053473b811501b63c3c277807b1f42042c770889701cf0b84073414d80de3c640078e1903ee03ce0318037011a438440188010a8a15048a18f9924f63db2037c00f1e721064101840d040a132c25f84cd1e9e3ca47a28e370d7603cc72c851900de01440708115024239dc77b82d703be4604000880111f23e64762806d1dc201fc75640f3801e3ce42668e371e8a053474981db01e63b2c35a8057040a080c8c08031097e3ca403184cb1e9e1aec100808f100223e47cc8f6d00da1e4c2cf8ead1eb601fc77088230736087c0fa81b8829b03cc7658057001e3ce47a284cb1e9e080c3c98f5b0b223baa079c00f1e72133471b803101e63a4c02a800f1e72133471b803109963d3c7a2814d02b31e4c7ad414d81e63a4c0078f3909963d3c7a282030b2205d41c280f58f323c1a079c00f1e72133471b84cb1e9e1a5425f8f2900c61aec7a28e1903ee4a4440087930f321e347cc8f5b1e0e3d7c7b6806d0b3e47dc9558ee081e3084c64440e791f209f2054c183100101be028851923b5003e0378e7701e23ca429c860301ce02a43038f45001e1b6c0398ead00cb17042d48d2e801f01bc73b80f11e5214e4073800f1cb2019408e895a80cb01bc73b80f11e5214e42a980e7001e39640548051091a019420c8203081a081416b8159012e28d401640f18152130c073c00f1cb202a4028848d00de39dc0328ecb1c3207dc71b803500ba039c0558ee1011a0b0c2608f4e81cf03cc0378e771c6e019476580351e5214e40738f0721c21afc36386c31eb23b847af83030969039e71b8f2900de39dc29c80f300ca3b2c01a820121c21afc3638f591dc20c0c6498d0301ce03c2079c06f00ca003c72c85530832103416b812d02b102ae101820504a6020c01640a980ca3b2c78c86a1008612142a985fd0c1214a40378e77049a003c72c8e1903ee081405580f31c6e0174046808510062014151914322ea20e4070920d0dd6098402684f709e2109c749857b06b6054c0aa814d0fd602a40968321041a0acc10b884d048e193444040f3883210341028045023a0b5c07040ab8aa617f430485291e3201bc73b80651d96003c72c815923b60a8c0228e3700ba02163508043237a1fd2037c0651d96003c72c85530c1217f41028201010a3bdc0898159054601bc03e80ab020a3c6429482e1060e0c0402186a123b63d6477080450d8238dc0308f010fe901be0078e59010a3bdc089913300f63b840428ef7001e3964089820100de0c1c085406f9e521b1c03780851dee003c72c811304023d6429b8335021502ae0078e59010a3bdc0898205040201f408283071eb21304079408580ca003c72c85530c12106420685fd040a0c8416b80850156038429484c104b502ae0328ecb001e39642a98419081a0c8416b8159022238dc028804d1e323a4c35081d30002200c8a181351e8902160328ecb001e39642a98419081a0c8416b8159022238dc01a80850406081479480ab00c60234770880104a601ec7cc802d00a2013478c84d71d261a840208f0706123ab4034849d11ca03d2055c00f1cb2154c20c8065081a0c8416b8159022238dc76580350c1217f4102806f0d8e487c04680131002038447c8f99015614a20acc6090bfa081406f80d900a214a2042c5fd040a006c95180e080cb003c72c85530c12080c2fe820504a2013c0328ee1010a46040168f190a52123c8ed8f2900de1b1c0ac81111c6e00dc90f4159801e3964102804f0aa617f43048203010a460429480e1058a3bdc128802d091e3ca40328ee10832104c73b8315076102160078e59009e056435a80851d5a07144868ef6810b05ec79480651dc2003c72c8419082605e413f8e77010a14e41468ef7062a073c8e0428d809e0814162811d01b109fe0078e59009e081413f8ef70226489213fc0711c6e09fc0e4800084ff0194770815900b6200447c8f99015702ac12dc7391e9d05660078e59009e154c30485fd040a14a407082c51dee07140ac8eac838b05ec79480651dc201e45bb8e7682b3003c72c804f0aa617f4304852923b63c640bd805b00ca05e40e78e77022238dc0ac84d70d52071413841cf81ca025c04241918d5249b20bdc0811d5a01f473b80771c6e016c0328ee1001e39642a98419082608040e782c51dee0c541738c8909763d1468381d103120642032c06500f6020c03f8e7702f63ab20e2c03706220e0c7498f5b038a499c01f41cf809e18242fe820501c23e74294417b9e5214e41008213192501960328205040609440078e59009e00b4304848f0aa608047948e770a72283c4ed85fd230214a407082c50cee096c138924904660d7c5384065801e3964102804f0aa617f43048203230214a407082c504a200b42478f290cee096c100806904e23d64924853713b60d7c24c400f8172019473b800f051a3b82007c00f04a2073c71b80651cee154c30485fd017214bc101820504fe460478c84fb1466303c016805302f509fe0188061011a20047cc88f91006093c30485fd017214bc100807d00f23ca475684870d8e208c25b8189030e32445f680bd0fd5003e0e78e370062019470c81f71d9609fc7a782ad1dc20184396808d0072003a156c0651cee02e4146c07b00160c04525427f80ca39dc05c827f1dc20c1403d803a84ff3b2c13f8f19039e) (ReplayFast.packedGroup 6 0x200c4088031014e1abc01d80210026008c20b8607026e1b9c36a91c704e209bc15180c909de1c3c1468f3081df004412d803b00b603cc35d815700fe09ac018808d21c2200c400914310223e641768e6b01de1cbc73c40ef80fe399473587190e7203ba176c03b00fe002c35780210026008c20b8607014e14e42a380ef1d5e1b9c36a91c704e209bc15180c909de1c3c75a828d8ebe4752077c6bb00b609d400586af0042008c20685fd11ca01b47b4828d05da3d1c78a8f4b0dce145c07742ed9e763cf43e38f3e851b09d47b4800b0d5e004c01184170c0e1a4c7d086eb09de15dc176828d04e20e0c1a2875101123d9a1a2c021004610342fe821f0f8e1b9c0bb870e85db002c3ca82ec851b3c247b58f0c84d71aec7208e45051a20047cc818580da39520abc6bb0076016c005841908260c540ab80311c96390472488fd0e82212472d88ab0dce12dc0078e550b4e397a0abc03b00b6182430185fd0c0e023440088f902ae39ac734920b22f239fc73d8e7282af00ec02d808d10023e6447c841308320c54005884502ae3be4373800f1dfa39ec779415780163b1487586e70e4a3da473d8edc81e700ec02d8ef51cae39d4018808d100223e40798eab00fe3b7c36388f481e73bd473a8e57007639f47a8805b006202344008f9911ca38547aa40ef8a061c3a008c25b0076016c20c84130402472c694808d100620048ba8f99068a121c13582e1062a0a0c18d807f00223bd47648e571cea3aac1268157054e029c3f58665190e061425b4011890e00ec02d8d29011a20044548f9923961aec25b80f31cce391c74f80a701de06140c48a29002103ce01d805b011a20047cc86bb096e121c4548803049a03cc7358e4b1d46029c3f5818501dd03ce34a86bb001607dc01c87391c1e39040798f211ca50d167938eef099e238475f430591d23d4a135c25b1a5209ac18186090c06021c8e5803b00b617f4303808d10023e6418288a3068a0cd47e743458076016c694808d100645d4181871f064a23847a843359cce2114766430599f60c9468143039dde39ac77a8ef90d720bc62a390e084d7021c1818d29239600ec02d800b0dce09ac1788ef51dda0234349880322863e8439284ef0ce2024a178c0871146472c043812505e10c0e100812915e62b3c57480ed1cd639d439c8e7085e30c9457342c78d82482c13e82f11cd50b1676f82ad8e5e3b8a054ce711d52394c76d828d0062029c17380a8851b000431e81c484ff3bf43e38efe84b709fc725803b00fa39ac0418ed500b6478c12d8ef884ff00ec209807d0832020c18a808704b64b44451425b882600ec03e841901060c54177800a848f43ac76a4183809e060a10fc419082612d4497849c843b1ab42468ec700aa02ac10d84ab0a2e136a10dc59104331e4c76742178d46458c106d2550fb1073e0878126838b072472241b98daa49720c1c6af05a209ba0a4c149046608ec4f44149829227420bdca05136e090450b41599d0e15fc77641398a3e476a006c049001903d620685fd0e2a1c4c35587c080df080c10286850d0e00b2007c6d10e49003616391928017003c79c800b1c6e131c79484d11e9e1aec7a282030402003444b8f9900da1e347568f5f0f3201cc78383b703d206d2006c00f1e72002c71b84d11e9e3d140378f19001a3b2c350804304061bac91a85771d26011c0b781eb01e9002e0378f190272200c8a188011f32002c79480871e8a136492c86e31eb649fc7af413980163ca4031806f1e3200347658043011902fe8dc9290801701bc78c800d1d96010c7a2817b0016077c047400b82f60564749800d1d96003c79c84c51e9e3d140378f190d42010c12684851c32080c0fb82011006450c8ba86eb1f420984470878d0aee185c2bc8355084e3d7c0ba85010026396400582a509ea030c05f87eb068a060c73b81b9156a071409c82190be9071610d821d1f0506e60078f391e8a08042b291911d5a084c2eb8c008307046c899417b82b23a4c247800f1e72016c030805d1dc239dc0559133009a046c0054159801a3b2c7a2806f1e321a8402181db246a022e94e88a0801b01bc78c800f1e720034009802f009e0124029800b1c6e3a4c0ac8f29098a3d147a781db204e2284405853301163b8402e9219060239da0acc1591e8905ce017808c82b300340248e3700c6014c749802f03b6022c0068049095a01bc26c86a91c6e05cc400400d801a3d3c7a2817b0d5209c41c18f070f2205620bdc00f1e7200347a784d11c6e1314794806f1e323d143548f5b24b2225c0b9cf990dc6056692a8f5e801b3d140ac800d1c6e3d1424180f4801b01bc78c869304a2080c1028037001a3ca4247802d1e8a016c04081311d5a3a4c0e8808f1006450c37592590aee3bac7ad414d8d66087a006c0630d7601bc78c80370d26003c70c81f7029a02e40b9863d21c2200c40085450a82151c8a188f91f323d643758fa11eda185c2b58881120605ec77081830642003403f8f631d5a1f1c47280048307003c39e417b91ea1cf20b9c0b900de018c35d8f19006e12140078f391c3207dc73b817b02360234870803b1dee200c400807900f623e47cc8ead1dc23db439792090b5e18dc0c3817282f7018c0378f19006e4ab4031820111f244cc085807b05c209f4770414d80c601bc78c8037001e)) (q (ReplayFast.packedGroup 6 0x3af402e8f15011a076c401839922ea024c78e40c5802200e407a848f026202ac02880c51dd904c60088039029603d40418131097e3cec3978ef082633bb476b818500c2023477692d10389020e005818f017207dc102801300b6020c03e80e104320b4425f8ebd011a385c76b82c31cd903d60a580390022002c20c8413040a03d4098801300b601f418a82190a3e0bbc07082a305a202340428eb9138a071210ccef104323b6a098c0f5029600e4008800b0262055e0738edb00c2055a073c41908260bbc073831482af1af40ab4219859a39c20abc00b0832104c177921f062904c607a814b0072123c00881571daa3bc403081c7009a3a1c0988ef2838f002c28f8203040a00b407082510546021475c4157830a4b440ab805d011a071640088f91d860b120c2c0e502af1cbc0ab40f5802200e424780ab009e0134041814b001606147438e831d1a1cbc28f8e950dce4b547318e8f00ba1e340428e9d05461f1c07a41858072123c0558011009e052c00581851006450c8ba825b007e409c0e2800b1d8e3d24049c8e10d560a8c04941c58106106420981c5063620da0e2c0e502ae1cbc0738ef0830b074c00041578c12180c2fe860722f2039c79d414b829600440288553010e13720a5c011030a071401c848f0156052c0ab808c8297002c40191430e72052a0abc06102ad071601c848f030a0044101820501c20a8c0e288e110820f24046800100b60704336802c838b002c10280e105a21ce475c41858022002c102802f006e00d401981370d5a149425580e105a23b1c10d8e82826f060c75e40398022021c00580390dce04dc0c2802f006e00d401981c50aa6136a0e2c00b040a063c07082d11d7a3a0c35684ab0b22086476341858e72071c05c800b040a0934031808d1006450c8ba825b01c2087415182d111c206140e2425b89de3edc0c7421d80c6023440088f9100645d48a1800b0dce02e404385fd0c0e081407082a305a223840c2883f1d7a094c36a848d0d5a12ac387821d234a165a126c00b040a3c8c28f8139022a038473782a305a2017475f808d107a23820e3c00b0dce004c12d81c709de034c12691431f6e1ce40c7425b809e014400980b90c12180c2fe860705460344126914322ea23847e781851d790936126880301190936102820100c6018402e8ed91cde0c4c08241c7809e013402880b90402071c401808d0002018c030805f03823c447458ebf1db23a9c349804125823c0a0e3c00b22ea071c7448ebd0d2a098438983670d563c720e3d14300160614745803f1e5a1aac38941858d2612140fb80630d76023487088011f3212dc0e387a70f52384c12687e6826f002c1028eef00c603cc0468803228645d409b814b01c201440268a451dda3a1c375803f0aee3bec44e80f4829713bc2928fb71dd904de00582a305a2238475c40f3840a052a01cc0110072061409b80b9001607dc10280630d76438404688031002450c8ba8f99096e1cbc70d825b038e3c6c079852511c209ae15180e0838f18dc3498739038e3e8212dce1b0c6e02e40fb8051009e3c6c7668693241a1ce40e3c4e124f507160c7820500da036c070811505a2001a0c7c51f0a4a3c4a0c2c00b005e00dc01a872f01e7081478d80f31d9901b61028e6d01e6399a01cc0390022002c1028eef1df21aec0368303029700bc0a5406d9dde094c03d806d21c227e4073c115226501b61018205005e00dc016848d1dd900e6008800b0832104c10283170072018435e806d1dde3be43a08e6b014e039c870814b806e00d47768eb901e71494077c2d101c1039e10089f9022a042a053c061002600bc90f406d8072018400880b903ee1cbc70d806d002600bc027808d1d9a0b0c0a5406d8e5e386c03080b9001607dc1028f0b0a3e04e4070811505a239e476680350586023201cc2ad1da9004601d801100f600e403682c51da901b601d801100f600e412d806d014e00c40e38e4a814f1af401d805b011a200447c8ec3014e0ba4777871f21c1029e01d807b00f2282a036c03b00b63bd472b8edf1ea200c451140398022002c373803b00f201ec12d805b01ce00e47288ed91d4e00c4046880111f23b0c90a82e1001e3cba01cc03b00b6096c008807b00f2002c37380ef01ce00e405387c71cc100e600586e70c06104c1008031011a200447c8f9900da3a8c75080391d863a7c170810b001e3acc3ea878707423ac475285610f6e0e0c1b2406d8d76002c37388e500da03cc76182e1001e3d2a079cee70f8e3ba2073cf271cae3b7c75580310d8e239c0468f551002039c00740ef80161b9c01d801100f201ec12d80ef01e63c9c76f8eab11ce003c7aa40f384b6004401d807900b603cc42483c9115602340188e511c8a1aec0c240f384b60044077800b0dce00ec03c807b001e03cc76c8ea7242a3cba079c03b002201e403d805b014e00c404688011f3203cc39c8edb1d52239c79e40f39d46239477e40ef807601e403d805b05c203bc7938ed901e63b0a077c03b00b603bc72b8edf00621b1c0c740ef8076016c07780f31d86055e39c8ed481e700ec02d8849079202340008031038903be7298edb006223cc76140a79c8a39244738e5e8023096c00880ef014e3c9a064c5030c06104c20b86070ea21edc3ea40a79cde3bbc728800b0c7a200447c8ec51db2) (q (ReplayFast.packedGroup 6 0x1a8c301852509561dbc0378f24806700c404780930012080c30185fd040a123c05584c100da00b402080ad00663c4c0548f148067123c0558205040600b412880330c0617f41008037011a200c402914310be487c535866505c2196c7d084ef01c20a8c042832b000e118c2ab8846806700cc76b40ad8c0617f40308edb1dba02a632d806f8ca628ea020c48f012602ac020806100ba39a2020c413091e024c0558419062a023c102820300da00b4128806f0062002426086cd0e4a0102019c2051d6e00cc0a5808480db00c4004800b0982123c04980ab011e1064209805b00fa0c5403181830081018e366925c808301043988f13141a00dc4794041840a3b3478d8035010a0234151880301c2450c92f40339d6e3b5c01a9299241900c60368093011e000401d80410066016c01080230016002435180871ca200c4046880111f202a403d8ed924163cac37386c900c502a620c84131cde04a48b18f2b11f60c6c8c3406d80760024043807d025200ec005916304bd010602d80231e4602ac040807d015100ce4098001011e002400584c122c6000e3988f2a8003024c0048203008200c401980011a52390c1888e551c9a01b40ba838d000501b60048001008200c40198e432076395469483111c9a1644001c7971cb900060058009012601040358033006a00dc001808f0d4602b40038ebd1d0612342928ec7095615dc2c88ecf000201b45bb8539233e3adc76682530d9e1b9c031c70f026e1a32000c063040608040ef8653000220044038f9911b2490c2ee8ed10f2e167c2d48ebb1d3e01e41db81be815b060c005406b806a00dc10284cb20763af428f80ee8083018c04980090016081403581590082132c28f8139022a038415182d1011a20047cc8335010a39b44228f1a80830564035808f0012010405c8063090e07dc0ab80f501ca19a403c808d21c2200c400880511f23e6441c8a0d096e14dc29a8e1b1dc63abc1278245104607242d782e505c60e8c0c38189015a1faa07ac157095a438434e88fb01ea3b6a0acc00b22c60022064c6c90dce1a2434580c8826f1b9c064406b801600248b18063011a200447c808f00160024351806b24a604da035c063011a20047cc88f9007601ec03c8157096e01ac9058ea10b523b72035c03b00f601e403541578d7e1b1c7714137895a091c968824481e7002c10280db01b213bc15182d106fa3ae2047c1571de2023c7778ef301e6392c018891f1cf609fc77c40f38016023c77780090d4603cc09b41578016023c00486a309963bb477980371dde04de73d92551df9023e779813700fa39ac209848f012602ac20c83151daa018400486cd0016023c72591e302ad023e09b80811d460744209848f012602ac20c807d062a3b5403080090d9a002c079808f100223e41638157a4ba3be209bc48f012602ac76a80610012002c1018205007600b407984c104a23bb475c86a1038e3bcc09b8ea303a2023c401914322ea48343fa814b89de09aa09bcef31de2103430184130bfa04dc23d865b0ca6292209bcef31de2180c2fe8607026e079c2ca81590cb6194c54941379de6080c2fe8201036e44049578e8702b2076c4d040938012002c9258093002600ec0288eed009e3ae4350804d1d0e00bc76a8061011a200c8a181351de5024e004809300831b3c0204131848208ec5a440a7846a2d52049c1310126004c01d80190036002c00486a3014e004c76c802f1dc619a435f82f11cd104c604980130012002c13a8061026219a49688173100223e4905827d0d8e3caa098c0130076006400d86a3014f1b9c364868d014e1b9c00c801b019310342fe80c881eb018413a808d100223e47cc920b141a21ec79540a78e1e035c38840938012017e36680418d8a002a01cc0391546054455e403982aa054c54c40118c0e004c00586030612458c10f85c322a5002600880091dea00e478b803700823b7c02f8f2701261b1c030808d014e384440040938012010476f806100223bd4005809303063b2202fc00900823b7c03080111dea00e478b80370016081402f801300fa024c73a808d1d92200c40082d1228623e4070924d018b13bc80d405f891e00240088203040a017c7648251009e00b202fc0110082002476f8ef500c200e478b8037011a200c8a186a1012601340628e90808300240088ef500723c5c10080f5091e02ac026804f1d223b24350804102623c1402f8eab258207040008f411006450c09a41318012004477a80391e2e03d424780ab009e3b24350804d1d2200dc005808d010a200c151914322ea3e84375803f04c213bc2bb8f5306aa417a07ac039010e002c1028f2701ea3b24168804f01c2147c26b40f580c600e478b8093009a3a443508063006e02344019143018b48d47a0409380723c5c041c6a1006e0814046808510060a8c8a1819301c100e60058203040a1234028852501c2476c15182d11d9200d401c8edf04a602ac0168f2700b601ec03f808d1cea3aac401880122ea3e643fa884511ca1a7c7a88f551ed20c1201cc035010e01840468803100245d447c87f50cca23d413e8e7505c2045453584da80130044043800b040a00e40a58083005e00dc01a818f026e038425f82d10011020e0a580390022002c07a8083018a055c041800b031e123c05592d500a201340278e6d1d12) (ReplayFast.packedGroup 6 0x30aa083c439020e0e3a145c45b07ce0d2c0ce8063078a1b64145437da22205da1bcc767036d0dbe38c83678eea06121adc5f90c0a14c2188c169069a0c421a2c25704d50cd614d841a85b3066c16c432b8df60a4c158431388c203948344311832a245a184c203069a43f2146c10305190c163f191d2858b1d542ec83c68517018c0ce82c505150c0e43a892c85ff439405781f685e701fc14542f18c9243b2177c62f0c150bb687280b303ed0bae3b5839285d31dac1ca42e787c20f5c5e042e587ae3462171c3e117190b462228447196d0b360d7822a858f13a40fb42c580f6404a161c671250d0ab620d829b0e490a3e1eb8ccc851b0404016428982be00b213fc4db0a2e136213ec22b222606ea13dc6fb1ab509ce30e862118dd09ae1a6802c827318a424f81390b2505663c08158848f0c5c123831a84c3139c27482a084bf0a7418f425b80a21372126c44708863332122c4450489091e03d9248848b110c6bf421f88360dbc16a421d8cea19c43c2421b820e0e5a10cc41b22420a6c34641938872064a0fbc22b21ca01e408441db88720dbc90841d980a212aa0e8c0250375071e00791d2838b02cc15041b984c608220dbc49f0b31064e16b818f86de106a0c3c719030b192423087d883071c8c346417386de0b720acc77d0d19055e38c873e82970a6c44f413d88b2106a09cc6050a5104de37c913a823f1c641794107882a0b7207ac37505b90236043808c80cf019c13d40f388a601aa032c63100c903c622d91b281df155495040438086445a074c13f2205039e3d486e48177192c05d40c98d460a22063c437234d031621290fa815b41dc3c3878f0f1a41d2020c6af008100ee1bc803a80631ac401840ab891e02aa054c4372281024e02b8820811f11548cd88990fa9023632480e323a643b43688784810f114c93540838c861972038c43b02d21d9c1c9406f8fc6038a036c3271f6901ae199847e80cb172c8844063833a11641e0405f88721bbc1c8405d884a199a02dc70d2331010602782d104e500fe28885210c1500ee09e8522806301548c6402f9d561c9c75740118d56488a004c23104722b2a001c2331bcd00060008003007638bc017800b082600c420c8011062a38a40048e3100c62182008c001000638cc01780c7001600ec71784c11c5a123c0558183009a389471091eb002238aa01dc0030002002471880311c3e38cc71480c70406180c3038205095a14e45bb8e2704a600ec716848d00a200b403f80651c4500ee2568040805f000c00080091c6201b47144009806200040018e33018e002c20c84130a3e00fc18a805b1c6a00ec717848f015612fc017804d009e38b40048e211c4a037c2bf82a3222d00ee000800300b600c4209803f256600ec06384ad00ba014426c405d84060814249802c80b7002c0188419082600fc18d86e70002000c063851f1c661a8c0c184cb239e1c3c7128e2d0546010c88b857d01d100fe01d803f231600040018e291c6a3a0401f81b9001500fe01d8001000600c470f8e331c52002c71382e700ce00fc02e8e2e807f031c71480e71c721cbc2628e348077000c000800b0026008c0188e1f1c5210642098201007600fc71780ab01020c540788e22807f000400180311c3e38cc20c86030826181c10084ad007e0c5403f8e230b8216a41098c96807f002c00080031c5200c470f803b00b638cc01f807f1c4e01763a082451c72212437388ab001e490c71e403f895a38cc30186070402388c2e085a9042632d201dc2e105d60b9c71c81b91c4d00c60008003018e002c01880130076045409c403b8002000c018807d1c5e01e4711807b1c4e38a471891e711ce0ed471c40318002000c063820123b200040018e33018e180c2fe81151c62196c329803109aa017c26e4031840608142468051147600b2001c03100d6002c30185fd012e00ec001865b00d6080c1028201014219b40168035937a041c4fa403180d6080c102806f0062094c4a2802c806301bc01d820123b201bc01d806b001601748ed85250062081420c820308260c5401a89c5129625340164035801601ac037803b000601748ed84ef0a4a081406c82a3006200fc01984c9006a3c5a037c6030c0e01dc03a809900e201cc2e0841308320c541008ae9153a2b3c57b817f1d463a841738e64807f081406c82a323b613bc005805d006200fc019c6a1006501b639c8e3480d7004c022803a80bb081416880d8807f3c447898ed716ee39b201ac7391e2500ce021828e80633ae4776804301e5002600080c70d26002c28f802f009a013c0688e211c4a1c54074803f06ce0bfa001c11f027100060048003098a002c0048093000601ac2658001011e1a8c78880310076008c010805b011a200c400914311f200cc03d8ed924163cac37386c90d1a1c9409b82e10e1e031413e40338002002c00480930006132c788803100d600ec02d808d100223e435191631e560b1c0ec40318016081428f8139022a038473782d100ba020c75f40038002023c0198f23000600cc000800b001200c401a86cf04a61a8c373806d1e221234292868d01921c3a036c0870083125426a40358062002c0c1803300023b64030808f0062024c00580090d463afc01a808d100223e49058f2b0dce1b240418f110a4a1c3c24680c90d1a3c8c049800b0012)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10540b948d18c42195489f83a4915b4adc917870e914f10dc3f0847e90370d2c1f3881a907f24541d0483d88ba1924838822b032a0a32327c90911e1023e30a8ac5011e193c560408f914e18543078ac7126e24ec41f883d0bc2177c30685e3086e1c1c3ee845523f2016c8d887c104ea1c0455c8abd0ea61d7455a808f0c8a2b1456485d111a21f4c3ba8159157e06241e988ac91a324dc49d871903062aec149832501da113420248c5879e11aa456c79f0b6e22ae46989188c9f118c45386150bc2177c2f187e70fea193c324846120e243b4115926b01ca2afc0bc8ac907ae1de422185b711a2235445e87f9112621d4488854f11530ea43d0872f07f211aa453c615114b156456247078e0e1d8c3e248a38fda1d6c82a407b80f6462a249c63909250de60b483788f2b112c3ca42738c2609ca450c623010503ce21a80f28833106400086f5081a0b6a3b9c6190ee5227e2128f5c9137226c4db823f12f5226e11a823912ed017e352805e913322145b18897847e2fb2442c23504722d2a43dc42f0f612186131880690bf007400980e0869b057c1a6484f8c22303a379c9e10eaa27ba292c6b10955076629281d8861f0c3c2df429f853e1bca426c6050bf6165a424c43b0f89211e2078407072120de1288836908b10cc8e848418166106a41fc6130c2a2b32004c64b001120f630a8611158520e611f893a827b080409e483784aa0b5a414c6f500010d362b9834c904b1a94354839090471854308860f18d500260048a9b047e2ad2004c009046a2a623afc43b0ebe1f12069c0d300590d361a68b849043184c30a861118e1205e5778241156d086621c82188e8f1d1c11d824117d9204e30986150c1e31fa3a3c747191d0a260268288902320445298c5c902308ec1208bf88e8f08d4606413188721d1a053c131014e04c45b6823f17ed04c61218130814f08e405341d98d5a0762407c40f080e0e5a405cc8f07ae3232403c16500b10dee2ed837a900b2cc43aa8b3486f717442eb8be0831f0dec0c74803869644c2400cb8107ae2e0a3fad2b1158208fc55347f1882a102c1cb47eb8ba2175c6f747e7a4ca090411d8ab48f4f1e9c577426ba24209ac20d47d18cfa19c43b543c784a2095c3458679078d1ebe7d182af2029133e2ed84ce8f53175c66e44cf8bae2f22175c4cf05d51e9e3d38ae883a300740e847a786462b9a3ccc01f002605d23cac6390312088213ac46104e901ae22a843500d514d629a88948f1f0fa4240457b994a08c45ce43bb8eae15ea17cc3bb05f11b0e391878486c70d8c3618dbe86c71d5c1b144c5877a106a082c10509891e061db83ee877b0ef43c044f1802a13c2082c025003e04123a5d1110e9509d610082748f0304fc3a8c74d06a513ce214861b09e51d060fc81fb18011cfe3fb8906859b191c166466d8c8e48821b1c7551b710c0621382a506c60d5c336406380c60c0494146db8df61b6a377c41f06d51bae37d80c48c0310943d942c78c020b1a372c1530b9d1b8e1498427101d1b6e3ab87ae8db310ac3da435d909e203c1ae82b084f709ec6ff86fd1ad109ee37c827a80b710f402d46cf887a106a298c629093e14c2364c7790b9a1e7a1bec461040244841be87c28d8f009400f810886fb1c0c1be45eb85ea101442b85eb101d1b0e3ac8e0a8a77112429d46c18f06488235fc74f0ae60d4a34ec6bf0d3a36a235fc3dd07a6372235ec02501b51aee21581368aff05542bf46b9808a036a1e2c34f07891ade071830720e109d689082748733116c1cc46b382aa1d641b5469f8e3e153a34ec3d71b41126622c84988d370c1c19d43ab88360c3618683aa8d2b412433590448d27038c8e990db001d19b6442892d0f5d19ae3558f6e8cd31ffc4904665869e106a329c04f0c9b1aa4138463d8d4a1b8433e876c8c131aa410445f58a3e18148d445ed82aa484a2eec62102aa2d1a2d8c6710ed916a60ca83528b4f04fc1a9418b80ae062a2c8c6a50ed915fe414836a8afb00ec20d457b8c4220922a3c2db05ae0a0602782808a8b0fac06341838e42060a159c42105650e4e1c980530721150621d87670c561f1229cd07108ba14e423f453d876e061229cc30701c514de33e86e08a6b17842db45338d521a941ca45298d0619ec3c245218ada147e24f91588a331aac388451790ea246a18cc283208601e418c4511a3de1eba281c6450fb109be1c784cf04dd0ad68f782b489ef15b4314849f0b2506b60d681a7005901fe27b807f062913de18d83150daa492227ac62922fd13c60098108875702cc1d544ed8bb2381a13ac62d23321c041be41818ef2060208fc275023d13464908666899f0e3c3598392827b0d2c09e427984c2106a13bc27904ee40f2262c0790369130e31b9147117a153c2f685b6896f1c7c48244b58f0a061224ec45321c9126632381b1045d124e3bc856b0b9a06242db44838c92444220bc6c916210b9e1738d2288070684821437da3a6038c32486d106f90b8e1718d2287830d2c1e043c9845601e487240a3808a028a1e3c76b072108367f4820c876b105416a421b8d461a9410d43b38936182a1d8c0730375017e132805e80eb0c6c18a86d500ea49221d3c45d21f90e8e32480e323a608ac87287190eea05e40728402874310943d843998f061f621c6c41b0c920bb21c2c4230842) (ReplayFast.packedGroup 6 0x64014862302e92986535872501c5271e0a88153138d0f561ea83d1079e26421eac98d07aa2982549c75714812a3622280c494cb29943ac8a9495131d54531481d8aae2072540c767203d29fe366925a8f171e2c839878921051e2e3c58791217523e647c8aff0df22c1a4c1c5d7130529e62ac8aaa94e315642ad8bd0949322fc4394a458aae141251fc01d0026036a519c18907a61de422590f293df007400989ee941705a44694a058c86197a113c45d01fe089a4fac3231f6927be32182d901f608a24f2c1770fa91dee07b801a86371dfc3bd813481130a5c18d832f062a447c04482d493a319043ef84550fa91f063ed843b0f81271632086270faa05dc3eb49c38eae0f7441f49a58aca1982167c2bf059e106a04cc09f013200b234cc03700c24b5a045c69901163e82373c0af009a006a0bbc6d10f861b9c0bb499f88c2444a32fc6250ac6197a124c50f236d006e00d8248907b006c41e42cd80360b3210cc01b04311d7e00d875e868b006c1a2426b803609aa144c01b051106b600d81ac85b3006c16c41838036060a146c01b0519056600d8158835f006c0d74999803645724cac01b1fa5261e00d91d691bb006c8d2468d803623720bbc01b02ed04d600d868c805b006c01640bf817e04d24bbc56b11471864451496392c61bec37c8d4092c736bc37e8d488af7008c2bd8c2a8b2715b42c9494b88aa140a4a0c4310186431a497c41508160e3a0a4c149205a30ac1198ca481a7006c06780d28d132d8c5c1867f84662d2a044c01b0d5e022233bc01723f90eb60fa83ad03dd000e4088ce1000631ba0a4c149046a08ec610414997de090464f402380462fbc11f8b64804708d411c8b4c8037008c00d892f0d120522241c0ff25050c6e14b832f063506f63238684804724bc0118a3e806b19142df4023803629144e8823f1329006e33f8677140a00d40de8483066610d422a847b00360614324822b076e008a01ac941006924d63248838892322fc2e886548907250451f84910905226e1f290aa8a3b1144196912a837b250451f851d037a120a41cc7dd2335120e41c8934837b14744a58553128228fc2418977138606f444d89ef0c2628cc48e489b8fba250451f851d1136006c07144838a3a250451f894b047e261c4cf89630a3a250451f889b0c2a08fc4cf8483130e252c2a989a511da22c42b089990dfa44724d2c51d128228fc11f89a5133e18cc4a585532161258e51f823f0c2a154c4b188c30df624a44598561223a2662241c62b090526f6074841a8a3b1474248c941147e1244344c01b030a192434449b1912a25ee2e8881492df1d5c468451d928228fc4e2851c92c727bc11f89b092bf4274827872b213d250600d850c92770354295468581fe258a28ec9bd046a27d200dc92f147e006c44d8a0b003624bc51f8491927608d44a0401b925e28fc3248a7120e21a1441c84830c5a18a4230822b12be252c28e851b12f6292493587c7003612444b7497b936225ec4bb46858d0a19fc4f24a71925e1a1433f894b0e4a159c535c0ff20e1294e212813692bf15644af4a4f898623ac32a4a4d817203ba525c8b70ca929268e98689a1da1a22522c243048225da241c201090528ce2ed8814945f0f9423e43878aae13841c349c58d0a19fc324846120e243b411580ff0e4a27124dbc3d708d5123e30d875922190eae1a983aa891b155c84443b1854e083a015c7dd2361008e050867f0cee123c0158023091a0ec40da884b023226da514c72503091a2633f86890f0a288e230926a943f1d5450b4a05891e12345024a0b8cfe19dc247848d1415285e2128b6a941f10ac88a87ec941b02840fa4a0b8142281637084d893f318ac2ca49e98aaa237a4f2c0ff0e492516301865c925f24bc4a249e1865a44d24edc56509a5275e3ef91aa93ab157c3304945891e123426985651289272e1a185dc939318fc2e0484b88a6212a379c3eb10890e6e1538fc085d7191430541bd8c66276a00dc649040244440bc89e90736272c0ce89ef13ca1744318860d037a06143f18719003618a44ea89d70df2156c32a88ed11e2437c48485270f0e1cea00dc97713ca27a42e8867700361a248d789e10ed61bcc7fd815313920d2c21983e505d50e6e4f789e50ba218c4306867f0d120e6c3bc878513ae18a44f086f300ca233489e88bd21be23bc48885270caa1ccc3cd49d793de1a1433b89d50e1e1be400249c58cfe1a240cf84b4936f1b84269496388ba4392282c6210a0a28024adc33106bd1246248853112be256c4b149838eaa23424bdc9a5133e256e2eb87550c6623424abc431026d2536219847e9297123424784d3125f19fc33b86e084b7011412d49258ce2293a48fc1e90761206e3b3881a923b10bc37d86130f65246e35587b720d91fa6119823d16c505ee3a38a2e829305240bd45cf8ad61fa42e7490f80a64a52486c009143e2ac2483c7f515622ccc11e8aca8fcf1f9c5718b3304662b2a47ec0a7121e23ee47d82370462319247dccd7047a300246cc62311b10aa61548f9e91f31bf437d8b3c86eb0dd409948f58c86114c115428187060a02156c43921fa0ab2467c8cf0b7123ce272872491d318142fd859291cf18a42c948e581aa0ccc10448e18dfa33fa46cc5930bfe19723dfc4370f7d0b3622982cc91a7188c87141738872)) (q (ReplayFast.packedGroup 6 0x9c06d48298df63f7a3a4c613102a1fb228ac4391005094622f8250818b0f7421280c50a2a0ff43a4481b8df64342404c6fb001644823f4c3dd142d1f5e22e86ce8f6b17f420d430f8b3a0c3a28dc26306890926387851b0491088e3db8010820b01e40828109044621023bdc61b02aa161a389c6130eae245444a4707802e004c0dd47058406265420c46ef99363244649861d0df20e1c3d946658d1219945f687e9191d199611882371819022622b8297062a0a0c21e8089132a080c3324089887a115c14b841906a20222360c6450d811bae324899e8db7187c4a0448f82aa123a1d3c201074d1b060d286c086570c9419546a1889e226a2c9c6230b251a6e21d881a874718b4383435d8d4a41b20a5c70502950c0622483a2855f109c1ae4277855e0c02127c24f04ed09f61e4827c8d33109c36d447f86521baa0c0c3d903010cae217832a80bf1a8c02f437d887a0df2234c64506361f52232c645083b10dc22a83ff8fba279441c43efa47e1dec83843d58ae216521e3c34f032e3eaa1d8c7db13890e3e21e870d10110ba651689b9048228ea014c4530051095e2b291de84ab1a8434c40db81b625e441f4219945a26e411989f081b720ec4e640d99356279c4c840198fba0062014c82906c1006610c843700321a1c33c825504ae115420d847f0bfa180c19991f90e2627c44dc865f0761009e343868114c1006617480db12a624dc1c789c7087a10ec00c87db048225a200cc019004e03648388953126e00a4071869b1f4e081c1208fe112d222840ba438f944e24da174c937043224f456b823512d1094e1e783430ddd094632087d681b70064013832104a225fc54d80da84a30954128832104a625fc21e82d484a70954128843705aa0d8210cc20114f505b631391de8043094c01089b9043205b4174863f047a25e4498820112e50ba633c801900521a2c128816f05d105b61c7821904a600844dc84630cf20064014868b0eda05b421f83ef11a60f5420e83ff1d32448422c8978871f094c01089b908c60e3c1e383d5252e25e21e3c253137210e44e38978871f0f1c10c8253004226e41f7838f0882110c11e8979136606c44c743ef8cf20064014868b0eda05b4469841d14550f1e129846313d626b210cc253004226e423186810cf21a2c12b823d12f226b44988201252e06f41f7898f131241c42308443043220dc072899b11e626fa129c9b9046600845118a190c42094c220845b08be27fc4fd832707ae285c3a987550f6a282c5084253937200845118a270466094c2b28a190d0e1a0433c868b04ae47cc8fa85fd0c4a28443b582190e1e281c3aa89fd152a1be40aa8ffc84a728644dc842308c61a1c33c825504ae27dc388832911861bec496800b1126106c21f83c7034a094a1e3ca05136e27fa010c469137208cc010896b0c821a1c33c871108ca1a0434587cd0f0a0f1c4a8894712ca1de437d800488d326e4119896b0c8211a4232ca1508ca1a1c33c868b0ede196c3b58a110c4a1d542e6870f140e1be485d4469937200844b586810d16271c23087cd247e10e43c28179078e25444b28ab1129e1de41d2830311b511962b28a26804326e44b58979138e28dc01083dd131a10e44c2846908ca41c449880e501fe26244cd88f385261c7c49188c2804328dc4d389b912d625e423086410d0e1a040108029136641c449881bb01fe0f1c4c4899b0eea0edc20389a111e60c9c38f904702361dba51bc23d137125e611e823312f128c619082d494570ffc7f349458bfa2512513c233127925ae4dc86810d1608f411989ad143225ac3e68785078d1a5e38f8404871f1884211825504ae094421c8391071e1d4c0a387b1142e24ac19087fb0d2e0b524d9c23d046625e4321822a822b045410449738d0e009c311856d203a47d241fc973046e26ca203c6190eaa173441f43c78d0e1a042728a28878302840f7425384a6095c12883e70782101c1c78169078d26fe4c2823d137d26ae4f38973048226aa4e3c201138d2816223844313fd271e230912087ff0ffc53b89a087ff271c1ff8a62854b0a94116497f92a60ca44a343d587aa297c53383db131d20de41b8a430652294241bc325064e291a1b0c45506c11ed63ab89fc8bdb15943b7436186c2095412b84370836000437a80a9040211d64dc89f1076308d451d436187620d8220eca650eae2a221d8ca410df628721b0c0012242107421983b108ea0d821d8c433083a0ec451389b9152612041f483cd148228ac31083430f6a2484493886d10ce17b451b883713e208d45198a3b0bd228e241bc68b01190ec64dc83b10866289c5208a1d128620dc4bf43b1876228ea41bc231029e18843ab89f11282281451843b192fe08fc4dc436186c21a1c33c868b144e29043b687570e22420a1b0c6870cf226e45208a1d140224ac3fd87111482188451386790d1609443ab876d20ba40cc1b083b09053095412b8435106e20a420d4ab192d61d5c4a74a9b8e1a10f441b4a7b88a610dc8904a7794f626324f3c9e7048608fc4e649e793ce08f453b4a7b82aa25ca0f0ca7b03ae077c0f08f7494f729ec7c481d51eed29ee0ee81d31fc527764ee8a7b0392074c7ea4a7b93ba3ddc0e18f7c93bb075c0ef81cd1ee50ffe0a789dc856724a4496885111260acc1ff846a93d729ec11e89ea952b) (q (ReplayFast.packedGroup 6 0xee40774585887a0ec2285c4a30b31122e368921a84af189c12b448989424a2a243c6d71291061e18d893882db26ec0b6823513e626ec0b6823f048218540fc848b090e1224324924120e203940c38993133a18cc28589a90b6a22e443e87a5135e1f743af893d1199142e0b689bb047e061c4ce86330482264c83880e5248205e428587b10fba26ba0c3c16d1376090430a8a230b0a29bc53a86330ba2061c47588ae8b0b288c83880e50c9226ec0b6861503f2122c2448585151618cc2da88b910fa1e9454b875f127e253a2dac16d0ab223722c2d24102f226ec0b6861503f2122c24385d10c6216142da87b1227a23bc32a894f0ab22a3a4a7c7dd1e9925268aa91910b7301f4809450b8c6e122c243848923a6038c3ba87190a1616e22d9c89b21c9154621b91a2830f18dc24584870912451c45e85b502f2404c2d980e50eea061c2a8477d88b61df43ec4947818642620b6c16d1479233e38f844d23691ec64dd86210912122c3d281f91102248421888cf0b0a1e243d848cf937618843d281f90916121c24488ce9287053c1ef910e8beb15842fa422f8c8e06bc11749418ada127c28f84d502ce058425d802d01a613a48d441778f8e05da295c49f0ac223a4295483ba02620ec03e80b5051a042249ec5db12790fbe23083ee927f17442eb8a90927b175c4d14939835e19b2499c63313d1248e32283fe91bb121c24486330a9523368e985bd212d22be2ac8654913703ec07b802c91070fa4063483f85b2490241ec0fb24d11d7e315841c8cbb19241ff461b8ac6477a2cac7550db5162631387e10cb9161624584870ebd142e93a85508a0f11d401684a90b29121638c8fd886270c9c2128557115d05b6320816d0aca161441e848509161224914876f0626286c509861900ba1d544938929126226d446388b31412162437c82070a150c4e0b685650c8248a4230907124820f2407280f7107e05b434285650ede1614498831301420b649458055141a0f34283889b13d9141e0fc84230a0e297452b8a5b0c6e220a283c423090e122403688891116451c86f8507151e186c54245078b8a141a457c71f120120fe83880e502da190434285650ede48a451189310627161441f831313d920fe24384890a0e20fc02e85d91242262c4cb899d228e186e38f85570a99141e242848913be2a0c54386f914890c4e11e89ae82db186c0b6855f0aa61614242848912ba2564189896d084a18744664313890a121c24486270fb60df407189490e3224e406186fd0a0e22bc8a383130a99186e41e893e82db186c41e893f02da25b2466c6f9165103c61a583e701e1226e4f189df0b9a20fa30dc83d127e190c2c2876f12c220fc2ec85cd1266288c4b345858b0a237449b893d12da186c24284891246154c2af889b12b11d7e3af88cd0b6924f62b28923a3ca161246ec585107a24fc43dc56523c9186e2c2883d0c3621ec10c8a1a90f724dc4f6461b907a26d42c28485091624e42b289410c3224f43aa8583118e249c43d88dd01e627022c2c9cf12aa15942c2922914f916164aa8565107a280c321876f14e6186c242848b0b0a264c05087550b8a249c4638589028e160c0f785cd124516164aa8565107a280c321876f14e6054430d8485091617642e28fed0b092506321876f13bd24f62e685d913c6021c4ba49378fc2020e31380829247067c53a4019865e006241ecad71079220e49b893c907b20f449188830c8224c248ac6251f5d220e4418565122a19840fd86410fbe1dbc53989370862237248ac565122a1982441c943110625742ab8958910725044418a68928718ec4ae49418f4a07ec242848b0912187444088af1449248e491863b04662762491c83d084a07ec3208931126e24f43b78565124610943d281fb091612244408921026e256249ec48b09122a0c30e86f9113d24de3d2848b09121864268c88109a124c6312915e907b20f453e87df0cc215944b649238c3a2562441c8830c4218744e948838f4a07ec245848911061fe44ae84870912435c2a449158c761f7c53748dd8fbe273a44dc6f90a0920fe242848b0eaa18647f7805c907b08cc4f6483b8c8e207a41bc4332399206e3e3831e90130af40c7475f8912122c43e474b87ae0f641e98bb28e0b190c0d6822a87ff115421b862d07fd19de0c2845b0a0619da374c29d016d1b9e22f832f2255022635586e90269006600c80888d1b006438243ff80320ffa20ec0190839119600c846488d3006423443ef80320fba345c0190dcd1a1e00c89ee8133006404c431b80320c6a0bbc01902ed0ec600c83b081a70064069401b8032006a340c01910790b3600c82cc8cf300643af44b580321d2a144c019051106b600c81ac85b3006416c41838032060a146c0190519056600c8158835f00640d74475803226621b0c01913290ba600c88dc843300643464135803204d2016c0190059036e5968ac304662b6a014c7e320c100862b0812e80330084014801910320d82014c47505d2006401440d9822e41c200cc0d90d0e1a044a1802106621c941998679143a28d4510871f00321c4440d8a4081b31a1c4a18021066619e423b847100321c445208809143900860108a2c804f1bec0134021804208644a186870d021a2c9208a6b1446067439284b4804f15643098fde8043250c06c80210fb6) (ReplayFast.packedGroup 6 0x97433186f1175e2e9c5a789ef17221be42da46f1847e30fc61b86f118351aae2be889904024a5c425825d0d55193e32786548de3176c49943f18666273212ec4550c8a10dc3ee80c7107201ac3ea929f061a0fc412e87be8d5715f444c9297109603943258663143229c43558bc317be1bc45cf46ab94e21be4355842f123a1fe4494871f10a2251c5ac46ab969a2e5c3558956943308fc50c85db180a24cc6084a1998b631e461689ff8ab61bc6224863309c21b1e38f86f08d571c7c4ff89208cc7212c22a8645045606a444d84350666198c4db89cd04c60b541bf8209082a27cc33886ab072e26840b586c6942b284c5b38235169d284e11f823917e1214e21680c30dfa14262ad850910a6426244bc239112d28461928293089a1384443c71f2145142630888bf110e1422504c23516c116d606185b4940b18345024a078ab2336a502c4651041280e38f88eb13ff451c4cf49fb92861b5609b843113f50bce36a82f293f710ac5f94943847e300a384c6f90dfa2e7a133c6f90dfa329a09ac3610e120b6c104829b130e099c09a47378fba01aa2ddc5570b7514ae314852a8e571cdc39548458852250a07ac43901e920de0b389588e0b113c41b46d988b21c1220cc41f0db10cb61968844843f168c14b8451065a106421a821e8603118418048f3864a23ca13bc7a504ed0ace21082b28afb15f44fd824104862d5a2bec55b0af927de4fb823f18ba155462f49fd8ab2317a4fdc57d13f315642ad8de093ef2f142aa8bc68c031be430049f58c2a184461a49f385320a6c25e49f18c22183c5e949ef969e255c5d745bb8e3e16ea4dbc0d1019a26da2ddc6fd0b75259e0d7822a91e310844fa457d8afa090c120864b11fa2d645ab8b4f252e2d4c1eb844509c218cc83880e5064e1c7c40e840511820fec449806c8ff310bc19289008afb15f494b80a68afb15f411f8c5d0afa08fc05386111866317c83886330bb603943dcc6550e3e259a2ddc3250e7915f63fa8bc517462f1c2be85bb179e029c31984e10c22038c83892410e32039407b854f035e22e43fc90df11e22254849865517662e4c267816b04c6034404e84a300b116ee0538645178e18cc5e284e10c22080407191d320e2490438c86ed0b7603942a7860b0ff218ac47889ee8afb192c3f18bc70e3e15f405346f185260c94202457d8c8a2f1c3198bc509c21844100846120e2490407280f70a9e06bc3fc88f10caa133c2b6862b0c16128c25e92af11d21bc43dc857c93df133c32a49ed87ae2e82275c443088a360214fc4eb053d27ae3e3824693d302b485a49e7889e28ba4f2c04b09551eee3a889788e07128426b431d8d560e5a007c00f0639013e1968297086a013a1c4c7bb0e060e224f1c75919dd277e2b689f88c131a8c30449d98bee48124d0d25d13411d0e38682250e8608221ccc6450731274e26d84d50d4e3fa24e7c6a724a927362298087252e0fc423d465387d6194a4e3c299016d26864d08724836b47fc51f81b48d8f191c10087dd030a18bc8ca404f93c2013c16b46bd804a005c363822e836b1af40da403183ea00c426c437786ee106a419c32d052e10d441989e0894b12941bf49c58ce245f235fc6070d7d1cbe828872b214a1cbc856472b8e561cd485347f384061fca1bfc37f04112706309861117ad26fe16d86af05a91afe35f841a8db310ac2148c6686d30da436c47fd8ffa23da4ddc62b150126e622184451611052e3e3814a936f06bc92046798c5a19e20a5c14b063526d6309861518cd26ce30a860f18c11f5e14b87d6809f013c8ee49af894613624d6c04b00aa07ba4d5c05502e900e601c8ac7155a053c58d49a98ab2156c59b49a789b613544d1c6a70955268614d82da81230a5c048499f8c662072029c2db0412014c4c3499d8ce219d4339835323751bb6376874b816a12f20d9c1b30e9626724c8cd7907a635b20d9c74b132106ae0d981ab005926461f083dd176101a60348990933b2eec1ef8d9c93370f6468a499986a619f492449979672155459f49958bf2423a02ecadf15b2017457249938bae176c55640f5882a03d24c8c34b07951936326818b09b1263e1bb86ce8b0f1d542c348e7894e239a4bfc1a312fd01de0d185c100ee07ba4c6c34f0d9d262e323845d21ca08ac0d4828c931308d455b497392e63fda4c2d217180525fe0cc802c92f3261c20d49758c6615543a4497392e6288c3fa4973810e25b655b823f153913b61bd84ed17cd020e3ed808292d7175c6b14969869e48f24b3c8b71039259638f91ec8e131c24381813482af1dd43c681570309258638f881c80e701cc0df490f865a0a5c21a89e105aa1abc487895d831616622a3c3650a8d2566254859892ab0f5c03649538eae1d546db4951894214b249cc4451271253e46188ffa3de23fa3f7c8bf21611bce19686f28cdf1fbc33745f38c6637aa125c5f3049525262508058927f19f43418a28849f1864300416d82da093a337c16d0cdd1fbe0b687ee927b114421a829724de168a2f2d09d04464282157d0df0f4a18047d985e5055d24e62218d7c91bb0c2481181ba919b18cc63a479b8c662f6a013c42f004d1c9e26f854e8a4f1e6c393852690fb176c1ef8712811b11841008437126a1f74046830d24ee474a031c34b00c51fa63ab87e88f63230c87c922a8b6b)))) (q (q (ReplayFast.packedGroup 6 0x10ac2188b5083ff187c33f403b807621ec5c641fd8ad6161a09ec56b09a104ae131802c816b11143f4403b971a104c095803b178a2aa42728ba517a21c7c222832716ae190c10090712482118407280fb01ee16145eb86210fd22ed421c80b5177a0f5c50b8753027a1d540d78bd302d6234a09ecbbd07ae10e45ea870703761de41358141080e27cc305862317a502d622283270c421fa45da8423027a0a4417a885710b2437c44785c5074a01b45e98753079a20a47cb403b80762a9c01d8b8d082604ac5aa861f09ca2e8c838846101ca16145e38bcf09c2155c38f86f9086214143d98495124224a48a389090a9a1cec25686dd13b500f67da888921d221b4180403b971a104c2bc812b20e24904072817908c216145598aab125e00f455686230df218742128137125222cc58e84950c8608040fe8af7252e15b42c992af0c1600ec4f980b5097a106c341867308721db20fec425026e24848a383130df241c407284e10c3a490403c84610402167c31b881d0a961c640c28775169607e444f8aa10b4223744e18aa2807b1be430e8425026e24a44598b1d091a00f405c892d1126249c433892106261e943aa849703fa2bdc94b8a99040e2a845528253052e262c22183d7154611ac21c8263146107f645e914709c218dc2dd9085103a152c0fc81fd03fe1ddc38d8971095d16ee31b924e8af32e34209812b0c8615943b78579084a04dc49488b3124e231c37c861d20e203dc2729241170e0c4c2468b4f175202e41038755221a19bc94b81af174221fc04e8443142e0c84097457988c216145c7412b8f5a19040958b6d03f627dc5e286f90c3a2d543d28a01124224a44598bc709c2155c31d8b1d110215945e285570df21dbc5e487550af2179433044b783f618e42e6856b0dc904ae4fb8a1116c608cc5ac8313096e0cbc2b281fb0c3a1be431d84e1113e15a42128137125222cc24680b90aae111c11986411242451c417812b01ca152c11084ad02f216bc2e08b5c896f2d9c1198b4e88272e3430084b7154e2aa42098425026e24a445986f90c3a1b542468aaa896f2e3430084e5082616ec5e28b93174627ec2728ba320e212dc5e345bb971a180420985bb172a13945d2844520e22f4407288f316ad16ee5c6860108262e3427285bb17220c4c5cb45bb971a13942128137125222cc37c861d0b762e9c5a7867f818612322ddc425026e24a442886f9062619fc89644138b762aa42dd8ab3154e240c3ed86b70825240e19d841388261f6c06f86d51f4d16ee2dd89ed17ad16ee2dd89ed179d16ee27289ed173e2ebc194844517be1c7c2dd8903140b43a483880e523d919fe0618b588c0328645c18a050f561c2430e8601125222cc33f8b651692030c2468b7094332f14508cb6f04662d5a502c7ad13ee2e324fdc327064a2e4a4fbc9ed179e2de41198b6093db159491443b188760ec24b3c64712cd12de0728557096d26f62ab863b14212636197911e90f305643ec441386522a7a055c32f0d1a004c197829708261a340558878930b0a5c22b898c925f155c55548cb96aa2f240aa8bb2912f137436684d490ff27b45d147138c6e258236aca9901862a7a18ec37f082a0c72337cbe709ca2eaa024c23f0092303a258c6d505410f2e3bc8712823f116c3ec811f079512be25784b10cdd1d7e32a85d39196421228ac88921d247b2024c24300910bb6324846105d907460fb82990a2a07422bec3e52339012630881bd0c96012411f889720e203942be89f7120e318c53586310ba630cc3dc8c5e8afb15f42e98631037a060411f855b180a237c60c457d8bb606f40c0823f0afa320a372cf6110fd1b5618689848303192423083c9248241c41008437126a031c18689bc809301240de823f0c22192c48380a718c629ac83886310ba6317c61980e50aaa1ee2024c1bd0092089c11f86110666485c44c8a6b20e2039460a86310ba6400c31888eb11da451c43690df030230fc4b08c78830304dc1fb83f90302302a024c04906be0ccc113c23f156d012611c823f0c2206f40248af7157a2ad431885d30ab6192432a88ed02b6437c37286bb158e1d7c5664049886a11540de8333242e11ec113864914d641c492083c901ee069c0d683b706c219dc4d08671082e1b4c1bf818b00921362113c239047e18441138c030c62174c2ad88150da90ade15b892e93df210c0c249858a5206120e3c33500de1f8c0e3482982d6058c0d6889b20251b963ac86e48de30a744144227847e08e45ff40ff81fe01fc113457d98ea24cc614421f8ab231a20dec985043e15f437881bd1551261610f857d0de206f411f8ac2909724d41839216843f25cc10f86470d0a15f210fc88516c6087c004482988ae47322bdc0f901fa00b210fc0a7043e15f41988239047e2612196c3e50659087e2be864b043e176c2bd421f8f5618442ed823f04722fec2ad86f90c66195447688b121be03bc4fd80b9043d15ee11f82390af624cc5fd457d8afa25ca331c8bf10b516d638f8325004d15f62da857d0c9628143788201252e212c072825d0cc620a411f8ba5177a2f445eb8b95128f11244794829986a31c46348c23085e1c7c2ac832510511bc63788b6f046a2d5a378c23f04722fe22dac5b512e51a5e2ad863309c21a5a355c339242d16d6355857d0c96226410092971096) (ReplayFast.packedGroup 6 0x80423080e323a641c42349240856b18843d2842701860ad48498921125608b43fd90ce8a2b0d0c22486e310dd141e3ab879f1222244c45e90df0a691046226885c87fb28cc28b86c886db18a428342b58dfe030c15a909286d71fb43ad815506d9016e688805b06620ccc00c841120e2039469d8cfd182e3424698842b11e6230c1fe8449124e346443382f1171a1d5c0a783df06d5144687889d28823104402d83310666006460b8d3b193233f43738d31089a23ca208c05b066234221e2d25d0ce244ba02dc05b1a450d660cb83c4826b127c09a91a880b7016c688435781ca23ca173ccc50466313202dc05b003234ea158c0ed12c904d6273852d0a3214aa02dc6bb05620cbc0bd813500b611141228c3d05e208f45d6405b883e0c84507805b064211ac44590df2482046c83880f7182e280437a9021171a0b642548d34856310440bd427785261bec3d282b106ae09dc28a42b18f4a434c1ac82b0827b186409e42b18a220ac2157c2af11150a2600b8013037d04d61448019026a0ccc5358d3b19fa34ac6848d310e3e155c3fc413580320c8409a852f065e0b9a08dc11b20e1131621f841a88d30c3426244118c921a1419b428985120ccc1988cfd1a56326468489bd1a610b9e2a682e6851304d40e08289003211a43f183f5210e104437c8ce1046e379a2a6cd3b0df234aa297c13503820a2400c827b08d21f8c1fa908688d31c6c69144119be208dc67a4385802a004c0e742b7802a296204bc09d012e00b2144c32100320adc197828885cf34ec6918d111a563424222842507b61532144c6f505110ade00c8714851334ec6918d11151a342212ec107056e263a114c13b239106e606881b883c7044c838417788220a6c23441598bfa180c0bb87ce8033097439b8d230032016e11e8c168033056400c825d00b61f74691415984ba1cdc09a4145866640d200cc6e500321ffc0a2825d20e249040ca889b013603540ac826302ca25220acd241032a192412e84610792288c21e870d01aa263431682250402148c19a8159251a15841c241598e4a27ba0a2cc170846097402d84630c9208943a9843d0e1a03544c6862d175a2f04173806d1116223443287f70ac2408429786b10942127c30284e909ce2f8c364825317ce2edc0a581af0b9212e433c411f85b217e42fb822b0452103c07d889b0512051200cc6e50ffe097423182f100322d7c5d68423023e0b8c036411f84ba0bc400c8bad064e1114316870d01aa192438e822508b2080444490e90ac2408429786b1093e128427484e70ee2078c0d6815906960a4408f47ff88c604d23edc0f925490d3e1a78161122d1c6e1ed8d108dcf34240768d30870b034c38d425d870a42a41c2921719fa34241c287db064209741f4808d19323464698844b0dce26f469c89231a551f6e06383848f5b34441a18d188f3b1e740ee81cb1f011e767c581c920091b2e1f2834b104a1b8492986cb0d4109761c2825d0f2b2e3464c8231182d1ace05c86d4885b10b48e2469d885a1bf406189612292426228ac325224d09761008a6b030241c494b825c870b0e14691408d811a41c21fcc3f90ffd0e161c28a6b0f290e1628a8c2b0d661a743ca85151a9a34fc1938445070a288c83892411aca358407281790e3e1de417290f48f2b14543bec46302911a7628a8c2b0d3a1ace11e8b9c8d3b118c17881488a2b1acc53586b30d3a0ca41c2823d20e230f463b80e5088a0f8428a806c8d671acc34e46d581421b523bbc48f1192164a34ec69d14d61b9234ec329070a1b9483880e50efa091434e8a230f291a7623181350f3a4904838824502f2039434e82e52456222487488bd06f21dda34ec2450652118c34e922b111243a443687ad12ca365c6bf8d171ae91eb67018dd51a2e36ca3cec24520e203941948795975a2f743378bc08efb41c4072832908c60bc45d68bdd088a259442c888f05c611aa3bbc2450eee365c6c78d7f2216364a3bbc32912ca34c2380c70105411c760ae877c8e3714b429784a909d200b2389c2e909ed1bde3b188e68dcf03b438f8795106a47b2372c46302f51b562b081268d770f7468846b388c623ea0bbc1770fa9124e24988310f291a4e23a81ee8d1b0a540f6467f81fe15e2300c425079e0abc9284135826a379c01d860119c219fc637842301fe36341938445144641c492082f11bf603940bc8df31b9e1c7c1eb90f68cff356c194842114d641c41788d8d01ca37cc1228dcf0cdf0a4c38f82f510b2223c4aa4601826a084400145158e3e145207fc32f052e03fa2f2c1a303320d822e2c96122d21aea09ac1351a4516ae89c83a88b2710a4359457f885213cc3ac857e8b0f13cc434848e81ff120c22e80fe8af31f8c136454d8c3a2d021a8c14713010a1604a802c84db19242308692826b1534136401988be0cbc14b843d003203f4346898506a204d414287230dcd09b601d8c1704da342421182330b0e326483880e505ca01b444491470af1161e5118c988af334c43898d3884db00ec178826c84a7055412942f381da2582164c45b21560b2417987d88a9b305c1198a6b1931138e1ee922a89a3258420f88c1112612be1ee806c852b057c0b2802c84a71d6412940e789c61c7437b829501cd125e6aa80c318c9104e3d185ab0f3900ee01d8a9c874b123c43484fc8603)) (q (ReplayFast.packedGroup 6 0xd9c199843506c203cc26c837380ae12921b3d07101ca0bc4511836706e636bc6d189ff1a910dce2ac86330c2616d46a082c91a890d9e5118963188e350c6da8db11b5610c406185d10a110c36920817920e203941788a2306190d7e1928964868b0a840a5924120e203dc16c809b032a192423083c91446041c10bc64908c241c42b085730942085c26b430d9b4e36746d28c430c6217443bc871f0ab2185452742c98e3e267c2e88a4a8543003c5bf800f047e3022137c43507e1098633e85b083a3192423086290dce09f20ddc23f1885052e0078aea80d31d3c1a94027954608fc55e400f87f61184324800f004e41c492083c901ee0b6414a809b00d20fac0fa4107890e43c40c24069a48241c407b82d90136118432483c9032a05e4072828b24d6041c1b08263100e052c0348c0c8297128c3f54107a48241c407b82d908c219241e4829502f20394145926b040200fc33c843b0836052c1b981070a161faa0a5c46120e2490407b82d90c920f2414a809b03e9041e38d80698c2a34743198d210a56345201fd0710c9211840e2830d21b60612013c00f14460bc4838924115ee05e404780e50ba218c45768af31fea1462007c46107f60744838924101ca05e40078439004e01a4199835f08f600fc5a58615020e17445c5410789322e1c5c5852b170103ce324846124761aec0c2403fa482118432483c9037605048c1870701e61f740bc907101ca080402480d5020e18a430586e7029a239401f850f202d041e1bd823f10263044319864b182a302c7ed851881971c7c527406989162e0a013c43920e203dc3248461040206f41c789b7020e259c1ff833304c606e416a870b082a052c0c2815d004e13d40b5850f01960e5a013c76b072e011c010400f8c9201a4007843304de0f941af86cb0592036408d848709b5003e034800f093249040bc907101ee0394324846104022f1c5c98b55179618542e889fb0d3a1c7c2ac8027178a195421d826111d6200c261830d06cd01a60078649037a01a41ff8b8f170e16d45bd427996b22d342da8b6080d301a40de907101ca2f1c5c98bbb0c6627ec224871f0ab2009c4b285c910b6133c297400fa0e203dc920864908c208040078049076610cc1ff826f06960f94382835f035a09e41c982c90542046c15d867303c64614435426fa0e203dc23086490792490438384b107de0d1413743b3801e012483880f724821924230820107661aac21d82610a821c0440143b3801e012483880f72482192423082010d5610ec316826106961c740d3827907650986316843b07920804383827d04c209aa007c00f037a19241ff806920e2039411f85db182218cc38f85590a5e216c60285b5064a1a3462d400f80d206f432587430b921f8c0074743a0e20394267823f0e37317c6108c510dff0c9438f85590c6611244b2852f10b51aae11f86aa891708fc60641078c9606f408387e3071d003e32484610402038c8e9800f09151aae3558c668dcf181437346ab98be16d461041d18fea192423082010d5625cc0e846e78c52127c2cd46ab8d561b9c11f8acd157216d456246e795661b8e54f85b515551aee20b92888d1b11244b24027979e009c5c945d388a6448c1f5902901ee03ec08b868c8a5f22fc45a90dd0ca9145e3aa8c12894f2b3448e8ab887f7145c1fd8241185d0fee28b8445094e288c1789071248203940bc8241188e312c62083270ab218cc38f85d107f5129e12085170a5d101e1eb8406830f12a425381868a5f090c5a845178a2e14bc12085d3051627d461a8c3108860f5c5119071248230ec61b80e502f218c42e887790aaa195447588ef11ee21b426187f7112622a22e9c2410a5e01245a7452f8a5e0a2c1208c31186e18cc5119241187605e43bc86bb0ab20de461c85d321611aee23186798c9615e2297c24104862d3a28bc52f0cf2288c1789071248203940bc85170482305431885d1043e304438f86bb228e130c4b0877918a51aee475884f0ca9087e2ad821e8cdf156430887b88bc318c433785e10ab631a228bc679248241c40ca864b08c615e428b870d0ae5145e33c8a230c96118c2bc82410dc649040ca864908c20f24069907101ee0b640bc80e505e2111419386bb0a2e18c42f08c25183e1c7c1fdc3d70ef2130c44488eb00da19541fd85e30809178631884210cde31543bc89551112224445e88bf0b6e178432a4517888a31d462c851718511b8e1bc82748d77026c2a98337025d19e61208243169519be38f8559064e1114149907101ca2594202885b0bc62032327c55918e517263b384f6871f035421c91d301c61b444d0924101b2046c2de89d284eb17442eb8c7a84bb06f45ae8b5716b21744308822f8aaa1952083c2250ece08bc3b2843b04ea1924230806902960fcc0838184845f1c3406a87432482046c1149020820f0354386822508760804083825d04c60e3c4d082990da608ba007c4f509ce003a2b9c56101f6226c0698950893318c43cd406988c212641cc8783036201a22a6c64f0e7908be11781af0b9215cc44d452f8a5e090455d44078ef2101a29aca2315ed14be958808f12e62bdc3188241158a1744178924120e22afc0bc80e50a57156428cc71f0ef2293a28bc4210cdd07460e89240804f1c7c01344b1840203a4258841a84ef109c226827688d3) (q (ReplayFast.packedGroup 6 0x37946e6808d068637f41e985dc872729ac0078155248241c40bc80e505e218c42e5856b11460e4c032841d011a09b46eb441d84da370a1c9c00f02aa172c2b588a305e20e4c046826d1ba10e4e007826d1b810c365358a2305e200ac4118071061a30ec62c8c6d185231d42aa836f18c60234641827511bd0dbe224829320e203941918696861b01c4920817920e2039400782f10b960c341b7806518be315404683ab18f10dbe1788c5d18a602341d58c70861b172c920817920e203941868065184a178461b40658b961554270865511d6451c45e854f06de0192186c00f08c6308c1868891117e087c32a430d884e30d462e8c5306460f3c7da402b805618543078651184e023c30a860f1026177c30685e318e629ac3249071083a0c3407289b3088a1b1a015c00d0056138c12082f114462bdc2a08b1b16622c9c0468b4507260eaa2a0c02b09c609045118af705e200342f9852b811a15ac2e586310a560554451826d165514ae006852b0a8220522f9caf7162a09b459045418ab22c62295cb1f11862bf2271c02b158e288c015827514460bc42718af7114a129e318865511da437c25344e3a48205e4006865d157a2bdc388877900ca235443a88db15810f2e1e986c8805700ac920907101ee0b6404d80870b6e065410b43ab87a60f2a1cac5cb12ed0de60c2815d0755052e2e58748805729ac007800d00560904838924105e2288c072817902960de431885f286f31fac1ca83791bd214ac6e243959b8e37ac224871f0ab214bc42d835f1aa50de6136848f118e23bc4578dc284db0d0c1e98776829735e46c38d891322018e1a18776805729ac838924105e2288c07280f70b6e0b6404d827500561c6c619402b80e209d4007841f0056111419383dd00c611ac8d0865480e318c44664063864e107c22283dd08d622343fb85530c9e1d643d186dd0e0500ae60d8c371862052c31984430caa4684271400d80c60034038826d005616c411c843a8057192c01588fc84db183c30a83fb04722d6a038c063011e0d543fc800d80c6023c031861106aa01c4411882104da003c006881084db184484a8a6b102101c603186510c2a184c2ef85e306aa201c136800f00e20de41ca802b08aa10ec3cd9123089a0a4c190888718f10e56412806286f3204c3b289b280e3018c30786150c2608ec601837917f900361f581690a821d9c34d8071072a103c0069122904b0de44da4807a12a1ffe53587468ff329ac284470793fa08fc2ac8bc680c7018c38383550fe329ac007406380c61d1a3e7c28910be45ac070474599b2090460142ef897a0bba388cb2104822afa383c063102d1b0e3a286c280c70d5403185090e2229ac031896c819f033c383471180c6226228ccbfb047e2dc2031c35507d61f3c28c8453001e448c84a8355001e018c93590710d02490418385b7030a087492a871115ee2b9c318897b12391c4638889a88a3314643e78ff7190e0d5484a826d0fdf16d464947018d461c023e7c3eb06aa1f3c0079095018e2bea3e7c5190eca326a28cc7ef110a26241f582350a321f3c1d98355212a09b461385b518e51f3e28c898907d61f3c11a83b318fd14661aa8989212a09b422a912306421f3c2bb82350a3230123f7c2110e8d1f3e10887470ecb0d5406387dd07d614243de8008801b00343b247b98ba225aa3cdc6130c2a30b23bfc5d719291dc61a584030de20a523b2c9bb02d215043b381ed072a0a248c946f1840a1bc21c5c5d112bd082e1c5820a8e9f0a7414a474386522bba388c553013e1c0a1f8c1bd0ba20fc2385cb730b962dd209cc89709ba1b8435286a30271033e14e80f909d2033c05b47078ac2025c096812f01fa034a382c56123511c06370820d0cf61c444ec46e78e461dfc4a546bb843a1c42355cc9b123a321a134c6f9091905ae0b582690fe11a3630a861116ad19e638392408ba71dd487345c98c9212720c3c56d040218a417584e7030d16de040810681bb0ccc06a86f501b916c6309861516c1151621989e68a4f21442164519889a18d460882b10b6a156442d87ef18fd0a1604d82848a1f28342b080a1004204b4285c68b03e514260078898899f250c5bc44b18b6a2dc2252c293064a23fc48e448b80922f5221dc6130c2a300a1fdc6150c1e2ff21f8c04916e90e3e007874686f7491426d434584da003c6548235185d0086050802084db09b4007837b068a3ccc1c78f3307d60ecc64482351836322411a86350c2610bc61c85d70cce24ac45f814b0ca90ece0b48a0c8727174457b438f8666481a1bdc26d001e0d142a28cb9046a30fa1a2c00f068a08ec11a8c32868b32b41208bf0861b18543078c3884db003c50a414b8ab230da007c14b061a490483880f705b20fec00783451ada021c6b982f11ad61de40bc80e50ba235bc319826d0ab21f746bb86130caa23ac47688ef117a130c86f87f7210a149c6b8875302ce142a1b3c52f12550d161a284532246174c0cd83eb20e2036407b829503e90d162308649079241c407b8295144636242e8828b1af21de4318924102f2361461986150c9615e42ac865511d622f403285b71b0e15a43b3862b0b2d0c360078ae8854340344ab414b801e2df411f8c06801f0fec007814b08c219241508a2305e241c492083c9020e03dc0ca82d901360d14186826d0fba) (ReplayFast.packedGroup 6 0x11943e1892524ba210c3e9402b856200ac7fb40058f160012158c02b05620e6c158818302aa00ac21b862b0fba031c90b830b0aa211943e183cd06421d4c37a8c89191a324c64b87790ab21c7c2e8873d0e7e1e7a158c38b030605540158331242e10ec1d183cd07d22fb43558c9b191a24a437d8757072626044598c97040e0ac4648848d19250e8e0c1802b0662485c1c58bed19361d5c1d18c910db6051c50643a38662143a1cdcc9b0fde32221cac0a10746127c2b0833a871700ac0068c8a82ab0e2c11a815518090e2e0aa83458056321a0aac155131205540158ace861b1bec67142ab95ca08d456642a9861a1ebc15582a8861b40bc1cd9058836f2b5411a8abc8313142c0fa415582aa08d40c48c1282ab0554015877e8313175c0aac1b70c2600ac006864b068a487449588bf02aa18d432a82351fb505560158c95005606dc006818903060d145f6921d12561fec49388c70eae184c22a80a1105a1dec27981550bce02e418688d1092a32442a984dd0e0214b21a2cc8b068a08d46244345885e184c333892b046a0e2a0dbc02b0312326c11a8c188313060c0c481b70c6a191490b846507fe20e4190860d0e320d1437e855b0a990d1611a8c0e836f06240c1802b001a191422a80c70fba0ffc3ea83cd0f7a1dd41a28c91036e1d643cf839512250d165f98cbd10a60d121cac82709fa2fb20dbcbfd10a632ca0c4c00d031200ac0db8395046a00ac0c4800d036e0e5431a8813079631fc63d864f13610f2e0158189001a06dc1ca86350796320c3a4855918e90f2e0158189001a06dc1ca88130c6a192c60c839f9fb626c21cacc9517da325c0aa8395193506de0db82351026313c624842f0cce24ac1c5c8bf033e311a0dbccc717e6330c66086311306156465f4189879608d41e5839f0306220c0db8c5718f606248548c38836f183c3ee87bd036e0e2c60a41b7986206dc62a43cb873e060c01583cb110600ac64a802b192e09b464643cb87f62ffc5fe83cb11062fd21e5c275123222fc0cf8bfa873f060c015800d191608d44418c4b189231043ee84930f7a311c0768344871b1e640f9813b037d0e2e3ac83d307f90d6e2228cb8869f110c462433b89ba225c370430d8eb61fb47f6858a831307ec0c483ca85ff225466742eb832e0d3a158c0a10ac22502117c20508b907de050849f0ac2148426a84bb08e906de2268325033e198c158419f8c6622ba0cec633045d060e01587468207040c65d82351885040e11d824117e501662518599073e0162015c02b061a0674046808715ee192c2b389a90e2a23e42e8909c8057040c2308649061a00ac100800d030641c40cf86c10ada170435e84f10cda01f441d875102120bac059862b0989060e1868af70206067418689a90c96159c19d87a7036d040e17f802b0206128c340410380560c340ce864b0ace26a400690710202040c23a89df0b322bdc3b1875d0306038c0c2891b067e0e2a0cec19d248206543248461079241c4178808d010e00ac1868201001a16dc22e860503ee1a0484d8531078a061486d86ba83ef15bc0b384a90b321644335841706b50676015830d001a06741f19070836f1744827419d833a07dc00681b7087e0c34920846104020ef41c6419d83ee00340db843f005611849208201033a066c1de821d083641b414e847512b20b6220bc04509b10bfe006843f0c961f8c23441f7836e07da163c19d0b5107de2c691d2836f490418681b7090e00ac006819d077a14a410e84170c5211843248201058e07dc25a86d105fe038a20bc1950336118432482010d02059c254845d0b3218142b782e90306105c07187b70a6201144d741b780560c3400681b688bb18a430584e906d906de8e9818508c2192492082f1032a06dc0fb815d06a60bfa0dbc1850d021c8c390816705d206da1f1c3e3094e15b4323819f0b8201f408484f709d202bc335853087c715b4323819f0b8211742d2807d02020f8a253c56d0c8e067c2e092210dae080427a84e70e2510760478631157a26c456642ff89d2080487282ff0166171c29843e388ea147a186c02b248241c407b82d901360c342db8a6b05e203cc4d743cb88920d0c31883d30ba21de428a83a90bde0f8a1d5c30d20e249040ca80f705b2026c2db821686df15544d8430da4fa03ec07b8475033e0f0215ac80d10e509d63ac83ca80570ad413a8b030056037c325830d04822ce44cb8b31018602342b3871511f23ee2186c2b5158e09d6920817920e2039451182f1056a00ac411827504822bdc2958631165a0194597427594460ad4015882304ea0c340468af7043e129a186ca2300e20bc43888af7248205e43bc821f0ebd0ad6015882314d60bc4511800f061a0dbc0fc8241083a0eac6ec8d631bde3644224808d05260ad470443ab801e1074920817905e218c4271808d0afe174431885df0756374a2efc55512dd15fe3188e011bb636542aa8343089217441e987790a83195452483a889c741c40728d511b0e1a746f4441d85e2378c6fa8dcb011a37e41c9c5d107550dbe1868a6b14460bc40158c6b184e30e462b8c7306de31840468c7f04ea24ca186d07101ca29ac0078a2305e200ac411830d04820e4c20e84e3011a15044168d5f0f7225d22a0cd671bba030c1a183d30afd138e6a98d891bd618cc34e441d85e2))))) (q (q (q (ReplayFast.packedGroup 6 0x1ffc029c087037a0124081805316de2dd430886310ab6029c90b8138814f021c0538053810e01240818087037a01240fb8499242e41c4072812900a62fa41ca85c517b5014e90b8087047606f40248499068a014c4d88bd680a7021c0248345037a126411d9217025249040bc907101ca114c12e843508f60f3402989b117be2f0c4b0834308921de42d54053a0e203ec07b86492482114c100871d034e014c0d6425d837a012424c827901de030c34e84a517bd014e90b8087037a022c21a836108f603a41db83350cee1c9433889c50eda0dfc029895c8253485c043823b037a012424c8345025107de043907101ca01240ce8049037a0a0c0fb8499054209045ac8961116e0972150cbc70ba219ba141cbcb04822d720fbcb5704822f12077c1bd009212640778b95172e0dbc5cf419d969e09045d1413993622de2094c1bd00922ebc4d88baa8207022c0078b68812b07c40f9809508e9032e30a82a0810f021c11a80ca81ff115c14b832f01420bac0818128819700ac05080cb065e04e437980ff07560f2c2d18435052e021c30a92170a8e067465e8cbf198e1384319898312ae1be466089291f92243a0cec02b01960cbc09c9217014203fc1d585a3079a0f2c0a28435052e021c0ce83ff191a18cc1a183fd19de0da466e419d8056032c09c86f301420f2c21a8297065e485c2a380ff0756168c1e68543028a021c30a890f01720344066819d03ee0a0c671839319bd0a0e1a18c9b07260da467341f788a21914373897f13d648820cec2ff199e332c664892909c21be41c041398056032c07f8746825304a418a828306c1040e07e80f9014211d4175857b09464a2c2cc84dd034a4abc1ae899481970b24065802b03ee040c19984552246322a081c0cb020600aa065c2c90056032c1e58333086a115423d83cd242e051404380a10c2a0dcc1d583fb056a04e41ff840d033e06743d443ff999633ac4e58ce4833b1dfc0ce4139805602841d58139192e19146488c93010e00ac319871f09c20ffc4b0854901ca12b409285e5103d0ffe1ff88b8881b23b41ffd0df2232326a15ac0870c2a00ac0658333242e11541b980a107560fec21a847b079a051465882b5197218cc1a1911913060eec4948cb3040e22cc09c8269195d0fee31889b119350dce1998435242e051405090712482288c07b80f305b216dc26c80d109420dca065c3fb01961d1a1fed0b10ffa164a065c3550c9615e48388a2305e203dc07d87ab01ca0f8c0438241019636246f587eb140606721fdc747010e0d5483882f101ee03ec1f182411a2a09b468f43e388ea0fb450643ab8aa6156c09780d5140d0e261f681f485e71f1c2e142c9846a021a15accab144635f210fc3890f89021e015821f028a302c1fe82c9043e0ad41d5921d072624848a380870c6a0bcc60843ab8756306215ac2b5180d021e5f6808718290b26015821f066611548918c08856b0eac015821f028a10d419982970b4611441e683e307fa0ad462a8c5b0df20da40009202856b0ff42ad861107c60fec015821f07560d0c22582b5182210d437985a3052e0ccc2ad8635028a0f34228853f09c20da464186e70c8a1afc12382c90e321f1c07285c30a9e05e423343698c2210ac3ab921d0df20da449482591166293416a43fd8056087c1e58c0e87f700ac07f8bec87c700ac10f86f318110f2e19980d500410eae0158737043d02d619380b4856b18d42e882b514650b2619786451fb20b243e380d1019a25fc2e1421f843e1d1a164c0a10249087e01580ff0796087c1d58c5d18be30cc308863320e2288c07282c918c50eae0158a23248205e483880e505e20f2c10f80ff03ee0eac03883e318ea134461d43e387ba184420f83e3064e3ed4248889087c730c41b6c7790ba20ad446d422f845e0db21e5c64b02f613bc1d5c02b01961eac325867e87470f9c3b8436b88520daa1cdc8990f2907f621986ca830318640fe408d811a0602062c757018900de27c8036833b18440ce434f883e0d3a1cac1bd09150e3e20f84ae8717212c838434594e200ea0b5c76902d50a2e4f8803a84770124346418d89060a2a0acc40d02b1051621a8144828708043eb40ef938200ea045c3550a1101a60a18068809307040244037806e022a065c02b0c9603bc30a8241031a000c07f8d8314460bc483892411bca37844fc8dc101ca05e43bc86310ba2032a0c6c235048200ac325823b031a19fc66c423b80560d54081c1f70e8d03be015864b01de040c11d800318ba03fc20f8c35144641c40388c6d18d2087c07284af0ba21c7c152c52f112108ee0158103031a1064633823b180603fc63c8c3f0c66156438f832714460bc48388c8318b603941a788910ba214ba0c6c74700561c3406a843d131a08941d5818d08c24a3451182f10c921c9442187d8820707dc08140ef80560d540fb881101de319c11d874483ef03fc00740ef81aa10e41aa870d131a0e3a015c02b01de08d460240ef868a00ae015823501dd060e050849f03ee055626a8a7f09b903be55b8183123a24ac45f81550562184c0158635001a087c32a85d1182a1b046048757123a24a4459892710ce248437d842f0f4a07ec6058c0f1822112c1a190bd054a03ba158c0a10273158424f8138830730640c18155156e115421b862b0fba0e542a1830b0aa2) (ReplayFast.packedGroup 6 0x602027c0091bd9012606a89e0801f1d4c0e8400d8356170a004c0d3001a003c5358009102d00ae5958a531645008e21c83e70de20e8c1a5919d080604aa006c009001a08fc1218c0c801b00341aa80090c9600ac04388fd0c9203a4342924120e20a0c0ce817901ca06c40d98023083e0904222806d064e2d4c5ac8889111e22441a186330ab21c7c43689090a5e055c1d4402380120d5401580870c9623f4920800d01d20a0c0d881b300a62d545dd8707178e0d0c31983fd00462f22015c0090c961fd43f382f11446490457b81790c621744015824107ba023c55f834308861de41b683a910e221b44468911069e1ce43d0402b8012192c3f387f514462bdc2e88631248206540bc800d005610f483884610c920bc41aa8b2106861de41e9804f009218ac1be8065044a148c0a1810280cb2c843fa802b087a192c3f380bb00ca04040a1852300d2087a032cac10c2a2cb4585855b08921502024c049158d013e3bc9085115609d2024c26d1661008e32482010ada13d437b84e709d20c6c0c38185250a23a436982e8801b012401180090c9621f43ba83050092487449588bf001a008a024c14b0045009e223835a8047008c01386130012192c3fa88fd012e29ac9208283033a06c405a835503661fd432588fd012e0a0c029861317761d5c4c081470a4203ea013c08712e6008c57b8009010e192c3f382f1004e09041c98abe804f0e4c59040238046009c04382411599009e00480871669008e0048064801b184c11f81f70bb6067a004c023001229ac04388988013008c22a800d12e600243248027065a1bcc184849d0cf20a32013c04915d500260068023004e1bcc0044027809206da006c02b001a009c024c02308aa0d5403882010c920e2c9209071009210d44b985a3012224f42db83bd027e0614146899d123e1c84106808b0e1e013a045c0d704fe2782024c227004601c40158a7907162acc2d88049037a2bdc24c89b0809300ac011807107162acc90e892b117e1d5c2d88aab033e2abc4c992970a422a94024835080e3008c03887dd0a7e00ac004407180e2070400440718046192c03889730b462bdc48682ab07d204d2038c02b153901261e98aa4804701240078023010e022c0948071014d008e024800f00461d940db404986aa008c3ee845502b210dc06989350cba474c04686d1018e485c920907108d20edc1de897310861b3c15d87be8047008c0e0808b0092003c11f807184722fca024c1e3019606ec0118049027207040458235248241c4072807104de06a443e8775030a0f142b94071987631d403885db243a156438f8366846b032c3098023038208e42ed921d125622fc0cf851883ef08e45fd41e3847e008a065c1bb004604e40e0808b047e320c61f85db01964a5c137907118f2316c61680e50dfd06ee01181bb0c2608fc318864b073d06ee011814b847e3062065c1c1019504e601181c1011608fc09c897315ed04e6452841c8047192c01180d3001e0d5409c814b00a6025c06a907101ca09bc5d58be916ba12645ed921d0eae156438f892111a2451c27687270e09052e54e813981a6003c1aa8023086a115404382f1020504d61c98aec820749040ca8649079241c410082ed09e2106c3dd893f058d034e44c80871fed008e011907101ca192422a83c9248200ac0a5810317222474550892b00a6025c45f8bab174e06a4319855901a642c42b081351751040e015800d004641c4072814b0602192422a83c92482003c0dd8053012e04e40fc810317362e5c0d486330ab2034c4c18b990ac204d2081c0970f4a247414985b5020506ee011907101ca052c01586e282a7054c88c414b801e00ac5cf8baf1566109c1498325012e2fa45ef92970c66156438f814b1785040e490853b17b64a5c5df4023805604e401180cb046a12c408141538a7624820a5c343089210142f8824b0bd504e613c8b4e825308fc053410394263d0a065c0cb1412133a07dc8cb0376053c0a98c6081df0a244d640978fe203bc04380fb012e0e4c5df40978b3e49042db907101ee014c0d38097035903ee07d80ee812f025c10b40fb8c2618c42ac89b081df03a40438b8e81d3174404380530cba29ac0ce907101ca192423083c90c5a18c40748b55178e1c1c30a871f033e23ac476914702b6153c24784df17921bac069870481d309045ac85590e3e0a941c740cb8472133a053c08b020608d45a8405380a6021c442408d814e1f740298211010e012411a87bd242e2d5c5a78333004626f45ac4053810e012402980a70662040c199808d16de2d245b38b6507e2214a046c3310666021c0de8049011a078c08d80cb174a2f445ca85b517ad032e38a8049068a06f45be82790e123ee406180ef173501965b08241179d014e05380870092014c0de806516de2dd43858b490c62032c90b8b7880cb029c02987f114d6021c0de80490932114c325921720e2490407280f701f605e409480e900ca2eac5ae839517b61a745cd40e988a6080421a833501d211ea094c62f0c92080425e82ef04fa1bac38e849a814f021c32588fd14d607da032c049068a06f424c828b0252019405385cb17522f642da8b98825301245e9814b17ad01965ef806517c9029e3a488df1731014e0438049037a014c0538a6b16ea18c45b78b49242e2de41f880ca814f)) (q (ReplayFast.packedGroup 6 0xca6192832902710d7619281b686b71c7c8188033212106e61998435037227321aac1510b290d46286858113a10d3e32185ec861b0b141fc8910831304440c44187885e1ecc4618619030d0be610183c705f20d6214fc1bb06620562133cc230df631c211ac267061a3282054c8f901520a7c37e8234868b3e440e4900a865b155c02742f383620ca40db426b8872106c135851b01a20bca18dc12904a608cc150430581a221820f6c28503d90c06395872f0e621ce486242ff825209dc4ab8274843710e410d42f388120ed2176c00905a310945a0400980120b42174c0090f59016e004805a8033002400c428f80120a3a01dc00900750b9e004849685cb00241b142e380121d0213dc00904f50b2600482e2849b002412642c780120b92122c00904890aee0048b9c856b002469f42b3801232da158c00917590aae0048d9a854b00246ff42a18012321214fc00916750a360048d7e851700246e442838012377a13fc0091bed09e60048dfa84ef0024600427580123382137c009199909760048cd684af00245e64253801237c2125c0091bcd090e0048d46848300245db423f801236a211dc009178108e60048bea846b0024582422780123532112c0091ad108860048ca4843f00246ad41fb801235520fbc0091719078e0048d38837b002468841bb801234220dbc00919f906ce0048d188363002469141ab801234ea0d4c00918c9067e0048c6e833b00246264187801231f20c0c0091a69056e0048d2a82b3002457c4157801238120a5c00918ed050e0048d30827b002461e41398012362a09ac00917b904ae0048ce88253002467a40ffa37e03fa080c009007608f41188a6d0aae334207fc039200103ee92d84da81d702bc08886b8801b1e0c00640e98bfa25a41b040c588be03aa056ca6b001200642bc40878c4a186a021c1fb04ed00fe0048043010e00fc00c8dbb190238341ee9119125a224c11988f119e229ac6cb403f810e010c151803f13da02b406280bb020103161198cc2815b312c641910517fd021e0048043010e00640658009003202b406280bb01fd03160048019190a441460040ad80120b9a043c0430546021c01fc7cd09ca490401f8195015a095c21f40ada0e21184100841b0ea20de2043c0430c82021c05680d7126202ec11989ed19c60e9467740bb87ba0ca434c86fb018a081c15940ad8c8224c402180d7054602ec5fc80ad17f902ee4f68043010e111c23f8c18810f1904043893101ae0a8c1198cbd198202b637e85cd15ae1c5438b80ad2175021e32080d71892173449880d70546311437e8c4915ae313c38a87170739010e00480bb0086021c64080cb046633c2043c043010e107c05d80fb0d0e1f3427280e9190637746cc907112aa03dc445886504a60f8c70440e9810e010c07d84e50f9a24e432180e90c421fa41938d0681d330ec19380e8820308cc67940fb982a08cc64b40e987ba1fa4507861d18f603ec6364043801202ec02180e9190a032c07fc23319e903a60218087017603a434387cd09ca03fc920907102f2065407b889b01360404094838f1b2a09b46c041299112222c436815b1a2e123c6ed40ff89d60f7420f8c5b187e49043bc834312aa05e495a83a881d3010c05d80e90466326a074c04301763062021c087017603a4065800907ba1d04081862122322484493892d228e231c449848f071e08cc6528cb719d218dc02185530ac2338437c84e1113e03fc2a5854901ca121207fc5af0b5a16842834043801244644968893046633a41c78cb7194a33b449388670eae107c07f82b1199a338485e86f909c2155c02185048207002460b40e9810e190407491191242249c496886d118e224c247838f02061f34272924102f2345c2f68d7a82074464496889304660e3c49488b30c4219042f68ca319660cbc2b280a1126233940978cdd017209a2074c087017603a42b29241032a1a1c838889b0136041c27287cd01e6136a074c0d70e2e2fb42b286410c72111c3ab83dd0142196c30688950fd224844938321105e1fdc096812f01ca088420986dd0e6a1ce426e81d9215d032e5358578810f002405d80871b7e313c6de84230466331c3e684e5248241c46d184eb1aee36d40bc80e50ef20f5c4aa83270e3e2152043c009010e312c6dd86210466330c3e684e5248241c46cf89391ae636c40ca889b07ae0c9c1898a171b5a1d4c41b8952810f002405d80871a8e3134119867f1989021e05d808701961594074410188ea0e22074c6430f9a1dbc68784071a15032e2b280cb0c821dbc31081f9084a1e941198cc1015a15ac2e686671242249c4638583092a32fc2dd84df09c203a465e4087983a19040438bf30f9a13946208c2f188e101c1898c49188a03ee2b1876e810f10943d285ed0e2e31243aa86190cce021c493892b09be231c07d8563188e138462240fb8ad617342c1849501d2311425b90a081d3189449d40d78c46034e2b28fae819708cc64e40c78012095c00c40bb80122b5c00c40b58f8e0a7c18d40ad815a33043aa8cc6815b1d5c4f140a78f060fb204bc09713d202b483e87912191025e3a988e3015a42dc3cb907e811f002464c408d8c8a0bca045c08b1a6e1d5c687408b8eaa1d6468940878c7207ec3d2813c80e33cd4918406d8b9a3fb40c040658df61be46a740538b9a) (q (ReplayFast.packedGroup 6 0x7dc1628181008e255c500815b0dea0362023c18524820edc535907101ee19248cd8179020600640d58775079a02140d9844901da11e401981b70402114c1e4826b08620fac0fb82c5030201ec20a829102861c7c072892121d20bd405e811906020b3c02385570e720d6c24f815a808f41c408881191f76081c0238ff2817b061492083b7036600640d587a5020607e4324919b08f200cc0db907101ee080422983c902f21dd41e68085089203b413582910862248411683470692050c38f80e521d20bdc17a8929121229ac1f581f7058a060403d862101f6045437a82c1025e154c39d86df0ac2056c0a680bd0182039c0b64115822a0c0207dc3eb03ee19248cd847920e203dc1008453079209ac0c2877502860394920817910120afc09781b90aa6078c2ea84c281db06cc0de82e90cd24462023c04707dd036692084530866001c23d8649079206e48c1912311ca0e0c0e8408594d606ea03dc64908a60834079816b059900ce0198057803206aa019c103028629ac83880e50376251c0d9402781421594097401da0ce0074840873320f50076833801d0e5a41e200ec72920cd001e003801d03ee001c1998026800f001c02b80ed003a0cbc19987190066046c06c9241030a464426a4033806605bc38f8bf1046e30ca019c231047a29b438f8cac800f015c00e832f0666001c1618fe90aca072c8388664800f001c02b801d0666159433280d9248206148c884d6800f190400e8333000e08342308664800f1a8c354864100ae03b400e83330aca40840038155211a418c08083f30a7a4902003c5650c8203b400e832f054600cc003807b0242427a03dc56501f63e4481f8061010900ce32085ed01da00741978333020241c406c9241030a01ec93c8032839f0b0c7f441cb822e1372080c10102de155c5fc823718b905be5fd823718bd05560ea81cb03ba3fac8038f8d0276011c2f6816e8243075c0e6876f1fe643fc80540338f3a00cc0e981dd1fca40e409d816f02e203441318fad203213ec12a40338f3a0a8c7c581d51ef604ec0b7817101a2098c7b88f8509f600ca07dc0fb050e15941a240fb8aca3e440ee906a81eb17e443b40e987c2266a02bc01d00ae0ccc33240578aca03d404380570c86080400e833306d20fcc1fa86d908b210e41a58055066a0e5c25e86b1245203a4156858f0fa103d6838801d01da045c321876f03c208a492040578d6a015c8f091de81db007401d8087003a0ccc34440e988b621e2038c5631229009e0d8823d0205007607680e9039e04842b2801d01420cbc1908027084a03d47d780fb0bfa183431280b901a20ae403881f303de0f341b88147088211ac5a0888b0df2209c1078a1f18d501c6038815509aa1a9c7df415589820204945407189b613740408fbf0ce24552013c1210aca245413282b9043618342fe8155065e073c076802701d210e40908565003a0ccc19080f5100630640fc8423046633cc6718cef19d6202c2b586370aae138423585cd00e1099607481cf0242028419780f501f5086e069812081db055419980ed1a49055656b812081db03a421c81cf0242159400e80a1065e0ccc07a8faf0bfa18343128c0d01f602e415c88031a3a05346688d831bca370407684931bc5053637c838712ad03ee2b2812702aa0adc7df86710d4e03ea074c1cf02420074050832f0666053407483ed071a07d2074c1210aca3ebc199832f0142007409081cf029a15942fb821b08b603a40f783b7034214443ec40e98666048422d832f014200740e7814d0aca1e64074928b024e0154954810e829b159410d814d07d9086e0fa81f3027614041c2817483b7155c48041cf82420284197856514461a1c3e680f3020e136a07ac43902421594330801d01420cbc31f91f3069a3ffc2fc85fd0c4e073c0d18361024e0adc4c381db03ea086c20d80f5138a15d492e84d50b7a1f6210dc4390f9216fc25c826505ba004442341db83ce086c2df84b903b6103c1658265875e099416942cb88720b74008839683b710e40ed87d905ba0b0c812421b8f9216f40ed84db043649520e7d1f30bfa17e41a6863f087219840f7911b0b820de40b284bb0f9225e20a6c1a50f060de2090c333015a05ea06bc233029502de52a8c90803b00740b480d700b5022607687e50821007605081ef003a188c19980890bf602dc4e380f702f502de00e8623039e0ccc1824089803a188c314862b0c1a073c050832f06660c840668121059607d40f782d9079a1f8c18d8089000500760e780a1065e0ccc190801d01aa033409082cb03ea07bc16c83cd01ae00643f1831b000609cc044c3730df20bb4196401d81a617d40e780a10666016c1d981ef07ce02dc044884d0b2e15c4182801d138e03dc0df408980320ccc02d83b307ce10e43b0814d01120c1616c817a811300740128299037e0b7444d89c5011102de02d83b3014207bc21c80190bea073c2b6897f0b2e081414c814d05ba19144564089811202da0aac155024d073e050832f002a004c06884a3060a016c311856523be073a1bec5fb20210de64ca91f286e742cc37c800285bf1f7c16f436f8c7e16221b6c6270f810ca619481fb064e0ad21b4c0f720e1046608c9070837341c407b84610372259a150c253064e0aaa11cc253054208f411c4367864e04f41b1c23d0561) (ReplayFast.packedGroup 6 0xdb4071413d8762038a09cc0d1109104de009848880870c94021413581ea147a067c0cf049a04d4496889305e611aa09aca5304f6093c13f412b866e001c19e4125958e08cc5984121965e08cc562411b8ac2157c0ac4119852e10d4228841a821f26f40ab40e9a3c247ca073c1f503c200ea03ec1ef00f9038e00c815881a3038c3138158819b4a9c92d8314817b03a4400405d8bb20172004c2b306460a4c00c8129001204ac18988f3129e09d407286b280470c2401140ab8ada22b2048c0ab2196024486c40ab81561e1c3c990c2815743343c490b881231e34860407d93ba00ea03accd50462318a035c7df12f901a63ef854480bb0f643aa830d0f3d012631f80f5061d010602e83a1005f08cc566401f920e008447e4017846e023a000c159000e481c000800f88aa02f2000c0a1002e003c00c84350002007c05c80d5020606ac0a180e702b5007e00c800705aa04bc0928299021e01f400f856106fd007e10486090d5a1362000c017001e051400c8007086a000409282b704e226fc1718291020606cc0d582e9037a023c218911908961e947de4001802e05140c5800f00d6006423783cd000e10d406880cd01aa0a0432982bd04e219d433882c3000217fc2fb860308360d041ba859b037a0064003810303561dcc0c040018fb21e144bf801f06a6106c000802f037606ac0a1815b037a023c10a82130b89007e3f981ee802f01ac00c846f028a001c21a829700ea046400b804905b603441388671048e1f2c06882710ce6033400c80410406007c0488069027e1a4c1774041800e0a5c1388671048e2674055864c802f001c21a86f5008220ac3578001025e005c009809106a6266403486830492147208cc2970032001c16a82d7019a035437a8365138a000412380910f961c84812806905de267435681610b3101d614b8145000e01d208ac17503dd01ae0358158822310cc2be40fb80fa0a5409840578aca015a076c61d04d20ee452940e78c42053206ec04f046604aa06cc2e70495033e212842f03f5026e920807920e101d603a809b022220ca060c1c91ef10256259817080530cc40148451114e139406787df0f062064320878f0902197c1db87150076025406080cb0462403c0bf8c148183324464380c117d9025664d823118310216458808480f708c401d4057804e02840c4812c805300a4198878f01b100a606e80cf0f060cc43e3845108f6102c18b83bf08120c642d187db00f6015c00c895b01b2025405086930e2e00a204ac0e7020606f40db81e3054e161c04a40e7820606f41b58095812a060203dc95b037a039c1988451079a11ec205807b0902015c06781032232249c46387830f8e078c3ed8317091e0efc0c082eb08ea07b2073c95b037a0f7c0fb40cf93a2033a071c6270031033e06780dd87d20362067c3310902033c3ef8102819f0cc424080cf0fbe050a067c33109021f7c2d181b70662465c21b84570902037400d80d902b60d6406740dd8fbe06aa06cc00f0735032e06588e11a59032e37d86f919f1030600d8c92810b34b460c81ff1a6501ee22b890a808f008409440338e2e05c407f402985ca4122010c00f036200cc014844500f6008411e804720e20d5c09a4047801e02b2010c02100f6003c00c80cb008d01ee03d819f006600840078a6b065200a42228c050df61094838814b01ca03dc38f835f120a215c42c855321be223c0c38fb503060b2203dc03300520c4c0a5402994d604f45358021056a00cc014807b047a1ec4158818d07ae0a3203dca6b005209140c683628053003c010807b00520aec0fd806f847a3012014c00f005229ac01987a5085e1bec0378139047e0a4c0d481f91402248429d9297051501be0428033001e29ac010832900dd021601986fb00f6003c0148a6b00420ca412b82b104824a5c22282930c0208ea03dca23005101be37d823d027a06741ed844505260abc4784029806601ec37d800f14d60084194801900de0f14014407b801e00840fd803f180a011e11e82ba8053016c00c8028807b10e4104831d05a90086010800f003200f4065803a807b00cc5358021007a07040238245001e0b241b38273084a2d0437c823d033d011e01e8461004229ac019800f00320804178803b008e10e41a581c6808f08f42128273027a067c0ce8327088a1be41ed8b408043008401ec00f0361008600380d50042040c11e81f6806729ac00c800f0fc6038c8e986d101960b24324846100660804150904b007a46b4392925d0f020a6c0c9403d801e006406582c90fc60a8412982ab088a038c38c8225008e23c2019c00f0032094c1908007044a108401982830fc6032c1648a6b007a0aaa023ca05111100ce00c82f1001e08e200dc62101860532007c08520e2039453580190206050c0d5871f086200cc161800f02b6409409b855709c2076c490835d228e06e434f863703c5003e53582c3003206ac081907101ee3fa40078561013a128426e400f886241c4920801b035a06bc41f81b303c607dc3bc85d507b20b14873800f030100ce042810320e203dc9208453030a4644023807b1252214405e81b7006610b40d381ad02b6027410b40bd800e449203dc0190356230c4ab8a01036e03740ad4047830a1dd40818019035610c4042924102f20f341db8033036606dc22480ed07d6)))) (q (q (ReplayFast.packedGroup 6 0x124080909d03be07340eb8f8f20123fc404e91ae809f002431f85650cb5007e02c800501b2011c00380090162013c6928bf702ae007c32085ed1929013e05880d9009e2fb2058c005046e02c40238c0c816308c4002405993da0022027c23d000900963b3813e8027347c6908c0d0b0e3432002c00900e2002401d8005002615940278009000e016408e84dd00a2038401280b1034a47d408a40b180b2001c027811d09ba014407080b109b6217c08980dd08ae43c4953831e80b3011c095800906fa011c0038059024e04640698ad7087d01660278007022e0c1c26e84db00b2033c4d684ab0732041a067c007008e069401f80ce80b303f407c8117000e0bac23a80590af5034e22b81270dd20be4142404f809e034c003885f023a044c02380090cc204ac22b80e7251606941cc87c706f1039e26086a700a2274c929825f01c1034e023804f0256028409380f9060e03f41cc928b01a61a9c01682eb0955034e0238009009e04ac050812701fa0bec22b928b00aa0eb456b8047000e10fc3da80d30011004e01d80a1007600141f381f301ce43bc0d281a10026013c953816509b6268c945404f8aca0022009c0090aca0f9c00481f30342039c14a8165032e011c330812b08ae15ec14e881b2155001600280090076011c009863f0aca02848f985fd009e031e09583ed08be463c1bd8085897646440f7874f06e1013e004856523e6189c02480070c1a02841e680d9008e0c840958307024e02e40278d2519ee303468e801b1a35013e06386ef088e11ac168888b010a33fa00ac63f0b3a0c3c4e44013800a002401d80070aca02840098671002a013c26a4015802619c400485650142001c353804f09b5004e02380d9001215940508013067647847d7800880270054009828903de0a541f641078ce2013e8aa925b009d012606c80070091001601d80a10009033e6068d211a36347c67b83a51a19001601d8005001207cc06c80e7027606fc03c80070f9e15940934049819e042411a4005801200ec0028565008e04ac004863f23ea117c05081f301ce041c0cc8501041a1a9c09384d5060e16f48c74005808e00ec0958009069a001408b811d02460a141be86e8800b00242b280470256002407381f303460a5414e8205069a05942bd80070cc2012422f9229063e082c3e38004821308cc06b40058e2a032c002410783e6039c26e813b13550376023812a81b3011c535812a81af301437e8266819f011c0038064818303040e981c31efd03060608fd6818f108c2108c04801f003c0ac40c58b6e16e408340218042056205dcd1f0eaa349205bc7d1012d02b606286c304a101be0908adc80db042c084807911e9014e696815b00a6346c43d8af080a702ec6074003816e000c029834f15e1014e607823d0076000c3e6805316462ce4203853480a7303c11e803b0006014c0038687248206541b080268007118c0ac819f047a000c056803a80b708f401d405395fe01bc01d821f02d63284178846124d6031c6a58d59069e35742038d56803f054400f404f90be049a023c0090fbe008e4d28008803332545728adb156a0d54568401788ae008a004c05b008e00240c686e50031002600c80090042005c01d4019800e06dc00480190042013c15281291a4a043c14f404f800e002400c827b00b6011c0bf8619085e1ecc4938929118e21440ae804f0656426412c80d90222051c078806d00a609e2036c42d0205013e0038009003209ec0bf8619085e1ecc49488b300420a7c12580d90352053406e4047809e01b4023802104b9011e036804700420a3a023c007001201b4023832102fe18640238019004208d412682d0808f0064023406d809e06c40278007001200640bf81ab042215dc00c82c7019d013e0048019000e0a7c010804f05fe09d413b82210a4e24a2027c007036e0a7c0bf80070032002413d8021009e186421787b3124243a40a58142809f0a7c11282a5021e04a2004c019001206aa00fc06d0ccd002600380090df606da004c009000e06da004c17f0c32001c0ab87b312522144004818305c200842bb805b0656426412c80b9003e1124226826f04ba0d2c1f284330722013c1cd401f830605fc30c800702ae1ecc149892121d2002401082e30f4a016c1168341003e0e6c21986190f6624a4428909901720cac12c82e10aee0fac1c8804f87d610cc00c845508fa2274005841b009e046c296404f8d621b543b586830389007e010804f04b90026010800708c61df437d801f0306118c0038157004205fc30c87b31242052487482e1004200240a580d68013002413b404f8296013a0bfc18102fe060e14f802102f505fe02d82e1025605741f583b282bb00841cd4157886210bc6024155886a0c2a08cc15502ae05fc05083eb07d207a4286821913a247943ef8641030a48cc2af84b315ee1d340ae81190306173457a4185a3ca275c26385f91391060e38a87170196022c85d417f840a080c04c415781422adc050817f02ae2b3a0bfc0a102fd04960928ade82ff08cc577416f82de08cc402416f824a1d54566406580ca34920b6c71501963e920b5c233180905860008243223230120abc1e9248105560508158819b45cc06640a98dea02a2044c63b01110036322800c829b1874134403f88c600fa0a5c325119d051643d8020827f) (ReplayFast.packedGroup 6 0x30c0b183d480ab18f48c483eb00a902fe2e685d500762d140118ac68177073c06940af968a054456640ab847a2ada052c1df1ff1011602291dc811b01fc07c406188b2069c2d9405f818603e202ad0ef0fa101260288152806f03f438b400f801e000a00ac08d0d9a47c4078808d09761b3492480cf1446041c068811d00f6023426486cd01c6015401b83210dc24624347804900be005409880cb01923e5485d904100c23ff202fc32100ae017c02d40379446041c068808d0992130436680e300aa00dc002812b1fba0cfa01bd189038201247c3905d20ae00dc826406180c202fa046c0cf01ea16fc4e7808d014a14cc08c84d4814b033c07a85bf00f60d3402a80b501321352046c0cf02ca03d42e081e509aa1a9c0744083819e020a042c56d02ad020e06180aa80ab041c068805100d6041c071808300aa01ec26e81eb03ca052c94d812324821374050810700a2000c037855720c9020e041807b01c6041c02882228107020c08c81f1020e0144071806301a201ac26985bd012d020e083805101a2038c0f781f5034a020c1d786ad010a136c2de808d00f6038c1119025101e140a046c10700a2034438a86ad01c607641d7807b07da11e421a837e805f00bc572408581061ab407a80cf0982235a041c10700a2034403584dc8083010449488b3091a01ba02ac0550ae900560f380cf01ea170425d810701a217f40a5811d02ca057c3e4801506e2261c38a401f82de007c0924067804e02bc096401583ce033c07a85c109760a5405283e7002a057c0b283eb020e03442fe814b023a07ac04687c9018e0dc40428987016604b43d388f920b640dc82980671fa1012605d80830a2e1d5402440b78dae02da041cc9b04663062000c083000101d603a8000808f011c0004015802a0002056c0ad0001055e85f800082a7275c000406d80da000209ac1350001053e4a28000812b0254000405780ae00020a6c9370001052e1bc800082930b7c000414786de0002074c0e9000103d607a8000828712cc000413f869e0002013c027000104f6289800082530d44000412793aa0002091d1e50001021e043800082431624000411d9262000208bca0b00010456343800082272744000411190320002087c8f50001042e46c8000821322840004107a3e60002081d227000104062f4800081fb2b5c00040f99f5e0002073c6910001038e8fa800081bb478400040dba3be000206cc2190001034e2868000819f18fc00040c38c460002058c6430001023e3f0800081131f7c000407f8aca000203dc661000101c632d800080d3196400040538cae0002028c6250001010e0f8811903dd00a63208000804301c4000401b83ae074c7c9400f8aae2bca000c0010382010a000c1f702b2001403d920702060084171807b02b2000400280e3001e00a4228801b044a08848b7822704861e9421881610eae112c1a183d312422604116882f028e0a448b6805102f248e403f401b837a01ec0078159005206cc034834307a6040c461892110da0eec0a385dd0042038c04781811466078c322856d0286014403b801b033208bc029406981c606aa007c10300f6003c00081b703760a4c07181bd036601a40d5400f81c601ec0dd8159000200141f4835d036e06f40d5800f0eae1bec34a404380420e6a007c159000a008404780e30356003c0db845508f610cc0de83d3008606cc01481ba80f700840bd406b938a1b12034c43103f21e940a9405187820562025c00500960142031c6ad13c9016e3a18ae68047000c37c81590046000c37c81590a1a1f7c4e892270a7e46fc38b929f21a9009601d8025086210d40ac89d1008e1dd41e682c515e9009600186f902b2008e57380df0e2a030c3ef8fca8007000c56d8023162e00945968ac302b2489c03d402588c6000c06d402380062b6c0118b2d04662b0a011c02300762b0c001823115b5008e0ac802300d62ce2011cac302b2008c59191fb167a10ac3338927118e123c16f8af680470d0c1e98023167a1774561402382b20dbc57b826d1585000e02d8b23252e2bdc0118b17004a00ec0ac8003165a24dc59e8ac307be1d5c2ea806880b7008c58b802500760f441a18003165a2b0c0a78159126e0eec59e4023804a00ec0ac8003165a24dc59e8ac30862190c0118b2307b21f7c4e88775058a12cc59c40258006018c596400382b202c423081591586009457f8585167a49040bc8003162e08f401d926b15ee44641818d16800711840ac8ac3004a2bfc2c28b3d011200ec935800301b22bda012c461019e2c5c09e80d300b5000e0128b3d01a6018c0018b2c81b3101c59c406382b2020c0698aff08c249ac56187cd16462bdc21a87df244e011c4508b17079a018c59c40d382b211849358ac30f9a2c8c57b80d3165a1f7c91388a1162e09b459c40d382b22b0c59e87cd1646110c1eb87b0819f033c0ac8ac301a62cf411e87b100760f3c3e68b2281a7020c0ac40cf82b2110c058cb230f9a00ec044c23d158501d694f89d102550146028812e80d3174c4e84059967a2b340618b06809f05f4044404984663252023c7df0ab9008e0348158803f1d54572400981b61be45668ae504663492003ca7f09a9001606c8005003e001c0238075046e08f45ff4007800a070406c8047000e00240118059009e189431186590e2a)) (q (ReplayFast.packedGroup 6 0x5f4005800706e2005c02c8f9a802f00140574013800a000406c8089001e00ca008c005003a000c00080d9001a045400484e102260224007803b0f06151457b8637237e00e438b81711d363a5c2e780d6801b00a40448142801300a400080d90112003c00485450286006a004c005002222ec89e88b910ca0004087817901b2022400e800f007600240098101237e001c00a800d108a2b32009c029000a043c0bc8089233600742e486ed02261dd406c8455001e2bdc13e8637018642140038b44802300a400280010112466c00e85c901ca1c6406c800f0006207431b8af7029204040048037012a03fa004c029000a026c08785c9040202248cd8455001e10cc4a68013008e041419c926300ea05ca003c00502261dd406c801d001e00ec00a8025000e2b1a000c00515de001400e8001015600ea000c005003a000c00f861f03f2008c17880110882100422189b924d61a0457b8001164a002401584e10c6e059c2518921110215a40ab4011800a008c178801715d90026002802305e200740158927118e000c59586f9003e187c0048b270eaa004200bc0170042008a00bc0050046288c57b8779248205e41eb801d0006007c30f86f914a61ec4168840712422b9c193886d0752345c1a08027074e005c5874027800a2baa008d10d0b9a081c7e180111f81008e00284fe803f001455b4009800a002423180b9003a000c07e802f01da01ba004c009003a118c178924120e20fb434580eb03e9002605c801f00110086002800115f5007e002801d0006000457980ed15f50026002801d0006005c23181250c2e02e407e8009003e010200ec0290239006e0028032800f0f640034013811214e2003c05d07ee0b12002c0210112008c043807f02464904009800714d604fc03f907101ee001404e80bd07e606bc06280f309a612ac03182c300390016838802d01a2001c01d807f000a009c09780c50d1626dc38a801b00ca074c052401b805a034438a80070076019400d8f78802701fc41e8013252e0274074402d80fe036a013c07f09aa04fc043804b134d008e0038664804301fc03d4015957e0094595401381620182006cc4f001e2ee41188cc7028a2c7a003c0a100fe0014013800704b6005405c806701ea003c07c80510042008c006803f0025008e007807f01f2014401083ed00ad00860028027014201fc096800709b6137412d801500ce038429283af03b203ea00ac07f00bd001e03f805f000e010c03f80a1000a009c00a80210195005600a807f0142001c0218005004e013409680d514fe269a00ac00700fe015c007814b002a029a003c07f00ae003c00381a5002a0fb2003c00701fa008a003c0a100fe00140968027005a00c409c81d9000d00c602b802d07ce001401380a100fe04b434580f900a203c403582890f9e04c40c889a6805b028403f8005025a01e402b8067001e0fb40cb802d0096001a011c0450c7a1a9400b876a801f00d4011800f01422bdc08c808901a6044c06c81530206011c094821d0186014421a80ad225e46fc01840359106008c00780a115ee02240a9810302aa030c0288717237e1c54018c0a900a9003e011800f006200a4090810301a6054c09181111f8a030c028807f01262bdc06f80bf01c500c60448023007a1364007848107d21154073812908160332007c089007a003c26d811b09b200d400b83eb23d20ebc0188846806b053c002803505e2043c2e484530212065402980490d6e13c2024c03d001e136c08d84d9095605d433a81f50b4e043201ac03d001e136c08d8005006a0fa40aa803101be218c7d44035807a003c26c8023022608740a980ef01b9003e007807b024e12fc024805b006a044c1f5802322ae00a40a1879880b711b423983e907d6053c011803d03ce02048c891550cfa169c20d80530b9206fc0a08157251a0242029c00501660bec0364049801e008c953803d03ea07cc09d80812322455402481bf029a042405b4049889e0f0c204830a801f008c953803d08f207d40f9813b0102464400780510236036c26e8137037e127c3508174801f008c23c81f30102455433d867d232207d409d847708e2023c953803d001e13740298069009206fc10085c90e96182c24d801708ea04cc4204049807a1a841308096801f11e40f98005001e464401e84bf20dd011633a8536807b044c022803d024601fc08d80490175015605f90ba80930fa444185a303fa015403580a901be0224431810b01163f1a022c023247500f626581228047048c03f8049028e2adc57d80890202008a00bc103018602340b4811f002e00d603e811903e1005e0b480710b321da40ab8607018e00a407e8035023e3ec42309069018a083426c809f0132005c02280b300b610e41bb803c80e3030c014807101fa00d40b4811f099a128c0fa81ef00ee01cc1888fb080ef066c7d8407387ce06fc016820108c241a434091dd016604ac0c7803d00b7016c431816c806b05a408f80c3019e04f408b81070ada02141a689bb00ee1da425184bf005a00d410280830169005e095833f0d02005c039411f823604d202bc00500ad035e64a8231158d0196032823d01ad045630e8617168903c600280270142019c08a811f01d3012c94540e384120aa457340cb81be0134002806701c103262ab800280c31164030822a818f) (q (ReplayFast.packedGroup 2 0xc27080c9000202248cd871902261b4406c8455001e00ec0068011002610cc4a68047002a001c92e82c302520ce40bb800b0df22b940278b128017001401d800b06e20ab40b98a3f036a028c06040078052001400e800101b2003c00a80130866011c22a8089129a466c01d853f05fa006447c871501be) (ReplayFast.packedGroup 0 0x280030002036400e800f16862b140068024800700a40028009003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35627 : (runProg 6 (evenMask 217) (s35627,get4 s35627 0) p35627).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [12] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h56 h60 h64 h78 h80 h84 h100 h103 h108 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s35627 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3351,(R Z7291 u64 64),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4210,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1476 29),(R Z5068 u78 78),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2319 109),(R Z5821 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z129 65),Z3594,Z7723,(R u65 Z129 65)⟩,⟨Z962,(R Z4592 u103 103),Z962,Z962⟩,⟨(R Z1657 u80 80),(R Z5178 u78 78),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2514 113),Z6170,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z340,Z3823,Z340,Z340⟩,⟨Z1180,(R (R Z4805 u8 8) u103 103),Z1180,Z1180⟩,⟨Z1942,(R (R Z5327 u20 20) u84 84),Z1942,Z1942⟩,⟨Z2768,Z6494,Z2768,Z2768⟩⟩,⟨⟨Z522,(R (R Z4059 u20 20) u84 84),Z522,Z522⟩,⟨Z1347,(R (R Z4940 u20 20) u84 84),Z1347,Z1347⟩,⟨Z2156,Z5530,Z2156,Z2156⟩,⟨(R u127 Z3043 127),Z6775,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3417,(R Z7539 u108 108),(R u65 Z26 65)⟩,⟨Z750,(R (R Z4258 u20 20) u84 84),Z750,Z750⟩,⟨(R u29 Z1502 29),(R Z5091 u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2339 45),Z5962,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u100 Z185 100),Z3641,(R Z7800 u108 108),(R u100 Z185 100)⟩,⟨Z1091,(R Z4737 u8 8),Z1091,Z1091⟩,⟨(R u100 Z1751 100),Z5213,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2532 49),Z6242,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z395,Z3873,Z395,Z395⟩,⟨Z1201,(R Z4838 u8 8),Z1201,Z1201⟩,⟨Z1967,(R (R Z5367 u20 20) u84 84),Z1967,Z1967⟩,⟨(R u127 Z2828 127),(R Z6566 u64 64),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z546,Z4094,Z546,Z546⟩,⟨Z1369,Z4967,Z1369,Z1369⟩,⟨Z2191,Z5593,Z2191,Z2191⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z6964 u108 108),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3495,Z7624,(R u1 Z44 1)⟩,⟨(R u16 Z793 16),(R (R Z4306 u20 20) u84 84),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1553,(R Z5115 u78 78),Z1553,Z1553⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6030,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z265,Z3688,(R (R Z7831 u64 64) u108 108),Z265⟩,⟨Z1131,(R (R Z4757 u8 8) u78 78),Z1131,Z1131⟩,⟨(R u100 Z1847 100),Z5240,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2588 49),Z6369,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3984 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1254,(R (R Z4877 u8 8) u103 103),Z1254,Z1254⟩,⟨Z1990,Z5434,Z1990,Z1990⟩,⟨Z2893,(R Z6630 u108 108),Z2893,Z2893⟩⟩,⟨⟨Z565,(R Z4131 u78 78),Z565,Z565⟩,⟨Z1407,Z4997,Z1407,Z1407⟩,⟨(R Z2237 u108 108),Z5654,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3207 u125 125),(R Z7017 u108 108),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3550,(R Z7681 u64 64),(R u1 Z91 1)⟩,⟨(R Z907 u20 20),Z4426,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5141 u78 78),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6098 u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R Z298 u78 78),Z3738,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1148,(R Z4778 u8 8),Z1148,Z1148⟩,⟨(R u45 Z1873 45),Z5280,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6430,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z489,(R Z4023 u8 8),Z489,Z489⟩,⟨Z1321,(R Z4919 u78 78),Z1321,Z1321⟩,⟨(R u100 Z2069 100),(R Z5483 u103 103),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2982,Z6683,Z2982,Z2982⟩⟩,⟨⟨(R u16 Z584 16),(R Z4164 u78 78),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u60 Z1432 60),Z5036,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2298 45),(R Z5717 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3306,(R Z7237 u64 64),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3357,Z7372,(R u1 Z7 1)⟩,⟨(R u16 Z683 16),Z4219,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u93 Z1485 93),(R (R (R Z5075 u20 20) u78 78) u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),Z5841,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z3614,Z7730,(R (R Z162 u8 8) u20 20)⟩,⟨(R Z984 u84 84),(R Z4625 u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5194 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),Z6194,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3829,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1186,(R Z4814 u8 8),Z1186,Z1186⟩,⟨Z1948,(R (R Z5335 u20 20) u84 84),Z1948,Z1948⟩,⟨Z2778,Z6518,Z2778,Z2778⟩⟩,⟨⟨Z531,Z4066,Z531,Z531⟩,⟨Z1351,(R (R Z4945 u20 20) u84 84),Z1351,Z1351⟩,⟨Z2161,Z5536,Z2161,Z2161⟩,⟨(R u60 Z3055 60),(R Z6832 u108 108),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3454,Z7543,(R u65 Z31 65)⟩,⟨(R Z772 u80 80),(R (R Z4265 u20 20) u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1506 29),(R Z5096 u78 78),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2360 109),Z5982,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3647,Z7805,(R u1 Z206 1)⟩,⟨Z1108,(R Z4742 u8 8),Z1108,Z1108⟩,⟨Z1756,Z5222,Z1756,Z1756⟩,⟨(R u113 Z2552 113),Z6262,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z402,Z3877,Z402,Z402⟩,⟨(R u56 Z1216 56),(R Z4844 u8 8),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1971,(R (R Z5383 u20 20) u84 84),Z1971,Z1971⟩,⟨(R u56 Z2843 56),Z6582,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z551,Z4099,Z551,Z551⟩,⟨Z1383,Z4972,Z1383,Z1383⟩,⟨Z2198,Z5603,Z2198,Z2198⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6985 u108 108),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3505,Z7640,(R u65 Z64 65)⟩,⟨(R u16 (R Z802 u8 8) 16),Z4334,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u29 Z1564 29),(R Z5120 u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6050,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R Z270 u8 8),Z3715,Z7840,(R Z270 u8 8)⟩,⟨Z1135,(R (R Z4762 u8 8) u78 78),Z1135,Z1135⟩,⟨(R u100 Z1854 100),Z5249,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2602 113),Z6378,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z460,(R Z3991 u8 8),Z460,Z460⟩,⟨(R u29 Z1267 29),(R Z4904 u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1998,Z5441,Z1998,Z1998⟩,⟨(R u113 Z2928 113),(R Z6642 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4140 u78 78),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1411,Z5005,Z1411,Z1411⟩,⟨Z2241,Z5658,Z2241,Z2241⟩,⟨(R u127 Z3244 127),Z7029,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3569,Z7707,(R u1 Z101 1)⟩,⟨Z929,Z4519,Z929,Z929⟩,⟨(R u16 Z1623 16),(R (R Z5157 u78 78) u103 103),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2494 49),Z6118,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z315,Z3756,Z315,Z315⟩,⟨Z1155,(R (R (R Z4785 u8 8) u20 20) u84 84),Z1155,Z1155⟩,⟨(R u109 Z1906 109),(R Z5287 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2713 113),(R Z6446 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z501,(R Z4030 u8 8),Z501,Z501⟩,⟨Z1329,Z4924,Z1329,Z1329⟩,⟨Z2083,Z5501,Z2083,Z2083⟩,⟨Z2992,(R Z6698 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z599,(R Z4172 u78 78),Z599,Z599⟩,⟨Z1445,Z5045,Z1445,Z1445⟩,⟨(R u45 Z2303 45),(R Z5725 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3319,(R Z7250 u108 108),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3373,Z7493,(R u1 Z18 1)⟩,⟨Z724,Z4226,Z724,Z724⟩,⟨(R u93 Z1490 93),(R (R (R (R Z5080 u20 20) u78 78) u84 84) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),Z5883,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u20 20) u36 36),Z3618,Z7755,(R (R (R Z166 u8 8) u20 20) u36 36)⟩,⟨Z1042,Z4651,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5199 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),Z6210,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z380,Z3858,Z380,Z380⟩,⟨Z1192,(R Z4821 u8 8),Z1192,Z1192⟩,⟨Z1956,(R (R Z5347 u20 20) u84 84),Z1956,Z1956⟩,⟨(R Z2782 u120 120),Z6534,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z537,Z4078,Z537,Z537⟩,⟨Z1355,Z4952,Z1355,Z1355⟩,⟨Z2182,Z5566,Z2182,Z2182⟩,⟨(R u60 Z3062 60),Z6859,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3463,Z7553,(R u1 Z36 1)⟩,⟨(R u16 Z778 16),(R (R Z4278 u20 20) u84 84),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u29 Z1510 29),(R Z5103 u78 78),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2383 45),Z5998,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3672,Z7810,(R u65 Z226 65)⟩,⟨Z1117,(R Z4746 u8 8),Z1117,Z1117⟩,⟨Z1783,(R Z5227 u103 103),Z1783,Z1783⟩,⟨(R u113 Z2556 113),Z6282,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z406,(R Z3974 u8 8),Z406,Z406⟩,⟨Z1235,(R Z4852 u8 8),Z1235,Z1235⟩,⟨Z1975,(R (R (R Z5392 u20 20) u84 84) u103 103),Z1975,Z1975⟩,⟨(R u56 Z2850 56),(R Z6598 u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z557,Z4116,Z557,Z557⟩,⟨Z1392,Z4979,Z1392,Z1392⟩,⟨Z2209,(R Z5626 u103 103),Z2209,Z2209⟩,⟨(R Z3181 u64 64),(R Z6994 u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3531,Z7661,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4378,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1581 93),(R Z5127 u78 78),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u16 Z2450 16),Z6066,(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨Z285,Z3721,(R Z7845 u64 64),Z285⟩,⟨Z1140,(R Z4769 u8 8),Z1140,Z1140⟩,⟨(R u100 Z1863 100),Z5259,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u113 Z2612 113),Z6394,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z472,(R Z4002 u8 8),Z472,Z472⟩,⟨(R u93 Z1293 93),(R Z4908 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2003,Z5457,Z2003,Z2003⟩,⟨(R Z2942 u125 125),Z6658,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z574,(R Z4148 u78 78),Z574,Z574⟩,⟨Z1416,(R Z5021 u103 103),Z1416,Z1416⟩,⟨(R u60 Z2248 60),Z5678,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u127 Z3255 127),Z7113,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3575,(R Z7712 u108 108),(R u65 Z115 65)⟩,⟨(R Z933 u84 84),(R Z4524 u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1641,(R Z5163 u78 78),Z1641,Z1641⟩,⟨(R u113 Z2506 113),Z6138,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z322 u8 8),Z3761,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1167,(R (R (R Z4790 u8 8) u20 20) u84 84),Z1167,Z1167⟩,⟨Z1925,Z5298,Z1925,Z1925⟩,⟨(R u113 Z2726 113),Z6462,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4049 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1336,(R Z4929 u103 103),Z1336,Z1336⟩,⟨(R u109 Z2116 109),Z5514,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2996 u124 124),Z6727,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4190 u20 20) u84 84),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5059 u78 78),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2309 45),Z5745,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3327,Z7267,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3385,Z7518,(R u65 Z22 65)⟩,⟨(R u16 Z733 16),Z4246,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u93 Z1496 93),(R (R (R Z5086 u20 20) u78 78) u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2335 45),Z5935,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u100 Z176 100),Z3633,Z7789,(R u100 Z176 100)⟩,⟨(R u93 Z1076 93),(R (R Z4733 u8 8) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1734 u36 36),(R (R Z5203 u20 20) u84 84),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2528 49),Z6222,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z386,Z3863,Z386,Z386⟩,⟨Z1197,(R (R Z4830 u8 8) u103 103),Z1197,Z1197⟩,⟨Z1963,(R (R Z5358 u20 20) u84 84),Z1963,Z1963⟩,⟨Z2787,Z6550,Z2787,Z2787⟩⟩,⟨⟨Z542,Z4088,Z542,Z542⟩,⟨Z1359,Z4959,Z1359,Z1359⟩,⟨(R Z2186 u108 108),Z5575,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u60 Z3072 60),(R Z6910 u108 108),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3471,Z7584,(R u1 Z40 1)⟩,⟨(R u16 Z784 16),(R (R Z4290 u20 20) u84 84),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1531 93),(R Z5108 u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2395 45),Z6014,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z247,Z3682,(R (R Z7822 u64 64) u108 108),Z247⟩,⟨Z1124,(R (R Z4753 u8 8) u78 78),Z1124,Z1124⟩,⟨(R u100 Z1799 100),Z5233,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2576 49),Z6354,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z429,(R (R Z3979 u8 8) u78 78),Z429,Z429⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z4869 u8 8),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z1984,(R (R Z5403 u20 20) u84 84),Z1984,Z1984⟩,⟨(R u56 Z2859 56),Z6610,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z561,(R (R (R Z4126 u20 20) u78 78) u84 84),Z561,Z561⟩,⟨Z1400,Z4989,Z1400,Z1400⟩,⟨Z2215,Z5633,Z2215,Z2215⟩,⟨Z3197,Z7011,Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z87,Z3540,(R Z7668 u108 108),Z87⟩,⟨Z883,(R Z4392 u103 103),Z883,Z883⟩,⟨(R u93 Z1591 93),(R Z5132 u78 78),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2475,Z6082,Z2475,Z2475⟩⟩,⟨⟨(R Z294 u78 78),Z3729,(R Z7852 u64 64),(R Z294 u78 78)⟩,⟨Z1144,(R Z4773 u8 8),Z1144,Z1144⟩,⟨(R (R u100 Z1868 100) u108 108),Z5266,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u113 Z2616 113),Z6414,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z481,(R Z4015 u8 8),Z481,Z481⟩,⟨Z1311,(R (R Z4913 u78 78) u103 103),Z1311,Z1311⟩,⟨(R u56 Z2038 56),Z5475,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u60 Z2962 60),Z6674,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z579,(R (R Z4159 u78 78) u103 103),Z579,Z579⟩,⟨(R u60 Z1423 60),(R Z5029 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2258 60),Z5687,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7207,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3585,Z7718,(R u65 Z125 65)⟩,⟨Z954,Z4536,Z954,Z954⟩,⟨Z1650,(R (R Z5170 u78 78) u103 103),Z1650,Z1650⟩,⟨(R u113 Z2510 113),Z6154,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z329,Z3765,Z329,Z329⟩,⟨Z1175,(R (R (R Z4794 u8 8) u20 20) u84 84),Z1175,Z1175⟩,⟨Z1936,(R (R Z5318 u20 20) u84 84),Z1936,Z1936⟩,⟨(R u56 Z2748 56),Z6478,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z512,Z4054,Z512,Z512⟩,⟨Z1343,Z4935,Z1343,Z1343⟩,⟨Z2138,Z5521,Z2138,Z2138⟩,⟨(R u60 Z3009 60),Z6759,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4196,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1469 29),(R Z5064 u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2314 109),Z5800,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3335,(R Z7273 u108 108),Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3352,Z7312,(R u1 Z4 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4211,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1477 29),(R Z5071 u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2321 109),(R Z5823 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3595,Z7724,(R u65 Z130 65)⟩,⟨Z979,Z4595,Z979,Z979⟩,⟨(R Z1658 u80 80),(R Z5181 u78 78),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2515 113),Z6178,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z343,Z3826,Z343,Z343⟩,⟨Z1181,(R Z4806 u8 8),Z1181,Z1181⟩,⟨Z1943,(R (R (R Z5332 u20 20) u84 84) u103 103),Z1943,Z1943⟩,⟨Z2769,Z6498,Z2769,Z2769⟩⟩,⟨⟨Z524,(R (R Z4060 u20 20) u84 84),Z524,Z524⟩,⟨Z1348,(R (R Z4941 u20 20) u84 84),Z1348,Z1348⟩,⟨Z2157,Z5533,Z2157,Z2157⟩,⟨(R u127 Z3044 127),Z6798,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3422,Z7540,(R u65 Z27 65)⟩,⟨Z767,(R (R Z4260 u20 20) u84 84),Z767,Z767⟩,⟨(R u29 Z1503 29),(R Z5093 u78 78),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2356 109),Z5966,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3642,(R Z7801 u108 108),(R Z188 u84 84)⟩,⟨Z1095,(R Z4738 u8 8),Z1095,Z1095⟩,⟨(R u100 Z1753 100),Z5215,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2549 113),Z6246,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z398,Z3874,Z398,Z398⟩,⟨Z1203,(R Z4840 u8 8),Z1203,Z1203⟩,⟨Z1968,(R (R Z5368 u20 20) u84 84),Z1968,Z1968⟩,⟨(R u127 Z2831 127),Z6570,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z547,Z4095,Z547,Z547⟩,⟨Z1374,Z4968,Z1374,Z1374⟩,⟨Z2193,Z5596,Z2193,Z2193⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6975 u108 108),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3496,Z7625,(R u1 Z45 1)⟩,⟨(R u16 Z796 16),Z4314,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1554 29),(R Z5116 u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2412 109),Z6034,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z267,Z3691,(R (R Z7832 u64 64) u108 108),Z267⟩,⟨Z1132,(R (R Z4759 u8 8) u78 78),Z1132,Z1132⟩,⟨(R u100 Z1848 100),Z5241,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2589 49),Z6370,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z3986 u8 8) u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1255 29),(R (R Z4881 u8 8) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1994,(R Z5435 u103 103),Z1994,Z1994⟩,⟨Z2916,(R Z6631 u108 108),Z2916,Z2916⟩⟩,⟨⟨(R u16 Z566 16),(R Z4132 u78 78),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1408,Z5000,Z1408,Z1408⟩,⟨(R Z2238 u108 108),(R Z5655 u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3208 u125 125),(R Z7019 u108 108),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3563,Z7693,(R u1 Z92 1)⟩,⟨Z926,Z4442,Z926,Z926⟩,⟨Z1606,(R Z5142 u78 78),Z1606,Z1606⟩,⟨(R (R Z2487 u80 80) u108 108),Z6102,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R Z299 u78 78),Z3739,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1149,(R Z4779 u8 8),Z1149,Z1149⟩,⟨(R u45 Z1879 45),Z5283,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2682 49),Z6434,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z495,(R Z4024 u8 8),Z495,Z495⟩,⟨Z1322,(R (R Z4921 u20 20) u84 84),Z1322,Z1322⟩,⟨Z2071,Z5488,Z2071,Z2071⟩,⟨Z2989,(R Z6686 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z585,(R Z4167 u78 78),Z585,Z585⟩,⟨(R Z1434 u20 20),Z5037,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 Z2299 45),Z5718,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7241 u108 108),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3359,Z7373,(R u1 Z8 1)⟩,⟨(R u16 Z684 16),Z4220,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u93 Z1486 93),(R (R (R Z5076 u20 20) u78 78) u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z5845,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z3615,(R Z7741 u108 108),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z985 u84 84),(R Z4627 u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5195 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),Z6198,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3830,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1187,(R Z4815 u8 8),Z1187,Z1187⟩,⟨Z1949,(R (R Z5340 u20 20) u84 84),Z1949,Z1949⟩,⟨Z2779,Z6522,Z2779,Z2779⟩⟩,⟨⟨Z533,Z4067,Z533,Z533⟩,⟨Z1352,(R (R Z4946 u20 20) u84 84),Z1352,Z1352⟩,⟨Z2162,Z5537,Z2162,Z2162⟩,⟨(R u60 Z3056 60),Z6835,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3456,Z7544,(R u65 Z32 65)⟩,⟨(R Z773 u80 80),(R (R Z4266 u20 20) u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1507 29),(R Z5097 u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2361 109),Z5986,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3649,Z7806,(R u1 Z207 1)⟩,⟨Z1111,(R (R Z4743 u8 8) u103 103),Z1111,Z1111⟩,⟨Z1763,Z5223,Z1763,Z1763⟩,⟨(R u113 Z2553 113),Z6270,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3878,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z4847 u8 8),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1972,(R (R Z5385 u20 20) u84 84),Z1972,Z1972⟩,⟨(R u56 Z2844 56),Z6586,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z554,Z4102,Z554,Z554⟩,⟨Z1388,Z4973,Z1388,Z1388⟩,⟨Z2199,(R Z5617 u103 103),Z2199,Z2199⟩,⟨Z3158,Z6986,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3506,(R Z7642 u64 64),(R u65 Z65 65)⟩,⟨(R u16 (R Z803 u8 8) 16),Z4336,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u29 Z1565 29),(R Z5121 u78 78),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2435,Z6054,Z2435,Z2435⟩⟩,⟨⟨(R Z273 u8 8),Z3716,(R Z7841 u64 64),(R Z273 u8 8)⟩,⟨Z1137,(R (R Z4763 u8 8) u78 78),Z1137,Z1137⟩,⟨(R u100 Z1856 100),(R Z5250 u103 103),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2603 113),Z6382,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z466,(R Z3994 u8 8),Z466,Z466⟩,⟨(R u93 Z1281 93),(R (R (R Z4905 u20 20) u78 78) u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1999,Z5445,Z1999,Z1999⟩,⟨(R u113 Z2933 113),(R Z6646 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4144 u78 78),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1412,Z5006,Z1412,Z1412⟩,⟨Z2243,Z5673,Z2243,Z2243⟩,⟨(R u127 Z3245 127),(R Z7030 u64 64),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3570,Z7708,(R u1 Z102 1)⟩,⟨(R Z930 u84 84),Z4520,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1628 u64 64),(R Z5158 u78 78),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2497 49),Z6122,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z316,Z3758,Z316,Z316⟩,⟨Z1158,(R (R (R Z4786 u8 8) u20 20) u84 84),Z1158,Z1158⟩,⟨(R u109 Z1917 109),(R Z5290 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2714 113),Z6450,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z505,(R Z4042 u8 8),Z505,Z505⟩,⟨Z1330,Z4925,Z1330,Z1330⟩,⟨(R u45 Z2084 45),Z5509,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2993 u124 124),Z6702,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z605,(R Z4182 u78 78),Z605,Z605⟩,⟨Z1451,Z5049,Z1451,Z1451⟩,⟨(R u45 Z2305 45),(R Z5726 u103 103),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3320,Z7253,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3375,Z7504,(R u65 Z19 65)⟩,⟨(R u16 Z729 16),Z4227,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1491 93),(R (R (R Z5081 u20 20) u78 78) u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2332 45),Z5899,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u20 20) u36 36),Z3619,Z7760,(R (R (R Z167 u8 8) u20 20) u36 36)⟩,⟨(R u29 Z1044 29),Z4654,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5200 u20 20) u84 84) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),Z6214,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z382,Z3859,Z382,Z382⟩,⟨Z1193,(R Z4824 u8 8),Z1193,Z1193⟩,⟨Z1957,(R (R Z5350 u20 20) u84 84),Z1957,Z1957⟩,⟨(R Z2783 u120 120),Z6538,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z538,Z4079,Z538,Z538⟩,⟨Z1356,Z4955,Z1356,Z1356⟩,⟨(R Z2183 u108 108),Z5567,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u60 Z3066 60),(R Z6864 u108 108),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3464,Z7558,(R u1 Z37 1)⟩,⟨(R u16 Z780 16),(R (R Z4280 u20 20) u84 84),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1527 93),(R Z5104 u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2384 45),(R Z6002 u108 108),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3675,(R Z7811 u64 64),(R u65 Z232 65)⟩,⟨Z1119,(R Z4749 u8 8),Z1119,Z1119⟩,⟨(R Z1787 u36 36),Z5228,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2557 113),Z6286,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z3975 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1241,(R Z4854 u8 8),Z1241,Z1241⟩,⟨Z1976,(R (R (R Z5395 u20 20) u84 84) u103 103),Z1976,Z1976⟩,⟨(R u56 Z2852 56),(R Z6602 u108 108),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z558,(R Z4122 u78 78),Z558,Z558⟩,⟨Z1394,Z4980,Z1394,Z1394⟩,⟨Z2210,(R Z5627 u103 103),Z2210,Z2210⟩,⟨(R Z3182 u64 64),Z6999,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3533,Z7662,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4386,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1582 93),(R Z5129 u78 78),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u16 Z2453 16),Z6070,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z286,Z3722,Z7846,Z286⟩,⟨Z1141,(R Z4770 u8 8),Z1141,Z1141⟩,⟨(R (R u100 Z1865 100) u108 108),(R Z5260 u103 103),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨(R u113 Z2613 113),(R Z6398 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z475,(R Z4006 u8 8),Z475,Z475⟩,⟨Z1304,(R Z4909 u78 78),Z1304,Z1304⟩,⟨Z2030,Z5458,Z2030,Z2030⟩,⟨Z2946,Z6662,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z576 16),(R Z4155 u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u60 Z1417 60),Z5022,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2249,(R Z5680 u103 103),Z2249,Z2249⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7165,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3578,(R Z7713 u108 108),(R u65 Z116 65)⟩,⟨Z934,Z4527,Z934,Z934⟩,⟨Z1643,(R (R Z5165 u78 78) u103 103),Z1643,Z1643⟩,⟨(R u113 Z2507 113),(R Z6142 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3762,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1170,(R (R (R (R Z4791 u8 8) u20 20) u84 84) u103 103),Z1170,Z1170⟩,⟨Z1928,Z5301,Z1928,Z1928⟩,⟨(R Z2731 u125 125),(R Z6466 u108 108),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z509,(R Z4050 u78 78),Z509,Z509⟩,⟨Z1337,Z4930,Z1337,Z1337⟩,⟨(R u109 Z2122 109),Z5515,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2998 u124 124),Z6748,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4191 u20 20) u84 84),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5060 u78 78),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2310 45),(R Z5791 u103 103),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3328,Z7268,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3405,Z7523,(R u65 Z23 65)⟩,⟨Z741,Z4247,Z741,Z741⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5088 u78 78),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2336 45),Z5939,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z178,Z3635,(R Z7797 u108 108),Z178⟩,⟨(R u93 Z1077 93),(R Z4734 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1735 u36 36),(R (R Z5206 u20 20) u84 84),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2529 49),Z6223,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z389,Z3864,Z389,Z389⟩,⟨Z1198,(R Z4831 u8 8),Z1198,Z1198⟩,⟨Z1964,(R (R Z5364 u20 20) u84 84),Z1964,Z1964⟩,⟨(R u56 Z2790 56),Z6554,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z543,(R Z4090 u103 103),Z543,Z543⟩,⟨Z1360,Z4960,Z1360,Z1360⟩,⟨Z2187,Z5579,Z2187,Z2187⟩,⟨(R (R u60 Z3073 60) u64 64),Z6912,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3488,Z7599,(R u1 Z41 1)⟩,⟨(R u16 Z787 16),(R (R Z4294 u20 20) u84 84),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1533 93),(R Z5109 u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2397 45),Z6018,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z255,Z3683,(R Z7824 u108 108),Z255⟩,⟨Z1125,(R (R Z4754 u8 8) u78 78),Z1125,Z1125⟩,⟨(R u100 Z1800 100),Z5236,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2578 49),Z6358,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z3980 u8 8) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1251 u120 120),(R Z4871 u8 8),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1986,(R (R Z5410 u20 20) u84 84),Z1986,Z1986⟩,⟨(R (R u56 Z2861 56) u64 64),Z6614,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z562,(R (R (R Z4127 u20 20) u78 78) u84 84),Z562,Z562⟩,⟨Z1401,Z4991,Z1401,Z1401⟩,⟨Z2231,Z5638,Z2231,Z2231⟩,⟨Z3198,Z7012,Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z88,Z3542,Z7678,Z88⟩,⟨(R Z904 u20 20),Z4399,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5136 u78 78),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6086,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R Z295 u78 78),Z3733,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1145,(R Z4775 u8 8),Z1145,Z1145⟩,⟨(R (R u100 Z1869 100) u108 108),(R Z5277 u103 103),(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨(R u113 Z2617 113),Z6418,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z483,(R (R Z4018 u8 8) u103 103),Z483,Z483⟩,⟨Z1315,(R Z4914 u78 78),Z1315,Z1315⟩,⟨(R u56 Z2044 56),Z5476,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2965,Z6678,Z2965,Z2965⟩⟩,⟨⟨Z580,(R (R Z4160 u78 78) u103 103),Z580,Z580⟩,⟨Z1425,(R Z5030 u103 103),Z1425,Z1425⟩,⟨(R u60 Z2261 60),Z5691,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u127 Z3293 127),(R Z7208 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,Z7719,(R u65 Z126 65)⟩,⟨(R Z957 u20 20),Z4546,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1653 u80 80),(R Z5172 u78 78),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2511 113),Z6158,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z331,Z3767,Z331,Z331⟩,⟨Z1177,(R (R (R Z4797 u8 8) u20 20) u84 84),Z1177,Z1177⟩,⟨Z1937,(R (R (R Z5319 u20 20) u84 84) u103 103),Z1937,Z1937⟩,⟨(R u56 Z2749 56),Z6482,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z513,Z4056,Z513,Z513⟩,⟨Z1344,(R (R Z4937 u20 20) u84 84),Z1344,Z1344⟩,⟨Z2145,Z5525,Z2145,Z2145⟩,⟨(R u127 Z3037 127),Z6760,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4198,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1470 29),(R (R Z5065 u78 78) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2315 109),Z5802,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3337,(R Z7275 u108 108),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3353,Z7349,(R u1 Z5 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4212,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1483 29),(R (R (R Z5073 u20 20) u78 78) u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2322 109),(R Z5830 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z139,Z3596,Z7725,Z139⟩,⟨Z980,Z4615,Z980,Z980⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5185 u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),Z6182,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z347,Z3827,Z347,Z347⟩,⟨Z1182,(R Z4808 u8 8),Z1182,Z1182⟩,⟨Z1945,(R (R Z5333 u20 20) u84 84),Z1945,Z1945⟩,⟨Z2770,Z6510,Z2770,Z2770⟩⟩,⟨⟨Z525,Z4062,Z525,Z525⟩,⟨Z1349,(R (R Z4943 u20 20) u84 84),Z1349,Z1349⟩,⟨Z2158,(R Z5534 u103 103),Z2158,Z2158⟩,⟨(R Z3049 u124 124),Z6802,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3427,Z7541,(R u65 Z28 65)⟩,⟨Z768,(R (R Z4261 u20 20) u84 84),Z768,Z768⟩,⟨(R u29 Z1504 29),(R (R Z5094 u78 78) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2357 109),Z5974,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z194,Z3644,Z7803,Z194⟩,⟨Z1101,(R Z4739 u8 8),Z1101,Z1101⟩,⟨(R u100 Z1754 100),Z5217,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2550 113),Z6250,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3875,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u56 Z1205 56),(R (R Z4841 u8 8) u103 103),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1969,(R (R Z5371 u20 20) u84 84),Z1969,Z1969⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6574 u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z548,Z4096,Z548,Z548⟩,⟨Z1377,Z4970,Z1377,Z1377⟩,⟨Z2196,(R Z5600 u103 103),Z2196,Z2196⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6977,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3498,Z7638,(R u65 Z62 65)⟩,⟨(R u16 (R Z798 u8 8) 16),Z4316,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u29 Z1555 29),(R Z5118 u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6038,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R Z268 u8 8),Z3708,Z7833,(R Z268 u8 8)⟩,⟨Z1133,(R (R (R Z4760 u8 8) u78 78) u103 103),Z1133,Z1133⟩,⟨(R u100 Z1850 100),Z5242,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u49 Z2590 49),Z6371,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z455,(R (R (R Z3988 u8 8) u20 20) u84 84),Z455,Z455⟩,⟨(R u29 Z1260 29),(R Z4887 u8 8),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1995,Z5437,Z1995,Z1995⟩,⟨(R u113 Z2921 113),(R Z6634 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z567,(R Z4134 u78 78),Z567,Z567⟩,⟨Z1409,Z5003,Z1409,Z1409⟩,⟨(R Z2239 u108 108),Z5656,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3209 u125 125),Z7024,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3564,(R Z7705 u108 108),(R u1 Z99 1)⟩,⟨Z927,Z4462,Z927,Z927⟩,⟨(R u16 Z1612 16),(R Z5143 u78 78),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u49 Z2490 49),Z6106,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z300,Z3741,Z300,Z300⟩,⟨Z1153,(R Z4782 u8 8),Z1153,Z1153⟩,⟨(R u45 Z1886 45),(R Z5285 u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2705,Z6438,Z2705,Z2705⟩⟩,⟨⟨Z499,(R Z4026 u8 8),Z499,Z499⟩,⟨Z1323,Z4922,Z1323,Z1323⟩,⟨(R u100 Z2074 100),Z5494,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2990,Z6690,Z2990,Z2990⟩⟩,⟨⟨Z593,(R Z4168 u78 78),Z593,Z593⟩,⟨Z1440,Z5040,Z1440,Z1440⟩,⟨(R u45 Z2301 45),Z5719,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3317,Z7244,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3368,Z7390,(R u1 Z9 1)⟩,⟨Z688,(R Z4222 u103 103),Z688,Z688⟩,⟨(R u93 Z1487 93),(R (R (R Z5077 u20 20) u78 78) u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2329,Z5855,Z2329,Z2329⟩⟩,⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z3616,Z7744,(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨(R Z986 u84 84),(R Z4630 u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5196 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),Z6202,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3833,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1190,(R (R Z4818 u8 8) u103 103),Z1190,Z1190⟩,⟨Z1950,(R (R Z5341 u20 20) u84 84),Z1950,Z1950⟩,⟨Z2780,Z6526,Z2780,Z2780⟩⟩,⟨⟨Z534,Z4070,Z534,Z534⟩,⟨Z1353,(R (R Z4947 u20 20) u84 84),Z1353,Z1353⟩,⟨Z2170,Z5554,Z2170,Z2170⟩,⟨(R u60 Z3060 60),Z6844,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3458,(R Z7545 u64 64),(R u65 Z34 65)⟩,⟨(R Z774 u80 80),(R (R Z4270 u20 20) u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1508 29),(R Z5100 u78 78),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2363 109),Z5990,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z218,Z3651,Z7808,Z218⟩,⟨Z1112,(R Z4744 u8 8),Z1112,Z1112⟩,⟨Z1765,Z5224,Z1765,Z1765⟩,⟨(R u113 Z2554 113),Z6274,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3879,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1229,(R Z4850 u8 8),Z1229,Z1229⟩,⟨Z1973,(R (R Z5388 u20 20) u84 84),Z1973,Z1973⟩,⟨(R u56 Z2846 56),Z6590,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z555,Z4114,Z555,Z555⟩,⟨Z1389,Z4974,Z1389,Z1389⟩,⟨Z2203,Z5619,Z2203,Z2203⟩,⟨(R Z3179 u64 64),Z6988,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3527,Z7649,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4338 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1567 29),(R Z5122 u78 78),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u16 Z2444 16),Z6058,(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨Z276,Z3718,(R Z7842 u64 64),Z276⟩,⟨Z1138,(R (R Z4766 u8 8) u78 78),Z1138,Z1138⟩,⟨(R u100 Z1857 100),Z5253,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2604 113),Z6386,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z469,(R Z3996 u8 8),Z469,Z469⟩,⟨(R u93 Z1286 93),(R Z4906 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2000,Z5449,Z2000,Z2000⟩,⟨(R u113 Z2934 113),(R (R Z6651 u64 64) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z572 16),(R Z4146 u78 78),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1413,Z5007,Z1413,Z1413⟩,⟨(R u60 Z2245 60),Z5674,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u127 Z3246 127),Z7082,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3572,Z7709,(R u1 Z103 1)⟩,⟨(R Z931 u84 84),(R Z4522 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1637,(R Z5159 u78 78),Z1637,Z1637⟩,⟨(R u49 Z2498 49),Z6130,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z320,Z3759,Z320,Z320⟩,⟨Z1160,(R (R (R Z4787 u8 8) u20 20) u84 84),Z1160,Z1160⟩,⟨(R Z1920 u103 103),Z5293,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2719 113),Z6454,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4043 u8 8),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1333,Z4926,Z1333,Z1333⟩,⟨(R u109 Z2110 109),Z5510,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2994 u124 124),(R Z6706 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4183 u78 78),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R (R Z5057 u20 20) u78 78) u84 84),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2306 45),(R Z5727 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3322,(R Z7265 u108 108),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3382,(R Z7505 u108 108),(R u65 Z20 65)⟩,⟨(R u16 Z731 16),Z4230,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u93 Z1493 93),(R (R (R Z5082 u20 20) u78 78) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),Z5903,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z172,Z3620,Z7761,Z172⟩,⟨(R u29 Z1057 29),Z4666,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1712,(R (R Z5201 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u49 Z2526 49),Z6218,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z383,Z3860,Z383,Z383⟩,⟨Z1195,(R Z4827 u8 8),Z1195,Z1195⟩,⟨Z1960,(R (R Z5352 u20 20) u84 84),Z1960,Z1960⟩,⟨(R Z2784 u120 120),(R Z6542 u108 108),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z539,Z4080,Z539,Z539⟩,⟨Z1357,Z4957,Z1357,Z1357⟩,⟨(R Z2184 u108 108),Z5570,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u60 Z3067 60),Z6875,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3465,Z7559,(R u1 Z38 1)⟩,⟨(R u16 Z781 16),(R (R (R Z4282 u20 20) u84 84) u103 103),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1528 93),(R Z5106 u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2386 45),Z6006,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3677,(R Z7820 u108 108),(R u65 Z233 65)⟩,⟨Z1120,(R (R Z4751 u8 8) u78 78),Z1120,Z1120⟩,⟨(R Z1788 u36 36),Z5229,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2558 113),(R Z6290 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z3976 u8 8),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1248 u84 84),(R Z4857 u8 8),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1982,(R (R Z5398 u20 20) u84 84),Z1982,Z1982⟩,⟨(R u56 Z2853 56),(R Z6603 u108 108),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z559,(R Z4123 u78 78),Z559,Z559⟩,⟨Z1395,Z4982,Z1395,Z1395⟩,⟨Z2211,(R Z5630 u103 103),Z2211,Z2211⟩,⟨Z3183,(R Z7009 u108 108),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3536,Z7663,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4388,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5130 u78 78) u103 103),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R Z2456 u64 64),(R Z6074 u108 108),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z289,Z3724,(R Z7847 u64 64),Z289⟩,⟨Z1142,(R Z4771 u8 8),Z1142,Z1142⟩,⟨(R (R u100 Z1866 100) u108 108),Z5262,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u113 Z2614 113),Z6402,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z478,(R Z4007 u8 8),Z478,Z478⟩,⟨Z1307,(R Z4910 u78 78),Z1307,Z1307⟩,⟨Z2032,Z5459,Z2032,Z2032⟩,⟨(R u60 Z2958 60),Z6666,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4156 u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1419,Z5023,Z1419,Z1419⟩,⟨(R u60 Z2252 60),(R Z5682 u103 103),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7181 u108 108),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3579,(R Z7715 u108 108),(R u65 Z117 65)⟩,⟨Z936,Z4531,Z936,Z936⟩,⟨Z1645,(R (R Z5166 u78 78) u103 103),Z1645,Z1645⟩,⟨(R u113 Z2508 113),Z6146,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z325 u8 8),Z3763,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1172,(R (R (R Z4792 u8 8) u20 20) u84 84),Z1172,Z1172⟩,⟨Z1931,Z5305,Z1931,Z1931⟩,⟨Z2734,Z6470,Z2734,Z2734⟩⟩,⟨⟨(R Z510 u78 78),(R Z4051 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1341,Z4931,Z1341,Z1341⟩,⟨Z2133,Z5516,Z2133,Z2133⟩,⟨Z2999,Z6753,Z2999,Z2999⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4192 u20 20) u84 84),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5061 u78 78),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2312 45),Z5796,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3331,Z7270,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3410,(R Z7524 u108 108),(R u65 Z24 65)⟩,⟨Z742,(R (R Z4254 u20 20) u84 84),Z742,Z742⟩,⟨Z1500,(R Z5089 u78 78),Z1500,Z1500⟩,⟨(R u45 Z2337 45),Z5954,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u100 Z180 100),Z3637,(R Z7798 u108 108),(R u100 Z180 100)⟩,⟨(R u93 Z1082 93),(R (R (R Z4735 u8 8) u20 20) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1736 u36 36),Z5209,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2530 49),Z6226,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z391,Z3866,Z391,Z391⟩,⟨Z1199,(R Z4833 u8 8),Z1199,Z1199⟩,⟨Z1965,(R (R (R Z5365 u20 20) u84 84) u103 103),Z1965,Z1965⟩,⟨(R u56 Z2791 56),Z6558,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z544,(R Z4091 u103 103),Z544,Z544⟩,⟨Z1362,Z4961,Z1362,Z1362⟩,⟨(R Z2188 u108 108),Z5587,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6951,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3489,(R Z7605 u108 108),(R u1 Z42 1)⟩,⟨(R u16 Z789 16),(R (R Z4295 u20 20) u84 84),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1535 93),(R Z5110 u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2407 u63 63),Z6022,(R Z2407 u63 63),(R Z2407 u63 63)⟩⟩,⟨⟨Z256,Z3684,(R Z7825 u108 108),Z256⟩,⟨Z1127,(R (R Z4755 u8 8) u78 78),Z1127,Z1127⟩,⟨(R Z1817 u103 103),Z5238,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2579 49),Z6362,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3982 u8 8),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z4874 u8 8),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z1987,(R Z5423 u103 103),Z1987,Z1987⟩,⟨(R (R u56 Z2864 56) u64 64),Z6622,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z563,(R (R (R Z4128 u20 20) u78 78) u84 84),Z563,Z563⟩,⟨Z1402,Z4993,Z1402,Z1402⟩,⟨Z2235,Z5641,Z2235,Z2235⟩,⟨Z3199,Z7014,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3543,Z7679,(R u1 Z89 1)⟩,⟨(R Z905 u20 20),Z4415,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1593 93),(R Z5139 u78 78),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6090,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z296,Z3735,Z296,Z296⟩,⟨Z1146,(R (R Z4776 u8 8) u103 103),Z1146,Z1146⟩,⟨(R (R u100 Z1870 100) u108 108),Z5278,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨Z2628,(R Z6422 u108 108),Z2628,Z2628⟩⟩,⟨⟨Z485,(R (R Z4019 u8 8) u103 103),Z485,Z485⟩,⟨Z1316,(R Z4915 u78 78),Z1316,Z1316⟩,⟨(R (R Z2052 u8 8) u36 36),Z5479,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨Z2978,Z6681,Z2978,Z2978⟩⟩,⟨⟨(R u16 Z582 16),(R Z4162 u78 78),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u60 Z1426 60),(R Z5031 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2264 u36 36),Z5696,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u127 Z3294 127),(R Z7220 u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,Z7720,(R u65 Z127 65)⟩,⟨(R Z959 u20 20),Z4547,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1655 u80 80),(R Z5173 u78 78),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2512 113),Z6162,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z332,Z3773,Z332,Z332⟩,⟨Z1178,(R Z4800 u8 8),Z1178,Z1178⟩,⟨Z1939,(R (R Z5322 u20 20) u84 84),Z1939,Z1939⟩,⟨(R u56 Z2750 56),Z6486,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z518,(R (R Z4057 u20 20) u84 84),Z518,Z518⟩,⟨Z1345,(R (R Z4938 u20 20) u84 84),Z1345,Z1345⟩,⟨Z2150,Z5526,Z2150,Z2150⟩,⟨(R u127 Z3038 127),(R Z6772 u108 108),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4202,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1473 29),(R Z5066 u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2317 109),Z5805,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3339,Z7284,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3355,Z7358,(R u1 Z6 1)⟩,⟨(R u16 Z682 16),Z4218,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1484 93),(R (R (R Z5074 u20 20) u78 78) u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),Z5838,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z141,Z3613,(R Z7726 u64 64),Z141⟩,⟨(R Z983 u84 84),(R Z4623 u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5193 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),Z6186,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3828,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1184,(R Z4811 u8 8),Z1184,Z1184⟩,⟨Z1947,(R (R Z5334 u20 20) u84 84),Z1947,Z1947⟩,⟨Z2777,Z6514,Z2777,Z2777⟩⟩,⟨⟨Z528,Z4064,Z528,Z528⟩,⟨Z1350,(R (R (R Z4944 u20 20) u84 84) u103 103),Z1350,Z1350⟩,⟨Z2159,Z5535,Z2159,Z2159⟩,⟨(R u60 Z3054 60),Z6826,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3452,Z7542,(R u65 Z29 65)⟩,⟨(R Z771 u80 80),(R (R Z4262 u20 20) u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1505 29),(R Z5095 u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2358 109),Z5978,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3645,Z7804,(R u1 Z195 1)⟩,⟨Z1107,(R Z4740 u8 8),Z1107,Z1107⟩,⟨Z1755,Z5220,Z1755,Z1755⟩,⟨(R u113 Z2551 113),Z6258,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3876,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u56 Z1210 56),(R Z4842 u8 8),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1970,(R (R (R Z5382 u20 20) u84 84) u103 103),Z1970,Z1970⟩,⟨(R u56 Z2841 56),Z6578,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z550,Z4098,Z550,Z550⟩,⟨Z1380,(R Z4971 u103 103),Z1380,Z1380⟩,⟨Z2197,Z5602,Z2197,Z2197⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6981 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3501,Z7639,(R u65 Z63 65)⟩,⟨(R u16 (R Z799 u8 8) 16),Z4326,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u29 Z1556 29),(R (R Z5119 u78 78) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2421 109),Z6046,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z269 u8 8),Z3710,Z7835,(R Z269 u8 8)⟩,⟨Z1134,(R (R Z4761 u8 8) u78 78),Z1134,Z1134⟩,⟨(R u100 Z1851 100),Z5245,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2591 49),(R Z6374 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z459,(R Z3990 u8 8),Z459,Z459⟩,⟨(R u29 Z1266 29),(R Z4889 u8 8),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1996,Z5438,Z1996,Z1996⟩,⟨(R u113 Z2927 113),(R Z6638 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z569,(R Z4138 u78 78),Z569,Z569⟩,⟨Z1410,(R Z5004 u103 103),Z1410,Z1410⟩,⟨(R Z2240 u108 108),Z5657,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3242 127),Z7028,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3566,Z7706,(R u1 Z100 1)⟩,⟨Z928,Z4470,Z928,Z928⟩,⟨(R u16 Z1620 16),(R Z5146 u78 78),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u49 Z2493 49),Z6114,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z314,Z3750,Z314,Z314⟩,⟨Z1154,(R (R (R Z4784 u8 8) u20 20) u84 84),Z1154,Z1154⟩,⟨(R u109 Z1905 109),(R Z5286 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2708 113),Z6442,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z500,(R Z4027 u8 8),Z500,Z500⟩,⟨Z1327,Z4923,Z1327,Z1327⟩,⟨(R (R Z2080 u103 103) u120 120),Z5497,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2991,Z6694,Z2991,Z2991⟩⟩,⟨⟨Z594,(R Z4170 u78 78),Z594,Z594⟩,⟨Z1442,Z5042,Z1442,Z1442⟩,⟨(R u45 Z2302 45),Z5720,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3318,Z7245,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3370,(R Z7391 u64 64),(R u1 Z12 1)⟩,⟨Z696,(R Z4224 u103 103),Z696,Z696⟩,⟨(R u93 Z1489 93),(R (R (R Z5079 u20 20) u78 78) u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),Z5879,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3617,Z7746,(R (R Z165 u20 20) u36 36)⟩,⟨Z988,(R Z4643 u103 103),Z988,Z988⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5197 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,(R Z6206 u108 108),Z2522,Z2522⟩⟩,⟨⟨(R Z352 u103 103),Z3854,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1191,(R Z4819 u8 8),Z1191,Z1191⟩,⟨Z1953,(R (R Z5345 u20 20) u84 84),Z1953,Z1953⟩,⟨(R Z2781 u120 120),(R Z6530 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z536,Z4074,Z536,Z536⟩,⟨Z1354,(R (R Z4950 u20 20) u84 84),Z1354,Z1354⟩,⟨Z2179,(R Z5561 u103 103),Z2179,Z2179⟩,⟨(R u60 Z3061 60),Z6858,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨Z35,Z3460,(R Z7547 u108 108),Z35⟩,⟨Z776,(R (R Z4272 u20 20) u84 84),Z776,Z776⟩,⟨(R u29 Z1509 29),(R Z5102 u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2381 u78 78),Z5994,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R u65 Z221 65),Z3671,Z7809,(R u65 Z221 65)⟩,⟨Z1114,(R Z4745 u8 8),Z1114,Z1114⟩,⟨Z1782,Z5226,Z1782,Z1782⟩,⟨(R u113 Z2555 113),Z6278,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3881,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1230,(R (R Z4851 u8 8) u103 103),Z1230,Z1230⟩,⟨Z1974,(R (R (R Z5391 u20 20) u84 84) u103 103),Z1974,Z1974⟩,⟨(R u56 Z2847 56),Z6594,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z556,Z4115,Z556,Z556⟩,⟨Z1391,Z4977,Z1391,Z1391⟩,⟨Z2204,Z5623,Z2204,Z2204⟩,⟨(R Z3180 u64 64),Z6989,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3528,(R Z7660 u108 108),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4340 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1580 93),(R Z5125 u78 78),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u16 Z2448 16),Z6062,(R u16 Z2448 16),(R u16 Z2448 16)⟩⟩,⟨⟨Z277,Z3719,Z7844,Z277⟩,⟨Z1139,(R (R (R Z4768 u8 8) u20 20) u84 84),Z1139,Z1139⟩,⟨(R u100 Z1860 100),Z5256,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2605 113),Z6390,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z471,(R Z3998 u8 8),Z471,Z471⟩,⟨(R u93 Z1292 93),(R Z4907 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2001,Z5455,Z2001,Z2001⟩,⟨(R u113 Z2939 113),Z6654,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z573,(R Z4147 u78 78),Z573,Z573⟩,⟨Z1414,Z5010,Z1414,Z1414⟩,⟨Z2246,Z5675,Z2246,Z2246⟩,⟨(R u127 Z3254 127),Z7087,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3574,Z7710,(R u1 Z104 1)⟩,⟨(R Z932 u84 84),(R Z4523 u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1639,(R Z5160 u78 78),Z1639,Z1639⟩,⟨(R u49 Z2505 49),Z6134,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3760,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1165,(R (R (R Z4788 u8 8) u20 20) u84 84),Z1165,Z1165⟩,⟨Z1924,Z5296,Z1924,Z1924⟩,⟨(R u113 Z2720 113),Z6458,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4044 u8 8),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1335,Z4928,Z1335,Z1335⟩,⟨(R u109 Z2115 109),(R Z5513 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2995 u124 124),(R Z6710 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4184 u78 78),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R Z1462 u124 124),(R Z5058 u78 78),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2307 45),Z5732,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3325,Z7266,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3384,Z7514,(R u65 Z21 65)⟩,⟨(R u16 Z732 16),Z4236,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u93 Z1494 93),(R (R (R Z5083 u20 20) u78 78) u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),Z5915,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u100 Z174 100),Z3632,(R (R Z7781 u64 64) u108 108),(R u100 Z174 100)⟩,⟨(R u93 Z1070 93),Z4687,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1729,(R (R Z5202 u20 20) u84 84),Z1729,Z1729⟩,⟨(R u49 Z2527 49),Z6221,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z385,Z3861,Z385,Z385⟩,⟨Z1196,(R Z4829 u8 8),Z1196,Z1196⟩,⟨Z1962,(R (R Z5357 u20 20) u84 84),Z1962,Z1962⟩,⟨(R Z2786 u120 120),Z6546,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z541,Z4087,Z541,Z541⟩,⟨Z1358,(R Z4958 u103 103),Z1358,Z1358⟩,⟨(R Z2185 u108 108),Z5572,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u60 Z3068 60),Z6876,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3470,Z7573,(R u1 Z39 1)⟩,⟨(R u16 Z783 16),(R (R Z4286 u20 20) u84 84),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1530 93),(R (R Z5107 u78 78) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2393 45),Z6010,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z244,Z3680,(R Z7821 u108 108),Z244⟩,⟨Z1122,(R (R (R (R Z4752 u8 8) u20 20) u78 78) u84 84),Z1122,Z1122⟩,⟨(R Z1789 u36 36),Z5230,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2575,Z6350,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z3978 u8 8) u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R Z4868 u8 8) u103 103),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1983,(R (R Z5401 u20 20) u84 84),Z1983,Z1983⟩,⟨(R u56 Z2856 56),Z6606,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z560,(R Z4124 u78 78),Z560,Z560⟩,⟨Z1396,Z4986,Z1396,Z1396⟩,⟨Z2212,Z5632,Z2212,Z2212⟩,⟨Z3195,Z7010,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3538,Z7664,(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4391 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1590 93),(R Z5131 u78 78),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2469,Z6078,Z2469,Z2469⟩⟩,⟨⟨Z292,Z3725,(R Z7848 u64 64),Z292⟩,⟨Z1143,(R Z4772 u8 8),Z1143,Z1143⟩,⟨(R u100 Z1867 100),Z5263,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u113 Z2615 113),Z6410,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z480,(R Z4014 u8 8),Z480,Z480⟩,⟨Z1309,(R Z4912 u78 78),Z1309,Z1309⟩,⟨(R u56 Z2033 56),Z5474,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u60 Z2959 60),(R Z6670 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4158 u78 78) u103 103),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u60 Z1420 60),Z5027,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2254 60),(R Z5685 u103 103),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7183,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3582,(R Z7716 u108 108),(R u65 Z118 65)⟩,⟨Z953,Z4534,Z953,Z953⟩,⟨Z1647,(R (R Z5167 u78 78) u103 103),Z1647,Z1647⟩,⟨(R u113 Z2509 113),Z6150,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z328,Z3764,Z328,Z328⟩,⟨Z1174,(R (R (R Z4793 u8 8) u20 20) u84 84),Z1174,Z1174⟩,⟨Z1935,(R (R Z5316 u20 20) u84 84),Z1935,Z1935⟩,⟨(R u56 Z2737 56),Z6474,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4052 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1342,Z4932,Z1342,Z1342⟩,⟨Z2136,Z5519,Z2136,Z2136⟩,⟨(R u60 Z3002 60),(R Z6757 u108 108),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z618,Z4194,Z618,Z618⟩,⟨(R u29 Z1468 29),(R Z5062 u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),Z5797,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3333,(R Z7272 u108 108),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3413,Z7531,(R u65 Z25 65)⟩,⟨Z743,(R (R Z4256 u20 20) u84 84),Z743,Z743⟩,⟨(R u29 Z1501 29),(R Z5090 u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2338 45),Z5958,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u100 Z182 100),Z3639,(R Z7799 u108 108),(R u100 Z182 100)⟩,⟨(R u93 Z1088 93),(R Z4736 u8 8),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u100 Z1749 100),Z5211,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2531 49),Z6238,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z392,Z3868,Z392,Z392⟩,⟨Z1200,(R Z4836 u8 8),Z1200,Z1200⟩,⟨Z1966,(R (R Z5366 u20 20) u84 84),Z1966,Z1966⟩,⟨(R u56 Z2797 56),Z6562,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z545,(R Z4092 u103 103),Z545,Z545⟩,⟨Z1368,Z4964,Z1368,Z1368⟩,⟨Z2189,Z5592,Z2189,Z2189⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6952 u108 108),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3491,Z7608,(R u1 Z43 1)⟩,⟨(R u16 Z790 16),(R (R Z4296 u20 20) u84 84),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R Z1552 u78 78),(R Z5113 u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2409 109),(R Z6026 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z257,Z3686,(R Z7830 u108 108),Z257⟩,⟨Z1128,(R (R Z4756 u8 8) u78 78),Z1128,Z1128⟩,⟨(R u100 Z1845 100),(R Z5239 u103 103),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2587 49),Z6366,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3983 u8 8),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z4876 u8 8) u103 103),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z1989,Z5426,Z1989,Z1989⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z6626 u64 64),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z564,(R Z4130 u78 78),Z564,Z564⟩,⟨Z1406,(R Z4994 u103 103),Z1406,Z1406⟩,⟨(R Z2236 u108 108),Z5645,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3206 u125 125),(R Z7016 u108 108),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3547,Z7680,(R u1 Z90 1)⟩,⟨(R Z906 u20 20),Z4422,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5140 u78 78) u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R Z2485 u80 80),Z6094,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z297 u78 78),Z3737,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1147,(R Z4777 u8 8),Z1147,Z1147⟩,⟨Z1871,Z5279,Z1871,Z1871⟩,⟨(R u60 (R u56 Z2639 56) 60),Z6426,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z488,(R (R Z4020 u8 8) u103 103),Z488,Z488⟩,⟨Z1318,(R Z4916 u78 78),Z1318,Z1318⟩,⟨(R u100 Z2067 100),(R Z5482 u103 103),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2979,Z6682,Z2979,Z2979⟩⟩,⟨⟨(R u16 Z583 16),(R Z4163 u78 78),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u60 Z1429 60),(R Z5034 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2297 45),Z5700,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u127 Z3300 127),Z7236,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3593,Z7721,(R u65 Z128 65)⟩,⟨(R Z960 u20 20),(R Z4590 u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1656 u80 80),(R Z5176 u78 78),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2513 113),(R Z6166 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z334,Z3801,Z334,Z334⟩,⟨Z1179,(R Z4804 u8 8),Z1179,Z1179⟩,⟨Z1940,(R (R Z5325 u20 20) u84 84),Z1940,Z1940⟩,⟨Z2754,(R Z6490 u64 64),Z2754,Z2754⟩⟩,⟨⟨Z519,(R (R Z4058 u20 20) u84 84),Z519,Z519⟩,⟨Z1346,(R (R Z4939 u20 20) u84 84),Z1346,Z1346⟩,⟨Z2151,Z5527,Z2151,Z2151⟩,⟨(R u127 Z3042 127),Z6774,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4206,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1474 29),(R Z5067 u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2318 109),Z5809,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3341,Z7285,Z3341,Z3341⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35627 ok35627)
