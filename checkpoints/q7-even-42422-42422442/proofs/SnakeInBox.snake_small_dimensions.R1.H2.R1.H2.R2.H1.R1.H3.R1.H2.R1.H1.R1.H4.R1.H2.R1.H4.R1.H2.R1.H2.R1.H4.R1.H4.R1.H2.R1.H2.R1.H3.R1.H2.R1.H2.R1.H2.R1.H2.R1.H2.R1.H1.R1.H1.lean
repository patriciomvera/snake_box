import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s28571 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 286736) (lf 57349) (lf 57349)) (node (lf 131403519221903) (lf 116560447045686) (lf 131403519221903) (lf 131403519221903)) (node (lf 48934106488855) (lf 1130534364192292972) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664461525) (lf 9076843009546522525732) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11476787339) (lf 17046683683) (lf 11476787339) (lf 11476787339)) (node (lf 516139) (lf 138001863180296) (lf 516139) (lf 516139)) (node (lf 8389369933) (lf 140750776483848) (lf 8389369933) (lf 8389369933)) (node (lf 2089087) (lf 891820484265033796) (lf 2089087) (lf 2089087))) (node (node (lf 1269907) (lf 109959216431120) (lf 1269907) (lf 1269907)) (node (lf 125907571875973) (lf 107762541953046) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258181) (lf 78071231332366) (lf 7047258181) (lf 7047258181)) (lf 3359007)) (node (node (lf 22542605918217) (lf 9298077839840896450600) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713566560397) (lf 138005219508342) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742797) (lf 114360349671446) (lf 7315742797) (lf 7315742797)) (lf 3424599))) (node (node (node (lf 1335435) (lf 963857187447529502) (lf 1335435) (lf 1335435)) (node (lf 11879678120) (lf 139651399532616) (lf 11879678120) (lf 11879678120)) (node (lf 135254830145734) (lf 76967156219912) (lf 135254830145734) (lf 135254830145734)) (node (lf 66528440148023) (lf 114360350081062) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 94567463469188) (lf 963886874261880867) (lf 94567463469188) (lf 94567463469188)) (node (lf 1400987) (lf 85221546557452) (lf 1400987) (lf 1400987)) (node (lf 6376054815) (lf 140753326931976) (lf 6376054815) (lf 6376054815)) (node (lf 141304359002337) (lf 1044949476047650886) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 14966579343) (lf 783713204634501150) (lf 14966579343) (lf 14966579343)) (node (lf 127007083520135) (lf 882795697320525860) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443547813) (lf 1098975075632054286) (lf 16443547813) (lf 16443547813)) (lf 3424553)) (node (node (lf 3154485291) (lf 109962706092076) (lf 3154485291) (lf 3154485291)) (node (lf 5033746447) (lf 1130538759554515012) (lf 5033746447) (lf 5033746447)) (node (lf 1067481769849749676) (lf 135251742343190) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3490145))) (node (node (node (lf 13221601413) (lf 12080021539) (lf 13221601413) (lf 13221601413)) (node (lf 11363716799950764785684) (lf 15033368672) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 761939) (lf 17180049416) (lf 761939) (lf 761939)) (node (lf 9372058511608756486326) (lf 114362364067908) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 96217938911367) (lf 819747494782369808) (lf 96217938911367) (lf 96217938911367)) (node (lf 4228309039) (lf 738675560569667598) (lf 4228309039) (lf 4228309039)) (node (lf 193520556802136) (lf 891809492638416908) (lf 193520556802136) (lf 193520556802136)) (node (lf 3416479) (lf 1062977069367787624) (lf 3416479) (lf 3416479))) (node (node (lf 88255274414891845003001860) (lf 9298077834343338311710) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259970569) (lf 114360350629926) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 1153052356020912142) (lf 15638257831) (lf 15638257831)) (lf 3473719)) (node (node (lf 97318390292621) (lf 98967723868206) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 127557308735592) (lf 1728595) (lf 1728595)) (node (lf 1144045712696983726) (lf 792724804888477732) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3482023))) (node (node (node (lf 22541129293831) (lf 14227767363) (lf 22541129293831) (lf 22541129293831)) (node (lf 12282388647) (lf 1008922872817385556) (lf 12282388647) (lf 12282388647)) (node (lf 2056415) (lf 11811880968) (lf 2056415) (lf 2056415)) (node (lf 2072701) (lf 130855843790958) (lf 2072701) (lf 2072701))) (node (node (lf 3556941843) (lf 12080021520) (lf 3556941843) (lf 3556941843)) (node (lf 680003) (lf 107762541953044) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 1044912086343942156) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 1108015258624950360) (lf 3457297) (lf 3457297))) (node (node (lf 88859811120685952419553314) (lf 9297969753449839362088) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 630859) (lf 13960085659) (lf 630859) (lf 630859)) (node (lf 128108474212521) (lf 17180590100) (lf 128108474212521) (lf 128108474212521)) (lf 3342663)) (node (node (lf 8707709976289488486540) (lf 1144009971320422446) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 64327135043605) (lf 138004682096728) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 936857585150640164) (lf 16577880275) (lf 16577880275)) (lf 3375485)))) (node (node (node (node (lf 548871) (lf 109964249595920) (lf 548871) (lf 548871)) (node (lf 7010555477762724118670) (lf 138550679928886) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 65426781003799) (lf 1130538762238869612) (lf 65426781003799) (lf 65426781003799)) (node (lf 1135041812513980596) (lf 1153055656032239652) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1140957195) (lf 918844288233209928) (lf 1140957195) (lf 1140957195)) (node (lf 1564861) (lf 10402594824) (lf 1564861) (lf 1564861)) (node (lf 15101305037) (lf 134154378182664) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544365527102) (lf 1044949475913433156) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 156136825323532) (lf 138546787581968) (lf 156136825323532) (lf 156136825323532)) (node (lf 8412670172896167502018) (lf 127553751547926) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693605) (lf 140747017994254) (lf 7315693605) (lf 7315693605)) (lf 3490079)) (node (node (lf 1333122667058085924) (lf 9298113868637915480104) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 121510062301325) (lf 114362363895876) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315497005) (lf 1071947978161569814) (lf 7315497005) (lf 7315497005)) (lf 3277145))) (node (node (node (lf 1089541) (lf 11275624488) (lf 1089541) (lf 1089541)) (node (lf 12282405043) (lf 13691191372) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348809) (lf 96766552817672) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310421719) (lf 140751448358950) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 918828891447050372) (lf 1144031961552699427) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1548349) (lf 96767426265100) (lf 1548349) (lf 1548349)) (node (lf 15101321431) (lf 1152999579327774732) (lf 15101321431) (lf 15101321431)) (node (lf 141304291885280) (lf 1107994367903858758) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 1335331) (lf 7822230222052832739358) (lf 1335331) (lf 1335331)) (node (lf 1035937878814244998) (lf 138002669273124) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986815079) (lf 936857583674245134) (lf 7986815079) (lf 7986815079)) (lf 3359023)) (node (node (lf 15772000427) (lf 123156845821996) (lf 15772000427) (lf 15772000427)) (node (lf 1504262754990112838) (lf 138002669551686) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 1957999) (lf 140750776483862) (lf 1957999) (lf 1957999)) (lf 3195235))) (node (node (node (lf 1006706695) (lf 1008913530995081268) (lf 1006706695) (lf 1006706695)) (node (lf 12685058213) (lf 17046683768) (lf 12685058213) (lf 12685058213)) (node (lf 778315) (lf 1062939679260966920) (lf 778315) (lf 778315)) (node (lf 66528306077785) (lf 1107993272284790852) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 95668115988618) (lf 92367030124560) (lf 95668115988618) (lf 95668115988618)) (node (lf 8523341871) (lf 114358739755022) (lf 8523341871) (lf 8523341871)) (node (lf 15101305041) (lf 1107982274752593932) (lf 15101305041) (lf 15101305041)) (node (lf 3547567) (lf 140753059315816) (lf 3547567) (lf 3547567))) (node (node (lf 125905692598437) (lf 1008893186003435550) (lf 125905692598437) (lf 125905692598437)) (node (lf 12101532535098123534344) (lf 1130531060959739942) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16577781959) (lf 17180049428) (lf 16577781959) (lf 16577781959)) (lf 3522875)) (node (node (lf 130303739125901) (lf 9371765740242601426990) (lf 130303739125901) (lf 130303739125901)) (node (lf 14295916691) (lf 130855843618926) (lf 14295916691) (lf 14295916691)) (node (lf 1144045712696983726) (lf 1153012775078117412) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3277173))) (node (node (node (lf 40134926016521) (lf 14362001475) (lf 40134926016521) (lf 40134926016521)) (node (lf 16577388711) (lf 1144031961552978006) (lf 16577388711) (lf 16577388711)) (node (lf 1728667) (lf 134152230699016) (lf 1728667) (lf 1728667)) (node (lf 141304224719085) (lf 135251742343256) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10182981059645083369476) (lf 1135006070465789968) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1728707) (lf 127553751547924) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 8707908114877520871436) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 140753998102616) (lf 3277077) (lf 3277077))) (node (node (lf 100617059377319) (lf 112161460944936) (lf 100617059377319) (lf 100617059377319)) (node (lf 15772246155) (lf 16845766744) (lf 15772246155) (lf 15772246155)) (node (lf 1049465172316979368) (lf 140753998102548) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3457357)) (node (node (lf 61026049777679) (lf 116560312827956) (lf 61026049777679) (lf 61026049777679)) (node (lf 134705007206597) (lf 17181139032) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007157) (lf 1044949473765949476) (lf 2007157) (lf 2007157)) (lf 3473789)))) (node (node (node (node (lf 1204357) (lf 123158389325840) (lf 1204357) (lf 1204357)) (node (lf 8781505959783715618958) (lf 9371900852629469298742) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 103367511432038939215151126) (lf 1130537662861443182) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041811574325428) (lf 114361021808678) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1140957189) (lf 1008916280780783688) (lf 1140957189) (lf 1140957189)) (node (lf 2056381) (lf 138004547862536) (lf 2056381) (lf 2056381)) (node (lf 16980353229) (lf 129749620555784) (lf 16980353229) (lf 16980353229)) (node (lf 141304358887647) (lf 1044942872669519940) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1302559) (lf 92369580261406) (lf 1302559) (lf 1302559)) (node (lf 8412670172895966150788) (lf 134150821412886) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906709733) (lf 792724803412082702) (lf 15906709733) (lf 15906709733)) (lf 3260709)) (node (node (lf 128104984289447) (lf 95669054717996) (lf 128104984289447) (lf 128104984289447)) (node (lf 130305886822541) (lf 1044942876092203076) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639725) (lf 107763951239190) (lf 139104127639725) (lf 139104127639725)) (lf 3473755))) (node (node (node (lf 4630585349) (lf 11543085091) (lf 4630585349) (lf 4630585349)) (node (lf 16308953267) (lf 123159530176596) (lf 16308953267) (lf 16308953267)) (node (lf 66526963769429) (lf 129749619998728) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204310323383) (lf 140748629147686) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1140973575) (lf 774706000279355408) (lf 1140973575) (lf 1140973575)) (node (lf 499757) (lf 138002669076492) (lf 499757) (lf 499757)) (node (lf 14967038111) (lf 1107962482066096140) (lf 14967038111) (lf 14967038111)) (node (lf 3187075) (lf 1153051260267364422) (lf 3187075) (lf 3187075))) (node (node (lf 417827) (lf 109961766567966) (lf 417827) (lf 417827)) (node (lf 48933166964805) (lf 1107975678689460260) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927751) (lf 1098992667818098702) (lf 7449927751) (lf 7449927751)) (lf 3522863)) (node (node (lf 1417261) (lf 7822320301741961707564) (lf 1417261) (lf 1417261)) (node (lf 1504262754990080014) (lf 1130533262130511942) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 1040495) (lf 129749620555798) (lf 1040495) (lf 1040495)) (lf 3211625))) (node (node (node (lf 1543626759) (lf 13423108168) (lf 1543626759) (lf 1543626759)) (node (lf 1499191) (lf 9298113886230101524552) (lf 1499191) (lf 1499191)) (node (lf 12765696389844770111562) (lf 114360349671432) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 1693419988130267224) (lf 1062958375522631750) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 149534722342924) (lf 94566053412880) (lf 149534722342924) (lf 149534722342924)) (node (lf 17114325175) (lf 1130534357884059662) (lf 17114325175) (lf 17114325175)) (node (lf 843877) (lf 1153029266142167052) (lf 843877) (lf 843877)) (node (lf 3260681) (lf 1108016364176457838) (lf 3260681) (lf 3260681))) (node (node (lf 6641602578041397330052) (lf 7379472340983537303592) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128107132035271) (lf 1130537658029604902) (lf 128107132035271) (lf 128107132035271)) (node (lf 8121032807) (lf 107763951239188) (lf 8121032807) (lf 8121032807)) (lf 3195205)) (node (node (lf 103915728511117) (lf 117659421818926) (lf 103915728511117) (lf 103915728511117)) (node (lf 8929188018558074372242) (lf 135253889867894) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 24696963176) (lf 96768029818916) (lf 24696963176) (lf 24696963176)) (lf 3342711))) (node (node (node (lf 9740205152082650513412) (lf 15033172035) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12282405033) (lf 10402037768) (lf 12282405033) (lf 12282405033)) (node (lf 1810525) (lf 114362363183112) (lf 1810525) (lf 1810525)) (node (lf 141304224653501) (lf 140753059053672) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 47832447049751) (lf 13422362640) (lf 47832447049751) (lf 47832447049751)) (node (lf 97926681079912863791333380) (lf 134150821412884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 78066802130958) (lf 1925315) (lf 1925315)) (node (lf 3293463) (lf 1153056760107286632) (lf 3293463) (lf 3293463))) (node (node (lf 127004935774343) (lf 11275272232) (lf 127004935774343) (lf 127004935774343)) (node (lf 59929625468997) (lf 129754184507500) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040960235) (lf 114360215437334) (lf 16040960235) (lf 16040960235)) (lf 3440975)) (node (node (lf 11142328850567594852366) (lf 138550545711156) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 134154714497220) (lf 1071984265065775208) (lf 134154714497220) (lf 134154714497220)) (node (lf 68727597867093) (lf 1107999868549251108) (lf 68727597867093) (lf 68727597867093)) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 10940039198) (lf 1204359) (lf 1204359)) (node (lf 97318457409704) (lf 117661166649416) (lf 97318457409704) (lf 97318457409704)) (node (lf 1108007568553951430) (lf 1130538762775740532) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528440377399) (lf 1098975077242667046) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 5167751181) (lf 1008918477656555596) (lf 5167751181) (lf 5167751181)) (node (lf 2056383) (lf 138005219033096) (lf 2056383) (lf 2056383)) (node (lf 8523620447) (lf 1108013059601661960) (lf 8523620447) (lf 8523620447)) (node (lf 9445881521099734106302) (lf 1153049061109858372) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1288081174635470870) (lf 94568603549726) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 5839052807) (lf 17181925398) (lf 5839052807) (lf 5839052807)) (node (lf 16443613413) (lf 114361021612046) (lf 16443613413) (lf 16443613413)) (lf 3211559)) (node (node (lf 15637749925) (lf 9371756731943835041836) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132620) (lf 1130534361507938372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307497500845) (lf 127555160834070) (lf 130307497500845) (lf 130307497500845)) (lf 3375457))) (node (node (node (lf 2483200005) (lf 918841537910636588) (lf 2483200005) (lf 2483200005)) (node (lf 29140480991253) (lf 123159664394326) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691900407449987498068) (lf 11811340296) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 1144050111280365750) (lf 9076861025044543668262) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 2080497675) (lf 86869471903760) (lf 2080497675) (lf 2080497675)) (node (lf 16980091061) (lf 1098963530625744908) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401457348696) (lf 936838891842076684) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293443) (lf 130855843250264) (lf 3293443) (lf 3293443))) (node (node (lf 1466531) (lf 123155906297886) (lf 1466531) (lf 1466531)) (node (lf 48933166964745) (lf 138000521805862) (lf 48933166964745) (lf 48933166964745)) (node (lf 6912794663) (lf 140747018534926) (lf 6912794663) (lf 6912794663)) (lf 3522869)) (node (node (lf 11068316684945203691532) (lf 7896161321232462676012) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14027423944) (lf 140750777180230) (lf 14027423944) (lf 14027423944)) (node (lf 8523735087) (lf 1108015258624950294) (lf 8523735087) (lf 8523735087)) (lf 3285391))) (node (node (node (lf 4765048839) (lf 13690830915) (lf 4765048839) (lf 4765048839)) (node (lf 11437512784544503578662) (lf 9371900864724097204300) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2056413) (lf 140748628738056) (lf 2056413) (lf 2056413)) (node (lf 2072827) (lf 140750777352262) (lf 2072827) (lf 2072827))) (node (node (lf 1543675923) (lf 954858784151683088) (lf 1543675923) (lf 1543675923)) (node (lf 1144019320927797406) (lf 90170355646484) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 843811) (lf 1062963870664851468) (lf 843811) (lf 843811)) (node (lf 3162383) (lf 140753998839926) (lf 3162383) (lf 3162383))) (node (node (lf 8412526040113556504708) (lf 95668786282536) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127556839325892) (lf 107763951951940) (lf 127556839325892) (lf 127556839325892)) (node (lf 7047028777) (lf 13959364628) (lf 7047028777) (lf 7047028777)) (lf 3162439)) (node (node (lf 130303739076749) (lf 139649654702126) (lf 130303739076749) (lf 130303739076749)) (node (lf 46734814781461) (lf 127553751547992) (lf 46734814781461) (lf 46734814781461)) (node (lf 111830139851395719213236274) (lf 1098975077108449316) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3449251))) (node (node (node (lf 1006739467) (lf 1597560) (lf 1006739467) (lf 1006739467)) (node (lf 12215287976) (lf 11812429832) (lf 12215287976) (lf 12215287976)) (node (lf 794717) (lf 140750642249736) (lf 794717) (lf 794717)) (node (lf 9445872513900345131196) (lf 140753461706862) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10256777044239291965458) (lf 15033171984) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 125907840344261) (lf 91269867290646) (lf 125907840344261) (lf 125907840344261)) (node (lf 8929278100447367282850) (lf 96766552883214) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440925)) (node (node (lf 8486285992611741450374) (lf 900812292504485928) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249124504285601153036) (lf 134152231018612) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040943787) (lf 140748494503958) (lf 16040943787) (lf 16040943787)) (lf 3375445)) (node (node (lf 105015240155303) (lf 9298113875234985246772) (lf 105015240155303) (lf 105015240155303)) (node (lf 48934106587207) (lf 1108013062084804712) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727329169461) (lf 1098968476817227812) (lf 68727329169461) (lf 68727329169461)) (lf 3506559))))) (node (node (node (node (node (lf 155653) (lf 1335312) (lf 155653) (lf 155653)) (node (lf 131403384971407) (lf 117659958689846) (lf 131403384971407) (lf 131403384971407)) (node (lf 65426915254295) (lf 1130537662727225452) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664461493) (lf 1153049058962374692) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13624270987) (lf 17046986878) (lf 13624270987) (lf 13624270987)) (node (lf 1007679) (lf 138001997414408) (lf 1007679) (lf 1007679)) (node (lf 761933) (lf 13959364616) (lf 761933) (lf 761933)) (node (lf 14093884496544902529118) (lf 8560181070686570725444) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1269899) (lf 112158239719440) (lf 1269899) (lf 1269899)) (node (lf 125908377247941) (lf 138001863180310) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258149) (lf 1044913185855029262) (lf 7047258149) (lf 7047258149)) (lf 3408159)) (node (node (lf 57727112241189) (lf 9371864816135868874792) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886871693) (lf 17181311131) (lf 130305886871693) (lf 130305886871693)) (node (lf 8389501029) (lf 91265370996758) (lf 8389501029) (lf 8389501029)) (lf 3473751))) (node (node (node (lf 1597579) (lf 1135014319085289502) (lf 1597579) (lf 1597579)) (node (lf 1466419) (lf 116561923440716) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951430) (lf 96766418583560) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69826975031351) (lf 1044949473900167206) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 112159649513604) (lf 963886881576763476) (lf 112159649513604) (lf 112159649513604)) (node (lf 2056363) (lf 137998104690700) (lf 2056363) (lf 2056363)) (node (lf 1040479) (lf 140753461166088) (lf 1040479) (lf 1040479)) (node (lf 141304291885280) (lf 1107999870830952518) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 999903581552459918) (lf 9297942726354516951070) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 127008023044231) (lf 891802896575283236) (lf 127008023044231) (lf 127008023044231)) (node (lf 15369543845) (lf 1107982274886811662) (lf 15369543845) (lf 15369543845)) (lf 3375405)) (node (node (lf 3020251147) (lf 112161729380396) (lf 3020251147) (lf 3020251147)) (node (lf 7449698319) (lf 140750642962500) (lf 7449698319) (lf 7449698319)) (node (lf 1135037413930401964) (lf 17181310998) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3514795))) (node (node (node (lf 13221798021) (lf 12080930868) (lf 13221798021) (lf 13221798021)) (node (lf 12148170917) (lf 138553498501216) (lf 12148170917) (lf 12148170917)) (node (lf 761931) (lf 96768029392904) (lf 761931) (lf 761931)) (node (lf 66528440393833) (lf 1062957276011003972) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 783713206178758790) (lf 11274616848) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4228309023) (lf 96767426281486) (lf 4228309023) (lf 4228309023)) (node (lf 141302345490641) (lf 114361021595660) (lf 141302345490641) (lf 141302345490641)) (node (lf 3449251) (lf 1071984268622545000) (lf 3449251) (lf 3449251))) (node (node (lf 88255274414894044026257412) (lf 7896161313535881281566) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57730333745161) (lf 138002669289510) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577847527) (lf 1153055654555844622) (lf 16577847527) (lf 16577847527)) (lf 3359035)) (node (node (lf 130304007577771) (lf 7822230230848925761582) (lf 130304007577771) (lf 130304007577771)) (node (lf 5839167571) (lf 138004280246376) (lf 5839167571) (lf 5839167571)) (node (lf 131407344877742) (lf 936839992964333604) (lf 131407344877742) (lf 131407344877742)) (lf 3506545))) (node (node (node (lf 40133315338247) (lf 14228676692) (lf 40133315338247) (lf 40133315338247)) (node (lf 16577388723) (lf 1144030862041350228) (lf 16577388723) (lf 16577388723)) (node (lf 1826971) (lf 127555160834056) (lf 1826971) (lf 1826971)) (node (lf 14020088513050675216444) (lf 134154378674292) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 5704425491) (lf 918833285130780688) (lf 5704425491) (lf 5704425491)) (node (lf 1614019) (lf 138001997414420) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 1062926485121859596) (lf 1876163) (lf 1876163)) (node (lf 3522833) (lf 140753326932056) (lf 3522833) (lf 3522833))) (node (node (lf 88859811084653856798556166) (lf 100066832859176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 876619) (lf 16846028976) (lf 876619) (lf 876619)) (node (lf 128108541542600) (lf 1062977062656868372) (lf 128108541542600) (lf 128108541542600)) (lf 3424585)) (node (node (lf 8707709974640019669132) (lf 100067638165556) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762974726248130400632900) (lf 134150821412952) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880243) (lf 891802892078989348) (lf 16577880243) (lf 16577880243)) (lf 3391869)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112163272884240) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781505959783715651750) (lf 139650191573046) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 65426780905495) (lf 140753327317100) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041812513849524) (lf 1153056755543883812) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 3020005387) (lf 954873085252239432) (lf 3020005387) (lf 3020005387)) (node (lf 1548467) (lf 16845045768) (lf 1548467) (lf 1548467)) (node (lf 16980386013) (lf 135253889826824) (lf 16980386013) (lf 16980386013)) (node (lf 115457101795695841518534718) (lf 1062963874422947908) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 156136825651220) (lf 139646433427472) (lf 156136825651220) (lf 156136825651220)) (node (lf 7822338331541218279556) (lf 138004279394326) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564549) (lf 792723703900438542) (lf 7852564549) (lf 7852564549)) (lf 3522847)) (node (node (lf 97318121824421) (lf 963862687287787560) (lf 97318121824421) (lf 97318121824421)) (node (lf 130306155323533) (lf 138002669535300) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792233005) (lf 1098969576328445974) (lf 68726792233005) (lf 68726792233005)) (lf 3342681))) (node (node (node (lf 872488965) (lf 900812295390167080) (lf 872488965) (lf 872488965)) (node (lf 12148170899) (lf 138552156323916) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769431) (lf 114358738862088) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204310421687) (lf 1044926379995103270) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 112161729912964) (lf 1135030262339436640) (lf 112161729912964) (lf 112161729912964)) (node (lf 4094074925) (lf 138000521592844) (lf 4094074925) (lf 4094074925)) (node (lf 17114603743) (lf 76967290503180) (lf 17114603743) (lf 17114603743)) (node (lf 17249059040) (lf 140750776631366) (lf 17249059040) (lf 17249059040))) (node (node (lf 303139) (lf 810734802398773278) (lf 303139) (lf 303139)) (node (lf 8486466154191170060422) (lf 90170356072484) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 114358739468302) (lf 7047274567) (lf 7047274567)) (lf 3408175)) (node (node (lf 11745452171) (lf 11543707692) (lf 11745452171) (lf 11745452171)) (node (lf 1504253957554880526) (lf 138001997561926) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 909419) (lf 13959364630) (lf 909419) (lf 909419)) (lf 3309923))) (node (node (node (lf 1543577607) (lf 12215148598) (lf 1543577607) (lf 1543577607)) (node (lf 16443220149) (lf 139654889193596) (lf 16443220149) (lf 16443220149)) (node (lf 1007711) (lf 1107975676205760520) (lf 1007711) (lf 1007711)) (node (lf 1693419988264583272) (lf 140750643134532) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 95668115988614) (lf 1144006672784883728) (lf 95668115988614) (lf 95668115988614)) (node (lf 8523341855) (lf 85221681332238) (lf 8523341855) (lf 8523341855)) (node (lf 17248821469) (lf 140749300662284) (lf 17248821469) (lf 17248821469)) (node (lf 3383707) (lf 1108015264664830060) (lf 3383707) (lf 3383707))) (node (node (lf 99517413499013) (lf 1134993975838441502) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101532535098123517960) (lf 1130533259983028262) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16577781927) (lf 96768029392916) (lf 16577781927) (lf 16577781927)) (lf 3350935)) (node (node (lf 103915728511141) (lf 109962840309806) (lf 103915728511141) (lf 103915728511141)) (node (lf 16309215443) (lf 138004682899566) (lf 16309215443) (lf 16309215443)) (node (lf 7449976937) (lf 882802294994272292) (lf 7449976937) (lf 7449976937)) (lf 3309941))) (node (node (node (lf 9740061023700435124228) (lf 14362894422) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 135801968418983) (lf 1135030259722158176) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056395) (lf 135251742343176) (lf 2056395) (lf 2056395)) (node (lf 141304224719069) (lf 17181311064) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 30238650327059) (lf 12214255632) (lf 30238650327059) (lf 30238650327059)) (node (lf 1613893) (lf 138004279394324) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 1153049057351761932) (lf 1892547) (lf 1892547)) (node (lf 3162391) (lf 8781713156148537688168) (lf 3162391) (lf 3162391))) (node (node (lf 96218610196615) (lf 116559507521576) (lf 96218610196615) (lf 96218610196615)) (node (lf 1053954476615417994) (lf 127555161251944) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 128108541313192) (lf 747687700647411734) (lf 128108541313192) (lf 128108541313192)) (lf 3490125)) (node (node (lf 11142112669538808283150) (lf 117659824472116) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1098999269653364932) (lf 17181925464) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727597867123) (lf 1062963872275464228) (lf 68727597867123) (lf 68727597867123)) (lf 3506557)))) (node (node (node (node (lf 1335429) (lf 13087211536) (lf 1335429) (lf 1335429)) (node (lf 8781505959233624260750) (lf 1008906380142968886) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038389123694614) (lf 1108016360619688046) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023543) (lf 96768164036646) (lf 2023543) (lf 2023543))) (node (node (lf 3020038157) (lf 1144024269602144328) (lf 3020038157) (lf 3020038157)) (node (lf 1564851) (lf 138004682096648) (lf 1564851) (lf 1564851)) (node (lf 1826911) (lf 134148203937800) (lf 1826911) (lf 1826911)) (node (lf 141304358887615) (lf 1062957271447437380) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 34636696838159) (lf 7527028273677414498334) (lf 34636696838159) (lf 34636696838159)) (node (lf 1630279) (lf 135250333057046) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 936839991487938574) (lf 16443580645) (lf 16443580645)) (lf 3309861)) (node (node (lf 15637749927) (lf 98967589650476) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898132676) (lf 1130531062973005892) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307900154029) (lf 108863462883350) (lf 130307900154029) (lf 130307900154029)) (lf 3490139))) (node (node (node (lf 1409392645) (lf 11544059948) (lf 1409392645) (lf 1409392645)) (node (lf 16308920467) (lf 14228062292) (lf 16308920467) (lf 16308920467)) (node (lf 66526426865737) (lf 17180033032) (lf 66526426865737) (lf 66526426865737)) (node (lf 140204310192311) (lf 8707908129171172032550) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 25840603766799) (lf 783713199668314128) (lf 25840603766799) (lf 25840603766799)) (node (lf 8389107757) (lf 85221547114508) (lf 8389107757) (lf 8389107757)) (node (lf 17114587295) (lf 96766418665484) (lf 17114587295) (lf 17114587295)) (node (lf 3195139) (lf 1153056757825585222) (lf 3195139) (lf 3195139))) (node (node (lf 1351843) (lf 112160789856286) (lf 1351843) (lf 1351843)) (node (lf 57729259987013) (lf 140748495478820) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 1107999867072856078) (lf 7449927719) (lf 7449927719)) (lf 3375413)) (node (node (lf 59926403964965) (lf 7822338316140471222316) (lf 59926403964965) (lf 59926403964965)) (node (lf 123709085556937) (lf 1130534361642156102) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523735087) (lf 17180590102) (lf 8523735087) (lf 8523735087)) (lf 3309929))) (node (node (node (lf 2617368583) (lf 13422362691) (lf 2617368583) (lf 2617368583)) (node (lf 34638307581975) (lf 9371900862525073948744) (lf 34638307581975) (lf 34638307581975)) (node (lf 1827037) (lf 91265370996744) (lf 1827037) (lf 1827037)) (node (lf 1024123) (lf 1071965574777389126) (lf 1024123) (lf 1024123))) (node (node (lf 149534722342920) (lf 1144008871808172048) (lf 149534722342920) (lf 149534722342920)) (node (lf 12819226783) (lf 1098963530759962638) (lf 12819226783) (lf 12819226783)) (node (lf 942181) (lf 8560181039900245147660) (lf 942181) (lf 942181)) (node (lf 3293449) (lf 140753461969006) (lf 3293449) (lf 3293449))) (node (node (lf 8412526040113757855906) (lf 7822194198753371848744) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128107132035269) (lf 1107976778201088038) (lf 128107132035269) (lf 128107132035269)) (node (lf 8121032805) (lf 108863462883348) (lf 8121032805) (lf 8121032805)) (lf 3260741)) (node (node (lf 130304812916909) (lf 123156980039726) (lf 130304812916909) (lf 130304812916909)) (node (lf 1744981) (lf 138005219770486) (lf 1744981) (lf 1744981)) (node (lf 24696946792) (lf 1044931881579905060) (lf 24696946792) (lf 24696946792)) (lf 3375481))) (node (node (node (lf 9740205152083120300038) (lf 15033983072) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1499317) (lf 10402054152) (lf 1499317) (lf 1499317)) (node (lf 6510321749) (lf 107758045659144) (lf 6510321749) (lf 6510321749)) (node (lf 139104664527069) (lf 1108015262517346412) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 47832446984199) (lf 13690830864) (lf 47832446984199) (lf 47832446984199)) (node (lf 97926681115941660810297348) (lf 135250333057044) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 96766552866830) (lf 1925283) (lf 1925283)) (node (lf 3326231) (lf 9076870070726705397868) (lf 3326231) (lf 3326231))) (node (node (lf 100617059360903) (lf 138549740404776) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551661581) (lf 138004548419692) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 90165859352598) (lf 15906726091) (lf 15906726091)) (lf 3457359)) (node (node (lf 11142328850567594819598) (lf 139650057355316) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1098999269653364932) (lf 1130534363923857512) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727597867061) (lf 140751448342564) (lf 68727597867061) (lf 68727597867061)) (lf 3408255)))) (node (node (node (node (lf 1335431) (lf 10603749406) (lf 1335431) (lf 1335431)) (node (lf 97318457409704) (lf 123158724870216) (lf 97318457409704) (lf 97318457409704)) (node (lf 122060220809414) (lf 140753864188020) (lf 122060220809414) (lf 122060220809414)) (node (lf 69827109511255) (lf 1107982276497424422) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 81000834017446539126980612) (lf 1008918479804039244) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466539) (lf 17181138952) (lf 1466539) (lf 1466539)) (node (lf 6510338079) (lf 140753058463752) (lf 6510338079) (lf 6510338079)) (node (lf 9445881521099733975230) (lf 9076861041537218084932) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1288081174635470862) (lf 7527046288075924013086) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 98531217821732469624815622) (lf 747687708499165220) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676933) (lf 96766553423886) (lf 15906676933) (lf 15906676933)) (lf 3260711)) (node (node (lf 15637815465) (lf 100067101294636) (lf 15637815465) (lf 15637815465)) (node (lf 8707854107422429315212) (lf 1098986071620747332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127393965) (lf 129754184122390) (lf 139104127393965) (lf 139104127393965)) (lf 3408225))) (node (node (node (lf 4630683653) (lf 963864884028997667) (lf 4630683653) (lf 4630683653)) (node (lf 33538661720085) (lf 14362280022) (lf 33538661720085) (lf 33538661720085)) (node (lf 12691900403601495457864) (lf 13958823944) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1144050111280234678) (lf 1153052357631524902) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 3154370575) (lf 1134993975837704208) (lf 3154370575) (lf 3154370575)) (node (lf 16980091053) (lf 1107970729880502284) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457348696) (lf 792724803277864972) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3318163) (lf 134154378182744) (lf 3318163) (lf 3318163))) (node (node (lf 1351717) (lf 10604183582) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 882796796832153638) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 8707908115977032499214) (lf 16040927463) (lf 16040927463)) (lf 3359031)) (node (node (lf 11068532865973856059428) (lf 1008900882584829996) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15034097868) (lf 140754334302278) (lf 15034097868) (lf 15034097868)) (node (lf 140203773485231) (lf 140753461166102) (lf 140203773485231) (lf 140203773485231)) (lf 3375473))) (node (node (node (lf 11208351879) (lf 13691805772) (lf 11208351879) (lf 11208351879)) (node (lf 11437512784544503578646) (lf 963882478497087564) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810587) (lf 107763951239176) (lf 1810587) (lf 1810587)) (node (lf 2089211) (lf 13960085592) (lf 2089211) (lf 2089211))) (node (node (lf 3422740499) (lf 95665565057040) (lf 3422740499) (lf 3422740499)) (node (lf 565315) (lf 91269867290644) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 1098992667683880972) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375377) (lf 1062977062656868440) (lf 3375377) (lf 3375377))) (node (node (lf 1368103) (lf 98967321215016) (lf 1368103) (lf 1368103)) (node (lf 127557309112518) (lf 138001864065092) (lf 127557309112518) (lf 127557309112518)) (node (lf 66527500509225) (lf 135253889826836) (lf 66527500509225) (lf 66527500509225)) (lf 3211591)) (node (node (lf 6936768500368374268044) (lf 9371846805035894243374) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 64327403610181) (lf 138004279394392) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896691) (lf 1107982276363206692) (lf 16577896691) (lf 16577896691)) (lf 3473785))) (node (node (node (lf 2885804043) (lf 16912769148) (lf 2885804043) (lf 2885804043)) (node (lf 516157) (lf 11812167688) (lf 516157) (lf 516157)) (node (lf 6241820749) (lf 114362497417224) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345000124) (lf 140753864360052) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10256777044238822162438) (lf 983056) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 112713432342661) (lf 137999849668630) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 882783596853772302) (lf 1876069) (lf 1876069)) (lf 3473693)) (node (node (lf 8486322021408760414342) (lf 9298059825442386935848) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912724082885) (lf 138005085290612) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224444023324234301610) (lf 96768163627030) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391829)) (node (node (lf 97318524477583) (lf 1008905280631341108) (lf 97318524477583) (lf 97318524477583)) (node (lf 48934106587159) (lf 1130538761970434152) (lf 48934106587159) (lf 48934106587159)) (node (lf 112434528969722038816768052) (lf 1107975676206186532) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3539327))))) (node (node (node (node (node (lf 155655) (lf 548880) (lf 155655) (lf 155655)) (node (lf 131403384938639) (lf 123157516910646) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426781003847) (lf 1108015261108060268) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664330421) (lf 9076861023945032040484) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7453250302387237781643) (lf 17046683715) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 417835) (lf 13959913480) (lf 417835) (lf 417835)) (node (lf 1024093) (lf 127557308317704) (lf 1024093) (lf 1024093)) (node (lf 14093884496544902529086) (lf 1153030369411907652) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4093812749) (lf 116556286296080) (lf 4093812749) (lf 4093812749)) (node (lf 117111747289221) (lf 13959913494) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852630117) (lf 1071934784021905422) (lf 7852630117) (lf 7852630117)) (lf 3440927)) (node (node (lf 57727112241161) (lf 7896161319033439420456) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306155323589) (lf 17181925552) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389501005) (lf 1044926379994693654) (lf 8389501005) (lf 8389501005)) (lf 3178841))) (node (node (node (lf 1597587) (lf 774711505823563816) (lf 1597587) (lf 1597587)) (node (lf 3691421747) (lf 117661435084876) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348821) (lf 114358604627976) (lf 53332287348821) (lf 53332287348821)) (node (lf 65427854778423) (lf 1098992669428711462) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 918828891447050372) (lf 1008922877850550356) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 2056347) (lf 85221546573836) (lf 2056347) (lf 2056347)) (node (lf 778271) (lf 140753863868424) (lf 778271) (lf 778271)) (node (lf 17249059068) (lf 140751448621126) (lf 17249059068) (lf 17249059068))) (node (node (lf 1843359) (lf 9371729702649489375262) (lf 1843359) (lf 1843359)) (node (lf 1035945575462789314) (lf 1130512369127571492) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892455) (lf 140749300678670) (lf 1892455) (lf 1892455)) (lf 3391789)) (node (node (lf 11745468587) (lf 116559775957036) (lf 11745468587) (lf 11745468587)) (node (lf 7449862215) (lf 140754334285892) (lf 7449862215) (lf 7449862215)) (node (lf 9298226494919463764140) (lf 140750642249750) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3539297))) (node (node (node (lf 107763146522757) (lf 13087703092) (lf 107763146522757) (lf 107763146522757)) (node (lf 16443154611) (lf 139653010145376) (lf 16443154611) (lf 16443154611)) (node (lf 1007709) (lf 114360215437320) (lf 1007709) (lf 1007709)) (node (lf 66528440393817) (lf 1071964475265761348) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 86871016292486) (lf 900812289282998288) (lf 86871016292486) (lf 86871016292486)) (node (lf 8523341879) (lf 882790748645785614) (lf 8523341879) (lf 8523341879)) (node (lf 15101321425) (lf 96766419206156) (lf 15101321425) (lf 15101321425)) (node (lf 3482023) (lf 1099005866386817128) (lf 3482023) (lf 3482023))) (node (node (lf 99517413531813) (lf 954849990474891294) (lf 99517413531813) (lf 99517413531813)) (node (lf 12101532535098123534404) (lf 91269867700262) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16040911047) (lf 91262015422484) (lf 16040911047) (lf 16040911047)) (lf 3391803)) (node (node (lf 95119232770189) (lf 100067235512366) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430150867) (lf 129756331991148) (lf 14430150867) (lf 14430150867)) (node (lf 139654017663150) (lf 747687704002871332) (lf 139654017663150) (lf 139654017663150)) (lf 3359091))) (node (node (node (lf 22541129293829) (lf 14362001443) (lf 22541129293829) (lf 22541129293829)) (node (lf 12819292327) (lf 9372081013107238862932) (lf 12819292327) (lf 12819292327)) (node (lf 1728715) (lf 129754184122376) (lf 1728715) (lf 1728715)) (node (lf 14020088513050138345532) (lf 135253890302070) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 3556941829) (lf 954862082686615568) (lf 3556941829) (lf 3556941829)) (node (lf 1630403) (lf 16846028820) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 1098955282677694476) (lf 1876131) (lf 1876131)) (node (lf 3178773) (lf 140753461166168) (lf 3178773) (lf 3178773))) (node (node (lf 88859811120682653817520134) (lf 819747499211669544) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15772262603) (lf 11812429912) (lf 15772262603) (lf 15772262603)) (node (lf 128108541542568) (lf 140753058463764) (lf 128108541542568) (lf 128108541542568)) (lf 3457353)) (node (node (lf 8707709976289488437388) (lf 109963242962996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 102762974726248130400632852) (lf 138005084799064) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16309182643) (lf 9076689887159191650340) (lf 16309182643) (lf 16309182643)) (lf 3416479)))) (node (node (node (node (lf 1106053) (lf 116561319460880) (lf 1106053) (lf 1106053)) (node (lf 8781442908838841073806) (lf 7896107283534492270646) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 103367511432038939215151174) (lf 140754334613612) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1103514964915290292) (lf 882802295128490022) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 5167489035) (lf 963880282359513160) (lf 5167489035) (lf 5167489035)) (node (lf 1548459) (lf 127553751547912) (lf 1548459) (lf 1548459)) (node (lf 14832804045) (lf 17181573128) (lf 14832804045) (lf 14832804045)) (node (lf 141304358953199) (lf 1107999870696734788) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 156136825651212) (lf 1144052852273938448) (lf 156136825651212) (lf 156136825651212)) (node (lf 8412634141899923931268) (lf 138004547862550) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 936838891976294414) (lf 7852564517) (lf 7852564517)) (lf 3178789)) (node (node (lf 11342766245) (lf 1008898683561574440) (lf 11342766245) (lf 11342766245)) (node (lf 130306960629957) (lf 107762542116932) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016824868412175078228012) (lf 1107976775717404694) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3359067))) (node (node (node (lf 1409359877) (lf 918826688060915747) (lf 1409359877) (lf 1409359877)) (node (lf 16308936883) (lf 139651667968076) (lf 16308936883) (lf 16308936883)) (node (lf 66526426882121) (lf 11811323912) (lf 66526426882121) (lf 66526426882121)) (node (lf 135805995245751) (lf 1062940778773020710) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1171471) (lf 1144052856904466556) (lf 1171471) (lf 1171471)) (node (lf 499765) (lf 882790748511567884) (lf 499765) (lf 499765)) (node (lf 15101321375) (lf 114358604693516) (lf 15101321375) (lf 15101321375)) (node (lf 17249042656) (lf 1153049061244076102) (lf 17249042656) (lf 17249042656))) (node (node (lf 319523) (lf 9297969747952281223198) (lf 319523) (lf 319523)) (node (lf 1035945575395639430) (lf 1044925283906158628) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274535) (lf 1044949472289554446) (lf 7047274535) (lf 7047274535)) (lf 3457327)) (node (node (lf 15772016811) (lf 138550008840236) (lf 15772016811) (lf 15772016811)) (node (lf 1504262753647902734) (lf 1044943975603830854) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 909415) (lf 135253889826838) (lf 909415) (lf 909415)) (lf 3342691))) (node (node (node (lf 2617319431) (lf 12214362166) (lf 2617319431) (lf 2617319431)) (node (lf 16443154597) (lf 7822338331533634011208) (lf 16443154597) (lf 16443154597)) (node (lf 680011) (lf 140748494503944) (lf 680011) (lf 680011)) (node (lf 1693419988264583256) (lf 114362498285638) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 783713206178758790) (lf 810742494416699408) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12819292335) (lf 1044920335231418382) (lf 12819292335) (lf 12819292335)) (node (lf 17248821457) (lf 882782498684698636) (lf 17248821457) (lf 17248821457)) (node (lf 3178761) (lf 140753327751276) (lf 3178761) (lf 3178761))) (node (node (lf 125906229502117) (lf 6715389554328785485864) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614661) (lf 1071947981182058534) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 114360215437332) (lf 15503777959) (lf 15503777959)) (lf 3547567)) (node (node (lf 97318390243469) (lf 112161863598126) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 138005085552756) (lf 14430134419) (lf 14430134419)) (node (lf 202317522370664) (lf 891809494249029668) (lf 202317522370664) (lf 202317522370664)) (lf 3342709))) (node (node (node (lf 9740205138888510980100) (lf 15033172003) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 135802505322663) (lf 85221546491912) (lf 135802505322663) (lf 135802505322663)) (node (lf 1663131) (lf 17181310984) (lf 1663131) (lf 1663131)) (node (lf 141304224719037) (lf 1062977067220303976) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 47830836371475) (lf 100063611633680) (lf 47830836371475) (lf 47830836371475)) (node (lf 97926681115943860034904130) (lf 130852286480404) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892515) (lf 9076861010750892507148) (lf 1892515) (lf 1892515)) (node (lf 3211543) (lf 9076861061328427384936) (lf 3211543) (lf 3211543))) (node (node (lf 127005338443943) (lf 117659019165736) (lf 127005338443943) (lf 127005338443943)) (node (lf 1679437) (lf 127555160989800) (lf 1679437) (lf 1679437)) (node (lf 128108407095464) (lf 96768029392918) (lf 128108407095464) (lf 128108407095464)) (lf 3539277)) (node (node (lf 11142328850567594852390) (lf 123157382692916) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 120960574963908) (lf 1062977063663534184) (lf 120960574963908) (lf 120960574963908)) (node (lf 66528306159669) (lf 1071971071530221604) (lf 66528306159669) (lf 66528306159669)) (lf 3539325)))) (node (node (node (node (lf 1597573) (lf 138551552344080) (lf 1597573) (lf 1597573)) (node (lf 97318524526761) (lf 112163608428616) (lf 97318524526761) (lf 97318524526761)) (node (lf 135804116164807) (lf 1130538762373087342) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827109511283) (lf 1044931881714122790) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 5167521805) (lf 954875284275494988) (lf 5167521805) (lf 5167521805)) (node (lf 1564843) (lf 138005084798984) (lf 1564843) (lf 1564843)) (node (lf 6510338135) (lf 17180590088) (lf 6510338135) (lf 6510338135)) (node (lf 140204310388927) (lf 140750642413636) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1288063580368977934) (lf 756691606870229022) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 5839069255) (lf 17181138966) (lf 5839069255) (lf 5839069255)) (node (lf 15638241477) (lf 1153012773601722382) (lf 15638241477) (lf 15638241477)) (lf 3326245)) (node (node (lf 11879653541) (lf 7527082324569524437036) (lf 11879653541) (lf 11879653541)) (node (lf 8117504253868195217548) (lf 1130533261996294212) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590605) (lf 13960085526) (lf 139104127590605) (lf 139104127590605)) (lf 3539291))) (node (node (node (lf 2483134469) (lf 13087637548) (lf 2483134469) (lf 2483134469)) (node (lf 8929043885775664726162) (lf 138552693194836) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526963769417) (lf 90162369576968) (lf 66526963769417) (lf 66526963769417)) (node (lf 135805189939383) (lf 9076843010646034153510) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 2080514063) (lf 10603446288) (lf 2080514063) (lf 2080514063)) (node (lf 1024061) (lf 137998105247756) (lf 1024061) (lf 1024061)) (node (lf 1843297) (lf 114358604709900) (lf 1843297) (lf 1843297)) (node (lf 3219847) (lf 127557308317784) (lf 3219847) (lf 3219847))) (node (node (lf 1368227) (lf 116558836432926) (lf 1368227) (lf 1368227)) (node (lf 40136939708425) (lf 140754334023716) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798663) (lf 140751448162318) (lf 7986798663) (lf 7986798663)) (lf 3391797)) (node (node (lf 33538124849165) (lf 918828890037256236) (lf 33538124849165) (lf 33538124849165)) (node (lf 123159329734856) (lf 1130537660177088582) (lf 123159329734856) (lf 123159329734856)) (node (lf 909359) (lf 1062977062656868374) (lf 909359) (lf 909359)) (lf 3342697))) (node (node (node (lf 2617434119) (lf 13423370312) (lf 2617434119) (lf 2617434119)) (node (lf 65425170161703) (lf 963880279473832008) (lf 65425170161703) (lf 65425170161703)) (node (lf 1810643) (lf 1062940778772611080) (lf 1810643) (lf 1810643)) (node (lf 1040507) (lf 1098987172541661254) (lf 1040507) (lf 1040507))) (node (node (lf 149534722326536) (lf 810743593928343568) (lf 149534722326536) (lf 149534722326536)) (node (lf 17114325167) (lf 140747891392526) (lf 17114325167) (lf 17114325167)) (node (lf 827459) (lf 114358605250572) (lf 827459) (lf 827459)) (node (lf 3326217) (lf 1108019662711341172) (lf 3326217) (lf 3326217))) (node (node (lf 8412490009117514285188) (lf 774711502937882664) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1044949476249747652) (lf 140748629696550) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8121032777) (lf 13960085524) (lf 8121032777) (lf 8121032777)) (lf 3293509)) (node (node (lf 130304007577741) (lf 11677925422) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933972369477) (lf 17181573275) (lf 48933972369477) (lf 48933972369477)) (node (lf 1990771) (lf 1062946280089419812) (lf 1990771) (lf 1990771)) (lf 3408249))) (node (node (node (lf 9740205152083120300036) (lf 1335416) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1499305) (lf 90170355646472) (lf 1499305) (lf 1499305)) (node (lf 6510321741) (lf 1044942872669356040) (lf 6510321741) (lf 6510321741)) (node (lf 139104664527037) (lf 140753327489132) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10256632915856606773254) (lf 14227767312) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 97926681115943859833552900) (lf 17181925396) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 738668406630432782) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 9076897092324469669996) (lf 3375389) (lf 3375389))) (node (node (lf 6715398561535624495238) (lf 7822320299542938452008) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12249124504285601153092) (lf 130853696135278) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15906726059) (lf 1044925280483049494) (lf 15906726059) (lf 15906726059)) (lf 3490127)) (node (node (lf 97318524510375) (lf 7822338320538517733428) (lf 97318524510375) (lf 97318524510375)) (node (lf 134155184283844) (lf 1099005862830047336) (lf 134155184283844) (lf 134155184283844)) (node (lf 66528306044981) (lf 1044925280483475492) (lf 66528306044981) (lf 66528306044981)) (lf 3441023)))) (node (node (node (node (lf 1597575) (lf 900827138461597726) (lf 1597575) (lf 1597575)) (node (lf 11879694508) (lf 13422755912) (lf 11879694508) (lf 11879694508)) (node (lf 135254830145746) (lf 140754334679156) (lf 135254830145746) (lf 135254830145746)) (node (lf 69827109511223) (lf 140749300875302) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 112711552835723) (lf 112163273244748) (lf 112711552835723) (lf 112711552835723)) (node (lf 1466523) (lf 17181925384) (lf 1466523) (lf 1466523)) (node (lf 778327) (lf 1099008059235991560) (lf 778327) (lf 778327)) (node (lf 9445881521099197104318) (lf 1153055658179723332) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10551960982613777367054) (lf 9297933719155262193694) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 127008023060679) (lf 96768030367780) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676901) (lf 1044931880103510030) (lf 15906676901) (lf 15906676901)) (lf 3309863)) (node (node (lf 1044931881915957412) (lf 819749698234925100) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8707854109071898083468) (lf 1130537660042870852) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135037413930598604) (lf 130853695766550) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3440993))) (node (node (node (lf 4630814725) (lf 11678277678) (lf 4630814725) (lf 4630814725)) (node (lf 64324987297813) (lf 138552827412566) (lf 64324987297813) (lf 64324987297813)) (node (lf 12691900407449987481672) (lf 127550328324104) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 1112522164304265398) (lf 1153056755678101542) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 81604190059559036492267526) (lf 1144001175226662928) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 138551150149804) (lf 140747891376140) (lf 138551150149804) (lf 138551150149804)) (node (lf 193520556818524) (lf 936839991353720844) (lf 193520556818524) (lf 193520556818524)) (node (lf 3326211) (lf 135253889826904) (lf 3326211) (lf 3326211))) (node (node (lf 29140078370853) (lf 138549069316126) (lf 29140078370853) (lf 29140078370853)) (node (lf 57730333745221) (lf 1130511269750145062) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577798375) (lf 1153049057485979662) (lf 16577798375) (lf 16577798375)) (lf 3408183)) (node (node (lf 11068532865973856059404) (lf 1144008871808794668) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15034097864) (lf 13959913560) (lf 15034097864) (lf 15034097864)) (node (lf 140203773452463) (lf 140753863868438) (lf 140203773452463) (lf 140203773452463)) (lf 3408241))) (node (node (node (lf 13355835527) (lf 14227767331) (lf 13355835527) (lf 13355835527)) (node (lf 11437512780695877238806) (lf 963886876543598676) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1827027) (lf 108863462883336) (lf 1827027) (lf 1827027)) (node (lf 2056435) (lf 127557308907624) (lf 2056435) (lf 2056435))) (node (node (lf 14161436819) (lf 1135002771930857488) (lf 14161436819) (lf 14161436819)) (node (lf 581699) (lf 11812429844) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 1107999866938638348) (lf 1892581) (lf 1892581)) (node (lf 3408145) (lf 1099005860212703320) (lf 3408145) (lf 3408145))) (node (node (lf 30239724216359) (lf 7822230227550390878248) (lf 30239724216359) (lf 30239724216359)) (node (lf 127557309112516) (lf 108863463579718) (lf 127557309112516) (lf 127557309112516)) (node (lf 108807751456828358694338600) (lf 17181573140) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3260743)) (node (node (lf 8707709976289488486564) (lf 9371909855430677545006) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933972254741) (lf 138004547862616) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662547) (lf 140749300858916) (lf 16443662547) (lf 16443662547)) (lf 3187075))) (node (node (node (lf 9597722763) (lf 16912449603) (lf 9597722763) (lf 9597722763)) (node (lf 1007677) (lf 16845766664) (lf 1007677) (lf 1007677)) (node (lf 8389369941) (lf 108857557303304) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513899808129212) (lf 140753998577782) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10256777044239291965446) (lf 16912449552) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 125908377215173) (lf 11812429846) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315726437) (lf 891790796242731022) (lf 7315726437) (lf 7315726437)) (lf 3490077)) (node (node (lf 8486322024707295297670) (lf 9371846801737359360040) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082829) (lf 135251742646390) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 882796790993436694) (lf 1941613) (lf 1941613)) (lf 3539285)) (node (node (lf 131403519221927) (lf 109963377180726) (lf 131403519221927) (lf 131403519221927)) (node (lf 52232775720983) (lf 140753058881640) (lf 52232775720983) (lf 52232775720983)) (node (lf 139104664576213) (lf 140748494929956) (lf 139104664576213) (lf 139104664576213)) (lf 92369916026920))))) (node (node (node (node (node (lf 286727) (lf 1597456) (lf 286727) (lf 286727)) (node (lf 131404458745999) (lf 12214796342) (lf 131404458745999) (lf 131404458745999)) (node (lf 47834326425623) (lf 1108015258960576620) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135041812513980628) (lf 1153052357497307172) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1155085) (lf 17047249022) (lf 1155085) (lf 1155085)) (node (lf 11585104751533025017898) (lf 16846028808) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15101305045) (lf 129756331606024) (lf 15101305045) (lf 15101305045)) (node (lf 14093884496544902398014) (lf 114362363347012) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 156134677839884) (lf 1135023662652096528) (lf 156134677839884) (lf 156134677839884)) (node (lf 125908377182341) (lf 10402594838) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315693637) (lf 1107963581577740302) (lf 7315693637) (lf 7315693637)) (lf 3473695)) (node (node (lf 57727112224777) (lf 954855488033030184) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724033677) (lf 1130512371275055172) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389500973) (lf 1062940778772611094) (lf 8389500973) (lf 8389500973)) (lf 3211609))) (node (node (node (lf 7158066364012550996100) (lf 819747494782369827) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7717937171) (lf 123158993305676) (lf 7717937171) (lf 7717937171)) (node (lf 66526426882133) (lf 140746883694600) (lf 66526426882133) (lf 66526426882133)) (node (lf 113038991888536552793096246) (lf 1107999868683468838) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 112161729912970) (lf 116561319755860) (lf 112161729912970) (lf 112161729912970)) (node (lf 9224227824150015983770) (lf 738675560435449868) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523603999) (lf 140753998102536) (lf 8523603999) (lf 8523603999)) (node (lf 141304291885280) (lf 1044943972181147718) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 1835166) (lf 98966650126366) (lf 1835166) (lf 1835166)) (node (lf 963880284776317062) (lf 114360216412196) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449944167) (lf 936856484162600974) (lf 7449944167) (lf 7449944167)) (lf 3457325)) (node (node (lf 11611234443) (lf 117659287601196) (lf 11611234443) (lf 11611234443)) (node (lf 7449665551) (lf 114362498113606) (lf 7449665551) (lf 7449665551)) (node (lf 1135037413527748780) (lf 114362497417238) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3162467))) (node (node (node (lf 1105927) (lf 954862087988478004) (lf 1105927) (lf 1105927)) (node (lf 134702322573477) (lf 16912449656) (lf 134702322573477) (lf 134702322573477)) (node (lf 778323) (lf 90165859352584) (lf 778323) (lf 778323)) (node (lf 66528440295513) (lf 1098986073030033476) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 95667109314694) (lf 954855485616750608) (lf 95667109314694) (lf 95667109314694)) (node (lf 4228243487) (lf 114359612325902) (lf 4228243487) (lf 4228243487)) (node (lf 17248821471) (lf 1044931879969292300) (lf 17248821471) (lf 17248821471)) (node (lf 3514795) (lf 1108013065641574504) (lf 3514795) (lf 3514795))) (node (node (lf 95119098552453) (lf 9298113863140357341214) (lf 95119098552453) (lf 95119098552453)) (node (lf 12101460469257547055112) (lf 1044926383417786406) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16040911015) (lf 11811340308) (lf 16040911015) (lf 16040911015)) (lf 3506491)) (node (node (lf 130303739125925) (lf 7379517380278345973806) (lf 130303739125925) (lf 130303739125925)) (node (lf 16309199059) (lf 138004548681836) (lf 16309199059) (lf 16309199059)) (node (lf 139654017630382) (lf 8707610890496253411364) (lf 139654017630382) (lf 139654017630382)) (lf 3506547))) (node (node (node (lf 40134925950981) (lf 14362632278) (lf 40134925950981) (lf 40134925950981)) (node (lf 16577454263) (lf 1008923972329013334) (lf 16577454263) (lf 16577454263)) (node (lf 2056403) (lf 130853695766536) (lf 2056403) (lf 2056403)) (node (lf 114852565098911132447113276) (lf 17181573296) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5704687637) (lf 98964099989520) (lf 5704687637) (lf 5704687637)) (node (lf 1663171) (lf 10402594836) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 140746884317196) (lf 1925351) (lf 1925351)) (node (lf 3195157) (lf 140753863868504) (lf 3195157) (lf 3195157))) (node (node (lf 88859811120685952352403462) (lf 109962437656616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758980235) (lf 11812167768) (lf 13758980235) (lf 13758980235)) (node (lf 1049465172316979368) (lf 1108015258624950292) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3391821)) (node (node (lf 1433647) (lf 112162266251316) (lf 1433647) (lf 1433647)) (node (lf 134704470319301) (lf 135250333057112) (lf 134704470319301) (lf 134704470319301)) (node (lf 9224480056519836713138) (lf 114360215863332) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3441021)))) (node (node (node (node (lf 1138821) (lf 123156241842192) (lf 1138821) (lf 1138821)) (node (lf 8781505959783715651726) (lf 9371846809433940754486) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 103366625961301253300994070) (lf 1099009161364930670) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9298262528114529304756) (lf 891809494383247398) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 42334217674763) (lf 963880284506996808) (lf 42334217674763) (lf 42334217674763)) (node (lf 1548443) (lf 138004279394312) (lf 1548443) (lf 1548443)) (node (lf 16980353237) (lf 127550328864776) (lf 16980353237) (lf 16980353237)) (node (lf 141304358953151) (lf 140751448604740) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1279072875734794252) (lf 6420223629252828135454) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 8412670170696942895236) (lf 130852286480406) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 1153011674090078222) (lf 6778560549) (lf 6778560549)) (lf 3195173)) (node (node (lf 11879653543) (lf 1134999473396580392) (lf 11879653543) (lf 11879653543)) (node (lf 121509793800333) (lf 138001863344196) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639757) (lf 140748628738070) (lf 139104127639757) (lf 139104127639757)) (lf 3391835))) (node (node (node (lf 2483101701) (lf 918841537642201128) (lf 2483101701) (lf 2483101701)) (node (lf 12282388627) (lf 117661971955796) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332425) (lf 13958807560) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310323415) (lf 1098969576328855590) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1140973579) (lf 756691601501437968) (lf 1140973579) (lf 1140973579)) (node (lf 8389107765) (lf 114359612309516) (lf 8389107765) (lf 8389107765)) (node (lf 17114587351) (lf 1044912086343385100) (lf 17114587351) (lf 17114587351)) (node (lf 3162371) (lf 9076861042636729712710) (lf 3162371) (lf 3162371))) (node (node (lf 352291) (lf 100066161770526) (lf 352291) (lf 352291)) (node (lf 1646665) (lf 1071946881670430756) (lf 1646665) (lf 1646665)) (node (lf 7986864231) (lf 1071971070053826574) (lf 7986864231) (lf 7986864231)) (lf 3506479)) (node (node (lf 8633859947400709554314) (lf 139649520484396) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1504262754990112782) (lf 1130531063107223622) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 7449927727) (lf 17181573142) (lf 7449927727) (lf 7449927727)) (lf 3178857))) (node (node (node (lf 4764803079) (lf 13087719478) (lf 4764803079) (lf 4764803079)) (node (lf 1098981675319574692) (lf 954873080219074632) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1007691) (lf 96768163627016) (lf 1007691) (lf 1007691)) (node (lf 1693419988264484952) (lf 108863463030854) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 9346855575561) (lf 11543085072) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819292319) (lf 1071941932995690510) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214564942032) (lf 8560172032700990390284) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211529) (lf 1099009164921700462) (lf 3211529) (lf 3211529))) (node (node (lf 125906229436549) (lf 94569274638376) (lf 125906229436549) (lf 125906229436549)) (node (lf 128106595147973) (lf 1098969578946330662) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 96768163627028) (lf 1908841) (lf 1908841)) (lf 3178821)) (node (node (lf 130304007577765) (lf 116559910174766) (lf 130304007577765) (lf 130304007577765)) (node (lf 16309182611) (lf 135253890130038) (lf 16309182611) (lf 16309182611)) (node (lf 24696963180) (lf 114361021792292) (lf 24696963180) (lf 24696963180)) (lf 3277175))) (node (node (node (lf 79791760605864921497911300) (lf 15033720928) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1107989974220161190) (lf 85221680726024) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9224371956932425629850) (lf 891820483057057800) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224653533) (lf 1099005864239333480) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 47832446984211) (lf 1144014369366392848) (lf 47832446984211) (lf 47832446984211)) (node (lf 97926090784102505085681668) (lf 138004682096660) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990891) (lf 1153051256375050252) (lf 1990891) (lf 1990891)) (node (lf 3277079) (lf 1153055660595642472) (lf 3277079) (lf 3277079))) (node (node (lf 100616656707719) (lf 123156577386536) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928551710789) (lf 138004279984232) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449976939) (lf 891802890870751254) (lf 7449976939) (lf 7449976939)) (lf 3359055)) (node (node (lf 11142328842320922066958) (lf 12080578612) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 134155184283858) (lf 1130533264412213352) (lf 134155184283858) (lf 134155184283858)) (node (lf 68727329415253) (lf 1098992669294493732) (lf 68727329415253) (lf 68727329415253)) (lf 3359103)))) (node (node (node (node (lf 1138823) (lf 774708756708950046) (lf 1138823) (lf 1138823)) (node (lf 97318457409704) (lf 116561655005256) (lf 97318457409704) (lf 97318457409704)) (node (lf 135804653068487) (lf 140754334629998) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528440377431) (lf 1062946280223637542) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 42334217707533) (lf 963882483530252364) (lf 42334217707533) (lf 42334217707533)) (node (lf 1564827) (lf 135250333057032) (lf 1564827) (lf 1564827)) (node (lf 794719) (lf 1062977062656868360) (lf 794719) (lf 794719)) (node (lf 9445881521099734106334) (lf 8707908145663846449220) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1288081172555022350) (lf 9297915704756752678942) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 6912925767) (lf 17180876822) (lf 6912925767) (lf 6912925767)) (node (lf 15638241445) (lf 882802293517877262) (lf 15638241445) (lf 15638241445)) (lf 3162407)) (node (node (lf 128104984289445) (lf 7896017206044386557996) (lf 128104984289445) (lf 128104984289445)) (node (lf 8707800064226900869260) (lf 1071964473856475204) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590573) (lf 11811880982) (lf 139104127590573) (lf 139104127590573)) (lf 3318163))) (node (node (node (lf 4630618117) (lf 918828892922937388) (lf 4630618117) (lf 4630618117)) (node (lf 1482805) (lf 139652204838996) (lf 1482805) (lf 1482805)) (node (lf 12691792317210438565960) (lf 91262015422472) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1144050111280365782) (lf 1153049059096592422) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 3154255887) (lf 918821190502694928) (lf 3154255887) (lf 3154255887)) (node (lf 12685058221) (lf 1044920335097200652) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348696) (lf 792723703766220812) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3260675) (lf 129756331606104) (lf 3260675) (lf 3260675))) (node (node (lf 1400995) (lf 117658348077086) (lf 1400995) (lf 1400995)) (node (lf 57730333745223) (lf 96768164585510) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798631) (lf 1062927584633487374) (lf 7986798631) (lf 7986798631)) (lf 3424565)) (node (node (lf 59926403915789) (lf 9371864818334892130348) (lf 59926403915789) (lf 59926403915789)) (node (lf 123159329734856) (lf 1130538759688732742) (lf 123159329734856) (lf 123159329734856)) (node (lf 7449960495) (lf 140753058463766) (lf 7449960495) (lf 7449960495)) (lf 3195245))) (node (node (node (lf 4764917767) (lf 13691543628) (lf 4764917767) (lf 4764917767)) (node (lf 65424633159703) (lf 9371909869724328706120) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810635) (lf 1107976775717404680) (lf 1810635) (lf 1810635)) (node (lf 1007731) (lf 1107994371796418630) (lf 1007731) (lf 1007731))) (node (node (lf 1204243) (lf 11677319184) (lf 1204243) (lf 1204243)) (node (lf 17114325151) (lf 10402054164) (lf 17114325151) (lf 17114325151)) (node (lf 827427) (lf 1044949472155336716) (lf 827427) (lf 827427)) (node (lf 3195149) (lf 140753864622196) (lf 3195149) (lf 3195149))) (node (node (lf 8412526037914533249156) (lf 9371720700947792756776) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114362699792580) (lf 140754334040102) (lf 114362699792580) (lf 114362699792580)) (node (lf 8121032745) (lf 17181310996) (lf 8121032745) (lf 8121032745)) (lf 3342661)) (node (node (lf 103915460010125) (lf 138550143057966) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933972369429) (lf 17181925584) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986913395) (lf 1071953479344177188) (lf 7986913395) (lf 7986913395)) (lf 3424633))) (node (node (node (lf 1138699) (lf 983107) (lf 1138699) (lf 1138699)) (node (lf 1482921) (lf 91269867290632) (lf 1482921) (lf 1482921)) (node (lf 8389402717) (lf 1062957271447273480) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345131228) (lf 1108016362028974190) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10256777031044682629126) (lf 14362001424) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 117111747322053) (lf 90170355646486) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990819) (lf 747675606019391502) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 1153056760912593012) (lf 3391773) (lf 3391773))) (node (node (lf 8486322024707362447522) (lf 7896107275837910876200) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12249052438445024641036) (lf 138004682637422) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040943819) (lf 1107975676205760534) (lf 16040943819) (lf 16040943819)) (lf 3539279)) (node (node (lf 97318524510351) (lf 8265096207105371308084) (lf 97318524510351) (lf 97318524510351)) (node (lf 1761367) (lf 1130537662458789992) (lf 1761367) (lf 1761367)) (node (lf 66528305913909) (lf 1062939679261392932) (lf 66528305913909) (lf 66528305913909)) (lf 3473791)))) (node (node (node (node (lf 1204363) (lf 918841536971112478) (lf 1204363) (lf 1204363)) (node (lf 11879694504) (lf 138551887888456) (lf 11879694504) (lf 11879694504)) (node (lf 135254360342726) (lf 140754334695542) (lf 135254360342726) (lf 135254360342726)) (node (lf 66528440279127) (lf 1153030367398641702) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 112711552835717) (lf 1144026468625399884) (lf 112711552835717) (lf 112711552835717)) (node (lf 2056371) (lf 698136016963354636) (lf 2056371) (lf 2056371)) (node (lf 8523604055) (lf 1108015258624950280) (lf 8523604055) (lf 8523604055)) (node (lf 9408965512754617893054) (lf 114362497564742) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12819095695) (lf 95668115193886) (lf 12819095695) (lf 12819095695)) (node (lf 118210990497927) (lf 138000521789476) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547845) (lf 1062946278613024782) (lf 16443547845) (lf 16443547845)) (lf 3326247)) (node (node (lf 1400875) (lf 9371765739143089799212) (lf 1400875) (lf 1400875)) (node (lf 7449698375) (lf 1107993270875504708) (lf 7449698375) (lf 7449698375)) (node (lf 1135037413930598572) (lf 134152230699030) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3473761))) (node (node (node (lf 11074117765) (lf 13087653934) (lf 11074117765) (lf 11074117765)) (node (lf 11363716799950764785700) (lf 139652339056726) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 778333) (lf 129749620015112) (lf 778333) (lf 778333)) (node (lf 1144050110474928310) (lf 891820490170613828) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 96217938911371) (lf 783718697226534928) (lf 96217938911371) (lf 96217938911371)) (node (lf 1564735) (lf 85221680775182) (lf 1564735) (lf 1564735)) (node (lf 193520556818520) (lf 882802293383659532) (lf 193520556818520) (lf 193520556818520)) (node (lf 3350935) (lf 17181573208) (lf 3350935) (lf 3350935))) (node (node (lf 88255274378863047984037892) (lf 139648580960286) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166948361) (lf 1130512369261789222) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257863) (lf 9076861011850404134926) (lf 15638257863) (lf 15638257863)) (lf 3424567)) (node (node (lf 97318390292645) (lf 9372080991117006307372) (lf 97318390292645) (lf 97318390292645)) (node (lf 123159329734856) (lf 16846028888) (lf 123159329734856) (lf 123159329734856)) (node (lf 139654017663206) (lf 140753998102550) (lf 139654017663206) (lf 139654017663206)) (lf 3457393))) (node (node (node (lf 13356032135) (lf 14228414548) (lf 13356032135) (lf 13356032135)) (node (lf 11437512784544503480342) (lf 9371909876321398472788) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1827019) (lf 13960085512) (lf 1827019) (lf 1827019)) (node (lf 2056427) (lf 129756332163180) (lf 2056427) (lf 2056427))) (node (node (lf 115460667555987) (lf 1144009971319816208) (lf 115460667555987) (lf 115460667555987)) (node (lf 614467) (lf 16845766676) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 140751448145932) (lf 1925349) (lf 1925349)) (node (lf 3440913) (lf 140753058463832) (lf 3440913) (lf 3440913))) (node (node (lf 30239724199943) (lf 810740299956912168) (lf 30239724199943) (lf 30239724199943)) (node (lf 1663051) (lf 138001998282822) (lf 1663051) (lf 1663051)) (node (lf 128108608430249) (lf 129749620555796) (lf 128108608430249) (lf 128108608430249)) (lf 3293511)) (node (node (lf 8707655931444491223180) (lf 1008901982096457774) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 64327403610133) (lf 130852286480472) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662515) (lf 936856485638996004) (lf 16443662515) (lf 16443662515)) (lf 3219847))) (node (node (node (lf 13624254603) (lf 16913031292) (lf 13624254603) (lf 13624254603)) (node (lf 516147) (lf 107762541953032) (lf 516147) (lf 516147)) (node (lf 761941) (lf 1044943972181000200) (lf 761941) (lf 761941)) (node (lf 9335178535360133824700) (lf 936857587298123844) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1302683) (lf 17046683664) (lf 1302683) (lf 1302683)) (node (lf 117111478853765) (lf 16845766678) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852597349) (lf 114358738927630) (lf 7852597349) (lf 7852597349)) (lf 3522845)) (node (node (lf 1384489) (lf 7822338313941447966760) (lf 1384489) (lf 1384489)) (node (lf 130305886871749) (lf 135251742384246) (lf 130305886871749) (lf 130305886871749)) (node (lf 8389501035) (lf 891803990382395414) (lf 8389501035) (lf 8389501035)) (lf 3359063)) (node (node (lf 105015240155279) (lf 112162400469046) (lf 105015240155279) (lf 105015240155279)) (node (lf 65426915254343) (lf 140754334580840) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664576181) (lf 8707908128071660404772) (lf 139104664576181) (lf 139104664576181)) (lf 89620801110032))))))
set_option maxRecDepth 524288 in
private def p28571 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x261968009008e01240258cf10a5f153409a852e99e307ec0fe8d048013153409a8047065a0024297c18f02f10026196804b0092011c0fd80090a5e05a438a8d0304d2341c3238d008e2b0d442b5452f8a9a04d40c7817a80130cb40fd806100c6012c024871502d234041348d0719e225e42978351069a340c67d83dd00111c56196854d026a0184031804b0092011c7d9817b0322062c681809719e90cb62a682e50096013402780471f623f14196834d1b320fdc6cb8d91009604d40308063008e3dcc3238da104d205ec38a8d469ee73dcc6a34fdd899a049a1f4c3e707d211ba7edc4b5024d3f6609a8541032205e2269c62709a615727ebc5130ac93f0e00f80c4801300240008fc29fab12341cc4d458d96045a34fc65b0d3d001e128804b009a013c0248047000e3f5467e8d931afe07ec6a24fd584a2012c0268049008e3f546ca8d811f4e3e5a7eac251009601340238fb31afa0d347dc85451b122b446c3804d0096011c7e285cb1b093f4e3238d829f67012c02480470a9a3e5c7e58fb31b213f4617181330086009a7e7c3c508dd3f361a78fc095a30e141dc47cb8fbe1b9a35dc6bb0f952b3e5688acf08dd3f2e1a68fb89e2f148c021830c800f3c5c128804b009a013c02380071b4e3e5c6c040079e2e0944025804d009e011c0038d931afe351609a818f02e9001e78b804704a23e5c025804d1b063f146c285011af601840318009000e00046a283dd05e61d5435d8713012604fc6b58195043d3dce1ee8f729f931e1c7e3c7df0e1d3f161a88fc18a7e3ee238ac5010012001c00083dd05e61d540c686bb1ada1c4c049813e812f149c280800700023df42ae80970f6a04fc35fc6bf0e29021608180849f6f073c11041f983f207d41534f919f220bca78bcf171f6e3f0409283ba9f6f012c02680491f4e3eda7e1c5010aba3dac1794f73812a3dca7e0cf171f823426024804b07761334684804b009a07ec6c74fc18096049c2668da28f131ee43c44fbf8106031278bc251009601340248f171b3e3e9c6ca4fbd85ca0c9a7d3ccff03f636026cfc125077a04941b682eb00c2018c025804d009e01240238d9f1f4e33dc6bf820106a236246c18d851efa19246c58d8f0d5a19a47ddc5cb1b0d3e9e16980ff03f6048c2588fa702da06447ce83589b3f0494175806100c6012c026804f0092011c00480070002364c6bd8cf906a23e9c1028d971b3236742808f7d05e219243aa8d9f1b461aec0c686ad0e2635b4334813f036e366a78bc0931e2d3ee617283289e2f0944043812709120bac0308063009a013c02480471e2e3ee41ca82e706ce03146948d13026a15340bd832903220d727dcc3b3134208544b34f17808e013c026804b00920bac78b8fb19b260b947d84fa7826a3e9a7d7c2e51f5d3ede0258d949f4f05ec2a0854d06b11c067d387009f6b0eac7d6c6c50e0d1b2e36587009e2f3e541d98fac8ee73c5c3b94f6d8c8e14a47b64fb383f633ea0bec65b02fa151c2a5869e9f63364c6bd8faf8a9a0ca27d6cd1906ce03127d5c1a5042a083a7d4c3c107d91dbe3b78fa78fe21e627d2c4ef0c113e8e0d2820e9f4312341f64f9f892e11e41d586cb0edd3e76172832c9f373de425e4f9985ca15341964f97826a15340be4f9589120ecc1ca4f938fe21dba7c8c0e91f1f1d4c7c6c7b90dd13e2e2ed86069f1312241ca47398b3626a2364c6c90e713e1e2458f8585723e0e32c867c9f031f7c3a84f7f8a9a05ea7bec5ad1ed91dfe3f8877e9ef71bdc3cd46c58d8a1dca392c7e50e491b2e365879909793de6785879a8f031b0c3c04f778eaa1e5c3894f7589220e6a7b9c00900020bbc21d8f718ea21f7c3c34f6f8e6e1f6437c4efb89b63bec3a746998cb61a627b6c00900021404178855d1ed71d443ef87b09ed303fc08180c49ecf17cc15786629ecb15c42cf47ef8fde173a7b1c7370fb21f9a7b0c1a504153d7e29e85629ebb06942cc814903b915b626e86388ad715ac26e856c9eb7155c7a84f5989d213bc2df4f5789ba137c2df4f558d8e1faa7a9c5430c713d462d88f4b1e9f17443f7c7ef0fe21eea7a6c30507e91efe36287be9e5b0ac47964f4b8caa128c2d886829e770ab479d4f4984de3d1e14d82129e8b04dc09c82a69e8706940f04f418e2e1f743a74f3f8cb20aec2cd867e9e7b155c2e84f218ca63c8279dc653090a17cc3314f398d8a1b8406846f78fca1bda39ac7e50e693cde17382e908dd3cd621383c307c93cce04f814b03c53cc62ab89669e5f17a41f74f2d890a161c3324f2b84523ca60d282b7054d3c9e242810a9e4b194c15985870b9e1eec3de86cb0d821dbc3f186651dff10fc77f4f23844a096a790c4850cc53c7e0cd821e9e3b147c1874f1b8e1a3c1e3ee87168b8f021c06845c58b8a139c2e347a7816a3c1a064c0c9002e032a398c6c90e611ac635887a709b53c6678a86889e2f1f043fb4f158fee1cb63e0872c9e270b5435247298fe21ca2788c3c507dd3c3e2e786651e1b1ef4785c7e50fc53c1e32a8f069e131fc43804f07894a16c416586891e0b046c781c7f90e131e8c3844f018fe21fba77fc443075d3bf615b81dc9df71f743d346c78d8e1bf24dac093021a240e06886f70fca1b72468c903136a02544684903812602644814ef9892e12f2260c365072512fe260843f097d) (q (ReplayFast.packedGroup 6 0x40ac20580038eb21d743ee87b90d9a1bbc036800301f541f629f80758a2241f2039c5710b410006039800100e9422e1a78562a11309a40bd508785b600c417950858ae2170a841c71d20c1420629d85c2a07701cc36a874b0ec242040bd903b0ac542062a082dd0a2235c4200831b0a6237b42b887e302d2170a83ed07d0ac940fe81f859ca0eb176c3348606a0b337a482c8de720ea370c026807320ff1b3c3ef87511f820d3c83d8ddea0fb066c6e7507b85b600c483cc2f307ba353283bc68d0b8941d66f3853f026a064c6b8817b0096094413480731be21b3420187dd0dd603ec06c8d4ca0e706b415350719bbe41be1a783289ee73dcc3a8506d806240f2835c03105e640f41e98def0a2618fa834c12d0a6e095c0b25059a0b237a282bd05720cf07ec6f683a71a1941962a0906383221592830c12d0a72059282dc53d20b5417e16e812d0a72059418d825120bb0fdc31e505b8a7204b416e86cf0daa1b4c3ef874b0f2e1ea43b0871d0636058c1fb81e720ba18f27ddcde11bce013c6f88fbb0a6941666f0905920b5417627785d50b86136c2b78deca0b7370c6f3804f05ba14e48298072a0b337840278de700e61b543a587611ae20b74200831b0a6237b482b8dce8a6b0b7429a83ff0635415e0fe8fd885e30bc46224717825a1c5a178cdeb05e205fc0c28dcf1b86172c10f81fd1bd90bc617890558686379a178cdeb008e415402f8dc31ae214b46a6802d00e21b4c3cb871d0b9637b41788df2a0ab41446f0852b05ba011c6f3807120a71b543a58761063610046b85051805a35320e0c1d103820a9a827c2db1bce353420083dd06360bcc826cf810eb5412e3cb871c8b93117c1c942f1825a0594817816304a237c40f385430d1a17247f440a583aa02941b683911bbe00c41785049801a005c27e8deb0a0207546ef83910149411e27e855c8b9313bc2e450459b061eba821c3a71bd941062cf903f89de181a81ec2db0a160f6c179503b86b640e60c88dce884318e42dd84f8883f107c22e84209f5f017c7d75037878a107281ac5db0a3e13e2819c3dd05e53c761718f1ca063012c07d800300e140be12b901ea05b00bc0158cb8a05714d4205831aa053401c02790278f6601c4812c7970da5408e2898568a043014403c800aa03f04b480d501d920e01c280dc52d00aa059280cc5db0c790c961728324a02f03ec80ac71b20271ee4377501180ba0ca2807cf0302313dfe02f8f7ea01b12c420e490f86a614542b14611826600fc0a8460b816a02dc48745a78c22138430545a38b4e137c2d1500b876612241ce47278f821c9a804c5f30bee28d2803c52b0ab91c5e38b80b702c540160d081f0a007148c0ac500180fa02827ffc5db0c113ff62ed851f0c113fee1338263054d3fe627b80269fef146c1c885a69feb02dc2da8d2e9e3307c432a8f189fe71d2c3da413f825600d40db813e9fe3176c7f44fef8cb61964353463f8bb6183231dc63b09d218fa72fce5f1cc2172c72e4fed9cc639743248e5a9fd716c475c47fb818e069c03e81e28e931fec143874d0e911cfe3ec873e9fd3150c34686389fcf07740f281a701453f9620d86369fc701f40514fe18206028a7efc3c70bcd3f4e03e80c49f8704dc0d380269f77367c0394fb7803613e27d9c201043d3ec616e805906351f2638887b90f913e9e11482a69efb04d42a384f8920f3c1c36648e9851e11ba472c90711d217c447249078be617dc483470f80de1c3c7b9c7df0d9d3db678387ae9e1f01bc6cfc7590fba1b326ccc0191f85363678981a50411362e3298f0e9b1313e432e85e108dd1f8e29d85648faf002c38687dd0d5d1b063f186c10f3612ea361c6c30fad361e16d82f09b071f743ac4d7f825604fa6bec53b0ac5177632e85dd08dd351e280833d0ab93426302867a9a0b0d8423a83769a0712c409140ab89660b5c34e40a7814e003c0554cfd891a0bdc1ca4cfb8cb612bc319869a99ef0b1c05d811a99eb18042fe84f899e3195430d868295f71044568c7810e0919f6248867c941f196433d867d0bb6146427c49c78d9e1ad600586b50d6514be25e8689065b3c043cc41f785aa1a7a065c5150611025e3c486d08013140c09f40078096001c027804d1afe364c0248cfd03f6002410f406385a21a62004c04b000e013c0268d7f031e364a003c04b009a012402380071b2a36047d3852e800f0184031804b009a012402380091af633dc7e28d85000e36242a282010b8a3ee42e1834d0ae2360c6be8d8706e63db46c6868d1b1d001e02680090096011c0248cf71f8a361404b81f70196031c08f808115f6012c0268049001233dc02381f70196048408f85a9000e018c1968fb9138e15242dc869f141d0cb6025804d0012025c0248cf7008e07dc06580c701063f146c28087069a360c3248d8f1b160494356832d077507de04b804d0012012c023804919ee3f146c28d7b03fe07dc5688afb9b062bec57c86470c9236346c78d8b04c61334356866d054d2b460048097009601340238fc51b0a2b447dc85491fa63632568c04b009a00246bd8097009233dc0238fc51b0a021c1a68d831afa19246848d8f1b160ecc6cf86ad1f7e0cb63348f74812f0134004804b008e3f146c280971afa0d345688fba812f012c0268d7b00c2018c7be809706e635ac6c381951f6d) (ReplayFast.packedGroup 6 0x29417850318a3241d2269c003068604d47bf825109a635c43a586d50de640c2269c7d10f6a000c12882691be214a432384d2a13b012c84c826b2115426e27f8649200d262e00181351efe09a46f886470806262a84cc02d00e1423e200831aa11304d41348f7ea0ff01747ce507d8a96422283dc5710d1a16fa83cc57308dd41c602f8f98a0d719a42ce4ff39fe61b52001c003188940e620b906a86530b941944de9891a0fba194c32f0651000e0018de9207214546ef833f1bcd40e681c8de90a7e000c19785628a5f1264297506f8d9e1ede3ef87b6a07337840018de70672311280ec50b07c217ea36cc7dd0db1405e12b840b202e41823a1c7f10e860a1a135c6ef0f721b42001cde9000609ac02e8d0d188a35c402f8dc30a7e011c6f38dcf0336424c6ef901d063e40e46f882570806159416d84fb09a2353281cc19b16522c9c2b284e1207218f4067826304ce32e40e08220a0cb14fc838505781b20f7401d80e8a09f0f7c21d426b9bd209ac00144d98bb618da135c4d91b86011c6b88c451bc214e416e8de708020c6c3ac87dd0d9a413c3ae87b90dde353406c80fb04ae37c429e826aa09f05fc82c44d98326413a05cc02d01b201b436687dd0dd61b543a587610d9e1f7c35982dd063603dc26c80b90015414627785c2a09f150413550398a2a144c6ef908f1bdd000e0018c449f9b19a46f94fbb826a3dfa1fac62721361c7a1f8c3f108aa0fd27c8c6bb0bf51d5606c83dd01f610ec379874b0f150c3e171830e8e2f137c2e146e985360822268c03b07ba036417980fb0e9e01963ee86ea800737a400184d100ca41f46f585071f99135e17180412071134626884d71b8637840278de70dd237c429a83ff0eba35346b887b901b2095c37780fa8dd305fc832806489af134482b8dce89a337846e79051009e019426b84d509a201c436786d50da61b343ef874b0f2e1f7435987610e3a0c6c83f8dc30e2e05946868fbb00ee002c0778d7083eb15042b240758ea20f743ef87870879019603a817f00c201940fa8cb9019e42646e78d0d1b861ba48498ddf1bce3e44128812d02fe41ec3aa87970e3a087c0f3820102ce14cc6f646e983ea32e403a90991b8604b403280611bc214e416e8de71a9a35c420080d906361d6c3ef86b30112002a0fac07500ca01840bf81f51b9e413c374906e9df715bc77d506f9bce370c6f885372126377c16d812d1f22094410f81e702ce1c643ef875120f13e4616d8279046e379c6a68d7101b20f747c846e980ea05fc82790931bbe14fc6e7806516522c9c6f3907b0ea61ee437485650442144c6f783db213a09e411b8d4d20de35c284ec26304ce0702827c07503ea01940308de11b8614e416e817f1bce35346b880d90802413c18d8ddf0eba14543dc86ef01f6095c84a8df0a117036407d506f81b203a20fac07502fe04d42a0817902f60b346e781f516522c9c13082a703a3074411050578a8204d40bf817920ae378203ac0752097012c6b8501d833615aa03ad08b1b86412c6f080751be241bc6e7901d0a6e04b40b181e71e3d422e8258de1211641be29f82e520dd42660678dcf1fb23432845d04b1bc2373c03881912126377c29f86cf0fbe379c3a8903d1fae37ba7ecc1fb1fb1420e27584ed004d412e02780751be2420c6e1904b1ae13eee09686d30f2e1c747dd504b85ba095c81590610ebf412c3af50839b9e41fe82b8fd884d715942b5851506ad01d629e807504d5416e3a887df0d9e01c281cc391061940b6025807084d709ac6e190391bc2416c172853d16522c9c0148031205a377c28a834f06560c3420a8417071f0e3c1c0846ea0b7379c026905aa0e31454845506f806241c2835c41508dd416e83f8070a07309ac6e1804d1bd640e40269059a0a201c281cc6d320b61e5c12890829f77058c0f380c684d714f45948b27026a3eec6f08de7207205e40bd909304d6377c6b882db0062012c03886cf0fbe1d44835903d05e637bc1e98dcf0a26176c30382b903f13eee09a853d207205e482b8dce800737a40018fbb02fe13ec84e906f1f7641646e18dcf02fe37846f8804d09ae13446f385350ebe1e5c38e90991be2095c6b8506f9f7605fc832c4fb212941668328fbaa0a7013c29a503b8cd21a927ddd05320fa3eea136c26b04da0a9a7ddcfbb1bc2414c27d903b1b86013c82984d709a2000436987970e3a058c0f390850b6a37b281dc1351bce3784027903aa0a737ac2838ddf05c6414c29f906ea0a7414c6f04fbb8a7a3eea829c04f1bce000426a84d120a5000e6f4800320b1423e025908ea13b14fc2b2509b8e961f4284cc167212f079c10f47a98fbe1ea426d50958a7a1592846c13502f51aee35d87549f9b3f346ef4003800614fc0bf8de72126377c01890651b8601342b28513211a37ba832c0031bce14fc83250938a7e0d3c28a8568a0cb04d40bf81791b9e07ec686804920ca14542898ddf1bde423e018908da07a41767b9806c80073784001853d1be2013c6f385350eb21f74366905100d9000e6f3817f009e42548468dc30a72000c027909305ba1b543a58761211e417418d400384a2000c6b850959be214d43ac87dd0d9a424e03680311bbe14542b24003809e0b7420080030635424603e80c6a11f13842b2508d809e0b7409a854102f635c412882691be2))) (q (q (ReplayFast.packedGroup 6 0x40d610090909f673ecc7394fcd8a5a06140b1473d8d9e1b347e38f07028235fc0b18165055608e40d082c1050e1cf412d439d809a061484c4397872e115c1ce4deb8d1a37aa6bbc03b1f9933c61028cf09ae735cc2008d76a067015c847502b8bae40f431387950ea540a61b6859ca04312ec35b879aa03708c46a65017835a13e2808c4030c4d3796273859c9adf37946b74ded8a8637b2801cf570fc53f9629d8fdf8a2215927ecc3dd087510f621e8f7105dd3f361ee82ee9f2f144c84a4f7f85a20a9a7b6c48b0ced3d9e2a28f9c80eb01d43a64f5d890e0fb2125c5db04953d3624483929e93142c1794f3f9ba2100c6ed4f2d851209ba6fdc515061915a629e85689aef102c6fd4d739ae60ffc6bb4f2b845e037a790c3ed08ca0e526f2c4010806379278bc4b3024537ce1b38084964b2c8c592846e9be30b347a44def8d721c723afc75f1bbd37b67ac86369bd73d641254d0983fa33c62a38178936b3e34005432b8a9a0caa4c5c53f06551fc602c905e8843150c21047e58a963f9205cc18f01711f7e19d90288e731a8439c47dd856226d23ecc059202d05f609a817c8f9f0b8c4c547c7866e426a3e2c51120c51f0617190348f730b748154009825600223d6c6591a111eae24f8cf08f4712347a646678ca6199a0a1c12b02850506095814085db0b6c17642ef85b60bba17ac2db05e9059e096816686370b7418d4163825a058a0b0c12d02c11a1632a86848d17195434546878caa1a1a341c6550d051e8610a8f5c8f2f194c79647558ca63d9a331c6530cc5199632986648d131954344474d867a1d52385c74d0e151bfe3a686fe8dc71d3437147458f461d123bac7a30f411dae3d187748e971e8c3b546bd8e961af236ac74b0da91ae63cb86b88de31e5c37847698f821da23b2c7c10ec91b863e086e08ec71f643b147378fb21cda390c7d90e411ade3f286b6850f1f9414347678fca1d9a3c9c7f10f251e363f8878c8e771fc439d47958f721f3a36bc7df0dad1abe3ee86ae8bb31f1c2ec47938f8a176226dc7ad09b51e463d584da88a31e54228478f8f2211423c6c78d08a11d163c984508d6f1e3c22842878e8a0a1a005c6b700151abe357800a8d731ae400546bd8d7a002a6f3c6690a3241026f0c5450649377e02c90609b9f0ce48294dc385ca40426b8c1332005353632e8fde827f142409f4d0381fe340a33ec6590cf933de2528cf681970b8c06540df8202037a2f3c65d0bcd06be09b81ae8d2f196c34b469b8cb61a6a34ec65b0d3905e609a817882ef04d40bb436b85ce0daa0acc13302b1055e099815682a704cc0a94155826605520bac13502e90c2e171830a86230b8c188457b8cbe15ea33dc6590cf519e632c86788cef196433b432b85ca0caa11ac13904690f4617483d082a304cc0a8412381fe048a33fc6590cfd343615a8f20861b0b8c186430985c60c2267dc05b1fb132e61688cfa8157196c0554c4580be3e5a594c2e31e2d2c9e2488f3e93170e1c18641e5878a10620efc1df051a07923e8c11101891ed602a812d2116405480d477b867a40ca3acc5491f710c9e17283f7064d1d5601d90328ea315147dc40a58a52029481747478ae2167226bc51b09ad1c7e10f8f2904411bf61668f2a8de71bf414387a30e8d1bbe3a5871e8dd71a3431d46e786ce0e62369c261054d092e2a19048814b3db42ae40778d6a1d6a001cc452096353403b817f188a000c0c28dc3014a017c3598df11bce191c6b884030686373c09a854d0a523dfc1288b27165202e484587550de6377c3a5878b0fa2413c21d86271bde0f4c2ea851f0496183c3368df282f704d4134854b02ed02966b880a51a9902e609a817b02f209840fc40a5800631146f08077030a370c09a817f1b9e1b4c02d8d0d014a37c4134854b02ee07f482140a58006311403b81851b86016c686800d06760b74815840b0eb602e43ef80cf0ea2029465c46d3988a03640018de106760b7403b81851b8604d40bf8dcf0d6637c4815840b0eba1ee437780fb04a205ec0ba854720cd1ace09a907c80ef3114001905500ed135602f8fb889a71f943bd4077988a134c6e1804d1a9a35c46e78c451bce262c3ac84d31b861b9c001852d2146377c84c86d50e961ed42ae83f70f16413c6f790471bd63f3465c812d0da61e5c38e816303ce135436687dd0dd61b3c3ef86b3005a036400580f7204201dc0888d0d00ba030a373c3f70006191c3248df11bde37cc6b886e71a99134e3ac898b07ee379c6e78c45031e134a373c5db000600b484c909d01b21b3c12887df1fd21d443738ded2066377c82c85cb1bd5416628f90750cd20f4c7fe823701d140ce16d850120651d664c583f7188a000c6f082dd0a56013c18d87590fba1b3482c50a7806201c27fbc111024d3f367e68ff6931735c44c58dc3215231146f3804b20b2000c29686d50da61d2c3cb87b50e3a157481784ff1be2429c6f7498b9bce373c001854f031e262c6f0835b080225da854cde7188a35c400186471be219246f790a51b86013482c90a7800642946e1852d0daa1b4c3a587970ec21c7480f8251203215246f0908f85ba423a852c54b04d24062851c031204e351a7fbc1d51fed428609681e902c5427e1f082f385b60bca0b2c12d02c94126346863685e3033c03740a59b9e311400180172092) (ReplayFast.packedGroup 6 0x79c10f821d032a06c40048e0481b7148c06d4191831638e464f87111c0a06040168d3f009206440388e73033607420c8c19109ab066c7394191832207460e88ee083231b3c7c08ee1193e00b40c884fb0a2a1352388c08f0a2e06643f144d5a0c23a6a178c5df04690996291804320bd05e60bc86fd21190866020830a8317062c73941b58a46010c188418b836a062a0fcc579035d06d604781fd0a8e1c5c04781fd0a8e05fc0bc800d02ee327c6048c05036a3bb40c38e0504ca098484e41b582fe06463f1808e8317023c0fe854703163bb40c887e30e2e023a0c5c08f0a8e34fc64f81b503160cbc19d84d51d5d062e64f8049017233b40c58e05005e01c20c5cc9f0316073401f81550a46429c74d41b5811e07f42a38c09180a06d4702818b02f205dc00685c50b860b4426f857902aa055c0e58fa683af13bc26f860c836b1b3c7e38c9f005e00240d8808f03fa063c10c40b980560124178408f811e36e2000c0070001023e3888c9f03ae33b401580b9009601c476586cd1b063c1c0478e05193e012c3888ef303f23bb42938ee120663abc84887931d360d340da47938d9e3e043888c9f03ae33b401581f91dda14048308d66836b07e47768ef31ce640943d986d10f121c4429380b90a46010c18781b50aba192477a8327832a09340ab41b587a61c440fc8eed0aa60c9c21d40db80860c3a047c7111de607e477685271d96023c75780db0d9a360c8198ee081b702e43888c9f03ae33b4025802b00e1023e0fc8eed0a0604ac64f804b0e22075c676802b1de6149c05c8c071dc201c436786cd204a3e047e387b3001205042ae81b5046e192477a808f1d360d34855408f85b641846c382f3011e0f5435780db04821ccc3c985ab0d6142ae64f871103ae33b401580b900e21b3478390910da21e247de8fb9077a0fdc27484dd096a18341e984368e2307e47768711193d42460fc8eed1de6327c02f805d1c7242d469f41d783f23bb464f81d70e230d0c77043a58e2205020ebce73193e075c0248d3f009a38e402381fb2121075e0fc8eed03ae381485980b9193e01c436786cd1f8e3c1c00481b11ce60e948578e38874b07e47768c9f1f9a079c10e41d7a16602e464f83a51a7e012403883a51a7e075c73943a5807e04cc85983a51d5e0b940fc8eed0172327c03e805d004e035c7e98111216e01c43668f0700ca42ac1fb80f71b7142de64f804b1b7142ae02e8c9f018e3e740f3854d2155075e64f8049007e07e47768ef30d9a3c1c0eb8e39216b07a47e650b3874a3abc64f80311d3600bc70285231d9642c61a687ce874b0e94014803f1c0a359c05c8c9f009e42c48129098a16307e47768e730172327c38e8713001206c4110821d031e079c855cfcd1c710e9677983a5215542be0c7822083af3024602818b03ad42ae1d38d3e874b327c1d2802f1c0a40040e68e72874b01f41d28e9b1d960e1c05143a5993e013c05c905b03f23bb42808c9f009e021c77985270172301c03886cd1b060c6c1cf83a5215507e60fc8e72a15b14541a987cf80821f3a855c2f31b0e11ec1e1837921531da43c7509f8a2a42aa78fc5130ac533ee29f90a882a314cc01580cf02a11f462da81628acf0d4c2b3471586ca15ea0e8cc9f215a0cfc0e841f99ace36e464f802d03f23b82388c71101d107e664f804b1d96066c05c8ef30e2a15ac757832f0a6201c46cf903283a3145474d415183d201bc483816281733bcc64f8c09180a05fc0a8800d213e3bb40fc87d119da00fc70281811c7239cc2a081d101711f46739909f1dda00a4006800f02fe327c67d8e39030214cc70280431d361f4467d8e39215e3abc2998c9f009a3b841d3806d1a7e1b3c3668f811e0e40f477a824d018e079c0b3825104f11f4664f81811c0a359c28b804d001a0044007817f181230140678d3f1e3e08840f381ff034a052c0e582a70aca13a411a825102ce36e438d80d920261f4407a50a986a2370a67dccfb1a7e0e9c8578eaea13f00a4006800f193e06140c38e391ce63814021803f1d36359c676909f1d5e0e9c69f81fb018d427e2808c9f0682061c7028e73030a38e40bf8c09180a42a42a68d3f0172012406781cb049201b40a986cf0a423e0484f8ef482a3054477941f983f2381428b817f215b3b841978c9f06723abc29f856683f3327c197818703023bb471c81f91d5e017c7e041f9993e0ce47704151993e05fc6048c0503f23abc8568eed030a061c71c8e731c0a017c2a680b9039609240a850ad993e42b470281811c72017c857cfc51d9542b629f817f0a2e3b2c1a88566a1570d3c18650a980ba05fc64f81851c7239cc0fd90a38a9a05e20fcc17f193e302460283a71a7e07e47768185030e38e47398e0500b607ec0ba817904c2099426e909d82ae0554124909b837e0a9a0fcc17f193e30246028e7319f638e40c08e050a2e055c0aa81cb037e090c15381ff1e3d075e0eb81cd02aa184426e84df048602e40fc801702ee06bc13282a683af09240eb508f8a42055a83ec453083941d626e8fb8a0cf0adc7a150638a2e0552830c3dd05e5075e0eb81509eef143c6bf8f7705e5417e846817902ae1bf40aa50558a46055a829c52302a9412e0e6815480ef0b7403b9032a09300ec16d80d9136a415a823cfc702811c467c68710a08713341de50419ce6)) (q (ReplayFast.packedGroup 6 0x360c53c8dcf16fa15940bf81930fe22cda841c1990ac9265e5b28aa902662c7401a828f0542076c27988c716e2159c28889970b420db45b0832f02662c741a9835116b22d7428790830e9e361a841c135166e14e46c1903315f92dc608081032105231e2b388c702fe14445b885649aef2b0c1d38b7496e30a8414b853b0a8214fc5ba820b16ba205c4dc498b809e0cfc36786cd1f02360c836853516f2176c5be48c793162d645b28a79067e00a4554845b08d22b7402283ed07ba00043678f811aee066404a88c693730e9c561498b8ace010c58e8a7915ba262c53c802916ca26e44cb85410a7e14f459b8b5d16fa0ffc26a49b986a62d824cbc5110ac5262e231846902fe060459b86b30a8242345be8afd04a2012c5b2841d0806422c809875d1b9e2d741a7898a8acf0a8414781e10ace2dc4554910f16b229e45b28997065e0ce41a19148932f29e456e8b6500862c740db802908c611a4779817f030e06048a58b6b166e1acc2a08b7d083a2bf484684031372039c13989969de73bcc09f514b94f2010c58e845b08d20bfc1f78951030e06045b58b370a82408a887caa916e2159c0148507221e29e456e8b65067e06443ab86d5012601b40258afca29345245b5510f88b611b4175839b15522dc41b9828f0542078456e82eb08b611a48878b64a2933f045ae5145809601aa887c3ed07ba26ca53fca7f008629d241cc49b221d20de025908a902f040c07f80cc8acf0a3c15081e108da040422d810301fe2dc45548839163a06dc41b839907360b8c013813509da205c59b856702fe451409f8b5d0e1a14e402c8f0702c6079c066914781762b0a2b3c135166e13b427288250306159c5b54837963a06dc0808103106e0dcc5b08b5905c6009c09a84e5166e0c341a98a79033a0604412483995522dc414782a103c211b4080845b020604cc7e8802707362d641b988390126202a41bc101020620dc41c8026a28b3ee48a1c34f03391eb624782b90f5909962a6805f04c945061268152a27f05ac0b68f9ca27b0264086513b85d20b9420d51398a3614641f551378cbe44d62bb846ea267126432a84790d6d44c61e283eca25f0b8c1738392a25b11d4873512b8bfe180c27c512989323b84893c32d09753c660d080b71e31449624a8499147d448e27484dd0c1944861ae83570a7e3e7278cc2c90b723c6288fc47922153b861628ee0a23b11e4885911b9ef612ea88cc497222f11e488591159ef612f2889c4bf01a21e9637187a486ab0c741aa511188ca117c20e510f8236443638084baa2170ac4049810c9bff0b5c3554dc7920e0592624cc491bfe06146e34211895e1a6a106c211052a0832884c3c30f19441e3de85d0a20b0b5434e5103816a04720bbc54b02ed44061e680dea1ff115420e417580b605d287ec2cb094e1a2287dc5571ce143e628e81548e6307c439883aea1ef120433247498caa187411287490d0d06ee3a18723037543ce87981f0a1eb14740a950f38e121cba878c285047d43be309864ea1db11cc21884b69dc3126477050eb88620f92874c1a103793d8e2fc8f62a1cf0d841bc50e58b62128c3f750e389561a7a85cc49f217142ee25190baa1c31fb47d350df855e17e4331509d8fde173c224909d0f79431624582bb09561a841688f830d361a742c890c4a1bb129416590baa1b7117c1cc50d98a360c3a3bec7450fd51b26364877ca1af129c77650d588ca0e623a5c74b06e9434e1b08374a1a3155c3274f63855e3d8c331411d858612840788621023a096c867c73f0e09433628f830ca197151c0bb50c980b6083a863c7a90eb53d2630e86871e92192a862c543141d430e7808688a1830f2406f50bf8302385285ec6ff0ef942ee2d88688a173186c34345d38aae174a85bc7bf0ba142d61e2841aa167057412c50af86c20eba855c5570c95327e2d987ee83930724153823509c2327a3f7c7ef0d1142763b38378a12310ac25f4f0585963c14343505f8a920c92828c7730751413e2dc86889ec73d8c12050418d121dcc1d75035878a0faa7d9c47d0be2198a7d3c5f11a193dce3268f498d861fd277ac6230d0d3bb61628ee18c3a1a1a757c76b075d3a6e155847b0132043e073810e8e631cc43bb474b8e961faa739c52102a538e61b5846e9c0b1da41bc4ced8a32182464fc4ef0b39301e0b482088e2f1b141d547118dc21c1a369c2cd0da6084a26ac04d067214e40388d9f06350ca628987e2831714e40b1408f811e1354388408f9ce6023c70281950e21023e7768717031602b404785a9193e301c01783291d5e013c19d8ced00b638e40388503005e1b3c3668fc71e0e00240a08fcd0556068474d4ced993e3bb41948eaf067600bc38b8ef51dc233b277ac18b2082023a194c13b0e22062c047805d065233b403e9035033a08140634329811e15140c5805d0652327c01787171dc33b84779c713204a000600080709dc33bb464f802f0e2e00240d8808f031639cc765c20104393a6e296804d1f9a059411282c11b730a1c39581f09acf12ac34d4d3f80ba1d42678c03120b640f23bdc02d21323dcc3bd4c098c92413a602c3e11e911e4e02d8cf08e2f05fc388c18b1f66023a0e8c4e920a10646016833f20c1062e64f8d67005a062c71c8d3f0092064477681851ce63b841a1839d0d9e1b347e38f071f9a) (ReplayFast.packedGroup 6 0x340ab824d08d214fc831845b07de2e0c2b586ab0d4a2c9c0da84cd06ad064601f915681d7064407541bb8a2205fc2b2415385420a5c0bd90c90d6503ae59b8b1d030229e204bcbc5012e03ac0c881bb163603ac0c881bb16820a5c231811302a616a434f821a8377044c0a985a9032205fc0dd421b899a1aaa0ddc1cf11c6003415082971ed2086a0a9c17f1fca0644075851102fe2cbc5ef8c1311c6073c0668aed0052054c5cb9141046e0cfc6078f0f0bae191435d419182fe14440fa41138a2205fc84a40eb8a2205fc0fa851114e629c406c8a8914ee01540bf9095152e14dc12b840301f61bc438e909702cd033602188e2812f2f140bf87610276147447181cf228200a40218153046e025c0668a7f151a2a245388501067a41843a98f8d20ae29ca066c0eb019a2c240c28af881d72f640c28b44819b03345748bf51722142c08940cd830a426456d8b4f01d62cea04bcbc50ec214740bf81cf02a608dc8a088e300860fc4014800d007e04ec231829708d203343598d090d3e10743728191012e2b345658abf15a62b1484c80eb81d641b20c8cb0916022b5c5838b131622191c280819107ba175c7c840978092025c5ec8b8d15662f8c84c80cf20ba2b9a04bc09708062fe45cf8af30a02044e0c880eb9f1e415a04bc0ff012e04bc098883b104222a415881130caa06ea04bc0eb15e6025c55d40eb80920fc407f88a115d22bc45708aa1213214a4323906d07b640ac16d80790eae250c07586bc9143025c55b8ab9155a4264323906d0bae1aea04bc049019e01e48248b9117364264604809700d91b962318469083a00a453f8a8914e229b45398a6f152e0b6c82b83dd01b201e402884030dca228435747618ec22a6c4da8a848ec329d45a3876115b2017c5d6805b22ba0e9c8ad8ac695b305fc53a8b470ec22cb40178bd90096118c23486b317f2107456c8b210d9a01b4197833906562eb2590cd831b9e3e645d64ad994ea2d1c3b0914d22ba033c55b8bc103aa0e2c0534761830e29d40bf8761001a34245638ad917e22c8a56cc3a7229a2b023b0c04b030e2cac53a8b2115b200b41718343026a11b4080846308b611a40819151004e2c9402d852b22ba40cc3b086d500da033c5a68aa69643061c5958a7516422b640c3817f08da118c22d84690e9a0f743a9878916aa2cc4359817b00be016c0fe8b2522ba0e9c5634b558686191c21d840315ed2d360819158965f2d340c08b2e9683000c0c08b4096372ccc0c08b5494eb2c6c53a8a8c8d771aec80e515d959a061c560515b8a8e07f48424b479612061c57b4b1b96362d1c0c08b2c963706140c38b1a94eb29dc0c18a74a29b040c07f914ca2b3075405051578a3a07640aa515587163f8287cc101020613c427980269817150c2e148e3839e43e2193c521064d0e96286823d07492336466809911c52f165e289b518153c6e78d8d7ea2a70a8414781030146029c01f81dc8437084c10d51518202040c09a805f004d1c3e287803d0e1e35fa8a7c201019145360fd80c2819b07ec066514b894e046a80fc185203d033608180ff00b603328a4c1830005451e24282b50cc9428e5b5833b16b942661a083431719420e02f90a297e3118c234805f0a9a3e74359841c958f2cbc0c38bf0955f2b1c55780cf1509420607f8126a0b32cdc0c28b6a917f451c45f4fdda0f6283a4dac0ff1fb903a64da80e89fb3100426a4fd1805a2a8203bc08b155201dc56180cf14f101de023805d00b629e45ae8b3715fa00ac096853916ca0ce4044807701b22b727d2c5712101205e1508297102d3c3e5cb8aed180a45046074acf8b622b3a40bc20b102d2d4e7d2859e95cf30148368ae6918f00bc0158aa6904b005427c47fd809e3c3c6e7463f8d9e01aa039c51b070a01ca000c02b0001159e2b385470a862d4a2b3cc130a962d32094c04f063502962b88f7c811718fc4638b6b0ace2d94052909915fa04040818a7915ba012c06c808b004e0b8c1728b5d06b21004447408b955229e40158b6b05420a3c0998129026a076c58e8b37033a060c1ce88250ffa022a31fcaa9118e2dac2b38b65014a426457e82a102020a3c23181032276009c0998129026a076c58e8b37006a060c02a8a79033a2b7400088250ffa0364045c6cf01161ad2052cb65118e2dac554856708c611a40528b370c7e2df457e841d1fa20cbc19b832b16b93f46201864720b229e484181010206061c58e8fd116b22b740c88f711fb141668419149221d18fe84180290a9629e41a1863f16b2416457e40a5814a2bf284cc32f067a2de65ac8b61132f146c4cb40a5814a0d0c53c40a5a13214b48418aa905420a3c22d8469014a2df48a4855d0c922de45c185190bb619a48188609049a0fb40ed83050b45452601487b3204a000453c40a58c8e029284cc18514f118fe359817f031a000458e86cf1f023f1c81e82f302822de41e982370a3218fa82cc04b0686420c014801308c60a5c0218b1d15ba061c06c90990d9e40943e58fc70f66050411e8b79221e2df42ed826920b21f0431c85710d39443e29486470ab9420e280850316b2010c58e4ff98202040c27a8ff8932f0e1418648c79552040c08088c7132e009c1718b59006e0b945ae84f109ea2dc42b3851105420a3c5b283312106076c58e85a10a1e0db46c3874f1e0e)))) (q (q (q (ReplayFast.packedGroup 6 0x882566cacd0d5a2b74570859904ee2b9e4e98a4112de087c2ab8e711fca159484a854100c638740ae8a0495c32b7413b821f15b12b768408a4110de21cc32d82d50dfa3ca45028223045a2b742c9859909f216f488280ab095e24e48818a3895bb289c1dd8e6703aa025466f4adb84ee25ba566c6ad14822b3413b89d312de087c09382730db228140bd815d1c392b3684082b70cb60b540d28f29159a090c10a81e312de021c2ab86bb0df61b843df80d10ba202d42d480ab12712b661dd8e6695af0bdc1c941af810206ba569c0b5094a046a566c2b717062b2e0ee8ac784860a9a562c4b305ae1a7a561c5bd09f12b0631584f8957f0f1c1f54abb83521c5255ccd0d0bd20fc255bc5bb0e292ad601f904a956703c4556c4a102312aa62328392954f161487b4aa5834a3bf20f6c5a903d92a8617b83f08f2f1e5c2428f5522152a7e14d81e2952f077c0f181a5043d1dde3718776951b0b2464f4a89858a3d22297c6550a5d22fe24888be82530ccc0944035806a3bca53fc47321d51dee19e877a80eb0cf403a4a778592413a0b7c4ff02dd054e286815294e7128c78c4a71805a4512537c4a71e090e761a1839c94db00f47bb4657807641822ecc6570bb122be10a88ae93730ac4450483b858a20ea35dc2b50d7503b629080ec831701640c549b588fa437a4cbc33f20d9262e01d8c048f8b15043e241598a3a05624a1c2e522a123a602190528657017c19548c7808635c245fc659070a0dec4748f82865b43741968ef8915f0b542de816d1ec122a687881b89143120c89e483b893e3bd2413c4ab05a21a6a410c47f2215159e2418566902f1ab405547fd892a1fc623c84ba8f732ad4559846e8e232bec08c40e982361c44069403380f200cc074476189761bae19686868dcb0b3460346d989660b5c34d447b86c211ec22846bb890a043234ac8f10d76286c16b82d501921b6449889cb19ee1c1c36284a501660b442da83b10dca1a54189841f13fa24c450c80f11a0e0ffc68046e58b6a350236cc2d513961a4c2668ff48daf025450a46bb85ae3f6a357c59b0cf9159e04a810c871b3fbc5eb41d985ae3c5a0acc03f03b2056212fc37f071a11ba094c0310a0214ac03887df0d9e1b347c08d8305e6109c094425d84be09fc12e411f823e0b540644529894a3ed408b44d7805e140c3ef4463809a3f321d3c03d0a1e0bca1c5cc291a3a0614688421b9a1634440c08c28837715c40b9c5450b7d05c628c903e82df14a4321855c82a708f40a04113801a3ee2076c195228102e625a86a8814b0bdc1ae409b870a1672037c06f14f1022e5d38b8906622ef203bc01d1f6d01be5b08bc5014a02e45ae80ed01361444036811316b245545b2803116ba013c2318469011601dc03787fd0d9a262c5be8f071b0614f43f88565166e05bc20d863c82270d4c4cb40ed865e0cd45bc40a5814a2d7405cc09b178a02e45b040a5801a022c0098015178a026c28880ed014a2dd440b89b881db15040c98fde814b15c429d84f9017a15c40098015051e116c2df8fdd014902f62ce809f0b3d02e629f851106a2158a04dcbc5013602e419784d7043502e65b5809b01720034020806d16b22b7405e8ac300921dec5b240bd81fe3f4a05cc09b017a02e45e240bd9fc2026a05cc38b16c102a60d880a88137022c04d805b166e044c0b9806d16ba2bf47ec8b648137044c04d8b5c814b118c14b829d08d2179c334869a813702f4045804700ee01b45b5833b02e202e4015806f0d9e1b347c086d71b062b0c0458bc50a3a006c006801d00ee0a742348079074e029458785710a8e3df42e185bf02d6055c0aa81b101360db42ce8b1522561a342f340a58a56011c18d83f702b62f1428e801b003a0a3c22d87b92066159c052815317be2e345f38571070a03b20a9cbc9179e09a43758bd4814b056c2b38bc50a3a003400e829d08d214046c3836d031a055c12681530bce0294609415380360074147845b02a637ac2b88a0f0b3902e6295833b00da2a7c55280b90d9a360c8198ab282e305c40b9c02b155105c6561833b00ee01b414b82a104122f141d38b750ae2302c5be87fd16c905462808d8681db3f742ce40bd8226022c150829721462d740a881e7041205cc0b58b6b05ba01dc045804700da231c03786cd0db2360c295831b02e22b045538af700f202f407680f1104e1aba0b8c0770116011c036806f0d9a360c295831b05ba1b64367812b15862aa457e80790d6a03b405e4151811605440ce8171022606ec8428bc4837735dc5ae415180ee01b407f88bf115d044e5b0808b00be054414b805d05420824006806d178a044c35d81bb166d1aee1a6899683772dd4463808b008e01dc0dd871d204a01bc10dcb6b06822d620ddc53302c607a45614151852e022c02e82a100be0824023806d178a2d84089809716ea2d6459b8ac316d62aa41a08150812f0d3404b41138ae215142e140b980de02e47e840eb9f36199204bc385165101b65e2817f012e03ac53c905902260644045805f01d629e482c817f02260644045805b0a3a00340aa81b102ae0934023801d00ee0a3c22d829d08d2428c5ae8ac315ba2aa403c83a7005a2dd403685710a8e3df436785e720f61b5c33d90290135044e5b58187163903ae08981bb052e118c29d869f01d605fc28881910116) (ReplayFast.packedGroup 6 0x26a45398a44961306845844667890216143334d1b8ff21a2a65ecd1f036e342a64fc72703792c6e58d86fa97eb0b245fa4411893a3e4c3bf83af089a1042609c48d07252c962a48638961316d45904ae18c420f0c21380f10821271e4e38070835f06bc1534ad588ce11641f647c589663cda342c53b0d0902f613b80bc8e2318841e185c189421c42238c1a5042a077222dc2c90b664272122c6fb0dc2075605b80d082eb05d46e990bf18c505d656a8185030e370205ec17512de02f4520845b0aae09142cd81cf03aa289c5208557012a0eec66b8c2500061f140c08cbc848b29040d280bd0cb20adc09380ff05a63ca4570824503c62c9c33c867f010e289c355845308e2123c0ec8a31015a080406881f70dba1b7c30986f70d861c8432583df0c9d116e093896f148209cc0d288730cb203fc1698f2908b6091412185970b22166c59583bb181e317c72d8fed0006398c3558181212a17043228e3c82eb087c0ba4673894641020bac0bd12de274c520886f10e609cc502815d0aae2c9458485910b2e25bc4e98a410aae28140ae82b7024e19cc0ba8e131c32385432290951c3519ce4b7857d00da274c502815d10de19a43398afd148a16cc73c90cb1c392c9613982b70d5e2c9c3558245024e05f416b80ff1c2a2e0c6094b09817a25bc4e98273140a057415b8b090cfe123c51881751c26353c1ef8e18961325bc4e98273140a057415b8605049a28c40ef8fe7008205d47098d4f07ba383257ec6590db202ac2598543193d116e32c82b71596077422d824d0cfd2bee6368e1d030237720e3c2b70486071a56acc430306313a566c311036a01040ed4a8989d613c42df45c1834a150458982b70fc63f940a681dc8a8f151c2e04721812a042205ec0bd0e420b4c0934a6f856a159a390c0bd0e420b5c0934939856a3c9a390c277017a1c841678a0513a60afc4b7815d1a362912390c27305b106260ae80b71a2102f6521823715f609cc5228a05058a02f40bd8ad5148502f6521823715f605ec10a896f017a07ec0fe815b056e2914537893904e60b2c2538a051482435c30e85570fea2a24390873f0bd20624584813b049d29be0bd9081017a07ec53786fd08c2048a537ca45140a0b142d88e3a817b049c0bd81a514de3d8452180ff15fa2b34439886f1ec206941048a450b7e2b542a180bd058a2cc4502822b04dd29be521823714de2bee3408b2494df2bec49c817b042a25bc0d28a4504e629bc10985a91c0e43f2537ca45127202b45378a050c3a290257dc17b15f6205c6ddc20103b12bee0bd8a450d5236ec2d48e3b058a2bea71dc17b042a25bc85d8e078fee1efc79e8a409b7703fc10a896f0b6238ec60b8ae10dfa36ec7038a0504ae060c7a84ad5a1762b543f94ef38596129c80790fc94df29bc5224b91816a034a57ec65f0ae22b2a05ec4e709ba0adc05e4adb858a42ea56ac2b5172105ee56a827702f52b564e98ad515b61ab457e8e1c9a0f09cc6838a048e5b021c3964b9b856a12145cd4d0782ba313a0e3c1c7054d31163f185650d0b14f434f417b84e605d64e9817b02ea28145208c45147218843428939016603c4683468593a62814160815b02fa1a145224c599de6316256ac277043d2af656a8a9b019e2af23c9c79303b11a662b287e30a7a1a6278bc53d0c713c5615a8f270dfe438273ac2c921711a162dc86849a3739d478a8bf48e5b1b1c35d46858d0a1fdc3968e74817b052c0ee80bd03b533166628c61019e346a781c65d09f12bce2d98af31e0643f26b8c2d51ae13c3e1ef86629e0b0b4c7944e758b7239d277acf0117e931160bb8c45083d3bce6268183193539d605b81f28f931f242fd4e258c661a7a343c4a30d0d35de2de81f69ae316f42dd8b2a9a032b4c05a8b7c993f3cdc5074c13a2560ca429e8ac4981f0b542de820b1813152c5624c07842a2b62602c605154105f616b84b302f92fe614a81e297eb128c8274bf19f5e107a5f1c31f083d2eb622a846507352e9e11590c0973f04e45964b9b8cca2e5e7aa86ba97233c2c37b84850d761994043857d20cd2e3622990da9707197c0d482a695e7129c5794b7d9e721c1a5bcc31507552d5639d872902ba2d525bac0871fa92dae163811a96cb04041158f2896c3121415a8b6102152cc60608b3096c33d5468647278e4e1bea5aec0ad03b12d56859828503d52d3e0a58fe2969b0bdc8984b47818e07625a2c5e90c992b5e2468ad6968323a41f8417d82fa016c0ec4b3b9e1233da59bc29b051a0a845874b31817e009a597c22d0bcd2cb6115802696570adc7948f45045a13e2592c9ed159a2912591c48d05ee2aa41f54b2199ee0b1c8794b1b8ed2439a2c5c2b30902162c33287eb0d8e2282560c63115812c4e1058b07041d178632d81f708de15242f084150c792c46020835c961f3d1480b82a69613088c14d825902b6084a01fc03f20c51ace02d86b2960f016c8464b01a06e28e257ec15d15f709cc5024af985aa3e8a57bc22d054d2bce059811a822b03c408a4af189c2137431e4a9f953e093a576c2a71e8a06a427c4acb856e2b2a574c49d075d2b9e71291491d892b8615b824321352b760208310959b2b344d4858715ba1ab4570821d04ee29044b78ae70a2243ea570c2d504ee29044b7822121f614447f290950d312b763568e7504ee)) (q (ReplayFast.packedGroup 6 0x5240998215048a2b620adc2d3042a06943a0816d04a63d820acc0ff01f20b4c05781a5039219641538215017a1aac35780fd0b22165c0ac82810dbe03fc1698659054e3f8c1dd815b0082000c6ae8e8f0cf63b5c1f0848f0cf10a06169821502d23d8412ac7770b7d072635380f905a603fc0578215034a0954391828108e20aac23880bd042a21cc07f82d30d4e09540d281c90f42027c2c98b31037a091427c8f610eef14ec0ce4281815e03e410a86a701fe0b4c12a872310e605241408fab0e4b3d64210812309621c94502474185a603fc7038f03054d0a06057814701f2085435380ff05a609543918873034a0a045988f6101ae06f47a9825301ba108e07c82d3015e08547b080c10d4e28140908423083a3d9a392ca671cf9108e090842314ce35a46df8e3d1d66329c774802d1fb11c8e169821502d23d847ab8445028e027c3a38470888b0b4c10a81691ec22a240d286e5018202fc222802701ae094a36fcfab1c360822222c2d3042a06940b486e5045e11147b04679847a27da222ca8916610aae7b98faa8503030405f82d301fe06940a481470146009c0de824484ab2e147a241c985a603fc7f183bb0022051c5eb81c908e1094e16980ff1c0e0a9c2df8b570a86151460f8bbb0fb22c62122c1a502da081427c85930e2906f632e8233054d06e627a8025046906ce1af846e82b7177c178901700223f8a07ec4710cf23e0c0a485df20f503e609386ab02b5001607e800501f1056e4e98a45015e06cc05e89ed055a425c15d86af02b506ce4e98a45017a27b45208a43055a3cec0c587e10fd628c478086c71cea159c51c8a27078a12341f783ed1ffa40320d1c6f720a5056e513815b0acd062e8298f551369056e77a86f4820f02f44f68a27055a0254122856681ab039c7b740b18a5a0592057c9a912de049c15582d304ea024c15881e7017a27b44368871140a06cc52080b101aa0a04129825502b6442c0838443087e110407080e5034602b402980af1a061ad40c58a390e32104c0b187830a5a16b485b41a3812603443bb81bc82b7024c56d40d585a602c405e89ed044a21c443680930562079c56d910b020e110c21f844501c203940ad86db0f76034406a8053015e1ad438c816308c616b42e8415b82b60ac40f38f930e86067c0d1818b075222841d540b1817a27b4438886d01260ac43a0828115b6041c07080e50dbe1b6c39187d301a203540dc80ad016202bc11e8d030d6a28e4367862100e2155432546df81262b6c885843f08860ac408380bd13da3e4c5ae81bd81260ac406883af0dba1b7c2d487250d862b140dc81bd0c2608f42e5864a8e8302f44f684b3044a024c56d882114622c04454874096030964309862116012b6e37d88a98dc2412a0d9c6ab0365228605690c8836725bc0d980930562289c85188a08367049c70a849104ea06cc05585a9012607640568efe8367385452081b314891d2619783bc8367024c15880bd13da28147d182c515b6128c2be87f30e9219dc3928735036617a44544f19851a3c62864c5a9042542fe2ed8638a167120c87350a38906162458d42ab8556049a712c2d11c4917d60498d008bdb17b42fa84daa13b039c2fb8240a13714fc27c42ab855626a26f7c5b5075d0aae05e89ed13a60aac0ec80ad1bde0b0484d896e9bdf06840498def0dba03426f7c0930dee37bc222910aa133003406342ab817a27b44e990970342024c155910b087e11146f787f321310aae84b81a105561bd44b78a450caa1d0c112909b84ea2812167c2cf1a05426653b8a44a12f0b245224727a1d21c9c450507b891e18326f7c2b10dee1c941438107047206e20c5c0591bde062a839c4b1206d41b61e483c7046907e610181f8a0cf038407286bc96a714645a9506385962b4a830c22f2181184605a80d083e704f466586111bb907be0f9828103dd417628a83f0a0ab3cbc6865053855a11fc073810aa09f021c825cb5d01a13d8e24280e71ec52a9e5378f55154d2ace1618ab29b7736ec055504980864152820c0f10942096c8678118a07f144c3044f6f9ede09025a3c01f00322d1a814c0210026028a533c61d0c46299a7d1ca051f4629127e8c09313513dce10485711c3705b42df4ac38b762b0a0bdc61d1ee502f613b8873017a26a40bd812705a6386c15c865901fe3d144b78273140a29042ab8fd1148a076405680bf01821f7423f84831462289c3028ba70f46009a80ecd2b19aa033c64150178412083c5448f7ca01f129c16581189fcf0ae4302848f0cfd3f76165914a9dff3bfc0684fd18c3a3d427e7c3051f413f36246839b08ca0fca7dbc4e90ac93e8e16290e49f370c741ad4f9989de139c31e4eff8db61f747c98efe9f230f147c6c2f71f413dde2a5863c9e9304dc09a820a9e7312bc34f4f19841e082c02d8fd29c7714742cf4e1b817a38564d487971485381e32f90729a0f0f1424682f707d5301605a8b7d15ef0b0c5694a738cba2bda10bc48d1f9d07e604081f883d7317c68c80cf198505ee05e817b024e09dc13989d3135228144b7821703420b040ae8a7302fa076468380ad00d207ac50d872b0dee3012539c0bd14e5301605e89a9104226e45188c05144d353e248867d0b1e2bf268fc5eb0d6115b62ed856d0c0d226e1e6846e83db056c0f648999132226c0134a7393a6) (ReplayFast.packedGroup 6 0x2bec6368679030a39c2357c00f21311a66007800d018919e628b8698888b00240bf8061088a087a2d7c0770046030a222cdbb024d0aae19385211049098e5988c0a84c339cc87a867683e703fc32d8f451a9d06f62f18234821f0b0c82040d7894602dc06b40f5855a11fc0874061948a02f44f6812721020aac0f980bd037a069416984450cb202bc15d82a704f2079c088800904a20eec6d7826304c235746468ed91c520364030853701ea40540b344458012290c52085b11e763c3479e443d830a38720dec2ab043e06f2211d0b70df50f3e8368f8c85db060c64241f3817a27b415580bd001208844d48fd103e50aae0bf8008837b17142d88e7883730f3406f829f08dd04862a48d8881fb184c32640d78b7242ba004c00912dd02be15d86ae8013049c00480af01ae03f413a80bd0cb60b5407f81bd034a08544f688731486290415682bb02420a9c11181b90556289c24185670df61be43b4873721ce15f4238813b047e17a42fb867f091e28c2155c2bb164e1e842ef8ac2837303fc0d2865b05aa0a9c10a8ac515f23d842f180bf037208d400880a3031a076a07ec0fd050f198435640fd824e02f405780d700120a1c07e41bd9e8a0aec455414985760a9a07ec6d901fe085416a81a50cb621cc4378a4305760a9c0a481bd01f90a1e05780d7001202ac05e89ed02b6289c10a85a9031628c40c58485055a362c7338583077a0cbc17b8c6d1c9639ac17680310eae10f436a8f3b00022e5a004c00912dd094e2f48de908ca0722120c083039100260938241015e0024122c2bb0d59090605e89ed001202bc06b84b305121a6c30982bb055206c44e98a4304ea09120e4c48d073607241cc41078a3e1832004c009020d05f628e859c820f041c4e94009824e02f44f682ad0012035c0578275140a08941e78b270bd207145188b5d02f9071615682aa82fb290405e89d3164e281416089ed044a12cc16b80ff10de21cc32d817d158a16a40ec8241054e2e0c0cf8cf51b721a145b68b7f0c8e2d9a0becb270bfa02f435789d313da2814112817d09660b5c07f886f10e6196c1438a390c7a1a140ec8241054e2c9c2f4859b01fe067409d81c5047e094c399835f1f2616d457443cf93a602dc3568275015616a4521865313a6281416080bd13da089416b80ff055a196c6dc819f054e29042f98d25048239ea004c009024d0aae06a9052850f2c9c2cd868d0c5e2aec67a42818042006c061425b8b5e15442e84009817a00244f642598c42109c326425581060daa129c49108de0f9c7ba41bd8b22165c560416d85ae196c07f8f45037a3e0a004c0d703b202b412980af055a05b42b38a27164e414c51880d705ae196c07f80bd096609d44e98a05044a076412082a7033e0b040048ac5206e16a451c81f10e560a1c24e844f0e610906178815f803e0064063400981ae02bc13a8253055a2814112816d20a628c42b38a27164e076452085e90b36184c00487330fa608fc325813b0a9e155412a8a1a8013094c06b80af055a05b42b38a27148209d459385e90b36414c51889d3140a0894160887110da12cc39d8b0102be090407080e50336065412c87d50fb61cd4370823f01a206c4043808903c61ae40cf87130e8604fc0048bec848317a48298a31140a089415682410e6a1f540ca825882db035c5ae86fb0dc2096c0b68a2684b7094c06b80af13a609d450282ad044a1be436187370df61b8437a87290582166c59385e9048208fc073813b1462096456285a903e2067c82781e284b32904309864b0a9e155450d81d904ab0bdc1ac805d0ff5094e0938253017a27b2129ca4304ea1ab415680d7015e06c436c861313a6091612286bb1e4e022404880e1140a0b0411282ad10da21c452085f31e761f843f3873b0e6e1b0c12c825b047e192c02a87d70011091637f87ed1e7629020e4c2f7077906e63d08244829306e40d28c0f01561b642dd85e309f208d43d08149003e004405181da837b164457e416d812a03420b4c633206d056e15a8aa681af035c52241478bca0f3411a40d781ae25ba090c2bb010e02547a1859b144d035e06b812681f308540b482cd1ec1035e05780d7057603e41698215034a1aa40a3815b029206347b0820910e63d6413a8a0508420484129415b81f202bc10a80d705760b4c0e481bd03be056c7b0857104a9056e05780f9042a035c15d81c9037a077c0a386a905220a2c07f80bd02da05a40c98a050242056c129863b050244ec0228b3084a702f41298e7c8503146c31d863909de0f2c12f859c84a7299c30e903714d627ec0c58a60839308540a386a905a606947d586e51eae2a2439241bd815e035c07c8215028e0aec35482d3018209d450281bd1ec23d5c5448f590842067429d81c9083e33ec7148daf04ae3b620e4ca671f3a382c71e8d691dd236fc6538eb300723f620dec0f9015e035c14582bb0d5209d45028215028e02f40c9815b037a027c56c41bd90e62cc20adc16d01be43041e783cd0b4e18e489f8a671c163ba47788ca71dee3acc32484d682b339c42e58e78828f0b4c27684f30b7e3d2206bc0af01f208540ac8f430d56035c2cd8c0681af02bc07c81a5042a05647a182d3055602bc07c82150d5606940ac81db028e04cc222887302920b4c07f8b3101ae06f40ad80dd03923d8421084228393))) (q (q (ReplayFast.packedGroup 6 0x11125b4c1cd07352bbe32f865b0a8f07f42a34a8ba02e2a4252ecbef1c762dba52cc18516a1141628b850514b23c0c233845907d61184189861308322d6c5b48a5d16f5296628b850502de42545c045058a2e05bc71d85650a7a3c0c282846708b20fac23083130832300c5ca8bdd14ba023a282c46708b2145c78183eb151638ec0b787e30aca14f4577852503ea2f6c16e856f14b22e745c78b3d174214140968dcf0bae431a52cc6590cb629643528bea94b32f8432c865b07b616c452c858514c92f8632c865b202a3072577c09717322f846008c150a0e373c3ad8f810cae2bba405c8150b0a202a80bce3b14f92a663518a9c9517145c189816f08c211642338a81202e2a542b2853d07d62a2c20c8a9914bb0f6c32283ff14b9405e28b8f038cba196456a860697cb197c32c859c97b705bc23584591c763c0c1cd439382de11ac22c839503220e4a04bc097065e05bc2b5409797b6025c5478baf067241025edc09717b60cec8254bdba0f62a0a04dcb8b177e0cc45d440978136025a3e7c16f08d611640668f0d0731026e04d908717b62e4c0b7832f01b62ca4824824d17ee119c2f48de881372f6c1a1809a888b11145f2409b971e405c2a28be10a4605bc2e5809b019a2f7204bcbdb15020cbc54390170a8a2a4c0b788e90a46421c54782a30522025c3e7907903c12f6e5ed8341067a2a2a5edd08717b62a3a843c1330a2e426a6a3c51d16e52d9e32f865d05ca2d9a04dc65f0cb22dcc04d8b6282df06340b741958cba196c2a5863682df065459c816f032a29f2592c65d0cb62c9257fc6491a8d1f1e5ce8649171d1ece2808341210d05be867819502de0d0c5b4416f82fe0654867816f0a5a01345ad8501088a2dec851855d0c922da2222c65d0cb211120b7d0cf032a05fc32f846b0cba0a9423084590cb204cc17185230f661f1c0908b8102de2bfa3e3c7b30cba19645af87c715ff11145bd47c78f8e2da23d9cb630f6640943d7852d15fe00045554aff9b06148c8588b6916be40cc57f4445849a1112867c199032a2dba864c65d0cb618dc31c83f704a21d7a861c61b183d42de2668bbe8ebf1d7c77f509b8cbe1974172909aa0b7416c84350a789fa1f7a551c02b005a2a8a4edc5b113b5428e3d9902520d942661b98d869c77197c32c8e3aa12f197c32d8172a0f70cdc54550798cbe19642e58a911c77073c71d506d8682429a5edc33f17b5412e1a18baaa0832f6c19d8a8aa0572d0c02c8ba8a02f197c32e813305c6148c27c5015899a1a8a803c52b0a5a2cfa7fbc50109fe2e727e8c0db076606d27d8c51f1c0d3eae2c280ea9f47140419990068bf70f6c28585fa9eff14b42ae4d1b8e12346a7b9c5b30a5d1c9e0598726961302ec5844f6f8566161c0754d718cb635c2393c49b08ee1c9a3c1c2cd0f05050e01c850d02853d6615b8f291706170a7a9c41720bd3d266468ebf06723a9277acea51d7e0c4c77a4f2786ca0e620cbc1971e053c360e688e88877100421d4f03839a00fa77fc5391f613bd674783311d493a4629886b09d0300f40a14e798dee39d63cd8ef89ce710943fe4e2b877a3afa22bc46508ae0faa70dc4a92169385622e84ce8dd712643754e13891a0faa705c4890b92133a703c4871e2137d615b8145153d371689c859d0cbe41e26ddc5570ca136262d88d699df2353e2e78d458f7e1e7a692c53f06491c562c78714991f1654300867e98fb0b2c85c4c73896a3fda630c495085612ea629c2ad02152b862508ae08e43120c3904129809e04a226bc18709ad04561618114956f06b455b41538072054a150c2a100de15f414781e08e7b00e439e4c478c8a40aa268c2db09a103ae23b80ea980f0bfc5d380269603126458084ba97db0ac40864af985622be2217c42f111e1094445442f885210bc4514b7f98be0604708472581661c925b5c0b316d52db600b800d01412d9e2a684f88fa70e443e94b4f830e06047114985930a25d42128976930b10bc214898495b72b1c6398adb191d2cb615c867e8dd71bac25e4b01a1861e6256ec13315b92bf615b81dd169e078257cc2b513592bb61a08e8695d311e43ee4ac7958e3a4419a8ea695bb04dc0ee4adb866631f2563c33b06823a02553c3cd01bd2a2613580f694d714541874a698c3a188c51d4a67945a025447f4a5f94ce10ac2188a5e94cf29a42128a6293f70ae4895867e8ec312643b049f79ba2384c0c08c60915712441c948a18936351221aca19086a28ea436c9cd0ace235a061c00f001a030a41cc2b715d920961e5862908391f6674f8eb50676320a3ebc2d10d3d1f5628d83088fa7146c56e47a185260a2412747938936443408c478395821a7a3bbc249158d08a632d82291efd1d063a087770306061c6294777988e06146e247419bea323c0c08e2a8e77147c3034713856e053428981dd0536093a115c713147610c451740df8456037a39bcab311d51cce23b847514551cc67a28b2d054d156e2ad83488e5713a426e86068e4f12f4380811a8e471c8c519842f14391c9616388388e4710d42188a168e2710ac2128a328df31dd425f46df892a10320f9c2d703e519e604c85890e4d16be2478cf50cf507162fb81c488c716f431e439d88c6241c1ce44458a421822030c2810b5e13e2004c127001205fc222806101560b5c3c9817f1c3a) (ReplayFast.packedGroup 6 0x22521cdc4bd092614b444e428787361414143452d85ca0ba4848841b112d0e6e28287b1056a121417382e317462e942d28f37092612f43cd86f71e1614b435d9147010e15f41cd87c71f6620342b388948b4b14143d884850cc2138c27a82e31d2a16943e3848d0c0e229c74e83df1df23dec49c47c79026005417180230146227404a8cd08b4b0b8c28287b1090a16942228e748b4b0b8c74a843108a644ec2d245058f8e133426485048f8f0b8c7478b8b171216da3d8c66109c613d417188110c1e02f40c5860907e222921cac3b307291a8e24b84ba872b12241ca461582b62042307c811017a21222dbc4c709963cda2d2c8a30856229a222cf0b157110ee258841a885f1114448848505ca10ec25f84bd085e124c24a888b216a223a21dc44505c61e6c785843b1a1a17a41f8888b0aba0ef4743455d8dee3c2c49c83e11a19151e17182e91eb9111617182e90a8e22242448395099a11147d0888a888b12241ca85050a3a2fa45f584448a8f056c404452d85c60ba47858d0d0bd20fca217c3d308ee10ec217879b097a124c89d439585ce0b8c89783950afa149e0438b9a8a3b0f6c1ee8b608a0b0b8c5d18ba5088b131479b443b9e161bdc1718d0d127217a41ef83f111150e4e17282e3067239fa179c3e105e90aae734840b1b2d0a9626e84e70b410996067806a82fb0acc2c384770cc905be28c86691ffd05461f690cd07dd04a601e82f2817315243e0403f808600dc4a18264806f02e40b7803720921164233824d07de00fa05cc16f006e412412680b88243100458c40b9806e116432c865b08ce0fbc7e880b90d462faa05cc0370a46116423383ef1fa2036c1a981b5070e0e14094834d05c6048405c86590cb62a62090c6590cb619243518c1c81732a8c32f865d0172300c5da84fd0fbe06145a88f7d14c902e632d86590d522bd41ef8a32812f16c460b403f836a1f3c5b14037824200dc01f809702de02e45c38baf05b6141c28b89b115c62ed44c5874f0aca149429d853d0a822ecc5db8b3f0ade175c09686b0817302e4843812102532dbc5ff4121807e04840948b87212e2e62094c1210252054401f8a8282a3197c32d8173152504a6090803f02a22ecc018803f16be2bbc59f9007030a00fc04b89b1176a04a45d54151824202e484b8b6f182d04862e58037807e00dc5d88e3b16bd00de8438a5d0cbe196c0b980371c762e546008527152200c40908b95012e2f7409489b1180504a681e8f6b15fd048671d816f152200c404b865f0cba04cc0c28b4b0a9a3eec155825104d22c34601808f17ba100c6234037826600dc0908d4716cd048659c8185151500de5ad80370a020b9404b865f08d60a94230845902662ddc5b985270a3a15740908b81221e111201bc09702de1ec47c08b7303222aac01b815106da10ea05cc39302fa00fc5d49087178605bc05c8b4300be172c5e58d0916c502e601f8ba913622f345c58129210e2f0c32d85cb017104a68438bc30a5a04b428082db05ca025c32f846b0cba0a9423084590266048427c8bd315ca15142eb898b1df62f2a05ccf57179500fe05c8393025200fc5e1865f0cb62d8c2d28bc70b962f2c2a38b43030a2a1a01fc0b90726145c5f285170b6e02e4189809702de197c32e8133178e183c27c853d0a822f4c8158505156200fc0e68b628a0b141c282874f1b0614d45df460f81722f1c3078bcb0b6e145c1c9816f0cb61f1c55a8ab106e616c444f460f8cbe14ec32d85be8b4b197c32c851d039e16922dbc0b9171504a605c8b8b0c2a145c307812901720e4c0b78f0308b2196423385b68c2b183c09480b9072605bc22c865908ce185429085b787e62f341f085b68c2b02e45e1852b0c1e141c05c839305ba025c0b7865f0cba196432d81330f8e2ad455885cb06e614145e58981105e20b44c1874f1f0215fc27c87b10d62150c7d1861517a51f1e05c8b628c1f02e41c9817d8cbe19640be8bc68b6f26242c2897e8a0b00dc84c443b8cbe19640be412995ca02e632e86590c1e16dc29580b9171e025c7fb81290f8e15743d78d8320662c0a094cb8f08ce11641f585b701721414189809702de04a421d83db152916de2828b9301722e3c189809702de2b5457583dd08770d644ba40b98cba196430785b70a0a02e45c98a8f171e025c5fb83db132e1d4c3c4843b161516de28280b9171e025c4d88bf70c8a2fec2db8aea81732e3c189865d08c2196c23380b90c92191c4d88a95183206143f28b509363148478140b981722a040c28b3d16b62bbc71d8b990b962e5205cc65d0cb202e4307c521049a2b5430740b9971e26c471d86590cb62b7c03a80b9170926c65c7846708b20fac282831306b2025c4d88b4916f526c65c7846708b20fac282831306b2025c32d89b118062a441ed818514a62d2c57785b1180126c65c7846708b20fac282831306b22e744d88a59152926c604b846b08b219641ed8a510b0e16144d88b6914992e765c7850506260d64577846708b20fac532809716930f6c5274a658b9630422dbcb930a162e845a480590a7204b416e84590cb2196c23383e113160fcc3a78f071b062e7477f854307ee2fcc31d825102ce16e42db8a631a3e29925d0c65d0cb6152c1348638973b197432d86370c720fdc1348eff16912e3e5f58b6f8cb2196c80a44458c86)) (q (ReplayFast.packedGroup 6 0x1d3c6c18a9d006e2cd40c08dcf16ae2e8460f4025802a00745dd802517fe02c40bf85150ad2307c01b8b350cbe1974230846717d610641ff8121111a13e42a0829996ae04a60c08a9c816302c4090c01d17762fac19c8a9c816300945ff865b01620fdc0908b57032606544be90c312f104860128bff024200540128bff0532305c29d80b107ee00745dd8037166a197c32e86590cb620ac4bd897d204613e460e84fb0a2a2e9409487191bbe09443118641183d0a6632d82990b6225f214cc02502422ffa058c01d01620a62094c03d1f023f1c09485f902810a660128bff12ee04860cd8b84804b00745dd84610cb6119c5f58337004a305c0908c1f08320ffc2d88a56824300dc59a8121030e2a72090c01d17762fac19b865b17422d5c14c863b04a204843af4299803a02c623084670835009600e8bbb17d61974230865b08ce00945ab87e5003a2eec5f5833708c2119c60f841907fe191c52a4025866e00dc59a8503030601640128c1f221e411429a4025806e2cd40c183370a86432200ec037166a02c400e8bff0306009200ec0b115ea05fc00e8c1f006e2cd414884590cb20a7c233853f20463074127823d05322e941f983e113f2211c84d8511181a2fac2eb850d0c8a17ec3e686bf0b0e3a0214cc01515ea00dc59a8c1d047a0a7c148824f0cbe197422c84670a2a13e45f583ef07be211a058cbeb003a307c2308299053e119c0588ba516321074201832b16ae09bc12b8a0d067e2a72058c01d0162153429f8c1f17fe2d5c58c840304ae1ed457a40b1803a307c01b8b3508c2119c0588bff0a060b8c88787af1e0e2c6420e902f06562d5a171c0b117fe0d0c54e40b18cbe197428a80771f71007632e865b0a922c640588bff1742007431b8b5707ee015417182e504ea424a172c25117d600dc59a8ba50a1e134457a42e381622ffc5f585490eb2197c32e8077153a145419f8ba481632a7458c8beb006e2cd4017818700960d0c03886cd1e0e2e845928b5704a202c2012cfaf16ad007632e865b1e2d005600a8887100e0b9417480250cb200744398479093212f409387990f3603fc78086f7223e20d421d886b10762fd4427883f0dfa2114156881105c5212635587ac905f1aac057482d891e1ab2411c4ab0d2d207e168869c903b126453b481585923dca409c499097920462be8d88901b16c43d5480b98b206040c38e36901311e425e47cf991a060471445b9859216e405b86728f8f1b0433242e796fe000a09ec13d196d0b8e17382e30ace043442d80871ee913c66a784be802b007400a84f1024d19e615886788f8b11e477c47b987763afa3d8c7690f3d1d2e18a83a88e4f0aec7c144f181fe13c2335cf930b520eba2dbc0b715d114160c18d3c89e3196c3e244eb88fe17dc79a43e5a0a642f41f244e3834202ec59044c98d56002223dc2250c42043a1cdc48f07d90a1e8578f930de9008e3cd8f0b1369005643c801d10e60e6c43f848f10c610c4248885b002a0b8c01188070146025425f8ce7199a1e6c33586f719ca0f84390408b8dfe11ea00ec80701160a1c3d883b3099a007426484e31ed22af2271c6590a09132632c80151fc21412143c4eb0f72138c17282e309e1025e24584ab0d42133a045c09701160a1c40a4097812e1ee404584eb09c60b9417184c909e30d5c2b144c98cb6007426685051ed2215400a80230766028c55e40978116025c27884eb0b7e0a1c45685b1179616da04bc4f109d616fc27184cd012e16741d98727112603fc2d88c170a09025e26484c509e213ac2df80970a0a03fc5e2872701fe1d2a393c7270766224c3d3881c812f133427884eb0b7e1f1c1d9809711251f1e27884eb0b7e13343e388ad113e161460647c7899a025a3dcc2e305ca0d643d8c08b10a916de5e485b71da51d2e011801d018a0b9c174880b0e96207c44f80b5159d1d2e2c288ad10461d261b085b1059602d433947278766202237cc2ab1c9d1856254841a8c1f39446e681b719810096012887e8b4b12a426743339d0e0ccc75a43938df21faa045c32f01160e4a2aecac706720d0c19f8e828a8f12bc23744f586620cdc63a4393872613d2045c08b077914b619e8c7e8a0b0b9c174852c89eb320c17282e31d0e0cd474f409b8b0a023a012c02509ea022e28282e505c6026c2a3808b099a16941988bb88137141417282e3013613342ae83311775151e17282e705c60ba42db8ef50a5b1324262846e89eb13d42a3802507270e4c17282e30a59151e2a384f5004a0b9474f83351905151e17184f51d0d14b6638833118f50e4e19f83928a3b0b1c39344f58e920092217c4850e96451a012c39b004a0a1c452818b0c1d0e561ec878c850f10bc1ca8025050e13d42a3851d0a59151e26484cb1d7d13d627a85468b4b2ef42668be88abb42dc5f54547885e0e54012852d8a5a225227ac4f50cc200942718607002a008c217839501460a1c28e85470aba17c444e80951025157677384cd1d75151e17382e90f7233542618ce68a5b056c40640258a8e14b41cd848d004914b617182e907d90e6e2428ef90a5a0e6c14382e30f361bdc785855d0d7634348a380870bd215f47e688628a5b0a1c222879b0dee3c2c35d8373228d11162428ef8873712141cd828705c61e6c2ae8444804b009400e80150046185444c4445888a) (ReplayFast.packedGroup 6 0x4c09c80210e3e21cc110884303a6056c0c5844510ae217c3cd848d03923c2c232905482533f6c059ca9d02521ab409480b3153a1a92059c06109e613b427281350266196c16a80b3042a1594414850514ea1f92282ca9d10f6018410a882910ea1334272813509ee04cc3048843058f17cc573412990d604a40308a57040216a40928061153a13b427281350266200c43d8819016a3c946878d151066085441485650a0904a654e8061016608540948abb15622af416982c6957b04cc59984f309da139427b87e50c12210c43d88750be6382255dc061042a20a2558c0b300c2085427684e5026a04cc2b2880a825304d452a8b57025220a2163c97f100502ce54e883310061e5c43d4061953a018405986a9058e21aa297c5b308f214ba41ec77508890b1e0308883157220f416484771ee502ce0308125058d018641e8ab1024a2ac440184f309da139427b8061103202cc27984ed0b863fd42da84cd1a812ae654e887a9563049c54e84f309da170c40b4aab84ea087a551c2b5090a200c09b813310ae40a42b380950dfe2e6c3f6857d03c60adc421875510e9295e16a8a56953b006c4014a9985a6052234bc4910cfd05de86581770d2d0d2e2ac8069069520fe0a5883e952b08bc8804a93869a370a1d2c0d907492a3e29d890e951b0ecc6094a8b8a26144433b4a878096409c8874a83849a423a540c03120b529de19f8cf082d312bc0b44a6585822d52388c2c30e2113ae07384ea85e703fc782403b80760bca27ac33909e9169624385a48707121c81a42a38922323a0a1c23d02850a5614a82a280ff0e0c03f4a5d8b262aea52cc037163d295601b8b3494a70e2405347138a221c4a0e3c037038d1f1e24e8b788eef00dc3bb416d857605b2151c2a30f8d294625781f7035a224a43fc4af11261a6a437c2310bcd214659d87988edb1a8443f41498cb20522371c2d5054d116e27684e50ac90b1e52882c71079006e00d86590dc60aec22d90811e89116e3b686e3057604dc099845b05a6214443781e30afa220c41e897989322a32437c76d00361aac4bc4851803621ba3b6c6e30576219c22d46e3803621bc88c883288b7006c09343798f3e3be2140c2ad0acd006e52989790502337c529828112f2006c66542818126025441980af10ad006e529848b09e613b42728a5d0036158c1d9885706c2025424182811f0615f42d08379042a1db441e86e303a90a06241809505520aec2b388330df61624702401b90ea294c4bc848b00363e0c15d8833012633bc2c4885707662954428401b94ba21d4529897900360aec0578280858f0b1c40c401b89e613b4272801b0b4220cc1d98385012621447dc855519a633841988cce850315f427984e50b42215c10a8095107a116c43388190502296252ec87514a625e427684e50aca20a41108557015e215c04a8cea94b302cc6544a5789561a7252ac55519d5294e350812512fd116e241809508b5294641e880310322bcc4414a4d907a200c44880b316f9283e2f48e06941b43fc26749fb895240da4fcc3c307c927767bc8c6082a714342eb83df047a1f240a9486781fe219a388c0f10e21212e425880293b707a4708484b84ee212a433c65b05ae3d12425c27510ea20cc421884b044a071442f897d024e21bc88f84790dea1bdc37f8f010f361fb47708f3b110621ec25989db18c2219a4bec84b108621d427684e509ee0494243881908f6219c25483c51c0e42d481b83ed0c1218e44be809693b7123c2768135003604cc85a83c51f72450c1f649b59a22348c12b8cf8936332ec6118181196d260e6ec8e19030231a24c0c59b05762b7222dc45b110525fe40c87a7110525f6276801b1f9525ee1d984ce92f3004c01080a1015e40a24bbcd731ade378a4bad05310bd22b63558f8280c71ebc03148a78c0a3c42452c53f20fd202606986e10f3e2022451c4f518dd227e00b800d01452276078862105863c8a388c4270e21226624382f71f2a11941f64287850e159a44bc49d0e2b0c541d841ad835a1c5244ac5131f151c0683187011df11e963d280d2912718bc31484f89123126c5b5488f8126327c88f488d8afa3f9a445c145034a15f477e48899e163cbc33148878d420ae433d487f8956122c34d885b0d390f9623f80e707c921e60178181009a3c6c0b24873851e0704050486b8012203a431caf121291406280804d030a41b47f98f7e90b7150c7c185710bf5215602e8fbc84cb15c42a284f880930124015826488e711cc25d4033927200cc35d484f8952079231bc63d045218da3e9c0410fa60c443c1c51f0cfd01fe2b9807f06d5005600a8782908f00546034839802a20e2422c01513f520fe00a8b9e84c700541314731802a1cc22d7c0150b5d20d600a8ac2905700545984807802a35c23f2c01516551f3600a8b0e8f8f005459b47af802a2b023acc01522551bf600a90c48843005421046bf802a3f0a32bc01519e917ee00a8a0e89f3005427c4027802a009a2cfc2dd1d2113467dc84e706d50f8602580d915120f82230cfc5001a427a22cc47709321f1a1f0c02f20590ba62d38ffd07d90b9632f86590a221672171c5110b3d0a7e01b8b39163e060453e401d803a048632d86590d4902c62da85b113b900962da89da803b00745dd80b117d62bd401b8b35004a2e9428783310cae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x178c7bb40e981d228f2114c2ad021903a6074822888c728fc09287a7126d03a647b8125147624dc0ad8a25016a2a1c04380e90586280c23189eb1e76062c3f48a2f0dc222645c88a1900d209d44b6446381d20b0c23140e9816a2a1c04384a502b628943cb89a715a603a43818f0b1a1a451c7d38f3b0bd215f451789eb1bea22644b6806914311e465888fe28d731ae43c8451da232269a114c2290a390b7e44884bc845328e4356822909e6269a114ca39024e28ec11489eb05be3cea114ca3b034a11dc15b8229147e449425e87991e023bb4231c273140508a616980ff14e602ac36c822908c51ffe10a90488ee722443ff451d957223dc51c89d108ee14743b98937056a1ab436c80ab0b52362c2be8a51181602dc2bb8a4d150d294651d8a2f04562942448c79b0dee29ba365c49b0d96224255cc8f702b62892558c3b316450a0e15b8df5043e0782019c2830065271e14189c68bdb0a0c2f64aa38506419a005c28300151af614186bc8f230a0c3c847a985061ea226dc28309b51ac614186b08d730a0c35c46b585061ad254fc2ff07e12a762aa864e850f12941434a8792061aea540c4cd1d29295617583e28ee728fc40a89d081af035c3b98bf494a30e4c7d34a4d810e072231bca730c6d22161578faa8a3b14744e8483d894a20f2430c2bb0d5120f62da80bb19ee3eb485746e5834a03e437285a9015a42ba360c6c10ea90b867d98f7921d9068e0d1879a85bf20f43f542dd85fe4482141c283015a0b72141c2e103b20a0a16ec86105ba0b7c7cf486b8a9221aa170c2e11109283e1ef8d0c93bb02b47cf428f895e0a24147869d226e004a4bec4af078a123c32c86771f061804144828f002644d434e48778a3e0c22141c283024d0b86430847905c20b7c8998e7490e3123c14c867690d73e74434c05d03b12186141887090b3123c33d8677051616542c784ed00c6353427c485385a218ac34f484d87962cba40dc2250389201615d862f0e3e13942cb814d153d1e3e1e284b308391dc628c860c8dfb1a3437e476383b2210c02e808309ee031a250c2d71a050eae24b83aa85b711dc4ee875484bb057412e428390b20a0c434878f10a60b6c216887685b72014141886909421e3c42982dd05be02d41d587710ec60b6c43b4283941e2214092880510362134430847f05c20b7416f886b016a12941418716909b05a44be884c941f20143d3885893030d0c54347b584ae1ed24bfc365026925f6161886a92f71a142b149759e16283c68642db85b60b742aa834491271814593488380823c7243fc3251f7a1374006830c90fb15246e1487b86160c24006907490eb184c2064873852e0a3c354485f8772025a42dc2d50d511cb617f913087cb17dc1f2452785ee1cb42f48b2308ae15f42938cfc8f1f1e3c42cc12510351e3e402878f0766216425280b510e60a0c42d478f8f1e217c04b888490e70b7416f84a51f6a046a435c4a505ba0b7c05a8fb515a519ce2d8867290cf2db4890485f894e0b7416f90dd0b62414242dc2db05c20b7c241809506ef42a41bb478f8f1e21f242bc48912f51e3e252865305c20b7416f8805090a1e3a425c633083d1e3e05a87178e2e1e3a423c585228d10be2c2842e8b83188416180f10b81211616886a8908712c485a483584ae21e2419c50f067e2a0225cc3af088612e2415c4f7024516e640a84430b7120a63ff88199ef60a02409c2b501d51cb62468d0d0fd61cb4790480f8b1e04d229ac48b0cfd0e9e02c83310a6a41341d3480b842a1b92401c3850fa91ffe23a88128f930694109429385263d1a3e0cf4f21751db611e876c8f5f175c32290108edb1f240a04013802621fa3acc01314a1018e009806284cb004c132471f8026224a37ec01310b51aa6009876c8173004c05c40158026005232bc013213517ee00988468b5f004c42242638026098a282c0130b5d13e6009883489ef004c41544ed80261eba272c0130eb1116e00986fc8843004c21043a580261f0214cc0130cad04e600985fa826b004c27c40278026009a099c05520d1006e0218a828027006c0bf8133026a004c22d8174826f0ffc72c401b802613dc0998829027204dc13b801b207e39ec6ab8ddd1b4639ac122c3df00720e9200dc1370272004c27684e5026a04cc00d8563065e355c6ee8e1d1b4639ac636803900aa3f6428290651cb104de14c80131052212c1228136827320a400981350266067209bc299002620a4425813702722b742be806f0e3e3d140a4865b0d511c7e0098133026e20a442581db010e0a646ff86ab0d5a0b5400d8299101e29343ff4299802604cc09b882910960a6415d81db130240a2387c4a91f3914160098829109606c40998c6d1bba1c3c7254299905209d413b887b12fa210c0c5885e84a731241298e330302325a129c18703063152094c2b90c1902ce7188dfd03023252030cc27036e3282010c80b18b237240c28e0280272ae44018013025225fa009c0b30252141403082d301fe2a74059812908ee12d409a86a9110620a424c84bd0f36004c7a2829914a9004e78586f7044202cc25a806105a611dc009813900420aa41488873056e074c33188431546094c4ba450580c20854419888309323dba094c0b300c204a410a883309e7125c7b741298252219c40180b301fe018416a865b096a) (ReplayFast.packedGroup 6 0x273241fc8511df11afe24788a686eb02d405b891e850712d40939081004a1aac35684a105062c9c30180e106e90a0e25a802507761afc25a80250d56049c25090810d5a1aac1ba887d0c5218bc22a8283113206a42d74839856e3cca402c4af0b22165c403871f03ed1fee22a8aa88f2306a413b821f15950dd616b865b144a1b641ba86ac8af7152429e835a850721f4512845508ca1a3431788990af616ba123c24705051d263bb81e28d7f049c8408fef0d5a1aac6ff86bf09410dd615b8ac51212107c5f18545210a3d641ba8b2c8d7f09dc10f86bf0c5218bc44c8afd053606a441c88050e261e4235fcaa7158a107c5f18545210a1abc35f8afc8e6b16d446f40e18d1a03821c6c4b5024e12341e280ff09621d241e2900d1f4237a405c884284c7128436c80ab02be1abc131417985a60eec1c68b65096203fc1e283d303621ab48068d03108620ac060887d0a9209dc0a582ff02f20cbc0018e8f0f9e29b2390c27714a1111e22390ec8e03093454b443b8a7e107a1bac2470ff508fe59386030bfe2b1a0edc2d3034a03fc15b865b09421b8c5b280c1017e13dc41f809f03b6078c100859b102d04ee0a28470820b12442d740e194ba1c7a012c02501c211e447082ad01ca23d41e28ef90f321e6c7848f930dee1d9c785810d010e3e44479836111f63cec47e82bb091e0fbc89882eb05fe0dd42be8f83020a22d451f81a51e86078c10a908e820b12d41d586aa81cb39e482940e1804a041407080e508f23be43cc879b1e121bdc1408f9112661c0457b8a2d02d227fa072c02501c20f1408280ff096211e41568ef90f361bdc7858281021a3e4421d900d0626152455e8f3b14561964247846f07de0d7c2fe8f9f015a2a22070c10501c2125c23c8ef90f321e6c7848f930dee414c54388ab016a2bdc51b8721140103860828025065e12d4258849708f20ab477c87990f361e7c7c986f70e6a3c2c3708c5320a6239c08680e501c228cc42e808701123cec51a82bb164e166c41785e9094202b45608a01044a08fc09d8a9702fe2b52082c025092e11e425e87990f363c247808f930dee27bc0828ad313e219642478a7f124e02d457b906313c61c844f94a7f878a03fc258846f06be0eac4f98ee113c60b3c0568ac310850eae1e284a1015a0eaa082c479092e12f43cd86f70f323e4c78489e9159e27bc1c989f108f2125c25e87990f361bdc3b3839513ce02bc25a86ab13de0e4c4f88479092e12f43cc879b0dee1d9c1ca89e7094202b459385e908621e74361879f0dc2134c7c98841004a0cbc6dd8add020a29fc22683c107570eac189843a820b04140684add821a042c044809101c62b564e380d295a73e4453789e6959f249c05a8af720c6278c4328721895e2b021cac479092e159c04a83610e4209f41ca8d04958f13e43ac4ac18c662b0471243939f4e10c41c94ac386260eaa560c41f0b520c4c1d84a87926a414c4934025896a009409348ab8e0224d2432ca3720a627ca199c5b910c9015e23288aa804b12d41de833320e6210c1e280570a9221f42508a891a061aac27082d3191a158c01283431d910cce25a872300af0ef408880ff07ee3afc6d586ab0d5a37fc2508a25057621f4314862f0c66105422a8899028e3a7c33f8b8300ae3c7c1d28333150d21f6258900d10fa106a54cc1a515312af604a8a2891cf0a0462980e71445239647288e69577238447a818b11f9241617f835891cf239c4824ab9a0a62382544c4a1059e18e244dc10111352a1e13c8d59190605fc06c802d151201c2528c21f1ccd293644c867e8bcf179c04e8026947f33dc46b46e38cb606943714a3b9d7e3a3c6ae8ec9191a00843bd4a3999ba28be64580cf1a65289620f8945958a34fc0ec4233846644022bbc57704a90afe15f894494070c0402249a7926e27bc52385f9146524de80489f10be227a2484c45520f9239e48485f911cd16662cc85930269179e2f3802680ef18d431680769257069410a81da91431e9425f40258b8a0094769486593aa3b844e2482b85a620aa3dcc4d108dd1d2689b8a5c8cd70c0c70945e78d7e37ca28ec3cb0bcd118e35587b8845f08bc0a442bf8bf217c449542a98d7e0a9a143c3b305ee0d5a074c00b11ee118c143800b01d223dc25586a1015e269c0498125126e340425280b50c220afc3ee86db0d3a110c3354287801603a447b8a250a3a219449b80b50e9228fc25586a110b6441415485a9050d2196092800a8a3b274428e8a25107a24da28ec9d111ee289400580e90a3a035c51f451d89161a840b68679134d002e51c800b01d223dc8929117134e14744178a248a3b23dc43280e8801723dc28e800b1405219623c8ef90f321e6c37b8767145d002e07482bb08f2219447b86591df21e643cd879f1e121bdc39a87670dc228bc512859b164e28ec49b80b515a62bdc3088b91114209ec0448091000e042c06c800a9477069416a80ff054e413c11185e9034a078c09d824713d60ab411f4a2f892e11e404a856705021c848968d0506c209f44f5857d0f1a3f9c1ec8a2e938f001c4e34a0388f2274447b8a3b092e02dc2da8ef90f321e7c3948f930dc21efc0f783b101a2034c12d85d1030a013419d831b1b3e0002005c0fb2026002a4b6c5b5200922662cb859102691b2e23c86ca912316d485745e384da)) (q (ReplayFast.packedGroup 6 0x1e64015862101123e4c208871501de29944e3443581d212d435685b3085639aa108c4b305ae196c07f84b5004a087421a86bf0d5a02ac1088ad8886b009425080ad07ee10d42d986370cc216d424b843121da1e643cf87291f261efc44883b109e207bc79e85d1075e01642a985550aa20d8c3af875b05821edc4b6858c886b2be42d98637092e0b8421a88fc8c6f205447a45b3902223ea2c4c4b305ae196c07f80ab0db2084450744eb89d61dbc35144eb816e0eba208c799016e10420d4c2d701fe02ac36c8c0b0a8606a431b44358b6e26b21c4c435085610a450e41a18c4223ba0bec479034223fc47d82c9137a23fc40e87f31e160b2425a88cf0b6605f447988fd12f2124427541a1896a1aac2dc8a490342202c21585c50b6a3b920d0c21d135e399c0498797034216246658a4b0afa28b41c48f84937b0094074876b885626f20aec15d214d19062bd864089731dd43b584b88f4b02dc3d286a292f315f44bc46238c36188c47647ef8856186c46d45b3893216cc2c487ee8423085c1b28210937f12442cd84ea91cf16d447385ce834f069c6f949bd8c361d82375ca63104226f2158c6230dd506860d082b0921b26fc88f890c95bb1a8c3b78896958f0a541054a9d8afa2dd24bfc3971faa0c0c4bf48ad80aa320a438c28b1e59216615e82a680ab0154536484d990a1f6419b8c7a9087324476d81851c591d6631d90bf0a92210a37ec3c3084e1032152c2a51fbd19ae3018b2c80c719ac42c858f0b2a17f427c80628d9329a414c44eb857222b207ac4eb0d9203d2348c42d153919ae55b885910e218042de8062802b12cc2c7859515a2005436c84f90cd2406a0e8c1d110a50416082858f0b2a2b1c38f85ff109904162488b2d156e041430185bd0eb10fce300866a853b0a8c24886590b7616f437e84f90a0a0a641e38d4d0d221a5c1f9829d04bd2b462c7859509d91ba62ca810484df1ba4137411595c22b4408a47218e4215aa07ac2ad2139035615680f50bee035256ac0f5217a13aa31fc6b50c7d24261e289088b5716b42d585ec8ccf0ad42fc90531eaa199a569c71f10992b3e34285970ac91d0e1e1842707c904c632884030c9504be09781310e852b2e27590bd1d351df61e1877d1f652b0e1b08672958312748844aa985721aa2546c48707dd222615a88889373120c2c48099163626e2544c4ed0d3d165e15d85970a2619fa53fc30d001e00342684a6d9d123ad419f8c84845f0694166822e91472b6c2ae88a294d30d7429f835692570c741ac45518aa2155418d403381b200ca3b6c2b712551ae6286876c83db0b4434f81ed04dd0c5e18b83190d7128ee247857d0cd228ec8694a5184f6159a51dc2eb07e5283e7cc8c0a8a1713dc285492b828a24aa372c2150dc9276e2be8fe71401251e32a83610b623d2c1d484050d6d2496534861b140d24762d88ef29213123c89c897c9163026445848e79a8a12da46fc89b004d05ee0bd8ee091b71264893868285670acc17048ab9cc2276c68c488f8b0a162448e472d891e1cb2437c5b1124906e608081b890bb14447af485185ee2a32405c02501d1142e0d2880a8077142c01d42b18562223a41acb450cfd20562db89a4902316dc4d545c985fe0112280c3410a01051e0a38546854301bc2e482a0883314fc20c48078176236a402c2b51f551f8e0c38ddc855306f4154432d865a237a3d6c53710690ba6174841e8f2302dc05a89208e43118c2b2466f9a3a318c0678cc68423171460582108b2319bc2c88e388b9315f48a945938bee251a2a3c65b0a8d119e891856487370f141cd4463863a14f420f439388a617221c6c4af1c490de61ad83570a2a1f8a199c3cb04bd0ba61e5863884c70f2c131428386ae0d6c02085610621098e316886e848f0ba41f7423f82be340a0eece1d1ce2060c6ee41db89ba37920a3c467028e0a9a0bcc8fb11d623d40a5c81b11c101561a1833d18e1009602a838d096a049c11f802500aa1eb425a83bb02f21c8202ac4b5024e08fc02a80af08f2091c01284b503b60a0c0d28aa7114e204441c4055848e08fc01283f7096a0eec093811105a62a9c4538d03029636bc0018d5d00aa118c391832f191a0f843e781fb1ccd015611f84b50776049c6d78025048e2a9c453814b05a6340c2588bd5034a0adc8828807040a0804714871303ba015428d8a3a848f08fc012826308f2235c47a88fb1df21e6440a83931e1223fc47e8a3f0cb602bc12388b484c7009411f8379015e201425f87991e02098c14182730665098e11f84b5024e0de4057880517d603fc01282d704c6164c3c8480588f23be43cd879f0dee3c2c3df8851139e16d440248518862291c5078938900b28d45198d0d0c9217421bcc4b5047e049c01283bb17ae091c4288462848f03fc15b80ab0db2128416b82630c5e1abc7f18f59035215c412381e2850728dc5248393149508fe11f8025096a1afc356423f86f223d41418025096a1aac47d86ad086212fc3ce86c3024e08fc25781a501fe12844028afd042a080446181f70aae43ba1bcc37910b9229e258882a90bb12d43554379850612d43568025047e11e432d82d516ca069415b84b5024e42042508805015a13dc57e814b042a2a5c04380d10dc20de2428c4791df21e643cd86f70ece21442dc8a3708622922428c9cf072a) (ReplayFast.packedGroup 6 0x2ce16180f10b8211043c9403b9f7642342a0835a802712d4093803b03b200ec009827704420b4c07f84b5016604140bd80a70776053c5628a25201a16f42dd8203079604d43bb8a02829f05ec35f810504e609dc102865b022218a4317814f008a000c0ee887d06121f5422a866a83bb18bc1fb832f06020a541b940b3818200ec139801304ee081411082b90cb60b4c07f84b501d2034c24a80b3158a080c27e8777054e08b42ae80a7077601141bc82e70a2a0c1c4c287d903b902ce01d80130182034c1398277040a088415c865b0c262bc443184db0166181420840b381d2088425a80b3077a090c21487d884870d8c72d41dd930a231488e8950816703a41ac88e9049e17a40ba80b31ce642444c340b38f361e7437b86c3129e0acc215864c802700ec0ec8277096a00ec18b827305a61acc0098ba709ee02cc12181dd078a029c2e4887c848712cc578886b04861a142b49019153d090e074890504860e243a04243920a12d44b3842909ea1f6418283b6816709345a04013818209dc25a803b062e1acc13982d3022203fc35688170442080c3bb801310c615ac1fb832f01662bec2db83a2802700ec25a88170b7616f413b82210d5a0c5c13982d301fe13c4121817b002609247dc83bd1e92259a124c30106b20d74022841507760df4529854684870e8c25a86ad01d22bc42128f65192a12dc7718473006a37f20a7c2d301fe0924121814f0f990d8e2158425149d0c5e35686d88567447c464403b84e609dc01d84e5096a1a9c15940b3992a36cc6b08dfd01660f82159c4b507760884733403b84ee00ea0bdcaa7114d00ee0bd803b174e1e8c6f4845d105500ee27284b50d4e11e401d80e90c76125c11584bd0f321e6c78086f7062e3ba430d86210566243218bc3631076102201dc4e502f612d4353836d05a6044411b83f70962340c55388a70182157c18b87231ac236cc64a8ee701b2012c07b86ed1f0200ec74a88e9016739ac0fd80b2862f0cbc17d831706de3b5c6d78d5d1d1e415c7c7898a86df0dbc1ac82211f7610f22afc4791df21e6c37b87991e0216344a7417b89ca12d4353817b03ba03a431d855e862f088473541dd974e0c5c453417b89ca12d4353822102f608ac735417b84421394395856d0bd212d435382d30962340c583824d083a0f2c303851303ba0e8c0bd85b7886225c2272c27309c916ce516883b13fd12fe70c8c69030a39ba0bdc4bf0f361bdc3cc8f0102f6163688f88c911963b84460417b92ae25340bd895489cb09dc272863b096a1aac074855f8442157a2c5cdaf1db2100c75f455f9b4639ac2018e7c89cb09dc1698d03096a1aac1108ad9018212c415c84b5092219f433d858f09ca399c1de838506de24aa204c99d223223b212dc4bb0f323c241658b010ec23f74807840904b50ace50882b3133d042623c911b02110a5616a868d0c520a522aec4dd09be1ba22adcf410f6514b62c290e689eb2b6c451855d09ea14b22a9cebf1b5e1004752455188aa435214ac295162513f616980ff017e0304101873089e339c43f18c6c88e711e41d1849715f204347bd8472887b31b421e8e7089d70834104853b0529136e16980ff0536178c11644b99b56102c74f41379cd604dc73e44b7896a0cbc71544358abe158409a44119682093a116c29b045a13e41054205840a302458343a3931213cc4a943739aba36bc3e783e119190dbe2318fc505d30ba420d43638dd6242a18bc3c51f9d0b8601288fd0b16233a13ec479107d038e21283c301c617bc18b86bd0dbe189426d425b87464082028c5570c42193a019c0510066042a11ac6f706e60dbc086827d0d6d05f67ed802b805627040be89d90932235c11a89cd08ea275412d802501d210ac25b87990f363c0437b8a512171096e0be89d90932235c88b899082fb235c11a89cd012a27540be880b08562d74889417d82fa264211ac23513ae0ad44ea88d708f244644c8880b092a10ac63082e10f361e7c4e786f71e161d9435d8d0d228e021c2f4857d154237d44e5895904b301a418a855a846b275423c84b5046a276442489cf086244a413989c4846b275423c817d1322202c593889318c217a44e7879d0d8609cc12c89c482fb235c23c91170fba125405684a113a100ae01588e102fa00ac40581b1108227bc113c479092a12f43cf87bf04b610ac37087991f261dd405b85b5112207543d28f3d0ba2173c1d78715011202440038071138e13f422683630d9e1edc3d4858d0bd6185c11385d882fb00ac470802b02f908462f2823483530254049899482fb16dc4c9415d862a3a7a069c86b1ece2b12015c02b02fa034c0ae8fe70afa11e42da8d6882bb084425a82b70d5a06a2069c21101d2057424a82b70352034c47a85b521da1e7c3df8f3d04ee230a069c4b50d5a11e405b842b0ffa1e7c3df86e10f323e4c33084950362034c88980950b6a13c42758f3d0ba21c541b18553000241bc2c6415d842208ac47d821101d212541398a07016e16d43f884b91142444c27887990e5e1f0c0488f9303de17440ae83b081df0c5444b87c70b52113443a8ac4805705f410e821101d2125421a827300563f9c2be84790b6610ac473402b81d208ac2d98479092a00ac46788eb058212dc3cc872916ba25b2015c479092a16dc35180b70f4a16d4418899b2226))) (q (q (ReplayFast.packedGroup 6 0x6941568205021a021c6dd81e1042a25aa059c42b004603b43fe859b164e1e7455b85e90d8636ec14c88af118501a655c88f4804701a4076802501d2008c16d8495055e11dc11b8a3311f60b7c51484450f361e7c37b8f0b0eca04340d686650cc6021c50e83890afa17a418a8fcd05d60d1c1a280cf0b960d8a034c0ed004a03a411b84b5148e23f4215847918c21e643cd877f0dee01a418b861302360a0451581ad143e0c5436f844d13ba0762034c025127a02cc07780e9148e11e4630879b0dee10ac47e823702360a0409781ad143e31844eb879f0eca1e647c9842b016a0c5444b85a901f201a44b940ef88f200940748a47085623f4392893d18c21e6c37b87990efe3e4c24a823702360a0451581ad143e02dc07743e1892a12f21dbc80b01d9089e05b85b5044e04b40f74195832a0a4a1d5c09513450e8e23a912d0f621a8a1bec741080630d46ba81851ad506860d0890a86e702ec46e436f920608a21b1c42915b90d262ca858f0e3d0c1e4dc8918837b06f4524862114150c0622683a8856728d407289f0854f2214523429b94962014516428b82d22862121c42902b9042e242810a837b0fdc4924195832a06f211fc4e115a508be080822e842303fc54c420381ba08420d3c09d034d07e62478b4c83bb19642c841bd8536178a0d7c5b10f8100e601c86b8835b0bdc1148087035a2a8428c82e0835b2a847c683c70c11068e2da886e82f7068c739406980d215641a4403b80b600ea0afc7a7145904be399893313ce28a4515849b0d81008e0118e72823b0a2478c411b946a081452340e588f20392076c0351fb5031e00981dc817f089408e40819612273202bc5570c9e194430f85ab0bda16042e64035806a04bc16b84b30cb6080c07f801300ae12840b483c5083608fc357878f00ba1d8c0de80c70a8e0204247885880af03a401a8057014e12d41dd821d1cb6330c21588d0806b046c01a8057025e12d41dd86ad01563b2c733403580ae04bc259865b040603fc24780ed006a0bfc0ec80bf02be13dc5629061079211bc1af836b1f321f143cc8f93075500d6101811b006a0f1443e4035825e080c02b848f01da046c0af80c10026231c0698057096a0eec0018389025e03a4562811b015a015c25a83bb190600d413a82211cb500d625a83bb002609e45788f99048605fc7af85a10069057e259865b01fe15dc23783c9078e13dc18384f881db015c25a812f0776080c07681d901820e6c89040ed840604bc02b84b50776123c053811b07e20fb430085fd079213e427b812f158a02ac7af801304060fc40b7804501da397a08dc1d9025d015e101812f002612d402b82b30941015e08d8057025e03a425a8317043a21ac3568e591cd610046d1411b8026015c0978203096a0c5c15e84b30cb603fc0ec82950d5a3ffc0558af103f23fea02bc17b040604bc0098057043a046c17b81d902be1abc80081ad15a22eb47ba83f306ca13b20d6c2d70cb603fc2c481af0cda0a9a08dc4b5077a0e2472d4057825e05ec43582d70966080c14a86010bfa13e40d682990d0a015c17b835880af04bc16b84b30406076414a86010bfa13e40d682990d0a004c0bd80ab02de02b4435811b01d212d41de8057118e0c1400184f721820a6c607822102fe0a2c1c480359d6e1f6401a911285171254404405780ae3e820bdc4b5040604bc36c80e902f608740ec828b0d5e0bdc80082e10cd22a82153ce130ce22eb208dc11b054d0b865d68fa0854f233c27988fc835f3e640de81ae852b12341f783f107920c14415411b840604bc23c80e9092a0a540ec80ad097a1e7c3df82a711ae23ec2da8f3d02360aae13a88c2854f12cc1539061002a18c44158ab705321e8a153c86b05ae12cc7cc82431f1a2a841e4829910561a144824243896a090c1de8e9f053b0c544784295825e11e424a8ac50b5212f43cc8f9303b202b476588fb076210ac155411b897a1e6439488cf11ae046c475428b928a0ef47268e65081636520bdc12f158a080c2de85bb053a0a6414583f11a9a0c0c27c412f854e0a54180812f08f2126425e879b0dee445c0bd412f854e04bc074830105c223ca180c203091e04bc07483c50962106c81b8549054e0c0416790bf07dd0c06258903701fe0f1420d848f0cb240e42a4887d00ba020c1b584ef0e5a18e4830802685670acc17383c50962106c43e805d018e341c1b3807d16a60722159c3c505a60acc68142e7878a12c420d90370a9203fc32c821706ca0a646838e1310fa097c68182890d2d0a5615388ff2232125c14a42a7840604bc07483c5054e0b3c159cf8d10f90a9e101812f01d212c481b83c50eb237a214ac4790026234c4db8999049b206425e412f849a0a5423c8495222e04bc4d54295849a125488b89ae849b11e447f812f11f509262a4907e825f10ac30d812e848710ac2148900845b36b475e84011d45080e10189a50406446447a42038406081447d91191355081682986f70f3610c422383e48407004c47081dda232264a06ac099044a0352097c5b111b5046e160900481eb089407a4013846e004c0be4119858a2b0a019c7e10fd63c243638032816728f452380b3141100ce08c8f090ca6046c0978032816710ac059417b935a233c53789a2829f1c44475410b856a1bdc7858f0f0215041604a80931235) (ReplayFast.packedGroup 6 0x15f42c1857f0f321e6c41c877f0dee3c2c49c86bb1a1a021c048808903c600dc5b2882b08be038c0e48a36804b00045258035002600040128273076e12d4424863b0d56297c0de8ee8806b015c04680c10ee60ad41db849501da11dc3298069006a00ac07584bd13ce15f43cc879b0f3e3c0437b8f0b0eca20ec35d8d0d13c6021c2f4906115423f344f282eb060a10a41a5825b12b6142c493408d806a015c4f883b7092a11e425e87990f363e4c78083b7092a03b423c80350212251c4f34069806a0234034847700ae126425d879b1e16343433089a6818300d44704069806a01a4046c08d13d101a602b806901da000425a882f056501a623c849909761e6c3b386f70f3200d403489e9072a279a046c425076d015e01a800113e500d602b83b7085603b401280c1011a00d41db849508f2023402b8389097a3dec0d64035892a00d2060c05701da009411540ab858a0ac2046c057076e10ac07681090181015e02b80ab018e0edc3fe87991e02039c41d879b0dee3c2c01584b501de34342f488eb01f20232077c3b70ffa1e6478080e710762822073c3b70ffa1e6c7858495005612d40778d0d0bd2039c07ccde908ba0a5409340ef8002292a063c0c700ae11e41db87fd0f361bdc11480871e1600ac83084990caa0ab416684b501de116416d8d0d0afa03042f48fcd04b60c1449d84f70246117c0e440ef818e015c05580ef10520edc3fe879f0eca1e6c37b87991e0211e4076802b148e28ac3d581ad0b52287c07c825912e503be1db88fd05b623ea063c0ab076e0004524800105b6292a055c0ab01da0edc3fe81090f323c041db880d018102ae0768109076e12540734057815611e4063849909761e6c37b90531e1628d479d8056815702ac00084b5105e03b2063c3b708f2000424a84bb0f361bdc43240ab876e02ac23c849909761e6c37b806902f6046a055c0c7076d00d61538a2880570edc077812f0156051401a81090056275c16d89d4825f11e424c8145015600ac25e879b0dee04ba0a2c0ef059214ba08dc8291445042600084b5105d03ce7c98dee81df03bc00080ab005603b440582db149103be07780ed000212d44178a4a81df03b44058495015600ac073c00114ce11e488a8228818f12540008a3714ce039c212810881570edc07780c7015600042dc892108f2068c3f740ef800202ac49f40c7876e02ac00088b3117a0b2400088bd08f21dac45c40ab818e1e9c05586cb018f09f423c8001065902ae00089d880a31cdc45a400181de000400982d504e600940d282b7096a3f6c07f8a7300a21ab418b80ab15e21082028c00101de004c0d282b705aa3f6c07f8a730cb60bcc5b28273004a03cc028859b0aba20e427c84f7032a2b12028c0131016031c3cc879b0f3e1e7437b87670f7e1b0c08d8051028a28a455e8395225a223451941458026202c215862121a225a404a8395074622344b5405191f6230c2158050823723ac4ff8a0712c60e544ed85d281e70adc0a288af113211c2063c47907c1000600080c713e231cc49380ef11c2046c24b844509e61e643cd89931f261bdc785880b10261aec686857d010e000424b84b305aa12d40ae40e3892e10941e180e3063203cc207415d8bd21ab44d3869d03922a842d4835f0e96279208dc00102b6279a063c00118e6249c07788e1023627bc24b8479018e12f4405859b04222c9c3cf879d08562adc2ef85e90dc21b0c0be8b5d02b905f609a88af1b76256a0aecb270b360aec0d285210b8e078a08dc00111c2046c4f389eb08ea125425e87990f36025437b8767072a44b468289e905d608d42478fa881fb0d7c56040ef800205f2072c8bb016e248a059c0b506e5008e0d3807d0481001e1b2871e80033f6c059802301ca000425a80ed08f20094405859b092a12f43cd86f70452021c0e4846505c23e341bd80071439039600080c1823603a424a847911f6093451440b38002015e0728a32800303bc7ed802300ae02cc00080ec800f090c42a81d88003202c848879d0d862c9c2fe85e908560aec151800109f203f2000c80b164e17a42cd842b21221e743618dbb0f3e1b843cd86f70f321ca432686510c26188430f8555158a16a400380b70001001e4e5847904520bdc04382e08003228406881ef000e371c00040b381de008c02b84b508f203b4405859b092a02cc63088d70f321e6c7c986f70452021c0e482e106be16d417b829d0751015e0778fdb0046015c08d80e921221e6c37b879d0d861e7c370848f085603b40b682bb05ae12cc07f82370cb612d40d8812f0dc60eec060808d04061884237864d0bd219fc0ee807f001e005c00f8083055228e2060c11b01d212cc0ec9061015a030441580d302ba034416e86d6836342443cc872901da06c4113412f855a21b2046c28113fd015e08d80e901de3f6c011847907c203b43cc879b0f3e1e7437b87670f7e1b0c4798479045202346298f93091e05b415d82ad023603a421580ff046e04bc43686e300ae23ac1018621147620d202bc361100210ac24a81d90dca02b44618f9f00ae0c64551412f9f2612540ec80ad112103be1db8023085608dc848879b0dee03b415d879d0d8611e47ed812f0b362c9c2f481d7224603bc59385e90b8603f607e8ac4825f08dc848879b0dee01a410282811445046e01280ec81df)) (q (ReplayFast.packedGroup 6 0xcdc0194335866a00ca198c33100650d0e1a18032875f1554019434b895e03b2126c6a104990bb6247834a80a7014c176423f89de08fa18ac3150b5d0a7614e821081d712bc07543ad955208421d5c31516590e8e242888883bb166c0ee40e581c61f92059c0b301c90e6e1d88449075904a67c181290ced0e5637c840107fe36821c4cd930df2100c72b41af8aae06ba0c6c2630c5a44442ee403f831a00fa02fc54d00be1c3a1b9c5b10e690d6e3c8880711710d562318354855316d4154434b8bfa2afa16dc2db00ab01541ae8032863300cc2b58054862b122c10842bf806e2ca406d828b86f6085a0d6c3150065009601288f682630d6c15f80328073175c01c409389ea00ca031c48d090a0ad437b8f0b111204348a38465153900ce4788063143e024c4fe8033142e062c18c4033812627f41b98a2100660a2a049c063143e06b450e82b5024a24c457b87031e16024c7d98a16812700cc50c8063143e25d40d6403380c6287c24282b5006623c42b380950df61da42964033893a018c50f81ad0066049450e893111e202d413989e50be63cec3f087e71e121b0c08b8a1d04ea3cc4098403393fa28740498621142a12740d6848900c6287c24282b50ca604944988ab30e220b0c07887030e0e1c143858a17006622243df87811a1a0f0422885c1082619241cf85d0812706b423d834a80c706b41b98a2110be06b41b98a210d4228741c489e500c6285c40d874313fa32e450c4063835a0d2c0d68373144212ac35086950d3a16a405789a111e2024c2718c0500c6272a1c4c1ad06e6288435080af13422aa416a82d713962c24498437391e206b43d3834a86c712a41e285a5117e0e6a1a5c12512610d1e04a90b2868b0f146e2406380c627f2196c3451dde0cb477b4345868a190c3248ee8868b3bc43228ede865b191c773431984e6279218bc4551c290c062548a0c835306a44664105820a22c445b42e798ae100c61b42e1812a024c4d942cd91ea27e4470420384062162156c30d1f620c2a118c2d521c508be78e851f074a0fa41b2830c842300d412041e38b6a3cf20d9c05d1ecd04263168231206e0422091c2ad0341046e144820e823302dc0a240dd85aa13e45634011802a0904009819500ae0844111801105ce12cc0d180dd04e607640d0882b015a0714102827d0362027c0f140dd80ae090400a81950022084401a80f305e2080c24783ee8023090400884b30001004600a819500ae0844117822701ba196416980ff024602b4008811b02320b140d88673092206ca008c2d3002a065402b8123015a19645b281a1045e004c12080f30022078c13e81b083c70aec0d2824303c20b843ff81e280230b4c00a81950422048c06e80110cb203fc7f1838f1f4103ce01a80f2815702ac166898e85e7346c7ee42cd8cc202ac4c385f912bd09be166826e85db14cc85042df81260eaa16ecca10b96328a159c3090faa1e0a12cc095195906f61ee825881e7068411382051036068a068c595101d00561208093002a051405b80d10fba1b6c221843f01e5005616e80e904821e5c0de8093093a26e40d882df040a0b9c25982ed03b200540568ab701a21f7436d84431f260ebc3e385a9035a0acc3008aa085db09043cb82e705be081425989b903620b7407481bd01fe0bb40d182270c4212443ed8691035a0bdc5508f8d0bd218042fe84650c9613e42f0854f06b10bb604988a885cf1aac00942df85ba03a4120803503421d0c0d142dd85a609043cb81bd006a068468180ad04fa06c43ee82e708fe081216dc56514d215aa164c003169e0bb462842bf909a1f641a183391d410ace1688a8885630a245fc42af8916165a127c1b5049d0aa62d889e0854f0fc45348fd706b90a8e86c830b1e3a1a5a14ec48b110d024605f80908537387c6c7840b1c790a664b9895b031625aa14ac88f1236161c4a0428fa0b229e213ec09509060dba135ca7104d620da12dc9390dfe1fb4423414387be050c7e4822a84b30cf43a68f71046909361e2848b0cb212a4439897d121211bc2b9828f0e3e1414411854503c9000600084c8801300040044075800201d2121c0010e71090600088f8846b000421b422b800210e2113c001140908660008a12840b000451841ef800229820e4c001129106f60008a428363000451341ad8002286a0d1c0011481068600089ec832b00044d4417d800226ea0bdc00112dd0576000898c828b00044e9412f8002277a08dc001148904262d3851c81f3127434587f50fee1e043628301081903be7728ded1dd103b6319841c81d718bc6bb40e78a221d1a071c65d0cbe04d2063c2d51acd030617b8ad70cd20faa05fc0bf125217c449640bf8be6164a05ec38704310156456805515da29b2055c0ab131217cc4ae40ab8be217dc4b04091857e252a046c3130835022605a80be80e3194c23e877c80d309d411040578d5a004a01ac001017900ae1978070804b188c0d040138002002447c4001800200d4009802b08ee06947ed82d301fe0edc24a82b7102612f42be879b0dee1aec04387488003009401a8273076e11e400080ab1411000623c8025006a004c13983b7092a000425a89bf097a1e643cd8f011f26251c2d94025804a11dc3308035002600ac0d28fdb05a609cc1db8495056e000425a88ff1102282c14d8813097a) (ReplayFast.packedGroup 6 0x5760198e3f215a077c3078e59099a05f2029c0fb0256014c2b5817f032605bc0b98165067200cc72b815d1c1e38fc2898537215a2a3c72c8cc11ca63c7c273824b1ca2183c284813f0ade21e438686190d6105960b783b7189e317463583a70c8a316c6368c690a2a42b45478f1f1846319c273816518ca092e1c2906a82cb14e402c812b0a1204fc2b7870d1e0e167c30c816482e705bc29e817318ba0cc44878c5a82e714f419c8033121e38fa0b7cc5f067239320aece550c8a395a029c56b0a7e03ec0bf819302ba313c8328c5b007a143c62f8cfb1852158c26f85110a263194634864518d631b4029817318cd014e095853300a615bc38c86ef0bda411a0aec193006605748328e0c82bb057401980fb025641940b78e4082e71a340b9416f8a7e3c7c72386451c92158c2888e4309c233ec5ac8193076e05bc68b817f04ee09d47f48e45041a14cc02981e90ade1bbc2f689c282df14fc2b184e11e3e007422b82750c7a40e41c1882c82bb00cc8328e4a81f7374462180fb06860ce40198dd3000637346e5853f121d03ee07d8c43009635b207dc0fb02de374a094c7530f1208d207dc24b1ba2153c3238ddb02520e7c6e8824b0252057407d834d1b9606f46a540fb9ba2092c3248dd90c8e376c0948d6d0a92176c2a7815d1886015428f8d4b005a036401586cd0da201943c480fb046a09441e990bf0c0e025c1fa41298252310a125cc431ada012c6e883291b9a352c01680d904960d0c0198dd30006372c8568cfb0a2a32dc6858079019e09ac2b4817f032618fc0968dc084d7310c6e8824b0686374c0198dcb000642b465b83291b9a33ec68580cf1a9635b46ed8f3f062e05fc0c9826b04ae370218bcc431ba2092c1a1856b1ba5092e1948dcd062e352c1948dcd1ba2374c03a824a873f05fc1cf412982523732194c12918850676254821682bb37441d8815d02df0ca4621415d9ba2374c3238ddb02ba0fdc6e88c431ba604a46b68dcd0a9205bc3248ddd084e376426c9019214a1a8412882731b823ff480f855b1b9505be62181291b9a0fdc0b79071033905be62181291b9a374c0b7839fa11205d20b7cdd11ada04a46e6834302de09a46e085010497372c1a6800282df25940788125122905766e88d6d080237342a48dd307ee05743248ddd1bb2092c80c8dd704e605bc2e58dd482bb37446b684011b9a0fdc838819d02ea0572194c1291b9a0c5e1a880028253374419c8dd11ada10040948003099a37720f7c3170c2904a602781291b960eec1cf83291bb237440f783df1a9507be6e881ef0c92374c1a98002873f0c4c6e883d305fa08d43c28d83063614ac29c8dd31b820d4c1cf81f486530c4c6e8851f07ea0f4c11a87851b060c6c29585310a72374c6eb8dc106a60e7c19443f58bb610221ddcddb1ba20ffc189826c82530c4c6e881291bb60ffc136c41f01d104a618982eb06b214f41dd8031009e374452c8b1d081a05fc2b08a770056376436686d10bb6360c3c4813507ea135418d82351b8214c41e98dd7112a18342b8857909160ae4094826d1fe10fd61fa8dd0881b0c4c17583591ba23e5c6ec83db132e1d4c3c4840c87770c4c17583590062013c6e883bb0e9e1d4c3ab8d830f121b546e7802b1bb605fc29e8fd71bb20f6c206c23507eb10046b643bb86260bac1ac8dd1132e37641dd817f07e91026108860c87eb144c6e885651f2e376c1ff8dcf0eba1e2411a83d30422448a1ddcdd1132e376418982eb06ae00c4027802b0d9a360c6e78ddb077637741b6833f05de141c1e990311ba90fae099825707e901160228026874335ec6ce81e919f10e7e0c9813085e723a47a681911f110b5e35080ae859b098c06842899f020bba0f9c3af1d6903e61d880f881830bdc06083eb06ca1b220a7c3b319f9052e12084a911ee12ac47f88fb0c3616c40a588f5084e03d207cc1ad01f1052e12084ab11fe16c425488f711f6186c07a8241095223dc0a5845d1f1a0ec207ac4a9095603d20a5c24111e60d8425688b5095623fc1658655095223dc24988fb0c36120c2d890b90fe61fdc35b86c507520fe407ac0ef09863ae46f58ebc81ab0b2c1d0839f08160bca04cc2410d42026407480d511e603d40f98845029e22d207ac09901d2109c1f983d305720b3206ac09901d2035415c82bb11c22b2c46740d58482026407483c3084e1aa442282d711d6170445a409984821a8465c88eb0132122c1e980d501ea176c1a481290c06052a07ac2410d42035405788cf0db2031c45a8b0911ad035612086a111e6035436c80c7116a20f446b40d584821a8465c88eb0132122c1e985db01ea04a47c186030576238406a88ce81eb176c31782410cea226442d88cf0cf2235a04cc2410d42122c2558677053a19ec470828905761a6c467809901d232e41a488eb01aa23ca04cc24109161a8433d82bb119e12ac144869b053a238433b8ad501ea02644758ad111e50fce2f485f70be2238414e88fc81f30b2c30d85b101f10fbe2f48e0701550fb6488893f1eb624ea1f0c09512650cbe45a893302b624f20a8c48702a1078615b81e081bf037c7958278846b0cbc11a42ef865e0bba19fc32f1b0d0c6e197831a80670cfc0194341868200ca19ec33d0065019e0338032876f10cc01943b1885a00ca19dc33b00650ce619c8032866f)))) (q (q (q (ReplayFast.packedGroup 6 0x822079c15d000102ae143800180020902017c56b005e158a029c1db1fbd00d602a88e902e900560068dfa80173acc19c8ca6801338340c08c5a8003014c09380091bfe000400486ad001603cc24780150576089c1608035044a03fc0f38237024602dc2da8b470156173c2be867f05e205240cf81f11b721cbc227844b1d5d02ae2da80b7001603cc05580090d5a089c1608035002a03fc11b81230f761ef439486f703e2067c2b38149079e06c2055c1a30966079c0ca83af02320ef42da8d2d04323b0a01ac0350341020e02e8fbe800f07dc003903880f7020c03e8f9480af040c08080268027379c166401180220ef400984cd0021004e02b8011077a004c703405780220ef411781250022004c1398275047201ec107815d1fa2200c02b87511f7200847b686990c6a02ac6f8832d06b6350a03dcfc5083e01ec28a8568847309a45f8422f8022004c13982750ad6003402b820f80ca07bc54083411dbd07be1a180331d3101960328c9480af3f444018a6b1eda05747d7802101563b9c65283431ddd0046008800b09520c040f784cf0c6a12247dc8057001a0ab402a40118022107c03b813081230914001406991ca02d4048401180163ebc008827304ea01a402a904910e204944fd820f1f72003415182c90531083e8248faf09ba15141878699008237c410f81eb02ea230a034c2750ad500467d78635082e10546e18fb900ee04e402a801d00220e3c44f401180aa00440f5827504e6230c8248174802318cc0088127099618d400982630d4a01a415d8a4c80ef15ac0178f5e8027004c00e800b0952133403b89fb216a18d47dc800d1e3e075e02a822f02732ef45e08343150901de009800b099a12a403b841d079609cc13a860d0a3e0c6203bc01300ee19b400584cd0c6a3c7c09c8fb900aa003415141398026002c31a8f1f099a04c203bc2730b4d004e00984a900ee40dc85a86351f7200341e284a9206e121c139824706c6054203bc12504e609d40eb9123204601dc20f83a5012501de2d3848b2246408c0eb84a91f5e3ee4006908f00ee107443883cb0ee23e0a03bcfb91b863ebc2458cb904ce04e403b828d05762db41108f57041e05d44618cc50c1619bc1a18c28845b36a42018eb284570e642a8839722220d9405c8614832b25ec017856a802b00540ca400b8482002c0004229835a3a9a10ccd3f026108462b5802f1af908161ca838883db1224373407b83da01ec19c80331d0907b664a8a81066a3aaa0efc53707d50766026804b1b0105960b28e8718e20ce473f416582ca00cc19a8e9e82cb31ec1988c82805f14540cd8561005e059472d402f8336145c2b0802f208639aa0e4d03920bd07165cb8fa680b7181414e401789ba016c00b8fb8831f01540c783968357066c152418f9f1215cc171417d9e023d2a063c6a1018d05ee6ba8c3d030236120b9cde120be1a7a0a2c18f028905be4838048828b3eec30a40ad815a3a4c1a18e96815b0d040198eda80b7137c181836a80af015c22a84870022049a02bc0cb00473afc74780331919004643e82ce8017002c09380111555002e10881a10346008c0058633095e05a41029053038a1bd4142822304fe1ca40f68053828a0044093402380ae08440d08053091e41840098241024e12cc0ec8011002a02b4357819504fa06c41218b270046009c02d82d104ea2a0c0bd8acf02e9034e43480d282bb04c4266805902ba0ce419d8ede820f176c083415d99023ab41a18eaa82830fa439d412f80c61c0a05dc0bb1a5504ae11684b908060ffc6d340f792d625c42f88972817734a42008cfe81533354612834319ad01ee63c83311901019664d833d18f1016664a8c9b066e3202029c1a30e86081201ec1ab034a028201cc6a51902329c1ff8c94805f00e469283f70072016467d815d0a7e014c07d812b1f72003402380a914d600bc62d8a7b18ca30a461c803d0a1e30b41ee80d904561e1c3c28f810f961ad403282f520ae01e403d908b01ee0dc411c823b04520b0c379402f8a7e3ee40068a6b1f5e0fdc0198d911c1a00bc0c08f5f0a26391c1228d50805f00bc7218d911c1a3924284818104ae14dc09987190e363f1c3ca81410f5e189c11b8e470baa144c30640a9807214fc7dc80471f5e016467d815d00a604bc01980a920e627ec0b790ad1b22345c70680bb1c9105be4fd83d307ee077c0b7817d01f600bc0db8cbd1c2e023c6cd80cf030201ac483813282df26c465d8cc902de32ca054c0530072057402c812f0a7e3ee400680171f5e03ec8328033005e0f4c1fb8e431c1a14240e4818104561e1c7e3813f1afe02a465f412f9f5e33ec53c8a7d025e3d4c0b981c914fa29e429f8fb9002e086481c8487076908661b584df1ebd07261e28e130a263d7a0b9c28b08c104be6278c39185241cc63589fb0177095c0e48219017609bc097405982ca145402c803882df08ac09986ef0f15059662f80331c81057601c851100b314fc2b1403980a605bc01c83390662316c8568c2300b2200c1c2885d18d60ffc1df884f14b6025447b405980720ce40b780fb18ca0ce41988c5b215a308c28a8a8f18ce14c42b1856b0a8205fc627813f00b21c3478387d0807305bc62e80331c7e14547af80331c7e145402980fb1cae057440183d31aa639642b5817f0ac6139c12580391ca9) (ReplayFast.packedGroup 6 0xda42fd8027048e2a5404b90be808b0f14171825100da08dc00e804502a20bc409c800f001a13441f4406d878a08dc7c8825105c600740228305206e0bc42a481d680d71e9c5244045846e00bc03b8418806b0f141714013806a039c01a801d01220154098813906fe067486c800d1f7200d402a8013003a024409c837f033a4364014851b026208dc12f83cb04ca036c0d09039041e14942a68149008a166c3348221043a05fc0f3800300d632246178c3b048a320a035c1d900d61b3478381631c420d0c711404580aa036c35286071e721e844728c891d8a0d0c75d4035846e02440d0820f024a093c01a80550262030c1bf851b07220bec18f81b901c6009c081825f20720f2c09a82650aea021406481f70d4900d61278013046e02440d0820f0afa1444390819b0332038c13a827700de00d4178841f05d20d2434780e10e3e15d410140358afa01bc28880e31f22419418f803501a240fc4728e62806b068411b83cb046611bc1b3807f0089004e04881a1024a15f411b806d0cb2025c2c78595002600d4390819b00de039c127843505d20f2c18f846f1f7e01fc0f54035802608dc04881a1041e01b433482510ce2166c32c812500aa04c41bf8391006a231c13c817f01860a8c09c90390d32407451c80a9028a033c6178003191219140a940c38262015432c8237049e0bec18f80d11ff20cca009c23701220684107806d0cd209442cd8011049e004a01ac09100aa0dfc09882370342083c03686690b3609dc13982f304423eec01a81da80db08dc04881a1041e04942be86a50cb605c40a380c302fe01b408480dd04e60154098811b06fe146c0a0826501b640e418c4147846e02440d082f504fa0f147d0825122723e4412382770a92425418281d6818708dc04881a1041e1a940b8865b024a030c13b827301ba0154098811b06fe146c13280db027240e4303831881bb144439040c3846e02440d0820f0d4a05c4092857d0b4e042413a80c30a22064c0cd819900de037434780e10e3e0af41b28575028d037628882370342083c3528171083e14fc8328599005e03740c7831f1fa603ec1ba8e5b19e633e41228d2082e308dc41240c380aa0e4428d837f026208dc0d0820f0d4a099408d90d9027217840618375203a051669683431855046e09880550a3609940d082370cb60dfc44d8391049e0c7c17d8135004e43e42ba80850bc20322084c23704f200444258109071a3f9413282f900a9024609282370122068c04b820f0cd219c4128811b03e21f4c28d8311001e093c14181711132070c1e58263083605140dd869903ba0a5c557821306e62f220b8c125012207c414182370346083c338866904a2046c127851b062200a40da87d3012e08840d585a102fe09d413b84ef0c721a640b881d303520b7c66d41a9835208f400141a985c223442fb81a8847b3354286823d195630846588981195d08f61ef823d13e9074e04a8259203a000c0e98cda850708dc0d1820f0ce219a4128811b049e146c18887d305061a640f58170850715f4037851b0622003c11b81a3041e22641e581dc849f118c7cd41f1812208dc0d1820f0ce219a4128811b00aa0d547ef819903363f7c0bf82370346083c33481db9cc603ec72d8d55048a36520e9c245196905c647989b9119d046e0d182b300aa039e01780770875024611b81db012200bc09c80550faa08c41a2409183b6049404880550262146c18f80e30b3a15cc073827704e63eec08d823104fa0bfc87c90388237168c15b851b0b3a15d43a3817106222b3412786990526087a073c09100aa146c2ce85750e8e076c07185a3024a15f4676825106221a64073811b03a608540f8827905ae01b4369411b82362b320f8c1d3042a09e4369838d0d4a306a073c1250122015428d8ced04a20c4434c874701ce23cc47283290b6a3b3a073c375134e34c2048c1db0b46049428882e501ce3f7c2ce827504ee06640cd819309de15cc67682a11cce09440bf81f10d4a0374064809120720a0c0f5833111e50246064825101220d6c4da8a068123032419a809111e50cd606483310123396c1ba80910c8a34c2198c8ab0653236446a866711b90c663d08f3880f708dc1f4400180f60002115c22b00010c5e558800083db07b400042af855e0002063c0c70001063e0c7800086073e1c00043019eda00020a2c145000103d607a800085eb386c00042f385e60002178c6150001053e0a7800082a3054400042e39eba00020cec19d00010b5e1f78000859f0b5c000405f80be0002166cf8900010b067a68000855b2a3400042a590ae000214ec2ad00010936126800085332184000428d90e60002145c82300010a1e42d8000850b25d4000427f8a6a000213ec9fb000109be428800084d7295c00042678b4a000204bc0970001094670380008497382c00042439fa20002120c827000108ee22d80008473402c000423789520002118c487000108be2558000844f1a840004225895a0002092c125000108661d98000841f133c0004209899a00020f8c4cb000106ce26380008363131400041a3891600020d0c4890001067e00084cd041d05761188000806b05fc01a41499cba317c1a18e5a824f0004244853b1f4a13042e140919b5a356c0488ed482470adc38083aa82331614499409386b2024a07fc20b0366)) (q (ReplayFast.packedGroup 6 0x15aa00cc00f02fe08642b5400f801204c410c80f2801300a400c854d02fe003c004803d04320b22014c00f011e0be40bf8009007a006410c81a1026a037c1b2806900520e62047c00f001205fc0a3803d8a7e0d3c7ef82388013003c10c8009003200f40bf8221011e03ea034c17f044205d2004c00f0a7e00f400c817f00121592014c01320e100261a7821910ce08642898511069e0e4c16087fb049601a41b384fb01420fdc1b6817f0052088407d89f7130600241ed8129067d01a60bf90711f76420c110806901da1a92034c2270d2e400c092811c807b00640078219034205fc05980e30a7e16643fd84c1049604d4157803d20e23eec1a586a4807b086412587fb013a027c01e831f004e0abc0bf86a506962a9c13c403d8a260c5c157821904960b04235846d013e021c07486a500d2034c3498127007a03fc0e08223027209cc55d8317010e024449a89e9146a02d4242836e8123269c048842713de3d8c52341398272055449a8c05140105560aa8159140e301449d4159884e17c404841559412301449e4139916a23d41e188fb11d6109c2e04069914a0abc289817f0d4a034c081871300d1040e10f82d50065038e0598147001d02ce0d0800f0432027c04e82f9069e0e0401b801920e20b2201bc2371f360c7c07188de8033003c0d0817f006e04e417d88e901660e0404e8019046e0c7c46f401982fe04e447480b31e1a0e44007810300362c9c17b803f006e05547ce801907a20524117828f071d055610c85451cbd02ce0bf813911d2003c17c821901be0c7419080b281bf068409a85991e4d02ce0bf813911d2003c081801b164e412417d82f7007e08647ce8f6716e2049406f80cd038e02cc0d3811f02931a9421e40b3818a08341c581eb06b602cc25f85f111e9037e0d085510dce037c013413982fe003c10c8055020708640d0853f069e145c09a8365098206441664079839e073411c4067826a29740aa400f801e021403c400f82fe424c0bf800f00ce15140b181030292148c06d8ab512fd040e3a8800d1bc2040c121832704a1040e1c3909702fe3ebc53a810304422a5c15b887104f1019e0078faf00ce05643a0816720be03a409c834305ce060c1be8c4a82cf3ebc0bf8a75070e0e141bd8221056200cc54b8a9309ba0a440ce830f024a1a620acc067001e05fc01b82430a46010c0aa8a5d026a152413e885502fe3ebc10f803302ba0a5c16981b106f60fa4104832d00d5019e007817f0342019c0a48523008641240aa80db156a224c4bf8b8d0a92083c10f815d0d4905267d782c880cf05fc7d780cd0591003e00783850291003e0338e5f05d6003c104815880cf3ebc033852302e9019e3a8800d0032378411b8faf053e0c3c033828f042d058e28d826482a70d5c0b24151824a24ca0a3c21900a90516054854b026a09cc7cc4113844e044a0a0c3010606041a09cc74102f6100c64c8e3503023802035c8fb00d624ea096c6a5207619b454b411b845a3aaa089c07704220a2a082c5a3020a0a5466c40d989c23eda034c21b00d2260a058c2a90162188430d85b51391005602a80150261032e1578467164d02e609288b4815b06841cc40a9878e176c156408f98be061c72e407b80aa086403cc19f00a9019e1b28367026a0c8c013404d846e083a019c2210f92087a00bc0170066082475883391dc500ce1048ca0802f003c00b8c8700663ada00bc209001e32840198ee2801f003c00b80ad00f63ebc06581131c6604b4026811b02fe019c1298e6d01b6006c78682511ac633a419288551bc2417c2928db51a7602e4047825701b201e4054411b9f5e38cc5e28edb1d82040c047811b01d2100c6da411b87ee36d412b81330e36404c41b8d6282274194065c017010a3a5a007c017015a2f1400783b91d15003e43f8237053a003c0068fb909a2137418483e904a102b65f78b950a2a195a03dc01718ee325c28a853f00f6044c186407b8a2a2a445e28d251f820034187819d06f6321a00bcbc50a9e005c63b8a911922321c0568c9d186201ec0818faf011e315406583f7046e0afc12987b5187d01ee28f8877061a003c006887f09a201ea056cc8715222f14056808f0213040c2a4905f1f72003414e410383420dec0e440ad9922321c2a78bc51f5e315406583f7046e0afc12980ad187d032e0748403187d02b632180ca802f02b41a1854f1d6e005c1958843065638b482f887f10aa36c404783871a6e04cc0b78ce2802f0d0c75b8bdd178a08dc15f8df7030e040c11883c508de0dec00b8a7e820721ec7d78e2d07ee2f745e281a106f640e40478db104ae04cc38d9013106e357a056c54f0159037606e8ebe820304041e4838e81c300740798139071e005206ecc8d06723a92067c19d10a9032e2eb81de80db19641f4867680cb01940f78edf06823a5200ac06d002a3f02036c0cb10fe00741e28237046204e42378017061a003403640cb81960c2418584dd022604c2061c20501d1002e0618209019e14f400540cf8a7a030c1048ee8818714f475e8ea30672322a05cce331a7607a477540a98d6a1c640b34091992637e40c08e2e810b14fc017407f80de137428a8357005d01be20f853d04ee1592036c23102a204e400787b8808b0f14171804505fe094428f8231046e0bc418e831f01c609f405c90f907d2) (ReplayFast.packedGroup 6 0x2c0928933044e08bc11d881f048213b44d185bb0101003e479800b024a24cc05a82270626003c13a89fe801f2acc07887070e0a14a43628781089a0e6c20985a90c260a2a005ca2b005a28b4019800f005e03a400583f10bd234343f08f09002a25a413a809313fe034c5598932802b00cc0058a2b07e217a468680150fd21efc514802d145a078c79e89cd0b52082413540158016003c02a400b805e03a451481251266002c00a89fe801728a4019803d024a24cc13a89690aae23cc00582fd001e28ac0168a2d045e02d472e8d2d043e07ec8a7827310a6279c8248609058d00f60078a29005a28b4479803d024a09d44998969016a155c104822f103e39c48a78d3c807b00bc0748a2913fe0494499801588f600544f3827712d100be019802d145a28ac4798169050a27fc381812515ee24ca007c00b0066003c02283530069003e00789ff145203a40178125126611ec01cc27713cd00be00789ff12d2054400aca290c4200cc11888f314561e5c4d1802d145a11ec0788ab3021e279c381870504460adc1d1873f08d2097437189cc801f00cc0168a2d045e0b4434282751fae41742b2400b806628a40168a2d045e005403b802f0422021400781e513fe03a4310800a806f3ad41048ede8067049449988f31456288c0c589e714523e9c3f08f0904e62bdc4ff402d91e60494014c7a7126500964b5852712d1008e104800c802b0ee400a401d8432001a00dc3610751005e0be86f4801b003406e802300663afc76483431919003600e801b004a01940068be9192a3b7c19d8eab00523ba41dc837b070a0e1c7d7801719ce38c40c281330e321c747e39025027e01246fe8d39019e090a014cc9506763aac5f4802c801b0094006802900b20d0c19c8eac805300a4032802d803a0422014ca9b06862ff2006c02500ca006c016840301d208dc20f90370486200c05e801700523c740068faf0ea200dc16e8c9a806f0d0c7018ceb1c6e14240db87ac805300b4201832d005100b665383431de100a60148343194a31346198061028500a67778e0319d635940db8142804b00a401680e701d2009403b8ee8805b00a400d840101ce03a2014c08501ce01dc08d80e8803736bc00d8219005236dc01680851b5100b66d7801b0432310419c8db2805336cc6d7801b043200f200dcc411b6600e46db8daf0052024c6d48d49005a00dc01f8d790486148c02182f5003636f427f86490fbe05fc0c28157028a363a00dc0391b6e36bc0148037012600fc6bc824301520bd402181b11a9236cc58a8b1900360c9c1f490a504ea363c31e8f99073a150c12a83a0807f00e46db8daf005200dc3098d49005a36a4027852b1b6600fc58b8503030e135c01586490d9a1cf46de8d831b1e0c6c1fb90a4807f36cc01c8db7007b0d0c6204039988236bc1dc8da31b5e0d4c6d28db306a2066c01c80370a7a3e5c6de899707b61d4c3c480d90aca08d428b83f71af218f40c082691b1d00de01b8da8807336bc1a98da500620d446d4804f1b6629dc0158dbd0d9a3e5c6c18dcf1b7d00de6df841f004a03a2019cfc11a4a00341338a6a80533104019834d1b4a36cc01483f7037a3522014c0291b7e1524620834d1b4a36cc8388f9d1b1e011c0c2877b1a9100ce1a18db280530d446db834d1b4a36cc3238db300ea3522012c40b07fe36ca010c8951a61006611b82a4800f0024270817f01b204c416d82fb0032001c0ba81a100be41c47dd89430319001e00484e102fe0b6c17d80d90262197427784e90342087c11081a5000e025c15d8b27015e16fc2ff812d0702027401b907120fe29d43698278800f0024270817f05b60bec06c81310342001c02690710041001e0d0817f043e002406c81310cba138435281b3059241c44a181fd000d006600484e102fe0b6c17d84ef09d223a48248025043e238c55a81bf062a2e3400c8f130549009600484e102fe0b6c82488e901b204c401f82fb09d22a0c5938149045e08fc152907f1b1a05fc00480d90262138416d803f09d241244748b27029208fc83f838b1fda0d6a00cc4e1034201e455a80cd039641241cc846d14e5003e11787d680130024014821902a600a410c80090262003c0bf904904e60024007852302fe23a40148019007a086406f904900fe019c2a0853d0a7600e401984eb03d60dcc0128e7680730024014821903420494007852302fe23a400c803d01be412403f806705b200e40668b8d041e048c789406781d2150429e853b02fe040c102403d8052003c0bf90490a4608640048ab5026201bc0749095040900ee1178c4480730b54007817f209209cc29180290432002401c80e90c82081201cd095083d0066014800f02fe23a482480430a4608640928009019209cc0d281310076006401c819700d2081c033857b007901a60bf8379041500e60d281a10732078423681ff0eed00660148219024a0324007817f11d24124139803b001204c406685990026166c29d857b01d23d847898136801f003c0048019005201a40d0804d01d20a9411781530a2a05fc2b281f50a7a023c11080af007225dc0c0829a811f05fc0a9851503ea2bea034c009005202ac007801902a614540bf909506f201a40a9851502fe425410f822102ba1a94065807f025603a2034c1530a2a05fc2b2803d88c6030a014c00f02fe))) (q (q (ReplayFast.packedGroup 6 0x18403281111a4e33fc05d80f1080641c46998d130d1a01a469785ad003a30ac0b0803105121c62010c061001601bc10c8035044e01940888013008a007403a80550582054c1af8313010614a404e8d271856012c53b8021222101d600482f90222007410c8045002601940b8824f0e7604d455b80c91a6224dc13b80f680df002401a822700c2002c104809907620edc07480110026011451a8a01056a12140368079134a1c0c37b8f0b021a1d5404389e9072e036c0544035806a0186030808100ea1b7413d806e80a3002402880e8813b0824695409980ca34ac01f811f0131016600483af006d00b604a821905ee00b453482ed01a100fe0f980088053082401480a702c900a6004809f164e166c11382090702220c01483e700b201f4024809d01d20a5c2b5821100ee0ec45ef803f17ce09d4058406f8dee01ba004c1250011006e2d8865506c212747808f930f1a3d2c202801a815b2a940a680e481530adc13b8a96814f021402a40a5825609b200cc5f50031028e5178018805300a408040a187c2006204ec02901c102660148194812b00a41524093868e0062048ca390031023e1ba8018811b035c00c408985020062040c611003101f601483e880f7075400c407995ee006203acd01003101ce537801880e3208400c406f8ace0062036c797003101ae885801880d33fd400c406780521072032c0b50031018e05b801880c3025400c405f8fba006202dc029041d0026004893b00b60aec02f8a2900d620f414389d480bf0b3c035405b801226ac03589b9044e00d6006800a80671e9c00c40099276291c00c815b001600d4019806b00b228cc0c589ef04e6281c57b87030dee3c2c35d91471a1a021c2be85e91bea08fc004897080b3008c0224035803203a40ad800b004600d45038ab301e21c0c6d58063021628ca01ac01902b6002c01180e9006a01ac095862b001209d44b84035803200a40ad800b006a0b440b9803d1466062c13989ee806b00a400c815b0016068401186a5041d00ce00c8a470f2e26aa00cc0330b6200d447b88fb0f5600cc01a88f7093e16c400c88f30fee1b1400d87f906c2195409288b5090624742038744806b00a40198655003223cc09288b50906129c1b085b121ba1fcc3fb86b70d8a0f04046801a806723fc01a88f7093a006447988fb006623f4240865306c20ad4423842f00e21f8417588f50f1a0f041714035803223cc47d803311fa12043298361108e10bc3f0825b05d600644798361006a23d41ec878d024a129445a4033813223d4019824d01d100ce113805b0066016202dc8b5013223d402d88e1003223cc4dc847b119e08ec4754059919e00644dc88f2809f089c65c404d805206841468097044e01341c2837b00d90136089807a8093009c2f3807d03d900fe0d2816b042a082a016c1a104320bdc3fd80c0801b00a40064019824a013c47f801911ee23ec30d849f0caa22d40168c7d0fe61fd43fc87810e122ab402488f5078611fc37e803f0d6d012602480ab00b10126024801911ee013c47f805911f622d463e87f50f020134352861b093e0c4c37e88f505ee0bb400482aa80b3013c47f801911ee23ec09280f911690136014804f11fe006447b88fb0c360a941d885b101dd0036152800c8033016402780190d4a012409288b5009e23fc02c804d0012230c13888e121ba1fcc37b905303f223d202cc0110091013e024804f002201240278cb9044e23f401e82731575014601483af032a0ec40b98228809f012413a80290092230c00481d10c56031c47e865301b213a447d855711ee0684027821906ba0bac17b88f5084e0f0c1f9847d17b23b741f185dd01fa1de2027c3b1064a08a2026c029079618b420e404981720124011c2190045012647582c3009223fc04b88fd11f6013447b871101e22ab409788f4809b012447f809711fa121432988fb0026011447a817907e63e9c78a87e10fce1fac36186c70d76021c056835f094a1e341eb82771b76230a024c125094623ac16285b10d021a243fc87090fe61bdc45a8051147e03a402486a5009a23d40bc847f05720824009827f008617fc043800917da230c09d88ce809b0824022404980320032020c02900820e3c0514043834208aa01fc4a301a900f610c8526807308640524033834605b2017c1a30e4d00b645a82cb11fd00a61178225005208dc074849308be114c22e893b127e186c32a85b101ea1a0c1d884270fe61fdc3fc89350d8a0e8c017893d126608640a782f7005a219a017c48306c2006c1fc8744805b166c1374029829602d40d981b1046e03a469a858b046e03a41248552802b09cc505400f86a20212005c8f30016003c04b8125005228b2007c00f12d204944998015145a0b2c0d78a28802b003c0058227002a002c11388f312d2068c14c83ad1346029c16f822104c204f44f34015845e25a447982d105aa047c4ff89cd043e05dc0c4400f87720054074849d001d005600581251266082400a824d1972288c51489ff103600e200ac15f11e5003e007802d1459003e005822f044e003c0178093006627fc11d881f0482005403982fd028100ce09289330066288c3888a288067002c092893315661c1439f805b13ce2274514402f91e6002c0928933016a089c0d18a8b145200544ff81150112288c02d89e6802b) (ReplayFast.packedGroup 5 0x17a452a82c0800b002400080e9002a00b449a84271fd5000e0048001002a00142138125126a000c04b800b0c8a007c686803d0fd61b1c0398932803f000449e400b800200240018097000a109c0928935002a0fdc645800b003e00841b682f7015629a4746803105de1d5c36a802b008e3e72010c02103363992010c00100a6245c04d8912803f00540bf80071cca087c0ae82010b7a0de4048889f1f39002e0008009000a109c0928935002a08c402d8bcf024200e40054003800200240028427024a24d400a823100b60484352802d003e2f3c001800b80aa3b1c17586491b5a3b541fd83fd00fa0d7c0008bd1001602842418376800700040048005084e049449a8015003e322c0528dad20ca012c1538e8d02fe06644198002803f002400080198c3624fa002c125000a03a400c8001179e005400e8097003e03ac0ae82d50b7601140098be3004e00848a780c51fa602b40f68104804f00040228935014600960048001038a24f2010c001001202fc2d38ed4803f03240478d32803b000449f40198012000400280e90c8e191400c893f0b52025c0ae80c9008a023c6968d310e56169c13b8fd6803300240008647127e025c022893d126a042c8834005801203a400c8125008a001432385b1000224bc1398423150d00162d880010d023b442e28dad000a1bc438e8c8b1da239940fe8e27203e3d4200cc12500120004340861d058a011434387f30dee0fb413b8a86802b00540428077014900560048019008a005200cc0090002049449a83b7007d005607483b1007d00060308035024200cc005801d0d4a000400a80e90022282c1618019135e166c59382090052010a00ac009076206b402c808504123a7a000c009006a00743528061001600cc0328219002a000404e8d271592007c0748427005a28da00fc065094a004c0228153058228dc189835f08fe0f5438b401580c2002c10c8035003a1a94019812100ca0bdc17d8a3708fe017c4d7859b164e0054074802100ae012400f83cd0082010a010cbe3063e041c03f8130802b00243a18711002a27ca00ec00900c2002c01a812100ca1294113806f04320084074801d05ee0be40138427146a01b44d2803b1a1a1f843f38f090d8601e408b8a01080609d485580248077002421380650c8a24dc324803b01764194696403b8222032408f82731402043c0788223160a3ca2013c00900ca34ac6d5811f01e2017475d802702fe155c01d8036804f002449b80f7004e09c4500405d9f161cac83f80a4804f002449b80f70be209c4504401d80ca000400e809c800308640888d990d320004013805d02a5007600484270432)) (q (ReplayFast.packedGroup 4 0x40058003000a24f400680090412005401e89350316249c01280870eda001c48840098002001449e806d1231001600480010016001400182d5044e0eb404a8927009a014449a804f103624ba005c001000a000c16a8933065e0a6418340038002000c49980a1123e0014197822700f619e436e89190ece00bc2be80928007000448f85b500c60034064809d004634bc83b8002800b002400080050016003c10c801d0c3603a430e86550c2624bc49984a304fa019c13989350782022c543400f800224fc0048001000a187430d80e9002224ba005c0090002001400e861d001603a43098045126a24bc03383c1000609cc1f28926801700240008019000b000449f8005014224cc24183ed137202347a58919123e1fcc10a86f70ece0224873888b124d00160048001000a24fc10c83af1ea1001600080050026005449f800f002e002c352893d012a046476640178002011449a847f1232005c035400f80063af2005c0150af6004c02282bb04fe42fc13985db0c1a041c2898054800b00040028933090624fc07483ed00361bd40448277124d001600480e9000a08641d783b1006e06b400780771d5100160048001034224fc074849f0caa005402d86a5005a24d423f83c3084e00142d487ab0fe61bdc26986b700e20d7c48c8b270b36) (ReplayFast.packedGroup 0 0x24a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28571 : (runProg 6 (evenMask 217) (s28571,get4 s28571 0) p28571).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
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
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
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
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 58] [60] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6655 := (m.poolC false [51, 53] [60] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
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
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h32 h39 h40 h56 h64 h72 h76 h80 h92 h96 h103 h108 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s28571 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4005 u32 32) u72 72) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1184,(R (R Z5656 u32 32) u96 96),Z1184,Z1184⟩,⟨Z2198,Z6676,Z2198,Z2198⟩,⟨Z2989,Z7555,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4549 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1474 29),(R Z5992 u68 68),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2337 45),(R (R Z6855 u64 64) u68 68),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3211,(R Z7734 u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4865 u72 72) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1754,(R Z6254 u75 75),Z1754,Z1754⟩,⟨(R u49 Z2525 49),(R (R Z7061 u75 75) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3460⟩,⟨⟨Z992,Z5388,Z992,Z992⟩,⟨Z1957,(R Z6488 u24 24),Z1957,Z1957⟩,⟨(R u56 Z2737 56),(R (R Z7324 u40 40) u75 75),(R u56 Z2737 56),(R u56 Z2737 56)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4229,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1253 u72 72) u96 96) u120 120),(R (R Z5716 u32 32) u96 96),(R (R (R Z1253 u72 72) u96 96) u120 120),(R (R (R Z1253 u72 72) u96 96) u120 120)⟩,⟨(R (R Z2240 u75 75) u108 108),(R (R Z6714 u68 68) u74 74),(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z3009,(R (R Z7605 u40 40) u108 108),Z3009,Z3009⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4649,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1496 93),(R Z6034 u74 74),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2395 45),(R (R Z6877 u64 64) u68 68),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3293,(R Z7770 u40 40),Z3293,Z3293⟩⟩,⟨⟨(R u80 Z759 80),(R Z5232 u124 124),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1801,Z6362,Z1801,Z1801⟩,⟨(R u113 Z2557 113),(R Z7115 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3510⟩,⟨⟨(R u29 Z1044 29),(R (R Z5454 u32 32) u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z1990 39),Z6564,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R Z2783 u120 120),(R (R Z7341 u24 24) u75 75),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4425 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1330 u28 28),(R (R (R Z5744 u32 32) u96 96) u124 124),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 Z2298 45),(R (R (R Z6778 u64 64) u68 68) u75 75),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3051,(R (R Z7644 u24 24) u40 40),Z3051,Z3051⟩⟩,⟨⟨Z343,(R Z4787 u72 72),Z343,Z343⟩,⟨(R u29 Z1564 29),Z6114,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z6973 u24 24),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3331,(R Z7803 u40 40),Z3331,Z3331⟩⟩,⟨⟨Z907,Z5283,Z907,Z907⟩,⟨Z1834,(R Z6418 u40 40),Z1834,Z1834⟩,⟨(R u113 Z2605 113),(R Z7169 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3577⟩,⟨⟨Z1124,(R (R Z5510 u32 32) u96 96),Z1124,Z1124⟩,⟨Z2083,(R Z6606 u40 40),Z2083,Z2083⟩,⟨(R Z2835 u120 120),(R Z7489 u24 24),(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3830⟩⟩,⟨⟨⟨Z147,(R (R Z4527 u32 32) u96 96),Z147,Z147⟩,⟨(R u92 Z1388 92),(R Z5844 u124 124),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2320 109),(R (R (R Z6822 u24 24) u68 68) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3158,(R (R Z7663 u24 24) u40 40),Z3158,Z3158⟩⟩,⟨⟨(R u14 Z465 14),(R (R (R Z4827 u32 32) u72 72) u96 96),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6194 u74 74),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2508 113),(R Z7016 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3395,(R Z7825 u108 108),Z3395,Z3395⟩⟩,⟨⟨Z958,Z5350,Z958,Z958⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6462 u24 24) u40 40),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2670,(R (R (R Z7277 u64 64) u74 74) u108 108),Z2670,Z2670⟩,Z3651⟩,⟨⟨Z1145,(R Z5585 u124 124),Z1145,Z1145⟩,⟨Z2156,(R Z6640 u108 108),Z2156,Z2156⟩,⟨(R u113 Z2933 113),(R Z7531 u40 40),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4012 u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1195,(R (R Z5661 u32 32) u96 96),Z1195,Z1195⟩,⟨Z2205,Z6684,Z2205,Z2205⟩,⟨(R Z2994 u124 124),(R Z7565 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u14 Z249 14),Z4556,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u93 Z1484 93),(R (R Z6002 u68 68) u108 108),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2357 109),(R (R Z6860 u40 40) u68 68),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3235 u64 64),(R Z7742 u40 40),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z4901 u72 72) u124 124),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1759,(R Z6270 u75 75),Z1759,Z1759⟩,⟨(R u49 Z2529 49),(R (R Z7067 u64 64) u75 75),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3465⟩,⟨⟨(R (R Z1011 u24 24) u28 28),Z5401,(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨Z1965,(R Z6538 u40 40),Z1965,Z1965⟩,⟨(R u56 Z2750 56),(R Z7328 u75 75),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3729⟩⟩,⟨⟨⟨Z35,(R (R Z4270 u32 32) u96 96),Z35,Z35⟩,⟨(R u93 Z1281 93),(R (R (R Z5722 u32 32) u96 96) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2247,(R (R Z6736 u24 24) u68 68),Z2247,Z2247⟩,⟨Z3037,(R (R Z7611 u40 40) u64 64),Z3037,Z3037⟩⟩,⟨⟨(R Z298 u78 78),Z4689,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1500,(R Z6054 u24 24),Z1500,Z1500⟩,⟨(R u109 Z2409 109),(R Z6900 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z7780 u108 108),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨Z830,Z5240,Z830,Z830⟩,⟨(R Z1814 u103 103),(R Z6372 u40 40),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2577 49),(R Z7137 u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3536⟩,⟨⟨(R u93 Z1077 93),(R (R Z5459 u32 32) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u39 Z1998 39) u40 40),(R Z6572 u40 40),(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨Z2787,(R (R Z7369 u64 64) u75 75),Z2787,Z2787⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4452,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u92 Z1344 92),(R (R (R Z5751 u32 32) u96 96) u124 124),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u45 Z2303 45),(R Z6801 u68 68),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3066,(R Z7650 u24 24),Z3066,Z3066⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4796 u72 72) u124 124),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1568 29),(R Z6139 u40 40),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2476 80),(R Z6980 u24 24),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3339,(R (R Z7807 u40 40) u64 64),Z3339,Z3339⟩⟩,⟨⟨Z922,(R Z5304 u124 124),Z922,Z922⟩,⟨(R Z1843 u40 40),Z6428,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2615 113),(R (R (R Z7187 u64 64) u74 74) u75 75),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3596⟩,⟨⟨Z1131,Z5531,Z1131,Z1131⟩,⟨(R u109 Z2116 109),(R Z6614 u40 40),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2839 u103 103),(R Z7500 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3847⟩⟩,⟨⟨⟨Z160,(R (R Z4531 u32 32) u96 96),Z160,Z160⟩,⟨(R u92 Z1395 92),(R Z5861 u124 124),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2324 109),(R (R Z6826 u24 24) u68 68),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3195,(R (R Z7671 u24 24) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R Z483 u12 12),(R Z4836 u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6210 u74 74),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2512 113),Z7022,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3417,(R (R Z7832 u64 64) u108 108),Z3417,Z3417⟩⟩,⟨⟨Z967,(R (R Z5364 u32 32) u96 96),Z967,Z967⟩,⟨(R u109 Z1917 109),(R (R Z6468 u24 24) u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2678 u124 124),(R (R Z7292 u64 64) u74 74),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3675⟩,⟨⟨Z1167,(R (R Z5601 u32 32) u96 96),Z1167,Z1167⟩,⟨Z2179,(R (R Z6650 u64 64) u108 108),Z2179,Z2179⟩,⟨Z2946,(R Z7540 u40 40),Z2946,Z2946⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4032 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1199,Z5692,Z1199,Z1199⟩,⟨Z2212,Z6692,Z2212,Z2212⟩,⟨(R Z2998 u124 124),(R (R Z7570 u24 24) u40 40),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u14 Z258 14),Z4572,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u93 Z1488 93),(R Z6012 u68 68),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2363 109),(R (R Z6864 u68 68) u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3245,(R Z7748 u108 108),Z3245,Z3245⟩⟩,⟨⟨Z724,(R (R Z5197 u32 32) u96 96),Z724,Z724⟩,⟨Z1763,(R Z6282 u75 75),Z1763,Z1763⟩,⟨(R u113 Z2549 113),(R Z7095 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3493⟩,⟨⟨Z1022,(R (R Z5420 u32 32) u96 96),Z1022,Z1022⟩,⟨Z1969,Z6546,Z1969,Z1969⟩,⟨Z2769,(R (R Z7333 u24 24) u75 75),Z2769,Z2769⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4325 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1293 93),(R (R Z5733 u32 32) u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2254,(R (R Z6759 u68 68) u74 74),Z2254,Z2254⟩,⟨Z3043,(R (R Z7617 u64 64) u108 108),Z3043,Z3043⟩⟩,⟨⟨(R u39 Z307 39),(R Z4769 u72 72),(R u39 Z307 39),(R u39 Z307 39)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z6072 u40 40),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2421 109),(R Z6915 u74 74),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3318,(R Z7790 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5258 u32 32) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1820,Z6394,Z1820,Z1820⟩,⟨(R u49 Z2587 49),(R Z7149 u40 40),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3543⟩,⟨⟨Z1095,Z5466,Z1095,Z1095⟩,⟨(R (R u39 Z2002 39) u40 40),Z6584,(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R (R Z7378 u75 75) u108 108),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4514 u32 32) u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1360,Z5772,Z1360,Z1360⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z6810 u40 40) u68 68),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7655 u24 24),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R (R Z4810 u72 72) u124 124),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1592 93),Z6156,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2490 49),(R Z7000 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3355,(R Z7813 u40 40),Z3355,Z3355⟩⟩,⟨⟨Z930,Z5317,Z930,Z930⟩,⟨Z1850,Z6440,Z1850,Z1850⟩,⟨(R u56 Z2633 56),(R (R Z7228 u24 24) u74 74),(R u56 Z2633 56),(R u56 Z2633 56)⟩,Z3633⟩,⟨⟨Z1135,(R (R Z5536 u32 32) u96 96),Z1135,Z1135⟩,⟨Z2133,(R Z6623 u40 40),Z2133,Z2133⟩,⟨(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R Z7505 u24 24) u108 108),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩,Z3857⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4535 u32 32) u96 96),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u92 Z1441 92),(R (R Z5962 u68 68) u74 74),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨Z2329,(R (R Z6840 u40 40) u68 68),Z2329,Z2329⟩,⟨Z3199,(R (R Z7677 u24 24) u64 64),Z3199,Z3199⟩⟩,⟨⟨Z531,(R (R (R Z4849 u32 32) u72 72) u96 96),Z531,Z531⟩,⟨Z1735,(R Z6222 u74 74),Z1735,Z1735⟩,⟨(R u113 Z2516 113),(R (R Z7037 u74 74) u75 75),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3428,(R Z7842 u64 64),Z3428,Z3428⟩⟩,⟨⟨Z972,(R (R (R Z5370 u32 32) u96 96) u124 124),Z972,Z972⟩,⟨Z1941,(R Z6474 u24 24),Z1941,Z1941⟩,⟨(R u113 Z2708 113),(R (R Z7312 u40 40) u75 75),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3683⟩,⟨⟨(R Z1172 u24 24),(R (R Z5606 u32 32) u96 96),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R Z2186 u74 74) u108 108),Z6658,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z2958,(R Z7544 u40 40),Z2958,Z2958⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4210 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1249 u96 96) u120 120),(R (R Z5711 u32 32) u96 96),(R (R Z1249 u96 96) u120 120),(R (R Z1249 u96 96) u120 120)⟩,⟨(R Z2236 u108 108),Z6704,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3003,(R Z7575 u24 24),Z3003,Z3003⟩⟩,⟨⟨(R u14 Z267 14),Z4602,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1492 93),(R Z6024 u68 68),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2385 45),(R Z6872 u68 68),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3259,(R Z7758 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5211 u32 32) u96 96),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u39 Z1783 39),(R (R Z6292 u64 64) u75 75),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2553 113),(R (R Z7110 u24 24) u40 40),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3500⟩,⟨⟨(R u92 Z1030 92),Z5442,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1974,Z6556,Z1974,Z1974⟩,⟨Z2779,(R (R Z7337 u24 24) u75 75),Z2779,Z2779⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4336,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1315,(R (R Z5738 u32 32) u96 96),Z1315,Z1315⟩,⟨(R Z2265 u12 12),(R (R (R Z6767 u24 24) u68 68) u75 75),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R Z3047 u124 124),Z7625,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u39 Z315 39),(R (R Z4781 u72 72) u124 124),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u93 Z1533 93),Z6090,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z6951 u40 40),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3325,(R (R Z7799 u40 40) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5263 u32 32) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1827,(R Z6404 u24 24),Z1827,Z1827⟩,⟨(R u49 Z2591 49),(R (R Z7157 u64 64) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3570⟩,⟨⟨(R Z1116 u24 24),Z5488,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z6598 u64 64),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u39 Z2807 39),(R Z7390 u75 75),(R u39 Z2807 39),(R u39 Z2807 39)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4519 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1382 u28 28),Z5801,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2316 109),(R (R Z6817 u64 64) u68 68),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7659 u24 24) u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4819 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1604 u96 96),(R Z6178 u74 74),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u49 Z2498 49),(R Z7011 u40 40),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3382,(R (R Z7817 u40 40) u64 64),Z3382,Z3382⟩⟩,⟨⟨Z934,(R (R Z5329 u32 32) u96 96),Z934,Z934⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z6454 u24 24),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u56 Z2647 56),(R (R (R Z7265 u40 40) u74 74) u108 108),(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3642⟩,⟨⟨Z1140,(R (R Z5541 u32 32) u96 96),Z1140,Z1140⟩,⟨Z2145,(R Z6630 u108 108),Z2145,Z2145⟩,⟨Z2916,(R Z7509 u24 24),Z2916,Z2916⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z4544 u32 32) u96 96) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R u92 Z1461 92) u96 96) u124 124),(R (R Z5982 u24 24) u68 68),(R (R (R u92 Z1461 92) u96 96) u124 124),(R (R (R u92 Z1461 92) u96 96) u124 124)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6847 u64 64) u68 68),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3206,(R (R Z7684 u24 24) u64 64),Z3206,Z3206⟩⟩,⟨⟨(R Z535 u12 12),(R (R (R Z4854 u32 32) u72 72) u96 96),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1750,(R Z6242 u75 75),Z1750,Z1750⟩,⟨(R u113 Z2521 113),(R (R Z7056 u24 24) u75 75),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3454⟩,⟨⟨Z985,(R Z5379 u124 124),Z985,Z985⟩,⟨(R Z1948 u40 40),(R Z6482 u24 24),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2720 113),(R (R Z7319 u64 64) u75 75),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3707⟩,⟨⟨Z1179,Z5636,Z1179,Z1179⟩,⟨Z2191,Z6666,Z2191,Z2191⟩,⟨Z2965,(R Z7549 u108 108),Z2965,Z2965⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4006 u32 32) u72 72) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1190,(R (R Z5657 u32 32) u96 96),Z1190,Z1190⟩,⟨Z2199,Z6680,Z2199,Z2199⟩,⟨Z2990,(R Z7556 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4550 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1476 29),(R Z5996 u68 68),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R (R Z6856 u40 40) u68 68) u108 108),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R Z3232 u64 64),Z7735,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4873 u72 72) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1755,(R Z6256 u75 75),Z1755,Z1755⟩,⟨(R u49 Z2526 49),(R Z7062 u75 75),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3462⟩,⟨⟨Z993,Z5389,Z993,Z993⟩,⟨Z1960,(R (R Z6490 u24 24) u64 64),Z1960,Z1960⟩,⟨(R u56 Z2745 56),(R (R Z7325 u75 75) u108 108),(R u56 Z2745 56),(R u56 Z2745 56)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4248,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1254,(R (R Z5718 u32 32) u96 96),Z1254,Z1254⟩,⟨(R Z2241 u75 75),(R (R Z6719 u24 24) u68 68),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3018,(R Z7606 u40 40),Z3018,Z3018⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4652,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u93 Z1497 93),(R Z6036 u74 74),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z6880 u64 64) u68 68),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨(R (R Z3311 u120 120) u124 124),(R Z7774 u40 40),(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨(R Z776 u75 75),Z5233,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1811,Z6366,Z1811,Z1811⟩,⟨(R u113 Z2558 113),(R Z7116 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3527⟩,⟨⟨(R u29 Z1050 29),(R (R Z5455 u32 32) u96 96),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u39 Z1993 39),(R Z6566 u64 64),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R Z2784 u120 120),(R (R (R Z7342 u24 24) u64 64) u75 75),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4426 u32 32) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u92 Z1335 92),(R (R Z5745 u32 32) u96 96),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u45 Z2299 45),(R (R Z6794 u24 24) u68 68),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3054,(R Z7647 u24 24),Z3054,Z3054⟩⟩,⟨⟨(R Z347 u72 72),(R (R (R Z4788 u32 32) u72 72) u96 96),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1565 29),(R Z6122 u24 24),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2469,(R (R Z6974 u24 24) u40 40),Z2469,Z2469⟩,⟨Z3333,(R Z7804 u40 40),Z3333,Z3333⟩⟩,⟨⟨Z908,Z5292,Z908,Z908⟩,⟨Z1838,(R Z6420 u40 40),Z1838,Z1838⟩,⟨(R u113 Z2612 113),(R Z7171 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3589⟩,⟨⟨Z1125,Z5514,Z1125,Z1125⟩,⟨(R u45 Z2084 45),(R Z6608 u40 40),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7493 u40 40),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z3831⟩⟩,⟨⟨⟨Z148,(R (R Z4528 u32 32) u96 96),Z148,Z148⟩,⟨(R u92 Z1390 92),(R Z5851 u124 124),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u109 Z2321 109),(R (R Z6823 u24 24) u68 68),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3181 u64 64),(R (R Z7664 u24 24) u40 40),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u14 Z466 14),(R Z4829 u72 72),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6200 u74 74),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2509 113),(R Z7017 u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3399,(R (R Z7826 u64 64) u108 108),Z3399,Z3399⟩⟩,⟨⟨Z959,(R (R Z5352 u32 32) u96 96),Z959,Z959⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z6464 u24 24) u40 40),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7278 u74 74),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,Z3654⟩,⟨⟨Z1146,(R (R Z5587 u32 32) u96 96),Z1146,Z1146⟩,⟨Z2157,(R Z6642 u108 108),Z2157,Z2157⟩,⟨(R u113 Z2934 113),(R Z7532 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4016 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1196,(R (R Z5662 u32 32) u96 96),Z1196,Z1196⟩,⟨Z2209,(R Z6686 u64 64),Z2209,Z2209⟩,⟨(R Z2995 u124 124),(R Z7566 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u14 Z255 14),Z4564,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1485 93),(R (R Z6004 u68 68) u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2358 109),(R (R Z6861 u40 40) u68 68),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3237,(R Z7743 u40 40),Z3237,Z3237⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4902 u72 72) u124 124),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1760,(R Z6272 u75 75),Z1760,Z1760⟩,⟨(R u49 Z2530 49),(R Z7083 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3467⟩,⟨⟨Z1016,(R Z5405 u124 124),Z1016,Z1016⟩,⟨Z1966,(R Z6540 u40 40),Z1966,Z1966⟩,⟨Z2754,(R Z7329 u75 75),Z2754,Z2754⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4274,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1286 93),(R (R Z5723 u32 32) u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2248,(R (R Z6740 u40 40) u68 68),Z2248,Z2248⟩,⟨Z3038,(R Z7612 u108 108),Z3038,Z3038⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4702,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u29 Z1505 29),(R Z6056 u24 24),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2411 109),(R (R Z6901 u74 74) u75 75),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R Z7781 u64 64) u108 108),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5244 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1815,(R Z6374 u108 108),Z1815,Z1815⟩,⟨(R u49 Z2578 49),(R (R Z7145 u40 40) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3538⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z5461 u32 32) u96 96) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u39 Z1999 39) u40 40),(R Z6576 u108 108),(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨(R u56 (R u39 Z2790 39) 56),(R (R (R Z7370 u40 40) u75 75) u108 108),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4470 u32 32) u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u92 Z1346 92),(R (R Z5752 u32 32) u96 96),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u45 Z2304 45),(R Z6804 u68 68),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7651 u24 24) u64 64),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4798 u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1569 29),(R Z6142 u108 108),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2477 80),(R (R Z6981 u24 24) u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3341,(R Z7810 u40 40),Z3341,Z3341⟩⟩,⟨⟨Z926,(R Z5310 u124 124),Z926,Z926⟩,⟨(R Z1844 u40 40),Z6432,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2616 113),(R (R Z7203 u24 24) u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3613⟩,⟨⟨Z1132,(R (R Z5532 u32 32) u96 96),Z1132,Z1132⟩,⟨(R u109 Z2121 109),(R Z6616 u40 40),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u56 Z2841 56),(R Z7502 u24 24),(R u56 Z2841 56),(R u56 Z2841 56)⟩,Z3848⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4532 u32 32) u96 96),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1401,(R Z5866 u124 124),Z1401,Z1401⟩,⟨(R u109 Z2325 109),(R (R Z6827 u24 24) u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3196,(R (R (R Z7672 u24 24) u64 64) u108 108),Z3196,Z3196⟩⟩,⟨⟨Z524,(R (R (R Z4838 u32 32) u72 72) u96 96),Z524,Z524⟩,⟨Z1712,(R Z6212 u74 74),Z1712,Z1712⟩,⟨(R u113 Z2513 113),(R Z7026 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3422,Z7833,Z3422,Z3422⟩⟩,⟨⟨Z968,(R (R Z5366 u32 32) u96 96),Z968,Z968⟩,⟨(R Z1920 u103 103),(R Z6470 u24 24),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7307 u75 75),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩,Z3677⟩,⟨⟨(R Z1169 u24 24),(R (R Z5602 u32 32) u96 96),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z2183 u108 108),(R (R Z6652 u64 64) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2947,(R Z7541 u40 40),Z2947,Z2947⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4040 u72 72) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1200,(R Z5699 u124 124),Z1200,Z1200⟩,⟨Z2215,Z6694,Z2215,Z2215⟩,⟨Z2999,(R (R Z7571 u24 24) u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u14 Z261 14),Z4588,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1489 93),(R Z6016 u68 68),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2382,(R (R Z6866 u68 68) u108 108),Z2382,Z2382⟩,⟨Z3246,(R Z7749 u108 108),Z3246,Z3246⟩⟩,⟨⟨Z741,Z5199,Z741,Z741⟩,⟨Z1765,(R Z6286 u75 75),Z1765,Z1765⟩,⟨(R u113 Z2550 113),(R Z7099 u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3495⟩,⟨⟨(R u92 Z1024 92),(R (R Z5432 u32 32) u96 96),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1971,Z6548,Z1971,Z1971⟩,⟨Z2770,(R (R Z7334 u24 24) u75 75),Z2770,Z2770⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4326 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1299 93),(R (R (R Z5735 u32 32) u96 96) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2256,(R (R (R Z6763 u64 64) u68 68) u74 74),Z2256,Z2256⟩,⟨Z3044,Z7618,Z3044,Z3044⟩⟩,⟨⟨Z308,(R Z4770 u72 72),Z308,Z308⟩,⟨(R u29 Z1509 29),(R Z6074 u108 108),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2424 109),(R (R Z6920 u24 24) u75 75),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3319,(R Z7796 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5259 u32 32) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1821,(R Z6398 u64 64),Z1821,Z1821⟩,⟨(R u49 Z2588 49),(R Z7150 u40 40),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3563⟩,⟨⟨Z1102,Z5474,Z1102,Z1102⟩,⟨Z2067,Z6588,Z2067,Z2067⟩,⟨(R u56 Z2796 56),(R (R (R Z7382 u64 64) u75 75) u108 108),(R u56 Z2796 56),(R u56 Z2796 56)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4515 u32 32) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1377,Z5773,Z1377,Z1377⟩,⟨(R u109 Z2313 109),(R (R Z6811 u68 68) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7656 u24 24),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R Z4812 u72 72),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1593 93),Z6158,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2492 49),Z7003,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3357,(R (R Z7814 u40 40) u64 64),Z3357,Z3357⟩⟩,⟨⟨Z931,Z5320,Z931,Z931⟩,⟨Z1856,Z6442,Z1856,Z1856⟩,⟨(R u56 Z2639 56),(R (R Z7229 u24 24) u74 74),(R u56 Z2639 56),(R u56 Z2639 56)⟩,Z3637⟩,⟨⟨Z1136,(R (R Z5537 u32 32) u96 96),Z1136,Z1136⟩,⟨Z2136,(R Z6624 u40 40),Z2136,Z2136⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R Z7506 u24 24),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩,Z3858⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4536 u32 32) u96 96),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u92 (R u76 Z1442 76) 92),(R (R Z5966 u68 68) u75 75),(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨(R u45 Z2330 45),(R (R Z6841 u68 68) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3201,(R Z7680 u24 24),Z3201,Z3201⟩⟩,⟨⟨Z532,(R (R (R Z4850 u32 32) u72 72) u96 96),Z532,Z532⟩,⟨Z1736,(R Z6226 u74 74),Z1736,Z1736⟩,⟨(R u113 Z2517 113),(R (R Z7041 u24 24) u74 74),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3430,Z7844,Z3430,Z3430⟩⟩,⟨⟨Z979,(R (R Z5371 u32 32) u96 96),Z979,Z979⟩,⟨Z1943,(R Z6476 u24 24),Z1943,Z1943⟩,⟨(R u113 Z2713 113),(R (R Z7313 u75 75) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3684⟩,⟨⟨(R Z1173 u24 24),(R (R Z5607 u32 32) u96 96),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z2187 u74 74),Z6660,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2959,(R (R Z7545 u40 40) u64 64),Z2959,Z2959⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4211 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z5712 u32 32) u96 96),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R (R Z2237 u75 75) u108 108),(R Z6706 u64 64),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨Z3005,(R Z7576 u24 24),Z3005,Z3005⟩⟩,⟨⟨Z270,Z4604,Z270,Z270⟩,⟨(R u93 Z1493 93),(R (R Z6026 u64 64) u68 68),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2386 45),(R (R Z6873 u64 64) u68 68),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3260,Z7761,Z3260,Z3260⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5213,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1789,Z6350,Z1789,Z1789⟩,⟨(R u113 Z2554 113),(R (R Z7111 u24 24) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3503⟩,⟨⟨(R u92 Z1033 92),(R (R Z5443 u32 32) u96 96),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1975,Z6558,Z1975,Z1975⟩,⟨Z2780,(R (R Z7338 u24 24) u75 75),Z2780,Z2780⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4345,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1324,(R (R (R Z5740 u32 32) u96 96) u124 124),Z1324,Z1324⟩,⟨(R Z2266 u12 12),(R (R (R Z6771 u40 40) u68 68) u75 75),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R Z3048 u124 124),(R Z7629 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u39 Z320 39),(R Z4782 u72 72),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1535 93),Z6094,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6959 u24 24),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3326,(R (R Z7800 u40 40) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z883,(R (R (R Z5265 u32 32) u96 96) u124 124),Z883,Z883⟩,⟨Z1828,Z6410,Z1828,Z1828⟩,⟨(R u113 Z2602 113),Z7158,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3572⟩,⟨⟨(R Z1117 u24 24),(R Z5500 u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z6600 u64 64),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2828,(R (R Z7394 u64 64) u75 75),Z2828,Z2828⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4520 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1383 u28 28),(R Z5804 u124 124),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2317 109),(R (R Z6819 u24 24) u68 68),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7660 u24 24) u40 40) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4823 u72 72) u124 124),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6182 u74 74),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2505 49),(R Z7013 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3392,(R Z7818 u108 108),Z3392,Z3392⟩⟩,⟨⟨Z936,(R (R Z5341 u32 32) u96 96),Z936,Z936⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z6456 u24 24),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2648,(R (R Z7270 u40 40) u74 74),Z2648,Z2648⟩,Z3644⟩,⟨⟨Z1142,Z5550,Z1142,Z1142⟩,⟨Z2150,(R Z6632 u108 108),Z2150,Z2150⟩,⟨(R u113 Z2921 113),(R Z7510 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4546 u32 32) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u29 Z1468 29),(R (R Z5983 u24 24) u68 68),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2334 45),(R (R Z6848 u40 40) u68 68),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3207,(R (R Z7686 u24 24) u64 64),Z3207,Z3207⟩⟩,⟨⟨(R Z536 u12 12),(R (R (R (R Z4856 u32 32) u72 72) u96 96) u124 124),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1751,(R Z6244 u75 75),Z1751,Z1751⟩,⟨Z2522,(R Z7058 u75 75),Z2522,Z2522⟩,Z3455⟩,⟨⟨Z986,Z5380,Z986,Z986⟩,⟨Z1951,(R Z6484 u24 24),Z1951,Z1951⟩,⟨Z2731,(R (R Z7320 u24 24) u75 75),Z2731,Z2731⟩,Z3708⟩,⟨⟨Z1180,(R Z5644 u124 124),Z1180,Z1180⟩,⟨Z2193,Z6668,Z2193,Z2193⟩,⟨Z2970,(R Z7550 u108 108),Z2970,Z2970⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4007 u32 32) u72 72) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1193,(R (R Z5658 u32 32) u96 96),Z1193,Z1193⟩,⟨Z2203,Z6682,Z2203,Z2203⟩,⟨Z2991,Z7559,Z2991,Z2991⟩⟩,⟨⟨Z244,(R (R Z4551 u32 32) u96 96),Z244,Z244⟩,⟨(R u29 Z1477 29),(R (R Z5998 u40 40) u68 68),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z6857 u40 40) u68 68),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3233 u64 64),(R Z7740 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u14 Z688 14),(R (R Z4886 u72 72) u124 124),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1756,(R (R Z6262 u40 40) u75 75),Z1756,Z1756⟩,⟨(R u49 Z2527 49),(R Z7064 u75 75),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3463⟩,⟨⟨Z999,Z5397,Z999,Z999⟩,⟨Z1962,(R (R Z6492 u24 24) u64 64),Z1962,Z1962⟩,⟨(R u56 Z2748 56),(R Z7326 u75 75),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4254,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1255 29),(R (R Z5719 u32 32) u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2243,(R (R Z6723 u40 40) u68 68),Z2243,Z2243⟩,⟨Z3019,(R Z7609 u40 40),Z3019,Z3019⟩⟩,⟨⟨(R Z296 u72 72),Z4656,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1498 93),(R Z6038 u75 75),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z6882 u64 64) u68 68),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R Z7775 u40 40) u64 64),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5234,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R Z1812 u103 103),Z6368,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2575,(R (R Z7117 u24 24) u64 64),Z2575,Z2575⟩,Z3528⟩,⟨⟨(R u93 Z1070 93),(R (R Z5457 u32 32) u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z1994 39),(R Z6568 u64 64),(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨Z2785,(R (R Z7361 u64 64) u75 75),Z2785,Z2785⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R (R Z4428 u32 32) u96 96),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R u92 Z1337 92),(R (R Z5746 u32 32) u96 96),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u45 Z2300 45),(R (R Z6798 u40 40) u68 68),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3055,(R Z7648 u24 24),Z3055,Z3055⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4789 u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1566 29),Z6130,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2470 80),(R (R Z6975 u24 24) u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3335,(R Z7805 u40 40),Z3335,Z3335⟩⟩,⟨⟨Z920,(R Z5295 u124 124),Z920,Z920⟩,⟨(R Z1839 u40 40),(R Z6422 u108 108),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2613 113),(R (R Z7175 u74 74) u75 75),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3591⟩,⟨⟨Z1127,(R (R Z5521 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u109 Z2110 109),(R Z6610 u40 40),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7494 u108 108),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,Z3833⟩⟩,⟨⟨⟨Z153,(R (R Z4529 u32 32) u96 96),Z153,Z153⟩,⟨(R u92 Z1391 92),Z5852,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2322 109),(R (R Z6824 u24 24) u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3182 u64 64),(R (R Z7665 u24 24) u40 40),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u14 Z476 14),(R Z4831 u72 72),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6204 u40 40) u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2510 113),(R Z7019 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3412,(R (R Z7829 u64 64) u108 108),Z3412,Z3412⟩⟩,⟨⟨Z960,(R Z5360 u124 124),Z960,Z960⟩,⟨(R u109 Z1905 109),(R (R Z6466 u24 24) u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7282 u64 64) u74 74),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,Z3656⟩,⟨⟨Z1147,(R (R Z5598 u32 32) u96 96),Z1147,Z1147⟩,⟨Z2159,(R Z6644 u108 108),Z2159,Z2159⟩,⟨(R u113 Z2939 113),Z7537,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4024 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1197,Z5666,Z1197,Z1197⟩,⟨Z2210,(R Z6688 u64 64),Z2210,Z2210⟩,⟨(R Z2996 u124 124),(R Z7568 u24 24),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u14 Z256 14),Z4566,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u93 Z1486 93),(R Z6006 u68 68),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2360 109),(R (R (R Z6862 u40 40) u64 64) u68 68),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3242,(R Z7746 u40 40),Z3242,Z3242⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4903 u72 72),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1761,(R Z6276 u75 75),Z1761,Z1761⟩,⟨(R u49 Z2531 49),(R Z7087 u40 40),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3488⟩,⟨⟨(R u92 Z1017 92),(R Z5409 u124 124),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1967,(R Z6542 u108 108),Z1967,Z1967⟩,⟨Z2759,(R Z7330 u75 75),Z2759,Z2759⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4277,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1287 93),(R (R Z5724 u32 32) u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2250,(R (R (R Z6752 u24 24) u68 68) u74 74),Z2250,Z2250⟩,⟨Z3041,(R Z7613 u108 108),Z3041,Z3041⟩⟩,⟨⟨Z300,Z4732,Z300,Z300⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6062,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2412 109),(R (R Z6909 u40 40) u74 74),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z7786 u64 64),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5245,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1817 u103 103),Z6378,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2579 49),(R Z7146 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3540⟩,⟨⟨(R u93 Z1083 93),(R (R Z5462 u32 32) u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u39 Z2000 39) u40 40),Z6578,(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨(R u56 (R u39 Z2793 39) 56),(R (R Z7375 u40 40) u75 75),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4471 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u92 Z1348 92),Z5754,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u45 Z2306 45),(R (R Z6805 u64 64) u68 68),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7652 u24 24) u40 40),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4800 u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1590 93),Z6146,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2481 80),(R Z6994 u108 108),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3351,(R (R Z7811 u40 40) u64 64),Z3351,Z3351⟩⟩,⟨⟨Z927,Z5315,Z927,Z927⟩,⟨Z1845,Z6434,Z1845,Z1845⟩,⟨(R u113 Z2617 113),(R (R Z7207 u40 40) u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3620⟩,⟨⟨Z1133,(R (R Z5533 u32 32) u96 96),Z1133,Z1133⟩,⟨(R u109 Z2122 109),(R Z6620 u40 40),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R Z7503 u24 24),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩,Z3849⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4533 u32 32) u96 96),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1404,(R Z5954 u68 68),Z1404,Z1404⟩,⟨(R u109 Z2326 109),(R (R (R Z6828 u24 24) u64 64) u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3197,(R Z7673 u24 24),Z3197,Z3197⟩⟩,⟨⟨Z525,(R (R Z4846 u72 72) u124 124),Z525,Z525⟩,⟨Z1733,(R Z6218 u74 74),Z1733,Z1733⟩,⟨(R u113 Z2514 113),Z7029,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3424,Z7835,Z3424,Z3424⟩⟩,⟨⟨Z969,(R (R Z5367 u32 32) u96 96),Z969,Z969⟩,⟨Z1924,(R Z6471 u24 24),Z1924,Z1924⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7308 u24 24) u75 75),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩,Z3679⟩,⟨⟨(R Z1170 u24 24),(R (R Z5603 u32 32) u96 96),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R Z2184 u74 74) u108 108),Z6655,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z2950,(R Z7542 u40 40),Z2950,Z2950⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4044 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1228,(R (R Z5708 u32 32) u96 96),Z1228,Z1228⟩,⟨Z2229,Z6696,Z2229,Z2229⟩,⟨Z3000,(R Z7572 u24 24),Z3000,Z3000⟩⟩,⟨⟨(R u14 Z262 14),Z4596,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u93 Z1490 93),(R Z6020 u68 68),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2383 45),(R (R (R Z6868 u64 64) u68 68) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3255,(R (R Z7753 u64 64) u108 108),Z3255,Z3255⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z5205 u124 124),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u39 Z1770 39),(R (R Z6290 u64 64) u75 75),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2551 113),(R Z7106 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3496⟩,⟨⟨(R u92 Z1026 92),Z5434,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1972,Z6552,Z1972,Z1972⟩,⟨Z2777,(R (R (R Z7335 u24 24) u40 40) u75 75),Z2777,Z2777⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4328 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1304,(R (R Z5736 u32 32) u96 96),Z1304,Z1304⟩,⟨Z2259,(R (R Z6765 u68 68) u75 75),Z2259,Z2259⟩,⟨Z3045,Z7621,Z3045,Z3045⟩⟩,⟨⟨(R u39 Z309 39),(R (R (R Z4773 u32 32) u72 72) u96 96),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z6076 u108 108),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2435,(R (R Z6924 u40 40) u75 75),Z2435,Z2435⟩,⟨Z3320,(R (R Z7797 u40 40) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5261 u32 32) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1822,(R Z6400 u64 64),Z1822,Z1822⟩,⟨(R u49 Z2589 49),(R (R Z7151 u40 40) u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3564⟩,⟨⟨Z1112,(R Z5478 u124 124),Z1112,Z1112⟩,⟨(R (R Z2077 u103 103) u120 120),Z6592,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7383 u75 75),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4516 u32 32) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1378,(R Z5776 u124 124),Z1378,Z1378⟩,⟨(R u109 Z2314 109),(R Z6813 u68 68),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7657 u24 24),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R Z4813 u72 72),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1594 93),(R Z6166 u64 64),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2493 49),(R (R Z7009 u40 40) u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3359,(R Z7815 u40 40),Z3359,Z3359⟩⟩,⟨⟨Z932,(R Z5324 u124 124),Z932,Z932⟩,⟨(R Z1865 u108 108),(R Z6446 u64 64),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2645 56),(R (R (R Z7230 u24 24) u40 40) u74 74),(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3639⟩,⟨⟨Z1137,(R (R (R Z5539 u32 32) u96 96) u124 124),Z1137,Z1137⟩,⟨Z2138,(R (R Z6626 u40 40) u64 64),Z2138,Z2138⟩,⟨Z2893,(R Z7507 u24 24),Z2893,Z2893⟩,Z3859⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R (R Z4542 u32 32) u96 96) u124 124),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u92 (R u76 Z1447 76) 92),(R Z5974 u68 68),(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨(R u45 Z2331 45),(R Z6842 u68 68),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3202,(R (R Z7681 u24 24) u64 64),Z3202,Z3202⟩⟩,⟨⟨(R Z533 u12 12),(R (R (R Z4852 u32 32) u72 72) u96 96),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1737,(R (R Z6232 u64 64) u74 74),Z1737,Z1737⟩,⟨(R u113 Z2518 113),(R Z7054 u75 75),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3451,Z7846,Z3451,Z3451⟩⟩,⟨⟨Z983,Z5375,Z983,Z983⟩,⟨(R Z1945 u40 40),(R Z6478 u24 24),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2714 113),(R Z7314 u75 75),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3686⟩,⟨⟨Z1175,Z5618,Z1175,Z1175⟩,⟨(R (R Z2188 u74 74) u108 108),Z6662,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z2961,(R Z7546 u108 108),Z2961,Z2961⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4216,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R (R Z5714 u32 32) u96 96) u124 124),(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,⟨(R (R Z2238 u75 75) u108 108),(R Z6708 u64 64),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z3006,(R (R Z7577 u24 24) u64 64),Z3006,Z3006⟩⟩,⟨⟨Z283,(R Z4612 u124 124),Z283,Z283⟩,⟨(R u93 Z1494 93),(R (R Z6028 u64 64) u68 68),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6875 u68 68),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3261,(R Z7767 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R Z750 u13 13),Z5220,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1799,(R Z6354 u24 24),Z1799,Z1799⟩,⟨(R u113 Z2555 113),(R Z7112 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3505⟩,⟨⟨(R Z1038 u68 68),(R Z5451 u124 124),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1976,Z6560,Z1976,Z1976⟩,⟨(R Z2781 u120 120),(R (R Z7339 u24 24) u75 75),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4378 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1327,(R (R Z5741 u32 32) u96 96),Z1327,Z1327⟩,⟨(R Z2268 u12 12),(R (R Z6773 u68 68) u75 75),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R Z3049 u124 124),(R Z7632 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z321,(R Z4783 u72 72),Z321,Z321⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z6098 u64 64),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6963 u40 40),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3327,(R (R Z7801 u40 40) u108 108),Z3327,Z3327⟩⟩,⟨⟨Z894,(R (R Z5266 u32 32) u96 96),Z894,Z894⟩,⟨Z1832,Z6412,Z1832,Z1832⟩,⟨(R u113 Z2603 113),(R Z7162 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3574⟩,⟨⟨(R Z1119 u24 24),(R Z5507 u124 124),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z6602 u40 40) u108 108),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2831,(R (R Z7396 u64 64) u75 75),Z2831,Z2831⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4525 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1384 u28 28),(R Z5840 u124 124),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2318 109),(R (R Z6820 u24 24) u68 68),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7661 u24 24) u40 40),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4824 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6186 u24 24) u74 74),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2506 113),(R Z7014 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3393,(R Z7820 u108 108),Z3393,Z3393⟩⟩,⟨⟨Z941,Z5345,Z941,Z941⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z6458 u24 24),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2652,(R (R (R Z7271 u40 40) u64 64) u74 74),Z2652,Z2652⟩,Z3647⟩,⟨⟨Z1143,Z5576,Z1143,Z1143⟩,⟨Z2151,(R Z6636 u108 108),Z2151,Z2151⟩,⟨(R u113 Z2927 113),(R (R Z7511 u24 24) u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4547 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1472 29),(R (R Z5984 u24 24) u68 68),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2335 45),(R (R Z6849 u68 68) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3208,(R (R Z7687 u24 24) u64 64),Z3208,Z3208⟩⟩,⟨⟨(R Z537 u12 12),(R (R (R Z4857 u32 32) u72 72) u96 96),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1752,(R (R Z6246 u24 24) u75 75),Z1752,Z1752⟩,⟨(R u49 Z2523 49),(R Z7059 u75 75),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3456⟩,⟨⟨Z988,Z5381,Z988,Z988⟩,⟨Z1954,(R Z6486 u24 24),Z1954,Z1954⟩,⟨Z2734,(R Z7322 u75 75),Z2734,Z2734⟩,Z3715⟩,⟨⟨Z1181,(R (R Z5653 u32 32) u96 96),Z1181,Z1181⟩,⟨Z2196,(R Z6670 u64 64),Z2196,Z2196⟩,⟨Z2978,(R (R Z7551 u64 64) u108 108),Z2978,Z2978⟩,Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4008 u32 32) u72 72) u96 96),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1194,(R (R (R Z5660 u32 32) u96 96) u124 124),Z1194,Z1194⟩,⟨Z2204,Z6683,Z2204,Z2204⟩,⟨(R Z2993 u124 124),(R Z7563 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z247,(R (R Z4552 u32 32) u96 96),Z247,Z247⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z6000 u40 40) u68 68),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2356 109),(R (R Z6858 u40 40) u68 68),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3234 u64 64),(R (R Z7741 u40 40) u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4887 u72 72),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1758,(R (R Z6266 u75 75) u108 108),Z1758,Z1758⟩,⟨(R u49 Z2528 49),(R Z7066 u75 75),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3464⟩,⟨⟨Z1005,(R Z5400 u124 124),Z1005,Z1005⟩,⟨Z1963,Z6536,Z1963,Z1963⟩,⟨(R u56 Z2749 56),(R Z7327 u75 75),(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4265,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1273 29),(R (R Z5720 u32 32) u96 96),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z2245,(R (R Z6730 u64 64) u68 68),Z2245,Z2245⟩,⟨Z3023,(R Z7610 u40 40),Z3023,Z3023⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4664 u124 124),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u93 Z1499 93),Z6046,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2398 45),(R (R Z6883 u64 64) u68 68),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7776 u108 108),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R (R Z5236 u32 32) u96 96),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96)⟩,⟨(R Z1813 u103 103),(R Z6370 u40 40),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2576 49),(R Z7129 u40 40),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3531⟩,⟨⟨(R u93 Z1076 93),(R (R Z5458 u32 32) u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1996 39),(R Z6570 u40 40),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2786 u120 120),(R (R Z7362 u40 40) u75 75),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3765⟩⟩,⟨⟨⟨Z88,Z4442,Z88,Z88⟩,⟨Z1342,(R (R (R Z5750 u32 32) u96 96) u124 124),Z1342,Z1342⟩,⟨(R u45 Z2302 45),(R (R Z6799 u68 68) u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3060,(R Z7649 u24 24),Z3060,Z3060⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4792 u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1567 29),(R Z6138 u40 40),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2471 80),(R Z6976 u24 24),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3337,(R Z7806 u40 40),Z3337,Z3337⟩⟩,⟨⟨Z921,Z5296,Z921,Z921⟩,⟨(R Z1840 u40 40),Z6426,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2614 113),(R (R (R Z7176 u24 24) u74 74) u75 75),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3595⟩,⟨⟨Z1128,Z5522,Z1128,Z1128⟩,⟨(R u109 Z2115 109),(R Z6612 u40 40),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2838 u103 103) u120 120),Z7496,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,Z3840⟩⟩,⟨⟨⟨Z157,(R (R Z4530 u32 32) u96 96),Z157,Z157⟩,⟨(R u92 Z1393 92),(R Z5854 u124 124),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u109 Z2323 109),(R (R Z6825 u24 24) u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3183,(R (R (R Z7666 u24 24) u40 40) u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z4835 u72 72) u124 124),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6206 u74 74) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2511 113),(R (R Z7021 u64 64) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3413,(R (R Z7831 u64 64) u108 108),Z3413,Z3413⟩⟩,⟨⟨Z962,(R (R Z5363 u32 32) u96 96),Z962,Z962⟩,⟨(R u109 Z1906 109),(R (R Z6467 u24 24) u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2677 u120 120),(R Z7285 u74 74),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3672⟩,⟨⟨Z1148,(R (R Z5599 u32 32) u96 96),Z1148,Z1148⟩,⟨Z2170,(R Z6646 u108 108),Z2170,Z2170⟩,⟨Z2942,(R (R Z7539 u40 40) u108 108),Z2942,Z2942⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4030 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1198,Z5671,Z1198,Z1198⟩,⟨Z2211,Z6690,Z2211,Z2211⟩,⟨Z2997,(R Z7569 u24 24),Z2997,Z2997⟩⟩,⟨⟨Z257,Z4568,Z257,Z257⟩,⟨(R u93 Z1487 93),(R Z6008 u68 68),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2361 109),(R (R Z6863 u68 68) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3244,(R (R Z7747 u40 40) u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z5194,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1762,(R Z6278 u75 75),Z1762,Z1762⟩,⟨(R u49 Z2532 49),(R Z7094 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3489⟩,⟨⟨(R u92 Z1020 92),(R Z5415 u124 124),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1968,(R Z6544 u108 108),Z1968,Z1968⟩,⟨Z2768,(R (R Z7331 u64 64) u75 75),Z2768,Z2768⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4280,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1292 93),(R (R Z5732 u32 32) u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2253,(R (R (R Z6756 u40 40) u68 68) u74 74),Z2253,Z2253⟩,⟨Z3042,(R Z7615 u108 108),Z3042,Z3042⟩⟩,⟨⟨(R u39 Z304 39),(R Z4768 u72 72),(R u39 Z304 39),(R u39 Z304 39)⟩,⟨(R u29 Z1507 29),(R Z6070 u40 40),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2420 109),(R Z6911 u74 74),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3317,Z7789,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5247 u32 32) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1818,Z6386,Z1818,Z1818⟩,⟨(R u49 Z2586 49),(R Z7148 u40 40),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3542⟩,⟨⟨Z1091,(R (R Z5463 u32 32) u96 96),Z1091,Z1091⟩,⟨(R (R u39 Z2001 39) u40 40),Z6580,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨(R u56 Z2794 56),(R (R (R Z7376 u40 40) u64 64) u75 75),(R u56 Z2794 56),(R u56 Z2794 56)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4472 u32 32) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1358 u74 74),(R Z5771 u124 124),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u45 Z2309 45),(R (R Z6806 u24 24) u68 68),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7653 u24 24) u108 108),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z354,(R (R (R Z4802 u32 32) u72 72) u96 96),Z354,Z354⟩,⟨(R u93 Z1591 93),Z6154,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2482 u108 108),Z6995,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3352,(R Z7812 u40 40),Z3352,Z3352⟩⟩,⟨⟨Z929,(R (R Z5316 u32 32) u96 96),Z929,Z929⟩,⟨Z1847,Z6438,Z1847,Z1847⟩,⟨Z2628,(R (R Z7215 u24 24) u74 74),Z2628,Z2628⟩,Z3632⟩,⟨⟨Z1134,(R (R Z5535 u32 32) u96 96),Z1134,Z1134⟩,⟨(R u109 Z2128 109),(R Z6622 u40 40),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R Z7504 u24 24) u40 40),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩,Z3855⟩⟩,⟨⟨⟨Z164,(R (R Z4534 u32 32) u96 96),Z164,Z164⟩,⟨(R Z1412 u75 75),(R Z5958 u68 68),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u109 Z2328 109),(R Z6839 u68 68),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3198,(R Z7675 u24 24),Z3198,Z3198⟩⟩,⟨⟨Z528,(R Z4848 u72 72),Z528,Z528⟩,⟨Z1734,(R Z6220 u74 74),Z1734,Z1734⟩,⟨(R u113 Z2515 113),(R Z7030 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3427,(R Z7841 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z970,(R (R Z5368 u32 32) u96 96),Z970,Z970⟩,⟨Z1930,(R Z6472 u24 24),Z1930,Z1930⟩,⟨(R u49 Z2682 49),(R Z7311 u75 75),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3680⟩,⟨⟨(R Z1171 u24 24),(R (R (R Z5605 u32 32) u96 96) u124 124),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R (R Z2185 u74 74) u108 108),Z6656,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z2952,(R Z7543 u40 40),Z2952,Z2952⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4194,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1248 u72 72) u96 96),(R (R Z5710 u32 32) u96 96),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨Z2232,(R Z6700 u64 64),Z2232,Z2232⟩,⟨Z3002,(R Z7573 u24 24),Z3002,Z3002⟩⟩,⟨⟨Z263,Z4600,Z263,Z263⟩,⟨(R u93 Z1491 93),(R Z6022 u68 68),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6869 u68 68),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3258,Z7754,Z3258,Z3258⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5206,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u39 Z1782 39),(R (R Z6291 u64 64) u75 75),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2552 113),(R Z7108 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3498⟩,⟨⟨Z1028,Z5437,Z1028,Z1028⟩,⟨Z1973,Z6554,Z1973,Z1973⟩,⟨Z2778,(R (R (R Z7336 u24 24) u75 75) u108 108),Z2778,Z2778⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4334,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1307,(R (R Z5737 u32 32) u96 96),Z1307,Z1307⟩,⟨(R Z2264 u12 12),(R (R Z6766 u68 68) u75 75),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R Z3046 u124 124),(R Z7622 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u39 Z310 39),(R Z4775 u72 72),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u93 Z1531 93),Z6078,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6947 u24 24),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3323,(R (R Z7798 u40 40) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5262 u32 32) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1826,(R Z6402 u24 24),Z1826,Z1826⟩,⟨(R u49 Z2590 49),(R Z7153 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3566⟩,⟨⟨Z1114,Z5480,Z1114,Z1114⟩,⟨(R (R Z2078 u72 72) u103 103),Z6596,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u39 Z2803 39),(R (R Z7387 u64 64) u75 75),(R u39 Z2803 39),(R u39 Z2803 39)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4518 u32 32) u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1380,Z5778,Z1380,Z1380⟩,⟨(R u109 Z2315 109),(R Z6816 u68 68),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7658 u24 24),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z406,(R (R (R Z4815 u32 32) u72 72) u96 96),Z406,Z406⟩,⟨(R u93 Z1595 93),(R (R Z6170 u74 74) u75 75),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2494 49),(R Z7010 u40 40),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3373,(R (R Z7816 u40 40) u64 64),Z3373,Z3373⟩⟩,⟨⟨Z933,Z5326,Z933,Z933⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z6448 u64 64),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u56 Z2646 56),(R (R (R Z7237 u24 24) u64 64) u74 74),(R u56 Z2646 56),(R u56 Z2646 56)⟩,Z3641⟩,⟨⟨Z1138,(R (R Z5540 u32 32) u96 96),Z1138,Z1138⟩,⟨Z2140,(R (R Z6628 u40 40) u64 64),Z2140,Z2140⟩,⟨(R u49 Z2895 49),(R Z7508 u24 24),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3860⟩⟩,⟨⟨⟨Z194,(R (R (R Z4543 u32 32) u96 96) u124 124),Z194,Z194⟩,⟨(R u92 (R u76 Z1453 76) 92),(R Z5978 u68 68),(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨(R u45 Z2332 45),(R Z6843 u68 68),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3205,(R Z7683 u24 24),Z3205,Z3205⟩⟩,⟨⟨(R Z534 u12 12),(R (R (R Z4853 u32 32) u72 72) u96 96),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1749,(R Z6238 u75 75),Z1749,Z1749⟩,⟨(R u113 Z2519 113),(R Z7055 u75 75),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3452,(R Z7852 u64 64),Z3452,Z3452⟩⟩,⟨⟨Z984,Z5376,Z984,Z984⟩,⟨(R Z1946 u40 40),(R Z6480 u24 24),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2719 113),(R Z7318 u75 75),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3688⟩,⟨⟨Z1177,Z5633,Z1177,Z1177⟩,⟨Z2189,Z6664,Z2189,Z2189⟩,⟨Z2962,(R Z7547 u108 108),Z2962,Z2962⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4220,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1252 u72 72) u96 96) u120 120),(R (R Z5715 u32 32) u96 96),(R (R (R Z1252 u72 72) u96 96) u120 120),(R (R (R Z1252 u72 72) u96 96) u120 120)⟩,⟨(R (R Z2239 u75 75) u108 108),(R Z6712 u64 64),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z3007,(R Z7604 u64 64),Z3007,Z3007⟩⟩,⟨⟨Z292,Z4620,Z292,Z292⟩,⟨(R u93 Z1495 93),Z6030,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2394 45),(R Z6876 u68 68),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3263,(R (R Z7769 u40 40) u108 108),Z3263,Z3263⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z5224 u32 32) u96 96),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1800,(R Z6356 u24 24),Z1800,Z1800⟩,⟨(R u113 Z2556 113),(R Z7113 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3506⟩,⟨⟨Z1042,Z5453,Z1042,Z1042⟩,⟨(R u39 Z1989 39),Z6562,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R Z2782 u120 120),(R (R Z7340 u24 24) u75 75),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4380 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1329 u28 28),(R (R Z5742 u32 32) u96 96),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u45 Z2297 45),(R (R Z6774 u68 68) u75 75),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3050 u124 124),(R Z7643 u24 24),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z340,(R Z4785 u72 72),Z340,Z340⟩,⟨Z1553,(R Z6102 u74 74),Z1553,Z1553⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6972 u24 24),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3328,(R (R (R Z7802 u40 40) u64 64) u108 108),Z3328,Z3328⟩⟩,⟨⟨Z906,(R (R Z5267 u32 32) u96 96),Z906,Z906⟩,⟨Z1833,Z6416,Z1833,Z1833⟩,⟨(R u113 Z2604 113),Z7165,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3575⟩,⟨⟨Z1122,Z5508,Z1122,Z1122⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z6604 u40 40) u108 108),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7397 u64 64) u75 75),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4526 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1385 u28 28),Z5842,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2319 109),(R (R (R Z6821 u24 24) u40 40) u68 68),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7662 u24 24) u40 40),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R Z4825 u72 72),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6188 u24 24) u74 74),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2507 113),(R (R Z7015 u40 40) u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3394,(R (R Z7822 u64 64) u108 108),Z3394,Z3394⟩⟩,⟨⟨Z953,(R Z5349 u124 124),Z953,Z953⟩,⟨Z1871,(R Z6460 u24 24),Z1871,Z1871⟩,⟨Z2664,(R (R Z7273 u74 74) u108 108),Z2664,Z2664⟩,Z3649⟩,⟨⟨Z1144,(R Z5578 u124 124),Z1144,Z1144⟩,⟨Z2152,(R Z6638 u108 108),Z2152,Z2152⟩,⟨(R u113 Z2928 113),(R Z7523 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4548 u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1473 29),(R Z5990 u68 68),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6850 u68 68),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3209,(R Z7733 u40 40),Z3209,Z3209⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4858 u32 32) u72 72) u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1753,(R (R Z6248 u24 24) u75 75),Z1753,Z1753⟩,⟨(R u49 Z2524 49),(R (R Z7060 u40 40) u75 75),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3458⟩,⟨⟨Z989,Z5383,Z989,Z989⟩,⟨Z1956,(R Z6487 u24 24),Z1956,Z1956⟩,⟨(R u56 Z2736 56),(R Z7323 u75 75),(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3716⟩,⟨⟨Z1182,(R (R Z5654 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2197,(R Z6672 u64 64),Z2197,Z2197⟩,⟨Z2979,Z7552,Z2979,Z2979⟩,(R Z3982 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28571 ok28571)
