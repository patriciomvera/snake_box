import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s20679 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12080144436) (lf 57349) (lf 57349)) (node (lf 6641602578041397330052) (lf 9298167918430513791028) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 100344827939107644646129676) (lf 17181802604) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 13724936101522781798452)) (node (node (lf 79790579942186610048679940) (lf 100065222246416) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3154468903) (lf 1153003977105915912) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151174) (lf 8560262135479863541828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162383)) (node (node (lf 11745239183) (lf 95667980976156) (lf 11745239183) (lf 11745239183)) (node (lf 35737953558553) (lf 17181016076) (lf 35737953558553) (lf 35737953558553)) (lf 15101304989) (lf 3408215)) (node (node (lf 7896026205551489900690) (lf 8265060171711282511912) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 11953940559313576148996) (lf 17181098006) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7047274567) (lf 810737553325326360))) (node (node (node (lf 1597587) (lf 13690830915) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 9298077853035035983936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1827015) (lf 8781541981979301953572) (lf 1827015) (lf 1827015)) (lf 7986815065)) (node (node (lf 6198790635083801870468) (lf 6641584554839210524696) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 4362461201) (lf 8707601867903835865096) (lf 4362461201) (lf 4362461201)) (node (lf 9076798002144061571222) (lf 1153049061244076102) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3440927)) (node (node (lf 1543675923) (lf 138548935098396) (lf 1543675923) (lf 1543675923)) (node (lf 106115288719513) (lf 127552879132686) (lf 106115288719513) (lf 106115288719513)) (lf 1585320401457348696) (lf 3342691)) (node (node (lf 10330573028832560988168) (lf 9297969755648862617644) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 118210990497927) (lf 118758262374436) (lf 118210990497927) (lf 118210990497927)) (lf 1908841) (lf 783715955829489692))) (node (node (node (lf 13221568645) (lf 6346382602065745772560) (lf 13221568645) (lf 13221568645)) (node (lf 31338833158153) (lf 138552827412566) (lf 31338833158153) (lf 31338833158153)) (node (lf 13758963857) (lf 8781532975879558823974) (lf 13758963857) (lf 13758963857)) (lf 1711436586065690716)) (node (node (lf 42334217805837) (lf 9298023787849274884120) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 1153029265873731592) (lf 1482805) (lf 1482805)) (node (lf 14564384969) (lf 9003074085033454960744) (lf 14564384969) (lf 14564384969)) (lf 3424565)) (node (node (lf 99516071190661) (lf 7527136360068471586846) (lf 99516071190661) (lf 99516071190661)) (node (lf 11585104751532353863706) (lf 9076689875064563744782) (lf 11585104751532353863706) (lf 11585104751532353863706)) (lf 1876163) (lf 3375485)) (node (node (lf 237595) (lf 117659287601196) (lf 237595) (lf 237595)) (node (lf 12101532535098123534344) (lf 118759604551736) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 15906726091) (lf 1008913530189774888))) (node (node (node (lf 4764917767) (lf 92368640737296) (lf 4764917767) (lf 4764917767)) (node (lf 128105521160329) (lf 8781289765007005958152) (lf 128105521160329) (lf 128105521160329)) (node (lf 14564237461) (lf 1153052357631524902) (lf 14564237461) (lf 14564237461)) (lf 3326211)) (node (node (lf 7527046286980976582794) (lf 86871887822876) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 93696104730989123407855638) (lf 9003074032256896827400) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 614427) (lf 3227973)) (node (node (lf 87421443301523) (lf 8264916056523206393896) (lf 87421443301523) (lf 87421443301523)) (node (lf 1581121) (lf 135249863294996) (lf 1581121) (lf 1581121)) (lf 7315693605) (lf 819744752043212816)) (node (node (lf 319523) (lf 8265105211006091182126) (lf 319523) (lf 319523)) (node (lf 15638143177) (lf 129755660517446) (lf 15638143177) (lf 15638143177)) (lf 7449960495) (lf 11543273516)))) (node (node (node (node (lf 1138821) (lf 963875879145463872) (lf 1138821) (lf 1138821)) (node (lf 8412526040113556504708) (lf 105565330604086) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713566560397) (lf 17181868148) (lf 112713566560397) (lf 112713566560397)) (lf 1135041812513980596)) (node (node (lf 79791760605869320014209030) (lf 105562780467216) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 61026049777679) (lf 107761266884616) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311441748167) (lf 8707908145663846449220) (lf 119311441748167) (lf 119311441748167)) (lf 3195157)) (node (node (lf 11745353871) (lf 9297978754052024352796) (lf 11745353871) (lf 11745353871)) (node (lf 35737953542169) (lf 7969822179145682452492) (lf 35737953542169) (lf 35737953542169)) (lf 14832738461) (lf 3359067)) (node (node (lf 1253401) (lf 9298167911833444024360) (lf 1253401) (lf 1253401)) (node (lf 13490495621) (lf 1153022669743390742) (lf 13490495621) (lf 13490495621)) (lf 7986798663) (lf 864780748853870616))) (node (node (node (lf 1409359877) (lf 14362894422) (lf 1409359877) (lf 1409359877)) (node (lf 2751782949) (lf 123158187999296) (lf 2751782949) (lf 2751782949)) (node (lf 16040681671) (lf 8560262117887677497380) (lf 16040681671) (lf 16040681671)) (lf 7852597305)) (node (node (lf 7379454317793767399558) (lf 7084324427007554584600) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3020234769) (lf 7231871349203642138632) (lf 3020234769) (lf 3020234769)) (node (lf 1777753) (lf 1153052359779008582) (lf 1777753) (lf 1777753)) (lf 3227941)) (node (node (lf 115458788458643) (lf 8264898036627138740254) (lf 115458788458643) (lf 115458788458643)) (node (lf 101716973658265) (lf 135249460641806) (lf 101716973658265) (lf 101716973658265)) (lf 193520556818520) (lf 3441009)) (node (node (lf 119307280507017) (lf 100067101294636) (lf 119307280507017) (lf 119307280507017)) (node (lf 48933166964805) (lf 135250937036836) (lf 48933166964805) (lf 48933166964805)) (lf 860201) (lf 10469531676))) (node (node (node (lf 11074183301) (lf 85771570872336) (lf 11074183301) (lf 11074183301)) (node (lf 7046897705) (lf 13288562758) (lf 7046897705) (lf 7046897705)) (node (lf 1990867) (lf 8707755006783841157158) (lf 1990867) (lf 1990867)) (lf 141304224555201)) (node (node (lf 95117487743115) (lf 7896125281440327368728) (lf 95117487743115) (lf 95117487743115)) (node (lf 64325255864341) (lf 8781541966586139164680) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101272265) (lf 1153052362329145452) (lf 15101272265) (lf 15101272265)) (lf 3522871)) (node (node (lf 12147990677) (lf 105563719991326) (lf 12147990677) (lf 12147990677)) (node (lf 2072769) (lf 1153040261392826382) (lf 2072769) (lf 2072769)) (lf 1892547) (lf 3473789)) (node (node (lf 1279072873654468620) (lf 9297969756748374245422) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 128106595147973) (lf 135252279214136) (lf 128106595147973) (lf 128106595147973)) (lf 8389501005) (lf 783720896249823267))) (node (node (node (lf 11208302727) (lf 7084324422609508073488) (lf 11208302727) (lf 11208302727)) (node (lf 1044936279962468488) (lf 81372987424776) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16443285653) (lf 8560262128882793775160) (lf 16443285653) (lf 16443285653)) (lf 3482023)) (node (node (lf 25840603766799) (lf 92369446043676) (lf 25840603766799) (lf 25840603766799)) (node (lf 135802102669479) (lf 1153052355618258952) (lf 135802102669479) (lf 135802102669479)) (lf 1827027) (lf 3162439)) (node (node (lf 100615985504407) (lf 7084360464600666636328) (lf 100615985504407) (lf 100615985504407)) (node (lf 1597507) (lf 8707754996888236507156) (lf 1597507) (lf 1597507)) (lf 15906709733) (lf 1008913528579162128)) (node (node (lf 1368227) (lf 7084369478396991160372) (lf 1368227) (lf 1368227)) (node (lf 8560262138234951729288) (lf 127557845188696) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7449976937) (lf 864786796906020910)))) (node (node (node (node (lf 1138823) (lf 12886237248) (lf 1138823) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 117659958689846) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906480269) (lf 7969741127546529169444) (lf 15906480269) (lf 15906480269)) (lf 135805928259798)) (node (node (lf 110511187370119) (lf 117657408552976) (lf 110511187370119) (lf 110511187370119)) (node (lf 15973343374) (lf 129751499767816) (lf 15973343374) (lf 15973343374)) (node (lf 119311441649815) (lf 1153055658179723332) (lf 119311441649815) (lf 119311441649815)) (lf 3375389)) (node (node (lf 1140973581) (lf 9298023790048298139676) (lf 1140973581) (lf 1140973581)) (node (lf 35737953443865) (lf 1153052355886694412) (lf 35737953443865) (lf 35737953443865)) (lf 6376054815) (lf 3375457)) (node (node (lf 31337759301641) (lf 7084333445201925619756) (lf 31337759301641) (lf 31337759301641)) (node (lf 1630279) (lf 9076770944255903072278) (lf 1630279) (lf 1630279)) (lf 16577798375) (lf 963853888912908312))) (node (node (node (lf 2483134469) (lf 16912769148) (lf 2483134469) (lf 2483134469)) (node (lf 3825541159) (lf 123158724870216) (lf 3825541159) (lf 3825541159)) (node (lf 1071978770662473870) (lf 1153049058962374692) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 1693418338862694456)) (node (node (lf 9597722763) (lf 7084333434206809341976) (lf 9597722763) (lf 9597722763)) (node (lf 368657) (lf 9002758780282980319240) (lf 368657) (lf 368657)) (node (lf 5973401673) (lf 1153049062452035672) (lf 5973401673) (lf 5973401673)) (lf 3162407)) (node (node (lf 29139004497941) (lf 7527046288075924013086) (lf 29139004497941) (lf 29139004497941)) (node (lf 864792845495992472) (lf 7231871352502177021966) (lf 864792845495992472) (lf 864792845495992472)) (lf 15101305049) (lf 3277173)) (node (node (lf 119309428007061) (lf 9298023798844391161900) (lf 119309428007061) (lf 119309428007061)) (node (lf 48933166964745) (lf 118758396592166) (lf 48933166964745) (lf 48933166964745)) (lf 128108541542600) (lf 918841536971112478))) (node (node (node (lf 1006706695) (lf 7379409277394614468624) (lf 1006706695) (lf 1006706695)) (node (lf 92919941079177) (lf 8707493781512778776584) (lf 92919941079177) (lf 92919941079177)) (node (lf 14564352197) (lf 8707836071577133973542) (lf 14564352197) (lf 14564352197)) (lf 141304157438144)) (node (node (lf 112709673787525) (lf 9298122867041077215256) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702591025317) (lf 8560262102494514708488) (lf 134702591025317) (lf 134702591025317)) (node (lf 778333) (lf 1153056760912593012) (lf 778333) (lf 778333)) (lf 3375425)) (node (node (lf 30238650343447) (lf 8265105202209998159902) (lf 30238650343447) (lf 30238650343447)) (node (lf 1417373) (lf 1153056754067488782) (lf 1417373) (lf 1417373)) (lf 1925283) (lf 123158389325859)) (node (node (lf 10551960982613777399830) (lf 7527136368864564609070) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13490512009) (lf 127556503011396) (lf 13490512009) (lf 13490512009)) (lf 139104127639725) (lf 864785690750451747))) (node (node (node (lf 13355835527) (lf 7084333429808762830864) (lf 13355835527) (lf 13355835527)) (node (lf 1417261) (lf 8707529810309797806088) (lf 1417261) (lf 1417261)) (node (lf 1098997070428668052) (lf 1153051259327840312) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 3211529)) (node (node (lf 9961448974183116652550) (lf 7084324429206577840156) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 135252279746726) (lf 90169349013516) (lf 135252279746726) (lf 135252279746726)) (lf 6510321741) (lf 3342663)) (node (node (lf 118209782161559) (lf 8264961092519480180776) (lf 118209782161559) (lf 118209782161559)) (node (lf 680003) (lf 1153056754470141972) (lf 680003) (lf 680003)) (lf 16443613413) (lf 9664225296)) (node (node (lf 88255274414894044227608610) (lf 9298023803242437673012) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 13758980235) (lf 135254426697816) (lf 13758980235) (lf 13758980235)) (lf 202317522370664) (lf 819754099167117364)))) (node (node (node (node (lf 1204363) (lf 13423370312) (lf 1204363) (lf 1204363)) (node (lf 96218610196615) (lf 7527172407557188288576) (lf 96218610196615) (lf 96218610196615)) (node (lf 8707854107422429315212) (lf 1153022670682914852) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 135805122822326)) (node (node (lf 92919001391241) (lf 85772107743256) (lf 92919001391241) (lf 92919001391241)) (node (lf 385069) (lf 17180983304) (lf 385069) (lf 385069)) (node (lf 135804653068439) (lf 9076770970644182138950) (lf 135804653068439) (lf 135804653068439)) (lf 3490077)) (node (node (lf 9731956877) (lf 112160655638556) (lf 9731956877) (lf 9731956877)) (node (lf 106115288719541) (lf 91268994875406) (lf 106115288719541) (lf 106115288719541)) (lf 1827031) (lf 3490145)) (node (node (lf 48929945329673) (lf 8264925065921484406828) (lf 48929945329673) (lf 48929945329673)) (node (lf 12027736542807803314182) (lf 91270471270436) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16040911015) (lf 10939990040))) (node (node (node (lf 4630814725) (lf 6198790635077291409424) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241161) (lf 123158993305676) (lf 57727112241161) (lf 57727112241161)) (node (lf 1843401) (lf 1153022670817132582) (lf 1843401) (lf 1843401)) (lf 1007723)) (node (node (lf 1155085) (lf 7084360455804573614104) (lf 1155085) (lf 1155085)) (node (lf 532497) (lf 7969876220142187741192) (lf 532497) (lf 532497)) (node (lf 53332287234073) (lf 1153052360986968152) (lf 53332287234073) (lf 53332287234073)) (lf 3309863)) (node (node (lf 10268876947) (lf 95668115193886) (lf 10268876947) (lf 10268876947)) (node (lf 516147) (lf 1153022669206519822) (lf 516147) (lf 516147)) (lf 106994141370981130044981282) (lf 3449251)) (node (node (lf 972878684850667668) (lf 109962706092076) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 57729259970569) (lf 135251071254566) (lf 57729259970569) (lf 57729259970569)) (lf 128108541313192) (lf 13087522846))) (node (node (node (lf 1543626759) (lf 6346436645261274316816) (lf 1543626759) (lf 1543626759)) (node (lf 128104447402121) (lf 6051171642093026263048) (lf 128104447402121) (lf 128104447402121)) (node (lf 14161584277) (lf 8707908129171172032550) (lf 14161584277) (lf 14161584277)) (lf 3187075)) (node (node (lf 112710479093893) (lf 6346391615862070296604) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339772698647) (lf 1153040260990173192) (lf 31339772698647) (lf 31339772698647)) (lf 1007711) (lf 3522881)) (node (node (lf 47832446984211) (lf 138549069316126) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362592303) (lf 107762072190996) (lf 4362592303) (lf 4362592303)) (lf 1876069) (lf 774708755769425936)) (node (node (lf 14899470486) (lf 105564793733166) (lf 14899470486) (lf 14899470486)) (node (lf 15638012101) (lf 135253084520516) (lf 15638012101) (lf 15638012101)) (lf 1067481769849749676) (lf 1008913530458210348))) (node (node (node (lf 1122313) (lf 7527082309176361648144) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 6124994647185017716744) (lf 59926403915789) (lf 59926403915789)) (node (lf 65426915254343) (lf 8560181070686570725444) (lf 65426915254343) (lf 65426915254343)) (lf 3178765)) (node (node (lf 87420906365063) (lf 94568469331996) (lf 87420906365063) (lf 87420906365063)) (node (lf 1515577) (lf 118756651761676) (lf 1515577) (lf 1515577)) (lf 6241755165) (lf 3457357)) (node (node (lf 118208171532423) (lf 105564391079976) (lf 118208171532423) (lf 118208171532423)) (node (lf 1728707) (lf 127553416003606) (lf 1728707) (lf 1728707)) (lf 16443547813) (lf 774708756306296856)) (node (node (lf 99517413531813) (lf 9298077846437966217268) (lf 99517413531813) (lf 99517413531813)) (node (lf 59928551661581) (lf 135255500439656) (lf 59928551661581) (lf 59928551661581)) (lf 2007157) (lf 1008913530995081268))))) (node (node (node (node (node (lf 90117) (lf 864791194952532022) (lf 90117) (lf 90117)) (node (lf 8412526040113757855906) (lf 123157382692916) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13758980293) (lf 135255903092846) (lf 13758980293) (lf 13758980293)) (lf 16980549875)) (node (node (lf 79791760533807327459983364) (lf 7379562399781945344016) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154436111) (lf 90169080578056) (lf 3154436111) (lf 3154436111)) (node (lf 103367511432038939215151126) (lf 8707836088069808390212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211535)) (node (node (lf 10671480971) (lf 8264952078723155656732) (lf 10671480971) (lf 10671480971)) (node (lf 4362543159) (lf 6789140486433576091660) (lf 4362543159) (lf 4362543159)) (lf 1810637) (lf 3424599)) (node (node (lf 7896026202252887867526) (lf 112161460944936) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11953940561512599404548) (lf 7305658333195195957270) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 7047274535) (lf 810731500307120152))) (node (node (node (lf 7158066364012550996100) (lf 13691805772) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 112163071557696) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1958087) (lf 9002902910864219226148) (lf 1958087) (lf 1958087)) (lf 7986815033)) (node (node (lf 7379382255801213173892) (lf 7084306412609045069848) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 532527) (lf 8781388844198808289288) (lf 532527) (lf 532527)) (node (lf 9076770979996205891734) (lf 8781713137456840015942) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3522847)) (node (node (lf 10134659219) (lf 6346436652957855711262) (lf 10134659219) (lf 10134659219)) (node (lf 101717107875993) (lf 129751902421006) (lf 101717107875993) (lf 101717107875993)) (lf 1585320401457348696) (lf 3359083)) (node (node (lf 84122774184073) (lf 98967589650476) (lf 84122774184073) (lf 84122774184073)) (node (lf 14430036103) (lf 127554355527716) (lf 14430036103) (lf 14430036103)) (lf 860263) (lf 810737553593761820))) (node (node (node (lf 10000375941) (lf 6641530507245635469328) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999397) (lf 138553498501216) (lf 57728185999397) (lf 57728185999397)) (node (lf 15101141137) (lf 9076680881059448520742) (lf 15101141137) (lf 15101141137)) (lf 141304224719085)) (node (node (lf 80999653353768227677749252) (lf 105563317338136) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 64325255864371) (lf 7969885227341442498568) (lf 64325255864371) (lf 64325255864371)) (node (lf 14564384921) (lf 1153051262549065832) (lf 14564384921) (lf 14564384921)) (lf 3359031)) (node (node (lf 10268876933) (lf 7896071241543333707806) (lf 10268876933) (lf 10268876933)) (node (lf 1581237) (lf 1153030365788028942) (lf 1581237) (lf 1581237)) (lf 1876131) (lf 3391869)) (node (node (lf 253979) (lf 9298167914032467279916) (lf 253979) (lf 253979)) (node (lf 12101532535098123517960) (lf 127555697705016) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 1941613) (lf 1134999476013858856))) (node (node (node (lf 4765048839) (lf 6420241635954756255760) (lf 4765048839) (lf 4765048839)) (node (lf 828755251310133384) (lf 9002650693891923230728) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16443449493) (lf 8781532985775163473976) (lf 16443449493) (lf 16443449493)) (lf 3350935)) (node (node (lf 7527046286980775231620) (lf 6346436651858344083484) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93696104703966975552176150) (lf 1153051256106614792) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 104576584825608356753915930) (lf 3260741)) (node (node (lf 100615582834835) (lf 9297933724652820332584) (lf 100615582834835) (lf 100615582834835)) (node (lf 175926223028280) (lf 17181081620) (lf 175926223028280) (lf 175926223028280)) (lf 7852564549) (lf 864770297587589136)) (node (node (lf 352291) (lf 117659421818926) (lf 352291) (lf 352291)) (node (lf 14564270217) (lf 134153707094086) (lf 14564270217) (lf 14564270217)) (lf 16040943791) (lf 13087637548)))) (node (node (node (node (lf 1204357) (lf 1135012667535654947) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 109963377180726) (lf 1368103) (lf 1368103)) (node (lf 14832738501) (lf 17181884534) (lf 14832738501) (lf 14832738501)) (lf 2023543)) (node (node (lf 79791760605869320014209028) (lf 9298059812248247402512) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 131403384938639) (lf 108860778528776) (lf 131403384938639) (lf 131403384938639)) (node (lf 122610110881991) (lf 1153049061109858372) (lf 122610110881991) (lf 122610110881991)) (lf 3277077)) (node (node (lf 6420178585566483398790) (lf 100066027552796) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4362543157) (lf 8707691942095406694412) (lf 4362543157) (lf 4362543157)) (lf 1826911) (lf 3391835)) (node (node (lf 13745439023113) (lf 123156577386536) (lf 13745439023113) (lf 13745439023113)) (node (lf 15369609413) (lf 8560181045397803286550) (lf 15369609413) (lf 15369609413)) (lf 7986798631) (lf 900803493190197272))) (node (node (node (lf 2483101701) (lf 1135030262339436640) (lf 2483101701) (lf 2483101701)) (node (lf 31338833174565) (lf 138551351017536) (lf 31338833174565) (lf 31338833174565)) (node (lf 13624729743) (lf 8707836070477622345764) (lf 13624729743) (lf 13624729743)) (lf 7852466233)) (node (node (lf 7379454317793767399556) (lf 7527046284777389129752) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 368681) (lf 7305658325498614562824) (lf 368681) (lf 368681)) (node (lf 53332287348809) (lf 1153056757825585222) (lf 53332287348809) (lf 53332287348809)) (lf 3260709)) (node (node (lf 1220629) (lf 92369580261406) (lf 1220629) (lf 1220629)) (node (lf 106115288604825) (lf 17181032462) (lf 106115288604825) (lf 106115288604825)) (lf 193520556802136) (lf 3457393)) (node (node (lf 119309428007063) (lf 7379562415175108132908) (lf 119309428007063) (lf 119309428007063)) (node (lf 57729259987013) (lf 17181212708) (lf 57729259987013) (lf 57729259987013)) (lf 7047028777) (lf 13087506460))) (node (node (node (lf 13221666949) (lf 6198817656675055681552) (lf 13221666949) (lf 13221666949)) (node (lf 7046766601) (lf 14496522328) (lf 7046766601) (lf 7046766601)) (node (lf 1728659) (lf 8781541983078813581350) (lf 1728659) (lf 1728659)) (lf 17249042656)) (node (node (lf 112709673787531) (lf 9298077831044803428376) (lf 112709673787531) (lf 112709673787531)) (node (lf 64324987297813) (lf 9002902895471056437256) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101272217) (lf 1153055660864077932) (lf 15101272217) (lf 15101272217)) (lf 3359035)) (node (node (lf 12147925125) (lf 109961766567966) (lf 12147925125) (lf 12147925125)) (node (lf 1482925) (lf 8707908115977032499214) (lf 1482925) (lf 1482925)) (lf 1892515) (lf 3506557)) (node (node (lf 120956816359564) (lf 98967723868206) (lf 120956816359564) (lf 120956816359564)) (node (lf 110514274869385) (lf 17181376568) (lf 110514274869385) (lf 110514274869385)) (lf 8389500973) (lf 783720904101576748))) (node (node (node (lf 13355786375) (lf 7379472327789397770256) (lf 13355786375) (lf 13355786375)) (node (lf 1044936279962452104) (lf 6051198663690790535176) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1098999269854691524) (lf 8707836081472738623544) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 3514795)) (node (node (lf 25840603750411) (lf 6420241642551826022428) (lf 25840603750411) (lf 25840603750411)) (node (lf 135802102669463) (lf 1153055654153191432) (lf 135802102669463) (lf 135802102669463)) (lf 1827019) (lf 3211591)) (node (node (lf 118208171548823) (lf 8264952085320225423400) (lf 118208171548823) (lf 118208171548823)) (node (lf 565315) (lf 1153040261795479572) (lf 565315) (lf 565315)) (lf 16443580645) (lf 1134996725959720976)) (node (node (lf 1351717) (lf 100067638165556) (lf 1351717) (lf 1351717)) (node (lf 7181279307) (lf 129756868477016) (lf 7181279307) (lf 7181279307)) (lf 909421) (lf 1008901984982138926)))) (node (node (node (node (lf 1204359) (lf 12885450816) (lf 1204359) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 9298167919530025418806) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130306960629957) (lf 8707610890496253411364) (lf 130306960629957) (lf 130306960629957)) (lf 135805928259766)) (node (node (lf 84122371432581) (lf 123154966773776) (lf 84122371432581) (lf 84122371432581)) (node (lf 130853629116558) (lf 130851011411976) (lf 130853629116558) (lf 130853629116558)) (node (lf 135804250415255) (lf 8560262136579375169606) (lf 135804250415255) (lf 135804250415255)) (lf 3391773)) (node (node (lf 1140973577) (lf 105563585773596) (lf 1140973577) (lf 1140973577)) (node (lf 4362543145) (lf 7231799294908138962958) (lf 4362543145) (lf 4362543145)) (lf 15101321431) (lf 3408225)) (node (node (lf 48929945346057) (lf 7379481350381815316524) (lf 48929945346057) (lf 48929945346057)) (node (lf 56630687899719) (lf 1153040261929697302) (lf 56630687899719) (lf 56630687899719)) (lf 15638257863) (lf 963877532842246168))) (node (node (node (lf 4630618117) (lf 16912449603) (lf 4630618117) (lf 4630618117)) (node (lf 2751782921) (lf 138551887888456) (lf 2751782921) (lf 2751782921)) (node (lf 1679561) (lf 1153051257985663012) (lf 1679561) (lf 1679561)) (lf 1693418338057388088)) (node (node (lf 13624254603) (lf 9297942723055982067736) (lf 13624254603) (lf 13624254603)) (node (lf 4362412049) (lf 1153012773199069192) (lf 4362412049) (lf 4362412049)) (node (lf 48934106505241) (lf 8781713147352444665944) (lf 48934106505241) (lf 48934106505241)) (lf 3211559)) (node (node (lf 29139004465157) (lf 9297933719155262193694) (lf 29139004465157) (lf 29139004465157)) (node (lf 833265998702641304) (lf 7305658328797149446158) (lf 833265998702641304) (lf 833265998702641304)) (lf 17248821469) (lf 3252619)) (node (node (lf 119309428007049) (lf 105564659515436) (lf 119309428007049) (lf 119309428007049)) (node (lf 57729259986953) (lf 127554489745446) (lf 57729259986953) (lf 57729259986953)) (lf 128108541542568) (lf 1134996726899245086))) (node (node (node (lf 1543577607) (lf 7526983229984559317008) (lf 1543577607) (lf 1543577607)) (node (lf 128104447402149) (lf 5460875831733246869512) (lf 128104447402149) (lf 128104447402149)) (node (lf 16443449555) (lf 8781623047872106397734) (lf 16443449555) (lf 16443449555)) (lf 17248813248)) (node (node (lf 95118293082253) (lf 117657945423896) (lf 95118293082253) (lf 95118293082253)) (node (lf 134702322458773) (lf 8707836055084459556872) (lf 134702322458773) (lf 134702322458773)) (lf 761939) (lf 3408193)) (node (node (lf 47830836387863) (lf 117658348077086) (lf 47830836387863) (lf 47830836387863)) (node (lf 2072749) (lf 82473304375316) (lf 2072749) (lf 2072749)) (lf 1990851) (lf 734170311808974864)) (node (node (lf 10551960982613777399822) (lf 7896071250339426730030) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128107668906183) (lf 129755526299716) (lf 128107668906183) (lf 128107668906183)) (lf 139104127590573) (lf 864785697394393132))) (node (node (node (lf 11208417415) (lf 7527055287578597376016) (lf 11208417415) (lf 11208417415)) (node (lf 3020201997) (lf 8781316786604770230280) (lf 3020201997) (lf 3020201997)) (node (lf 1098999269451923604) (lf 1153052358839484472) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 3227913)) (node (node (lf 87420906365067) (lf 7527046286976412385308) (lf 87420906365067) (lf 87420906365067)) (node (lf 135252279746710) (lf 101164465455116) (lf 135252279746710) (lf 135252279746710)) (lf 8389402717) (lf 3408201)) (node (node (lf 100615985488019) (lf 100066832859176) (lf 100615985488019) (lf 100615985488019)) (node (lf 1614019) (lf 107762206408726) (lf 1614019) (lf 1614019)) (lf 15906676933) (lf 13087408144)) (node (node (lf 88255274378863047984037892) (lf 105565196386356) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663115) (lf 17181638744) (lf 1663115) (lf 1663115)) (lf 7986913395) (lf 864790095440904244)))) (node (node (node (node (lf 1335435) (lf 963882483530252364) (lf 1335435) (lf 1335435)) (node (lf 100617059360903) (lf 9298059838636526469184) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663175) (lf 1153029267752779812) (lf 1663175) (lf 1663175)) (lf 7986913385)) (node (node (lf 110511187435657) (lf 7379409281792660979736) (lf 110511187435657) (lf 110511187435657)) (node (lf 4362461225) (lf 6125057697579801018376) (lf 4362461225) (lf 4362461225)) (node (lf 135804116066455) (lf 1153040265150922822) (lf 135804116066455) (lf 135804116066455)) (lf 3522845)) (node (node (lf 9731956873) (lf 8265105201110486532124) (lf 9731956873) (lf 9731956873)) (node (lf 101717107974313) (lf 107761669537806) (lf 101717107974313) (lf 101717107974313)) (lf 14967038111) (lf 3514795)) (node (node (lf 48932092846101) (lf 9297942734051098345516) (lf 48932092846101) (lf 48932092846101)) (node (lf 98531217821732469624815622) (lf 101166076067876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16577781959) (lf 10201096216))) (node (node (node (lf 9463472261) (lf 83572547584016) (lf 9463472261) (lf 9463472261)) (node (lf 3825541157) (lf 138552156323916) (lf 3825541157) (lf 3825541157)) (node (lf 1646737) (lf 7305793449980110340134) (lf 1646737) (lf 1646737)) (lf 2072701)) (node (node (lf 24740957921293) (lf 98966247473176) (lf 24740957921293) (lf 24740957921293)) (node (lf 11215908652483279650832) (lf 8560172030501967134728) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 6510288921) (lf 1153055659521900632) (lf 6510288921) (lf 6510288921)) (lf 3326247)) (node (node (lf 10537312403) (lf 98966650126366) (lf 10537312403) (lf 10537312403)) (node (lf 516123) (lf 1153029266276384782) (lf 516123) (lf 516123)) (lf 1892581) (lf 3539321)) (node (node (lf 7969822186296669536392) (lf 8265060173910305767468) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 57730333745161) (lf 17181229094) (lf 57730333745161) (lf 57730333745161)) (lf 128108407095464) (lf 774711505823563816))) (node (node (node (lf 2617368583) (lf 7084306408210998558736) (lf 2617368583) (lf 2617368583)) (node (lf 101716168319113) (lf 7305550239107557474312) (lf 101716168319113) (lf 101716168319113)) (node (lf 16443482329) (lf 1153049059096592422) (lf 16443482329) (lf 16443482329)) (lf 3227907)) (node (node (lf 6346382602072256233604) (lf 7084261378811794538524) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 65424767508519) (lf 8707908112678497615880) (lf 65424767508519) (lf 65424767508519)) (lf 778267) (lf 3547567)) (node (node (lf 30238650327047) (lf 6420241649148895789096) (lf 30238650327047) (lf 30238650327047)) (node (lf 4362592287) (lf 118757188632596) (lf 4362592287) (lf 4362592287)) (lf 7047258181) (lf 783715955024183312)) (node (node (lf 14899470478) (lf 109962840309806) (lf 14899470478) (lf 14899470478)) (node (lf 13490495625) (lf 17181474884) (lf 13490495625) (lf 13490495625)) (lf 1135037413930401964) (lf 1135001672419213347))) (node (node (node (lf 22541666230281) (lf 98965710602256) (lf 22541666230281) (lf 22541666230281)) (node (lf 130303739076749) (lf 7305586267904576503816) (lf 130303739076749) (lf 130303739076749)) (node (lf 48934106488855) (lf 8707755023276515573828) (lf 48934106488855) (lf 48934106488855)) (lf 3195149)) (node (node (lf 96216999387271) (lf 6641611578635998052380) (lf 96216999387271) (lf 96216999387271)) (node (lf 35737953558581) (lf 127552744914956) (lf 35737953558581) (lf 35737953558581)) (lf 8389369885) (lf 3490125)) (node (node (lf 118209782210711) (lf 7896107275837910876200) (lf 118209782210711) (lf 118209782210711)) (node (lf 1613893) (lf 129752439291926) (lf 1613893) (lf 1613893)) (lf 15369543845) (lf 774702703288090648)) (node (node (lf 95119098552453) (lf 112162266251316) (lf 95119098552453) (lf 95119098552453)) (node (lf 12249124504285601153092) (lf 17181769832) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 7852679221) (lf 1135006073083625524))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 12215148598) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 138550545711156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13758980237) (lf 17181818990) (lf 13758980237) (lf 13758980237)) (lf 16980549861)) (node (node (lf 79791760605864921497911300) (lf 7527136352371890192400) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449468967) (lf 91268592222216) (lf 7449468967) (lf 7449468967)) (node (lf 103367511405016791359471638) (lf 8781623064364780814404) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3244303)) (node (node (lf 11745222795) (lf 98966515908636) (lf 11745222795) (lf 11745222795)) (node (lf 3825655849) (lf 7969732107153134878732) (lf 3825655849) (lf 3825655849)) (lf 2072797) (lf 3490135)) (node (node (lf 7896026205551489900678) (lf 8265105207707556298792) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 13758963909) (lf 7969741119849947774998) (lf 13758963909) (lf 13758963909)) (lf 7449927751) (lf 878300893584719896))) (node (node (node (lf 1089541) (lf 14362632278) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 9298122889031309770816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630351) (lf 9076689887159191650340) (lf 1630351) (lf 1630351)) (lf 7986683961)) (node (node (lf 7379454313395251101828) (lf 92369177608216) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 385041) (lf 9002749773083725561864) (lf 385041) (lf 385041)) (node (lf 9076798002144061472918) (lf 9003074066341757288518) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3178789)) (node (node (lf 14161191059) (lf 7084306415907579953182) (lf 14161191059) (lf 14161191059)) (node (lf 106115288703145) (lf 130851414065166) (lf 106115288703145) (lf 106115288703145)) (lf 1585320401457348696) (lf 3391851)) (node (node (lf 101715094462613) (lf 7084369473998944649260) (lf 101715094462613) (lf 101715094462613)) (node (lf 8486466154191170060422) (lf 129753378816036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 860261) (lf 864780749122306076))) (node (node (node (lf 11074117765) (lf 7084252365015470014480) (lf 11074117765) (lf 11074117765)) (node (lf 57727112224777) (lf 12349038648) (lf 57727112224777) (lf 57727112224777)) (node (lf 123158994157712) (lf 1153029267886997542) (lf 123158994157712) (lf 123158994157712)) (lf 17249050861)) (node (node (lf 81000834017446539126980612) (lf 7896107267041817853976) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339638464533) (lf 8560181037701221892104) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709622509721) (lf 1153055660595642472) (lf 123709622509721) (lf 123709622509721)) (lf 3424567)) (node (node (lf 12147957909) (lf 8265006123018195828766) (lf 12147957909) (lf 12147957909)) (node (lf 1581229) (lf 8707836058382994440206) (lf 1581229) (lf 1581229)) (lf 1925351) (lf 3416479)) (node (node (lf 1286173) (lf 123156845821996) (lf 1286173) (lf 1286173)) (node (lf 13490512069) (lf 129754720993336) (lf 13490512069) (lf 13490512069)) (lf 7315742797) (lf 11275624488))) (node (node (node (lf 9597689991) (lf 6641602564839673528336) (lf 9597689991) (lf 9597689991)) (node (lf 1044936279962468516) (lf 9076437670186895654920) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16443482309) (lf 1153029269094957112) (lf 16443482309) (lf 16443482309)) (lf 3416479)) (node (node (lf 7527046286980976582788) (lf 7084306414808068325404) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 93696104730989123407757334) (lf 9003083039456151584776) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1827037) (lf 3293509)) (node (node (lf 118207768879251) (lf 94569274638376) (lf 118207768879251) (lf 118207768879251)) (node (lf 17248559289) (lf 1153022669609173012) (lf 17248559289) (lf 17248559289)) (lf 7852564517) (lf 864780748316999696)) (node (node (lf 417827) (lf 123156980039726) (lf 417827) (lf 417827)) (node (lf 15638012041) (lf 135253218738246) (lf 15638012041) (lf 15638012041)) (lf 16040911023) (lf 810743601377476654)))) (node (node (node (node (lf 1335429) (lf 1135012670153392192) (lf 1335429) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 112162400469046) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15906480325) (lf 7231871364596804927524) (lf 15906480325) (lf 15906480325)) (lf 7986798679)) (node (node (lf 84122371432583) (lf 109960827043856) (lf 84122371432583) (lf 84122371432583)) (node (lf 11745411214) (lf 118756383326216) (lf 11745411214) (lf 11745411214)) (node (lf 135804653084887) (lf 1153051260133146692) (lf 135804653084887) (lf 135804653084887)) (lf 3408153)) (node (node (lf 1187857) (lf 7379562406379015110684) (lf 1187857) (lf 1187857)) (node (lf 31339638497305) (lf 8707836057283482812428) (lf 31339638497305) (lf 31339638497305)) (lf 6510338135) (lf 3539291)) (node (node (lf 31337759301653) (lf 138549740404776) (lf 31337759301653) (lf 31337759301653)) (node (lf 13758931077) (lf 1153030366324899862) (lf 13758931077) (lf 13758931077)) (lf 6912794663) (lf 918817891968114712))) (node (node (node (lf 4630585349) (lf 15033172035) (lf 4630585349) (lf 4630585349)) (node (lf 22542605918217) (lf 112163608428616) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966907023) (lf 1153040262869221412) (lf 14966907023) (lf 14966907023)) (lf 7047159865)) (node (node (lf 1138699) (lf 9297933715856727310360) (lf 1138699) (lf 1138699)) (node (lf 4362444817) (lf 7969741112153366380552) (lf 4362444817) (lf 4362444817)) (node (lf 6510288983) (lf 8707908156658962727000) (lf 6510288983) (lf 6510288983)) (lf 3309861)) (node (node (lf 15944596496403) (lf 6420241643651337650206) (lf 15944596496403) (lf 15944596496403)) (node (lf 7084382990303170461848) (lf 7305649321597894688782) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 15101321433) (lf 3482023)) (node (node (lf 101715094446217) (lf 7527136367765052981292) (lf 101715094446217) (lf 101715094446217)) (node (lf 40136939708425) (lf 107763280150566) (lf 40136939708425) (lf 40136939708425)) (lf 128108608430249) (lf 756694358199435294))) (node (node (node (lf 13221798021) (lf 6346391609265000529936) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999369) (lf 15570264168) (lf 57728185999369) (lf 57728185999369)) (node (lf 14430134419) (lf 1153030367398641702) (lf 14430134419) (lf 14430134419)) (lf 17249042624)) (node (node (lf 86321394720901) (lf 112160387203096) (lf 86321394720901) (lf 86321394720901)) (node (lf 11363716797751741530132) (lf 9076689871766028861448) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14564270233) (lf 1153055660998295662) (lf 14564270233) (lf 14564270233)) (lf 3391803)) (node (node (lf 6641530511650192507012) (lf 9298077834343338311710) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482909) (lf 1153051256509267982) (lf 1482909) (lf 1482909)) (lf 1990891) (lf 3539325)) (node (node (lf 1302559) (lf 100067235512366) (lf 1302559) (lf 1302559)) (node (lf 14564270279) (lf 108864805060676) (lf 14564270279) (lf 14564270279)) (lf 7315497005) (lf 810742494416699427))) (node (node (node (lf 10134610055) (lf 94567664025616) (lf 10134610055) (lf 10134610055)) (node (lf 3154485291) (lf 6124985639985762959368) (lf 3154485291) (lf 3154485291)) (node (lf 990910679371776148) (lf 9076770962947600744504) (lf 990910679371776148) (lf 990910679371776148)) (lf 3547567)) (node (node (lf 25840603750407) (lf 6641602571436743295004) (lf 25840603750407) (lf 25840603750407)) (node (lf 135801968320663) (lf 1153056753664835592) (lf 135801968320663) (lf 135801968320663)) (lf 1728715) (lf 3227975)) (node (node (lf 100615582834823) (lf 98967321215016) (lf 100615582834823) (lf 100615582834823)) (node (lf 581699) (lf 8707908119275567382548) (lf 581699) (lf 581699)) (lf 15638241477) (lf 9663963152)) (node (node (lf 29140078370853) (lf 7527136372163099492404) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679563) (lf 130856380121176) (lf 1679563) (lf 1679563)) (lf 909417) (lf 1135002774548742190)))) (node (node (node (node (lf 1335431) (lf 13087801408) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 123157516910646) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121509793800333) (lf 1153012775078117412) (lf 121509793800333) (lf 121509793800333)) (lf 135805928128694)) (node (node (lf 92919001325701) (lf 138548129792016) (lf 92919001325701) (lf 92919001325701)) (node (lf 4362461229) (lf 134149546344456) (lf 4362461229) (lf 4362461229)) (node (lf 118211661586583) (lf 8707836089169320017990) (lf 118211661586583) (lf 118211661586583)) (lf 3440925)) (node (node (lf 1140957193) (lf 109961632350236) (lf 1140957193) (lf 1140957193)) (node (lf 4362543129) (lf 7305586271203111387150) (lf 4362543129) (lf 4362543129)) (lf 1843423) (lf 3440993)) (node (node (lf 48932092846103) (lf 7527055302971760164908) (lf 48932092846103) (lf 48932092846103)) (node (lf 12027736550504451858498) (lf 9076843001849941131286) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 15638257831) (lf 1008913529116033048))) (node (node (node (lf 2483200005) (lf 16913031292) (lf 2483200005) (lf 2483200005)) (node (lf 7046766631) (lf 117661435084876) (lf 7046766631) (lf 7046766631)) (node (lf 1843405) (lf 1153052357497307172) (lf 1843405) (lf 1843405)) (lf 1693417238545760312)) (node (node (lf 13624270987) (lf 95667712540696) (lf 13624270987) (lf 13624270987)) (node (lf 532521) (lf 1153022668803866632) (lf 532521) (lf 532521)) (node (lf 5973401625) (lf 9003074076237361938520) (lf 5973401625) (lf 5973401625)) (lf 3227943)) (node (node (lf 10182836929063844724740) (lf 94568603549726) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 864792845495894168) (lf 7969741115451901263886) (lf 864792845495894168) (lf 864792845495894168)) (lf 17248821465) (lf 3375481)) (node (node (lf 828746454143238280) (lf 7527172396562072010796) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 57730333745221) (lf 129753513033766) (lf 57730333745221) (lf 57730333745221)) (lf 1049465172316979368) (lf 10940039198))) (node (node (node (lf 2617319431) (lf 9297870661063897497616) (lf 2617319431) (lf 2617319431)) (node (lf 101716168335497) (lf 5534662808028219293704) (lf 101716168335497) (lf 101716168335497)) (node (lf 14564352149) (lf 9076770953051996094502) (lf 14564352149) (lf 14564352149)) (lf 141304157438144)) (node (node (lf 112710479126669) (lf 123155503644696) (lf 112710479126669) (lf 112710479126669)) (node (lf 1098979476296204436) (lf 8781623031379431981064) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 778323) (lf 3440961)) (node (node (lf 47832447000599) (lf 9298167906335885885470) (lf 47832447000599) (lf 47832447000599)) (node (lf 2072733) (lf 1153003977911222292) (lf 2072733) (lf 2072733)) (lf 1990819) (lf 878285499884830736)) (node (node (lf 10671538318) (lf 8265006131814288850990) (lf 10671538318) (lf 10671538318)) (node (lf 128106595147913) (lf 130855037943876) (lf 128106595147913) (lf 128106595147913)) (lf 1135037413930598604) (lf 918841537910636588))) (node (node (node (lf 13355901063) (lf 9297942718657935556624) (lf 13355901063) (lf 13355901063)) (node (lf 7315234853) (lf 1153002877594271752) (lf 7315234853) (lf 7315234853)) (node (lf 1098999269854576788) (lf 1153056756886061112) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 3293449)) (node (node (lf 96216999387275) (lf 7895981168451274506268) (lf 96216999387275) (lf 96216999387275)) (node (lf 1107986675685179542) (lf 107761535320076) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 6510321693) (lf 3457353)) (node (node (lf 118208171532435) (lf 8265006128515753967656) (lf 118208171532435) (lf 118208171532435)) (node (lf 1630403) (lf 108861718052886) (lf 1630403) (lf 1630403)) (lf 15906676901) (lf 711652308504789016)) (node (node (lf 88255274414891845003001860) (lf 109963242962996) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1679437) (lf 129757942218856) (lf 1679437) (lf 1679437)) (lf 16577896691) (lf 918841538447507508)))) (node (node (node (node (lf 1597579) (lf 1008918477656555596) (lf 1597579) (lf 1597579)) (node (lf 6715398561535624495238) (lf 109964048269376) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1958091) (lf 7969885242734605287460) (lf 1958091) (lf 1958091)) (lf 7986913369)) (node (node (lf 110512261177481) (lf 7895918115857467949080) (lf 110512261177481) (lf 110512261177481)) (node (lf 3154452497) (lf 7305649318299359805448) (lf 3154452497) (lf 3154452497)) (node (lf 9076798002144061571270) (lf 8707908146763358076998) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3359007)) (node (node (lf 9731940489) (lf 117658213859356) (lf 9731940489) (lf 9731940489)) (node (lf 101717107974297) (lf 108861181181966) (lf 101717107974297) (lf 101717107974297)) (lf 1826975) (lf 3539297)) (node (node (lf 48932092846089) (lf 95669054717996) (lf 48932092846089) (lf 48932092846089)) (node (lf 12027736550504384708614) (lf 107763145932836) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16577781927) (lf 756694358065217564))) (node (node (node (lf 10000343173) (lf 5829873768000938803216) (lf 10000343173) (lf 10000343173)) (node (lf 2751766537) (lf 9298167937122211463254) (lf 2751766537) (lf 2751766537)) (node (lf 1843345) (lf 7969876236634862157862) (lf 1843345) (lf 1843345)) (lf 14020088513050675347548)) (node (node (lf 42333143965709) (lf 7084369463003828371480) (lf 42333143965709) (lf 42333143965709)) (node (lf 3691421747) (lf 8707745983091911983112) (lf 3691421747) (lf 3691421747)) (node (lf 5973286937) (lf 1153056759033544792) (lf 5973286937) (lf 5973286937)) (lf 3244337)) (node (node (lf 86321931657349) (lf 9297978755151535980574) (lf 86321931657349) (lf 86321931657349)) (node (lf 1007679) (lf 7969885230639977381902) (lf 1007679) (lf 1007679)) (lf 1925349) (lf 3187075)) (node (node (lf 972878684850667656) (lf 112161729380396) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12101532535098123534404) (lf 107764488110136) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 109412288176133265261412394) (lf 783718705078321192))) (node (node (node (lf 4764852231) (lf 7527028265980833103888) (lf 4764852231) (lf 4764852231)) (node (lf 128105521160357) (lf 7969633025762309292040) (lf 128105521160357) (lf 128105521160357)) (node (lf 14832836757) (lf 8781713119864653971494) (lf 14832836757) (lf 14832836757)) (lf 3260675)) (node (node (lf 7526974222789667537028) (lf 7526983236581629083676) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 65424633159703) (lf 1153049057083326472) (lf 65424633159703) (lf 65424633159703)) (lf 680011) (lf 3178821)) (node (node (lf 47830836371463) (lf 6715389554328785485864) (lf 47830836371463) (lf 47830836371463)) (node (lf 4228309023) (lf 127553281785876) (lf 4228309023) (lf 4228309023)) (lf 7047258149) (lf 810737552788455440)) (node (node (lf 122056462221454) (lf 8265060175009817395246) (lf 122056462221454) (lf 122056462221454)) (node (lf 128107668906181) (lf 118760544075846) (lf 128107668906181) (lf 128107668906181)) (lf 9298226494919463764140) (lf 1135001675037114412))) (node (node (node (lf 40133852274697) (lf 7084369458605781860368) (lf 40133852274697) (lf 40133852274697)) (node (lf 129753983254668) (lf 7969669054559328321544) (lf 129753983254668) (lf 129753983254668)) (node (lf 65426915254295) (lf 8781541999571487998020) (lf 65426915254295) (lf 65426915254295)) (lf 3244301)) (node (node (lf 96217938927759) (lf 7084333436405832597532) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339772813337) (lf 129751768203276) (lf 31339772813337) (lf 31339772813337)) (lf 1843421) (lf 3539277)) (node (node (lf 6715326495144419672198) (lf 8265042157312772997160) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 42336097181701) (lf 134150485868566) (lf 42336097181701) (lf 42336097181701)) (lf 1892455) (lf 878296495538143256)) (node (node (lf 99517145063557) (lf 8265105214304626065460) (lf 99517145063557) (lf 99517145063557)) (node (lf 12249052438445024641036) (lf 134156257230956) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 8389566517) (lf 12080021539))))) (node (node (node (node (node (lf 1106053) (lf 12214362166) (lf 1106053) (lf 1106053)) (node (lf 8412526037914533249156) (lf 9298023804341949300790) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130305886871749) (lf 135256305746036) (lf 130305886871749) (lf 130305886871749)) (lf 16980549813)) (node (node (lf 79791760605869319544422404) (lf 9298023783451228373008) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7449468943) (lf 101164197019656) (lf 7449468943) (lf 7449468943)) (node (lf 103367511432038939215052822) (lf 1153040265016705092) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3293455)) (node (node (lf 10671480967) (lf 7084369465202851627036) (lf 10671480967) (lf 10671480967)) (node (lf 3825655833) (lf 7305739392490930634764) (lf 3825655833) (lf 3825655833)) (lf 1810589) (lf 3539287)) (node (node (lf 7896026205551422750854) (lf 117659019165736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 15369576645) (lf 7969822184643240591382) (lf 15369576645) (lf 15369576645)) (lf 7449927719) (lf 819744752580083736))) (node (node (node (lf 872488965) (lf 14362001475) (lf 872488965) (lf 872488965)) (node (lf 1384489) (lf 117660629778496) (lf 1384489) (lf 1384489)) (node (lf 1958031) (lf 1153030367264423972) (lf 1958031) (lf 1958031)) (lf 7852597337)) (node (node (lf 7379454317793297612932) (lf 6420241640352802766872) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4362444841) (lf 1153011673687425032) (lf 4362444841) (lf 4362444841)) (node (lf 9076798001593970114710) (lf 1153051260267364422) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195173)) (node (node (lf 14161207443) (lf 7895963155152276619294) (lf 14161207443) (lf 14161207443)) (node (lf 106115288703129) (lf 134149948997646) (lf 106115288703129) (lf 106115288703129)) (lf 193520556818524) (lf 3285391)) (node (node (lf 101715094462601) (lf 9297978762848117375020) (lf 101715094462601) (lf 101715094462601)) (node (lf 1646665) (lf 134151425392676) (lf 1646665) (lf 1646665)) (lf 860233) (lf 10940022812))) (node (node (node (lf 13221601413) (lf 7526974222785304559632) (lf 13221601413) (lf 13221601413)) (node (lf 3825541129) (lf 13154345028) (lf 3825541129) (lf 3825541129)) (node (lf 1761491) (lf 7969885243834116915238) (lf 1761491) (lf 1761491)) (lf 1153060609204256988)) (node (node (lf 86321394720907) (lf 109961363914776) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325255864357) (lf 8707754990291166740488) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441666201) (lf 1153056760107286632) (lf 119311441666201) (lf 119311441666201)) (lf 3506487)) (node (node (lf 10537312389) (lf 9298023791147809767454) (lf 10537312389) (lf 10537312389)) (node (lf 1581213) (lf 8781623034677966864398) (lf 1581213) (lf 1581213)) (lf 1990887) (lf 3441021)) (node (node (lf 1279072873654468628) (lf 138550008840236) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 119310502125765) (lf 134152767569976) (lf 119310502125765) (lf 119310502125765)) (lf 7315693645) (lf 13087604776))) (node (node (node (lf 10134560903) (lf 6715389541134645952528) (lf 10134560903) (lf 10134560903)) (node (lf 1044928033423917192) (lf 1152999579059339272) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14832672917) (lf 1153030368606601272) (lf 14832672917) (lf 14832672917)) (lf 3449251)) (node (node (lf 1171471) (lf 8264898035527627112476) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 9076870015751124008968) (lf 101717107859607) (lf 101717107859607)) (lf 1810643) (lf 3342661)) (node (node (lf 87421443301511) (lf 8264925063722461151272) (lf 87421443301511) (lf 87421443301511)) (node (lf 17181450424) (lf 9002893894868871446548) (lf 17181450424) (lf 17181450424)) (lf 6778560549) (lf 918841536031588368)) (node (node (lf 1351843) (lf 138550143057966) (lf 1351843) (lf 1351843)) (node (lf 128107668906121) (lf 17181491270) (lf 128107668906121) (lf 128107668906121)) (lf 131407344877742) (lf 819750800632234030)))) (node (node (node (node (lf 1597573) (lf 12885426211) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952419553314) (lf 8265105215404137693238) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 13758931085) (lf 7305658340891777351716) (lf 13758931085) (lf 13758931085)) (lf 7986667575)) (node (node (lf 92919001325703) (lf 112159850332176) (lf 92919001325703) (lf 92919001325703)) (node (lf 15973343398) (lf 127552476479496) (lf 15973343398) (lf 15973343398)) (node (lf 135804250415303) (lf 1153052359644790852) (lf 135804250415303) (lf 135804250415303)) (lf 3424537)) (node (node (lf 9346855575561) (lf 7527136358968959959068) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825639449) (lf 1153040261258608652) (lf 3825639449) (lf 3825639449)) (lf 6510338079) (lf 3318163)) (node (node (lf 48929945346069) (lf 6641611587432091074604) (lf 48929945346069) (lf 48929945346069)) (node (lf 8412634141899923931268) (lf 8560262110191096102934) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040927463) (lf 918841536568459288))) (node (node (node (lf 1409392645) (lf 15033983072) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241189) (lf 117661166649416) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040648847) (lf 8707908128071660404772) (lf 16040648847) (lf 16040648847)) (lf 1693418338862825560)) (node (node (lf 1006739467) (lf 94568200896536) (lf 1006739467) (lf 1006739467)) (node (lf 532525) (lf 8707610875103090622472) (lf 532525) (lf 532525)) (node (lf 53332287348761) (lf 9076843038133824847960) (lf 53332287348761) (lf 53332287348761)) (lf 3326245)) (node (node (lf 29139004465171) (lf 7084324430306089467934) (lf 29139004465171) (lf 29139004465171)) (node (lf 864792845495992488) (lf 1153011674090078222) (lf 864792845495992488) (lf 864792845495992488)) (lf 17248821471) (lf 3178869)) (node (node (lf 119307280490633) (lf 7896071249239915102252) (lf 119307280490633) (lf 119307280490633)) (node (lf 57730333745223) (lf 108862791794726) (lf 57730333745223) (lf 57730333745223)) (lf 128108474212521) (lf 819744752982736926))) (node (node (node (lf 1105927) (lf 7084261372214724771856) (lf 1105927) (lf 1105927)) (node (lf 101716168335525) (lf 76974940848136) (lf 101716168335525) (lf 101716168335525)) (node (lf 16309182611) (lf 8560262118987189125158) (lf 16309182611) (lf 16309182611)) (lf 141304157438144)) (node (node (lf 95117487743109) (lf 8265105198911463276568) (lf 95117487743109) (lf 95117487743109)) (node (lf 101716973625493) (lf 1153030365385375752) (lf 101716973625493) (lf 101716973625493)) (node (lf 1008925627905540248) (lf 1153056760509939822) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3350935)) (node (node (lf 1237015) (lf 112160789856286) (lf 1237015) (lf 1237015)) (node (lf 2072757) (lf 1153052356020912142) (lf 2072757) (lf 2072757)) (lf 1925315) (lf 3383707)) (node (node (lf 10551960965571011592206) (lf 7379562416274619760686) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15638012103) (lf 118760409858116) (lf 15638012103) (lf 15638012103)) (lf 68726792233005) (lf 810742501865848876))) (node (node (node (lf 11208351879) (lf 6641611572038928285712) (lf 11208351879) (lf 11208351879)) (node (lf 7181033515) (lf 7305577260705321746440) (lf 7181033515) (lf 7181033515)) (node (lf 1098999269854691476) (lf 9003074058645175894072) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 3178761)) (node (node (lf 81604190059559036492267526) (lf 6715389547731715719196) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 101167352037526) (lf 78074720927756) (lf 101167352037526) (lf 101167352037526)) (lf 122060556353738) (lf 3293511)) (node (node (lf 118207768879239) (lf 7896026211044618059816) (lf 118207768879239) (lf 118207768879239)) (node (lf 614467) (lf 1153049057888632852) (lf 614467) (lf 614467)) (lf 15638241445) (lf 10939924496)) (node (node (lf 88253503491431971867082756) (lf 8265006135112823734324) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15772262603) (lf 134154915053656) (lf 15772262603) (lf 15772262603)) (lf 893033) (lf 11678277678)))) (node (node (node (node (lf 1597575) (lf 13422362691) (lf 1597575) (lf 1597575)) (node (lf 100617059377319) (lf 138550679928886) (lf 100617059377319) (lf 100617059377319)) (node (lf 130305886822541) (lf 8707691955289546227748) (lf 130305886822541) (lf 130305886822541)) (lf 1112522164304265398)) (node (node (lf 110511187370117) (lf 6420169582758764707864) (lf 110511187370117) (lf 110511187370117)) (node (lf 3154485265) (lf 135249057988616) (lf 3154485265) (lf 3154485265)) (node (lf 135804116164759) (lf 8781623065464292442182) (lf 135804116164759) (lf 135804116164759)) (lf 3473693)) (node (node (lf 79724190736521) (lf 9298077833243826683932) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825541145) (lf 1153003977508569102) (lf 3825541145) (lf 3825541145)) (lf 15101321375) (lf 3473761)) (node (node (lf 31337759285257) (lf 7895990184446622285868) (lf 31337759285257) (lf 31337759285257)) (node (lf 12027664485213765386246) (lf 1153052356557783062) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 16577847527) (lf 1134996726496591896))) (node (node (node (lf 4630683653) (lf 5756068777307456864272) (lf 4630683653) (lf 4630683653)) (node (lf 31338833174537) (lf 9298167931624653324364) (lf 31338833174537) (lf 31338833174537)) (node (lf 1679505) (lf 7969822193439333613606) (lf 1679505) (lf 1679505)) (lf 1024123)) (node (node (lf 111060205011083) (lf 6715425574329711493144) (lf 111060205011083) (lf 111060205011083)) (node (lf 335889) (lf 7305793433487435923464) (lf 335889) (lf 335889)) (node (lf 6510288969) (lf 1153051261475323992) (lf 6510288969) (lf 6510288969)) (lf 3260711)) (node (node (lf 99516071190675) (lf 7084333437505344225310) (lf 99516071190675) (lf 99516071190675)) (node (lf 864792845361676440) (lf 1153012773601722382) (lf 864792845361676440) (lf 864792845361676440)) (lf 1153045214564942040) (lf 3424633)) (node (node (lf 972861642219094152) (lf 8265042159511796252716) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 48933166948361) (lf 130853024677926) (lf 48933166948361) (lf 48933166948361)) (lf 1049465172316979368) (lf 10603749406))) (node (node (node (lf 4764803079) (lf 86871082516496) (lf 4764803079) (lf 4764803079)) (node (lf 128105521160359) (lf 78074452492296) (lf 128105521160359) (lf 128105521160359)) (node (lf 16443400389) (lf 1153040263003439142) (lf 16443400389) (lf 16443400389)) (lf 3162371)) (node (node (lf 112711552868493) (lf 138548666662936) (lf 112711552868493) (lf 112711552868493)) (node (lf 1499191) (lf 9076770936559321677832) (lf 1499191) (lf 1499191)) (lf 778315) (lf 3506497)) (node (node (lf 47830836371475) (lf 123155906297886) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362592311) (lf 101165002326036) (lf 4362592311) (lf 4362592311)) (lf 8929278100447367282850) (lf 756694357259911184)) (node (node (lf 122056462221454) (lf 9298023799943902789678) (lf 122056462221454) (lf 122056462221454)) (node (lf 14564270277) (lf 134153572876356) (lf 14564270277) (lf 14564270277)) (lf 1135037413930598572) (lf 1008900885470511148))) (node (node (node (lf 13356032135) (lf 95667175669776) (lf 13356032135) (lf 13356032135)) (node (lf 7315234829) (lf 82472499068936) (lf 7315234829) (lf 7315234829)) (node (lf 1761367) (lf 7969885260326791331908) (lf 1761367) (lf 1761367)) (lf 3326217)) (node (node (lf 9731956875) (lf 9297933718055750565916) (lf 9731956875) (lf 9731956875)) (node (lf 135252212498582) (lf 108861046964236) (lf 135252212498582) (lf 135252212498582)) (lf 8389369933) (lf 3391821)) (node (node (lf 100615985488007) (lf 9298023796645367906344) (lf 100615985488007) (lf 100615985488007)) (node (lf 1663171) (lf 118757322850326) (lf 1663171) (lf 1663171)) (lf 16443547845) (lf 756694357796782104)) (node (node (lf 88255274414894044026257412) (lf 8265060178308352278580) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 59929625468997) (lf 134155988795496) (lf 59929625468997) (lf 59929625468997)) (lf 16577880275) (lf 963869282075697204)))) (node (node (node (node (lf 1335443) (lf 1008918479804039244) (lf 1335443) (lf 1335443)) (node (lf 8486322024707362447522) (lf 7896125303430559924288) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1663119) (lf 8707755005684329529380) (lf 1663119) (lf 1663119)) (lf 7986913337)) (node (node (lf 110512261243017) (lf 86871619387416) (lf 110512261243017) (lf 110512261243017)) (node (lf 385065) (lf 7969732104954111623176) (lf 385065) (lf 385065)) (node (lf 8191327264458147414166) (lf 9076843028238220197958) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3408159)) (node (node (lf 79724123619464) (lf 123155772080156) (lf 79724123619464) (lf 79724123619464)) (node (lf 106115288719529) (lf 118756785979406) (lf 106115288719529) (lf 106115288719529)) (lf 1843297) (lf 3162467)) (node (node (lf 10330573028832560988180) (lf 7527082324569524437036) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 14430052551) (lf 108862657576996) (lf 14430052551) (lf 14430052551)) (lf 15503777959) (lf 774708756574732316))) (node (node (node (lf 11074084997) (lf 6198808649475800924176) (lf 11074084997) (lf 11074084997)) (node (lf 7046766629) (lf 123159664394326) (lf 7046766629) (lf 7046766629)) (node (lf 15101173961) (lf 8707745999584586399782) (lf 15101173961) (lf 15101173961)) (lf 1711436586065756252)) (node (node (lf 42334217707533) (lf 100065759117336) (lf 42334217707533) (lf 42334217707533)) (node (lf 7717969971) (lf 8781532959386884407304) (lf 7717969971) (lf 7717969971)) (node (lf 15101272279) (lf 8781713156148537688168) (lf 15101272279) (lf 15101272279)) (lf 3391797)) (node (node (lf 10537345173) (lf 100066161770526) (lf 10537345173) (lf 10537345173)) (node (lf 417835) (lf 8707754993589701623822) (lf 417835) (lf 417835)) (lf 1990885) (lf 3219847)) (node (node (lf 972878684850651272) (lf 9298122878036193493036) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12101460469257547055112) (lf 108863999754296) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 16040960235) (lf 810740302842593320))) (node (node (node (lf 2617434119) (lf 9297915697060171284496) (lf 2617434119) (lf 2617434119)) (node (lf 128104447385737) (lf 8707502788712033533960) (lf 128104447385737) (lf 128104447385737)) (node (lf 16443449541) (lf 1153051258119880742) (lf 16443449541) (lf 16443449541)) (lf 3293443)) (node (node (lf 7527046280383705464964) (lf 9297870667660967264284) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93694038668630720082395158) (lf 8781713103371979554824) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1007691) (lf 3195205)) (node (node (lf 47832447049751) (lf 7084324435803647606824) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243487) (lf 129752305074196) (lf 4228243487) (lf 4228243487)) (lf 7315693637) (lf 878300893047848976)) (node (node (lf 303139) (lf 112161863598126) (lf 303139) (lf 303139)) (node (lf 128106595131529) (lf 127556637229126) (lf 128106595131529) (lf 128106595131529)) (lf 1135037413527748780) (lf 11544059948))) (node (node (node (lf 40134926082057) (lf 9297978747454954586128) (lf 40134926082057) (lf 40134926082057)) (node (lf 1433647) (lf 8781325793804024987656) (lf 1433647) (lf 1433647)) (node (lf 65426780905495) (lf 1153030369411907652) (lf 65426780905495) (lf 65426780905495)) (lf 3293453)) (node (node (lf 10671497359) (lf 9297942725255005323292) (lf 10671497359) (lf 10671497359)) (node (lf 3825655861) (lf 135249326424076) (lf 3825655861) (lf 3825655861)) (lf 16980386013) (lf 3359063)) (node (node (lf 7895918115861830975622) (lf 109962437656616) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 97926681079912863791333380) (lf 135249997512726) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7449944167) (lf 783715955561054232)) (node (node (lf 125906229502117) (lf 117659824472116) (lf 125906229502117) (lf 125906229502117)) (node (lf 12249124504285601153036) (lf 135255768875116) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 7852564533) (lf 12080930868))))))
set_option maxRecDepth 524288 in
private def p20679 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c3c33f46f98e5a1be237ac72d0de91c263a287088cbb1d1432e43418e8a0d0237bc7450ded16f63a785bc8d9b1d3c36646c38e9e1b0a33dc73f0cf5195e39e86568b7b1c8c2de47098e4a16f229cc7210a71138e38684e28d9b1c24271465d8e16138a1a0c6cd0681001632e80048cb7196c00246578cae001232fc65f0009198633080049b1b01746cc4d6d836635b26bbc0631b19358e1ba8d769aa3079c6b141f38ac207ca121c0631aa1039612180e4844307a4110421f83d2087a104c1e70411081e0f382068407079c101420583ce081210ec1e904390e961ba83a48403079c100438f86e60e3a690c0731a41126e2cd849a9a5701cc6954d1180ee3442691c3731a453726207838e9b8f111c24e4dc587e613ba20ac57308291aee36786ba8b2f165c3084d2183d20bb46904dc389da129a6e0c1e905d2167410f4d5f858204d2233c4671abd36fe0f0828904210e061b58380842707841094dbd8b020e62686c1e91a1936ee0148199010d35fe0f08d7e9b730dac2ad83809a1b0b9c6864db7822a02122e0c5c109dd36d636f80869b5706b46d54db39a9602026b9c0751ae5115622a84ee885b10b4277449b86ea01d424d83a49b63140c2374daf87da13ba340c73d0d0136b60d78dab807a029a365c74f0d960d026cac5931b29362e0f082331b1536a62fa8610811315a40444da78cee1b3c378839786da0e5a6d2c2d91b19368e0d78da1807a028a6c2c0631b0a36326cfc1e91a1911d60d180a688e311c427384749b0b361435d4d9d87321bb607886850dd912962c680630949354e2ca825907be354a6cdc4ed093910561b980470829361e6c38086811707840454d738b260dd41e98d72882b105c1c74409882a10242774d958ada36526ccc5850731365e321864c844707a41114d538ada16da045c58b1aa502262df85d880030224000808a9b2b0f242d84d918b1a350a6a3c36b1b211b7e6a386de9b2700b46be4d91805a0e026c7c1e10b160b741094d8d83c216341094d2b8b2a34aa6c5c2830421362616b84770c2d361e33b8d858d9e1bc46a84d83888e129a6c0cd0f0dd5129625286ba8a9b165c395854d0bcd35fe14282109afb0dac2b18380894b1b3c37883988947128c27484a49af7130c2324d79810e19d638786749aef166c03583a48c3300ec08b86189aeb15ac2db40e583be03926b7c1e11add1cce35a86858e661a126b9c491074935c6003817e9adf160c02f82129adb09841f380a89ad714641cf849c9a1b01dc6864d6982d6146c2504d67827e141c2374b5787b215b42d84185830a2d5c0cc8bc0830b065c0ce8b5a830306140098180849b359c1268ba304822f0a126c245049a2e6a6b3ca8f150e090c5414d6598122eac1658b628bbf079c0228200862f0c5c18988b88bb7177c29e85da9ac715ec1044d618a0e072a6afc45909dd35762fa86089ab717d42bb86089ab3145c0ed41038206008a0f9c1df006209e40f947398a3213ba30cc0b101bd185630a85470c3108960f4859d04491b1639c86c49aaf02c406e4d4380ae350a6aac343065605326a9c2db042535462c6839986da0e626a7c36d00c60e6a398c05500c62b2a393c56503ee180435587270e6135360f485990aad352e358866e9a930214353c6a71a8f1cfc33846bd8e661af26a2c45109dd350e1b68399010a1ba6374873d0cdd17de2ab85f709dd1d0e2c785b28ccb1d0c33287130a491cde3a386310ccf199c39b4d4189e618f21bfc36b06fd0e561b683949a7f1a9469ec73d0dd134ee69d8bb304522e8a69dc23f046a2e6269cc1df03e534de03380a288a7114c277463d8c6e18f269ac58f0b6134ce33e86a881cb0b142ae803503e90386070800901c934c60e1835d02a20742302c6050c06155a697c5cf0c8134b638c871b0dad101624187030d4102ae0f3803f0af20b4412d8206815302ac00380a8816702cc20280de8d1f1ce43474d2b83d20b9c12b82229a5315740f94d2788462c92232c4470941115e22b846509dd349628184ee8d131cfc34444958836108424a84ee9a4715ec026838e8dcb1c3c37246af8e7e1a9a247c48f0c2d198e33186ae9a3b109421182908cdb1a8c293866d0e391a7668e869c9a4316741114d1f83d2089268ec74f0e21346e0a3813b0045346609c81430045345e281846c9a2b34242934d138a3a04240ed4d1183d2167c112467d8e6619f2371c1350dc61a2e393868a9a1f1cfc36f4d0d8b3e088a37fc74f0dfd342e34987129a13335c38947058e361c12381c6670e05341e372870f0d591b0636087390d2934162c885b09a0715ac30485470b61340629d86128b7716ec3138629178116ee5e1862b17d116e62dc853b0b7533fe5e38bef0c5a2fda67ec66b0e951cae2cb86128cd319a43954cfb99ae33d267cc61f0c3a2f02670c63719c133de30e861b17d133d631b84fb19e717f431f4ce586ae3392678cce706c533be36986938e8a1a4a35fc7450d7d33b61bb837909dd33ae27d85cb0c8133a60e084fb038d339e66b86d299cb0af41704ce3864606f2670c4fb0c7d337e0a281be99bb05a40ec471f8d4a1ac639e86b08db319b436c46598cb21c7c29c4cdb8246008a66cc44708dd335e3a2874299ab1b4434cc74f0d3919ae335869899a7070427a81c68a57070c287835b03a114a629584d10a51) (q (ReplayFast.packedGroup 6 0x3b42777cd150c8115d62068d22840b0114102427b82e206e2050c1a3014108162ba827b04093bb62ca85b29dd71b7c6dd46ab8aca0b2c35543d384ba0f4a774c2330506064416c8e531a960832773c71f1a713b9608e8ee3807602926a4c5670072352469c4ee18ade0f4a76fc4fb0c813b7666a83628b3f01dc2cf47458e8a04d276dc19308f61ba2399c05b0e653b3e2b9804107b63b3a76ccec7058936461198d909b6701546d98d7e9daf165476b487190e20a8c14c886890e3218c15788709daf095c2d94ed58ad217642a285b09a6734cc0624ed38e3e08426cec05d1b3938e611f8e389a9b16fc6a64ed18ae63b3e206838e9d9b190c2354ec980ae09047644ecb846e3b260ce80869c3f12a423643dd8ada0f7470f4ec78d4e0202725ce4b03e53b16029818b01013b0e020803d08d93b0605781110189392e35686751c952d5e2c78b569d7f143c74b4ebd825a197a75dc59504413ae61ad8362865b052409f832c9d6f03040e44eb586f20dd424f4eb38ae615c42354eb189e633c432042df86ae0b7c1b186d58d8a1b52757c507016a13ba0bcc4f51cc905d60ba817900453ab622384c108d93aae28d817b03b13aa62868a269d4f05a40ea4ea58a3605ac0eb4ea38a3605ac0ec4ea182ee075274fc4f51d26342c2924e9d89ea3a4c74dcd0b0a4d3a6634e85289d2f074c74ac69d0a493a2e2618e8a9b8714646e184309d2702ec0e44e918a1e2522738c2191ce1304e5508c2f0472304a747c0d51d1b04fc6b04e8b827e11b2744c0d50395087e2ce821e9d0f13cc36d444d889a04a2742c03d01493a0e28a84cb0a6d3a06037821c9cff0fcc05b4e7d89ee190273dc5750405396e27e8e5a816702cc22a4e79842e0a3a387c4f70e1d03de1f980f69cef086c17746cf82020a32067c0cf0192008a07bc0f7016d0fee36783fa9ceb15dc1c74e738b32087a738c0fb05191cee36c873a9cdf0cac04781bc9cdb111c24f4e6b8a2a14da290c6fb0a4139a628b8cdc9ccf12b42944e658262071a731ccd70db50ffe26b83fe9cc305541704e5b8a26396a72cce5907f9397e07e8d589cbb0cac1b34e5b897e14da72cc6f90d2d1b3e367874a8af315e410147478e8e199c31a4e5788de11ac5c1c04b1a5d0806024820094f7085c1464061970629ec031806114f129ee5c18aab00be29ea5c1c05300aa015c5c146e980aa0ec42c680870dd20e6a72ac5671c3537261ea8dc89ca7014408980808003065c70c86a70001336e0368cda9ca316341084e4f9c3604546a4428b80de0a2a726c02b022a352471c4e4b822a0002724c58f0ade16d26dac02d033a36d46be4ce580de3392720c0291c810b1616281ee9c8f08f42b282cb0102391635381f4859f01241674def8ace37ba721c51b03b539061db83809c7f15ec0268dfa9c7b01242bc82d3040d38ee0898d429c73157470d4e37805a021a686c24f1a19122e245848909dd1aae35581f49c6b0a246f64e33878a1c8a718c56d07b21c8a717c04d1bf91c8e02387229c5b159470d4dfd84a637f2216c56d0cf110ae215842c9aff161c6bf42cf84ba15bc16782069c4f0b1c7134e2b8ad616c2714c56706fd389e2b281f49c4b161c1084e23826a1ade34586b68b6f15b41ee85b69b3336640434e2187c216e21e9c59307a616da6cccd990ce1387e2ca85b68cf30f241c7459f8b3e088232bc6570cf2031270ec1a91a6d385602d8e149c3700c41398d389c3300dc16281f49c2f017c16c82129c2b02bc08887329c2715e41034e11828a3362707c1650251383603381a7014d382e12f803f1bf91ce622387389c1300e42b38381058a381e373866303e9381601c85671b31380e031858d1afd38066ed86a49a0f08fc1da8d069bff112c09446ab8d561a2c09a4d078ace34e468383809bfb15bc6fdc207069608126fcc57b040d37de02083db014937d62bd82049be700fc1004df18a3a07624b7c2f905ea0b644b74def80720e026f6c583047208426f5c51f0ca50a2e14585991a3d33961458ce488ab117422a4de98a4a19743894de78b3a08826f2c5450ba9378e2c785690b65191e27f86469bc31ae410a4ddf8d26334a6eec4fd08d9376e69e82429bb30a0c1084dd784b2029a32dc65b01e137560208dd38ada0e3a399c2830e6537462c885b69b9f00dc6be4dcd85b2361232dc6850cb536066c0839a9b970e3c2bb846e9b9301ac3934da58a3a075a6cccd0f0701231625684bb1189362e02d82830b06084267fc05d19fd33ae67582429a5f15cc1c74d29818e008a67fc2430b1a0a0c6754cf38a02072a399c0f10e660842675c6f10d760842672c59904411d3e01b83808e8b1a2c002473f82fe1cf628e81da8e5b167c1d247278b260e92392c1df0e4d16ee2dd8cfe8e470dcc6e4472180aa362a38dc0631b491c660ef8d288e1f18dc69741c78382071a0e9c1c303a507c60ef81f083ef077c0fb41ef83be07ba0fac1df03e907260e081c887070dac1c1470d85f633920e8c1c303a1073e0e181ce842b078410a420d83c208321cdc36d073508460f08210841f0784107470b8c6e33aa36dc63719e518fe31b863e873b0db41ce46418c6e1902364c6db0d911a8e36d86a28d371b6c34d46fb8e361c62367c71b0df5198636786608cef1b3c33b465f8e1e197a377c70f0ddd1a1e38786868cff) (ReplayFast.packedGroup 6 0x21b2218cd9b086131de4af8e9f11c9248e1bc85530a92184c24e445b88b632041d68c9290970eac561445b87660ee463b42a98552212c159845a9097248c4254fb79d6e31b634987130a5130de0b882ee970f2e1c63682dd186d3ed633386329f670d7c74a4e0f8896383a7d8c1e71f61245e69182d491b302f446c41cf8a1e19b40e740d181a2008a426c4f309ea13c448b445b909a0a9c15442d39bea11b4169846a88a7116c2294fb183d2098a7d7c6931d6d3eb617c8362949f044c0888a4e9f5701ac01f80a48d3b1a740e84e958a1e3a540e848dd817e02ec46e4fa9934a21f474f8906898f04dc094416b82d6131c24f4923855a248a7d3c4f30c7d3e9622387390836127a7d1c4f309e228825dbc28705062eda629c50f0d992496143828318a5136e287835b1a990aa6492892f0552213a26cc6d109b2136c3654e978a1e0d6c74b44ed89da10c27d0c6fb0a513e7e25d8632890314342404f9d860e21f2752c0ff1d493e6e1ad89569f2b0d7c78546958d2a0d144c582ab13893a2e3498cd71b023b7c05c8f948d2b280c1b382f9063e0cac34a8347123d1a561a486949af3085c36746c586ba1b120bec5071d15042e0168d788013019400480a2803305f400c8013021507f61328263013e16c209ec32903fa025413140d98a1204f406c470d82c63c5a0e5c14f0e19036606c81ca9f3305ec78a4f978a0e1ce251bcd171ea117de2cd85f68d8b1a843628a369e8b0d7450a4a37857a0bf47a249c387c6368a166c2fd059926ee4dd8a370b9a270a4ddc5c913751b567c086d505c50b8617e82e09f2b170c13e46c18d8239922ffcf1f068a17fa6bdc14f1af53e4e17d8f8087a30f4405142df857a0bec16f4109821229ea7c8c30919de39927c7c1e703d2099234ac8d502621a527c5c4fb1eed1a565218f8b0d8233a22ffc2b1138917d62fa86128bf717ec2ff8538833f067c34a4cfb99f61b4c7c6c30b06c5198618f8366826704bc09986609f17285446a82bd0bfa04c416642078ade081a7c4c69b0e9a1b6a7c3c56f04f935ee28c8d7a9eef3ddc67a4f858d26335c67482c919c13e0e3698f8186ae0d8a7bfc41319fa39f278ec35d1e393cbe2fe8f2e9efb14ec3044f7b8d26071a6fcc04d1bf13de62b586089eef1d2c3358e649eab13ec7aa8d809c2701147094f7587a2127a7b9c37906e611aa7b8ca151edf183c51f4d178022001c06f414b871a052c68b4f6d8a06106427684729ed70d0c1a589c5055a28a23a2c4d30905179667487451b010e162608447070a345a2f1c5e30bca155a7b4c4470982140c1c2846a82ef05dc0b980229ecf3d7c039828c9ebf3d7c1484f658b32088a7b1ca8f150a08bc5414e618c1e398240fc6a1033f1a3c0cf481d903a207c011417d80da05f20eec51b03b93d866738ce099bb147466e4f2f9e5e3c6a7aac69b1ea933be6778362880b14442024f5f8bca088c1464e7782da39da7a6c5911e9a184a7aec64b06cd3d6e559823515b93d6603e84bd03413d5e0c78a749eab1d3431e4f538c9e2fca7a8c03b01453d0e7a18ab2801300240854f4f87ca16e27a6c53f0b6536663618690844305a41108d989e9704ac0dd4f3b8a3a076479d81da84430bcc2ce822100de07527a4c0691bcd3d1e034822284d709ac132806904493d160a882e09b8701cc6e14f43954e08bc56e4f4186ae0c041b14f3f8ca62f2a79ec5190e5907e60fc827c84f70c7413d4f3b82c2040a769c05f1da53ce6023846c9e6f139c27684189e6b33f46c0410780ca0292081c1070205359e26184471acd3cce1af81d29e6313ec0e38f2f99fa3382756c3851d593cb616a8df508e11f6605c8d808faf1f5c3ec85569377172c4dd46178a7e14ec30b4f2b8b923002794c06904393c9e1c284cd08e13c96224846a9e4704ac2fc84709e43053c0dc4f1f857228a278ec15f0a22074273ec5c91cf93c6e27d8e929dff1c2c27d8cfd1d25393e11e8e4e9c8f00d472342e587560b926d9c2331b653ba602a8ee89d9701547654ec987623b22726c23f1c99341e01c8d069d8b159477f4e8b888e3a2a71ac0291d890b1601a82c49bb3015471a48c5896e231231cc05b1bb116f631c85bc8e1318e43844f0580d63c12714c0391c5139460318e509b270edc6c94d8b846a362a78ac51d1e2937d60268df49bab0f7c6ea472d80ee1cb26a8c04d1aa13ade27c8eb69e3313d425d85251a1605e278bc21705dd104e27c84129e2b04240ee4f138a1e12b40af84830a56134c74a4f1182a214aa787c50d09ea1492786c17b03a9101620281d08e8b02bc01787449e1714440a981d09e1312bc2944f078a3a03fc0ed4d9982d20bba6c0c4fb0391353633681d2882702f40e4440789e2149a1c0c407082613ba19cc5711a990b96016855b1b321604016855b096a36041c042e385ca0ce41714ded80aa37b2782c3d11dc936be6e4851907aa375428184471b5d19e62b683c90cf201dc3938f038a060fb439c4f0180ce048c0d181829dff0b2c0fa4efd8656098a6bec567007235f2703c0a3014a06cc1324ceb80c633aa6becd7d0596381a77dc0390ace34e2102c25304093b461ec8ed09df3161471d4d799c32065c6bc86ac99d7163467540018ace000270cc5671c313bde2c98569079e16c277ac113010936e66878db89de716343904ef1878a))) (q (ReplayFast.packedGroup 6 0xdcc3eb801d179a2f441d983af15122f3c01980210a521c4c3498cd719d2338476f800f036618a45de400f805e0dcc1ba8bcd06d2005c00780a3014e046c58d827700ba02bc20c81df0cbe04bc096878506961df20efc1e103be0dda010c033003a0dcc1ba8bcd0d2e1f5c5e883af179e0ecc54483a706d2005c0078751004220a408d8b1b00ba02bc16480a70f2a10642298b59005e3af2229c00f002e1a5c1d38373003a0dd45e687d717a20ecc54483af179e008441482c9014e1fe401980b908c61ee220cc6b90d5a362c71c8377975a09445ce42c986e606cc04c8bbd04921f02010c01d06e60dd45e686970fae2f441d78bcf07662a240e2863b058200845ac813105921e540d98bbc8043008400781af02990b2616085410aa60dcc164860917ad00ce00e837306ea2f3434b87d717a20ebc5e783b315120e9c00b800f1b022bd4349869b023a1c4c3a68da3014614a46708b59036620a41648bbc803b1a5c3eb83a7002e0ddc1d683a907562fa454784531786007405c811d1b02368c349869b16ba1c4c3a6852919c20b24414401d8d2e0ddc1d587d7074e0ea45f483ad151e114c5e1863b0042005c007801d15f600cc246854f1b4638740518b5d16f20624090855b0e2614a4414881d058210622adcf850dc6156a2a7c6970fae0ddc1d58afb0c76153c2a0867d04e209dc2eb8bf48cfb1a5c1bb83ab0fae0eb4547811b164218ec57d848d00660ea40108017001e0074760867d0dc2156c3898529086e20722adccd719c2158c1c1448d8a9e15041fa83f90baa2fd2229c017001e06cc05180a7023a046c12d825515f62c845d18bb304e63f521bbc6970fae0e9c1ba8017001e2f7c1dc855b076a2a2c5ee8377177e06cc05180a7023a046c113825b04aa2bdc58e8b9f175e362c38f8e1a86ef1a5c1ba87d717be0ed45ee83770fea114c3118be5091a248a3fac69706ea1f5c5f18bde8faf0e9c2a485410b611f561858eb8883318ec2a085530c1210623dcc54f0a9215040108017001e154c00e8419103a1ee43a5866b1d6e0d2c3eb47b98a9e15242a085531dbe1c3c2e181f90fad10661bb837306f2140c23984190256170c67e8ce88f633ccc75b478f863a30da1a0c1e303ca0d023b3c4fb07f63b7a34bc8190d2e13247714697905e1a5c3b3843310311a5e34b878f0e261a4c66b8d8107f23b7a3c7c4fb0a52149c25487b88ecf206427d87b1103213ec389869319ae1b6c3fa878f08761d9a3c7cf1b06961f523b4c0bd1cb11a5e40c869708761e3a34bcced0ed2206427d8d810d2e1a4c37c87130a4e135c1fe84330f63149c28587b08f1f33b43b488190f1e10cc3b384fb1f9e39f42e484d707f51e3e05e80bb103210cc67687691c3e139440c84fb06e61f543d887131e461334260878f1036143478c834b0fe91ec61ba83790a52149c73384bb0a1e206c3c7816b0f61387e70f812b19d21a4c34d87130e9a14a467084a90bf23dca70fc37306f23ad43a586fb1c3e14a275ac37306f23fdc6704ced9fe22d9e297853319d91da65b38819087613ec31d85410aa60dcc3b488291ed61b6c304874b08e219ac0958ce896cf206431d85410aa63fcc21d876910523dac2fe8609099a0714010800f06e61e54098814d16cd248e2a485530c2120a63b48f6b0ff11ee6285850f105205ee75a8375124605ec3dc48298a1a20a2791c69319ae3c8a67eccfd1dbd3b8e1b9837909fa3b8c23685f902563cc2771c37306f23b8a7fbc5f908e53fd6296853119d93fce29a8ff09e6b3cd476f4ff186e62f6a791cce11e4633a22ecc53b0a8a17627f7c0691b5536de08780808dbf014c01581910482021a1bfc0551b6e1b7c1bf4fed8b963fae279864086ff157c1bf4b759fd62dd423e8be49fd711ec23c8b7e9b97372c2364fe58ac23f925f1c62917c53fa61b383490c9508ee11f823b17853f9e2d485a712f93f9613a823b1a713f8e6788ede9fc3147c3254fdf8366029a050c06701410dfe019837e9e030b5c23b8f009fbb015c0148197010d3f6e21a864a9fb3163c2da4da79b4e021a7ebcd0f0ab60ee46a345f786ea17da1bfc3f906fd38de1dc8e369fab163411486390e3e3bea7e9c2751a712c1613a8b04891714c42454fd18aee33627e7c5c9168d3e06396841b0e71384e2e58b468a2f0c0c7c041d98a2e076240fc1511a620bf440f4d2587da34920fbc0350aca07da168c2d11c2511d6033803d08e91ad631c8ec10cfa1ad27e6c065014536de01382331b6d3f2e02a82330109353e2c68d4e9f93126c39682ee9dc713f42354e9b9d363b8a7e3c4bb0a513ace0a8835d1d29336627e84bf19b1170675985c10ba93d761938f5c9f873f0c1b14fc589ea21227e1cfa10dad3c4e28684ad0a490b9602b82e49d9300ac764470d86461c32762c0351d893b5e2b58ed6820b041473f496f829e25ba777c60f1e252d1e2798eee966b0d641ab89cc924b249459a8285168d3f06008800701c533be67781c89c1f04dc7074fbf8a1e14344a94f3399fa1c3a785c35b1e1503a60748f329f7b146424f44ed89d213b27ddc07507493a6e008800701b51a7634e852695df143c74d4a578e26149a527ca4f14ae04545774d21897612dc4634ab99a421272425c45b1572212c5684917922e11ca14bc29713653ee61508d9b855a2672640c2a70566) (q (ReplayFast.packedGroup 6 0x15542a586111062209403d81e905f20bc203dc4fb0fe21f7c03d8cd70db60d2c3ff407b83d21a343698eb906c61ed41ac8e6905e20bdc3f78799029e397c7c584b503421dbc3ff807b06361f123f8c2ad0ede1fc43698eb906c61ed41ac8e5f0fdd1fc63498cd71b0209dc76f47bf8aaa152c30887a703ce20c441288050fe213ec1ab860f19de3f8c3df85fd0ffe0d2c3ef827917511fc618188048a9313cc18585490db51f966848f128fa733b457e87cf84ee09d457847cb84e6341a3dfcf6106c518c625a860f0c611eee56c8b9303162daa3d1c50f09ea1e861b186d70df6149a3cfc50f09761e1e27985248eff04ac66c45d783d2175a3b2c77f02f21e8239dc3630e7618ca3acc76505720abc3ac47658eca0ac43e947818f021fc440183090f0d1e763ce87cb055e1fa23cec29905461f4a3bcc5251a16072206dc3490fbe036c2e588308baf03f41464551982208d46144377982e09cc58540db81b6089c2a5854303d2079c2d98d3a81b70d1c1a185430aaa079c2eb80db0f3a1efc3e187bb0c1217f41bb40db868e0d0c2a1800d003e155406d83651aaa1de430487a281b715440f4800d0aaa079c00d8f8f1a863de44b480db022e2f145d28bb517fa0a3459182c705061f923bcc3470686003400f83651aaa1de43fd87cf1a963cd21bbc377174d1de62a185550c12079c6b245d7868e0d0c0f4800d003e079c6b887cf0f761e7c1318d491aaa175c3bc4d71868e0d0c2a181e9001a007c2aa81e71ae2098c6a483651aaa18243d18d4b1b391e8e0f38d650f45367679a87970bae1fea6a5c5510a86079c6a545d78aa2150c09885d716bd35c61a383430f3a1efc3e184fb1ae21a6c3a685fd0c7935c63e184fb0aa2150c0f381c91a97175c6764d4983d2079c77e4d438aa225a42aa81e715fa2f145d28ced1ef21f3c1638bfc8ebb1dac2fe875c97c706ac5f14bb39ec62ecc1168ba29a5b0bec3c44431892a10c2694c1e905e11fce04c8fb08f133a2c7c143c58a8600341e28d288f031e0417e82fb0f111e063c083010fe534a621a838e9a372edc59547dd8f9e17f43ee4d198f7e17f43e14cfd821e2a62676c27704e62e9266dc7970ff60c2440642e1857a0b8266ac09503f6098a303c6071c2132d610b82f098df02fc05e88f898d732d4635861d18dd32d630f862519692ade0538ab68023004400380dc98f33b740e84c4f828a33625e1cbc9178218845e14c3782a612bc74a4be381fe36925dfc0fd03a92ebe2578524975b12bc78740e98a1e03a25b3c39f1f790f0623f83c08bbb1a642954375862a0dd204bc02b045a015477382128123025c0488022818b08cc6bf40b184ee0312007c0b10086003a16ac2d51bea3db219cc3390b7e180c2ee4b5d80a23bd25accd8b1a96394a013c051004e36da58ec5131b8d16d62b485b4801f003c66d4177801e05da2f1c00f0bc52bee0078f3a8207003c0814339801e0ce20bac00f02e92bde0078d1895eb003c68d40cf801e033a302c00f0c09155e00785568047003c01141078236041a577c0491bf92b167758e409577379c179821c934326842e585c9133d26864fc85cd134125a62b485d6914701a412c8dac9143044c13a8d48906b04747a8482f807a019c0d180a2903314ec308481589ea2bbc0e447e386120dd2235c447097e11aa068c00f019603423dcc00f019a34a23d5c7ab11460c2c45047ab861e0c544b440039b3a000c6a14795801635c23bec77d151e08cc5d9477d849608d4542477386b63a523afc47f17b9077e07e8ea6801f003c40a82b903be1dca3aacddf0e25153e184836286e7146c3c241df86e6077c41743738a3e153c007865306e5153e21d881882170904085437989761e4a007c345001d05ee5dc8c0305122ca200ec1510039003e1a387ab03be20bc3dc854f0eaa003c27a817b0e261a4c0bc877d0ebe071c09583788efb077c41784f502f61c4c3498e930fc51d563be82b10ea9003e1a3800e8a9f077c417883509ea0d1c0bd87130d2610dc3ca417b8f72077c41785270a52142c28784a902f6153a491c6930e263f1a41ac3470f550c6618c82f290533d0c116824518b5208e57b8b9f04f22f8240dc0bb16011fe627987c78db612b433247b986921f1c3dc8e5c8f8f1f1c15587e28feb19947f647d78366069c25147c1897614923dcc1df0c951e563d588231d6e1f8a0efcff503bd1e4e63681788f0b03f40ed475184ee0722007c835001e1eaa371c50f080e1b86389869308250dd67858cd51d710dce1b9837517b51a7637c87168d2f34b41b1467d9f5e1c4a2b0ce630e25156e7d0874a8aa7140c239454f897612b43c9454999ce3ae22a0c32506cd14262848e8886f30dcc1bc86070a0a11ca0b5c51b02d50dd61ba8be70fae0eac5fd449f97de2f041638ba083bf10e40ef448d96ea2dda22dc23f0452313a229c513093d077e40c81df08b60ebc22983a70a9215041b985b117a1116e1b9845306ea2f32229c1df07520ed41ba87d717bd10662b08fd286ef09cc7aa436984ea3bea164c2751fa9077e0ef87d717d1077e0ef83ab06e62f3a0efc37517b904be1398b0c825b116c1d883bb076e31e2053c3a9075e2aea019c3b5158900862138ad4803b143c1ae869c802f37345e4400f8d2e003c5b38ced06ea2f9c1d48ff517e5003e34b83a706ea) (ReplayFast.packedGroup 6 0x10b2399c6cf17521ccc54b8e2f177208cc5b08199005201541d88d868e67013412f83df020d1b3e5b08017177238c421283d915fe2f941ee8bf10d2e2a5c12c8041020d1a5e1398035047a04540cc80571c8e020460386710d5e0b1476b8bc887bb09cc01a8d53152e08f408a805707ba095c5e480311db118b6265844481bf04843554031833a065c5f8846116c1005e0188a97002e2f9406f8bd9081f36bc114c11b17f107ae2f68c0281bf037c34b8b2881bf005c5f2822900b6037c2118c031afe1acc35782b11df5037e01c8031152e07ac57f803b00b6005c5f282290846047460185871afe1acc35784191df62ffc138841101be02b439941eb80b6005c5f2822903d63952018c03117b200ac00b8be5081e184a08dc5ed023500c602a801717ca08a40188bf90c5a35fc6c58c03085e2ca2316c02b0d661ac4357862d1c7210641d38aff082a2ffa34bc0170cdb10945f24613884a2ca2207c283002e2f94114840f08322ffc336861317f119b602a8229077237b4358862c8c27005c77b8be4881f01540f5c6a50d6235fc08d4031802e2f942128b29045238c457f80310237108c60140318b0e385200bc22900c6103c00b8031152e0eb41d88bd917e238c457f8b57180635fc35986af08be38b46034031802e0e9c207858d00c608a40188bd90072159c1d48bf1023635b45e481eb0d661abc70d84191df6389c57f8bff04e2301c20885d91c5507ae6bf86391806109c5944031881e37541fa858d00c608a40f58ecf1c622ffc57f87cf03e600c435a86a516521ac46bf8213884e300a00bc40f0b1a018c11481eb0c262a5c08d83e5002e2f647678e3117fe09f457f87cf03e621ac35286b1054a084200bc40f0c262a5c1f2811b072208a400b8213179209840d380a88c2700ac3098aff022a3642309c02b081e08a47188bd90ace376c33786a50dba2d7420c8d391c522ca45ff827107ea0462207cbf90c26103c7008e388c272fe42c6822903d6082c1d383b307560ebc54b8bd917e2046c20780411c0e38e403286a516521ac431c440f97f207ac1058aff0c260e9c1d983ab075e2a5c5ec8bf1023600ec2078e0700220d4468b461380c608a43098a971bb618b6015855d0cde1a9404282b11a71184e6ed86dd0bde2ffc7678def17b115562348c0682371634114811d02362bfc5948273006218e435a8fd50d660fd45ec86af1baa1c645fc421384261552303c6ad0dca37ba109c58d00c6381435986eb04263c046a7401797ca08a400b82611ada2fc42ebc4a316ea25ea00bcb7f0452005a2aace0916c1046608c85db06aa03822a5c62d1791150e27985fd0e6e1b6a205c3210c29100e1c7840b0806351224cc3b71b69060e00580070305124e29a83e1099d11ae4b688e91316261c45283e782f2342c5d643c586b6153a1c0c30b00290cd636886d30d321a4c295818f038d0b0e2618606853700dc1c140a78762029a062c0550189028601e80a0850312fc58e41fd89fa11aa0fbc3e7114505fe12a8fee822f0b2c0fb40dd841625ba06bc3071cc101ee0188e4e80030904000401b80360d5403d409d888e13045b3407b89ea23a200fc2b912f1006e279898c802b1a5c292400d8fbe0d1400687df03ce005413e834b06a60d4405c87ff0036203400f87a480371ffc05c87a700f6027415083590536037406b801b05f2045c3e187f319b5045e0e080b903d2079c31b8d810d221a6c3a68ce105860b1c3658281173103763d3876b09f60c2c677409d8f4e1fb400fc4fb1f12360200ac00d0fbe20442e18353002a0a8c1e2875a802b0d2c3ff82a303ce0d4403d87a70fda1fac15a8edf1a5a1ef43a587e70cd61d94191809c801b003440883450fbd00363ef81fd002a0cd42a580150c2613ec00685c31dbe1d2c335834b0ffe39943a9400d838a0d8403d800d003e079c13e834b017205343ff8d810d361d3467085f90ca2359200ac3510f4e079c1a88015056a045c75c86d10da61b5c34c86931d161bec1a9879701ba13d4287852b19a6063c29241178bae1eb41a981e70bae1ecc3c48d790f5d005600a82b50aa9005617c81e706a2175c1b0854303d2003400a801f1f1e3ec41a58781029a29ec69482ef06a6045c6ae817f092611c4223827d09320e046ea4555862a1dda0fec1fd0fbd152e1a887a683fb07f40f486ce8037003400a801f003633bc2aa84f5103907f615a81e706a20cd43d3861303fa0be43c482b90eae0c8c3b041fd8a96150c0f481e7057207f43ab461385721daa304c0311a6634e2204cbb70811025e2b280968aab13e4677409d8a96150c7c78fb1013a16c2221c50f0cda03a206dc34501b5102658c828516490f1615c82a50fd10cd61a483530eb10bde0d583348343069c0d984a081bb20ac03dc07b06c20bda03dc0dd00f6150c006801f0aaa0d2c304814d19b1037603d854b0aaa131406e81a1063a13f4223814508da184c26283c5163906862a185550c12131428984fd08d633640d283c51cd903762a185550342182403d87a7106203743bf8f3081bb1e9c03d81a11062150c2aa86090a2600340f3801b09fa111c2358cd9025633a434d874d1dbe170c3ae87dd04fa10241c7844301b91d7615382ad1a321fcc3ae475385721d4a346c31b19690bde0f4879d0d9e1d620d0c2af06961f7a03dc7a70f7e)))) (q (q (ReplayFast.packedGroup 6 0x95c54b8ba9179200b400783a7075a0edc5f28bf11ae610945bf8b290322394c33886af1c4e38ac603400f80da2d840018bd90002094c5d4856704b22a5c12b8bc9044e07a403b8be500ae01ec57f800f0ce21abc041400f80062f640168b5d0dbe003a041c00317b200041298ba90ace096454b807717ca015c03d8aff005a095c5e482271fca3bec5ff82710822022408c8c031df22ca203bc00317b200041298ba900ee000c5ec800104b22a5c016822716ba184a036c00317b2000412c8a97005a095c5e482531752089c0cb80830d5a19d47298b290cda01161d68fdc800301145d4800101622a5c0018bd900da2d84089823d165210945f283ad00ae042c6be8bc91dae301a022c00101622a5c08a80448107090470c400181ba02c454b800317b201b45b08037022e2ca402880010dce19dc7298083047a0eb41db8ba917ca3b845f84001822e03740588a9700da2d842ca800317b206745ff85b501420e9c1f08bc9037e000412388391752081408f419d81622a5c08b8b2900a203740368b610b2a000c5ec855f1c822fc41f08d75180e0a6c72383f91752011657f80451bf9045e06e80b1152e000c5ec806d16c200dc2128be5075a015c04186711a1e373c603856b1dd903760588a9700da2d840cb818b179234ac5bf40b180da2d842ca8e0b175202c457f80dd16520f942da8bff04f2000c5ec83f9006e3b0433f86ad1aea045c60340dd8b2a339460183e50b6a1d5a058c06907ca3b9203bce050ce101b6036859500062f640588a9700ee0f841e78bf117ca2dd402b8d2b1792091c24c8c070ad616ca03bc0771c422fc203bc0b1152e000c5ec806d08ee1cb45f283ad0b2a16d45ff81e916ea34ac5e48aef01ba091c0ce8ba91652392c03b40b180da11dc0fb83e51b922fc423a8b7480db01b41678ba901622a5c1f2817e8163000c5ec80391a562dfc02980a10dce19dc7108bf1076e064c11e80868143000c5ec8e211dae2fc46c98c0680db02c459480a100da2a5c06ec5951792000c5ec824701ba2f9479e8aef08362ea40f583b708aa2fc20f5c5b517fe014400188a117b103762ca85b517fe000c5ec83ad005a2d74338866f0d5e34f41b48d8d1752392460140b1814201b454b8bc90b2a000c5ec8ce515de300c1238ba9084a16d45f28bff075a015c2c283691a7e0e6a050c0a1079e2f92050c06d152e015c1d38bc900062f641f08bf1072e1bac3788d0f0cee364c7648c071c7a2ea2036c1e900d200f475d827f00da11d409180a1074e0f54011810d01ea2f940568b2900ba1bb41cb406d8b2a0bcc7a3400381622a5c0368bf90006354c5dc400383d6000c0368bf908c22fc40588a9707be081c23a8b7509462dfc00b8ba9059e2f2411880dc840f01b45fc80b1152e07ce12f81ef802e2ea20f5c0b1081e2a5a058c00300da2fe423080b117520b3c5f88bc908d218ac60340b18006012c0368bf901622f9433c80c2816308f4001846117e20ec402b8391005602c45bf8b750326369a058c0171772000c0368bf908c22fc46958bc901621552061c017177102c62b2802b1d920b1c1208e44801f2dfc0078b2880ef003c57f407387e6119a036c00308d2301c036806f8c4e2fc2036c4610005013e11382490e6500c61218bb88007000c5948031009b2fe42f682128007013400183db152d000e02683a700062ea400b8bb900622fe411f8b61006a01445ae8e4d009e19c457f8bff0d5e15cc20b87191d8a09c4603833903d5013e01885ef17f101360018ba900622fe40268a9700a217bc5ff841515fe39342f683b31806108c5f2404d8082013c0268afe809f08fc2ae8111015e09cc30485ef07ea34bc5ff404d882a17bc5ff400396c215ec001802f00522bfc54b83db0e45000e2bd804d00062a5c02782511bf5013e0018a970af600c45fc8bb91b161acc33d83db1d9e348c3918bff07ea2bfc08880af0161000e2bd804d00622fe45b081130496013c0cb818b03322f245bf8bf100062ee46c586b90cea3f2c1d383b3080610845f2400385ce093c6868073043a088c5f2827f0afa0ecc001404f84962d645dc804f00da2f9471f83c7049e152c5f8406d809e0e9c1258e530cde34f40288dbc809f348c2f7840d17fd00c65b0804f165201b45f28daf152e00a408980311772005c1198ba9009a0f2403a8b7f031604847748e35179219c412e86891abe081a018cdaf152e044c014805100ee19e41e4804717522bfc11e8273015e01bc078827f0b3e095c5e48031058a1a9c729406f815e00a434186850cf61abc33980c303de04c4013406d809e2ca45b08e3107b22bfc017806d177201bc6ea8d23152e2ea41ee869717e101be0368bb91c622bfc057811107b215b41fa840d17fe02c433f86ad0bd6300c7ec822704a607cc5d4406d9c622bfc1ec856d0b1a005c5d485751a462ffc1fa82770d6a089c7ec85eb1805013e5b0842d00da0194038806f16fe2a5c5f28bb9002e2ea401481210316013c00382331db62fc439b8bc904ba16dc103858f0582300c09a86b71afd10b65b086cf175238bc5dc842d04be097454b8bc90e6f00a40188e3115fe04546d98b57180510b63678ba9009a10b45f8873718063b443abc5eb17fd1d4e28a8d248e6f163c2db47339fbe2f22216c6cf17520f243998be4879301341e487271e06) (q (ReplayFast.packedGroup 6 0xd3c282820503de143c0558801096e205c11a812b1d5a20841a4881306a60c2c09187e0846b02ac1a7880103de13d40e0837106de071c34886930d9a1b4c19e8f8d0692204a102c1ef0a1e02ac27a8349040a20241ad87a106160d3c3fb4205869207bc25680ab09ea05cc19e8f130e3a075636c88131f1a0d3c400417b83de1434413414782be144463c412389f203041ad8cee8157048c41680ab0f5104ee1d18fbc815702ac11a411d89761e6a055c1d506d60dbc279811d0a0e0d3425d8783015612dc25686db1ac21e2c3c8874901720d4475686f90ef608143c640ab869a13cc31b84a906e20dbc3c184b7095a1b6c3c587910e8202ac3ba81c318a504760ea8347102604fc279863709520dc41b7811d0386143c1ad817b0d9a053c3688fad0371047608e8ea30f6d047625688268157146c223813b028e390c75780ab00460e8408e42378a0e111c11b42418ac2149211fc4c31ea5076e2618bf283ab1ea40ea81db106508f67838770846f130423741db86aa1ea20eac1ef03aa0d3440041d589e6156c36d417386e20dbc0e1850f1bd105b60b1816d01bd036606c80c281cb03e40ea81db02e613ac06f80e503d503e607c8ea0846b0d54419422389e61f9436d420d86e20dbc00a833b067a37a2102c5cf080107be091882c83d702246b0412383de204c1a387a903d61e6c2658123045620ca091c123041907ae0f586f30dee10f43b88229041907ae21c88170446209c259820503d508b620d845484571454109422986d60dbc05e84f907f9088e25f81ef10260d1c106851304261ea40918832842713fc324853683d30dac1b681e883cf079c413420d886a2082022c5130089081e1c781fc840b0dac1b6807d077d07de30a800083e7010403580a282470dac1b7812283df0ae40f5c43d0ee107a65238a491b2a29320cbc4f7032d079e403806f8c2a01ba0cec6930fb1065e1b5836f0b920fec73e4191899214da0bfc36b06de104c27c876882f7070c1b8836f09c61a8c0e84177813606da0bac5c91dbd048e2e48766823b146c736411b88b6154208cc5f90c69045e7328d9905c1042e1b783710cb9040e181830705fe22e2072c0df016d022e115808a8077047401d83511aad0246141805b04190036006809081bf00343dc40d1801a034206ec00d0bed036e0068176819f00342f140c3801a2bea058c00d020502ae00681748143003457b4089801a2bd2043c00d019d020e006860480f700342ab4023801a008a02fc05f1b1d01de01a80de801b036c006881080df183c000400d855e0032036cc1300da31641168ada80db09141178aae809f17247f1404d97562fec1178bba809320a47a18c15047230c2022c447097e1282018cb2b19fa2c0200ccd9f1571003e134803f04c9000e02c80af0cb500060008bf900062f6400783ab02362f92007c00117f217b4601842700022fe40228bf1001e0f345f2858100062f640188a97005a006471d8b28808b00045fc85ed180600040018031001e12a421183e88063003c0008bf90bda17bc6018bff181616fc1f18bf10c4e301c2b886431fb6175200cc00117f2092c11f8249152e2ea45e480ab180e00045fc800f07c601ba007c00f152e000c5ec800117f23f5c375867100062f640078a97005a00045fc824b0bda2d746018b29085e2f9417280570b022fc41cd8e3708ee062426785351815003e0008bf900622ee4034801917ca1604022800f00921bac2f68c030b3233946058223165214d402e839b08ee133c0d981a905e501260018bd9008a00c45dc8069001e36b45b08037000236e45fc400f808a00c45dc800117f209445d48255179218a4603800f08c62d82022c00117f200c45dc8bf1008a09542a5404597e20114024800117f200642eb8e0d0a9501260008bf9009208fc5d4404980622ee4034800117f2000c01f8249009e2f24055817f08e101160008bf900062f6401d803f15fe1f2c5d4403180022fe411a801917ca00c467f8b28806300040264019800208a2007c00117f2000c5ec860701c900060078a971e9e003c54b800103e62ee200bc2611c41003e0008bb900062f6400c8bc9001e0eb41db8be517e2005c5d4856f07a5003e0008bb9046600645e4800317b200045dc803100922d840368ba904ba003c02a8ac50abe0112036c0550ace08b4562404980322f240008bb9059e07ba022cde317fd003e0008bb90466300c0188019179200045dc8055001e2ea41678b611b7619bc35880c4806300045dc81ef00622dfc00c8bc900022ee402a800317b200b4167825d16c2062c11980870ce219bc68786b11b9e03146038c0305a2378c57f837f17fd00c600c8bc900022ee4018800f175215bc12e80c50e86300a018cbf11ae62f9400084a5177100660008bb900aa000c5ec802d046e00c400c86b90cea1bbc765808717e206445bf8d7300ed00c60018bd9005a00045dc83ad076e2f945f88d73084a2dfc7748b28803300045dc8055046e00c400c8be5084601b2018c01917ca00045dc842f018a300a00cc00f1752079c0008bb9046e01540018bd9005a1c6c7288d7716fe09fc16b80310de219dc0228087010a2d840c4810d0092048c03d8103003101ee0898b2880630004018407784862f92036cbb9180605ec712400f818600060018bd90b2a0004113825904a6) (ReplayFast.packedGroup 6 0x23843c9893a882b0d7c20a42e785ce0c7c192890b0f2627aa27fc5a7050e17c2275c9351d6e2382271c34901fd10be424886d085e3eda260cc6f1092030443644a7939a3acc49c44439476253c2878442894b06343aa414786ba051a01dc03b0c310cd627a833488b73ee422d429785420a5a0cbc63b032d0f2e2b48d0487430d6c1d042c580ba0b120f9c3cb03e50a6e2b1829a8863146421844a18a323e9224ec35b18f10c1e1838630890300d4355446f86b20d6c49c444389e6048a1e9c50f0029048e25d8122846313d400a417f8b92190207fc23107a603fc1ad817e81ff08c407f893887a72764118c2a3046213c4511423181fe3a4451182311456149c3898cd706df0dbc0ba834d122508c61e98443111210ec1a7835504610f4e07f8948800b1a2c00242ed8846360a07fc2ed01fe01741e984a481ff0bb407f8f0d093a0f4e15182ed88de147c32782ed1456288c1e989130a521c4c66b817488df120423784a100ba12966cd8876894303fc786849d966a05fe0bf88b489330a5447c4481854611ba23aceb7136511be1aa88c3069e244c1bc89f288db225c0ba88b285db0d3417644698b92271a231cfed1475116e14b89d884d30454543426584ca09a401f80a2885f12ec41d442d8b261272173c21f0a32167c6e082e7094d08ce125823318b50e2e281838b08d90b461688b88884324842a18904850b38e42bf82851da508be5d8822f1741105e2c6839c85d30ba46c144159b0612740a784a91d29104605081be881f15a47c344018a7e34021fec89911ae33d445d43fb888e3b0c05183f380ce01ac73643ef91fe1b6c47d426384d2098c2b78d3487c72c9c0898a9480bb0d1402e4185830a29a4543819b15190f8629d8de487bf00447a843dd89e613c4465421f9a223a04739821d043e370a1edc5e709d90f5646b8fcf11990b3615e813105990f4e25d88c2872b0e545fd42c38a0a0b0a02ec34b00b90f460a28384879f12dc44643cd897623321d0c357127d0e7e2c984a2822313d4088439789e613d4488439587562f9a1c3c4b711050bb6755833102062f2a145ca230826244a118ca1d118627cc48984b90f25017628c8477088e37ac11884c3079a0e9c1cf8d6b16ce05940b88bf317ce01743758d0f05160bb460485f51aba164428284ef07e60034179838907d10bb60c4862b0c4e2f2c5fd81a7034a0cbc12b8a9916c6089c5dd80290dd10a2e1d38559070e2f6c6a3874f1532068c5b14243808234ba118c4470a3e0f0c78183a109820e7c5f383a705ae35ac5b382eb05da2f2c5dd82311b0901761cb8243072a01745dd858516560a2c60243cd8a3e0f267818444878f010402581b687870cc40818f3e877f0c547ce43a18a3e11121cdc50f1a99040e1cd8103062a0c2c45b439b820622f418789e886ff05f473a8d6686e3111c7de42fb86da22fc17d88ba86df27cc7438a2a86db0c0418489ea86d71c7436c8f8c85e705bc179433d89e613c451d433b80d60f420ebc0a31c3a01940eb433982de39ba179c165004501c6038802285cb07a41a4829c85a3062c5b242cf8c8611c20f7c1ef0d7109ce6898952841b174c2e8807a83d3290444882c503d20d1c139820c858b0d1414e41e983d2289a14ec8910572289a139c34313823cbc4ff425386f60f0a128c357142104a6094802281070d6c4a940038106000a127c0830bc9091604185fa8267020c09940058106001211ec0830a7108d6041865883df020c32f419783de065a114c5a70c65065e0cb8435112224747bf8a34841b0ac447a420597b607e629a8bce83df0d1c51341d589f639920e0c35913c5065e0ea8891032e344c0e041e79ede00020eac1d5147a0d1c4678891123613ec7b58f7713f907560ea8d13032d0756520889111a60d1c27989e3123a12ec2948f8b13fe1c4c3498cd71e36360432089c10172170c0fc829d130d065e51f88d3148222440cb81d512a6079c7df84f30a4e136c159871101ce261c34c8a7b1e2228420f4c2ad1381079e0cb8a2683ab07044484111902a044426d41c193c60a845134197947e254c4698a4109e61e7c3898cd70db605ee1a189fe82e713cc2b0879e82d71b146984123862a0052085c69319ae042a08ec6d10e221d041b187870c563e9a085c08309f633a40e48e7d024200bc32b40ab8cfa101a041c10b03de05ec282812310420754413851b088e13bc1f780ab095212ec25b879b102e35a47b4816b0b36020a055c17302f602ac08e81ef09ea07041b8836f1bd2065c29241d582e605ec055811d03de13d40e0837106de12b47898de9032f1c7419e81d482f720cc0bd8197104105fe25d83151f8505ee4198f0302fd042e08587b6823b047408587b71d46209c0bd80ab03de13d40e0837106da0dbc2568f1303ce37a4388832103d21bfc5228623090105fe413817b015607bc27a81c106e20dbc31b84ad1bd1048e08587b7024608f20b9c10b0f6e05ec783877102463c0c410412382fe02aa08ec11d0f36042c3db81ef0156048c7838f030ee22084294869d0451048e05581ef02f63c641a18800823b04740f7410b824607bc28780ab09ea070441986370216295a091c1ef0a1e02ac27a8205024605cc292833d0e263a5434981c7046a130c3cd8e65031a20041068343102508d605581ef09ea048c52581728247))) (q (ReplayFast.packedGroup 6 0x20c28684af0a4a1c4434c8f0b05160b7e157886c85170a2c16f82e9855e24d2145cf07038324d414a8938810722440e08f07010507061458334824713c40e0812285173c1c7df417982f60ae407f817b051605e415788f8851705ec07f8179051613c428684af0a4a1c4c349846d069e13c428684af0a4a1c4c3498eb719ae05fc4e3428b855e27020bcc4f102f20d2c1b6828b0a1a12bc29287130d2600541ab842f12150a2e128828a82f30d2c27884e30a1a12bc29287130d2605e417484f10a1a12bc29287130d2613ac38886991e16147c17680fd14f60ad4235417990f605e442444eb939605e448044e389e227fc48e8e650d360d4c3a68e7d14810ba6278835905161434091428b93fe3e4448e417b85d205ec44484f101fe0a742578ea90a461c4c349828b06aa13c425785230e26335c73e8a2a894f21a475b884485d305ec1a382e8894b01bc44042e981fe12941a284a705d227043708bac894f0ac447c44a589e203fc4488849175a1c4c3498e6508870d0c43d417b81fe05ec1a38ea91f9e0f4e1aa8a2a879b0aac49542df81fa03920bdcf0709e203fc7df817b095e149416f871312261a4c66b817508ea0cce1a98a2a85bf3efc27884af0a4a1c4c66b86931cfa0b7c1a4892085bf13c40558e6505be0d4c1a189a285bf0d0c502417b9f7e13c4513891d080e1c4c3498e6502f508de07e8f67177d082e307893e82930d7c61b40ff829203fc46641dd86ae283207fc33301fe0d5422140ff841607740a480ff108e017415688f281ff052410580ff032a344c4a7420b846e077402e814901fe22144d6890f09ea3a4c34987131a26129c4a0419589ea143c1ad81950a4a00542528e9483bb0f3407f8149046e077451182af1379077607e81dd029e3c34146820b0696288c50682df13f50f3611b8149144624644a783cd06b60c5427a83d2888708dc0a48442894f143c3e044439446253c1ad8442846f052446680ff1a260d1c0a4894f0292143c48c8f19046d0fbe3cf8d091fd90f5618086d48667344c07f414981fe344c1998149113d0cce199850f029213c446184070e26335c0bf82af11ae0d4c457433382920cca1b7c2b1115d0cce28784070e261a4c1a288af1f9e3adc46b8355113105260a484eb066505260a4805d06de0f54158893487ab0dbc0a4885686df0dbc38886990a1e34c40a4805d07aa0ac44d443d581fe01741e182b1056e25921e1c21714f6109c147436f829213c41b7834702920fba1b7c50f11120d6c091431790920ab447c4149862e0524199c3330a510c5e3898cd702920c5c1aa835107a905260a4850f06b60cd6278812282930c5c1aa814909d61c4c66b836f1455066e15788ee832b066c19a8eb90d2206542ee419b99a60cd40cd8eb8862f0c5c1e184a6878b0abc47643c3862e052428f84f10ca613ac389871d0d261b641e2834f0bb630042e68468862f052418b84e30a3e0f0c283834f0aa9141e3698713080e3a4428b893e89c7143c28f83c309d60d3c27144eb8a1e13c43e044e38e221c4c34c8cd71a62242c0ba8a16862f03fc0a4851f0ca60d2c6bc831688eb11d448943c588da244c1e28904862f0cdc5e587ab061a0c5a0a4c34702920d14253cfc708431c4c34984ea85d3248c75b4149884203fc2788149094e0ba447c82ab1af223a2174c4bb05d1129e1a98920829310841a283490a1e13c425d85250e261a4c0a4446d9cca3adc4d1442f9cca27aa210c63b0a3e192c1a2863b0bb63caa20ac7470db50b46783883a82933adc4e340ff829203fc20a84f305a1105627a891885a30d5451d40ff85a20d1c07f42d185a2052402e888f137a24641e6831998da3a4a168c14913be052416884f501fe0d1c48c42d19e0e05244a78149119a12ec2878eb31f660b440a48a0d01fe052421d8a2d1476169c18c83fd86aa246218cc5250e2a199c3898693029e3c644fd83190c163e7c0c681c685a3143c2928713029203fc66b8e87046f0d0c4fd414982920ac40a483fd05a2138c07f841510e905261fe82d100ba138c07f8863114e266c7bf85c911d63f1c3898cd71d0e350415b898f0bf2256c19284470a0e052411b891687fb03fc27182d1054a0ff444a84158f621c3c3a586fb068e3f1c41b43fd80ba21b205fc0bf11b10fbe02e842e87ab2564387893485a310ec16843338976227a176c511113d0ba64858eb311310b9e25b84bb11350b4669082d105ce03fc29c8f0709c613c4199855705d20d7c7d9839b029e039c28c821f1a361534176433386660d9a174c5290e26335c27884a708d90b4607f84f10a723484294871319ae1a4c1738f07021a138c1a183470aae0fbc1af8fb30736053c07380ed01d6146416882f905d2346c21183fd1b06182c2108eb70f2628143fe810a85d3167c17442d1829e0bbc0a783430a521c4c66b869315760ff4009800700d2152c0a682d115690b9e69085390aa203fc27183670a82111c17383511f2e176c20e8c010bd63012173cf0709c6155c27884e30a521c4c66b83ef06be0e6c0738fb3029e143c29c80ff082a153468d83d51d660b9a20ac51906be0e6c073841505da344468d45578a521c4c2aaccd711c205d44ac45518cc203fa2a5c18d061e071c482453989c63f82199c34d0665146e2e485cd12650fbe278846d07de1e4c0ba89c88a23) (q (ReplayFast.packedGroup 6 0x3947d4401b80360bde78e86a10e063bba00ac50d002a31dc42d42a9864e0aa210ac2c10196091c193829d063a09fc28f864f0c2a2a6400084ad03122fcc17b81b117022d8c090805308fe00a45f38d9f17760b742c58e23042903961ae815f01ca134c74a401b85660a9c43340158a1a006c00a42d58a1e00561ad8014848f032c66f834f0952344c1a1851f0caa2a645e582a9048e143c00d82d51d2e044c157885887e32efc0b381df01fa02647af43dd88ea288a176c4a711090b8e4af851712b90aae15782ab10b505fe43f8e9d134d032e1a580ca825b238442b8e931269032e176812d069e04241ee80cb0a1a3c4c3898cd70686158c15788ad02fe22aa065c10901fe154446488d10a1e3f3a05bc0f507e2032c05b412d825a3c0c219846c825b147c1a7864a814f3dec389403390960b8c09680a7006508ce1198f5a8acb16b42d7807a85db0b0468982ec8297111c0a5454d9e3a1a643888e6685db0d0c1a580830a8603cc1a782ed069a153415183968a9b05242a645639152384c46041db8212234a041c1db0aca147c2b38083064e3fa2041c083058a10dc2b145678a86159414c89c081070fd4041456583b6159c28f85648acf3c0c07f43a181260e822b2c2c31eb90b9e21982e68107020c4694563821223222b0c4b71219157e02e8845110e1ec4434455d8a1e3afc74a85251a16093a2adc341049d09ee0a284c304f5155e25b8a1a8aab13cc27a88de8aa3042444e454f9e4214aa0edc5430a9e15440ed82a30a1e0d3c5128fcf086e287a085c4f506be143c74a8ebf0a4a0164075871319ae042a0edc5430aa2153c1a782a30a1e076c78184b70876286c7e78a1883b7147c32a843703b603fa085c70b021515460798543054625222a6c2a3053224ba2a5cf030539150e12889ca82b70d7428784f30a4a3a5475f871302b61a4c08580af1b0109461a1825087df12b40f4424f80b2093c0e3425181e609442a6834d0aa224e41f784ad096e0d2c2878543055e3f3c4cb899307a226522a1c5430a960f444e743ef821a0d2c28784f30a4a1c4c66b8fed0d2618ec1f788eb0f923a5c3b981c900b202bc0854551869609b22a7c2c504d915361a789e685fb00bc17e454b895a274a072c15f01c9150e4e888fd0a4702ac4c8425184a2272a1f7c9d709e619947f6899084a30d0c079834b069e0d342a182510a46065447583ef11fd150e49b88b113220fbc4eb4523855e229a110c2af11d503ce11089cb0686088407989d88a23151c7be42219e0e088211ec6bb0479088611082a510f506762798b470a4e170c389819d1e6d120e0aa860f09050b564af8e1312ed088678380f306860a94444416988662452095ccd70d2636046748641017204ac2e182d481e70a8c4e58511054610dc29180f31d4a185400089cd0c1e278a07cca350c1e2832079cea7063a05a411080f901e512e625c85288a230a8c4e585110a830a8c43b45398ea23faa291c10911691446151834b1b35141e1b084f9895a0a72275c1091075138e23f8be689b30fb47cb446d8a3e23142678bf28823130c20843ff9d1a04fc1ff4129812606b4094446b8c961a52005c00b000e061a231cbeb152206645af445b96b62d4c0c98a68866b012c1c7423995a632b411c8c50853f0cd44ea829f12e90536003814c819f0404067829282830d4c0a04235846a1cbc30040e39f82038c0508f38852303d4148442f827237fa202c29513c908a621d85b882830d240a0416b9a6205ac40f869f0c3a08a20a0c141145108a635f82cc83cf12c411441b58c2a079c50a413789f23e42079c0f3013204dc0da43ff82da06d21b6c087023d08de5df81df01fa05840b38237010e0db21fec2b5131503ee10b870d14f60c8c07d43a1811a008a07dc0fb01ea3354011436d8132047a0a0c2af138904de09b814100450d8e0a78f4a866b0ad415189668603130c6e3426f87d617842e2826f0b79051e181814685fb001409a41e383c6079436542ed85460a64454427384e60d2417688c3055e22ba17dc2a110750bb61a9827285c7212c0968ab684e7233413988d7068a0d1c45787b11131093e090824e84e709cc46182af06a222ba139c2731186233444c88d71efe20ec15188b5056a35e4452427384e6235446182b91076397c15188b484e7233413988c3055e0d2c45742739186226446b83a105f6013a0eec2fd01b7036c732419f8c1e150a084c08301fe28d428684af033e288c0848273141a0774180823107f909ce04182e3123203fc51a819f144609cc15c8089111d0b8e04180ff146a067c08484f5175a1c4c3498e65069e27ea139c94f0fc606544fd834d1231042651184af0a1a28ec3c387110e3a1a6436c8f0b1e820a8c15a894f141a277c0848982833f0d2407f8083146a28ec27982730e26335c2318345137903961ae860f0809036e098819e811303e407280f303d6022406680df01b637fa170c1550c1e0b82145c30105c509ce2868bae84db116c4384251855e24b2091c123015505ee1ac854e82f33f3c4d841238b9a0ffa041c17b057205e40bd80ff01060d441a6812306da13c4128850d095e005468983a084a3094450883630da21a64788827282470db42788b3505162cd450889c113fe278c15e81231f2609b426c428b8a1a12bc00a408381fe05ec0bc835109e2) (ReplayFast.packedGroup 6 0x334c0e4802f024204d40578004833f3ed4394419b925e0a6449b4123925e2504060812282ff143c1c0414b86b60daa072c0e5029629ec0cd414b855e238a011cf0700463a8c172406f9e060b92011c06f00460d5400a833d0296057e0af89a28297008c1aa814b068e344c07982ad02fd052e01183471e0e21b44448295029505fe28687f9145505e6370852682bf14343e389c682b7088c44a414b9a2621da0a2c4f51d3a149c37089bc827b223c055886c81b31304447406f81b2008e037850d1e0e3374011412d889636c2037c2d708ee01ba07ac4ad01e904767528a268233183c48540f585fe067a072c499044102fe15789468107192c72e4015869a0394160801501e60d3c05f855501060944789871319ae0a541a18fed128d0396160801501e624d405fc2c1002a020c256834d017e13d4279834f124102fe1a682c1002a020c28685250e261a4c128835f1d2a055c3888ebf01da03ac1a1834f0196062405f8295122604640e381c910160bf205fc35f0582032c0c488f90232071c0e487db05f9008e11f89a8802b008c157801480f30ab442b4015802a344c1a189488047005403c401b944a1534503401581960d3400d801501ca008c1a7831d055e02fc15a88e2817f052c1ad850f0582032c0a28189017e14942548f2d0bf203d431f812d027a1d0207acf13137d02fe0a587110e261c7434c86930db214ac08e8eb90626258a011c0e5055e039416080cb069a0d3c1ad801500360d0c28781890296008c17680bf01ea14ac254812d023a3c4c47a411d86b6143c08c811c81eb143c05f852509ea23bc17b88f481cb0d341a1850f069e0e5c0728526802b006c065834d06860b0c13d8015055e03d209ec1190bb904b606581450d261a6c369874d1d723e9c17c812c81eb052c12980bf8e3a1b6415a82e280470ad44b14015819600541a683430586006c086850f028a008c05f8fed0e821d2c33586fb0582032c1a183970a1e149434c81891f9e03d40bf81d102331a6431b81c303a6078c12740f58ac210cc48740bf872e111c2618911140e25dc05585a90a4e0c145108715070a36c433385570231008e28789a511e226c43e8815b02f212dc169401b8582032c00a834d06860514194809900360d3c011815f055e0d6c287818902960bb4295814f037612a4292871d0db20b5401880be80470ca410b870d1cee04f401180f514f5057e1cb850f048e149c38982a919ae3fb4512815f140d091e4d2854d135d006e065801501320ca4287814509860b0c00d81bb029e091c1ad852b055e0bb634c86d1023a0b5628b89a6848f032c1a1834d05860aa4287824685a726ac1c289ac8553143c38887130d32335c29581d106ba281c483870b1349094e287852682ff0d745044015869a032c00a8329069e143c0bf825305a63c0c0f482a9042e1a34177860b029e14ac35084ad1e261c0c3a242d3909a149a129c17f069e143c12942a99e2613cc27a854d1211094e1a18247872e149a0bfc0cb002a0ca41a7850f028a1c44389869901ca0d6c29581d3029e06e407384c314f607a478e817f135103963898cd7069e091c1a180e482ff335c129870b02fd094e7f68908848f0d0c4d9423f91023a74485421586ae24f20e7c2b910d904ae23489bc81cb3fb451540bf91ea0394477403186b618dc28781c30a4a3a5c74a87130d26156a00dc2170f1d00561a7834d039e00c400a80cb047e07a4707801b096e02fc445401b8196051400d8031039e08fc0f48253064e12a479685f91a2604ac123850f1f8a0852129c3870abe0e1444242478196215441e87b1096e214c1e88850847f12b401841cf869a00c400d801502560d0c0e742159a2a18fa0e7c0cb0a3e0fbc7078f03017e193c070881b0ac104ae018801b002a0d0c095414b89e613d447b412b819612b425b81e91356383c05fc00d020a10cc0704031869a00c400d8d13017e0d0c7e2850f0a4a1c4c66b86930582032c0c48845110e1d8c1768ce10aba17e41ae812b063a21f205fc343109d00c61a6801b002a344c1a1803080f3344c49a40318196051403c8397017e143c01885250e261c5c66b86f502963f3c74f863f0c82243c47285f90b863c9c74d890d1eda16ac129414b8a1e14943898cd70d260b0406581890fa223c42ae841319c20d744d685f91f520c7409540bf925e236c7488e9e8063244474f89b080370d341b080150196147c00d84a90062141c0a28447017e052c28183d107160b4c052816f00d601a40dc87d70c9e21846e8804c817f02fc41f82a7108102fe640885f10b21ec442e4031817e006c1b0851f1a2613e47818030825b17e4796401b80363f14096850f05aa1494389869319ae0c4c42f883f0a722162096cd1310ad006e05f812d03d20d8400a80cb0036142c0e784c3088e0fcc28183d11d8602920e7cd130a3e00c607080310c9e2c02096c50d003602fe08882b3055a238a00dcd130aaa149400d8712806302fc46e8930802b032c00a82c3069a04b425480150196091c19382f9042a143c0a281b7029e1274018855f070e0f444424031872e032c0a281b7029e147c781864f01c200c407381ce842b032c68982a9048d04b600a80cb048e0c9c28f823e80371a4c09640158196091c1938d13053a085425680cb06aa0c9c14e850d063a0be415480150036))))) (q (q (q (ReplayFast.packedGroup 6 0x234a0a5c5050941051675581e8827b0a9415882b712b504d63078a0882531b5c37d8f08819710dc00dc023026a008c06580ab1176006c01180ab023b088c46b401b804603fc05588d3025204740118353003504d607f81da80370d1c05588cd095a226400d88ae8253008c05588c3004602ac08e80ff11a6032c45d81291199047601180ab1e0e227a07dc1b9037a023405040f789ea011c1b18e94806313d40cd4023887600141a28005006208dc01180f7143a252c1ad811d01f61e8c1818a0a823b0ad44bf4031800a0d140118a1d0546276a011c005068a12dc07b8023000a0474294871d0db21c4c66b818906a604f4018834b13e504760028237129214a438e86d9056a145c49580fb127d008e084812f01ee043425b8023023a2764515880f0216252208ec14508de0c2c09a82310a1e2562011c51f0ca60014011814b1456088c08e414b896e2fcc002802306162f8c5e541458546150a018c4f500620d2c502413d800a08dc07b8cf514561f544ac413b88de3e3209acf8d19ce3a1a07bc0f702130d1400240f7800a0d44489810901ee04bc2a48920825f0d4c00240f781ee2382084c109026a04bc28784070e26335c73e8920826b0d3c482412f886e2462084c0050046238207bc00506a208dc04140cd896a120a064c189019502fe06480f68157062408440a787ae100a041c91305462402011c23701e50016041800500460d1c0538935017e02ac28785270e26335c36d813a8157020c05589c6817f13d427888f2814f029c0418f031381029e04180ab014e13d400a815e814f020c002834711f1020e0668083014e02fc28781450279048e2878e12817f00141a380cd017d020e2198082819b10ec04140bf85622122041c0050a3e02fc0558082817f029c05580bf0a1e384c4c640bf8156005428f80bf13ea07b43258bab1aa239ec2ef82010af23db460080c18b9a070205fc0ab0a3e16e432585ab17f502ae1a48004814f029c002832b0a3e3fa2053c023079902766358bfe80f301e413b8b0480f304bc61540478a1e029c292401b8a1e13c40608778800b001402389b2800b0ac40028047111100160238123000a147c00d835500f2176c32a85cd180101e625684b7143e027450c401b800a048c09f8d61019a006c04e837e803700540118123008e00141aa80bf1f4604fc6b080790a4a1c4c66b870f128e27c400d816302da037c04681b707fe13341918a1b12ee177c2d581ed015502fe7d1894113da2884287824080f314342878942808f02fc03c850f09e2052c023412989e205fa023c047027502fe02381231379027609f817d025235841c480c705e501e60dd804780f2143c09a84f1017e011c1568015038e1f541ad86d10d3214ac0a7809d0385071e156887a80f3011c03c417782e2338a094c13f0986111c6b081b9036e031c0468128826b02fc09180050046005409a894f0a1e011c6b3817d1ab605dc156854910f105de4fc830b1af61272023c0bf0246001409f84c302fa358402380c706fe0bcc0bb419b8a1a074a0bfc4ad06b605fa05fc0231f7e048c0028355017e066c51a40bf8046048c0028355017e3efc00a833d06b604fc0e781e30e1e071c3a584a90a41078e1ad8355140a074e2568380839f0d5451d854913f502fe28f864f0bb6300405f85cf129d071e38785cf0e823ac434c82f90a9d07062e58a3a83373f3c52041238246066c4d941238562066c09188888337066c09181ce83370ab4781819b02460a7400a8e670e3a1b641ad8f8d10f5066e0918079804601e209ac3550009048e7478004815716e45d14005800a008c0918135038202ac080819b0a1e039c0e3835f09ea0e6a0e3c52313a1070609189b30562048c21b8888826b244c091c2af02460704287800501ce0d6c0e986990da2044409a80151f1a21920e0c023126a008c03c8135800a04d428780e706b6074c34c86d1020207047c6813a83830d6c14a8f8d0a85058e0b1842e826b001408080230381048e00280e7002a048c09a850f06b6074c34c86d1038e0ab475c830b1085048e00281350a1e039c1ad81d30d321b4400a81010246071e7c688ec82470a544804005804600140e381e309ea0884091892f10d226b428781788247008c00281c703c608fc4a440ab815624bc43486e3135902ae091850f1d3a02ac442412389ea048c42786fd0d363a4a110c1c71366078c0e38005044208fe2878e9d111108860f181c7004600144278e9d0a1a152a0f1c913038f071c0f1811100460ab449a414b8296149a09ec50f0279078e00282de83a310cc44641c791f20ab4002884883870f3c1c0413b802a268a017c4ff0b4e0fe41de847f072609143174005827600bc00281c31366143c0558a228387070c0028f03144e11042558a1c838704ec27a802f0a1e14943898693000a10dc1ee413b800a244a02cc16f027500be0118949000b070c02c8189086e00bc27a82af000a0abc1ad850f096e10ec4da836b080d00162878015133e101c26d87110e261a6434980050a5500be2878015055e23cc476802f080d070e01182e88377008c49a41358046238202cc43700b2039627a84f11231016602c850f0a4a1c7436c87130d260d6c74a8e9703120abc7c6800480b3008c1578931084214a2017c71d0db23e4c15a80e4800b016400a83c50f9a) (q (ReplayFast.packedGroup 6 0x426002890281ff00144c540fd800a239a07cc005130103de002897c81eb00144ee40f3800a2552077c005147103b60028a4281d700144db40c79d1a04fc0b184cb018e05b41d081b681d3100468240c38376030a072ca9903162d8a071c88910f61f8c42b40d184d22bca065c519060102b600281b4810b0ddc13a8277160500a600e8005019600a421e814113fa246c51e830b19ea1d043a686c30db23ae414a895113c2077c5df8a0f0046072a014c005087a05040658271021a193c07281cd00ba0c2c074827f03be2efc07e878507e2008c30a816102ce2d4408f84e909ca2bb463a80d100a20a9c0d581a5197a2dc42588029010a19bc34080ef015a038a074c00508090396002814100ba247c0028f9b19f6290a065c0050192032c07240d596ea1d7c00040cb800a032c21e80d50546271411b89e481ab001418580d501cf001448f40e5887a290a06accf50e9a1b6475c89568197001421e8a028193001421e814081872fbc5fb8621000102e60028a30816f001423540ab800a17fa00dc347015614041aa801a81570d1c017801d06a20ab4037c005138901760028a02808f00147b54031800a3c7a017c0051125008e0028f70803b0014514401b8c9a3a0a00ac00513c9003634a8005802a032c006801b000a007443d89051dfe0d144d1400d803a0014006887b120a27cc0888d131275006e002801b004612ec45d40238046006e00d800509ea21ec502831906a6268a00dc01d120a001601780051a4210cc00e80ab003500be0028023895a008a002c0cb006200bc0028047016e13d400688d7142e0774759814f1e2a2562023c05d000b00141a2804700463c3c38e86d9044628ac7c98a16808f008c00e890b01ea2482017c031005e01bc02380b781860b147c5883b1e5e22ba023c00d09ea235c1f3813103d2011c7cc895880df00bc018805d803a248400e8e870e961bec075402f821200c405b80b900ba030c16281e9005e3aac088806e81870f9c08e405d9076222402e83e7028902e601880b90046088c07640b982b6008a05bc01d1242244c0e08316806300c409783530f2613d441d8319115d017641d819510ad00c61a4801d01ca2122017c01d122622244d98e9f001a344c748401d8062017400e802f019224ec09183511345017600e802f01920d54502401d801a00bc055801d06c20c2405c851f06aa194402e80d5016e02242848bcb03d639c4196405d80ba00741a882e88173007415c835105bd017601780ab003a0c2475c86d70df61f8c074401d868e00bc02e80ab031202e450480e709e600bc00680c3144e0dcc00e8948817300bc02e80ab031202e4073c0c31e06065a061c4f3005e143425787f506a226ca05cc02f00ba02240b9894880bb0d1c1e940319a260032017c02f01fe0d441b7402f819603fc41d4023800a008c162400d801a00bc05c80c3116a00c402e80aa818700bc00680b9120213d428e800500460b1443b850d0a4e1c4c349841313be0d4c4f38d25033a0e3406140b99e0e21dc1a380b880bb3c0c4f1402f80ba043400680f301ce18ec01780ab1e0605fa073c00d005e01740738347015603cc78180f706f2247207bc0ab07ce12bc1878fc70e2e1c5437a868f0cce066c0b440e780ba039c076c2b91455039e1a9829681cb0ae4489405d805e003402e8f0701560034079884907ce039a02ec347001a3c1c01780ab1112039c00680f3005e04a40bd402f81ca00bc02e800d01e618ec08e80f681cb0034079802f000a008c0e0402f81da003401788d701ca230c1a988af055a0b4207bcf0311a50396076802f0692235a017c00d01e60b040028023058a03941b08359054200ba072c005068a0ccc002405d81da03dc00dc0e50036017444c88cd1076057c0bc40f78036001416280e500ba003407b8cdd00360014162805d0c2a3c4c000871302321a4c20980f881ef337425240ed801a03fc0768f0705f503b61a388c2801b032c00640e99e0610cc25c8a2e80df227c1bc893a8063150c48083e7116900be4248889006221ea006c0e9058a0014037802f001a254c49a84d911c213d4173831881d300340748015127503a6006806f005e03a444f84af0a521c54333868f0e2e1bd4187819b0866252a074c00d025e088c4ac406f80ba3efc017800d129e101c15c871312921a4c1a3841311c100be42b800d801a00561a58014801b01bc017800d0a1e03a416289e3133a3a7426c890081d301bc07489e70446150a074c06f005e0d2405c406f805e03a434c8711001a399c03740eb9f8e2262017c02f10ed039e7818890805f0034287887b005e225407382c51c2621b2073c4f30eda052441d800506a2212408584ab03a100be0178891058a0fb4002883b0a1e3e5c78c8848805f04bc41d84af1d323e52006c00d054a143c4ef84070e261c7434986d9082600bc48040b985722762017c54302760d1c4ec400d90ee13ac0e3800d068e3f12006c35f038e0174448854d095a3c4c75f8e950e221c4c38b8715111e21ec3b6888101ce03b4075826f0d261bd4334866706420d1c4248047039204cc05c802f02c62234266800d01ed071e2a0888881ff0d44002405d81fe017400241c386b608520e0c223058906ee67b8000833701f47ac85a70782079a0bfc22303d1003673f800c82fb165417a415f8a1a) (ReplayFast.packedGroup 6 0x2a2a0abca8d022a2be2038c4fd088e39b403884ee82a30a94158815a803f0adc00f412d825a2f440e98bde825b07740fd8bcc825710dc017411b863e194a083c5a30c1a18ca04dc3e901f1024e10886b90dde07fa014c02908720136014804d035a0c9c049812b0a260c8404d81a10802357466c409b888e024e014843d009a16e401481a7064206cc11581e90816077c0b28151195e1cb47d5811b02690136026809b1e9e024c01481a7036605945f4810703be249c15a8942820f13f42504093813604b40498157008200a40d381b3035a10d41c7808d0a7e10f4172810701aa165c2764157808200a4035843d0149024e04d81b302ae03e4782809282af026c2dc4093825a026c01481a7036610f407c8d6300020a7406f8425012611f40f68b72812701ac05280251ac600043968b77163e2ec40498af902ae057405781e103de017a07cc0f917be2fa40cd8bd0825b026c2dc8029036606b421a812d02c606cc01481a70a6612820b1cbf317b607b45fd412d8082071a07cc0f903aa07b45e640f997ba07445e740df97d211f45bc409b887200a2046c4fd1b9501360d381d900530134190801d0052026c046802e81271cb47d5822e805301341908029005e0074046c2b301fd00a607f8141009a0c8418e81b3035a00a4327816b02822fec07c82068053013418e808d064206b40b1802901be3582026c0ab005e013419381bb013603fc10980930b720802049c1ad036611c40468093013608747b28f470a760a441c7812d0741084e07f804d03760c9c6f980ab005e05042888f47013603e469d420788e2111c6d88dd4840337cc69d404d815600bc04d8141009907fe1d3839881130edc04441fb877202220f6c3b5011107ae25e808883cf0df404441e3896602220efc4b1011107761d9808883b70ec404441d5875e02220e9c3ad011107461d5808883370ea40444191872602220c2c3bb011105ae2d5808882cb169c044415182ca0612067c4c1019d04be282812e829b016c0c8414580960e3c098c4591a49045e2b683348027004c0a64109828a013c08440db82620d740a880db09a205aa06dc30f0336036c30e811682cb05945c7847f195d073e1f2819681ab035424641859716324c23e8c9e80fb01f404440cf819e26f20bac1bf030a05b2092c125024e04a60db8128825f180c792411980d6106c0bf83a481d702241ca8bda818f0ac415b81228173060c69b407f80fe0222019c033011102d624384d5090901c605a80708113031c50e834901d6022408c89150172075451940b9868627d2044c08913ea0d3c34d874d0172046448a8a3302ea04ba075c0eb118d0226044869b0e9a02e408c8915039e192467a8a32839f396c05c40eb8172073c07581cb8c920502075c0eb025e192a075c119122a28cc3d880eb1efe072a075c1bb01d5073e72d8088839710f44464119868e04620e4c4cb02d907061b08654827f0704662813f19a107060e0861b0c4e32f20e0ccc70c3a32c209fc621197502260448119943a031e08c82b9111902260448915069228cc063888d068a26e43d884371459031e05c834914663dfc0974089838202241a38a1c811328bc05c80c706ea252c1a889b901120ab4446412f886a28b2063c8c7018e006a094c12f02d904460888311061a04fa088c111061204a20e3cfd1071d070630a8001145e183c50541bb800a03ea0dac2b100dd01966798f5100ca35620cec05b0d6206420cdc6c10599065e13085b8821714fc40c40fd8a2236a207cc5111ae9036606c823b174609245cd40d98216048c07e87b101f1033e13880cf01b106560c582068323161c6df418b83fa012c66c417f89fa1ce20bdc14101d905a66238c5508fe2e120b2c47908f62e520a3cb7b1522062c5af41358c1e25ca097c45b025e062c0cc8b76825f2a340c78a768257144c2628212823f0d6c67d411d826a289a08cc43d0171040627e819081f702ac01740f78282192a067c4c101762462060c0c1025502fe28d89310b96253205bc5a719d502663a3863c810f008c0994047808e00ba011c31500390016011800506a20d2c014404d8caa05a2002c005017e03ec00280bf02de0bcc049841080473fa4002c087000a050405b835100510016783808702820ca418e83270caa02640118005045208ca002c023010e0ca4193831d1e0e050404c8655017e026c1d081a70b72131c026844f03fe033c0024023864e0c741948087017e367c01183a1034e3ca47a384c70202166427640239e0e026411481410caa008c30a8cc704962bb204cc12f023a04640a38110810f146421b80bf013205bc0b881a703560bcc0b280870876047c0bd810102fe348c0fd821f0b7200cc3be80f682ff05040d3816502de021c1a5817104fa0f841808d1f02fe0d1419741698b7205a45fd4099813202fc26181b7032a0e8c050419589860dc20bfc3cb04cd05ee1d1842506d905e620d84ee813302fc04d808d01320e846d5844c81f7130c07d4005800a0a7a0b9c00507f90506002814082db00141394169800a3f9a0b3c0051f3505860028f4482bf00144dd415b800a26620a7c005142505260028944828b00144fb413f800a27ba09dc005140104ce00288d4825f00144c24129800a25aa091c00512c104760028928823300144b84111800a25d2085c0051311))) (q (ReplayFast.packedGroup 6 0x1ae468786af0cea02cc29a80e706d2034c59640e78086008401685af03a615a41138b3f01a700dc0c48e52816700842d781d30ade15a41138061984e0da4653405f884e16bc01081d3044e017c0308cab1686024416b840080c3162c3908b4280bf010c010802d0b5e074c2b785690a7e089c29a80b100c2017c2c58721165a2cfc58a836903561ab437280368163046c3954061984a2ffc5a0827506d20a0c08986a90d7a05040e082ba808716bc01081d30112095c130856f0ad214fc11380ed188e30741b486a50d62031464b8427167a024431c82d70b161cac64c402184ae09842b785690a7e089c0108a9d15562b1c0588368806f16bc2ac8060804300dc12b82610ade15a42d78559044e066c0218021155a2a6c55781b100720da435686e500c2098412b85351565010e01b82610ade15a42d786a50dba010c5508a9f0362034c26785eb08ba1ce420e8aa2808709842b485af0ab2089c01c8efb06d2386c1388ad314a206c40218061899e0f2402383828087010c21e85150165008611385af04c2066c01b856d0d6235dc16b858d0c72018c6bf8d3d01e6036c23b8021099e14540308a61083e1152030c41d08a900860108a5c806f095c130856f0ad215ac2d7822701ce00dc030815b15962ac4570841905921cc43528a630d6235fc2138ae481cf29bc5368a6b14e2018c01c841905921a9452986b11afe109c539406184ae09842b7856d0b5e089c073819b00c2062419180fd01e62ab454d81ab0902048453c40fd84c215bc2d782270d4a1b74762829b153e0fd4023862c81e7163403186b11a7a35dc6bf863901b611dc30b80f3084e2b5457381ab05ba29fa079ca5d14ca06ac16e80fc81cf095c130856f0ad214fc1138a9d15562b1c76280b18d4a1ac42f58ac9084e296c048863905ae162c3958acc80c300dc12b82610ade1564113806107061b7437386b10cc63b1454d80630b1a18e46bf8a59084e2a8a030c5af0336095c130822707ea011c0b6844501ce3b1405886a50d6234f40308aad14fa35dc0aa80da80c3095c13080610ada15a42d782270a6a051c13a8ab31faa35dc6bf80db02aa29fc21380fc81cf09842b78a9f01a714d455340b187ea16bc02384450336095c130856f0ad2089c76286a50d6234f405880ed155a09d40318d7f0042034a058c25704c215b42b5853d0a76089c298853501ce11cc2258ab31ca235dc13f82d70306060405883da81cf11dc55980db80c6105a064c5af07ea032422240d394ba2ab454f8fd5158503262128257084616bc02383f50ada15ac06980c90526103c13640d388461094149835104d9032600881fd0e4d011e21e85af008e0c9418d8569069e0b040f3825704c20be42b7856d0ab2089c32a80c91866048c62f81f5084a108c3528b4d033a3322064cf0707ea0fdc1fc85c902be103c06980db01cd011e023843d084a095c211815c808f03241fa81770b9210f402340db9456070c67740479e0e057c09d80f3081e034c00280e702da036c0a7831f008e28aa0bbc2610ada15a42d7813481db03b4563819b15a5058e0f5816282d707ac27b81638bfa10520adcc2303a62a920abc53501f100ce0198d2f0271054626281768287321463e81db157d04f63218e56827304e409e81d503ba2b4a09ecac7030a325200cc5131b3e0064229413995b632b40ed8c9c826b2a445e981d317c104ce54c8bdb025b074c5f3412395c6329c0e98c8c822304245698abd03da2b6a084c10919060614644410983f6022465640ff81fe2b1c569819b157903fe0768c8303b631ea076c08903a63252056ca8d03aa2a2a02eca8f015a2a32023c047009f3c1c07d404781ce059c0278047015600bc00280ed09f603647c8805c808f10dc023404f809e059c1a58015078603fc159802f000a05b408880ed01ce13ec7c88108809f03b4073816701de0a840178005010e013a086c16503be18ca07ecb151626074c52a40e980f2076c41140d982da10d409940d193863dd2063cadd03da2b02056c1ed151101c656c8add03aa2b3a007c0c7015a0364038832b01a2003c0868000801f003c21c80e8801f0cac30a8339044a1004135800f068a313c10440d1818e034406cc071068a04f2038c0c7015a0d0c1a4807101fa036409184011e9a35742dd41239a3a0a0207ec0c700e202b407e85bb021a000430a80e907b207f2086ccf9178e18945f740fd818e03460388345068e0d241a180ad021a14442fa800101fa340c21f809f01c20344312815681fb00045e186250c462fa2038c32b0052031c1a48343015a01c40db84fd01fa14442fa812305021094211843082470d2419580d881fb336406c4071834a03f40d2832b0052031c1a48343015a04e40a180d90a2601142008d5d00e20f8a07ec32b0052031c1a480ad0bf20364289804503fa39b42008e33084a293a06cc10d03d2185400082b70269031e0dd81b4815b133426184cb0062031c19080ac818f036426581bb015a0bc40a88217018d036626580ad099600c4086801b008e06ec1a48fc902b6042c07e8dd10406036409181af03520bbc2ce861108923d2410d8553071a0292091c10d008e080c096824d0e4610343e9812282b7056c10b8f171cf206a4131415b899606ec0a84031899600c2096c12d02b5057620482930029056e5448a8f03a2) (q (ReplayFast.packedGroup 6 0x5fc00240ef8ea60012032c065000903b6080800481cf07e40024045808a001206dc2810009034e0fe800481a3396c00240c99cd60012063c5130009031629680048183132c00240b3898a0012058c515000902ae27e8004813b10e400240918a6e0012045c5330009021e298800480df14bc002404f886a001201cc4c9000900be21e8004803b1eec00e8f57150100760cc819316a9003625f80058282192c006801d06c2001200ac5b9002616c2006c343001900160b98005005e0a8c00a402f815635e40174005809e0014077801d010e00e40bd8cf11cf90016055802f000a0074157806e810b1c9c0038dd2809f02ac0954039809e00e2040c1a301a1007e00f82ab10d9019e0c28089191501860638ad880bf016c0be85b080530c8c014405b8b72004c6824055861e058a028cb8d08fa32aa01dc35705c100860338020807305840b38148804716e40098d34804313f40518183097e0fea009c01300420d9c02a85af002615bc2b685690ad6089c01d8c8d199630cc01c8e270d4a1ab4358867500462d3421284270246329c66482591c06317a011cc8d044e008c0918ca704b2317c2c686388047089c211841b1992053462f82590e5a2b8c0448e53004632da01dc05f002601542b585af0ada15bc028803b025a2a6201dc03b00be004c02a80610ad616bc2b6856f00a2089c12c8bbb1756016c1b482c90d4a1ac4048808b05ae32ac0fe86168077004c2b7805f044e17ac01d86b30d5e0da45978427186900ee02f801300aa018421a85af0ad615b42b780510bd602142138081186a00ec20780b116210216009856f0b5e089c5a18b2f03a60da453386a504b234f459b8063011602145a8405f8026015403085af0ad615a42b6856f00a215641138c9118360b1c13a81f10d4a17ac3588c8f00be109c59d406181f6021c0a08437000a057a02fcc7f044e191c21e81fd03d2064431c8c4504b200dc1024051844e1094211806104b21cb404e841b084617ac6668c3515d22d3c044811300a232e402f80238916008a030c2271a36027403085eb18c1018605980c10b0e0534030820f09360b6c5a840c1999a2d3c30f8091199e0b6424d8b9681671acc35783690bd630d204ec5eb191d021629d853f1aee362406d40819952074c57440618b0e053470b8b1680ab16bc00980210ade15b42b48c6518e2015412c8ab503a6319c21185eb18e501562f58c730846109c0304047892a3eea009c0f701020d1c0408343087a14d42b58569008e16bc010856d0026021402a84010139021601085690ad614ec29f86110139004e238801303fa368439380fe8103011c010856d0ad215ac32985350182027202ac15102e2096417740478062011c07b843d00aa0d3c1aa83530c92021421a802102ea10f4136843d086a03840828081042e086405940c183fa042a059c0a10205021612c826d0103031414740558c9a03dc21a843d008e16bc010856f0ada15ac29d853f03fa11c41728611068602cc24f800108f211f404082c700aa20bc5be408181022e7c6e48a82808f03dc023864d068a011c21a80c0808f10d421e80210ade15b42b485af06aa08ac1a980e1010a011a058c3f904f226f2042c435087a096404289bd016217ac1368c63018b109c14640b187f202c4146826c816719341a289a08163109401d8b0703362c22040c49f01122e72030cc67187230641648b3880bf00ac7638e2680ab2f5c54a808917dd011e5e08a8701122ef2021c1a90f2a387201bc03703b6022463f4037959e066c560402d83a6326a010c56904c20154016802102262a42010c02d00aa008412b8569084600dc143828318b900de010842504ae108c149804305f216bc2d08037008e0324195832506920364437816b10e900de01b8435087a21ca01bc02f086e03d2016c0550086008412b82610ade089c02f802d15062a141b4871f00c100b602f856f005a2eac018c53501ed00b602a811300a2010c016805f044e0da401886a50d5a062435886e500aa010c0108257044e01845dd8535006d018629d853f0c7202442c582d7091e000202fc043004216bc02f80890bd6108c5f6405f80420154021825704c215bc1138a83150a0da435286b1029a108c5494057884632e202ac02100aa10942f58d2680ab10942b48b22808700842b6856917a617ac2118bd4806300ac7638418804300c42b68021179900c62b680310042098454440318b5e076c018856d004207e40a0864b00630084130856d158231fc2b4856d00423234010856f0ada306c29f85af0ad215b42b780210062089c01584190d4a1ac40628ef31676109c647403184ae09841138c3f1552303401584190d4a1ab469e8675188a095c61d82611552076c61e8057044e14d42f58c410162109c6218b310b12394c1ce818908ee124a010c2570ade15a42d782270042074c01680430062303c62483690d5a19d437285eb1896313429a8037084e06247298b328063010c2d7802103a615bc2b4822700be00c429a8ca9018a1acc35780608063008402a8043005a16bc0e9856f0ad2089c06986710d66031465180b30d5a1b9401b8189065600c404040d38086008401685af03a615bc2b4856b044e343c35780b3194a307c01b8ec503622da2059c3690bd6308202fc043004200b42d781d30ade089c213805f0d66) (ReplayFast.packedGroup 6 0x2945678193011a014c14e805b00a1014e00280d88023029464d400383c2014c002801b053a0044587810f015e03c4001868702b23782023c47f08f22e4a004c02f0152021c12c8023051e0364043805b0046011c01780a904b20984044800905ca078c0b4892500e62732023c02f0152021c009825904c2022468282f480870204043802f018a00c414e80590086010402380a702160002043c0f9006203aa042c02f015101fe0d3802880f7068c014405995322fec0ee8be68053027401480591ac600bc060806b0e4e001414e800102ca037a014c02900b600bc060800500f500a6060802f000a00a403dc4a301aa0a72014c07b0182013c08283c7071e03041b885770c2e00a42dd405180a2326a03dc0c101010016060800480f3082c4a94005809e0014017801b068a0382002c005005e0b9404e834500f2077c57c4079805e006c0674019813a0052007c09d0b7100160598005013a111c08d400580b2003c0178079064e0cac00c8df9064202cc43085a9088e00145d9400f80f20c84007401980f20c84059809b003201e405981a5023101e605981bd02de031c05584471b8a104203ac0ad151e2fa40ed8bde80db00bc172406580ca00f44178fcd1b49019e00680f680c309f403c886c808f138c5c040398082075a01bc0a900d637243968264804f00bc0608039004e00e4060802f015200d60188a98804f036403f807d10c1002e0058027006a04e40188cc303ba329a01ac035001604d201ac56d006e00d4058804f028a118c0b64035816200dc0058027008e38c401785b9006a06fc12e80e904fa0454436403781821184062856d014e013c0808147006e00343ca841f0e79011e7188afc804f002c013813915a62b1c017805b17fe036c23c82e4806b04c408b402780622b8a005c027014a0dec088800b018a013c20d845500cd002e0438075006a01840c4800a804f013c013841b00f603cc0378d23084a108c396808500da0134023407b804e02946444047985e2d2c65f8c5919822db40a6871f1d89009e0138abd008e2b84037c0b10836115a023c0470c4e2b4a026c0b10836119a023c047092201342308067828e0402026c047091203ba023c5a1008e1cb45578d2308c22a840368a710156117c22880b108562b842778a5f1d8a10a4352819d15bd009e026802701561144030c0b102f1009e02680270162106c2338462804f06142d08035005e0174396823918a210940278423168a05b46918cb3003630ac6ec86b30d721abc01586750e32009c13880e11619017606380ab088e05e2026c5a1021200c46464035809e040200bcb5f028e06240268039001a2dec0c68bc5005e005c17280a917ea0554113825504b62ed45d28d6f006a1acc3578e390e322bf41388a36809b2dec0c78bea808f1144077403f8c9a0d3c19b402d80d2375a00fc01f000e00b201bc0ab018a3512016c0ff0bd600b2019c06100ce32c40fd8c86804b00946508c7f03f62b3a016c0950286066c04f4025804a07440ee8ac0804b2b740e98c8a803f00dc643802d15b1001e018800703960d142ed40078242001a005c1270099001e019800b02da00bc003801f044e109421180d304e203f403780ab088e3e0417281e301ce2ec45f68be903f6053402e86b306761abc012803f0e322e82019c00701f1002e00381230c9a002c003807a8017001c00f80a1011e03741d2400781f60d94017864d0486007c6978007170604a407d85730c8603d40198d130f2a0c8c0054033815604f42248033041a09b2019cd23170634bc1218047003e18ec321857301ea04942ec8271012e1cb42ce803315ae32bc0ee8c98824b3b5400a859504e2025a023c5730c9a190c07a804681f72e0c1218174812f15f4012812901f606245d8818305ae025a07dc17502da0c8c30a800117de2e845ad85f305961c9204bca8d17de025c5d040898f2a34da03dc0d3006204bc2e885d300f60224090809a8113164c01880fb0112017207dc03101f60172069c0311daa17642ed8643025e034c30880c2824700c407c8121802a037632283e080df022c018806f1d9a170200fc02f003d011e0ef82e4803f16e402380310242026c20d808b00de007c09186430ba2174c06e80c2824719341a2801f8bb6072c00f4121808e00c45c1817506ca1914326404d884a125439f4047805e090c0458031009a20bc0908047059e0f82090c2430b720412026c0a9009a090c2dc803103723a1403580f881f706140fd80e681132fa40448bd08067170c01980fb05ca02b45f4847917bd02b6056818503ba2f7207bc0c701560fea04fc1d315a9025664b814301122b22040c0b10156024202cc0a10102027c04a804f00b203da081c0c705e6125c6e240fd96362c7c0f68b2081430204050809f0166031c2238103034611942cd80fc814302cc223810303460dc2040c0a1010102962c980148103031c059802f0156111c1f98ec30206020405240a1818e02cc01783f31bed01ce5c382d905b62e4202cc4470166031c02c80730141046e063801500b610b208cc4470205023600a805b073d006602280d30b3617d2005c00b030e0494046400580320012089c647000900860108004820b055c002408d811a0012081cddd000904060e4800481fb046400240fb8316001207bc1c7000903d60ca800481e7)))) (q (q (ReplayFast.packedGroup 5 0x6c04e8447009e05b40b281eb02361934658400d888e013c00d816d062a0d8404e8033069e0cc401682eb0025002e017804f003605b41b0800b053a00e4006844701a20274027816503d6001c08d8cac807300bc027888f0b9a21b41ab801b02da00e443d813706a2212201cc02f009e223c2e4834f1129002e151802f0c1e013c00d816d096a0d5c18a888f0016135c26e84df09c20fac06687010e0e1bfc66b86c90e6a39f401d80d7060e18cc08382bf0b4a0d0411a400b809e006c0b680390c1e12d41ab8315001617b439d4039805e0ad4027801b02da055430784b506ae0c5444785c70b8a17bc31987350d861bfc06b828b016a079415f858d047a3942005c04f003605b40aa860f07aa013c00d816d056a055430784b506ae0c5401c80d70d8e1b0c3828735016a002c0864039805e0784027801b02da055430784b5062a223c19f82bf057a00e405a87010dfe335c38487351cfa0c1c31981070b4a08d201cc04f003605b430784b5062a02dc0cf85f0803700bc2a08d13005e006c157886d10ae0d4c0178039069621ea01cc02f1092047c44a403382ca07ac08d8c688027004c022402d801a052a015c0ab1d8500a60608492804b003408c401d805e006a00bc09d000d004e055849501b500460178447001a062403e81eb02ca019c08d8ad080171634031809280070074009802f0016000c5c081890152005c0088255031202a411380eb084601ac41a8bfb17762eac60282851601005e0c48013005e002c0018017007a0cec0754017802e2e02009c02f00062e04009801d031202a41308016803b000c01480d88027000c03d80d9000600bc03d80a904c2004c12f803d06763f34016800b06ce2f2c5ed8be717762cac5d58fd500be0ac41df4017979606345b1400b805e002a008c07f04b602a2005c08100063b3c0208b810182117c06281f308c2044c01c804f00ce05b46e982e50086005c0a98345017d000e00180c10022000c06080d900162fec05281328017000c00580c50b4208b4012401188c20364005c0e51701000e5c080110066002c00e8ad91962000c65881dd193601bc09f400395b2077464d802f084a166c027805d169205b4691872d074a108c6168c57197200ac2c1828900050076005801117020074038818503b6328200ec033009e01740378d230e5a0134024801d030a2a9c575807714e900766628c3100ee2dba005c0110066007402581eb00662b6465881dd19363bc400585e900ad00460178011072201441b882e503c6011a028c011005e01640468051008f011c02d8cbc80b300440178b8108f60234028c053053900460178b810022) (q (ReplayFast.packedGroup 4 0x5e019809d009e071400c8017000a0114008c0111601005e0078017136500ce0278033068a0d4c0078a2a80670d140078033144500460b6803f03d600c457c80471519002e008800a805f00bc032404d805e02e2025c02f011101260178066806f00bc01b4047805e0f7a010c02f01620082022c02f019d010e0178fcc807f01f4005403d854a002a01dc02f053900e6017882e80673dfc0054027805e028a00fc0bb0015006e05e800a803300bc07040178562002a007c2b900150036003803117d5002e017804f111e002c00b81cb112a13dc2e4800502da006443d85fd061e0034007809880330d0c0054017805e002c00b83491129005e05880ed005e013c44784f7001600140b6816500aa110a005c02f00162222006c09d03d5002e017800d004e002c1518881078621da006c00d001f02740b2400d805e013c00d816d001a224425a8be9003200bc027801b02da003444884b50a8e14ec2a280330b26163c00b8039001e00bc0e7804f0aca097400f872300c100e6027801b02da12d418a8bc0802f02c40558091009e005a019c09d02ca00bc027801b02da003444884b519620c546348361006600fc01c802f05d60c6c6f880e2807300bc027801b02da003444884b506c22fa40618d970bde2faa019c02f00162202006c361001a) (ReplayFast.packedGroup 3 0x12d401f804f010a0714023800d04be000c0e28007002209f4004400380060032005c09d0015002600d801f1379000e00a859500b6000c54c804d032e0bc2002c09d000a007406c8005003a07340f5803f001a0294027801308ee008c00b8dd500520022011c00300962a6200bc0311519004e005806c800b005c002809d03d6003400a8595004600f41478900801b05945fd816500622fa2002c00d01b20014060809d02ca00cc045864d008a02740608447005a004c24a8103005601d2022c0a500b6032a019c0c917f6139c08d400d813a014c01d81df01b20594060804f17d22fcc011800d0bd62fb200cc0351519))) (q (ReplayFast.packedGroup 2 0x124025808500060c7c01b82ef031202140348259004e0104043400583ee001403c40098312027404280031be2008418f873d0086010401c8025006e021c02d825905e1000e00480070006344c0414009813a00fc0f58007031200bc00c4007800a003c4a44003813a002c01d84b5007e00640c4800b0076) (q (ReplayFast.packedGroup 1 0x4007811c8013000c66e8007800a001a001c00301b100160298003813a00140f5803f00062a32002c03f006a000e04e81890012012400281890012) (ReplayFast.packedGroup 0 0x40038ea30005000600280090c2a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20679 : (runProg 6 (evenMask 217) (s20679,get4 s20679 0) p20679).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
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
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h56 h60 h63 h64 h80 h88 h94 h103 h104 h106 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s20679 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4467 u63 63) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z930,Z5645,Z930,Z930⟩,⟨Z1949,(R (R (R Z7482 u16 16) u64 64) u80 80),Z1949,Z1949⟩,(R Z2971 u42 42)⟩,⟨⟨Z162,(R (R Z4848 u63 63) u127 127),Z162,Z162⟩,⟨(R u24 Z1149 24),(R Z6778 u64 64),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2210,Z7748,Z2210,Z2210⟩,Z3382⟩,⟨⟨(R u103 Z336 103),(R (R Z5114 u63 63) u127 127),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1419,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1419,Z1419⟩,(R u109 Z2359 109),Z3718⟩,⟨⟨Z561,Z5385,Z561,Z561⟩,⟨(R Z1736 u42 42),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u49 Z2578 49),Z4070⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4619 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z985,Z5723,Z985,Z985⟩,⟨(R u104 (R u103 Z2008 103) 104),Z7535,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,(R u60 Z3060 60)⟩,⟨⟨Z188,Z4939,Z188,Z188⟩,⟨(R u24 Z1209 24),Z6801,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2238,(R Z7786 u64 64),Z2238,Z2238⟩,Z3463⟩,⟨⟨(R u1 Z408 1),(R (R Z5192 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1445,(R (R Z7076 u16 16) u80 80),Z1445,Z1445⟩,(R (R Z2456 u40 40) u64 64),Z3774⟩,⟨⟨(R Z590 u16 16),Z5441,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1800,(R (R Z7404 u16 16) u80 80),Z1800,Z1800⟩,Z2628,Z4134⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4753,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1003,(R (R Z5862 u63 63) u127 127),Z1003,Z1003⟩,⟨(R u104 Z2069 104),Z7593,(R u104 Z2069 104),(R u104 Z2069 104)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z267,Z5010,Z267,Z267⟩,⟨Z1307,(R Z6847 u64 64),Z1307,Z1307⟩,⟨(R u106 Z2270 106),Z7834,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3566⟩,⟨⟨Z499,Z5259,Z499,Z499⟩,⟨(R (R u29 Z1483 29) u30 30),Z7143,(R (R u29 Z1483 29) u30 30),(R (R u29 Z1483 29) u30 30)⟩,(R u113 Z2509 113),Z3873⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5498 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1843 u40 40),(R (R Z7437 u16 16) u80 80),(R Z1843 u40 40),(R Z1843 u40 40)⟩,(R u113 Z2713 113),Z4296⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4798 u63 63) u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1035,Z6744,Z1035,Z1035⟩,⟨(R u106 Z2177 106),(R Z7629 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3327⟩,⟨⟨Z297,(R (R Z5072 u63 63) u127 127),Z297,Z297⟩,⟨Z1383,Z6875,Z1383,Z1383⟩,(R u45 Z2310 45),Z3635⟩,⟨⟨Z539,Z5322,Z539,Z539⟩,⟨Z1606,(R (R Z7200 u16 16) u80 80),Z1606,Z1606⟩,(R u49 Z2529 49),Z4002⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5572,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u104 Z1861 104),(R (R Z7456 u16 16) u80 80),(R u104 Z1861 104),(R u104 Z1861 104)⟩,(R u56 Z2791 56),(R (R Z4367 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4531,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z934,(R (R Z5662 u63 63) u127 127),Z934,Z934⟩,⟨Z1957,(R (R (R Z7487 u16 16) u64 64) u80 80),Z1957,Z1957⟩,(R Z2994 u124 124)⟩,⟨⟨Z166,(R (R Z4858 u63 63) u127 127),Z166,Z166⟩,⟨Z1167,(R (R Z6783 u16 16) u80 80),Z1167,Z1167⟩,⟨Z2217,Z7754,Z2217,Z2217⟩,Z3413⟩,⟨⟨(R u103 Z346 103),Z5136,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1425,Z6985,Z1425,Z1425⟩,(R u109 Z2364 109),Z3733⟩,⟨⟨Z565,Z5410,Z565,Z565⟩,⟨(R u106 Z1753 106),(R Z7352 u64 64),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u49 Z2589 49),Z4078⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4692 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z990 24),(R (R Z5746 u63 63) u127 127),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u103 Z2015 103),Z7546,(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u60 Z3067 60)⟩,⟨⟨Z192,Z4955,Z192,Z192⟩,⟨(R u24 Z1213 24),Z6808,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2242,(R Z7793 u64 64),Z2242,Z2242⟩,Z3491⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z5203,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨Z1453,(R (R Z7080 u16 16) u80 80),Z1453,Z1453⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3828⟩,⟨⟨Z600,(R (R Z5453 u63 63) u127 127),Z600,Z600⟩,⟨Z1820,(R (R Z7409 u16 16) u80 80),Z1820,Z1820⟩,(R u60 (R u56 Z2646 56) 60),(R (R Z4187 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4767 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1007 24),(R (R Z6315 u16 16) u80 80),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z7600,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,Z3306⟩,⟨⟨Z276,Z5023,Z276,Z276⟩,⟨Z1323,Z6852,Z1323,Z1323⟩,⟨(R u106 Z2279 106),(R Z7845 u64 64),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3579⟩,⟨⟨(R u106 Z504 106),(R (R Z5267 u63 63) u127 127),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u94 (R u93 Z1530 93) 94),(R Z7157 u64 64),(R u94 (R u93 Z1530 93) 94),(R u94 (R u93 Z1530 93) 94)⟩,(R u113 Z2513 113),Z3877⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5519,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1847,(R (R Z7442 u16 16) u80 80),Z1847,Z1847⟩,(R u56 Z2748 56),Z4313⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4802,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1040 u88 88),(R (R Z6749 u16 16) u80 80),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u106 Z2182 106),Z7712,(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3335⟩,⟨⟨Z308,(R (R Z5087 u63 63) u127 127),Z308,Z308⟩,⟨Z1395,(R Z6880 u64 64),Z1395,Z1395⟩,(R u109 Z2318 109),Z3642⟩,⟨⟨Z544,Z5341,Z544,Z544⟩,⟨Z1659,Z7260,Z1659,Z1659⟩,(R u113 Z2549 113),Z4032⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5587,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1868,(R (R Z7468 u16 16) u80 80),Z1868,Z1868⟩,(R u56 Z2841 56),Z4378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4550 u63 63) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z959,(R (R Z5697 u63 63) u127 127),Z959,Z959⟩,⟨(R u104 Z1966 104),Z7494,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z176,(R (R Z4893 u63 63) u127 127),Z176,Z176⟩,⟨(R (R (R Z1198 u85 85) u88 88) u95 95),(R (R Z6788 u16 16) u80 80),(R (R (R Z1198 u85 85) u88 88) u95 95),(R (R (R Z1198 u85 85) u88 88) u95 95)⟩,⟨Z2224,(R Z7767 u64 64),Z2224,Z2224⟩,Z3451⟩,⟨⟨(R u24 Z356 24),Z5146,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1430,(R Z7033 u64 64),Z1430,Z1430⟩,(R u45 Z2395 45),Z3758⟩,⟨⟨Z573,Z5420,Z573,Z573⟩,⟨Z1765,Z7381,Z1765,Z1765⟩,(R u113 Z2603 113),Z4099⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4730 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z994 24),(R (R Z5782 u63 63) u127 127),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u103 Z2029 103),(R Z7556 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u65 Z221 65),Z4968,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u56 (R u24 Z1217 24) 56),Z6815,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u60 Z2250 60),(R Z7822 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3498⟩,⟨⟨Z471,Z5213,Z471,Z471⟩,⟨(R Z1462 u124 124),Z7097,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u104 Z2472 104),Z3847⟩,⟨⟨Z607,Z5462,Z607,Z607⟩,⟨Z1827,(R (R Z7416 u16 16) u80 80),Z1827,Z1827⟩,(R (R Z2675 u120 120) u124 124),Z4220⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4774,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1018,Z6726,Z1018,Z1018⟩,⟨(R u106 Z2164 106),Z7613,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z286,Z5045,Z286,Z286⟩,⟨Z1348,Z6863,Z1348,Z1348⟩,⟨(R u45 Z2297 45),(R Z7852 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3614⟩,⟨⟨Z518,Z5298,Z518,Z518⟩,⟨(R u94 (R u93 Z1534 93) 94),(R Z7172 u64 64),(R u94 (R u93 Z1534 93) 94),(R u94 (R u93 Z1534 93) 94)⟩,(R u113 Z2517 113),Z3954⟩,⟨⟨(R Z747 u16 16),Z5533,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u104 Z1851 104),(R (R Z7447 u16 16) u80 80),(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z2769,Z4325⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4815,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1095,Z6759,Z1095,Z1095⟩,⟨(R u106 Z2186 106),(R Z7726 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3352⟩,⟨⟨(R Z323 u39 39),Z5091,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R (R Z1408 u89 89) u95 95),(R (R Z6932 u16 16) u80 80),(R (R Z1408 u89 89) u95 95),(R (R Z1408 u89 89) u95 95)⟩,(R u45 Z2331 45),Z3651⟩,⟨⟨Z548,Z5358,Z548,Z548⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7292 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2553 113),(R (R Z4047 u63 63) u127 127)⟩,⟨⟨Z905,Z5606,Z905,Z905⟩,⟨(R u109 Z1906 109),(R (R Z7472 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R u56 (R Z2861 u40 40) 56) u64 64),Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4588 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z968,Z5708,Z968,Z968⟩,⟨Z1975,(R Z7521 u64 64),Z1975,Z1975⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z184,(R (R Z4920 u63 63) u127 127),Z184,Z184⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2234,Z7780,Z2234,Z2234⟩,Z3456⟩,⟨⟨(R u104 Z383 104),(R (R Z5164 u63 63) u127 127),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1440,(R (R Z7069 u16 16) u80 80),Z1440,Z1440⟩,(R u109 (R u103 Z2419 103) 109),Z3762⟩,⟨⟨Z580,Z5426,Z580,Z580⟩,⟨(R Z1788 u39 39),(R (R Z7398 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2614 113),(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4735,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z999,(R (R Z5810 u63 63) u127 127),Z999,Z999⟩,⟨(R u104 (R u103 Z2061 103) 104),(R Z7587 u64 64),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z247,Z4980,Z247,Z247⟩,⟨(R u56 (R u24 Z1221 24) 56),Z6841,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2260,(R Z7829 u64 64),Z2260,Z2260⟩,Z3505⟩,⟨⟨(R u106 Z489 106),(R (R Z5234 u63 63) u127 127),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u29 Z1473 29),(R Z7127 u64 64),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2505 49),Z3861⟩,⟨⟨(R Z614 u80 80),(R (R Z5472 u63 63) u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1834,(R (R Z7421 u16 16) u80 80),Z1834,Z1834⟩,(R (R Z2679 u120 120) u124 124),(R (R Z4252 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4784,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1025,Z6734,Z1025,Z1025⟩,⟨(R u106 Z2171 106),Z7618,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3318⟩,⟨⟨Z291,Z5058,Z291,Z291⟩,⟨Z1368,(R Z6868 u64 64),Z1368,Z1368⟩,(R u45 Z2304 45),Z3619⟩,⟨⟨Z528,(R (R Z5312 u63 63) u127 127),Z528,Z528⟩,⟨(R u29 Z1555 29),(R (R Z7192 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2522,Z3990⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u95 95),(R (R Z5541 u63 63) u127 127),(R (R (R Z773 u77 77) u80 80) u95 95),(R (R (R Z773 u77 77) u80 80) u95 95)⟩,⟨(R u104 Z1856 104),(R (R Z7451 u16 16) u80 80),(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R Z2783 u120 120),Z4352⟩⟩,⟨⟨⟨Z141,Z4829,Z141,Z141⟩,⟨Z1114,Z6766,Z1114,Z1114⟩,⟨Z2197,Z7735,Z2197,Z2197⟩,Z3372⟩,⟨⟨Z331,(R (R Z5101 u63 63) u127 127),Z331,Z331⟩,⟨Z1413,(R (R Z6939 u16 16) u80 80),Z1413,Z1413⟩,(R u45 Z2338 45),Z3675⟩,⟨⟨Z556,(R (R Z5372 u63 63) u127 127),Z556,Z556⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7301 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2557 113),Z4062⟩,⟨⟨Z920,Z5623,Z920,Z920⟩,⟨Z1943,(R (R Z7477 u16 16) u80 80),Z1943,Z1943⟩,Z2946,Z4452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4470,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z931,(R (R Z5646 u63 63) u127 127),Z931,Z931⟩,⟨(R u104 Z1951 104),(R (R Z7484 u16 16) u80 80),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u106 Z2978 106)⟩,⟨⟨Z163,Z4849,Z163,Z163⟩,⟨(R u24 Z1154 24),(R (R Z6779 u16 16) u80 80),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2212,Z7749,Z2212,Z2212⟩,Z3384⟩,⟨⟨(R u103 Z341 103),Z5122,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u60 Z1420 60),Z6948,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u109 (R u106 Z2360 106) 109),Z3719⟩,⟨⟨Z562,(R (R Z5389 u63 63) u127 127),Z562,Z562⟩,⟨(R Z1737 u42 42),Z7323,(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R u49 Z2579 49),Z4071⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4620 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z986,(R (R Z5724 u63 63) u127 127),Z986,Z986⟩,⟨(R u104 (R u103 Z2009 103) 104),Z7536,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,(R u60 Z3061 60)⟩,⟨⟨Z189,Z4941,Z189,Z189⟩,⟨(R u56 (R u24 Z1210 24) 56),Z6802,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2239,Z7787,Z2239,Z2239⟩,Z3467⟩,⟨⟨(R u65 Z434 65),Z5193,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1447,(R (R Z7077 u16 16) u80 80),Z1447,Z1447⟩,(R (R Z2457 u16 16) u40 40),Z3801⟩,⟨⟨Z593,(R (R Z5442 u63 63) u127 127),Z593,Z593⟩,⟨(R u103 Z1809 103),(R (R Z7405 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u60 (R u56 Z2633 56) 60),Z4138⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4755,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1004,(R (R Z5868 u63 63) u127 127),Z1004,Z1004⟩,⟨(R u104 Z2074 104),Z7595,(R u104 Z2074 104),(R u104 Z2074 104)⟩,Z3195⟩,⟨⟨Z268,(R (R Z5011 u63 63) u127 127),Z268,Z268⟩,⟨Z1311,Z6849,Z1311,Z1311⟩,⟨(R u106 Z2272 106),(R Z7836 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3572⟩,⟨⟨(R u106 Z500 106),Z5262,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u94 (R u93 Z1527 93) 94),(R Z7144 u64 64),(R u94 (R u93 Z1527 93) 94),(R u94 (R u93 Z1527 93) 94)⟩,(R u113 Z2510 113),Z3874⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5501,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1844 u40 40),(R (R Z7438 u16 16) u80 80),(R Z1844 u40 40),(R Z1844 u40 40)⟩,Z2734,Z4306⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4799,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1036 u88 88),Z6745,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u106 Z2178 106),Z7693,(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3328⟩,⟨⟨Z298,Z5073,Z298,Z298⟩,⟨Z1384,(R Z6877 u64 64),Z1384,Z1384⟩,(R u45 Z2312 45),Z3637⟩,⟨⟨Z541,Z5325,Z541,Z541⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,(R u49 Z2530 49),Z4005⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5576 u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u104 Z1862 104),(R (R Z7458 u16 16) u80 80),(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R u103 Z2829 103),(R (R Z4368 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4545,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,(R (R Z5671 u63 63) u127 127),Z936,Z936⟩,⟨(R u104 Z1961 104),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z2999⟩,⟨⟨Z167,Z4866,Z167,Z167⟩,⟨Z1193,(R (R Z6784 u16 16) u80 80),Z1193,Z1193⟩,⟨Z2220,(R Z7758 u64 64),Z2220,Z2220⟩,Z3417⟩,⟨⟨Z347,(R (R Z5137 u63 63) u127 127),Z347,Z347⟩,⟨(R u60 Z1426 60),Z6987,(R u60 Z1426 60),(R u60 Z1426 60)⟩,Z2382,Z3735⟩,⟨⟨Z567,(R (R Z5411 u63 63) u127 127),Z567,Z567⟩,⟨(R u106 Z1755 106),Z7364,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u49 Z2590 49),Z4083⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4702,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z991,(R (R Z5752 u63 63) u127 127),Z991,Z991⟩,⟨(R u103 Z2016 103),Z7547,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u60 Z3068 60)⟩,⟨⟨Z193,Z4957,Z193,Z193⟩,⟨(R u56 (R u24 Z1214 24) 56),Z6809,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2247,(R Z7796 u64 64),Z2247,Z2247⟩,Z3493⟩,⟨⟨Z459,(R (R Z5207 u63 63) u127 127),Z459,Z459⟩,⟨Z1456,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1456,Z1456⟩,(R (R (R Z2461 u16 16) u40 40) u64 64),Z3829⟩,⟨⟨Z601,Z5454,Z601,Z601⟩,⟨Z1821,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1821,Z1821⟩,(R u60 Z2648 60),(R (R Z4188 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4768,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1008 24),(R (R Z6323 u16 16) u80 80),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z7601,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨Z277,Z5027,Z277,Z277⟩,⟨Z1327,Z6853,Z1327,Z1327⟩,⟨(R u106 Z2281 106),(R Z7847 u64 64),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3589⟩,⟨⟨(R u106 Z505 106),(R (R Z5276 u63 63) u127 127),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u94 (R u93 Z1531 93) 94),Z7158,(R u94 (R u93 Z1531 93) 94),(R u94 (R u93 Z1531 93) 94)⟩,(R u113 Z2514 113),Z3878⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z5520 u63 63) u127 127),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1848,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1848,Z1848⟩,(R u56 Z2749 56),Z4314⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4803,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1041 u88 88),Z6750,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u106 Z2183 106),Z7713,(R u106 Z2183 106),(R u106 Z2183 106)⟩,Z3337⟩,⟨⟨Z314,Z5088,Z314,Z314⟩,⟨Z1396,(R Z6882 u64 64),Z1396,Z1396⟩,(R u109 Z2319 109),Z3644⟩,⟨⟨Z545,Z5347,Z545,Z545⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7277 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2550 113),Z4042⟩,⟨⟨Z883,(R (R Z5597 u63 63) u127 127),Z883,Z883⟩,⟨(R u45 Z1879 45),(R (R Z7469 u16 16) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u56 (R u24 Z2844 24) 56),Z4402⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4551 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z960,Z5700,Z960,Z960⟩,⟨Z1967,Z7496,Z1967,Z1967⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z178,(R (R Z4897 u63 63) u127 127),Z178,Z178⟩,⟨(R (R Z1199 u88 88) u95 95),(R (R Z6789 u16 16) u80 80),(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,⟨Z2225,Z7776,Z2225,Z2225⟩,Z3452⟩,⟨⟨(R u24 Z359 24),(R (R Z5147 u63 63) u127 127),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u60 Z1431 60),Z7058,(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u109 Z2409 109),Z3759⟩,⟨⟨Z574,Z5421,Z574,Z574⟩,⟨Z1773,(R Z7382 u64 64),Z1773,Z1773⟩,(R u113 Z2604 113),Z4100⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4731 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z995 24),(R (R Z5788 u63 63) u127 127),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u104 (R u103 Z2057 103) 104),(R Z7560 u64 64),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u65 Z227 65),Z4977,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1218 24),(R Z6817 u64 64),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2251,Z7823,Z2251,Z2251⟩,Z3500⟩,⟨⟨Z476,Z5220,Z476,Z476⟩,⟨(R Z1463 u124 124),Z7098,(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u104 Z2475 104),Z3854⟩,⟨⟨Z611,(R (R Z5463 u63 63) u127 127),Z611,Z611⟩,⟨Z1828,(R (R Z7417 u16 16) u80 80),Z1828,Z1828⟩,(R (R Z2676 u120 120) u124 124),Z4246⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4775,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1019,Z6731,Z1019,Z1019⟩,⟨(R u106 Z2165 106),Z7614,(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨Z287,(R (R Z5046 u63 63) u127 127),Z287,Z287⟩,⟨Z1353,Z6864,Z1353,Z1353⟩,(R u45 Z2298 45),Z3615⟩,⟨⟨Z519,(R (R Z5302 u63 63) u127 127),Z519,Z519⟩,⟨(R u94 (R u93 Z1535 93) 94),(R (R Z7173 u16 16) u80 80),(R u94 (R u93 Z1535 93) 94),(R u94 (R u93 Z1535 93) 94)⟩,(R u113 Z2518 113),Z3974⟩,⟨⟨(R Z748 u16 16),Z5536,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1852,(R (R Z7448 u16 16) u80 80),Z1852,Z1852⟩,Z2778,Z4326⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4817,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1107 24),Z6760,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u106 Z2187 106),(R Z7729 u64 64),(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3353⟩,⟨⟨Z328,Z5093,Z328,Z328⟩,⟨(R (R Z1409 u89 89) u95 95),(R (R Z6935 u16 16) u80 80),(R (R Z1409 u89 89) u95 95),(R (R Z1409 u89 89) u95 95)⟩,(R u45 Z2332 45),Z3653⟩,⟨⟨Z550,(R (R Z5362 u63 63) u127 127),Z550,Z550⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7297 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2554 113),(R (R Z4048 u63 63) u127 127)⟩,⟨⟨Z906,(R (R Z5607 u63 63) u127 127),Z906,Z906⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u49 Z2895 49),Z4426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4600,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z979,Z5715,Z979,Z979⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z7530 u64 64),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,(R u60 Z3054 60)⟩,⟨⟨Z185,Z4927,Z185,Z185⟩,⟨(R u24 Z1206 24),Z6793,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2235,(R Z7781 u64 64),Z2235,Z2235⟩,Z3458⟩,⟨⟨(R u104 Z386 104),Z5178,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1441,(R (R Z7072 u16 16) u80 80),Z1441,Z1441⟩,(R u109 Z2421 109),Z3763⟩,⟨⟨Z581,Z5429,Z581,Z581⟩,⟨Z1789,(R (R Z7400 u16 16) u80 80),Z1789,Z1789⟩,(R u113 Z2615 113),(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4750 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1000 24),(R (R Z5816 u63 63) u127 127),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u104 (R u103 Z2063 103) 104),Z7588,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,Z3158⟩,⟨⟨Z261,(R (R Z4990 u63 63) u127 127),Z261,Z261⟩,⟨(R u24 Z1222 24),Z6842,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u60 Z2261 60),(R Z7831 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3506⟩,⟨⟨(R u106 Z492 106),(R (R Z5246 u63 63) u127 127),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1475 29),(R Z7136 u64 64),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2506 113),Z3864⟩,⟨⟨Z615,Z5476,Z615,Z615⟩,⟨Z1838,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1838,Z1838⟩,(R (R Z2680 u120 120) u124 124),Z4254⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4788,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1029,Z6739,Z1029,Z1029⟩,⟨(R u106 Z2174 106),(R Z7622 u64 64),(R u106 Z2174 106),(R u106 Z2174 106)⟩,Z3321⟩,⟨⟨Z294,Z5062,Z294,Z294⟩,⟨Z1369,Z6869,Z1369,Z1369⟩,(R u45 Z2305 45),Z3620⟩,⟨⟨Z529,Z5313,Z529,Z529⟩,⟨(R u29 Z1556 29),(R (R Z7195 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2525 49),Z3994⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u95 95),(R (R Z5550 u63 63) u127 127),(R (R (R Z774 u77 77) u80 80) u95 95),(R (R (R Z774 u77 77) u80 80) u95 95)⟩,⟨(R u104 Z1857 104),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R Z2784 u120 120),Z4361⟩⟩,⟨⟨⟨Z158,(R (R Z4837 u63 63) u127 127),Z158,Z158⟩,⟨Z1140,Z6770,Z1140,Z1140⟩,⟨Z2198,Z7736,Z2198,Z2198⟩,Z3373⟩,⟨⟨Z332,Z5102,Z332,Z332⟩,⟨Z1414,(R (R Z6940 u16 16) u80 80),Z1414,Z1414⟩,(R u45 Z2339 45),Z3677⟩,⟨⟨Z557,Z5376,Z557,Z557⟩,⟨Z1712,(R (R Z7302 u16 16) u80 80),Z1712,Z1712⟩,(R u113 Z2558 113),Z4063⟩,⟨⟨Z921,(R (R Z5624 u63 63) u127 127),Z921,Z921⟩,⟨(R Z1945 u40 40),(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u60 Z2950 60),Z4462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4510 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z932,(R (R Z5652 u63 63) u127 127),Z932,Z932⟩,⟨(R u104 Z1954 104),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u106 Z2989 106)⟩,⟨⟨Z164,Z4850,Z164,Z164⟩,⟨(R u24 Z1155 24),(R (R Z6780 u16 16) u80 80),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2213,Z7750,Z2213,Z2213⟩,Z3385⟩,⟨⟨(R u103 Z342 103),(R (R Z5126 u63 63) u127 127),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u60 Z1422 60),Z6952,(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u109 (R u106 Z2361 106) 109),Z3722⟩,⟨⟨Z563,Z5403,Z563,Z563⟩,⟨(R u106 Z1749 106),Z7325,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u49 Z2587 49),Z4072⟩⟩,⟨⟨⟨Z35,(R (R Z4690 u63 63) u127 127),Z35,Z35⟩,⟨Z988,Z5741,Z988,Z988⟩,⟨(R u104 (R u103 Z2010 103) 104),Z7537,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,(R u60 Z3062 60)⟩,⟨⟨Z190,(R (R Z4951 u63 63) u127 127),Z190,Z190⟩,⟨(R u56 (R u24 Z1211 24) 56),Z6803,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z2240,Z7788,Z2240,Z2240⟩,Z3488⟩,⟨⟨(R u65 Z441 65),Z5197,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1450,(R (R Z7078 u16 16) u80 80),Z1450,Z1450⟩,(R (R Z2458 u16 16) u64 64),Z3803⟩,⟨⟨Z594,Z5443,Z594,Z594⟩,⟨Z1815,(R (R Z7406 u16 16) u80 80),Z1815,Z1815⟩,(R u60 (R u56 Z2639 56) 60),Z4146⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4757,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1005,(R (R Z6307 u16 16) u80 80),Z1005,Z1005⟩,⟨(R (R u104 Z2082 104) u120 120),(R Z7596 u64 64),(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,(R u94 Z3199 94)⟩,⟨⟨Z270,Z5015,Z270,Z270⟩,⟨Z1321,Z6850,Z1321,Z1321⟩,⟨Z2275,(R Z7841 u64 64),Z2275,Z2275⟩,Z3575⟩,⟨⟨(R u106 Z501 106),Z5263,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u94 (R u93 Z1528 93) 94),Z7153,(R u94 (R u93 Z1528 93) 94),(R u94 (R u93 Z1528 93) 94)⟩,(R u113 Z2511 113),Z3875⟩,⟨⟨Z671,(R (R Z5502 u63 63) u127 127),Z671,Z671⟩,⟨(R u104 Z1845 104),(R (R Z7439 u16 16) u80 80),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u56 Z2737 56),(R (R Z4310 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4800,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1037 u88 88),Z6746,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u106 Z2179 106),(R Z7696 u64 64),(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3331⟩,⟨⟨Z299,Z5077,Z299,Z299⟩,⟨Z1385,Z6878,Z1385,Z1385⟩,(R u109 Z2313 109),Z3639⟩,⟨⟨Z542,(R (R Z5326 u63 63) u127 127),Z542,Z542⟩,⟨(R u94 Z1645 94),(R Z7247 u64 64),(R u94 Z1645 94),(R u94 Z1645 94)⟩,(R u49 Z2531 49),Z4006⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5580 u63 63) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u104 Z1863 104),(R (R Z7459 u16 16) u80 80),(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u103 Z2832 103),Z4370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4546,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z957,(R (R Z5679 u63 63) u127 127),Z957,Z957⟩,⟨(R u104 Z1962 104),Z7491,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u60 Z3007 60)⟩,⟨⟨Z172,(R (R Z4867 u63 63) u127 127),Z172,Z172⟩,⟨(R (R (R Z1195 u85 85) u88 88) u95 95),(R (R Z6786 u16 16) u80 80),(R (R (R Z1195 u85 85) u88 88) u95 95),(R (R (R Z1195 u85 85) u88 88) u95 95)⟩,⟨Z2221,(R Z7762 u64 64),Z2221,Z2221⟩,Z3433⟩,⟨⟨Z353,Z5138,Z353,Z353⟩,⟨Z1427,Z7017,Z1427,Z1427⟩,(R u45 Z2383 45),Z3741⟩,⟨⟨Z568,(R (R Z5417 u63 63) u127 127),Z568,Z568⟩,⟨(R u106 Z1756 106),(R Z7369 u64 64),(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u49 Z2591 49),Z4087⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4707 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z992,(R (R Z5760 u63 63) u127 127),Z992,Z992⟩,⟨(R u103 Z2021 103),(R Z7551 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u60 Z3072 60)⟩,⟨⟨Z194,Z4964,Z194,Z194⟩,⟨(R u24 Z1215 24),Z6811,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u60 Z2248 60),Z7818,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3495⟩,⟨⟨Z460,Z5208,Z460,Z460⟩,⟨Z1460,Z7086,Z1460,Z1460⟩,(R u104 Z2466 104),Z3830⟩,⟨⟨Z605,Z5455,Z605,Z605⟩,⟨Z1822,(R (R Z7413 u16 16) u80 80),Z1822,Z1822⟩,Z2664,Z4190⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4769,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1009,(R (R Z6327 u16 16) u80 80),Z1009,Z1009⟩,⟨(R u109 Z2122 109),(R Z7604 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨Z284,(R (R Z5028 u63 63) u127 127),Z284,Z284⟩,⟨(R Z1330 u30 30),Z6854,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u106 Z2283 106),(R Z7850 u64 64),(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3591⟩,⟨⟨Z506,Z5283,Z506,Z506⟩,⟨(R u94 (R u93 Z1532 93) 94),(R Z7166 u64 64),(R u94 (R u93 Z1532 93) 94),(R u94 (R u93 Z1532 93) 94)⟩,(R u113 Z2515 113),Z3879⟩,⟨⟨Z724,(R (R Z5531 u63 63) u127 127),Z724,Z724⟩,⟨(R u104 Z1849 104),(R (R Z7444 u16 16) u80 80),(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R u56 Z2750 56),Z4317⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4812 u63 63) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1044 29),Z6751,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u106 Z2184 106),Z7716,(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z3339⟩,⟨⟨Z317,Z5089,Z317,Z317⟩,⟨Z1406,(R Z6883 u64 64),Z1406,Z1406⟩,(R u109 Z2322 109),Z3645⟩,⟨⟨Z546,(R (R Z5351 u63 63) u127 127),Z546,Z546⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7278,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2551 113),(R (R Z4045 u63 63) u127 127)⟩,⟨⟨Z894,Z5599,Z894,Z894⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z7470 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u56 (R u24 Z2847 24) 56),Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4552 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z962,(R (R Z5701 u63 63) u127 127),Z962,Z962⟩,⟨Z1968,(R Z7500 u64 64),Z1968,Z1968⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z181,(R (R Z4903 u63 63) u127 127),Z181,Z181⟩,⟨(R u24 Z1203 24),(R (R Z6790 u16 16) u80 80),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2230,Z7777,Z2230,Z2230⟩,Z3454⟩,⟨⟨(R u24 Z365 24),(R (R Z5156 u63 63) u127 127),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u60 Z1432 60),Z7059,(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u109 (R u103 Z2410 103) 109),Z3760⟩,⟨⟨Z575,Z5422,Z575,Z575⟩,⟨(R Z1786 u39 39),Z7386,(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u113 Z2605 113),Z4104⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4732 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z996 24),(R (R Z5806 u63 63) u127 127),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u104 (R u103 Z2058 103) 104),(R Z7563 u64 64),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u65 Z233 65),(R (R Z4978 u63 63) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z6838 u64 64),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u60 Z2252 60),Z7824,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3501⟩,⟨⟨(R Z483 u42 42),(R (R Z5221 u63 63) u127 127),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1464 u124 124),Z7100,(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u104 Z2478 104),Z3858⟩,⟨⟨(R Z612 u80 80),Z5464,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1832,(R (R Z7418 u16 16) u80 80),Z1832,Z1832⟩,(R Z2677 u120 120),(R (R Z4250 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4782,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1023,Z6732,Z1023,Z1023⟩,⟨(R u106 Z2166 106),Z7616,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z288,(R (R Z5050 u63 63) u127 127),Z288,Z288⟩,⟨(R Z1357 u89 89),Z6865,(R Z1357 u89 89),(R Z1357 u89 89)⟩,(R u45 Z2302 45),Z3616⟩,⟨⟨Z522,Z5305,Z522,Z522⟩,⟨(R u94 (R u93 Z1536 93) 94),(R Z7187 u64 64),(R u94 (R u93 Z1536 93) 94),(R u94 (R u93 Z1536 93) 94)⟩,(R u113 Z2519 113),Z3976⟩,⟨⟨(R (R (R Z771 u77 77) u80 80) u95 95),Z5537,(R (R (R Z771 u77 77) u80 80) u95 95),(R (R (R Z771 u77 77) u80 80) u95 95)⟩,⟨Z1854,(R (R Z7449 u16 16) u80 80),Z1854,Z1854⟩,(R Z2781 u120 120),Z4336⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4824,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1108 24),(R Z6763 u64 64),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u106 Z2188 106),(R Z7732 u64 64),(R u106 Z2188 106),(R u106 Z2188 106)⟩,Z3357⟩,⟨⟨Z329,Z5096,Z329,Z329⟩,⟨(R Z1410 u89 89),(R (R Z6936 u16 16) u80 80),(R Z1410 u89 89),(R Z1410 u89 89)⟩,(R u45 Z2333 45),Z3656⟩,⟨⟨Z551,Z5368,Z551,Z551⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7298 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2555 113),Z4055⟩,⟨⟨Z907,(R (R Z5616 u63 63) u127 127),Z907,Z907⟩,⟨Z1924,(R (R Z7474 u16 16) u80 80),Z1924,Z1924⟩,(R u113 Z2921 113),Z4436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4602,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z983,(R (R Z5716 u63 63) u127 127),Z983,Z983⟩,⟨(R u104 (R u103 Z2006 103) 104),Z7532,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,(R u60 Z3055 60)⟩,⟨⟨Z186,Z4931,Z186,Z186⟩,⟨(R u24 Z1207 24),Z6797,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2236,Z7782,Z2236,Z2236⟩,Z3460⟩,⟨⟨(R u104 Z392 104),(R (R Z5182 u63 63) u127 127),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1442,(R (R Z7073 u16 16) u80 80),Z1442,Z1442⟩,(R u109 (R u103 Z2423 103) 109),Z3764⟩,⟨⟨Z585,(R (R Z5430 u63 63) u127 127),Z585,Z585⟩,⟨(R Z1791 u39 39),(R (R Z7401 u16 16) u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u113 Z2616 113),Z4126⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4751,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1001 24),Z5855,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u104 (R u103 Z2065 103) 104),Z7590,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,(R Z3179 u64 64)⟩,⟨⟨Z262,Z4991,Z262,Z262⟩,⟨(R u29 Z1255 29),Z6843,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u60 Z2262 60),(R Z7832 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3547⟩,⟨⟨Z496,Z5256,Z496,Z496⟩,⟨(R u29 Z1476 29),Z7138,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2507 113),Z3866⟩,⟨⟨(R Z616 u80 80),(R (R Z5480 u63 63) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1839 u40 40),(R (R Z7434 u16 16) u80 80),(R Z1839 u40 40),(R Z1839 u40 40)⟩,Z2705,Z4258⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4790,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1030,Z6741,Z1030,Z1030⟩,⟨(R u106 Z2175 106),Z7623,(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3323⟩,⟨⟨Z295,Z5064,Z295,Z295⟩,⟨Z1380,(R Z6873 u64 64),Z1380,Z1380⟩,(R u45 Z2306 45),Z3632⟩,⟨⟨Z530,Z5315,Z530,Z530⟩,⟨(R u29 Z1565 29),(R (R Z7196 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2526 49),Z3998⟩,⟨⟨(R (R Z776 u77 77) u95 95),Z5554,(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,⟨Z1858,(R (R Z7454 u16 16) u80 80),Z1858,Z1858⟩,Z2785,Z4362⟩⟩,⟨⟨⟨Z159,Z4838,Z159,Z159⟩,⟨(R (R Z1144 u85 85) u88 88),Z6772,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨Z2199,Z7737,Z2199,Z2199⟩,Z3375⟩,⟨⟨Z334,Z5104,Z334,Z334⟩,⟨Z1416,(R (R Z6941 u16 16) u80 80),Z1416,Z1416⟩,(R u109 (R u106 Z2356 106) 109),Z3679⟩,⟨⟨Z559,Z5377,Z559,Z559⟩,⟨Z1725,(R (R Z7304 u16 16) u80 80),Z1725,Z1725⟩,Z2575,Z4064⟩,⟨⟨Z923,Z5638,Z923,Z923⟩,⟨(R Z1946 u40 40),(R (R Z7480 u16 16) u80 80),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u60 Z2959 60),(R (R Z4465 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4511 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z933,Z5661,Z933,Z933⟩,⟨Z1956,(R (R Z7486 u16 16) u80 80),Z1956,Z1956⟩,(R u106 Z2991 106)⟩,⟨⟨Z165,Z4857,Z165,Z165⟩,⟨(R u24 Z1158 24),(R (R Z6782 u16 16) u80 80),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2214,(R Z7753 u64 64),Z2214,Z2214⟩,Z3388⟩,⟨⟨(R u103 Z344 103),Z5127,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u60 Z1423 60),Z6983,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u109 (R u106 Z2362 106) 109),Z3724⟩,⟨⟨Z564,(R (R Z5407 u63 63) u127 127),Z564,Z564⟩,⟨(R u106 Z1752 106),Z7346,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u49 Z2588 49),Z4074⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4691 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z989,(R (R Z5742 u63 63) u127 127),Z989,Z989⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z7538 u64 64),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,(R u60 Z3066 60)⟩,⟨⟨Z191,Z4952,Z191,Z191⟩,⟨(R u24 Z1212 24),(R Z6805 u64 64),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2241,(R Z7790 u64 64),Z2241,Z2241⟩,Z3489⟩,⟨⟨(R u65 Z447 65),Z5202,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1451,(R (R Z7079 u16 16) u80 80),Z1451,Z1451⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3823⟩,⟨⟨Z599,Z5452,Z599,Z599⟩,⟨Z1818,(R (R Z7408 u16 16) u80 80),Z1818,Z1818⟩,(R u60 (R u56 Z2645 56) 60),(R (R Z4186 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4759,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1006 24),(R (R Z6311 u16 16) u80 80),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z7598,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R Z3205 u125 125)⟩,⟨⟨Z275,(R (R Z5020 u63 63) u127 127),Z275,Z275⟩,⟨Z1322,Z6851,Z1322,Z1322⟩,⟨Z2277,(R Z7842 u64 64),Z2277,Z2277⟩,Z3578⟩,⟨⟨(R u106 Z503 106),Z5266,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u94 (R u93 Z1529 93) 94),Z7154,(R u94 (R u93 Z1529 93) 94),(R u94 (R u93 Z1529 93) 94)⟩,(R u113 Z2512 113),Z3876⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z5508 u63 63) u127 127),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1846,(R (R Z7441 u16 16) u80 80),Z1846,Z1846⟩,(R u56 Z2746 56),(R (R Z4312 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4801,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1038 u88 88),(R Z6747 u64 64),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u106 Z2180 106),(R Z7704 u64 64),(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3333⟩,⟨⟨Z300,Z5083,Z300,Z300⟩,⟨Z1394,Z6879,Z1394,Z1394⟩,(R u109 Z2314 109),Z3641⟩,⟨⟨Z543,Z5335,Z543,Z543⟩,⟨(R (R (R Z1657 u80 80) u88 88) u95 95),Z7254,(R (R (R Z1657 u80 80) u88 88) u95 95),(R (R (R Z1657 u80 80) u88 88) u95 95)⟩,(R u49 Z2532 49),Z4016⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5586 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1864,(R (R (R Z7460 u16 16) u64 64) u80 80),Z1864,Z1864⟩,(R (R Z2835 u120 120) u127 127),Z4374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4549 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z958,Z5693,Z958,Z958⟩,⟨(R u104 Z1963 104),Z7492,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u60 Z3009 60)⟩,⟨⟨Z175,(R (R Z4875 u63 63) u127 127),Z175,Z175⟩,⟨(R (R (R Z1196 u85 85) u88 88) u95 95),(R (R Z6787 u16 16) u80 80),(R (R (R Z1196 u85 85) u88 88) u95 95),(R (R (R Z1196 u85 85) u88 88) u95 95)⟩,⟨Z2223,(R Z7765 u64 64),Z2223,Z2223⟩,Z3434⟩,⟨⟨Z354,Z5139,Z354,Z354⟩,⟨(R u60 Z1429 60),(R Z7021 u64 64),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u45 Z2386 45),Z3756⟩,⟨⟨Z569,Z5418,Z569,Z569⟩,⟨Z1761,Z7377,Z1761,Z1761⟩,(R u113 Z2602 113),Z4088⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4708 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z993,(R (R Z5778 u63 63) u127 127),Z993,Z993⟩,⟨(R u103 Z2022 103),Z7552,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u1 Z195 1),(R (R Z4965 u63 63) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z6813,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2249,Z7821,Z2249,Z2249⟩,Z3496⟩,⟨⟨Z465,Z5211,Z465,Z465⟩,⟨(R Z1461 u124 124),(R Z7094 u64 64),(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u104 Z2469 104),Z3842⟩,⟨⟨Z606,Z5458,Z606,Z606⟩,⟨Z1826,(R (R Z7414 u16 16) u80 80),Z1826,Z1826⟩,Z2670,Z4206⟩⟩,⟨⟨⟨Z88,Z4773,Z88,Z88⟩,⟨Z1017,(R (R Z6716 u16 16) u80 80),Z1017,Z1017⟩,⟨(R u109 Z2128 109),Z7612,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z285,Z5042,Z285,Z285⟩,⟨Z1347,(R Z6855 u64 64),Z1347,Z1347⟩,⟨(R Z2293 u124 124),(R Z7851 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3613⟩,⟨⟨Z512,(R (R Z5284 u63 63) u127 127),Z512,Z512⟩,⟨(R u94 (R u93 Z1533 93) 94),(R Z7169 u64 64),(R u94 (R u93 Z1533 93) 94),(R u94 (R u93 Z1533 93) 94)⟩,(R u113 Z2516 113),Z3881⟩,⟨⟨(R Z746 u16 16),Z5532,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u104 Z1850 104),(R (R Z7446 u16 16) u80 80),(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z2754,Z4318⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4813,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1057 29),Z6755,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u106 Z2185 106),Z7724,(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z3351⟩,⟨⟨Z321,Z5090,Z321,Z321⟩,⟨(R (R Z1407 u89 89) u95 95),(R (R Z6886 u16 16) u80 80),(R (R Z1407 u89 89) u95 95),(R (R Z1407 u89 89) u95 95)⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3649⟩,⟨⟨Z547,Z5357,Z547,Z547⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7282 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2552 113),(R (R Z4046 u63 63) u127 127)⟩,⟨⟨Z904,Z5603,Z904,Z904⟩,⟨(R u109 Z1905 109),(R (R Z7471 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u56 (R u24 Z2853 24) 56),(R (R Z4418 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4587 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z967,(R (R Z5707 u63 63) u127 127),Z967,Z967⟩,⟨Z1969,Z7517,Z1969,Z1969⟩,(R Z3049 u124 124)⟩,⟨⟨Z182,Z4907,Z182,Z182⟩,⟨(R u24 Z1204 24),(R (R Z6791 u16 16) u80 80),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2231,Z7778,Z2231,Z2231⟩,Z3455⟩,⟨⟨Z380,Z5163,Z380,Z380⟩,⟨(R u60 Z1433 60),(R Z7067 u64 64),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u109 Z2412 109),Z3761⟩,⟨⟨Z579,Z5425,Z579,Z579⟩,⟨(R Z1787 u39 39),(R Z7394 u64 64),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u113 Z2612 113),Z4114⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4733,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z997,Z5809,Z997,Z997⟩,⟨(R u104 (R u103 Z2060 103) 104),Z7581,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z4979,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u56 (R u24 Z1220 24) 56),Z6839,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R u60 Z2259 60),(R Z7826 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3503⟩,⟨⟨Z488,Z5224,Z488,Z488⟩,⟨(R Z1465 u124 124),(R Z7106 u64 64),(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R Z2484 u80 80),Z3860⟩,⟨⟨(R Z613 u80 80),Z5468,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1833,(R (R Z7419 u16 16) u80 80),Z1833,Z1833⟩,(R Z2678 u124 124),(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4783 u63 63) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1024,(R (R Z6733 u16 16) u80 80),Z1024,Z1024⟩,⟨(R u106 Z2170 106),(R Z7617 u64 64),(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3317⟩,⟨⟨Z289,(R (R Z5056 u63 63) u127 127),Z289,Z289⟩,⟨Z1360,Z6867,Z1360,Z1360⟩,(R u45 Z2303 45),Z3618⟩,⟨⟨Z525,(R (R Z5306 u63 63) u127 127),Z525,Z525⟩,⟨(R u29 Z1554 29),(R (R Z7191 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2521 113),Z3986⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5540,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u104 Z1855 104),(R (R Z7450 u16 16) u80 80),(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R Z2782 u120 120),Z4350⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4825 u63 63) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1111 24),(R (R Z6764 u16 16) u80 80),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2189,Z7734,Z2189,Z2189⟩,Z3359⟩,⟨⟨(R u103 Z330 103),Z5100,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R (R Z1412 u89 89) u95 95),(R (R Z6937 u16 16) u80 80),(R (R Z1412 u89 89) u95 95),(R (R Z1412 u89 89) u95 95)⟩,(R u45 Z2337 45),Z3672⟩,⟨⟨Z555,Z5371,Z555,Z555⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7300 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2556 113),Z4058⟩,⟨⟨Z908,Z5620,Z908,Z908⟩,⟨Z1941,(R (R Z7476 u16 16) u80 80),Z1941,Z1941⟩,(R u113 Z2933 113),Z4447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4604,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z984,Z5719,Z984,Z984⟩,⟨(R u104 (R u103 Z2007 103) 104),Z7534,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,(R u60 Z3056 60)⟩,⟨⟨Z187,(R (R Z4936 u63 63) u127 127),Z187,Z187⟩,⟨(R u56 (R u24 Z1208 24) 56),Z6799,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2237,Z7785,Z2237,Z2237⟩,Z3462⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5186 u63 63) u127 127),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1444,(R (R Z7075 u16 16) u80 80),Z1444,Z1444⟩,Z2435,Z3765⟩,⟨⟨(R Z588 u16 16),Z5434,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u103 Z1796 103),(R (R Z7402 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2617 113),Z4130⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4752,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1002 24),(R (R Z5856 u63 63) u127 127),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u104 Z2067 104),Z7592,(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z263,(R (R Z5001 u63 63) u127 127),Z263,Z263⟩,⟨(R u29 Z1267 29),Z6844,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u106 Z2269 106),Z7833,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3564⟩,⟨⟨(R u106 Z498 106),(R (R Z5257 u63 63) u127 127),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u29 Z1477 29),Z7140,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2508 113),Z3868⟩,⟨⟨(R Z617 u80 80),Z5497,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1840 u40 40),(R (R Z7435 u16 16) u80 80),(R Z1840 u40 40),(R Z1840 u40 40)⟩,(R u113 Z2708 113),Z4262⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4797,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1031,Z6743,Z1031,Z1031⟩,⟨(R u106 Z2176 106),(R Z7626 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3325⟩,⟨⟨Z296,Z5071,Z296,Z296⟩,⟨Z1381,Z6874,Z1381,Z1381⟩,(R u45 Z2309 45),Z3633⟩,⟨⟨Z531,Z5316,Z531,Z531⟩,⟨(R u29 Z1567 29),(R (R Z7197 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2528 49),Z4000⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5558 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1860,(R (R Z7455 u16 16) u80 80),Z1860,Z1860⟩,(R Z2786 u120 120),(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨Z161,Z4847,Z161,Z161⟩,⟨Z1148,Z6775,Z1148,Z1148⟩,⟨Z2209,(R Z7740 u64 64),Z2209,Z2209⟩,Z3378⟩,⟨⟨(R u103 Z335 103),Z5113,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u60 Z1417 60),(R (R Z6944 u16 16) u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u109 Z2358 109),Z3716⟩,⟨⟨Z560,(R (R Z5381 u63 63) u127 127),Z560,Z560⟩,⟨Z1735,(R (R Z7305 u16 16) u80 80),Z1735,Z1735⟩,(R u49 Z2576 49),Z4066⟩,⟨⟨Z927,(R (R Z5642 u63 63) u127 127),Z927,Z927⟩,⟨(R Z1948 u40 40),(R (R Z7481 u16 16) u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u60 Z2961 60),(R (R Z4466 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20679 ok20679)
