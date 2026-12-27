import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s26243 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 95667981844526) (lf 286739) (lf 286739)) (node (lf 91277957880799342247591950) (lf 9372026963314640552008) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1827015) (lf 9002641686692668473352) (lf 1827015) (lf 1827015)) (node (lf 16443539636) (lf 8707836077074692112432) (lf 16443539636) (lf 16443539636))) (node (node (lf 1006739467) (lf 1144008873822109740) (lf 1006739467) (lf 1006739467)) (node (lf 134702322458773) (lf 1130531059214909452) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311374549144) (lf 8707610877302113878028) (lf 119311374549144) (lf 119311374549144)) (node (lf 141303352131776) (lf 9076843038133824847960) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 118209782161559) (lf 963875884916981804) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564843) (lf 1130522264732368932) (lf 1564843) (lf 1564843)) (node (lf 7047258181) (lf 9003056021156922195982) (lf 7047258181) (lf 7047258181)) (lf 3277145)) (node (node (lf 3825606695) (lf 9371846808334429126708) (lf 3825606695) (lf 3825606695)) (node (lf 12027664485213765386246) (lf 140754334187576) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1080994218401956012) (lf 8560181053094384680996) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 105564660326444))) (node (node (node (lf 7158066364012550996100) (lf 918829991696367662) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781505959233624260750) (lf 1080987070233444438) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131956429390024) (lf 9002749773083725561864) (lf 131956429390024) (lf 131956429390024)) (node (lf 1144050110474928310) (lf 7969876246530466807864) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 918828891447050372) (lf 963870386285101110) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93694038668630720082395158) (lf 1044920335231418382) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1826971) (lf 1153030365653811212) (lf 1826971) (lf 1826971)) (node (lf 3440927) (lf 1153052362329145452) (lf 3440927) (lf 3440927))) (node (node (lf 119309428007049) (lf 1008923975818592300) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953559197) (lf 882796796832153638) (lf 12953559197) (lf 12953559197)) (node (lf 1892455) (lf 8560117993903508357140) (lf 1892455) (lf 1892455)) (lf 3457393)) (node (node (lf 10920940896786848202760) (lf 123158188703798) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 48933166948361) (lf 140754334285892) (lf 48933166948361) (lf 48933166948361)) (node (lf 17114718383) (lf 7969786164642314584102) (lf 17114718383) (lf 17114718383)) (lf 1144009973803499566))) (node (node (node (lf 13221666949) (lf 131954281480304) (lf 13221666949) (lf 13221666949)) (node (lf 131953275027628) (lf 1130500272620437512) (lf 131953275027628) (lf 131953275027628)) (node (lf 48934106488855) (lf 8781478916191355863048) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693417238545760312) (lf 1153051259327840312) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 401421) (lf 112160655704140) (lf 401421) (lf 401421)) (node (lf 7010591510958326464662) (lf 1130531059751780372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1040479) (lf 1153011674090078222) (lf 1040479) (lf 1040479)) (lf 3424565)) (node (node (lf 1288081174635397134) (lf 1080969475363045422) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 17114325167) (lf 140754334040102) (lf 17114325167) (lf 17114325167)) (node (lf 15503777959) (lf 8560181045397803286550) (lf 15503777959) (lf 15503777959)) (lf 3359103)) (node (node (lf 90671650296583557193433100) (lf 9372026953419035902006) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 119310502109321) (lf 1130534362850115672) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507192074417) (lf 7969885243834116915238) (lf 132507192074417) (lf 132507192074417)) (lf 123158390030390))) (node (node (node (lf 10134610055) (lf 123159664853078) (lf 10134610055) (lf 10134610055)) (node (lf 31339638464533) (lf 1130537656016338952) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571222) (lf 1153040260990173192) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304358953183) (lf 9076861041537218084932) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 99516339626131) (lf 7895990184446622285868) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717040857240) (lf 1130531059885998102) (lf 101717040857240) (lf 101717040857240)) (node (lf 1990885) (lf 9002839848374808018958) (lf 1990885) (lf 1990885)) (lf 3293509)) (node (node (lf 8412526040113556504708) (lf 819754093865517108) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1614019) (lf 1130538758212337712) (lf 1614019) (lf 1614019)) (node (lf 9224444023324234301610) (lf 8560081973902582349860) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 107213927710764)) (node (node (lf 103915460010125) (lf 131956429291632) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249052438445024641036) (lf 1099008061853302892) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16443662515) (lf 9076626843361478115376) (lf 16443662515) (lf 16443662515)) (lf 123158993854540)))) (node (node (node (node (lf 1204357) (lf 10470228052) (lf 1204357) (lf 1204357)) (node (lf 97318524510351) (lf 1144026463994544204) (lf 97318524510351) (lf 97318524510351)) (node (lf 16040648847) (lf 6789041405042750504968) (lf 16040648847) (lf 16040648847)) (node (lf 7986667575) (lf 8707908134668730171440) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476787339) (lf 123156980531246) (lf 11476787339) (lf 11476787339)) (node (lf 9002839869819446395028) (lf 1107970729880502284) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 761931) (lf 9002803818478277361676) (lf 761931) (lf 761931)) (node (lf 3219847) (lf 9076897081329353392216) (lf 3219847) (lf 3219847))) (node (node (lf 963870386017198226) (lf 900814489111822380) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1466523) (lf 1130533259848810532) (lf 1466523) (lf 1466523)) (node (lf 6778560549) (lf 9076861011850404134926) (lf 6778560549) (lf 6778560549)) (lf 3514795)) (node (node (lf 7046897703) (lf 9371864822732938641460) (lf 7046897703) (lf 7046897703)) (node (lf 118210990497927) (lf 1130522266879852612) (lf 118210990497927) (lf 118210990497927)) (node (lf 69826572574767) (lf 9002983975657512042532) (lf 69826572574767) (lf 69826572574767)) (lf 123158389948460))) (node (node (node (lf 1409392645) (lf 963869286505037876) (lf 1409392645) (lf 1409392645)) (node (lf 62125695688749) (lf 698134917183275016) (lf 62125695688749) (lf 62125695688749)) (node (lf 1089988771729391762) (lf 8707610875103090622472) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986913337) (lf 7969885253729721565240) (lf 7986913337) (lf 7986913337))) (node (node (lf 385039) (lf 112163072213068) (lf 385039) (lf 385039)) (node (lf 93696104730989123407757334) (lf 1130534357884059662) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056395) (lf 8707908114877520871436) (lf 2056395) (lf 2056395)) (lf 3211559)) (node (node (lf 972878684850667656) (lf 9372026947921477763116) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564735) (lf 972868789379727398) (lf 1564735) (lf 1564735)) (node (lf 7449927751) (lf 9076861015148939018260) (lf 7449927751) (lf 7449927751)) (lf 3408249)) (node (node (lf 11745468587) (lf 8855337975369133785142) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 1130531063107223622) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129856946225) (lf 9076590809066900946982) (lf 62129856946225) (lf 62129856946225)) (lf 107214463991860))) (node (node (node (lf 1543577607) (lf 123158725328968) (lf 1543577607) (lf 1543577607)) (node (lf 1466419) (lf 1130511267736879112) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 8560172030501967134728) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852630077) (lf 7969885260326791331908) (lf 7852630077) (lf 7852630077))) (node (node (lf 10134659219) (lf 1144026466008154188) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 1107970730417373204) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827031) (lf 8707610878401625505806) (lf 1827031) (lf 1827031)) (lf 3506487)) (node (node (lf 1368227) (lf 8855337970971087274030) (lf 1368227) (lf 1368227)) (node (lf 106115557171377) (lf 1130511270421233712) (lf 106115557171377) (lf 106115557171377)) (node (lf 7584161865) (lf 9076861016248450646038) (lf 7584161865) (lf 7584161865)) (lf 3473791)) (node (node (lf 90673421238057828838834188) (lf 123158725656648) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638012041) (lf 140754334449752) (lf 15638012041) (lf 15638012041)) (node (lf 16175177961) (lf 8707908129171172032550) (lf 16175177961) (lf 16175177961)) (lf 109964049014856))) (node (node (node (lf 13355901063) (lf 139653010358398) (lf 13355901063) (lf 13355901063)) (node (lf 93091568025198314593337380) (lf 140754333794312) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1777753) (lf 9003074032256896827400) (lf 1777753) (lf 1777753)) (node (lf 9445881521099733975230) (lf 8707836089169320017990) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 99516339626117) (lf 7379508371979579588652) (lf 99516339626117) (lf 99516339626117)) (node (lf 499763) (lf 140747891458070) (lf 499763) (lf 499763)) (node (lf 1990887) (lf 7969876223440722624526) (lf 1990887) (lf 1990887)) (lf 3293511)) (node (node (lf 100617059360903) (lf 9371765743541136310324) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613893) (lf 1130511270958104632) (lf 1613893) (lf 1613893)) (node (lf 62129722466349) (lf 1153018272636338212) (lf 62129722466349) (lf 62129722466349)) (lf 13087801500)) (node (node (lf 8707655931444491223180) (lf 7896125307828606435400) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980293) (lf 140754334613612) (lf 13758980293) (lf 13758980293)) (node (lf 9224480056519836713138) (lf 8560172052492199690288) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 117660831105108)))) (node (node (node (node (lf 1204359) (lf 139648446955646) (lf 1204359) (lf 1204359)) (node (lf 105015240155279) (lf 1080987069562355788) (lf 105015240155279) (lf 105015240155279)) (node (lf 1974477) (lf 9002650693891923230728) (lf 1974477) (lf 1974477)) (node (lf 140204310323415) (lf 9003074054247129382960) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 95118293049483) (lf 963869286773473332) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339772796967) (lf 698140415144149006) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827037) (lf 8560117989505461846028) (lf 1827037) (lf 1827037)) (node (lf 3457297) (lf 9076861061328427384936) (lf 3457297) (lf 3457297))) (node (node (lf 84122774184073) (lf 9371846803936382615596) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056347) (lf 1107975678689460260) (lf 2056347) (lf 2056347)) (node (lf 15638241445) (lf 7969732111551181389844) (lf 15638241445) (lf 15638241445)) (lf 3342691)) (node (node (lf 7046832165) (lf 1144013269855010868) (lf 7046832165) (lf 7046832165)) (node (lf 1646665) (lf 1130533261996294212) (lf 1646665) (lf 1646665)) (node (lf 132507192090799) (lf 1153049058962374692) (lf 132507192090799) (lf 132507192090799)) (lf 810743601377476654))) (node (node (node (lf 9463472261) (lf 963870386016665654) (lf 9463472261) (lf 9463472261)) (node (lf 401453) (lf 698139315229851656) (lf 401453) (lf 401453)) (node (lf 64327135043605) (lf 7305703361494888349704) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852597337) (lf 9002983986652628320312) (lf 7852597337) (lf 7852597337))) (node (node (lf 1006739465) (lf 131954281513072) (lf 1006739465) (lf 1006739465)) (node (lf 105015777091751) (lf 738675560972320788) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241820749) (lf 9076861010750892507148) (lf 6241820749) (lf 6241820749)) (lf 3391789)) (node (node (lf 1269899) (lf 1008905284254859310) (lf 1269899) (lf 1269899)) (node (lf 516143) (lf 1062940781927301158) (lf 516143) (lf 516143)) (node (lf 16577798375) (lf 7305703369191469744150) (lf 16577798375) (lf 16577798375)) (lf 3219847)) (node (node (lf 15772016811) (lf 8855355989767643299894) (lf 15772016811) (lf 15772016811)) (node (lf 13490512009) (lf 1130537660177088582) (lf 13490512009) (lf 13490512009)) (node (lf 1657386792662138928) (lf 7969822193439333613606) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 1080962877555081268))) (node (node (node (lf 4764852231) (lf 963882480644571212) (lf 4764852231) (lf 4764852231)) (node (lf 16308936883) (lf 1130522262853320712) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415303) (lf 7969885227341442498568) (lf 135804250415303) (lf 135804250415303)) (node (lf 208914457788476) (lf 8560262135479863541828) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 14161436819) (lf 123159664885846) (lf 14161436819) (lf 14161436819)) (node (lf 3825655861) (lf 747682760361295894) (lf 3825655861) (lf 3825655861)) (node (lf 17248821471) (lf 7969786151448175050766) (lf 17248821471) (lf 17248821471)) (lf 3440955)) (node (node (lf 3557138469) (lf 123156979941422) (lf 3557138469) (lf 3557138469)) (node (lf 869299194305118384) (lf 1130522265537675312) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1080992019110461640) (lf 7969741127546529169444) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 94568939978796)) (node (node (lf 130304007577771) (lf 963882483328925772) (lf 130304007577771) (lf 130304007577771)) (node (lf 1679563) (lf 1099005862830047336) (lf 1679563) (lf 1679563)) (node (lf 16175177905) (lf 9076861025044543668262) (lf 16175177905) (lf 16175177905)) (lf 12886237268))) (node (node (node (lf 110511187370119) (lf 819749700650844204) (lf 110511187370119) (lf 110511187370119)) (node (lf 101716973740181) (lf 738675560435449868) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973385289) (lf 1153055654153191432) (lf 5973385289) (lf 5973385289)) (node (lf 141304358904001) (lf 9003056051943247773766) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 810733704834072708) (lf 8855247897879028072492) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 417835) (lf 792723704772952100) (lf 417835) (lf 417835)) (node (lf 1925315) (lf 8560181040999756775438) (lf 1925315) (lf 1925315)) (lf 3375445)) (node (node (lf 1035927981531652258) (lf 963875885453852724) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926681115941660810297348) (lf 1130522266074546232) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132507057873069) (lf 8560118002699601379364) (lf 132507057873069) (lf 132507057873069)) (lf 15033720988)) (node (node (lf 1433647) (lf 963880277192114248) (lf 1433647) (lf 1433647)) (node (lf 14832738445) (lf 1130538762373087342) (lf 14832738445) (lf 14832738445)) (node (lf 958517) (lf 1153029268558086192) (lf 958517) (lf 958517)) (lf 123159665205334)))) (node (node (node (node (lf 1335435) (lf 963864888458526764) (lf 1335435) (lf 1335435)) (node (lf 8781505959783715651750) (lf 1080981565829988436) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101173961) (lf 6493992579054663139336) (lf 15101173961) (lf 15101173961)) (node (lf 1144050111280365782) (lf 9076897059339120836656) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 112711552835717) (lf 105565331357750) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424767508503) (lf 828747553117241358) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810587) (lf 7969876222341210996748) (lf 1810587) (lf 1810587)) (node (lf 3162391) (lf 9076897090125446414440) (lf 3162391) (lf 3162391))) (node (node (lf 119309428007063) (lf 9371864818334892130348) (lf 119309428007063) (lf 119309428007063)) (node (lf 499765) (lf 792724804284579878) (lf 499765) (lf 499765)) (node (lf 16443547845) (lf 1153018271562596372) (lf 16443547845) (lf 16443547845)) (lf 3211631)) (node (node (lf 3825606665) (lf 1080987067951743028) (lf 3825606665) (lf 3825606665)) (node (lf 57730333745223) (lf 1130537660042870852) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175194287) (lf 9076897052742051069988) (lf 16175194287) (lf 16175194287)) (lf 107214061338670))) (node (node (node (lf 10000375941) (lf 112163072180300) (lf 10000375941) (lf 10000375941)) (node (lf 106114751783085) (lf 1130493675550572552) (lf 106114751783085) (lf 106114751783085)) (node (lf 102762974708232082422267924) (lf 9002803816279254106120) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1693418338862825560) (lf 9003056044246666379320) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 3288457225) (lf 963880281889751112) (lf 3288457225) (lf 3288457225)) (node (lf 135802102669463) (lf 1130504671472320532) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101304989) (lf 6493992582353198022670) (lf 15101304989) (lf 15101304989)) (lf 3408175)) (node (node (lf 990895282651873428) (lf 8855256906177794457646) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575599) (lf 1098969578946330662) (lf 12953575599) (lf 12953575599)) (node (lf 16040911047) (lf 9076590800270807924758) (lf 16040911047) (lf 16040911047)) (lf 3441021)) (node (node (lf 26941055082509) (lf 1008923976489680950) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564270277) (lf 1130531064315183192) (lf 14564270277) (lf 14564270277)) (node (lf 16175194349) (lf 9002839861568947552294) (lf 16175194349) (lf 16175194349)) (lf 900819991971561526))) (node (node (node (lf 9597689991) (lf 117657945423956) (lf 9597689991) (lf 9597689991)) (node (lf 8929043885775664726162) (lf 1130533257969762312) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116164759) (lf 1153030365385375752) (lf 135804116164759) (lf 135804116164759)) (node (lf 1720444884563509310) (lf 1153040265016705092) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10182981059645083369476) (lf 139653010391166) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101717107974297) (lf 882790749182656534) (lf 101717107974297) (lf 101717107974297)) (node (lf 1153045214564942040) (lf 9076590795872761413646) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3547567)) (node (node (lf 810742502000967812) (lf 1080987067549089838) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1153027620231119024) (lf 1071953478740197424) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7449976939) (lf 9076545771971115532324) (lf 7449976939) (lf 7449976939)) (lf 15033983128)) (node (node (lf 97318390243469) (lf 131954281152596) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663115) (lf 140753058881640) (lf 1663115) (lf 1663115)) (node (lf 17248952497) (lf 1153056755678101542) (lf 17248952497) (lf 17248952497)) (lf 131954281570416))) (node (node (node (lf 109960357789828) (lf 94568469659692) (lf 109960357789828) (lf 109960357789828)) (node (lf 101716973625493) (lf 882790748511567884) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441666201) (lf 8707502790911056789516) (lf 119311441666201) (lf 119311441666201)) (node (lf 141304291786944) (lf 1153051260267364422) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 100615582834835) (lf 1008906383632285740) (lf 100615582834835) (lf 100615582834835)) (node (lf 1548459) (lf 882795697320525860) (lf 1548459) (lf 1548459)) (node (lf 8929278100447367282850) (lf 9002983963562884136974) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408215)) (node (node (lf 3288653861) (lf 7527172400960118521908) (lf 3288653861) (lf 3288653861)) (node (lf 8412634141899923931268) (lf 1071957876786708536) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307497500845) (lf 9076626836764408348708) (lf 130307497500845) (lf 130307497500845)) (lf 783720904101576748)) (node (node (lf 61026049810471) (lf 8855401035659521736776) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854107422429315212) (lf 140754334695542) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 134706416615604) (lf 9002902917461288992816) (lf 134706416615604) (lf 134706416615604)) (lf 139653010448510))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 12886179992) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 91277957943850287122169870) (lf 963882476215369804) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1958087) (lf 6051171642093026263048) (lf 1958087) (lf 1958087)) (node (lf 2023543) (lf 9002983982254581809200) (lf 2023543) (lf 2023543))) (node (node (lf 9597722763) (lf 105564794486830) (lf 9597722763) (lf 9597722763)) (node (lf 6936804533563976614036) (lf 1062934733606715404) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123159866572952) (lf 6789194529629104635916) (lf 123159866572952) (lf 123159866572952)) (node (lf 3162371) (lf 1153049062452035672) (lf 3162371) (lf 3162371))) (node (node (lf 118209782145171) (lf 123158188621868) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564827) (lf 1044925283906158628) (lf 1564827) (lf 1564827)) (node (lf 7852630117) (lf 9076842997451894620174) (lf 7852630117) (lf 7852630117)) (lf 3391835)) (node (node (lf 3288653833) (lf 918833285667848244) (lf 3288653833) (lf 3288653833)) (node (lf 12027736542807803314182) (lf 891820488761327684) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1067481769849749676) (lf 9002902910864219226148) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 918828892922937388))) (node (node (node (lf 1089541) (lf 95667712852014) (lf 1089541) (lf 1089541)) (node (lf 1450033) (lf 1144037465016746070) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 6494001586253917896712) (lf 5839167571) (lf 5839167571)) (node (lf 9372058511608756486326) (lf 8560172056890246201400) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 918828892453707914) (lf 123157517402166) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 93696104730989123407855654) (lf 1130531059349127182) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728715) (lf 8560262104693537964044) (lf 1728715) (lf 1728715)) (node (lf 3473695) (lf 9076897092324469669996) (lf 3473695) (lf 3473695))) (node (node (lf 828746454143238280) (lf 8855401020266358947884) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685058221) (lf 1130511269750145062) (lf 12685058221) (lf 12685058221)) (node (lf 7449944167) (lf 8560181044298291658772) (lf 7449944167) (lf 7449944167)) (lf 3482023)) (node (node (lf 1400875) (lf 1080969475899916342) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 972886381565771846) (lf 57729259970569) (lf 57729259970569)) (node (lf 9372026984762366017710) (lf 8560081975002093977638) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 819754099167117364))) (node (node (node (lf 13221798021) (lf 918844285347528776) (lf 13221798021) (lf 13221798021)) (node (lf 1080969475564880044) (lf 828747552714588168) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 65426915254295) (lf 9002839845076273135624) (lf 65426915254295) (lf 65426915254295)) (node (lf 2089211) (lf 1153052358839484472) (lf 2089211) (lf 2089211))) (node (node (lf 401417) (lf 963882480913006668) (lf 401417) (lf 401417)) (node (lf 9076653869361651925158) (lf 1062934734143586324) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101321431) (lf 6494001589552452780046) (lf 15101321431) (lf 15101321431)) (lf 3359031)) (node (node (lf 303139) (lf 900815588623450158) (lf 303139) (lf 303139)) (node (lf 106115691389105) (lf 828759098861748272) (lf 106115691389105) (lf 106115691389105)) (node (lf 1908841) (lf 8560262110191096102934) (lf 1908841) (lf 1908841)) (lf 3383707)) (node (node (lf 90673421238059478307651620) (lf 918844288031883336) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128106595131529) (lf 1130537661385048152) (lf 128106595131529) (lf 128106595131529)) (node (lf 17248952559) (lf 8560181054193896308774) (lf 17248952559) (lf 17248952559)) (lf 1080963977066709046))) (node (node (node (lf 11208351879) (lf 1080981568514555990) (lf 11208351879) (lf 11208351879)) (node (lf 64325255864357) (lf 1107970729612066824) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076770979996205891734) (lf 8707908112678497615880) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304358953151) (lf 1153051260133146692) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 86321931657349) (lf 1008901985585709100) (lf 86321931657349) (lf 86321931657349)) (node (lf 105565532897432) (lf 1062934734277804054) (lf 105565532897432) (lf 105565532897432)) (node (lf 1876163) (lf 9076626824669780443150) (lf 1876163) (lf 1876163)) (lf 3162439)) (node (node (lf 1368103) (lf 7896026217641687826484) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 140749300785200) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 8707655926492527198244) (lf 1941613) (lf 1941613)) (lf 95668451639342)) (node (node (lf 130303739076749) (lf 139653010686078) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124496039062568972) (lf 1130537662727225452) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16577880275) (lf 1153022671488221232) (lf 16577880275) (lf 16577880275)) (lf 123158994116684)))) (node (node (node (node (lf 1335429) (lf 117658214400086) (lf 1335429) (lf 1335429)) (node (lf 105015240155303) (lf 1008923977966075980) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071978770662473870) (lf 7969633025762309292040) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 69826975031351) (lf 9003056039848619868208) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7453250302387237781643) (lf 819754098697355316) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857884217955877012) (lf 140747891376140) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778315) (lf 9076590794773249785868) (lf 778315) (lf 778315)) (node (lf 3260675) (lf 1153055659521900632) (lf 3260675) (lf 3260675))) (node (node (lf 7896026202252887867526) (lf 7896107278036934131756) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056371) (lf 1071946881670430756) (lf 2056371) (lf 2056371)) (node (lf 15906709733) (lf 9076897040647423164430) (lf 15906709733) (lf 15906709733)) (lf 3162467)) (node (node (lf 7046750217) (lf 963869282075836468) (lf 7046750217) (lf 7046750217)) (node (lf 15503909063) (lf 1044942876092203076) (lf 15503909063) (lf 15503909063)) (node (lf 13503521126143666995246) (lf 8707908128071660404772) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 1080958479508570156))) (node (node (node (lf 4630618117) (lf 123157383151668) (lf 4630618117) (lf 4630618117)) (node (lf 401455) (lf 1130480481410842632) (lf 401455) (lf 401455)) (node (lf 64327403610181) (lf 9002758780282980319240) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986815065) (lf 8560181064089500958776) (lf 7986815065) (lf 7986815065))) (node (node (lf 11745222795) (lf 12886179924) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730988573316399126) (lf 1098963530759962638) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1663131) (lf 9003056020057410568204) (lf 1663131) (lf 1663131)) (lf 3326247)) (node (node (lf 972878684850651272) (lf 864790096179003438) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4228309039) (lf 1130522264866586662) (lf 4228309039) (lf 4228309039)) (node (lf 7986798663) (lf 9076897043945958047764) (lf 7986798663) (lf 7986798663)) (lf 3424633)) (node (node (lf 11611234443) (lf 9371846809433940754486) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 1062958374113345606) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856913457) (lf 1153018272770555942) (lf 62129856913457) (lf 62129856913457)) (lf 963877534721294388))) (node (node (node (lf 2617319431) (lf 1080973871933161544) (lf 2617319431) (lf 2617319431)) (node (lf 3691421747) (lf 891797947497889800) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415315) (lf 8707745983091911983112) (lf 135804250415315) (lf 135804250415315)) (node (lf 208914994790492) (lf 8560181070686570725444) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 12013707411) (lf 15033663572) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 140747891441684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114587351) (lf 9002758783581515202574) (lf 17114587351) (lf 17114587351)) (lf 3522871)) (node (node (lf 1400995) (lf 918829987132964910) (lf 1400995) (lf 1400995)) (node (lf 141300197728441) (lf 891809493645049904) (lf 141300197728441) (lf 141300197728441)) (node (lf 860233) (lf 6494001601647080685604) (lf 860233) (lf 860233)) (lf 3506559)) (node (node (lf 90673421238059478307602444) (lf 1080973874617516104) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107668906121) (lf 1062977065811017832) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057856689) (lf 9003056034351061729318) (lf 132507057856689) (lf 132507057856689)) (lf 109964048269379))) (node (node (node (lf 13356032135) (lf 1144046256949018736) (lf 13356032135) (lf 13356032135)) (node (lf 93091568025198314593337364) (lf 698136016963354636) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106603593) (lf 9076861008551869251592) (lf 48934106603593) (lf 48934106603593)) (node (lf 9445881521099197104318) (lf 9002983994349209714758) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 6641530511650192507012) (lf 7527082324569524437036) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 499755) (lf 140754333909014) (lf 499755) (lf 499755)) (node (lf 1892547) (lf 8560172033800502018062) (lf 1892547) (lf 1892547)) (lf 3391821)) (node (node (lf 127005875364007) (lf 900825490670551092) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734412161093) (lf 891813891691561016) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315497005) (lf 7231952429390097743908) (lf 7315497005) (lf 7315497005)) (lf 112161126056012)) (node (node (lf 8707709976289488486540) (lf 1008918480139419720) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980237) (lf 1099009161364930670) (lf 13758980237) (lf 13758980237)) (node (lf 2007157) (lf 8707746005082144538672) (lf 2007157) (lf 2007157)) (lf 15033983060)))) (node (node (node (node (lf 1335431) (lf 105564660236332) (lf 1335431) (lf 1335431)) (node (lf 96218744414351) (lf 1144037464345657420) (lf 96218744414351) (lf 96218744414351)) (node (lf 1843401) (lf 6493929528659879837704) (lf 1843401) (lf 1843401)) (node (lf 140204310323383) (lf 9076861030542101807152) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 112710479093899) (lf 123157383184436) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339772796951) (lf 738675560569667598) (lf 31339772796951) (lf 31339772796951)) (node (lf 1810643) (lf 9002839847275296391180) (lf 1810643) (lf 1810643)) (node (lf 3178773) (lf 1153051262549065832) (lf 3178773) (lf 3178773))) (node (node (lf 101715094462613) (lf 918828887621337132) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224227824150015983770) (lf 1130538757407031332) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443613413) (lf 8560027921910960783380) (lf 16443613413) (lf 16443613413)) (lf 3178861)) (node (node (lf 3825508361) (lf 1008923976355463220) (lf 3825508361) (lf 3825508361)) (node (lf 48933166964805) (lf 1071964473856475204) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507192058031) (lf 9003074047650059616292) (lf 132507192058031) (lf 132507192058031)) (lf 819750800632234030))) (node (node (node (lf 10000343173) (lf 123157517369398) (lf 10000343173) (lf 10000343173)) (node (lf 7583703085) (lf 698140414741495816) (lf 7583703085) (lf 7583703085)) (node (lf 102762974726248130400632900) (lf 7969786148149640167432) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852597305) (lf 9076770962947600744504) (lf 7852597305) (lf 7852597305))) (node (node (lf 122893) (lf 139650862907518) (lf 122893) (lf 122893)) (node (lf 135802505339063) (lf 747682760227078164) (lf 135802505339063) (lf 135802505339063)) (node (lf 761941) (lf 9076897039547911536652) (lf 761941) (lf 761941)) (lf 3440941)) (node (node (lf 121506572181645) (lf 9371756733043346669614) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523341871) (lf 1130533259983028262) (lf 8523341871) (lf 8523341871)) (node (lf 15638257863) (lf 7969786155846221561878) (lf 15638257863) (lf 15638257863)) (lf 3375485)) (node (node (lf 8633859947400709554314) (lf 123157516812342) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906183) (lf 1130538759688732742) (lf 128107668906183) (lf 128107668906183)) (node (lf 1657386792527921200) (lf 8560118003799113007142) (lf 1657386792527921200) (lf 1657386792527921200)) (lf 1144013272338382900))) (node (node (node (lf 2617434119) (lf 123158993764428) (lf 2617434119) (lf 2617434119)) (node (lf 12282388627) (lf 1044920334828765192) (lf 12282388627) (lf 12282388627)) (node (lf 119311441649815) (lf 8560181037701221892104) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711431637323710524) (lf 8707836088069808390212) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 7748434236364146507923) (lf 1080981568782991446) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 466999) (lf 1130494776001740822) (lf 466999) (lf 466999)) (node (lf 15101305049) (lf 8560081961807954444302) (lf 15101305049) (lf 15101305049)) (lf 3473723)) (node (node (lf 55528894341157) (lf 1144009971320127534) (lf 55528894341157) (lf 55528894341157)) (node (lf 9445602264933595545776) (lf 1044931880975925296) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 128108541542600) (lf 8560036937906308562980) (lf 128108541542600) (lf 128108541542600)) (lf 95668451606574)) (node (node (lf 95119232770189) (lf 123158994092108) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772262603) (lf 1130537662458789992) (lf 15772262603) (lf 15772262603)) (node (lf 17248952553) (lf 1153051258119880742) (lf 17248952553) (lf 17248952553)) (lf 117660630409302))) (node (node (node (lf 110511187370117) (lf 105564660269100) (lf 110511187370117) (lf 110511187370117)) (node (lf 99517816152213) (lf 747682759690207244) (lf 99517816152213) (lf 99517816152213)) (node (lf 1549287205854937160) (lf 1153056753664835592) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 141304358772929) (lf 9076843028238220197958) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1237015) (lf 9371756731943835041836) (lf 1237015) (lf 1237015)) (node (lf 1414164371881738282) (lf 1130500274499485732) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1925283) (lf 1153030365788028942) (lf 1925283) (lf 1925283)) (lf 3391829)) (node (node (lf 1035923583015338118) (lf 123158188687412) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926681115943859833552900) (lf 1044936279022436408) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 130307900154029) (lf 8707691955289546227748) (lf 130307900154029) (lf 130307900154029)) (lf 15033983132)) (node (node (lf 26941189316623) (lf 123158724771912) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906480269) (lf 1130538762775740532) (lf 15906480269) (lf 15906480269)) (node (lf 7852433461) (lf 7969885249331675054128) (lf 7852433461) (lf 7852433461)) (lf 1080981569252753494)))) (node (node (node (node (lf 1597579) (lf 123156846280748) (lf 1597579) (lf 1597579)) (node (lf 8781442908838841073806) (lf 131956428636244) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16174915785) (lf 6789140484234552836104) (lf 16174915785) (lf 16174915785)) (node (lf 1144050111280365750) (lf 1153055656837546032) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 112711552966797) (lf 900819991501799478) (lf 112711552966797) (lf 112711552966797)) (node (lf 30239992635415) (lf 882790748645785614) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827027) (lf 8560172032700990390284) (lf 1827027) (lf 1827027)) (node (lf 3277079) (lf 1153055660595642472) (lf 3277079) (lf 3277079))) (node (node (lf 101715094446217) (lf 123156845723692) (lf 101715094446217) (lf 101715094446217)) (node (lf 499757) (lf 1130500274633703462) (lf 499757) (lf 499757)) (node (lf 16443547813) (lf 7231952420594004721684) (lf 16443547813) (lf 16443547813)) (lf 3285391)) (node (node (lf 7046897713) (lf 1144037462735044660) (lf 7046897713) (lf 7046897713)) (node (lf 48933166964745) (lf 1107993270875504708) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114718443) (lf 1153055656032239652) (lf 17114718443) (lf 17114718443)) (lf 123156980588590))) (node (node (node (lf 11074117765) (lf 12886147156) (lf 11074117765) (lf 11074117765)) (node (lf 132503030849709) (lf 747682759421771784) (lf 132503030849709) (lf 132503030849709)) (node (lf 102762974726248130400518164) (lf 1153018270757289992) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1693418338862825528) (lf 9076843020541638803512) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 401423) (lf 123158725361736) (lf 401423) (lf 401423)) (node (lf 135801968418983) (lf 1130512368053829652) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832738461) (lf 6789140487533087719438) (lf 14832738461) (lf 14832738461)) (lf 3457327)) (node (node (lf 990895282651873420) (lf 900825490267897902) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17114341567) (lf 1130537658029604902) (lf 17114341567) (lf 17114341567)) (node (lf 16040911015) (lf 1153018271696814102) (lf 16040911015) (lf 16040911015)) (lf 3473789)) (node (node (lf 59926672416805) (lf 8855401025763917086774) (lf 59926672416805) (lf 59926672416805)) (node (lf 15638012101) (lf 1062968269717995608) (lf 15638012101) (lf 15638012101)) (node (lf 132507192107185) (lf 9076626837863919976486) (lf 132507192107185) (lf 132507192107185)) (lf 900827140072210486))) (node (node (node (lf 10134560903) (lf 15033630804) (lf 10134560903) (lf 10134560903)) (node (lf 1482805) (lf 1071941932593037320) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 8560262102494514708488) (lf 135804116066455) (lf 135804116066455)) (node (lf 1720444884026638398) (lf 8707908145663846449220) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1243039680132456452) (lf 6641611587432091074604) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 106115288719513) (lf 972862741730230294) (lf 106115288719513) (lf 106115288719513)) (node (lf 106994141370981130044981282) (lf 7969822180245194080270) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178821)) (node (node (lf 1026919682631049378) (lf 1144037462332391470) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1153027620096901296) (lf 1098975076504469552) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16040960235) (lf 1153012775078117412) (lf 16040960235) (lf 16040960235)) (lf 131952335323248)) (node (node (lf 130304007577765) (lf 139650862661716) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 140754334580840) (lf 1679437) (lf 1679437)) (node (lf 7986913395) (lf 7969822198936891752496) (lf 7986913395) (lf 7986913395)) (lf 139650862964862))) (node (node (node (lf 900803497552822404) (lf 963864888726962220) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 134702591025317) (lf 1130512367516958732) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709622395033) (lf 6125057699778824273932) (lf 123709622395033) (lf 123709622395033)) (node (lf 141304291655872) (lf 9076897071433748742214) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 118207768879251) (lf 8855256905078282829868) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548443) (lf 891802896575283236) (lf 1548443) (lf 1548443)) (node (lf 1876069) (lf 9076770939857856561166) (lf 1876069) (lf 1876069)) (lf 3424599)) (node (node (lf 3825524773) (lf 900818887158333492) (lf 3825524773) (lf 3825524773)) (node (lf 1026930679425286276) (lf 1130534360702631992) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1080994218402152652) (lf 1153022670682914852) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 878297596391964716)) (node (node (lf 61026049777679) (lf 9371909869724328706120) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663175) (lf 5239505895649074839560) (lf 1663175) (lf 1663175)) (node (lf 16443654324) (lf 9076689893756261417008) (lf 16443654324) (lf 16443654324)) (lf 139653010710654))))) (node (node (node (node (node (lf 1106053) (lf 109961633005640) (lf 1106053) (lf 1106053)) (node (lf 91277957943850287122137102) (lf 123158993207372) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1630351) (lf 6124958618387998687240) (lf 1630351) (lf 1630351)) (node (lf 8523800663) (lf 9076770958549554233392) (lf 8523800663) (lf 8523800663))) (node (node (lf 11476770955) (lf 900815593455288366) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424759972) (lf 1071941932861472780) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778333) (lf 7969786150348663422988) (lf 778333) (lf 778333)) (node (lf 3187075) (lf 9076861052532334362712) (lf 3187075) (lf 3187075))) (node (node (lf 819738705199775878) (lf 1080969475228827692) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 2056383) (lf 1130531060825522212) (lf 2056383) (lf 2056383)) (node (lf 7315693637) (lf 1153049057485979662) (lf 7315693637) (lf 7315693637)) (lf 3440987)) (node (node (lf 7046832167) (lf 1008918478797242420) (lf 7046832167) (lf 7046832167)) (node (lf 98531217821732469624815622) (lf 1130512371275055172) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080994217999302828) (lf 8560262117887677497380) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 918841537910636588))) (node (node (node (lf 1409359877) (lf 963865987970154542) (lf 1409359877) (lf 1409359877)) (node (lf 3288719405) (lf 9372026971011221946454) (lf 3288719405) (lf 3288719405)) (node (lf 16309215443) (lf 6789149491433807593480) (lf 16309215443) (lf 16309215443)) (node (lf 7986913385) (lf 9002893914660080746552) (lf 7986913385) (lf 7986913385))) (node (node (lf 918828892453707908) (lf 1144014371380248630) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93696104730989123407855638) (lf 1062934733740933134) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056403) (lf 8707836057283482812428) (lf 2056403) (lf 2056403)) (node (lf 3490079) (lf 1153055660864077932) (lf 3490079) (lf 3490079))) (node (node (lf 972861642219094152) (lf 1080987067414872108) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12685058205) (lf 891803996086911014) (lf 12685058205) (lf 12685058205)) (node (lf 7047274567) (lf 8560262109091584475156) (lf 7047274567) (lf 7047274567)) (lf 3359091)) (node (node (lf 3154485291) (lf 900819986669961270) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745161) (lf 1130522267014070342) (lf 57730333745161) (lf 57730333745161)) (node (lf 1974385) (lf 8707655927592038826022) (lf 1974385) (lf 1974385)) (lf 105565197197364))) (node (node (node (lf 1105927) (lf 109961364013128) (lf 1105927) (lf 1105927)) (node (lf 131954281685166) (lf 1130504670667014152) (lf 131954281685166) (lf 131954281685166)) (node (lf 65426780905495) (lf 7305793433487435923464) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056435) (lf 9076897063737167347768) (lf 2056435) (lf 2056435))) (node (node (lf 1225005487863463944) (lf 123158993797196) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 9076653869361651925142) (lf 1130534358286712852) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843423) (lf 6789149494732342476814) (lf 1843423) (lf 1843423)) (lf 3424567)) (node (node (lf 319523) (lf 7896107279136445759534) (lf 319523) (lf 319523)) (node (lf 141300197744825) (lf 1130504673351368752) (lf 141300197744825) (lf 141300197744825)) (node (lf 7584161865) (lf 8707908120375079010326) (lf 7584161865) (lf 7584161865)) (lf 3408255)) (node (node (lf 90673421184014633310388236) (lf 109964048367688) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15638143177) (lf 1130538760896692312) (lf 15638143177) (lf 15638143177)) (node (lf 16175194289) (lf 8560262118987189125158) (lf 16175194289) (lf 16175194289)) (lf 1144014371850010678))) (node (node (node (lf 13355835527) (lf 1144031963297857622) (lf 13355835527) (lf 13355835527)) (node (lf 64324987297813) (lf 1130538755527983112) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061472918) (lf 9003056017858387312648) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445881521099734106334) (lf 1153055658179723332) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 99516339658901) (lf 8855220876281263800364) (lf 99516339658901) (lf 99516339658901)) (node (lf 105565532881048) (lf 1130537656955863062) (lf 105565532881048) (lf 105565532881048)) (node (lf 1876131) (lf 1153022669206519822) (lf 1876131) (lf 1876131)) (lf 3211591)) (node (node (lf 3691372583) (lf 1008906384169156660) (lf 3691372583) (lf 3691372583)) (node (lf 1663171) (lf 140754334122032) (lf 1663171) (lf 1663171)) (node (lf 7584194637) (lf 9002803831672416895012) (lf 7584194637) (lf 7584194637)) (lf 98966986522676)) (node (node (lf 6936768500368374268044) (lf 1144046259633373296) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249124504285601153036) (lf 1108015261108060268) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577880243) (lf 7305793455477668479024) (lf 16577880243) (lf 16577880243)) (lf 1080976073842098252)))) (node (node (node (node (lf 1597573) (lf 15033663640) (lf 1597573) (lf 1597573)) (node (lf 97318524477583) (lf 8855401037858544992332) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679561) (lf 8559928836122088685576) (lf 1679561) (lf 1679561)) (node (lf 140204310421719) (lf 9076843016143592292400) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1155085) (lf 900818891990171700) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424645268) (lf 140754333827084) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 680011) (lf 1153018271025725452) (lf 680011) (lf 680011)) (node (lf 3449251) (lf 1153056759033544792) (lf 3449251) (lf 3449251))) (node (node (lf 963870386017198214) (lf 1008916279237083180) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1400987) (lf 1130534359360454692) (lf 1400987) (lf 1400987)) (node (lf 16443580645) (lf 1153056754067488782) (lf 16443580645) (lf 16443580645)) (lf 3195235)) (node (node (lf 3825606693) (lf 123157382594612) (lf 3825606693) (lf 3825606693)) (node (lf 14430036103) (lf 1130531062973005892) (lf 14430036103) (lf 14430036103)) (node (lf 13503584176538450182190) (lf 9003056033251550101540) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 1080971124496269356))) (node (node (node (lf 4630683653) (lf 1080962876816883764) (lf 4630683653) (lf 4630683653)) (node (lf 7583703087) (lf 698136016694919176) (lf 7583703087) (lf 7583703087)) (node (lf 48933972254741) (lf 6789194527430081380360) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986815033) (lf 9002902921859335503928) (lf 7986815033) (lf 7986815033))) (node (node (lf 11745222791) (lf 117660630351958) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957927) (lf 140747891392526) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956932425629850) (lf 8781713105571002810380) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3457321)) (node (node (lf 1286299) (lf 7379508373079091216430) (lf 1286299) (lf 1286299)) (node (lf 516151) (lf 1044926383417786406) (lf 516151) (lf 516151)) (node (lf 6912794663) (lf 6494001593950499291158) (lf 6912794663) (lf 6912794663)) (lf 3449251)) (node (node (lf 15772000427) (lf 918834385179476022) (lf 15772000427) (lf 15772000427)) (node (lf 14564270279) (lf 1130533262130511942) (lf 14564270279) (lf 14564270279)) (node (lf 62129722695729) (lf 7231952430489609371686) (lf 62129722695729) (lf 62129722695729)) (lf 123157383241780))) (node (node (node (lf 4764803079) (lf 1144024266716463176) (lf 4764803079) (lf 4764803079)) (node (lf 12282405043) (lf 1130512367248523272) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748119) (lf 9002893888271801679880) (lf 119311441748119) (lf 119311441748119)) (node (lf 208914994790460) (lf 8707755023276515573828) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 14161191059) (lf 131951865233492) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 140754333892628) (lf 1515577) (lf 1515577)) (node (lf 2089183) (lf 1153012773601722382) (lf 2089183) (lf 2089183)) (lf 3359035)) (node (node (lf 1466531) (lf 7896125293534955274286) (lf 1466531) (lf 1466531)) (node (lf 141300197728433) (lf 1130512369932877872) (lf 141300197728433) (lf 141300197728433)) (node (lf 1080992019110461640) (lf 6789149506826970382372) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3539327)) (node (node (lf 97318390292645) (lf 1144024269400817736) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262138234951729288) (lf 1130533264412213352) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 17248952557) (lf 9076843010646034153510) (lf 17248952557) (lf 17248952557)) (lf 109964250579016))) (node (node (node (lf 1122313) (lf 783720903631814700) (lf 1122313) (lf 1122313)) (node (lf 93091568025198314593222676) (lf 698139315498287116) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973401685) (lf 1153051256106614792) (lf 5973401685) (lf 5973401685)) (node (lf 9408965512754617893054) (lf 1153040265150922822) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 702645114753925252) (lf 810742496564248620) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 516147) (lf 747687708499165220) (lf 516147) (lf 516147)) (node (lf 1892515) (lf 8707745986390446866446) (lf 1892515) (lf 1892515)) (lf 3457357)) (node (node (lf 127005338427527) (lf 918839889180065844) (lf 127005338427527) (lf 127005338427527)) (node (lf 97926090784102505085681668) (lf 1130512370469748792) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 110016382146554406048989228) (lf 7305739405685070168100) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 13087506516)) (node (node (lf 8707709974640019669132) (lf 8855355999663247949896) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15906480325) (lf 1130537662861443182) (lf 15906480325) (lf 15906480325)) (node (lf 7852679253) (lf 9002893910262034235440) (lf 7852679253) (lf 7852679253)) (lf 131952334995540)))) (node (node (node (node (lf 1597575) (lf 900814493675225132) (lf 1597575) (lf 1597575)) (node (lf 131403384938639) (lf 9372026965513663807564) (lf 131403384938639) (lf 131403384938639)) (node (lf 1974473) (lf 8707538817509052563464) (lf 1974473) (lf 1974473)) (node (lf 140204310192311) (lf 1153051258790969392) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 95118293049477) (lf 1080962877085319220) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339772698647) (lf 747682759824424974) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810635) (lf 1153022669072302092) (lf 1810635) (lf 1810635)) (node (lf 3195157) (lf 9076870068527682142312) (lf 3195157) (lf 3195157))) (node (node (lf 101715094462601) (lf 1008918478260371500) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548349) (lf 140748495478820) (lf 1548349) (lf 1548349)) (node (lf 15906676933) (lf 8707655917696434176020) (lf 15906676933) (lf 15906676933)) (lf 3309933)) (node (node (lf 7046897701) (lf 8855401024664405458996) (lf 7046897701) (lf 7046897701)) (node (lf 57729259987013) (lf 1130534361507938372) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114734831) (lf 9076861023945032040484) (lf 17114734831) (lf 17114734831)) (lf 105564794544174))) (node (node (node (lf 11074084997) (lf 1080963976328511542) (lf 11074084997) (lf 11074084997)) (node (lf 7583703085) (lf 1130485978969063432) (lf 7583703085) (lf 7583703085)) (node (lf 102762089264516544363790356) (lf 8560081958509419560968) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852466233) (lf 8707908139066776682552) (lf 7852466233) (lf 7852466233))) (node (node (lf 3288457229) (lf 918844285615964232) (lf 3288457229) (lf 3288457229)) (node (lf 101717107859607) (lf 1130494775867523092) (lf 101717107859607) (lf 101717107859607)) (node (lf 761933) (lf 6124994650483552600078) (lf 761933) (lf 761933)) (lf 3457325)) (node (node (lf 846763051944411276) (lf 7379517380278345973806) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1040447) (lf 1071947981182058534) (lf 1040447) (lf 1040447)) (node (lf 15638257831) (lf 8560081966206000955414) (lf 15638257831) (lf 15638257831)) (lf 3391869)) (node (node (lf 1417261) (lf 1080963973643927606) (lf 1417261) (lf 1417261)) (node (lf 119310502125705) (lf 140754334302278) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507192107241) (lf 8707691956389057855526) (lf 132507192107241) (lf 132507192107241)) (lf 1144021519816441908))) (node (node (node (lf 4764917767) (lf 1080976070956417100) (lf 4764917767) (lf 4764917767)) (node (lf 16308953267) (lf 1130531058946473992) (lf 16308953267) (lf 16308953267)) (node (lf 135804250415255) (lf 8707754990291166740488) (lf 135804250415255) (lf 135804250415255)) (node (lf 2089087) (lf 9002983993249698086980) (lf 2089087) (lf 2089087))) (node (node (lf 1220629) (lf 1144031963566293078) (lf 1220629) (lf 1220629)) (node (lf 466997) (lf 792718756635082774) (lf 466997) (lf 466997)) (node (lf 17248821469) (lf 8707655914397899292686) (lf 17248821469) (lf 17248821469)) (lf 3522875)) (node (node (lf 88255274414894044026257412) (lf 1008923975952810030) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231151800) (lf 1130531061630828592) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131957033582792) (lf 8707610890496253411364) (lf 131957033582792) (lf 131957033582792)) (lf 12886237336)) (node (node (lf 130303739125901) (lf 1080976073640771660) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758980235) (lf 1108013062084804712) (lf 13758980235) (lf 13758980235)) (node (lf 141303419314353) (lf 9076897053841562697766) (lf 141303419314353) (lf 141303419314353)) (lf 15033958563))) (node (node (node (lf 83572078723204) (lf 900814493943660588) (lf 83572078723204) (lf 83572078723204)) (node (lf 103916265447589) (lf 792718755963994124) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709622509769) (lf 6051171644292049518604) (lf 123709622509769) (lf 123709622509769)) (node (lf 141303419248833) (lf 1153049061244076102) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 5838921751) (lf 7379517379178834346028) (lf 5838921751) (lf 5838921751)) (node (lf 1564861) (lf 828752501791981604) (lf 1564861) (lf 1564861)) (node (lf 1990851) (lf 8560262105793049591822) (lf 1990851) (lf 1990851)) (lf 3424597)) (node (node (lf 1035927981061849222) (lf 1080969475765698612) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1026932878649893058) (lf 1130531062167699512) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 132507057823917) (lf 8781478931584518651940) (lf 132507057823917) (lf 132507057823917)) (lf 131952335356016)) (node (node (lf 61026184060967) (lf 1080973869248577608) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886822541) (lf 140753864188020) (lf 130305886822541) (lf 130305886822541)) (node (lf 7852433461) (lf 8560181059691454447664) (lf 7852433461) (lf 7852433461)) (lf 131956429054064)))) (node (node (node (node (lf 1335443) (lf 1080958478770372652) (lf 1335443) (lf 1335443)) (node (lf 8781505959783715651726) (lf 139653010145364) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16175079629) (lf 8560027915313891016712) (lf 16175079629) (lf 16175079629)) (node (lf 1144050111280234678) (lf 1153056756349190192) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 774704907278172292) (lf 918834390011314230) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 65424633258023) (lf 1130512367651176462) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827019) (lf 7969885229540465754124) (lf 1827019) (lf 1827019)) (node (lf 3359007) (lf 1153056760107286632) (lf 3359007) (lf 3359007))) (node (node (lf 119307280490633) (lf 1080958476085788716) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953559221) (lf 828753601303609382) (lf 12953559221) (lf 12953559221)) (node (lf 15369543845) (lf 7305739396888977145876) (lf 15369543845) (lf 15369543845)) (lf 3375473)) (node (node (lf 7046832137) (lf 9372026952319524274228) (lf 7046832137) (lf 7046832137)) (node (lf 57729259986953) (lf 1130538759554515012) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114718439) (lf 1153056755543883812) (lf 17114718439) (lf 17114718439)) (lf 123158389964846))) (node (node (node (lf 13221601413) (lf 117660630319190) (lf 13221601413) (lf 13221601413)) (node (lf 132504104607919) (lf 1130494775062216712) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761367) (lf 8560117987306438590472) (lf 1761367) (lf 1761367)) (node (lf 1693418338862694456) (lf 9003074058645175894072) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 106505) (lf 1080973872201597000) (lf 106505) (lf 106505)) (node (lf 135802505322663) (lf 1130522263658627092) (lf 135802505322663) (lf 135802505322663)) (node (lf 8523604055) (lf 8560027918612425900046) (lf 8523604055) (lf 8523604055)) (lf 3375413)) (node (node (lf 8117414155484147122316) (lf 105564793897006) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292335) (lf 1130538757541249062) (lf 12819292335) (lf 12819292335)) (node (lf 16577781959) (lf 8560117995003019984918) (lf 16577781959) (lf 16577781959)) (lf 3506557)) (node (node (lf 59926672416781) (lf 1080987068085960758) (lf 59926672416781) (lf 59926672416781)) (node (lf 13490495625) (lf 1130533263338471512) (lf 13490495625) (lf 13490495625)) (node (lf 141303419363561) (lf 1153022670817132582) (lf 141303419363561) (lf 141303419363561)) (lf 963870386754863158))) (node (node (node (lf 11208302727) (lf 131951596798036) (lf 11208302727) (lf 11208302727)) (node (lf 29140480991253) (lf 1130534357481406472) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061571270) (lf 8707836055084459556872) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14093884494345342271550) (lf 9003056050843736145988) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 86321931657363) (lf 864786797509853228) (lf 86321931657363) (lf 86321931657363)) (node (lf 106115288703129) (lf 1130522263792844822) (lf 106115288703129) (lf 106115288703129)) (node (lf 1892581) (lf 8560117990604973473806) (lf 1892581) (lf 1892581)) (lf 3195205)) (node (node (lf 1026915284114751620) (lf 864791196093300788) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 565315) (lf 1130537658700693552) (lf 565315) (lf 565315)) (node (lf 15906726091) (lf 6789194542823244169252) (lf 15906726091) (lf 15906726091)) (lf 139648916717694)) (node (node (lf 103915728511117) (lf 123159665180758) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928551710789) (lf 1071986464089030764) (lf 59928551710789) (lf 59928551710789)) (node (lf 13651122103080490516530) (lf 8560118009296671146032) (lf 13651122103080490516530) (lf 13651122103080490516530)) (lf 963880282359513160))) (node (node (node (lf 109961364447366) (lf 123156846313516) (lf 109961364447366) (lf 109961364447366)) (node (lf 134702591025301) (lf 972862741059141644) (lf 134702591025301) (lf 134702591025301)) (node (lf 123159866687688) (lf 6493992581253686394892) (lf 123159866687688) (lf 123159866687688)) (node (lf 1157564758318907584) (lf 8707908156658962727000) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 100615582834823) (lf 900825490133680172) (lf 100615582834823) (lf 100615582834823)) (node (lf 2056381) (lf 1130512369127571492) (lf 2056381) (lf 2056381)) (node (lf 7315726437) (lf 1153040261392826382) (lf 7315726437) (lf 7315726437)) (lf 3490135)) (node (node (lf 2617548809) (lf 1008916279773954100) (lf 2617548809) (lf 2617548809)) (node (lf 1026932878448541828) (lf 1130537659237564472) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1080994218402152620) (lf 8560172045895129923620) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 810742501865848876)) (node (node (lf 91276186993368266130636814) (lf 1080987069293920328) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1958091) (lf 8559919828922833928200) (lf 1958091) (lf 1958091)) (node (lf 134706416615604) (lf 1153030368069730352) (lf 134706416615604) (lf 134706416615604)) (lf 1144046257687216240))))) (node (node (node (node (node (lf 1138821) (lf 112160656261196) (lf 1138821) (lf 1138821)) (node (lf 97318524510375) (lf 1080976068271833164) (lf 97318524510375) (lf 97318524510375)) (node (lf 1958031) (lf 6493893499862860808200) (lf 1958031) (lf 1958031)) (node (lf 8523800631) (lf 1153040263674527792) (lf 8523800631) (lf 8523800631))) (node (node (lf 13624254603) (lf 963865988238589998) (lf 13624254603) (lf 13624254603)) (node (lf 9002857885867424759956) (lf 1098963530625744908) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761939) (lf 8707655913298387664908) (lf 761939) (lf 761939)) (node (lf 3195139) (lf 1153051261475323992) (lf 3195139) (lf 3195139))) (node (node (lf 963853893275631750) (lf 1144019870012129324) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1466539) (lf 1062939682415673380) (lf 1466539) (lf 1466539)) (node (lf 7852564549) (lf 9003074035555431710734) (lf 7852564549) (lf 7852564549)) (lf 3318163)) (node (node (lf 3825524745) (lf 8855355988668131672116) (lf 3825524745) (lf 3825524745)) (node (lf 14430052551) (lf 972885282054144068) (lf 14430052551) (lf 14430052551)) (node (lf 1957999) (lf 8707836070477622345764) (lf 1957999) (lf 1957999)) (lf 123156846370860))) (node (node (node (lf 4630585349) (lf 123156980498478) (lf 4630585349) (lf 4630585349)) (node (lf 3288719405) (lf 1144046261780856944) (lf 3288719405) (lf 3288719405)) (node (lf 14430134419) (lf 8560036922513145774088) (lf 14430134419) (lf 14430134419)) (node (lf 7986913369) (lf 9076680890955053170744) (lf 7986913369) (lf 7986913369))) (node (node (lf 1171471) (lf 109964048957512) (lf 1171471) (lf 1171471)) (node (lf 93696104703966975552176150) (lf 1071941932995690510) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728667) (lf 9002983962463372509196) (lf 1728667) (lf 1728667)) (node (lf 3309861) (lf 1153056760912593012) (lf 3309861) (lf 3309861))) (node (node (lf 972878684850667668) (lf 1144037462198173740) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12684992669) (lf 1130512369261789222) (lf 12684992669) (lf 12684992669)) (node (lf 7047274535) (lf 9076770943156391444500) (lf 7047274535) (lf 7047274535)) (lf 3375481)) (node (node (lf 7181017131) (lf 1008916279908171830) (lf 7181017131) (lf 7181017131)) (node (lf 13490512069) (lf 1044943975603830854) (lf 13490512069) (lf 13490512069)) (node (lf 62129856946281) (lf 9002803832771928522790) (lf 62129856946281) (lf 62129856946281)) (lf 98966985932852))) (node (node (node (lf 1006706695) (lf 963880281621315656) (lf 1006706695) (lf 1006706695)) (node (lf 131954281685164) (lf 882790748243132424) (lf 131954281685164) (lf 131954281685164)) (node (lf 103367511432038939215151126) (lf 7969876220142187741192) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056427) (lf 1153055657374416952) (lf 2056427) (lf 2056427))) (node (node (lf 1543675923) (lf 1080976071224852556) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 1130537656821645332) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17114603743) (lf 8560036925811680657422) (lf 17114603743) (lf 17114603743)) (lf 3473719)) (node (node (lf 1351843) (lf 1008916279371300910) (lf 1351843) (lf 1351843)) (node (lf 141300197744817) (lf 882802294390292528) (lf 141300197744817) (lf 141300197744817)) (node (lf 925801) (lf 9076843001849941131286) (lf 925801) (lf 925801)) (lf 3441023)) (node (node (lf 90673421238059478307651596) (lf 963880284305670216) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564270217) (lf 140751985139800) (lf 14564270217) (lf 14564270217)) (node (lf 141303419347177) (lf 9076770953051996094502) (lf 141303419347177) (lf 141303419347177)) (lf 109964048269347))) (node (node (node (lf 11208417415) (lf 131956428963952) (lf 11208417415) (lf 11208417415)) (node (lf 93089501971846011145191444) (lf 140747891343368) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798001593970114710) (lf 1153049057083326472) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099734106302) (lf 8560262136579375169606) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 99516071190661) (lf 864790096044785708) (lf 99516071190661) (lf 99516071190661)) (node (lf 516157) (lf 1107970730551590934) (lf 516157) (lf 516157)) (node (lf 1925351) (lf 7305793436785970806798) (lf 1925351) (lf 1925351)) (lf 3260743)) (node (node (lf 88859811120685952352403462) (lf 8855256909476329340980) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728707) (lf 882806692436803640) (lf 1728707) (lf 1728707)) (node (lf 7584194605) (lf 9076590807967389319204) (lf 7584194605) (lf 7584194605)) (lf 12886237340)) (node (node (lf 8707709976289488486564) (lf 918844280784126024) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124504285601103884) (lf 1130538762238869612) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16309182643) (lf 7969876242132420296752) (lf 16309182643) (lf 16309182643)) (lf 117653516222499)))) (node (node (node (node (lf 1138823) (lf 131951865561200) (lf 1138823) (lf 1138823)) (node (lf 131403519221927) (lf 9371909871923351961676) (lf 131403519221927) (lf 131403519221927)) (node (lf 1843405) (lf 8707502788712033533960) (lf 1843405) (lf 1843405)) (node (lf 140204310421687) (lf 1153049059767681072) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 5167751181) (lf 98966516170804) (lf 5167751181) (lf 5167751181)) (node (lf 1499191) (lf 698139315632504846) (lf 1499191) (lf 1499191)) (node (lf 1558297154291384394) (lf 7969822179145682452492) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3482023) (lf 9003074085033454960744) (lf 3482023) (lf 3482023))) (node (node (lf 963870385950048390) (lf 8855337969871575646252) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056363) (lf 1130537657895387172) (lf 2056363) (lf 2056363)) (node (lf 15638241477) (lf 7231862348601457147924) (lf 15638241477) (lf 15638241477)) (lf 3309923)) (node (node (lf 3288637449) (lf 1080962874132299828) (lf 3288637449) (lf 3288637449)) (node (lf 8486466154191170060422) (lf 1062957274601717828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140203907735787) (lf 9076843009546522525732) (lf 140203907735787) (lf 140203907735787)) (lf 1144008874291871788))) (node (node (node (lf 4630814725) (lf 900819991233364022) (lf 4630814725) (lf 4630814725)) (node (lf 7583703087) (lf 1130481580922486792) (lf 7583703087) (lf 7583703087)) (node (lf 64327403610133) (lf 7231916385199915925512) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986683961) (lf 8560262128882793775160) (lf 7986683961) (lf 7986683961))) (node (node (lf 95667109314694) (lf 15033958556) (lf 95667109314694) (lf 95667109314694)) (node (lf 135802102669491) (lf 140754333843470) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810525) (lf 9003074034455920082956) (lf 1810525) (lf 1810525)) (lf 3375405)) (node (node (lf 1269907) (lf 810743596075876398) (lf 1269907) (lf 1269907)) (node (lf 8523341879) (lf 1130531060959739942) (lf 8523341879) (lf 8523341879)) (node (lf 16040927463) (lf 6789194535126662774806) (lf 16040927463) (lf 16040927463)) (lf 3187075)) (node (node (lf 11745452171) (lf 1008918478931460150) (lf 11745452171) (lf 11745452171)) (node (lf 15638012103) (lf 1130534361642156102) (lf 15638012103) (lf 15638012103)) (node (lf 1657386792662171696) (lf 7305739406784581795878) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 123158390014004))) (node (node (node (lf 1543626759) (lf 112160387268684) (lf 1543626759) (lf 1543626759)) (node (lf 12148170899) (lf 972862740790706184) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881991) (lf 1153029265873731592) (lf 122610110881991) (lf 122610110881991)) (node (lf 208914994659388) (lf 1153030369411907652) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 14161207443) (lf 139648446742612) (lf 14161207443) (lf 14161207443)) (node (lf 3825655861) (lf 738675561106538518) (lf 3825655861) (lf 3825655861)) (node (lf 15101321433) (lf 6789194530728616263694) (lf 15101321433) (lf 15101321433)) (lf 3391803)) (node (node (lf 1351717) (lf 1008918478394589230) (lf 1351717) (lf 1351717)) (node (lf 141300197695665) (lf 972874286937866288) (lf 141300197695665) (lf 141300197695665)) (node (lf 131957033582820) (lf 7305658340891777351716) (lf 131957033582820) (lf 131957033582820)) (lf 10940022936)) (node (node (lf 97318390292621) (lf 112163071623244) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 1130534363923857512) (lf 1663051) (lf 1663051)) (node (lf 141303419347121) (lf 1153049059096592422) (lf 141303419347121) (lf 141303419347121)) (lf 112163072270412))) (node (node (node (lf 598025) (lf 810742501396086828) (lf 598025) (lf 598025)) (node (lf 101716973740197) (lf 698140415009931276) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973401673) (lf 9076897037348888281096) (lf 5973401673) (lf 5973401673)) (node (lf 141304358904033) (lf 8707908146763358076998) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 810731505810817156) (lf 1008905284120641580) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 516139) (lf 1130494776941264932) (lf 516139) (lf 516139)) (node (lf 1990891) (lf 7969885230639977381902) (lf 1990891) (lf 1990891)) (lf 3490125)) (node (node (lf 819750800901554310) (lf 105565196550196) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 97926681079912863791333380) (lf 972878684984377400) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132507057873101) (lf 7969822192339821985828) (lf 132507057873101) (lf 132507057873101)) (lf 117658213859363)) (node (node (lf 8707709976289488437388) (lf 9371864833728054919240) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758931085) (lf 1108016360619688046) (lf 13758931085) (lf 13758931085)) (node (lf 958549) (lf 9076680886557006659632) (lf 958549) (lf 958549)) (lf 139651063988308)))) (node (node (node (node (lf 1204363) (lf 94568201224236) (lf 1204363) (lf 1204363)) (node (lf 7010555477762724118670) (lf 123159664312404) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1974497) (lf 6125057697579801018376) (lf 1974497) (lf 1974497)) (node (lf 135805189939383) (lf 1153052358302613552) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 112710479093893) (lf 1144013271868620852) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424767508519) (lf 792718756098211854) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056413) (lf 7305793435686459179020) (lf 2056413) (lf 2056413)) (node (lf 3277077) (lf 1153052362060709992) (lf 3277077) (lf 3277077))) (node (node (lf 119307280507017) (lf 8855355984270085161004) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094074925) (lf 140754334023716) (lf 4094074925) (lf 4094074925)) (node (lf 15906676901) (lf 9002803822876323872788) (lf 15906676901) (lf 15906676901)) (lf 3162479)) (node (node (lf 7046733833) (lf 9371909858729212428340) (lf 7046733833) (lf 7046733833)) (node (lf 40136939708425) (lf 1098986071620747332) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203907735727) (lf 1153051257985663012) (lf 140203907735727) (lf 140203907735727)) (lf 95668451049518))) (node (node (node (lf 13221568645) (lf 109964048924744) (lf 13221568645) (lf 13221568645)) (node (lf 925745) (lf 738675560167014408) (lf 925745) (lf 925745)) (node (lf 102762974726248130400632852) (lf 8707655911099364409352) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7047159865) (lf 8781695115361749106744) (lf 7047159865) (lf 7047159865))) (node (node (lf 122889) (lf 109961632448584) (lf 122889) (lf 122889)) (node (lf 135802102669479) (lf 792718756500865044) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305037) (lf 6125057700878335901710) (lf 15101305037) (lf 15101305037)) (lf 3359023)) (node (node (lf 990878240020267148) (lf 1008906383766503470) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575607) (lf 1130534359494672422) (lf 12953575607) (lf 12953575607)) (node (lf 16577847527) (lf 9002803823975835500566) (lf 16577847527) (lf 16577847527)) (lf 3416479)) (node (node (lf 26941055131685) (lf 1144014369366638646) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147913) (lf 1044953871208480856) (lf 128106595147913) (lf 128106595147913)) (node (lf 141303419363565) (lf 8781478932684030279718) (lf 141303419363565) (lf 141303419363565)) (lf 105565331415094))) (node (node (node (lf 4765048839) (lf 1144026465739718732) (lf 4765048839) (lf 4765048839)) (node (lf 16308920467) (lf 1062934733338279944) (lf 16308920467) (lf 16308920467)) (node (lf 118211661586583) (lf 9002902895471056437256) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884563640382) (lf 9076770969544670511172) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1243039678052057092) (lf 131956428996720) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 106115288719541) (lf 828747553654112278) (lf 106115288719541) (lf 106115288719541)) (node (lf 17248821465) (lf 9002803819577788989454) (lf 17248821465) (lf 17248821465)) (lf 3350935)) (node (node (lf 125906229502117) (lf 8855401021365870575662) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151792) (lf 1062946279485440048) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 131957033566408) (lf 9002758795676143108132) (lf 131957033566408) (lf 131957033566408)) (lf 15033720984)) (node (node (lf 103915728511141) (lf 15033958484) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925323) (lf 1130538761970434152) (lf 1925323) (lf 1925323)) (node (lf 16175145137) (lf 1153055656166457382) (lf 16175145137) (lf 16175145137)) (lf 15033983168))) (node (node (node (lf 900803497552822404) (lf 918828892453175340) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103916265447573) (lf 828747552983023628) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709622509721) (lf 8559928838321111941132) (lf 123709622509721) (lf 123709622509721)) (node (lf 141304291786976) (lf 9076861042636729712710) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 10256777044238822162438) (lf 819749695819005996) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548467) (lf 1130504672546062372) (lf 1548467) (lf 1548467)) (node (lf 1990819) (lf 8707836058382994440206) (lf 1990819) (lf 1990819)) (lf 3359063)) (node (node (lf 8486322024707295297670) (lf 1144019870549000244) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 918844288368394372) (lf 1062950677531951160) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 132507057627309) (lf 9002839860469435924516) (lf 132507057627309) (lf 132507057627309)) (lf 139648916750462)) (node (node (lf 61026184060943) (lf 1144024264971288648) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306960629901) (lf 140754334679156) (lf 130306960629901) (lf 130306960629901)) (node (lf 16443654372) (lf 8707755012281399296048) (lf 16443654372) (lf 16443654372)) (lf 131956429316208)))) (node (node (node (node (lf 1597587) (lf 900815593186852910) (lf 1597587) (lf 1597587)) (node (lf 8781505959783715618958) (lf 1144046255204073556) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16175079625) (lf 8707601867903835865096) (lf 16175079625) (lf 16175079625)) (node (lf 1112522164304265398) (lf 7305793459875714990136) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 918820095354028164) (lf 100066027798582) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 65424633159703) (lf 972862741193359374) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056415) (lf 8560181039900245147660) (lf 2056415) (lf 2056415)) (node (lf 3408159) (lf 9076870070726705397868) (lf 3408159) (lf 3408159))) (node (node (lf 119309428007061) (lf 1144008871808499756) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953559213) (lf 1130504672680280102) (lf 12953559213) (lf 12953559213)) (node (lf 9003074085041038983332) (lf 7969822183543728963604) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408241)) (node (node (lf 7046897673) (lf 900825490804768822) (lf 7046897673) (lf 7046897673)) (node (lf 57730333745221) (lf 140750642962500) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911023) (lf 6789194543922755797030) (lf 16040911023) (lf 16040911023)) (lf 1080959579020197934))) (node (node (node (lf 11074183301) (lf 15033958552) (lf 11074183301) (lf 11074183301)) (node (lf 132504104607917) (lf 792718755695558664) (lf 132504104607917) (lf 132504104607917)) (node (lf 65426915254343) (lf 8707691939896383438856) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693418338057388088) (lf 9076861034940148318264) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 3288440841) (lf 1144024266984898632) (lf 3288440841) (lf 3288440841)) (node (lf 135801968320663) (lf 1044920335634071572) (lf 135801968320663) (lf 135801968320663)) (node (lf 778327) (lf 9002749776382260445198) (lf 778327) (lf 778327)) (lf 3391797)) (node (node (lf 188431) (lf 123158188638254) (lf 188431) (lf 188431)) (node (lf 17114325175) (lf 140748629696550) (lf 17114325175) (lf 17114325175)) (node (lf 16577781927) (lf 9002839852772854530070) (lf 16577781927) (lf 16577781927)) (lf 3539325)) (node (node (lf 59926403915789) (lf 1144037462869262390) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906181) (lf 1071975468972752984) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175194345) (lf 7305793449980110340134) (lf 16175194345) (lf 16175194345)) (lf 123157517459510))) (node (node (node (lf 13355786375) (lf 139648178307156) (lf 13355786375) (lf 13355786375)) (node (lf 64324987412517) (lf 1098963530357309448) (lf 64324987412517) (lf 64324987412517)) (node (lf 8191327264458147414166) (lf 9002983960264349253640) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304358953199) (lf 1153049061109858372) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 99516071190675) (lf 7527055302971760164908) (lf 99516071190675) (lf 99516071190675)) (node (lf 105565532897460) (lf 1044920335768289302) (lf 105565532897460) (lf 105565532897460)) (node (lf 1925349) (lf 8707691943194918322190) (lf 1925349) (lf 1925349)) (lf 3260741)) (node (node (lf 1026919682161262724) (lf 7379517383576880857140) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 581699) (lf 1107982275759226928) (lf 581699) (lf 581699)) (node (lf 15906726059) (lf 7969786163542802956324) (lf 15906726059) (lf 15906726059)) (lf 94568940011564)) (node (node (lf 130304007577741) (lf 1080981571198910550) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551661581) (lf 1130534364192292972) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577896691) (lf 9002839867066505691184) (lf 16577896691) (lf 16577896691)) (lf 123158725681224))) (node (node (node (lf 109961364447364) (lf 1080958479038808108) (lf 109961364447364) (lf 109961364447364)) (node (lf 103915996881045) (lf 1044920335097200652) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159866687640) (lf 9002749775282748817420) (lf 123159866687640) (lf 123159866687640)) (node (lf 1157564758318907584) (lf 9003056061838852423768) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 118207768879239) (lf 105564659679276) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564851) (lf 972867689868099620) (lf 1564851) (lf 1564851)) (node (lf 7852597349) (lf 8707908115977032499214) (lf 7852597349) (lf 7852597349)) (lf 3211609)) (node (node (lf 7046750245) (lf 8855337974269622157364) (lf 7046750245) (lf 7046750245)) (node (lf 1630279) (lf 1130538758749208632) (lf 1630279) (lf 1630279)) (node (lf 8855504637150434525356) (lf 7969885242734605287460) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 819749701120606252)) (node (node (lf 91277957943850287122169894) (lf 1144037464077221960) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1663119) (lf 8707493781512778776584) (lf 1663119) (lf 1663119)) (node (lf 134706416615604) (lf 8560262124484747264048) (lf 134706416615604) (lf 134706416615604)) (lf 94568470216748))))))
set_option maxRecDepth 524288 in
private def p26243 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdea366c7430d9a0bca7ecc33b0ce20d5a06cc0c7085a00b406c438186be0e027ebc11d1fab00cc03b4fd389ce15ea7e8c1491e053f3e088807a9f9b00cc03a4fcb8b7a3d1a06bc02b018e10b406b4fc986c20dea7d7c5310a9d16462a784f90362164410e46dd8dba1cc402b8fae9f8f0cdc16082f706a13e961e18fa48d3300b421680c706e203dc36d872f0d31042e15c810a9f8b07c42c5427784ee09c4189456d8ab215b2159c2af05663e527e1c20d1e513f0627584ed00413efe294858a9f7b14a41c14fbb89d217da7dcc34f0cf13ede08081289f6b01347cc4fb38b96153a15ec2bb057a0c4a7d8c7310e1a136a7d7c6e51ead3eb6285854e9f57156c2bf4fa9856e05d27cdc3611f353e9e2e3854e9f173e2c2bd4fa58a1e154a7d1c02708c93e8628685fc9f3701047cd4f9f8a6a3cba7cec14902e93e6e1df837a9f330d7c295843f07093e5e090807c8e17001400a870a9f2b07740e783129f273c143724f918c3a187c29b84889f1f13bc2d14f8d8afa3e2e27785f688cb0d74283842b06e1118e231849b08c93e2621683709f0b0d7402a8395088a3e0c7c280f68907120c1c3847e9e9714647a54f8786c21c2a7c2c69b0dcd3e0e295844507090b2629e805f071d0b1e16382ff05913e060188f689eff14342a94f7d89ea13a4229838e8e37002400281048d371c6c34d428d879601f2144c28d05ee0a227bdc4c9070e1172781c06b1e053c3e26685950cc93b261a08f0e821b0c6c4734109821a00440844601828e00ec0ac45fb8c0213842fd4585802e024c76445818b0a137c2c04f79878e13627bbc4b5011e3cf42b58f75838e3dce39d86b58e461ad27b7c51d02c133e62ad85a299b70cf41604c9389ee0082648ccf919b5323e7b78c8f192632427b8c4dd09be168a66dccdb19ba18c46704cf99ee218dc3198cf89ee333d431a8d009d8b3b141014f6f9ede329c3198ca29edf18dc31a8caa992718c46494f6d819203ba7b5c083015d3da604180a08c43190c33d461d8c3a13a431046a785e61a9c39943e786720f9a3a6c74d0dab0bcc36c86d48d8b1cb43624f678a6e197c30d4f6586c214641be4f638c36186415f845e9ec30ae422f413b825a04ea7afc083013d3cde098812d013d376e6ed8f368357052c0d580209ebb297c3138a4e9eb70ce41a84f59802613e27abc52d07070d7c1c1437586c20dd2719cf570c6618c47194f579c8a18dc7444f5586be015c1c24f53849a0c4a7a8c6290c4e38ba226c0cf089a10a23a0c7410e861bc27a7c1a9042d3d3639c86f58e5a1bd27a5c361078200dc1bd4f4989f219142f184ac9e8f14bc2a745e18bc217da353c7430d9905560a186a702a91cae39c863d0d1b1a343954f45845a05946d1436f86ba0dba371c72f0dc53d0e581817916593d0618c864c814b06a404480ae8147028c00380a49e7b0c6c2b586508913131c79e43e7835208e410e43e387c612241f34f3f896a159475b4f3d8c8619cc37ec33b0cd50d6e37e86a086b3051c01a851b04f6057a03fc35b05ea0d6203ec07f000a01f279dc05b00f91a2602083768d0f000c34486869e73021c1f580a09dcf08e47734f379bfe37743178e0c9bb73cdc6ed862d1c093cde31b862b1bc13cd61a0866c9e67143c1ba4f318a221542797c1491e5d3c6e1b18f1a9e5f0ad40ba4f2d858a09340784f2b8bae0ebc2aa4f29829214d40b94f278112084c0574f258a1a153a6e3c2550625340e6818dc50c5e3732681c6370c5a371a67dc24d0585338e7928d0319f618dc6714f259e4a33d43168cda9e4b18bc3158cdc8cdb190c336471786c21c5a791c361028e010c010471786fa10341bd46958e621a5222bc72f0e2d10061fd840108ae12b2790caa9154e12b278fc51d00860de2370c7070dc13c762eb82449e37114c1d6838e8417032c189408b8262022a103c20b040e0c4a380c71b0e013c66202840304393c5e09e8497062505de32181770a7614fc3364f158a7e05d2789c14902ed3aae25c8eaa9e2306a410e4eff825a3bfa787c643099a16843354f0d829215040bb4f0b86420d5a77ec12d1df93c2636f86978e361a5a783c5df0bed3c1639886dc9e0715040ba46f78e861bda358c7370d613c0637b87430e651bf634686fa8d931bf438486c89dff12ec77ec32102751a9e37087070d4d3bee18f8edc8dff1b7439886fe813712ec04d46678c86199a77cc16504093bde2f883190c9d3bd62a381511ac13bce2ad857c9de31c842d74eef8d821cb439c4eed8e821d0c35e4eeb835208622abc4dd0c3515562aa84dd0aad1c863a087430e391a3e34787209dd33ac43994ee7863e0d42772c2dd1d593b8e18382209dc3025c09d4edf829605341894edd835207aa76dc5470b611afe39b86be9db30d941b384ac9daf11b421184369dab108c2234eb59d6a16ca769c567038d3b462b386509d9f09340d4832306253b361928ecb81ca04e2764c13b026e0c940774ec784960a92385c51906f51a16342870b09b53b1675f865a9d8703f40944ec184063afe3a486bb8e461aea75ec341067219e275dc2030e3a1ade3a186b69d7303240104eb78b5e194475ac71f0e6b1cdc39a469d8e861a72759c74b0d4b1c243524eb18e861d02757c2f705853ab618e8350813704b404d8eab864e04ea09cc12d02713aa62b0830d0959) (q (ReplayFast.packedGroup 6 0x3a447958e768007035c68480031d0a0f1c81f40039e76374402e86951cc240bc694903b196200a406b8d0920023a7c0018e7700a21b94782842d1f120dc474884fb0a6a0f242eb8550a077035c6848f3b1ba2400474f80031cee01443728f0500ba40bc694803100f20f241e383bd1d223a1436c8e60828714740ae40039e76374402e8003196200c481d40039e7637447e8828f00ba40bc69480d71a12020401483b10e8601e403e843d006e00d40808e611b2a35241ae8143009e031c00180f6a05700dc1bb4f3ba0563a441e48f3aa05b07640ae4f3ba05a016c03c8f3b006a38fc0bd8d94a05b40b46a4502ba08240aa343c0c7010200a4343504780b6045403a468786be1a1c7815041878e4102822c03502b1410606b8d09207f01f408b903d827e3522769c02d06ba031c76980d8a05f00cc8168d4900b6044403a502d81ae1a6609f8d0881af016406b8e610d2b00dc1de807881af01648178391208238fc34c8dd1208a01d408d8121022a34a47428d490d2a1b9481e86df0d2e035c658902d1d220edc73b852d1e0540f68208e3f00b2411403a811b1a52048474286d9207e3a4234ad0411c7e01648228075022a35240908e85023634a481783911e0a1a5481e80d71961411634c8dd1205e0e44011803500663654694850902fe3a441e583b71d0a39dc21686dd06e11a668208e3f205e0e4402c8fc303de0834748854102de140473b828f056a352434c80752087001c057469980aa0d7408d81211a523a142208698a08340bc02c8be717ca41046ca8035207e3a440c48dd103de083426e816f02ba057c12681d7039a0c4c19b8415048940fe1e4902e81b7036c36f502f80b201f403c8023006a00cc0188d951a5232c4284902f207e38fc820c19502f63a447e18dd0a07f048479d8e851a9210b406b8f0906e140be02c8079006a365403e903f1d223f0c6e8817b1c7e04847428393205d40fe0ca839f1c7e048474240db8d2e036a81ec02d085a0db41b883db0a123e040ec8d94a0770ec403c503980b201d281bc20d015d40b6041803100b240b403a8d9503b21804050809d206b03941929033897604e2816c05902fe40b2818c3ef06ed40be2028e76a05b37441068f6aa0573a140bf81892053365471f83590c623a8a813c6810cee0d143364215842a14ec7894f51842a3d42781c0551e05409616d83508abf07542af901ea047093414150218a7e05ca0d8c1b109f1407e04281b2a03b14bc285901b8b6a153a6c2c1851b09406625d9008a02f07c412050158a623eb2809c33f062516ee0ef85bb048140462838370a01f0bd4165500d806e143c1bc500b8a62154a804c3210271401e0168464a00b00c403c500380ba01e27bbcf771ae235340c28d5c9f273e4c1c2500180ba3d8a7ffc5d50aa93ff602f87369ff7143c7e443d587aa022a57ecafb15fa12b2001c69b00053fe629c838e9fef045403d4ff58a2a0de27f7c5551f6719d403f4f83897204da7bbcf770312066c6a54f779ac206046a94f63841e3d4629d81729dc306246c24ed38d2e000a754c50b0a991d0e2a0838e8e6f14cc1c7472f8a7e3d8a396c31b1eed05de0a481768e4b191c754472386363b4a388c06300f11c3e01880748b8314bc2e0456d8b5215b2384c50b1f651c1e1af8f828e0718947a846ef89763b821b6c35d06d90dce1ae837282cf05140b3438586be0e1236cc39f1fdd1b2e36c86ca8ddb1c2437746e98e0e1ba2375c7230dd91ab639186ac8d231c8c34846c18e5a1b02247c737091d1a2e39b868a8da71cdc37545dd8e861772361c7430d851a0e39786828bbb1c942ee44db8e22136a368c70f09b5123e381848e85e71b4417946cf8da60bca345c6cf05e5000e34580028d071a0c0014f8d8a263e327dec4ef0af901460288fbc9efb01a47be428d82420a32164c36305913ed61cd8fb49edf051c7b7444d86ce1132787c6431e1d3d5e02b8f568d130d843444ee786723b9a37ec6430df93cce1b08f329e5f019c7974f1b80d23c6a798c5351e613c9e0318f269d5704b475540d3825e034a2f4c6450bd106ce0a581b28ccb190c33246698c8619a2335c6430cd505ce0a4817282e305240b84135825a04d209bc12d026d04f6096813c82c3051c0b0415f828e057a0adc14702b505760a3815c82df05240b7437786c20dda1bec36106f915863238560871f0d8c1c74259829a0962214c367085105660a3815886f30d841bc4f1580ce3c5279ac4cd1e691cc629e87309f3f019c7cf4fc380c63f0a786c06b1e193c7e1b08f1e9fe70c1c18082c29e77045479d41ef80ba0524106817283d307a417c81ee9fe303540934f89873e3e227f7c02d1f1109f613e85fa9d9f0cf476746d780ba3ea2355c6d70d553fb632f861c9fd70ab41894f1582920afc78a46878d0e1b927f4c4a308cd3f9e0a482b70a7e05c20bac14902ea05cc15682068b0b12ec2c24fa982923ea2379c7370de53e261ae85011f113c0e1af8f0286e30d741b84fe58a263c1a7f1c52507053f7e0a48fde9fc302ac0104f0388820e12382c149056e3c0a37dc48f0df61cb43824fdf856a3c0a7d4c53f1f513cd62d08f349fbb031c07b4fd582363f52398c36300d2116c1c7470d89b61c64398870c8b8317042a84fdb87a212b22b6c1bd0a0a0f7c2b64f9b8a1e3e6a1bdc361007a) (ReplayFast.packedGroup 6 0x1d2436286bb054204fc102471189820cd4156831f0136413425c813901c6037404880e50e22210c33a88051dce0b3416d884d105e1ee43a287470e6a1a3440f831912be181c3ddc5470c751ee619c81a90cb641742c387bb0f720f9c10c892d80c60082402c8430cea0ab425c831f0272039404d84c1100a0b6c496884d93524194426492d898224b42c489ec925b24b44a1893520ca41ea4f6c4c1066a196c3a287490e6a1aec4f64ef981523be24f6c82f103e0bac18c892d045e02a410149798b123bc2402c31f055a210c25c813901ca19d404d84c1066a20142c3865b0e8a1cd442689ed12f225ec41784b30aca192a4f6c82f0632207a426c9f513da25fc2588ef6900b0ab43888843209a024440280af00b2018426b8128900b04b426284b9063e0d441828ed9060204e4072904d012203740719055109a079c0af85fb0cea026c2888804909b0c7c25c813901ca17ec33a809b0af6142c402c805109a27d44bf894920a602a42fa8ce0900b20141158948900b17ec1168804a10711dc840c38d01fe118a82ac4ef09e60f5c010904108160e3421449e789c24152421c2ad0e2212e418f813900fe047c83e471189720c7c09c80e5209a038c04d8223047e08e40ec871120fa047c2aa85fb1086279a83ec4c509b1279e4bf89f50bea15542fd90531d36391c6cd8197023631c2388c223069e15542fd884d13ea414c4a485ef1c7235dc054819702fe338462187111b7121362fd884389820cd440280a90b12196c3a287490e6a1aec10182eb103e20be2f785f112f5207e326864f0aca12cc4f34805925a151c2f882d51c710ab618f907d10960ab411c881f06622014424812d0136413425c813910860acc42684c10b12196c3a284b50aca1cd484042b3863e190c19d84c70ce63e5433483550bca032c13882b304b10ab6424907d100a0c7c837884d09820cd4425812d0136210c25a856521021ccc758865b20ba161c2c4882f103e0cdc77381a90432155415683130a8e08dc5aa50818c9617bc422507f8d761b1a83ec417109141ee2598ef6a0f31ce434685470c8141de2b28ef19de2196a83ac6d307c941ce8328ef6a0e31d1439a8ef6a0df0cec3398356a0db12cc2f7864ea0d73ba432750698c7a419e3468746a0cb3ba482e446b86d611ac72b506386720d5a830c4b92011417e3058658a0bb0cbc30386588e7b14d40b846ed8dda1cf282dc51b02b5416639c868d0c81415e67a813f1a854156277857a9d5b0cdc16b8eaca0a70b544bf5051807e0562827c51102b5413625c8efca0970cdc16d8354a09300d40ae4ffd876e3ff2820c03901e204b409984ac9d73018475c503d8196096210ac063042940ee2df8550a02310c48084f5180c63d42012c025074234a281bc51d00860572818c03b02b940be1a383129b2b00fc6ca5029807a0dda803c51d00860df27fbc20d04813e2601f82811d3d3cee13d815e9d2314740218fc89c7f0fec227c44f089212b2709c03d20610dee28783bb06f537460208f869b2b1444684c27902bd32c6286854c98d70eec2a843d387a615825f3c5330aa1077612682c48367143c0bac3bf0aa5014e14782de8007000c6358be717ca014c00281b31d223424658803b1b2a05f40c781931ba2384c71f853502ea0d240ee85d7048d3c761e285549a13000c05e8c6a876714cc1d9855283670014003800318d6062c0ce81971ba2384c6ca803b1962000c63580b1206e3422029c053036632c226fc5350aa509d62eb855483c315040b941b3800631ac5f38be5016234240d98e910316067c0ce81971ba238fc7098d9500c608340b78173055a0ac426e815f02ba09d40e683128367000c6358be717ca06cc7098fc31ba205f40c38d951c7e14440af815d03ae0734137831304220d0c78e41b3800631ac5f38be50306063c6e88d9500c63cea029c00318d6014c6ca817d1ba2063c70981971d22064c71f8fc31a123e7c81e4053800631ac0f08e3f00a637440c58183036507860018c6b0332067c0d9ce131d22076434c4053800631ac5f38be500a6384c0ce8e910a2214d42a784150aa5014e02981d902ba180426e84df04de05d4103800f02e206cc158831280a709d40f0400380a6000c71f8ea3824235261e3807c8007000c7098d49031a36526a4cea30006384c5f38be51a9206046e84ea39d22000c0cd8e129d3f146c0af4e858922118273bc0fb01a5398602d8ff69a9300d402e8f3a8d3314440ae40538d32014a694c42d06e11a6602d80031c262f9c5f286991b2a00d48238e3f033606047c44699832205e40c68e911ba23e7c71f421380b601e20f0c1e102b1014e6a48699207632c40188d491d0a000c709805900f201d41c882131ba2014c74f8e77088214b41c286e51e0a060471f811b1a5205e48148d951d220d641e18ea3200e398274fc0031c260edc0c28e908427016481d8cb1006201e481780591ea23a7c81d8cb1006201e41c880831a923a140018be717ca01542208529070a1b9478290291d220f0c79d85351cc236540b98509005e0dbc10983db01423d7c81fc32703cd40ee00180c11c2540be1d88e76a053000c709819b032240a27c4ce911ba23cee29a85111f3a05cc0af8ecf02b93cae28e815e81af0c7c1a88029860207aa001cf3b1ba2017400186951cc24104742839f0726))) (q (q (ReplayFast.packedGroup 6 0xce44ff89a7128e25f4260884292bf1c9c4af8339068a27fc4d389470c0e0b4c11281651bc2367c4c0c53f02e1257e39383511dca0b344be831713fe269c2f884c1049605441348eed20b924467ec89fc91eb0694113872c91d3037445fc42701a522de02988b7117d08ce18b823311e922e6046808f117122fe48689f30ace0c6c842906c91733bfc4f548b7902a014c47488b7067619cc84590d70636159c44685f121663d0245bc053102a23a445b88bf064212e409c80e5130227dc06a83170bea432483648b780a620544748335098222dc16d88b9064212e409c872701ca088c2fd831b0ace20bc32687330e763ac434786590b4a103c2d985810c5a38f245cc81500a623a445b831b05b6130419a90670e663ac432c86030c0a22e423b8101210604a4485c127121300cc03c48b780a6205447488b7046a226c19084b9209a04e44d2808d01ca257c18b856709661944854873a91eb05440e548b780a62054474856711ea0c6c260881520ba1d1439a906d0c9a17c445b8321027203944bd48f58636130425790650ca123a643a8321097204e448480e301ca23a484588f51221212e26083350c16212a47ac4c1066a41ec3998eb120ba196447a86030c0a0b6c48584772106040403c8128a11712e41908139067619cc263908b06a9435e18e82dd06a94356031816ea1a7151c74b4d458e621d0c1614cff9a8a04fc67f5075a0ea1ce2868c5892199433e08082c4a19b0cd4260865aa1671ce439d86c10d6a0b5485950cb8d8209a2864c73907b31b04136c31702a20b54136408b87b2022a863c0e50269212628b815c902b014c40a884884e30c4c13880cb01dd3e3e2748f8ea18b12d43284ef584663bd23a6c60704961d3432c50c3819a42fe2f18428908b3dcc3284815902a0c6c85f8844a183179481e4845a0da211285fc5672109419e83688b68c7b18f48338658909703d432e8eb3028121264248417109542f626686fc84cf0c5c12582cf02a2099c35981caa17735a470a87118a2e056a367c165065a0bcc36786c50d761c4285cc16503f93bbe7778268a16f121432850b58ace0c6c2f8864d0e721cec36086b5216708cc0a881c321630bc413450af8ca234fe39d868f046634fa856c24b05a209a2855c339047a0d5a854c1510d6a072a853c15104d142962b584b50ca53cf625a8f3c8d671b0435941b785e206dc13450a388da17bc31e50a1884611b422350758dea10da812c16919b515d62ba857109f127be25e89ee8e4f0cdc812471f8e4e18fa245cef10b5e122c83a871e9a7f151c2d947cd84960b4483747c98b123cfa109c1270062084a156c23f1fb1014e1568053106e272445389c501360c9c3e687c90972424409c80d501ca25ac2fa90a1138e11dc07f812900b217ec16a8d3f027e3382850c9c3084617d4258846d086e1bd439c907aa13f108c2368605086e1d0432c4ed58a8e18e24cfc66f098e1bdc76a899f067e16543354ff181e63fc284ec5890cb5426e1268286a133092c2fa906ea12f130482e50918972424276ac46908ee271c4e284bf01ea182476a50919d5604e401c809101ba0082845c11f09b1014e1568053139141be18c908a80a70ab48378837114e424425c813901ca014a152c32d097e03d43048141054a425636286a0a12714ec0b85091851e0c8c16f508f9f621b92846c6070cb2419c31d506f855a20dc3e487cd133e0b644b588a713920c9c25c8eab012a024409c89c501ba046c2f9802120de15544e58547046e42340b485fb1c1631946e581d902fa3632846c9cb046e091449d8e0b186a02a47c48cd31ac2018c76d506f855a105c4e445998b32086276dc17d1b4527be3028658935717ec70548858e663bda388c2a1027e07f2159c1e50a2e057a156c2ad0e223b6c18f89ef2096250c4d5833b098e41bc1aa8669047e3f9c1598555117a226c442854702ca373a159c31f20de04b482684b9056604e24d5c2ad0e223b6c4f7831f117e12e409c80d501ca0c7c82589ab1302092c4fb85f5063212cc168908b84d61b0439c864e93df19cc33a8a01117e026c4fb89ef0bde12cc844c565210f192c842c73b20e71a3c831c547046e16ca76dc8bb013627fc19d8edb0ce2108282ac5651df33ad43254edb863e0d541ab82dd047e17ec2aa89fd0a8e20bc74d47bb81ca0a1a388c7bb0b4a1c4445d89ed813610824a1c31f0472418a3ddc7110f760ab249ac1651bad21360b282a28f77130419a831f117627f404d823f13e627ac25885ef0f763b9c1a88947066e02a44d3905d0c0e1d143a3874b0e6a1a34352907b028225f407980e5024e11a4169863c8f770b6c16e89a720e625f23dcc0d502711c462608335055a0c7c38887bb20961ee445e889b047e3ecc1ab82cd05ba0ce444688851087092c303816505461b143a3905c8f730c7c15687bb20961c4426083351136181c32c87490d761ee403f8ee7044622142c48ef88f730c7c825889b0b4a0b3416e888d0aaa092c2a382370f72383c11c8884903f130c23b84d88f771c442608335055a207c16d87bb0cb2181c44d47bb8e2219d4156881f05b60b7445e82cd0e8e1a3444d888d0c0e17c43dd481f8cea22f477384c1066a207c32d85891109207e40f85891009207e7738884900b1d24347822f1db51ee626083350b1208b40b2865b0e8e) (ReplayFast.packedGroup 6 0xc340f581f708ae1c4c0608a29006e00d401981b914e2064453f87150a5e0f242df8cb08e2b29b45388a7905f60c2447e4713817e115c3c1819d14fe14bc53f81f70016003417d830d03d60c0c0c1818f033229cc538871302e6144438a478383063d445394725831e2c0a38ac4ef0b2117a618484a71f5217a222bc1f70016003417d830d03d612ac25083030932129c39287830432115c0c7819d03321c54389c309094e29c453f8a770a2214d47d487128e2b02fc22b46e18e2a1b841b7471389f217a63e385e888af0c3418187830432126425084ab094e1c940fb800b001a0c24487845706d21e2c0c8818d14a6290c29a850f1f5213e42f483bb1efd115e4878a2905f60c340f581f70f0622f42d4855903e2291c2b6871308ae3efc40a490f83ee00d40dc803705f60c340f583030f06086445e812d0942129c487878b032206345c58b670dae3e7c1468b9b15b22e1c2308911888621ea487c30d06061e0c0fb803503721264255803707f200cc2d48559043207c417d81eb0942129c4878a710ada1c4c22b858b0a523c6457e490f85f60c240c888bb07be29fc53683c90a6a3dfc47eca87051610c413288ec917b12ac0968499150a296c0de803707f22e4c1ef8876902b0c341818f1914951e2e3c58043006e28da3c5ca47006a2be238dc2b50e351e0e3c1878b102a22f246fcaf9072e2bea45eca37116e06740b98535160520563c58783116e063c0c881730a6a294a3c5c7830f1629c40c8817914fe3ca4539478b893212ac0fb803707f20bec18681eb0f0606e401b878b102a2be23c5c037032205e43c583df17163ca459048bb825a21da3c1c499095604c40978f2307f207dc01a82fb061a07ac3c18a29030629cc0b98535033a29fa3c1c1bd0f0620561ef878b8456237a3c1ca4703062c840b98535033a2e2a3b0c451058907de17d830d03d61e143c582fb061a07ac097830302621e0c0fb8219029200840dc812d0ec11dee0c78a5683ef06e43bd8837095604bc250813103ee05240108363081506e60dc8815150506e60dc81bd160d07de45d81f703e62cd245dc4ab094212642538a9503ea3c8241bc131015d1e0e3c582fb061a07ac255812f060612640988b5714ea2d645788783037e0fe41b080210292086458c877b03f61e360578a968f170bec18681eb095604bc24c81310f162d5c53a878d15e21e0c1fc83610042052458c84ed09ca05fc5a985bf18d51e0e57881bf025e04c43c183df168e0d84010814909ca2c641bc83bd0f9705f451f478d85f60c340f587848f170bec18681eb0f96101c1818837042e20dc0978131117606f43bd822d0f0a229c3c680210b7e1e2a3c6c5bf0f191e1609781310f0922ee5398179030a29c434c8a7e8f0b05740a384e300411e0e09781310f061e1401048b7916e05e40c78a3a916f2bb40c18a36914f3d0c0c8818515d91f2e17d830d03d620dc097813116621f2c0108147114d1f2e17d830d03d620dc59887cb114f05e45834837825e04c40a4802109c620dc453815d160d229e271853b03222f2c2df818f0aa20f2452b4837893212ac1b083f9106e06ec3c288a7116e064453f48b7893212ac1b083f903761e1445384e31f962a2a453c4e306c20f7c4538b8b1f962e7a453c1bb06c216b43c685c3173d20de2718361106e06f43c283df02ba2be241bc15d14e11dee09781310ef61de40104815837629c23e5c4e302b91f1e13d815a8bfb0d9c1b1845e839713a426e85fc838b072c17581c48e5b029c205470d89923fa4205465587a20fe20acc5b91f55014e0ac8053106d112e22584ac80a7056402989c88bbb0394144421f89920e34205421b843e0c0410d4153864a431a029c15900a6229c47e86b312d60c5c25c8153139a0cd426085f10bba1ccc75886590c0a271c261847709b2105c33c45dd8c9a42942b389c3083a272a0a9c8fd0bba1acc25c81528bbb131c11a8227139624ec2c6c66f034f165c40a415392d617c4263865511fa0c5c3e387cb116e1364337840f1396270c2b38f3f011e12d4852872d0e661cec17881a5034e1ad4375868f1276072c1f285b31e6a054c24685230c0616342ee870c916f25ac2f884c711fa0c5c26b89c50bf612cc45b841d1386267c39990a4916f23f44e585671d6e386c2c38815048522d630182c291371854867488d81fe04a2417c33f0c3d20561a0866a8d6712e4766415980a6205445b86b302b20c54190831d117620bc16682db111a17c420e8875113622d40a8824b1dde4292417c15906420c7444682d502b20c742fd8053102a22dc45d86b3105e19d472348bb864222f245cc33b0ce6435a32ec6c30d7905660ac88b7117a205402988b7082e1aca0acc053102a22dc35984b90272056432e811f069e41f232ec81500a622dc35984b90272056416d82cd01ca03548458417121e27d4500897f13520cd426083170be609b4303824b0d7a1b041798eb10d86068c0d2865d054625242c38163067208620acc4b9027203940718159082e243c82989f512fe17cc0a885fb1aed0a9612582d101520a92359c90d1222088c45d832113fa27cc11e8947117206944af813901aa0394359897c92bf12ec4f5831b0bde15ac7ba90a48d670c5c0a885f304da1acc0e0491192220c8445d4911921a1c9c488895f00fe0d5c16682dd0652)) (q (ReplayFast.packedGroup 6 0x2e3c0fb806b00ba2eac52b839d07362f2c1df8bba8767014c3c28a5707460e5c1d08bcb17562eec1d981f7002a00144ff8b3102fa2c1a3c2c1f700b2016c3c28aa48b8317042054785827e2b8a0fbc785179629b454181f714f22a140598aa4950b04c4057820d1662062c0bf8a57006a2c1a53cca6d03ee1e145e5813114f202bc1068b31031601e452b4a7994f22e3c3c28bcb025e04c4029839517560d8c2018021154a0524598830d025a0c0c5ee822103f61d8a53cc785179604c40978f23160e0d8453c8021029205fc5984a79826204bc7918b070f0a2f2c01b819714ad29b63c28bcb14d62e3c536803114ae29ce1d1805294db1e145e58a6d17560d8c097813113fe0084598814702fe2c1a536c785179629b40294a6b807a29aa536c39d072a295c5c7803114d70fbc79b4a5b861a0bec0968131013e028c01d81e68f0b296c3c2900514ad1e1652d8a6b1662060c0be8b57160e00ec0ec878494d7296c1bd8b8f061a0bec18183090a6a05cc53583631e3227fc2eb803b007215445838ac30a1a2f841458265086201bc4bd4a6b94b60dec5c78a0117550e0e1cb838294b709d40fb4a4b8bae3c72500c39700a527fe0978131029201ac01043b38a220eca4f9c197179516e609781310b7127ae02080f0939b2cc40c58bca939702d402f807d02421c524e1c3a3074a2e1a0f0c06b03c126a64d48b19033a2cb24d4c18303162d4a4d3c5c90a9d269651d8a3f030a294a4cfc8bd14a525fe09f8a3292fb01244be8a75017a02cc51f8059152d25f606180c1017628a402c8a6a92bf0e7c029494780a61c564a38715072a0e7c5d1494797062e2c1cc8b868e2b25f45d340b58a2a00dc1de87148093251c024897f016925262038218816b02d44cf803512be01240c8894914e1267e4a380b5009204bc09681310042138c03a876907520bec1818ee50e4e057c7ce88a692ff051c0a488a692fb0e4c5db495f928e29fc4a4c0c10091251e05a81f709560c3425083030a1617241e485510a5e14d42998219106e102a49dc0350f0923f601981268bd304bc0988361006e00822dcc147006a00820acc12d0ebd02fe8058460816b02d40ac804914fe02fc52940eb825e04b401f8279023e03aa0acc5b902b212ac25085e90a66102a2f4c5b902b207dc2e4850b08ae0ebc2a845b9861a07dc2e4850b02b20c0c41b83ed0431115e25584a108150fb629a854e82b307dc2dc83ed0bd2142c0ac852f08ad17a60fb83ed016a01242f48a5291770e5c47e45e98ab6060c0c78199165a2c0c5b981490a76145c3c285e9001a13e21f6c0b500920fb445d80bf14fd24461e6805291fb100c5d348bb8a5e07dc2dc82fb061a079428b854e87db02d40fb82fb061a0794529852f0a2e406a05ac1f7061a04bc17d8131016a22ec47e8f2303ca0fb247ec403117a0e8c1ce88fc917b292c1ca8a46917701240ce88bb121e01223c1c5150f0522ee05a8049061a04bc18181311e4622f452383951496101410e818503c228ea05ac049033a02d21f6c51507d902d645d80b514cd22ee20a8052816b012405a88bb149e061451d89110336290a488c4d709423ea481340b5945202d4024490f832228da47ec40317050fb61f68158917b067402448bb809207dc318862b033a297c7f28a62902b01341c24713850203c22c8c12f025a03b2024c59100922d4c0fb862b16be18c4389459180922d4c53a8b4f0b2220545a580bd147e00dc5a383950f1920560248b53102a22ec51f48158b2201245a9803515e205fc40a48bb8316205658c854102e60c341818f188f070fb41ba477b825e114c08347139fca2d6a2c8c12f02621c4c01084e3169e01245a981f70ef62d1c098812f0e2600841b18b4b072a1e3451f87830bee2d6c0cf818b16862c647d485908e2701243898b528f1b0f1c0294783825e04c427a8c928ef714541dc871587da0de2389c14702922bc40bf8b188b2318945af404980920ea42c881f6875304bc0988fc0809307dc53a830d0606012451f83a90b2317247d64457881a15421d4c52f0a6a08641d4417582ea153a024c04903ee115c5a783cb09bf17242aa4457968e00cc55b842d08d2142c25084a70b920f242a885330a622d2c5af845d072610fc4f8404983ee142c021803700822bc451f8049156d0ea609880b10f1905d62e38b6280931284253819302fa2d0c58c8fa91f3e14d47ce8b5f15aa0a3c0248175169e11842218fdd0d361b9c7da8b4b07521cda0fbc30d05f607ac0fb845716ae29d42c88b47008600dc5788a3f0e26065c0be8b5316320efe28783bf09bd1c4e01b8a3f169e010c57881bf025a12842538197032605f45a98b4316323ea47cf8b5f08c2244456a459188ae29d45ab81f70e2606fc57880350b211c4e24c84ab06d20fe422b8a7516ae0f7c17d830d03d622ea2c8c0bd147d115e0fb82fb061a07ac22b8713171e164452b803503722c1c38a877b079206445e5477b975600d40968875160e0e4c1ca8bbb17960a340c68b768e2b115c0fb859114ae00d458384a1094e05e40c6819116622ddc5e58fdf0dae0edc7fe8f9708c1164622b82fb061a07ac0fb800b001a16440ce8bca8b23063c583851109560c34181818303322cc45bb853502e617a427c85611ea21642389c043006e1dec58340b5880e02d4516445785f6) (ReplayFast.packedGroup 6 0x10c0378a4b133d115e0cf8187165907de46f8a3683df06540cf8a36820f294c0c98b02817f12ac25081f7020e017480080bf0a820ecc20540bf83ee02fc083805d08ae014c0a184df200212ac25081ef1f3a102c02e8303061224ec3c244df829201742f4871506c63f443c289ff006601f41d7c101024d050e2e585351d51041e22b83af03ee1c4c05f81070d0e050a22bc3af03ee1c4c05f8457020e0f240a14457876207dc800805d0766115a1d7c1f7017e0ebc46d84df00a6173c2e88245048e08342dc44df96e601740a485e916ce0c0c18484df073e3f443c28b6f1277114c3b045cf87620c0c17d83550b9e400425584a112760834205493b80ba04c405782410b7316e454c48db8a16172c29a83c90aa10ebe0fb8713017e0bec181810716e6172c1d78a9911b6091c1aa83c91ffd236e02c8131015e172c0968ee711b6200c039855491b70f2403c43af817e07dc389810716e6029c1d785b983be02cc53b43af8b960c341818241203a0882165c1df013907de05f83af059601640fb8ad7027e2a620fbc2cb075e017402c81f7027e2a540c08a9689bf2dcc5b5839516cd0ed628b81e302b90ebe02d82cb809200c4165437b8a6a1c220fbcad1030205ec56a8713159d050e581817b1659041e083819503122bb2083caf502fe2c7205fc4a1094e041c0908115028602fc0a48fa90bd211840fb837b0e86251a1bdc149025e04b40988073075200847ce82db0ed10b2e1f98f3683ef142c29a89a6817f041c08a81210942129c16581f70a160edc05f8ffc83ef050c16583630b72041c09081f7016a0dec1d89005080a014c1cf8a7f01662a821d3c12d0ee10b2e0a1810702420b2c1d783b5026202bc08a84a1094e117c186812d0606101c20a841304321c4c46b81f7074e151c56f844111a107de0fb8afe86f70dec59043b580f2014c01b8714875f050c1e4807900621a1c02442cb85960f2426f42cb8286041c08a83b500e60ebc0f982cb00910ebe1d7877b959e04fc54943af875e1dec09f8ad08ef705fc385c13f15bd0ed6083812100a602d438a4143820e01c4029810700e2016402f814313950b8e1cc80528287128425582e2820f12ac2508143020e1c2c02c805d00be016c5688ad5030a0ed2385c1070e1e0122165c1e31275041e0a1812f0e260b2c567805b020e041415c84a1094e01f41d883c708b90b2e38585d105951c2e0a184ab0942016402e805f00b62b440bf83b595be0b8e80e840a8597050c25084a705960b8c38583b505721dec6a4845c8ef7050c16582e30e160ed415c877b094e3dec03e43b58942129c56f817f15a23ea42338461076a01f2385c12f0942129c0828adf02fe2b447d48fd108cd0b8e387812f020e2b7c537817f15a21e14171816f041a1c2a3c2c3b10e850b8e80082e303de1c2e0598a9085c712ac250813102d602bc20542cb825e0c0c184850b1f5e1c2c083854f05c614d416542e385c60d3c5744713806a07ca385c5550942129c1db83cb08b9050e0a180050062012409684a1093201f41df8f79069e200a343c5cb0aa916462e5850b17cd0efe096880c874f0e9c59243af954205fc54a41f7976e05fc59441b98726014a0a1c0b501e61284253807d00ea0e441e383c90762011402c805d08be16440dc81f70a2e07cc0ae81e3075e2e2c55f8ba702862eda1d7c1450a4e061454b8a75169e2d2c3438ab683ef129c25080f308be07dc1bd83a702862bfc0bf8bb6874f2e9c0bf8afa86f72be40bf8b8a83ef2afc0bf8ab083e7076c42441b9894e1284079845f16522c945908ab302871104216885880a3050c0fb8a5707622eac1e48bcb0a4a0f1c5dd8391025e014436d86e31e0618ac5718be50c6e016c5bb82b9022a0412028c14303ee295c1e48bcb078e2eec0dc8b8f00a22c1c284802f072204bc0968d29158600cc076811b03e507de0288b07028607dc5dd83c513e507de0fb806d03720144583814308d20f340be818f16622d5c7e180b7154907de0288b0702860ebc4f9405180a200d452b803b017a2a0a028c14300a22f2c1e28bbb03ee14440af827b16ee18bc7838be483ef050c0288bcb0792295c1d78bab03722e3c1e28bbb0a220e44096813117c23e8c36d86e31f6a2f94298854f0bae106c04f897c80a3050c0288a57078e2eec0fb814300a2295c1e38bbb06b207ca028c54300a22eac1b189ff139901460dc8b8f004e01b42a1814307220dfc1e689cd033a067c5ab8b7701d62b0c1bd8bdd074e2f8480886db0dc6014455283bb80c60ece1068836874f146c79d437b83722e3c7b1853b041e019c0b88fe715c60a3c00180c71f0906e60dc8a6b150506e60a183a717560ef452b804d07762f2c29283b917760e4409784a1094e04c40dc8b071e46010c28e837b158627340cf806300ce2ddc5528ae308be3cec220868717c210bc3f3437b83722c1c021814307722eec1dd8bcb025e04b4318871317c107de3188be083e718dc5bb41b982860ef452b83bb13e5050e0fb800507662e3c0298143154a019402c8bab14ae0e747fd8bca82870efc598805307662e3c0fb8005061a0bec1818309014e04fc571805b00d2295c5d5839d07362f2c5dd837b1f361c2c5618be102862c1c0f6828b04ca292c5ab821703e606e446d414386f60c3417d8143149607aa1dfc0530766)))) (q (q (ReplayFast.packedGroup 6 0x15dc0f34a8b80b201840924a8981fe0e242314a8786d60f8a2dcc2ff060e16e2542c14d146d137e17f8282835b191c0d6831285370a6c0fe41ff89be07fa541c05900f129fe2b381a5038529f6054895894f313343354a7785e207e41514a75a06a274a538c0ad1fc10aae0fe82f1055529be66790d51b3d1b2e365873e94db3dac0028f6894d717dc1424a6780ce05ca531c5f7050d038607080e90041297e28d85f6946722ec48a893b146506c618382f9061a06c252bc4b30ca1290e3c3878909f128fe3fa87f709f128ee2b389148ac30f5c2b04a37849e0082496c0c70515184e309892c9467281479e891a94630864514821c93ff04e44ff813a83633b7c0d88312945b00ec34c4a2980c63e724ffc039014127ce09d813900723da24e6c5eb0c99272e1a08f109387094418949a789c2137430f426f864609ba4bfc5e309f1251e02e816e84df079c1378312927712cc768492d8c1e13e245bc56b116d243e0d683d291bf00ec81648db8bde287245ec5651d6a22ee2b290c4916f023c0e3489b864a04e23f3c32f211906de18b81b68b0b001c2c247cb866642721c1c04d07051f1e19f889a8f770b5485a41f383e622f23c5c3250f7500b60168d288d071304341467f865e19fa3c2c3a11f451dee01690108edf0c6c852470780aa1c1a3a1ce330c4a18b43158e308ddf04b4377472587864032385c06b0e851c260218f6e8d2742c40e04683866a196233fc4bd20bd173e263833f0cd1172e19390908b73093c15445158ce21bf226fceb10cae0a7436642a984320874041892c854f0aa417682a687eb0fd426f819d0316330a26fccd30306331a1facc05180e061460643b5980a05e460143b39972330c0be8c06817304bc09880b886f7144c7c542cb89ae19da0f9c39d07462e0a0f7c061021d05d600280310091041e2bb809e817f00547ac40b9828e00ec010404f8a2a00f41fa837c80470144011804f017e036c06380491352018c05c40db81b62d4c0cb8af081b7067439240b9817202fe02780bf12fa28fc52980c7121d02e602780db033a02e455040db809e2d4c0cb80db15e1013e02780db92fa031e01d83b4809f02fc0128535009e0204533404f817e00940278535162a02062858fa6809f14d4285818f02e9009645b8b190f962bc2011c051004600941bd80c70b720dec06380bf0b9607dc2aa83030942020402785870cda0d3c209867e818f142c0ed85cb0e12139c2bf840d0aa902062e59014809f40741bd80250a1603ac59a85cf177e2fbc0c381db16f21f1c3138bea808f00fc0f940258b9600942858fbb0a9d009605f80eb0b96142c7d78f5d14c5008e02880eb017e041c0f7851703e6076c01f87c70046010c0ad825b008e00945298a4f0c62297a012c04f01022afc5e88b8b085a141c06d80248103062c4e18ab316722c843bd8fa2809f2edc0c58b28808f01440f7851703b6056c12d81070f8e03ac0f98043007e001401d814f017e1284253870b07763ea4230804f018e011c5508a9f151e2aac54d89c301023e8a063cadf15b618ac5734047808e02c453e4047808e110c5ea8b9b1592140401280819e120362023c12d0ede0204564804715110206040862b157d0206023862b14fd011e02380811da62e2c3188b96809f1284253846100461e2c5278a31145228cc5168a6306ba036421680c70102013c22186930fce1a0a0f7c107017e16440f780bf077628b4075870b12fd07be05f859103de0ecc002806309be02c41658a7e876702fc2c881ef025a0ecc26f80b114fe077c1f980a28e1704bc25084a700ce3c5415a8fdf08ba043a0f7c0eb032e02fc2c8810703de1c2c002803d14e202c41d98a928e1703ac0cb80bf0b22041c0f78361029204bc098802100c6137c05882cb14e107be0cb8aff074a1644488806b1f5218ac5884107817e1c2c0f781070f0907be52181ef14a51c2e05f83b901d6053c28b81f303b600fc01d802302b6096c2e88ff70e161e2c5188a53149e1b643bdc42d01b51c2e385877b016229fa3bdc19f016229da1dcc3b914a628ec0c48a428e172a840cf8a9883ef07dc51b8a3b02f6290a165c12d02620b2a2e7cb3502fa2c2a2dccb1502fa2cfa2c8c5cf0b72294a26fcaa1032e2a4a22bc54b00a50ee622b859083ef07dc0c9818715d907de58e817d15e903ae0fb83c501d60ee426f800500c6019c0f9870b032e1dea385c70b1541137e1dc84df03ed1e165b9819715e9041e0cf8106877303ac0fb83c50ba2173c0f981db007e0ee41e285cf0a2e056c17d83091f1a0a1a2e7c5cf165a05f458145cf8316065c576459196e6062c58e43b983b6091c28b815b05ba160420c83be81d707dc1dc83c50ba202fc0968a53148e164451d818902fe290c51b851703b603ac3e3815b048e28c452f82dd086220222c8c1f7017e137c031806712fe28b226fc3ad095612841d98f63081507de0fb84df0b2116e651d817f146d16460298591017e16e226fc1f70b22173c3c184de8b9f0c0c18482cd033e061c59685411fa201ac78d8761071d137e029854b00a616442e8830d06062dcc5c584df165a05f458181db048222ec202822089bf3f7c0f08adf041a04fc55041f780a602fc26f85cf0f0607dc0cb8a4b0e272e9c1cb8b8a8d0f14541ba45cf80a602fc52585b98a96294a26fc0bf03e6) (q (ReplayFast.packedGroup 6 0x324e2c48c0382ca300a602c965126e26bc0a984b50aca023424542039112228c1698202980702a48668ebf040128ce4a1807f04460c7c1aa8337063228cc04d8b9304960b3c1018951129e12cc2fa856520de390406a81df02692e4e49b87c9135d28ce44488a3059e080e0b28202939b209c40685890f17026c4298205898241da101c205212636f20ffc269180a07fc16682db05ba080c47784c11925080e3dd8965180626320ffc07f0446301413481ff066a130443e832106aa246c19c88e30b1202a43e587450e921cd435d907b040623bc17590351e7e28ca0ffcc0504d23eac6bd81ff0672435c1aa8321112507fe2b3831b00fe088c7df832106aa0bfc5c981ff126203940a9878b050602344e6814f1f452e4e4b28937136640d45c989ae9f7f0c6c44481ff114535ee7d582690ace01fc12d824106720d5419081511af60b3c4514fbb9e2a41ea7d5cc05066e412c86b832111261eec1344fa39ee60712649c5f119253016134881b1f460b347d58c0510653eae16b8fa98f7620aa7d1c31b101a0c841aa807f066e0ce41118833104e07fe2c48567034a07fc38e85ae89bf02345df426984d20c7c4a188672096235c7d1899905ba03940a990d700fe076426f4fa38982256442189bc9f3703fc02c812890870b3c199884284d3249443388d70642412c4de826913323e3e16e8b3181ca054c86b86bd85fe2de2134ca1b063605442fa82cf049609a459886bc9f170c647c2c54711793de60b2893e9eeb05444924d7b9c821c446bd4f6f812e04da7aed07b12353d6601e8f688adf0c642b74f51986630d41cc8c309e9332c45714f438a7a3d2279dc42306d610ca79bc1a5062e1a2a65cc3190ca52f9e2648cb884bf1ac4345825f038528ee5f3856514752f9e5f389249e57018c7b54f298032004c0574b8f85e209245c781fc9e4317bc4c6459d899a13e4309859d0cd93c5e2f3842704b13c5677490969e2309541614f09849609a2783c0170012027a2b7c24b0add3bce18c88ba9ddb08bc4f04edb8062027a769c4dd0b453b4612982c48adf181c2b742f3a1960bca760c74513dd2a6e19f8a9a9d6b14cc27c4435884610d2754c33313c5072e2ef81cb0c352d5e5ab8937065e256a721c1e700760bbe288815e840b16247214201840a0bbc10046678a1a199a74fc50d0a9e13a42fc4cbd832632f271ec981212619b2719d071212d38c60218f2a9a532684167897299a70ce411c835280eb00240088074999f00ec74f4b0b998e2c2c4df4cc78c0e18245114cc38c0e41a265cc40b070e10822aec55d081532c600780050141324e49288f90a8e1f9a635c031200530261928c08982f2eec01a828295272a4c31c4c0981ca2de40a94c0590d2219c42d8c0389822fbe2a385ef0fcd2fae2b5836b07c70f8c3768f3c946728cc5084b3f967e08825f3c56b14210f560d7809307a92f96288850d05112f86481823513c12f7627784e70c3d2f562b38b768cfb19f46f14bd18a7e187a045c1af01152f2e0a5814904312efe18d82350ace1c8c7b9864c854342541504bbb850612340ae4bab8a2e15f25d3c4e70af92e8e10e8067042d270e32289c28b3f00e401d8288843b167c10e4b9b8bbe155c2fb4b97884e12b25c9c08f0ad212c42454b8f82c60b023f0c7e10fc600825c1c12d1db212ec3f14b79891a40c41414a978bd62a5a5b3c73520d91b4e79e8f7316cd1236141851b050d0f8636986f307c212342194b778636071c7b9865296e722dc5094a75916e29d25b7c31b20d92dae0468efe96cf023c2b581c48f171e2c17f90d696c7069445b46c38a2e3bca0ffc3330d6e07fa2b7c32b1d621b0c2b786cc96970cec5a54b5f867619c486b4b5b8b120ccc76087ca96b30ccc2c482028b6715142d948b786361dbc7b988b696af0cac19989be888f1824211846d01ea111a537c16514dd2d3e0ca8da28b1f309460b8195184d0f4e2c783d2969719c45484ae98a5e2ba2245c22f066616242454b479ed600147af4b43846e278259fcfd108152c865908d611db630d2590cb210316065c6a54b3983b20a0a59ac05900ba085a2cfc59f1f3a085a598ceb1212d2cb607e9024965308ac49f4b25987636ac0be8d68964330640bf8c2286fb0df4803803d03c92c6616988328a7714ec2d1459b899a19ac334859b0c252c56115823712b12c460cc819d030636ca585c60513712c1e2d08f350a7e28c2581c24d05812bfe08381e481d30c8c074809502691c3e03a870f006604d233fc7331d6219fa57ecf4d0c952bee57a8a450336295257cc491092a102a56cc32315b12bd65208b45033e2d52578c6091bc12bb61e8840a95d314c43364ae782ca0b4c6cf4ae3806201da56fc16513792b6e6018c09032a303256cc1570a1a0a1256bcb8117b6065458b46678a9e3d1c298866695ab0164821807895a30f242aa4acf8a8a16c2564c42909592b0e2c390bc84e709cc1894abf864604b4072828303b2073478b45378a6e3e3c30d4ab786760d52537c2d314dd2ace84989810ccd2ac602e9020955701bc5344aa5929e05944d74aa1897a1f2a386c0670e192a7e4c08f0d02de019c2314a9b8c2a19b253bc5950cd915be53b865687a715bc1e94a9985b20eba39ec1650e792a5e0a78284952b18ec549c6031e691cf66cf873d1bb92a462ca8a78951f) (ReplayFast.packedGroup 6 0x3dd618f823f06ad184e19e86129edf009c282837082ab14240aa4ccf84f6333a7aac05b00663f3a736cf5518b2393c1d08e6c9eab3d5463083971cb13d561c9839b189d28b60bd8daa8dc30764516456d8a5a3d52015c3df00561b842b64f5b9eea2662618cc2f072630c2794c3df037e23aa790c91d0ad6281a788c65d12113bc6754900486e72a0c205415582aa0dca776c05d02e5374e7208d9702f6374a09ec4b902793b3e19a89ee8cfb41ec2fa90748b730cd40a0459b8cfa16e2223c4bf088d1616096858481570cb42cd408b8156022a5e5c30d0046158c17d81ea85532f2c1544693862e1a4a3a6c4bd213d0cbe197874c9a8b01a46a24ecb8636193a5b5c0df16d5199e264845e8937126c3334ebf80d20e3a754c00f000a027273bc54109f13926658813a9b7b30b461ecc47187a316a6bdc4dd071d35c600b8009014132ee0a38cba95f7062c58d4af595f62bd26a9c31d1eb50a0619181d9050204d257dcafb033206745ba4d0586ce13d4275861b08b932f60708138985b30b472883971ccd32ee0a581e698a330b46238c3d872a3142616c39d074639222cfc59f1ed130962b1802296d7109c616418183022daa581c10116050a2678f83750d1214641444b118a1a144414248a18c0e22820c0cb11030206140cd8c2483032c4461381811879160e27284f30b05325628b9048985b093c73b4c1d800e0014057460f867e183c7884c1b94b60122602c05f17df00d403c46138c2619b25f0c03515052dce321824d2025163e5b98bef17c205fc0cb858e97df2dcc0cf81890b1d2f8660d818b1a992dce5b98be102f6064c2c74be19b6605f461e4b739ae2354c0c38c1c96d72dac6cf8da3033e308a5b5cb6b186a06246164b6b8316061c6ee4b43871e13a42144b1581be039c5384ab380c2018c5814aa5864a04b451bcedf146e0c4a53ec22b04622372535c4e909ba17da513c147029a289a531c54b0c81289e27b84e514d52136195884c925b105403b46678946102a2efc2870bbe19962468a628cbb004400280f08b3712fc07a814083ff197413541d18f963ba445d41a18cce068419281d1107e3b2c24880e502a640d43eb89e1168604b40ff8ec9048a166c53e8a2705fe19946d58aa50aca38541bd892c8ccb3f9c8498664944f2acc5134a7d83fe06840968667064a074441f87d701ca166c76482451686080c513cdab1ef226822cdc643067e093416c8edf091a166a333c1d103fe2d0c764824516d509a607e8169058d07460d081ff06420cec0e8835506ae435c16b88670a8e216c2f7826904722acc5138dd70cce373a134c1ff06760684190826906ad289e4198165104d1bf6300905102691ab604683f88b7705446bb42018576081a0e8c1ff06760684190835703fe0cec7648b731566190c0d08321099a19a437e86030b0e090451382cd013607442fd82011586375c75285651549080658a895914fa1ab44de899906620804125907f1099074609685bb03a204d4860831296e707fc0d0832106760d5c0ff84cd03421bf42c38ec9162a090451382db013620ac433885306323cfa5b5c5fb1586386a56fc54500a52b6e28d85f8958717c47904abf9e4e0af2513c1ff034225fe1908ab68f1733f4682863719c91b1e794878b09f107be46d81ee8d5b2b7c4ac4329812a038c09a41a1915e0ca40ff833b063e0d544a18357059a088c444880d11ae151c82590d71146224c125832b02ca25fc0d086c70546180c3048669099623420d0c6ad0d76068405b820092ff2b0c0ff48db802e004405748859db225fc256478b817e006c057467d95b6067c65e45b9997633740cb8ada8adf151c16a8d7086530ca445745138bca0962194c80d03fe0cec86b889310fa1eec46b42699d9209020ffc1ff13c607fc51382690652026c50984b50aca236c843432984d207fc5138927046a159c1948a1d0966236c28981a512b60ce486b87bb1335144e5b98b6b16ed0ca60ff886884d307fc46c420382de251c033812283ff07fc1018b43115e20fc13489d70136274c26089e1059a0ca45f789a086530b647c5897284d327845f089030ace091c70a8581206a0ca44b942058ade2212101c20303fe1e2c457809b13a6159426083350faa1f5c102832704d22d0c77885870a262afc33e8e151a5203940a980e90b72078c1414abf93421f543eb82d3064e39040ef8135192a038c06e80b314e23392289c8af0136274c2b289d703520c9c096833d157e2d9470a8ecf062625cc12a85f51c36144c2ff4abf867a22bc04d89d30aca275c6028abf19270b544b94abf849a2afa602c33d0136274c25a81a9064e04b45c08e411d9e0c4c0ef8973049204d42fa80d520dd081649f89d31dda3aa42c482048f1707fc101878b04d12e4e78a8f3c96af12ec0718f6e8f172f8448185670f1616041238e148f172f844818567115e40d44b982470653054485d426983fe20fa101c9e103ff080c0ff894304d21e2c5ab8d7b013636f416e8b1506520c646028c9312610ca65c98c93065136f641388530b1208bc25a856509163cfc2d780b305d63aea6bdc8891807228c519c5890456300a3c5c2db104e203458a858906661e2a4e6c5f10fcd0ca67c2894e840707fc134831f06aa0cdc19482ff00fe088c4a189cd1466080c04d8c05192624c40728b3902a5))) (q (q (ReplayFast.packedGroup 6 0x9ec20f852b02ae012c42c8bd315821dec36d86e30e0e2054570843d023211fa42cc27b0a73067431285390bb22d72316c1570c5a3efc5dc46e1a0ca2f0a316c62d0a76055c3cc85d90dc11e66025878d15e91b860ab8bda8c5b14ec0ab862d0a7217645a28af5030a0f1c5f78b1e88a3055c2288b8c8bfb0f1c5f7453b8a76085a1edc62505960f6a29dc5fd0596055c1bf8bb9079a3efc15cc3590571083e3238643041e14ea314ca590ba229022fec1570a722f6a2e0ca6903162d0229cc60306da09ec7d5452797ee2e848248acc8a0700fc68443db84f62f0a03dc3c7023a01ea1e2c5a916aa076405e8a8087070f1c08e807c86db2f6c3128bf68597190c16542b98c4a2f0a0abc217078a055c288804b07060ae4809853906da2e245e183db157a36543148b7087b71dec36d86e30e0e149c56e436d8572189c0ab82b9042e0f143018511202618bc7da86e51e0a012c5cc8b7d06da36542168ac686db009c7b7836d0a060f6c355453996a2189c5ae4527830606645958f9f16e10ae61c18217078a055c15c837f0c8a127c32184a516922e74397818316450ae610b83c5094a1444809838302ae0dfc323830f0c8a127c1828643028e149c298861b0c321cbc27c854f0bfa16fc2e982b90432170429c8b3b03062d722e0cb5103062caa29cc42b0f3218d41158de28a4f14440ab8b610a4e153c2e98bf88a4f14d40c18b3c8707085c1e285110ba2175c2a7853120260e0c281cbe3177a119631380028707085c1e285112026055c2e885d71e8e153c29884650a420fb41af855907062e645c48b23173a140c0a28fb50bb6423a1c1c5110bae0fb4321838317922cac33c834f030e2dc21c1c5110bae153c298852107da0e0c59d85271b2a061c5be43838f0a1b6c37183828a4f127c1bf84a508ba01b43218bf317ee2b1c21f8679085a21641a7812a88cb012c5ca8bc117be2fc401385051f6a1b947828465005a2fb47c48ac4842f012c029415782ae14441bf84a9093e0f242c58be10815055e2888eb502ae29842aa854f078a14c4528862714c9055e288901280970e440258157042e14e478f8fe50b82149c7f446ab8c8e17242bd45c182ae0e4429c8f1f0096085c7f28527176914e61c88e91042e055c02582fd060a3f9429c85c10d560d5c293c4d70a4d1aae3218bb50d53174c33c45c1842e055c0258fe50b82107478e45c182ae085c2938fe88b1714bc81d45398952125c2e886e107f1149e32185d30ced085e10b815700963e8a10bc15700960e447488ff7149a0e5452441fb8c8619da0abc04b072200d40fd815705de38c410b8ba91fc201f402e8b27024206245b642178096055c718803505de07ec02c805b00ba085c1ca86a8842f0e445c68b231fc23e5c0c48b6882af0e4403e81fb00b2127c00a804b0c8e12a4322814702ae149c5d48511042e13e2293c1fb00960174593818916da0484293415783f601740ab8399072a162c166818905fa0c2c5958b23023a14e22c5c2fd0616149c090811d16d214e67a582868a4f012c1c88e911fc1055e0fd805900b6055c35481fb00b2012c1c884a9093e14442e0415783f6016424f805b009612a40ab86a9042f14bc2054157860a0c3c0fd805900ba085c00a86470c8a051c27c851102ae2d547728a7c83f700d41c8807880970e440258c0503f514060c18b5480971404311804b20022e32280c04b07220e9474884db8c8a190c5c4845120862e72228c62d0c4a2da413d8b9883f7012c8008a4882cf1894530404b828e1914323836302ce13e429c8521093e125c25483111e8639dc02583a30a020d741c88c05147a299452e8405145e07ec22881452022174452c85590b161c647d885db14c2062413d8a4488a30614520416780960e7c1d18391008b146c28b850106ba1014228804500d201ac02f8a35147a294452c8a61145e149c2018a5d0ab207ec0b3905314c9059e0a285db053e136c355816688a313741c7851b180a294453084510c4a2992025c6230722012c6028a548c47051c2888baa80970e841c88bb90c46012c20286a99546042609f8ae08097414c5eb827b17a6176c283835d00d23c6c2298fdf1ff214842028b2f179e2a8c0a2804b03f6042414781670d523ec42ac8bcd018e02c4540410982320422311c39116ea188c78d85410ec3061c597462396ea1914182830b0ec20b047e786450c8614f431147619fa21d8438550698b862ed273bc6470c8a0d8c73b506786a21882832c64514bd417e32286430a7e1862829c6450c86410a824c3950ef5410e29e84510c3140c65d8902d8c622e92813cbb10c4a2eca80dc62517e109ee322827a95b719145d98625176209ee13d8ada9f470e447d150158c0a2fe275ac5d314d12eae323864506c63ad22e8c5d11755404e32285f69757191c5d550118c8e16942d38a591757076c5d5500d88062972800c3911d21188e22886229fef0e741d18b849f473a447d14fe997420e5c5344fe59fca29445d2839717113f967f28a4907362e127f2c393074229327d5cb810c5a2fe25bfcb7f1f562dc27f0cfe1072a0e645c44fe1974a0e7c5c24fcf97ae18a47e5ca5f17a53f0631b8ba49f7f18b43158b7096ff18dc3158b7e9f5718b45e24fa397522e341cb8a5489ff140427f8b9897df01745f7444f89a6113a7bcc3210269) (ReplayFast.packedGroup 6 0x330c82e42b189c613d42fb427b898a12b210bc2d91605083e26b8e64833738142228d3283330f2413a415785623faa0a2c05d1fa903de2df8f46817f0c8485540b18162030c05d8c0a8163334405b8c328097156c769857a8087151c2a589fc805700bc1b840018002009e021851d0e2d000600080270056012c07b8ba8809714443118a4d0792162c0ab8bae8057009c05f8001009600ac5c28ba906ba141428880b11b2a09ec55d8bb10ef61b6c0a28bb502cf174c2a741458a4214bc2988535175e2ecc59385590bb6051434240b180022db428880010332061c5a68b271f86237c54e80b114f500ae01386230056059c5ba8187165e188c0f0820d016e2a8a0b3c02b0c46009c5ed807b8c8601162ec8fb88057009c3118b55030601d45974027800200ac0138b8508062e52013c02b004e0004022807b149a2db41b78fc0808b011403dc07b2019011613d8001149a2ec41b7902c804f00ac2a18001009601b40228baf004e066c13d816717622e941e6842b20d227d20cdc0010335059e83482cb1769009e05f80010b4a16b45da8b4d004e2c9c0b3818716d9059e000827b059640c2022c02b008a09ec2018bed02ce062c59b41679fa20adc80d40458056100c0cf8b7a8057150c0158167008a2bd40158045041e059c05f82e505723c141888359075a085a1acc19f16d22dc45be86d91f122ae2188c0bf0056083c022816705ca0ae478283110c662da43c28b70862300ac022863308fe2e0215cc5230b4e156438c818b033e0ae458f42e5948a18cc8328a60808b083c0b3804485733f140f04045808a290403a8afa808b09ec1b1864709520c4424f8497028e0b941ac863105723d0c82985031656062c02284da86b329845f9818b0a062cea172c27b0a860db431585d907b50ae65e2847f17f1083e0b38001149a066c0c58b270a062b6a0cdc19f16d9059e000807b02ae0f1c5d281670c6e2db20b3c00106b218c45d84157806a161c254849f06e501ee025807a8057055c06c802b033a2922015c157017e13f4025802b02ce06745158ccf14c2189453281850e0a28f2022ca51075a01120b3c2230a862bd20abc001033606140ce8b6d164e083c52640bf800202fc5d685d1169a055c5d48167149a066c0c28b6d164e083e36b8359204d059e0ab8ba90ba206745a641578ba22d3428b86ab0b922b445268183164e103479840bf828e188c05f8bcd0a2e174473b8b55165e060c07bc0d914a902fe05f85d101ee174423f8be881ef2ef4318906517c503661d88c04817f0c3c182803f009602fc58d818b00f618a205fc04b030a067451e807b8762014a03ac30f060a00fe78c81e08003055c03a8b8d000211a41bf803f079a012c8328bd30be218d4215862712f62dd45eb827908a101d601f800108d20dfc322849f0c861294318862b20ca29845f9818b0e5e2cea01fd0650002055c01f8b8d17a601d431a8b7480eb141c0258075158200b436f869700f62b842f880d880f700d4823403f800200d4025852509fe00fc5cc80bf1e062b94823803f00f6000205fc04b0dca3c140168ac700ea01ee31b8b7c807f18c4000c2b905ca000401f863316e100fe00082e5057200fc15c84d705fa0c1432186770c4217641a8403f8c662e02000c16702ae2f5c5dc8b8d05ca0ae40258645060a190c185803f09ba145c30c861b179a10f422a828f15c20b04000878d14a900063cc8001179e009e2e2820e8003009c02a850706be012c2948559070a1b9437386e91e0a1a6c1b880f7000217b4368403f82ce055c5eb82b917722e3417286470952191424b814709f600fc0ae83830a7e13e405f807b02e629543cc85d111be3d8c11d8bcd07f22a045e783c507be1f921c1cb75165e061c1c18a5489f72dd42f586470c8a0bf41858147050e057c006803509f2295429f876085cb055c32282e51f9511fe2ec82ca85cb1b8415c864514be2df40cf818914c217f459d42b982ce055c15c827b05ca2f4c5f985031676062c7518a6085cb0ae40b3815705ca2f5c1b78a6517f20b2c2ec819d16c10dbe025878c85cb0ae40ab804b09f6140c23f8b2f06de2b0408f82e51a9217642808a5486df0dbc5c6447f8a0611fc5a085d9163606747518a3c8a071914321853f056e186a23fc04b08fe17640c581850f1a290223fc16304f6012c172847f0ada10f42e083c70242120227dc2b902ae012c322864305960b9422885250a06186430d843d08aa0adc27d8b23156a2b4c3bd80551f25140e15c82cb0a7e2d0415c804b02ae0b2c172845109f70ae413d82cb00ae012c7f1847f8dca3c142934451971a2b041b7c77b0db61b8c1b7853f1eae2cba1b7c6450c86186430d843d056e15b459742e582ae012c32286430a0609e408f905109f6137428b82e10c320adc21e8d490b822e3452a8bcd165e009c2b681830dca2d5478281d906de0f7c54042b982ce0dfc0258645093e190c2528b89178a09ec5e182b9157a140c26e86191ec2186a15cc37f0c8a1294321849f0e5e2cac36e877a80eb00d413c811b00ea03ba0b3c15706fe18b410b816717720ae41e64167842e18b40ab827b078e0b940b38a5485cb14ec316821704f6107c0ab84510a72047c301837f093e1294172846708fd0b9628184dd04f2414408f8f2f165e0b9411f850088a314ec316821708a2)) (q (ReplayFast.packedGroup 6 0x2f24297853e8a4f0e74029442f9f2e050a146c14300022c5c0cb8f9714d109960a18001162e127c252853b04ca2f6c0c8817f032e2d945a08a690e163f7c23081210a4d09960a28acd0a762fe40a18001162e0bf418585331efe2fdc1458265085e2e84218897b0c4e2f241468aaa885f00345668001162e2fdc132830b05fa0a2c32386450a1e06cc27c8bc9085e1e9a29fc62b17f114ee0a1852f17b6140c5a08001162e05f40bc8a690a7306645b2452f8286000458b852f14d21b5c0bf8b408a5f00040cb8b1682872e040008b170286064c53441439702000458b8143031a2d92254c50d0bed0e6600681490c8e19141cc839317b62e8429a850f09f1050e5c08001162e0c3c25482fd092e0c2c0a28ad702f62b341418b4104c231ac02e8143151a1a545f481ed07f23ca45d0452989ba18620a2c001162e05145c0819302f629a45a08033200505160008b17028a2d942948a69032e09d45ed4529823601f20a2c001162e063c0bc8a69028a2d02293c001162e292c03e8bdb032e29a2292c0b903cd148e18382f9050514860a881c48173003405c80488a3b21f42b488d68a2b17bc259874c8a0f11145fc45058bde1d32280c22f066625e203bc33700ed13d616b8cfa89e30ce411c8eea80ef0b5c0ee400d80ee00321aecf7706ba06340c881791b650d761ae817b169d13ae16e85dc89c70ce41e3c23d06a10e0e190872680ef0f1c26b807682c30c3c0b04077878e134c27184f50bee131403b43639dd23cf203bc0770a010d860c781790322309a1aecd9f02fe37721acc2db1dcd0ae6248846685630b7403f42ad9ad236440c28d5a83e7313c62c839518cd05760f9815c82c300040f3415d8e26267a07bc001061e0bf411c81e6815f08e41c1401f86420d4200dcd9b1c3605e46eb401585ae0d52006c01509d61f5c3b983210eb2003482581a121563c4c3e087eb056217bc1b1400d801a17643eb87730eb21fac00685ef0ce21fec1588321015e13ac27a87270f82186c3038e191a56030c0728c6f02360d82006c7eb003e0054006801b0fee05743f084b106ba03da0aec7f70fae1dcc3ac84eb09c6003481a809b0f5e1e240b0854f02ba0d3c77a415d89ea138c27584f1147e153c0a8856e815f1d643eb82b9015e0354271800d055a0b6c1ac831d049a3ab4141823f02b90d6606a80af05720ab416d84e3001a13d43d785f90be20d6411f878902c20d9a1acc0d5015e0ae4156872706421dca156c4eb09c613d43e083590f5e17e42f88505055a01fc33887fb0c36181c1b045058f5e1f0427584e3002a003411e823f0f3a3c4c3c4816102a205946ab43598f8213ac00a84f505ba0c741ac83551dca19c411e87fb0c361e74789860708570b4c0b28dba86b30c7416e84f506b10d9e16a85ba855b13ac2718015001a13d409082dd05b61ebc2fc87c11f3a057c2f8836502a21e2418f82ad0ff6186c3038e19031e31ba1b2cd651aae060c6104363a15624d43ce436189c613d43d785f90be20b4472242b985721dca1acc2ff0cc90ae606a8321027212ec1ae84f109c612bc3f584f509d628fc07bc5ef210d02be06a84f109d6138c00a800d09ea0d8400d82b90fbe1dcc3f587d706423de409c808d0922125c25d8b83014203dc0368359147e15ec1ae823706c60c643d782dd1dce02bc3ce80a919da10b467b436386c60d9479f88bb0b0e1cec348872d01890d6619081390976006c0068f7901421244156823f0e4e1fac271836309ea17dc682835881ef13ac2718363003e00541b083cd0256049416d80f7021e153c28a8d0486b31f0427584f506c21fc430f846d0c123a2469384311cad03b612682d7066e0b0203bc0771db210ac1b38361173e04b400f800d01da0d62215c361173e04b45e3842b0ed90d9e03b8ed905f604b41818367023e0d543b4436786c22e7c0968359959610c43b6407786160bf4000850500ee0d9c2838001162e0d845d083591599141e0008b1706c62ed41b0811d023e3fa45c0826300a611e429043678516047c14240778bde0d845d0850700020bf4185851d0f520a142918367072201da1b3c43d06c22e840008b1706c62ed4275836700561b6c371856d1682140c79784668a47190c3f784eb09ea1fa430c90148a43190c3da84eb09ea186480a87aa80ef0d8c5da8361002a003403b8fe88a3b000458b801f001a096c13280ef159914161b08ba1078e2f2421587ea8a030d941b38bf517ee12b227fc4a109b113f627e80bd0186321a27ecc3701822ffa27dc0b3016e2ffa26dcc0f017a31e2228c2391df50f1e20983c687bf06440bc8dc48337066c6f943db8986117a1e3c2b900a50f161808350875b0b746a9438386723d3a1b9c13f1a810dc625c84d88573003400a839100f20ae21b7c31f05590d7e6f383971be50ae61b0836305720c441c884eb09c615341b0836305720c442e98e6c862330b41cd83a50742392a15cc2b906de174c188835e86df0d841b18e6c86db132c256431186c60d84188815587260e64624402f805e05521afc36306c230f21aec4f109d6138c27a8a3f0aca1f8a1acc43104ca1ea215cc4e309d60e4415c836106c631442a68c5a8573138c275839106c60d641c982b886b30d841b1839109d6138c6228c47073215346244311988a0b961cf8c5285730e7c2a68c52856f) (ReplayFast.packedGroup 6 0x2bcc0bf8b1a837b05240a3828d04ca2c120acc00b002624b204ec5fd06420c740ac83c90b7e139427b85f90016051c00c809d037917f60a5814d0c3d05660a5814d0bfa0c740ac83128bfb17f40a5814d0c26187e30f8312803705240a3801a8c270d2c272814909ee051c2fc85cb003517f60a4814706ba01fc2e9814702920d740dfc4ed09ca153a0dec5fd037e06f46b245fd98fe06ec644436586ca17f46d3817d18710d861b08b208b0736146a842ad8292051c15643c980463b7c190800b003202740a481470c26160c27e8c871ac636940598cd5079205fc70443c980160f24541458389e613942c1461380463b7c18e83210c26002c00c809d09e6139431185838afa10442c146238176030463c840702920304640814b043232b40fa879a8c27002c00c809d09ca13dc2fc86230c5a18a40608caf082e184a316c4f309ca105c2be46298c46139427b85f90016006404e8c871c22184c2e5808f083a1daa311c4e509ee17e40058019013a13cc2d2857d0c4638442f887648c4713cc27285a50afa13dc2fc80c1046a172c65746218ace1e1a30fc00b00260064096809d009118660a5814d063e32ec61283128c2717c43d845fd831e05e46154551863e002c0a58147003208fc57f8cba8a930c9c05042118292051c27684e50aa2002c00980790b1e164401684f30af605342f68eab064e09147ca81390422044c02987d90f9e15242b28cfe8bdb13cc272809b064e15ec65d44fb8ace1d7a26dc4fb09b5176e20184628ba3002c00c809d206602822dfc5f10b7d172e2f8877c8b8303c409145bf8bde1e9a2ddc08f110116767e884f08b170554622457580020c3c0b081e50b6e0aa22b7c00f000a027a2b6c0f505a218241968ec68ab30934812454d849a0b64143453f8966123a14cc9a3106a0a644e0908b13790a6641a89b506421f0c19a89bd097204e435980d512ce12cc2fa907b0e9a1ccc4dd8eb109861a0c301840f21060a6229dc5a107cd14e6308860d0089097e12f8cb88a670e1c333452f898e19cc19d86688a5716844e54299858a23ec4d884b911ea3cf449c87331d6243342c389a3209a0c8419c89ff010a021c4f98b3e852b0a6414a8da88a1334e414b8d2c8a0f01cc0388020801b020c01c800c80571424216802a801b003475c44f9801a184a24fc00d197911fe0068a84885f003458a4399801a28da185c00d1549038600680e0860b00342ce42cb801a29c20d8c00d03610aa600682a8858b00342e54263801a15d20d5c00d0355011600684f880430034010403f8cee0682016c02d008a11fc016804509ae00fc17e830520cd0986259867c831b4084162816e808b011401f8001031a2c040ca8b70831b0634022803f04c2191424f8643094a1cbc5bf4261808a00fc00082610c6e2bda130c18d008a00fc1308637032e2912130c70b1fa201f408088fd20050636022803f031906767748682831b00040ce818d15ed0676000819503122bba0c6c19502fe2c7a0a1c00116fa2c3c0bd8b3a816b02d4475856511e102d62b58567130d0116022802d1ffe0114016803f01690426323850b0af502d618282fd06a2190c354407b8a1601d62e3857c808b00fc0228001160a2dd40c68b54808b0004582803f16ea01140c98a54808b01f4016803f00020bf418585d9008a017c165807b00ea0a0c073807880f7017c0008b0516ea09844848ac080eb2ee417e849712160444560813900ea2e34216888e808b17641658ba900022c145ba82fd092e0c2c5dc804502220a0c560813904c201d45c68393085a25ea03ac001160a0c3c17e8037016a0ddc5e683ef150207b40df886e808b2ee45d48001160a2dd417e849f060a0c2c2528ae108be049c029844100660e4c8018b8d05822cbc6e88295050a2f4c1318962807f00b40a1803f008a2ea403d8a5500ea016403e81211772014c1c98695171901d6551807b14aa01d408a810880eb01ec03e8a54808b00b43218045007e050c0008b0516aa01d4132407b8c8601ec0228b5480f700040c78b04807f00fc146803f073200040c8819c807f00b403d842f163600fc52083998732045438d8e608733141c03e81210732014a283c05d0d2900fe187830500a60e7401f8b4c8a070e94029442f82fe10ba03dc07b00590e661cc8fe0885f0004321804515e509960c882648733127c25286d708c21c2a0cec19d14710a360c2800103222bba132c179165d06ce02c8f6a828b000458d8af302fa29020a1c02d00ab174c2aa402d80022c5c1328bb5051a2f6c0a28acd00aa2e8428481b317920e4c01686db0dc6050c5a080570ada3e6421e853317f1050e0a18265176a0a345ed81b3179205145668001162e01545d08509072600b436d86e3073229a42168f9f0a5e1b5c575850713e10e660008b1702fa3ed45a0850317f106ce1468bdb00022c5c2178a69031e0e6202ac28d17b6000458b8055036614d45a081790733292c5b24055801a09945da828d17b6050c287900b17f214ac0a28acd00022c5c3238645093e12945e4845d087e0e6402a87dd0dce13e434d8535168205f402b8a69006e3984575829f1fb90e665e4828d17b609945da8001162e0e6c1cc8a69168205e429c45338c8a190c29886188a5f127c252852e80ab15b41c28b4100aa3e7c575452f9f3e140c233428d851a))))) (q (q (q (ReplayFast.packedGroup 6 0x50c68c81490286051c59281bb055a36ac6b484ed09ca004c00e85531f4a0e441e583b71be2381c6fe802b00ae14b436d86e31e060e147cc8d3b087a387408a810a89f70ccc76244f389820ada1d3c5f10f490c8e0728bba851b35d4620817d1b6d091e0d28b588423159c75b414389ca052427b8247051a0d3c1a68347042204b476f8a270bfe16fc0a1428d864608461088247047a1d8c27b84e509e613b4363823f01521d3c3af828d09ca13dc0a3876502a217c42fc8cbe86470844123823d0646105c3cd43238422091c27b84e509e608f427686c701520c840968149028e33346608aaf02f63b7c1a18ce4848f091c3ea426586462dca123c755048e1acc3b3424784221e9418c85f1048e11dc3e887d309660d2413287da869341ac76742478f4a17c41a4831904221d9c20782470f9e035425a87d10c9e1ce437a8ed70fa6130c2ec84d8869312e43b342478972002c00c81390a923e0a108c2110fb208441238774851b0c74146424784221fd41a4875b20c2035412387fd097205240a686b30fda1ec425985f120da1ccc39c8eb10dea3b5c3f984c308ee136484b8683069e0d1c45a87c28693084427984ed09ca13dc18c87750f6228fc359875a848f04b4190862284230d243b38349048e1f5425c809b0eaa104c1084247848e0d2627284f3074e0c7c2be8321069a0d240a4814709f6374a1d3c5fd09e613941d382390afa168c2848edf09e613b427284f70ee2188452187570ba215dc0a887ac8b470e9c2fe84e509e608e42be867d0a1304b427d8050874f17f427984ed09ca13dc363868501520e9c2848673155a188a284c4f309da168c05486651dbe04b42848aa6874f02a427b84e509e613b436383a70c463b7c2d187f90b122aa2342c79b0ec604b433ecedf0ccb104c01645fd89ee139427984ed06721b1c19d8337068e17f40a487c50f4202a40b28ccc8c5b0b546bb45d1864a03942e881528c5317341bd461984a622fa1f1c56b07c5172e11d8edc8b730b6c30e45b78a9601bc2388c5a82ab0e6c0aa430f84520c3a2ccc31f19a513d619b84f485fb13042dc41b1860206c20b0c2fd02c115ce2b9890e8aef0004584457580022c3a29cc00116250bb61768b8e85570cac155449f86822c1a1e4c325093d0c1619f8304861f0c6c53f41b1861e06c2083c4cb0a7219a204ec25301f2336a00dc22b0c3205240a582230792006c17a831f0b321e5200dc00b003a088c04e801b0ea615d44a1401b8b6e0a343cb84e509ee1e442ff85f50c52006a04ec7950eaa088c65d8577020e088c3ea809d09721acc19e81390b7e03543e787a50f6e12d43e641078296051c0f2800b0032041c65d4575867215d42e543c98456186411185ed0ece0f2411b879e8c5319d43cd462382960534321833b062516de2e580f7029213c42a885b7017d187e1a083128c33088c03a858c855b052415686191b5605fc707461982f206446e746138c3201d22fec4f309da168c272814909ee051c30d854f0bfa181c6ce8dd902fe3a722fec7930b12434a082c149029604122e5c339047218622c6c2310f0114263b187750b121dda27fc11502421182082c341020911d665d808103790f2618f814909e208e419c8cbb0c3240740de42958646289a132c66f09da13dc787882f152107d624c84fe828b131c2c641058b2e086204ec1490296166203ac145013a01d419c833706760bd42768013003a13dc30d81f50f1e1e841128265020a0a3616e8a2684cb052414582dd0eb907d627b807506760cdc276861b028a027419c81f505ba09943a982250ea1099630381491b5205943a941f589ee01d419d833709da186c0a281f504c90a2e145828d0a1234ba146c29f052a367a145cde1052a34e2132c60705a637820fac07509ee0cec19b84ed0c3605140a481470c0e0b4c6dd81791af1051604e8075066e05143bf41bb8292051c6b48a2d1bc5051619b83390f26089419d87c505ea13b40a4801309ee05340a3861b03ea06ec142828b028a0d145928e1d1faa189c30287bf1c0e11d43de41f5866e13dc19d84ed0c3613940a481471a96359c6b4834506ba35742a981870c5e30641e58d5e83770cdc27b833b09da186c19c8793044a1f140a48013003a051c0dd817f02f607d45928de31c3a383c16e86051efe04143de83b70796118a0fac4ed09ca05240a3834502ce0d720ddc4f706760cdc276861b09ca05240a38dab1b520d141ae8d9f0aa6064c3178c23079636820a2c2f5029a051c14283451c35027603a8339066e139427b81470b7e17e404e877f0f461e4c11281511ac9027603a8339067605143d9809d0f1d051627284f70bf201d419d833709da186c2df8339028e05143bc879102a2181c6cc414589ca13dc2fc814902ca181c6ea409d8f4205240a3822502ca05446a5407b834a1a9a03ac4e509ee027417e80750bf205141ab85bf09e6051c5878b5d03762f8c03d819117a505160a3807509ca13dc04e85f90b962c3c5ae814902f22cea03ac09d05fa0d4413282dd05ae027403a86430eb901d627b864309da186c272854f0292051c0a28075168205e458b407589e613940a4814b028e16f403a8219051a2c345778b1303ea181c3c9428d829205e459e8b330c0e06ec3bf414589da13942a7814902b20512132c09d037b05240a381bd16aa) (q (ReplayFast.packedGroup 6 0x21c11b89de85cf021c17382311241141e11b823112450b9e17388d08a0308dc46943c7845608dc4ab42e78212277404382e704562552173c223070613e418f8339075a250c15e8549007d0af60d4852c837f06a432183410b2e0c4c77581bf041f0af42f28bd083df13847de40af80b6043a043c1ef081e04240f783c7041e0ce404388c3015e234c11e86751eea141a057c0af1f162242057c3ad10f60c6c7c2408783de0f1c10781090d660cbc83080dd01c60c8421c904d0d6612e40968339098a01142099029005a155405780a1035e021c18984ad0bce10a2057c5fb04723b9c0578e0b1bda047c08d870b00a60e7c628420f83de103c0f783c705ce083c44388d5118602a42ad420f83de04241e386b30bf6418407186b3065e154c20b841306ee15c42808a0d143227e4238836b041e3952280c4c10a0225344f485890a8a060a280c5650a023be42a289448ae3283c4cb8a2513f60c642aec5451179156e27b841711a50b9e19d848908ea161c44388c301520b9c47a88d3058a21ea2a9c4b3096a280a1e3c3c7082e07ba1e3c8ad021207bc20786b313be25c44e88319117a151420989c683df23444ee81ef067204241908553047a0f1c1c18ee51fb216e44dc8ac30bf6331c70c455393ba042401f8a210aa6151c490831b0f7622f44c9903514150cbe2f885ef13150ca617a8a7885170c9c19441ef93ba23444aa8109142e12cc19880a903de248418d81a50bde22dc50584bb1dfe2d5c81a9009011a024c4c980dd16ee004c2b38a211696288c260906d065e1ccc4dc86b70d9a0cdc16d80fd05d907be4aa80a90212285c2f78553007e08fc1c189b90c3a331c66c8e1903de17ec16e81531e560a2a2a9ca170bde026c50584b306de0f7c5104551812e3bfa283c0a30a0e32320d3c671034d15260d485c30b9a28c40f384dd02bd0eb611c83ac8a5b168424f84f08a23228446a45098a8e0b5432041d7839a075c18945079186023c43d44fb81ca049a27cc0e3012a3de2247c6451b8d0426430840f091e20f443081090872202a084c80b10c6218441e848f10a211d4432810910320c6c11a88bd0a8a104c423410989820cd4190812d10c621442b2823903523b9c27c8eb1212e196c41885871d5a13c441481570a8e17c42fd80f702122f4a27cc71d20c5123e430883d104a202c23a80a910ca1304247841710c5123e117858905ce13ec42881a5091d026604c804487cf158c011850b063e16640d483e709e215c429a8a29003219140ab41c7834a089c0e344f78b120b9e2b2822f1e7e16bc17582e71d7513b618d893a89cb40a43448f82891f026c40c4487845608c4470402f9b662ba42a7850b0a1a143c2888db51b7236b46a685650be217bc01743d587aa004a23ad061097204b432184c7091214bc1fe90c3095900ee010803a856f0b4c15b443b8ce63b2221cc675017d0ede19f8615076d10be28c837487bf151c82a43cb8d0206821dbc4cd076d0f261c680978126025c00943c3871a199a1dbc6690cda165434042a782ca0a9a1dac5450c710e9e01684ac827b1a24814813c872f11c4029438586ee0dd40028d7a8647104c0294305849a0b643e342cb891e3b02162c6751ee90a4e149868a855b1854231429f8ce6136214ac31d1ea5098e21c8487087506fe2668a76837b0f7c2c1403b83520bdc12981e70b9600ec00941bb8376397c1cb8e7483770e8c1ce8e4e830716c439090cc82f300dc1e18ffa82cf0c9c09d415989660b3c84c414d85fe3b8a0a5c55b0ab9041e01880591ebe006c571400b8016041a006c00b001905260058506828f002c27c414380162eaa082c00b0791038600588848103002c21740758016038202bc00b0609011600582ca8043002c131401d801617a200dc00b05890066005804480270084005c00b002605643aa4013828605240a3835d09da13940b3801c8017050c0a4814700260d7427b80190036002c19383250f02163403a400b8032004c005814d00ae0c8c0a18149028e004c1ae80190036015c3c0858d09ee01d63d28fa102a20e9c6b24057828605240a3801306ba020465d401b828605240a3801306ba007403a831f0bda171c65d4019802600640a18149028e0d7427684e5003615442a7401b8026006414a80130036050c0a4814706ba13dc3d28fa1074e0b5402b8d768103007427684e51f4d00660a180750ecd004e00e80130ba606fa009c01b02b2020416c8179003a1edc00987d90a8e00643ca8341028605240a582190cbe051c5908da31c1a045414f8d348033050c0a48f448027056404082d902f21edc0a181bd003a002c0a58013003219bc082879502ca006c0c1866306161dc20c1c1430292051c5908da91b4604843158da082f31edc0a184ed029213dc3ed861b0c0e060c0bc8e0d02fe36a20bcc183029205e40c88dcc8307050c0a481471ace363c0c28d588103056400d808082b300740a184ed00ea0c7c23a81588103007427284f70bf2050c276814b028e1e940c18081074e35940a88781207e1d9a0c1c4e509ee17e41d381430292051c6b28da702fe382a0acc01d02860d14309410b876a060c0c78cb6803b006c0a1810b003a06ea085c14309da13940a48147055a2c940ac854e803b00740a18149028e046c5924057828605246d3817b1bbd00ae09f8d36803b) (ReplayFast.packedGroup 6 0x7560ea885d102e151411a831b117907561b582a307c6159440e41cf86723b9c0d4827083071624117818282cf112c42f886b209a023420980530aca0a8a065c4bd0c0a4284780906c809f105c0278087109e032c403906101aa03be19a85148197013c42b844b100d02c62f883190691013e027880f009e021c077804f019602c4257808710222024244833b0a5e17bc2b285870c06192c39c868d21460b3403f835504460c5479f40cb810e203c07780ca82c3122c41140ef901212c423686050aca17bc32587390d1a3b52065c6731021013e25c804f0163131417c84d8809f418406a844b010e0c8c027885d066a12c4282404fa09a4184225816700720c84096804f0196058405883391dce06a413786a88163032c043844b20c20354191860501623ab407740b1819641842ff83c7010e0c84387841309ae014c23780b081974134043844b20c20354191803906420d1c0e780cb03aa04b4332829483ab1814077c61d0aca000a065c0cb01dd013e82690610896059c0ea81df010e03541918039064204b4302804f06723b9c06580ef05ce0aa427d8277166a3fb45328b61031e14e2065c6650415013e043844b20c203541918605209a059c0f181d503be013c0658ead0c3a104c26b805308de11ac702822f1045032e262904d20c200e419084b9025a0f1c07780cd01961994256831307ae0cdc1a2857b09ba142c789835c82cf021c06a8167064721ac42f84b50aca17bc57e8ed685f3104c24042e99d6602aa0b3c4b5066a3b3c1578745102e1bcc0b34273884609ca157c36313dd06de0db8417012906de04a81b71072200c755808d10821594209805310760a8e25a85ef150e1bb4325426d93de1d0421a41c99d9e181423787470d1a0ed20dbc095108220e44098235063622f42a2832282cf17bc76b40f786d611c46f884d71bcd025641f82a310a60efc40681b710360dbc434823f096a02544198607212e1d143a387350d8a3bdc415885b20da17bc174864b0ac6055c4138339035209bc7734095864206dc40d836f10d208fc25a83371d5a0d4441583190be23bdc1a4873310c21a7475880950d064334301858702ce209c0d484f10cd203da0b3c0a905fa03cc0b341b7836e08f447a8826836f0c6c2b582f9105617c4157876f0e721cec36086b505aa054413681b70392035404686e085f30c747568fd90dba20ca157c5f10ede1ce4360831b055e0bc416a90a6855f1dbc39d86b5063615ac36842a390a620fc17c83bf10ce1b7c4138565096a3b9c166831f007e16c479a85a10492180c15784f11066216c0b1832d0bde0a8c365864a8dbf08bc36f448b896a159427b80b309151b7e25a85650a8e1b7c77c46e19ef2203236fc5ef10b50be640d88530636219c2b48d3f117506be17c81af13fd0b2e21182ca8dbb2e4c434443588da10d22c5d00703d911d66de83110b15112e339852f098e1224321812d097211d41b883fd08951b6e09683270b6108ce7b982328a4706bc00941bf847606fa0e6c1cd0a451b5e0d786c6850f0c1c17c82868da305440e141678992059a290c2310a411b1e19e8f528d57023c438416d82da086a354c20b01dd00ee000803a834f132c0d344fb85ae1aa21f3d0591ded0ece2d98052857b08e415e42b58b8e0f9a083c1071f01042e08583b284ff0ad454f41f384fe07ca123c2dd09f508a61148246852b0cdc14a46a98472354a353c1f114dd09be0b0826e88c317bc455416782ce118234dc56512511a5e34b8941046a237234bc22f044e2412342c339047206a41e186670b3a087201dc1a9007509560118255179519f63a18e7e802b0cdc00a42b583c23f9c15a84628a03144c2804425884a118a299c55b0a650d4e19b82db06a519a619b848e807705a401d80b90625196e011897d04ab158c52d403b84aa05ac01d42ad82020ab21b6c64306d9034e18380d3035518662658a9a8aaf13842ab4425884a186a2edc4c9153618542ed410382061862253c463084a3d9a0f5ce4303d5129618984a50a2611820d6c4a7035918e601b8f6488a308e40d4831f0566114224ec491093a0fe2311c4dd1fa5188625384a48b3b10242ce420b825e082a30fcf0d21aa424c0b789810e19184e59c81348bff236c60e80ee8bfb07ac28b81e4894b129478b8312835b109478b81ad003117b6000831f039a40ba299c4790a6517a67778cb88bcb270c00c45e38c2a0b1a2e8c0371fe9172e0978b968b7f00dc02081248b63190c0d4861e8b4717642e981808b3317c42f7896e8b2b09642748f9c886f124c74243cd85de38c41e642738bde10da0f9c00104e506ee0dd81f28b1b126c33345838122156e07f855a85cf0244173448381fe117c02f812482cf120c2334095864e124c213816702720254077457d939e41ec4b64577835208ec0f2457188f22a220abc2d3109903de0ab816b004203da2adc0fb002514b607d80dd024d121e23c84868a0f0b5483c450183560c4a243c013029222321e3c011000a03ba197c4710be61902173c09500250b163468a948213178c0678428810f021c1738109058a121c1978439046221ea197c0870212141a162c231120104261738087021214b41e38339058a140477383ad20c2006c19785fb023602ec06180ad18210f1e04383c7082e0b9a2a9ca250c0e26ea296c2e7082e))) (q (q (ReplayFast.packedGroup 6 0x4e417b83230582180c166858a838311b42598423034a17c418c86b10de6097c79b853f1dae10cc2b1825d079e0da435681c083a303444eb809b13a611b4259907b082a1ce44e486f50c8103460e880d10486103c83080d508960c6421483290916252a214c26112a5090e0e880d11282090c3dd88dc848710a449e41d181a2090c225833103a2123c1948a1f123a0abc2078a06891f074483080d5209a02342258261091e247c0d285f1177d13960d28bd483a3112c18c809b03a20ca450f8a07091717c41f1c4b506910ca6150906083a34134048809b20c2037407180d5015212fc18c8261065216240e8884b07c626b423d82db0dc50ca6117844b141222f42a2841313ed090e05480d104b60ca433c848b04861a5c25c85990bf6335c207907d14da3e0c644811d017a30ea245c33109720c9c09c80d50916279428a89d88917026c21489db0916273a194c0a901a2096c2cc85fb09de1a5c1218cd70826014c207832909ca10147018ded072637e2194c5990bf6335c25c840f13e6135c203832889df0c6404d842913b2273c11788bd0a8a104c4e2442989720c9c09c82a181aa0982068c5f101a2256429d895081a3068401f80a901a10986211846d04c1034634081fb06761494190825b087a04b4150857909763bfc29c900901a2037418984ef085115e612d86810bf60c842f88a3b0ac2160439987391a0e1a7437a89f314da02ac2578f791366035476b4525866212fc2f8809b0ac21ccc39c873f0d3a1adc360868d0156050407985250706088c2bc4525936614944de4579864217c418c843d025a0b6c17686d503460c4c129857301aa09ae16a826a8ae73de40938123012217fa2b0cef720f612d4502453ba0f611b4283452588da1422278c15111f1123e20983e3a1a216243a480530d1e0f8a150c2410705073e4ad81cf137e02a4150433d87ba192a0aac155122105ae09680e505b2408c00086c6807708ec0d4833d091e1b940b5803b0042079a24fc2390705083e0968327041e1b6a1a0c045029b3cd42d0814c841f0d042cb86e5041e3cd20a3c239063e3cd42d0814709e2095410785b0828f06a411c831f0c86133429d8f350b4202b42788573093e051c55f85790a49076e126848d2046073402b81db0ac10536107814c8a23185c28846e985b625fa372c23b1dd504de3009051026d184e2ad88e90025179e18b85e6844b0c5c11245e78bea15ac2f4453386d6014a150c24b059e0a82213c4270a65150616c854085430cb415042a7a0520a9a0eac31d03a909ce25982728b6b12cc84c420fa0be083a27dc0050bcd0ad619584fa84b316d415a40d181a209622a4c23b0a910c1e1938612841f0c1c10746a7851e1a9a371c1491d86004a370c15500a51b7e16a8a628dbb08f41c146d796ae3bfc04984868da30e3413746cf81aa40621e4c3c91dfd1aae355889c801b0034095419d833a41b2365c1511b251b2616a81510a8e35dc8278e388d270b540a882310d251aa62f885fb1d491a6e73287091b3519062f98f3a844b069411286408cd30c5c0a890ac876f0edc33d40978b96025a320c24b059e1b3a30bc6050c1222922ffc14908f901ee83d832b049601ea2f3c0110b4201141e8821e8b6f0b4c5784211863608422c9cf01088d162e3958eca8b0b3e745f2819e8a9f1a6c48c4285850a00042a0c24d165a019c23ac1310dad0f5618e84e28623054c81a8d711962043a0c5cda71872062c70542e5847a3f62082c4bb0b0a04120b4c20d02d20f520aacdbd08ea0c440aa82e48a47148c10e416d8b2605b222fc24d063a081c0764425884a117a00ac31d002914e632184cd1fb513be277901e8a170594282c2d30a8e00ba006c00d025113ee0d2822521710b1e0f082c683af3b3424b80e5025a0b7418e8337049a0e0c0eb9022897b0b640808617058e150423144818b0e2bb20c6c18d01d909662f3825888d717bc44744559dca435c21ac67104810f8e1168ace8417059410543d781aa14521dac09b11d90dc625f8140854303d415080aa86c703e4768425f86321cd412f417d82fa30846c6818b1aad0d6e6cb834f1ae50c8e17b900e862b0024002810e82b713740ad417d82fa05fc0cb8c2a82fb372c0be8c64833f067c18a819502f6372218acd8b031235520cfce351ae605fc6da4187862a061c0c4819f1851061e6e4818718c5064e191835b03260654631435b987e065c71a43239ae6362c0cf8c1e862b38d461f818b1b690106020837885f32b0c72342a9831a0b02153c6870b1509c621186fb088d09be264855b08cd098e3948640841736ac4c08e1c840b11c44e441d585ae0934588854f07da14c427a41cf92b605944df41bb869e06820dbc44706b602aa0c1c12308aa04aa06fc2d901bd059e30482d301ea111c36482a681bf093460440958c12111c23686f70e3d019e06f80e70025013e04a81b7082e013c403804f101212c4027880f0bde4222027c067009e104c02988550972104c2258857209a04b426184e502ce0dc42a2802d030638fc41089431e9215540dd4167909e155403e84d70b6d0586168820480cf059c209805320c2413425c802d01aa00e40468321025a0754048806710ba073c0b04067896a0dac15184710bde159413186f10dea3ac439c8683212e3bdc3018835105a13d403b80670209) (ReplayFast.packedGroup 6 0x34420780ab01a20434190906101ba038c8268439028e12e40db89f3026e32c42c080b50382104c19c907d0aaa01e40c982db069e148a0e0c47b1fae047c2aa8192836f02ac068810d06420ce483084391dce08e408f811b0352104c78c82a70aaa1b82086c0d1081e06dc05580d1021a05140a3896d11ce25dc19a82ae821b06dc0a381c10219074604782a2821b04344b6897511ce25ac11a855c836f07040a380d109720c9c09c80d5036e25b44bb896b12de0dac258833504d907262be907b1de627620e0c41301a1058e1188d64828f051c05580d10bf6418406a844b087210f40b1861d063217c413081c10be20a644db82370f76181470c823911ed070612582d103fe15b20b1d06101ba0354225843906b20b6c2fd83190be209840b18ecf0e8a1afc39a8f4103a21544596824904d5058e50f86c9123d00ee09683271d56024401d414781a2105c06881470b32058c4ec89e5096602c20b1c163039202c402984b3096a10644e741638972058c3dd890682c70c64193809b0272035413089db07c6273a0a3c0d1028e17c418c84b913b2098483680d50e721cec7c181390d821ad404683270d2624120a3c0d10156051c3dd85f10632058c47f41b781a202ac0a3c43d025a0c9c00d828b0b6200441a040d181a206dc4b28609028e02ac25f832d12e60c8417284e3131a2b0c4cd82cd08da18f20dbc0d1028e02ac36e8972828f03444cc80ab028e26342a381b712ca0b4c04a41b79332151c4c6846d03420d644778677131a2b0c5b787390d1a2a4a0a3c97301a302ac21e80d1064207040a382e5158617ec30e8b0b03c61bf40db81511b31078e06880ab028e0ce40e08321017e13e42a441dd93660a6483d8567046506de18c88f91236249c2fa84b303c5051e06885fb15860c840a386fd036e068411881511aca0d3c31641478156034421e8943028e19da0e0c0ab01a20c848258383047a0d6437e82db087a04b40fd8ac30bf619dc0e084bb1dfe402406e855104d2198485f83eb095907060db8a3b0b021b2a0dbc319124a246c0b1c46d0a0e41b2068c3190be207041e585f1087a034448182d5046205440b1816713a6275c2fd846d1b12106c23e4167863212d42b588b705e217a20b1c9030e22416c30081630822274a0b1c56b011e32ba068c0ab087a083a055c0d103ba1acc055816320c2112c49780d501de24ca0b1c0d103ba1acc49580ab83ba03440b1906101aa112c35981b702ce0ccc4f785150e96258435280a9015506de83080d5209a023422583210d660e0c82582230cea06dc19989ef0a2a1d244c786bb015213dc11483b5130506de4c8899d08da17bc259827309ca1bd447987390136192c2b2898882cf26440b3896882c7058c0ee80d10d66257405481b712dd058e0ee80d102c612e43598977066227bc3a287350486239c5b7896e84870c9c09c83d712dd058e0ee86b301a2058c207896c82c71acc0b188f511cd058e25a86b3097210f4193801b1d5604e4008859912de03540b18ed712ea1bd42b287390c9507e62368f4d04e5078e33f864e83bb03440ee893112a217bc2368ecd095e40d44a78153011a12fc49f825d126e09c422386f907c21cd419e41dd83ba0cc412781e3143a26cc4f780a905d1078e068824f03f2090c16e903501ca10f40ee861d161600fc0f180f5040610aa0f1cecd095e054c16e903501ca0c8421e861d16160cc411f8ee505fe0c04246828306fa078c001843d0c3a2c2c05484bf036e26fc4d782cb07ba08ac6f74243848626320fcc1f913ad093e0ee80d1049e0c841c1904b0cee08fc06f899b131a2b0c47784b306360d22127c0d112e60c94072824d05b2153481189d701a225cc072832503ba177c33d80d113c6093c3028b290502387212ec1d701bd077606881dd04ba275c4c689b3206a2d7c0548a05143602ac2b290730d4509760ee864301a204b412e83210dd2263433880e503ae0a542a681531436246c0d185eb09bd09764eb81dd81a2077412e824303f20cec22a425d83ba03441278383086a1ba2127c90312e6089c0d285ef14e90776068843d03ba07e419d84f90486039416e8ee502a6080c18381d90122093c128847f09d615cc2fb805b0a1a163a121c16712c90776259833f03ba2b0c4b9836f01360e0c4cc898504460f7a0eec32701ca093416c854d0bbe0b0c5358a6703b907e60b389a083a33c842b385651225073e5098b63124d06ce02c812281eb26bc47a88f881a303d420b80d082c7190c263866f067e19ac2e783fd217e410207ac0d102c6096c2fd8ac303a20c8421e81f9039e03d41118fd90c3a2c2c0d941cf92a20a944d940f58966090c07a81b7126d03d6190825b087a2d2c30e8b0b0dfa073c6cc80f509e1090e0548b4b0162256a0fcc25b0bf62b0c1908319066e0e0c16d904b044619c437e81f90e6641ec1b3891a83f312fc34e8eb10d6e07e419880a9028203cc17686cd034a27bc49341f99d9e256a0e8c43d06de08fc56185fb070618745858e19036702ec06080c31a1632cc0d98c6e81eb0cc418c80f50496182c055884b0d3e1a8c350868b0d761b140fc82aa82c70c642f881630383278c1a484b313ad058e0e889d70be224fc4818227034a22dc4e984bb066202a425f84b308da06dc4d0833f03821a7c35c814103fa03cc0b182a10976)) (q (ReplayFast.packedGroup 6 0x4ac07583f8840b0bec19c820506a20b74102812f02620524114801300c608ce01282ef13522692114c0230ac60014024840d14b5081611c823d0409083e0fb86990771081609684130046103428e88c483ff07dc82783b883cb1b1c18a839883c700cc0188f78826f09e409b41d3863e08fc54741d181362032010c021115d040e126810283930b3441f8c9305a6268412688af020702ac07283251812054c76680870206177c249849102020b9c233805f0245070618d8f1520d906fe07288af047e3ab416e8ee701ca2224451822b01521a9a0dbc9590aca253a0d6ce5d1ce22804632419d873e1b6437f8472832722544cc84b9035a23c441681b7132a130c23b84d912ea19cc4ce898f03260c6c0ce41b7815620b20d6c0171059064e30189990bf6181c4b384d7105a0b6c0808383016a0664094418f8b7e0dda0c5ce2f02fe36c20c0c47b025105b60b68191032e29020b6ca55031e2d520b5c0831db505362b79004828f12e4766806a823f103c344403b9d9a00ea00cc6450c8e0062014c2f50051046602f838e808b011408c40fb9cb21a1c74340f79eba23ba035c021082e008420780210156021c23b806b002e15542cc85fb0b02014c07d85451d1e39fc23880f681f727544ec89050ad6074205ac0b501f5046661c80b719ad03ee33e87431c7218bc74c40f791fe15a44e740b58bd61c0c3a18e810c6a38ea035c41300432b0c2fd80b500d6005c8278020816b02ac043806b002e1a0433d85bd0c32413c16f80fa80d701ac08f8121016a17ec561811901ee3a2a08fc119016a005c2fd8ac31d3631c402983a3032e1a6a08cc0ab010e01ac1db82de804300846cd40b5816a10540d040b5882a1a02035c06b192602d2086c1010bc501ae0358017208a03ee64985fb158600846bb406b80d602ac04386810bf62b0c1db8d291392310c71c85d901f60e9409e40fb8156021c33d806b076e34a456185fb1392310c71c83a31c4a0e74716812d01f6048c224868907d212ec1b640fb958617ec08084531a5238b44e48c43073a38e2035c0ab010e005c23c81290256040469485fb1586310c0358e3881ef08144eb40d39206275c4e48beb13a502d62fd82f880d7065c8288d768043240c0a8897280370214252400b87a6002a00bc03b09f202ac0438327002e06a419c849f0c421144048855b0d0a00ec00b8943093e0c9c19c84f9013602ac043847708f202d42a48676802f00ec27c809b0156021c00b8477098612e400d84d9089603fc33a841306ee15541c69083004214dc086858c804302ac043801708ee006c07f803b0972026c26184d90cea13e42099083071a155401683771d56112c096833707060b6c1118f9503be07647cd82bb0042014c2a5819f00d617c4324898f125e26443e4898280d711c482b40218aaa17ec029854b1ce239741c98e7e802f00ec27c809b0156021c01080d3002e04641bb803f047e0e0c2ab815f00d603dc08f807e80d702ac043807900d6037407d812481ef046401d80ab010e005c04d803f047e0e0c010855701a62a7c27c837701ee047e80580ff071a0f0c249900902361b8207bc4f9047e0e0c2ab815f064e007c18080f706b9046600b8415007d01ae19381ab05ce079200bc0d3004200ec27c809b0156021c321833b06de185405a85fb1586005c0dd8327025a14b4243800f0a01005e05580870c2a132c01d833b1c7a190c27c8327025a01ac2808017084d01ae035807106c9034e010803b09f2026c055808708f202d4069823f070617ec56189810aae057c805835d024205f2069c0ab010e11e44f640b586de1082022c0c301763042010c03b09f202ac04383270042011406e80b505ce06ac77e8493086e044c7bd89ed047e0acc06b40b5804202ac8408086804302d401d85fb158602ac043847913da08fc1c184f9064e05bc03c8147023e046409c8135092602447b582e701a609bc3098257071600840f5818b01760fd20a3c0b5007613e4055808708f201e44f6823f070605bc193801f00fe0c0407b8180816b00ec055808708f227b411f84f90169051607f811d00be04e424982b881ef171c0f540b5801e0e0c30f86d10926402408f811d0b4601fa035c38900e20f32022c28b064e04e409a8583086d00ee05a801b0516004407b804501ee06a405a80ab010e130c25c847709b2006c07f828b064e05340168147028a08ec2e1816d0076086c0358424828f02ac04380ff002204b433c8ebd028e12920a6c011001e130c23b84d9083e15c424386790c2a0b7a07bc0b5082e03da09ece030186317a07bc0b5097202ac04384c308ee136400d8679028e130c25c847709b219e432183270bf604e4755801b01fe026c096841321060f0c09e86030cc6184432f90c1094618840d6821f1f2a157c0e98f9b0a3e0b342a18327013604f40a6892b12da25ac4b78975045e03da0a6c599013618ec39487350391051e07f85da821b016437040b592e6026c2b087390d1a0f2c56189d712e610544e484710dbd02ae05a86b301a202ac192903505ba0eb406f84e30672435c33b80e51ef2302421e812d0622048c7c0814c81a3034405a86b3206a037c4eb89d3120626842f785930edd034605a86b3064a02ac21e812d035205ac07483cb047606fc585861d0cf6387405d80c31a1a31cc20a8a82816b) (ReplayFast.packedGroup 6 0x2e43e887900ea21fc2f784b3008e21c484b87450e6a002c325404790f221f443984b30ffe0cdc16d804710de41ec058873310f63ac423b81010d060ebc094860300660d8c79640478ffe21cc16d807510fe21e418e8ead04460194436809d03aa011a04ec24d050a426a032c4c101521f2c5ad874505d62d9a023c0751f1a21cc3ff887d1d5a0c7416d833710fe19941268b2d08ea019404e80130a3600d446f80470017103c005407580ea21ca04ac8730ffe025403a858110fe21dc2b280a705ba005472082d310e1029e354886e812b103c43e40758ffe21e443e8675083e21d423885ef169622042608075002a0adc438407590f217bc259887d10de17ec0588e8b08ee21ea005c56510ed0006111800b047208f40218007124a206c00088ef063201d4055891b01ee021c2fa87390d1a151c16a8509117a0cbc2348915121a14b436b40758472001c43e4001801608e4003881b047a06841a68043000201d481a887c80eb068404a887d0b0228ec0a984eb181232c453585e10a1a3e740cf4007847a010c000823900ea03ac082810d000e013c41588330ace3bfc04680a6800f088c00340a7859e0544111826706b603542c083f72011001e09780ab010e0c6c2b38007131a036c259873b0d221ad4375868f038a16cc02984790a5a1b5c4c28f3f117a0f942c38197079e2f9c05380c4800f05440ee82670d9e001a097c08d011e3bfc7bc8985140a26bc06a8158820b03ac03a823d008608e4111812f1f52041409a808f0f76261209ac31b000e05447c28984800f1b4c003412f80ea043611e80de81d701d411e80430472088c4338f5b03261b4c50880eb137a235c082c23d03420d3405586ef0976021c80480dd02d2043401f40eb859e235c25d8a1b201203542da4075847a08e403a886701d628ec81a88d681d708f4000804303420d3443380950472235c81a815309d603946048a6b0bc23e346588584812b07ec0324075847a06841a68043000201d40fd831b0ace203403288a3007e0b4c04a85ef119502562a3864d058a1ce203ac23d03420d3402180010472088c0fd80750a8e025458c90351d9a13ac51d84af0bd63be204ac03f012a40d427580e5181228ec2c085e117ca38d204ac04f10b620cc082809509f6021a06fc8d70f76224a06dc19309da263203ac23d03aa01d2063c013029203f42e0409d825e02741008362817321f40a8889280eb11d4811824d025a01d422f820700b6163a032c5412045000611e81bb047a08e400081a1069a1bf403288d70ace21f2032c2390002411482786010e22011e0c3820d09b500060a7823d0472088c000808d11be137428d804711ae21f42b3831b038a1ad439d8a571195011e0a78339008e249440d80e501be40d41438a3b0b3e32c47ce82210b0e16bc38e8eb1219a16844934047811a0c6c3698007206a219c2b381c50d6a1cec32884b310b5001e18d8a3b140a07142598844800308f40008239000e011c0a98eff009d011e81b814f0446235c43e85670da6136c462849d01b2232c25984810421001e11e831d04720ce4104806503e604d446b887d0ace0c6c46584b3215d000619c831d06aa011c0638135047221240028007192a145c2b18001047a07bc05c86c303622034091802303ca13240c1866d0ced002e06d81a1047e222419088271f1e222419080db104e412c49b81a1047e238c49886fd02a20b3c005897f12b624c449b89510be6181c6bb81cb1af1002e444832101b6209c82589371262092c16781a1047e238c18b8151065a02ac4aa8951025a0d0c2fd8ac30966179c2ba82f31c66253c0d1895b0976002c189900909c240f206dc88901b6238c04d812d047e0d341a78347036e209c00b815301ca07340eb81df03b2080c4e185dd0952067a06dc34f036a0904338895b1112209c26080db12a22dbc2f787330e721cec75886c10d6a41743498937020624c206dc08d011e3bfc4a740b989ba2e9a056c5bb119102662a785670ad62852040c56710ed012643f856b118d0076032812f003a095404c8bca803b01940118563003a04b40408049015a296a040c065025a3aa44be4065803a08f40408064815b103c4064065803a083411c823d015a0bec18480db000a02e41dc80650aa9036e81c820e81733f3460b40ad847a08e4106801d010204b40ff807d08262032040c34f025a128424c81a109b2292c407854717b1019620983be803b0204032801d008708f40dd4025804a08cc00280b8803b020416d8205061a0ce400e82191462018c7e883a90a6a012401e80ad00a50076032808105b60b7410282150812014c00e8555008602b45a98e31114d0076102808106720bec1ab82db042a102402982dd0b7a02b400e80ea80cb08140328052815b1c54090815c80cb020410282fb03ee155416d812f02620194031820d1fa2004c02480b902ea00f406d899e80cb020410282fb03ee155416d82dd015a11dc090859101d61674032815b071d07de33a90aa81d71644718815c815b020418684a109320ce426c834f1291020610282fb0672101427183551dce0d441dd808109ae15540298715206e07dc00ec0590039020619c82fb06a20eec77384e3040a10840568081025a126401181ff0ac600747788654810302b4255812f05f61264184813101020a0c5bc8c171e46)))) (q (q (ReplayFast.packedGroup 6 0x59405c8f79203217ec5618f810152332a05cc2dd005e02e20acc2dd005e411403d81a1069e02e42a38ad11ac1055e4d0802f05ba23e40b1823105ba259401788f902360b342f88167135e40644514153872211ca0a7c3910701014e1d0805280df01bc029414588de014a09cc39b00a503d61ca8052814f029c07a412385ae0512084c1a9035d038602b88ae80cb1164084401980320382023c05300ca3ccc023410d9dca2032081c19b088210fc69c40a7814e350c2228e8081fb34c40cd84431bf503e60d4831f06720c4a07acd411cce110c739409f882e000e04f80f905ba03f4081801f0bb2027c0ba80f901fa0b74081801f000203d40a981f114da039444d84911962160451d803f015205dc6648cdf0156021c0ba80e51136125414b80030c1a3d9c5f34103813e0c940a980e501f20b7435e40fd85ba0c9459840f9813e03a607280d11135027e45782dd10fa231447a809e819f08dc1158940819b033406780e7824a013a069c06b107d027e0008d5311110056000802f03e2090420a800103e201f40178241002a411456a809f1de202e463a80c78822034a04fc00103e22b5403e802f0482171419081e300f2017c04f8af90275027e03e800103e200bc12085d903c601e41908ad50bae32c41f88139023a046c3c54015800207c403e802f0482176418e82dd03e22b54198802f002a0d544a382ff1812305c02b88a31eaa069415a831b02da1ae4662829319690276207804e8123027474d80911d4d027604e86250c623a3204ece9d0c4e3a0a048c62b1d15020e06288c080ef01dc0418089969601ea041c827005e1eec4714077911224fc4ad882700020e0c4a88fbb126d015e43e880d005f067404185a50cee024402b889305aa020c2a3802f05b60d6418f8727000202a419b85a50be202740448076813b338474f8cdc811313342f885870cda180c0ae81590e5100be048808300ae228c0178889057a228c2a3889305aa2364260810d0fcd020e048805711260b5418f807b047e0dbc39388d91146053c34184c10be20c643a288430d7e22240748f0880ef151c2d2889305aa236c60e8077080e38da03bcfc30aaa0bbc0638089010607b480e8199051900be0f880910a8e08dc0b282d3146623640ce833b051e169402b81b5099a38f4017834f1b462ba47928ac31b4d00be266833b0b4a00ba02bc091036a0b741d680571112228c0b2809d00f601dc46c833b099a38f4282409d81220eb4444822b00ae040c4514077875a02444448c0300af015c048831f0e4e03f4000823f00ee01ec301809d11b20cc42c488050cad027618f80910e4e08fc03d83ad00ae03f403b819d05ba03b402e81290a8e07540f0833715660934002800f060a198432f847d081a102c04f84ab0bda166c05b80b317f9015e04883ad05ba067418f809d02461c9c0a28001047e040407c807b010e2a8446c81d500ae13d4307865f03b6039c03381ab02620992091c091075a05bc16e819d063e2224451816502ae048c46c833b0ce206c403d80870a8e0b4c3048db31b76331458e8bdd0a62269c05285e482af02441d680a9111102763a586a5075a0b7418f809d0e4e00040a280f30202021c054833106e1015e2a38173057e3d8c27484dd09ce015c46c86050b123a520a2c24d066e063204ec091075a0b740ce816f028a0cec3388ee5000206c4043807b02de1d1c36288a30a8e059416986091b6610ac0ab8249013906c6048833b1dca00040ce867100f60b740da84cb0a16228a0a2c12301222362091c091075a05bc16e88890456228c5738a33047e01ea048c4f9033a0c7c00b80ab01ca054c76681d705ba021c048849516d6156c00982470246051402c85df04a23d9c10f419d834208fc0ce831f047e0d4c1b790ab11b2222411588a30c0e082a0cec2b1002d064e2f88192830f11dc092416d91460594444416389e225920a7c8a30c0e2362081c2dd07aa08fc0df820315cd03a60d48339063e08fc0a781e70aee074c12c8f070ade095410e816b02da0c4c2ca836081a70314047891480f7219c0d0807b07960b741a7834b032617c446b80170dfa24947ad85fb02c501ee01f83cb0342040c0008187012a23d449280d3137a0b4c0b281f1068e190c46b80a9015601ec072815301d2021c0e682030122156c18581b31989061e08183cb0002235c81a807a82070f2c01f833b0205060e39a86b10636194c54b81c28207007c46b407b83260c6406989bd002e286c03d892481a7034c433810313c20cdc46b801f002e041680b80008207219c069810311ad034e4f082db10cd034645784af0922124c25d89d713a620fc035810501a2039404689dd16d607242f780d305ce120c234847913920dac2a583e104c5034e41f8105011a12ec1e5841501a505d616c810282d31384294415d8a8e0b5431d4135826a23ba0adc2d51055056639a907b119504d62b38192825f12dc1e8827a821b17cc465410582a601aa047c08f118903ae44f8607119d0316047800a816310b40ce40a7887e11046a3409d95b23eba04ac04f142202540c986b3118d025612d8a1113aa17c4463906101aa281c2598ef7002e1ce41ec891680eb131c14f406580ca30c4619406586be0e841cd8de4808f3d440238df3074a37d2023c39b073a37fa005c87d012a002c440867310e5) (q (ReplayFast.packedGroup 6 0x88c00388a306560924125829d1126023c34e8141090a060c206872911962b7c1cb863e81bf022411180071146015c444832b01c202a40d2831b11962dbc39986b705361b32044c18501120434449800711460b442d280571112052406f818d05c104360c2833b02190636017800a830b063446c4057830a224c2f8880d00ae1ce4360800711460614449802f0cd2002a0c6c00711463c5402b418583e2000419c810c80af061402b4007800e2032047c5670d5e1ccc1878a970c99001e047802f001606340038240831b023c017800b066e043406f418596de232a047c08f036a0382047c161066e0434449800b082223140478f3d0ad61cec35a852082cb257c0dc8e6e820b058408241498a8e08b439e40f9828a2b7c6ff40e3813a038c0e8804e81c7027443080e31036216c190804f09760c6c3dc816481c7027440640b9813a01ea052cc9b0372328a050c0b9014203d44af8df280d7000c035406198ce257c6274055880a015202cc05919d233bc07a8cf480b30164673895f19e101660dc82e319d501567e884030435003e0638212801b003407180c10176030c0688417081e104c2aa8457181a053463b400d801e038c06080c301a2088c04f8a8b098a105c207865b00c2155422b800d0292328c34a840503350036545816b1ebe2d1c00680a31e0e2954092831506720b7418f80a501f21674310851308b9003e07180c101860344007805500b2018448484170293155422b8bfc80c3104c06840598072103c7af405581a2038c0078413018202ec06180d1044624245fd80591fde155402a82dd083a17240ce80a280b3115c606400f81c6030405d80c301a2088c04f8011000a016407882dd11723ecc007855519c62e6c648400f8022003c0a48bfb083215ba02cc0e3013e0164030812905ba1972071c0bb01860344111809f025a0c84830816d09721acc05580dd002e19d407184c3031a17ec19c8351018e044c5308c11094a27cc7938419185601540c28c64834f0644651819b993e06e464d41918322326407a8c9c83230b8c4af8c9681cb29ac05a40e3846e064a068c0d10336064401780e3035603940d840e3832200bc111833901c63c2c0d340e384460644068819b03520ce477280c10176030c017809f035e007c0718ac30bf6005409e8c1118023da42e9841b1c2631944af8c4c835306a40c841af8462002a0cdc22b0322088c118802f11c621f419c8321070640247728fd911f212bc4778e33124d027e04f847b08f202ac0cd88ae835721f411388888337027c23d8479015606aa04fc19b013e034611b807a813f03440cd81ab018202ec061802f044606bc0d89035013d06c61158076835f0c8419c80bf09c63b940908ac30bf6300460885d31c263194626840501ea315a0d5c02f034d06a601782230706069e118887c815702ac043419b81a2088c0cd812109ae01fa0cdc417033506767ba831f060207aa0cdc0c30aaa115c26b8c66807b00f41f78f5e81a3064420b80d0832322bc074c0e900d5063611b822b0462239203bc077126105de304860513810346068817580d6051c074417388ae3a4a0b0c41102a3105c000823f02a2058447a887c82c305cc190823f082e013c001815102c20b6c82585d5158617ec47a88ef082a0b5422b8e3882c308fc0018151044612d45618b6311f223bc5a58161039d05b625c816c82a3013c0b9823f082e000c4628985047e24540a88225135d05465028321047e1bf448a898502a2412c2ea85fb0be6105422b8d8c82e7105c000416d8156207c043416583f241b208dc31b0015045618f904a81ef0ec423140c781ee010e02182dd023600ac830811505b6048416680c702da059444b888f11160e5c2f784f282cb00ac02181650aaa031c0b98adf05ba046c09081150bf605b483082db059a05d42f983971cfd05d644f88cf098227320b9c043024200ac08d906105ba05942aa85fb0326115c73f8397119905b624480750806124c1ed40c78056103c02181650aaa00ac08a8121010e031c1a786730b72051422b80a71bfe1c2c60281bc818f0484015804302ca155416e811b0bf605cc8159061029a021c2aa8ad502da051467e80c70166328c07a8c9882e710ec2dc809082db17ec2aa82c90121059620b802a82c710dc40f4043808603de209802a808703dc02181212056115c0b188ab02b205920b3c5331cb105960a688a90a66326406081991bcd058e0ac8e5102bb22ac29988a882b30e5c45541579cba39fc0dc8e7081ef103c01540d1846e22c2063cc9d016633ba05ccde91bea06e46ff40a19bce0b8c6f24043828e00aa01dc387055900ae00a802185b60b6401040158056005401d8003206a22ba015c015005500ee00a82de8057034401d88ae802b055c166802f05ba00541188237045623bc03d88e3063217c401587390d821a3478481910c76181c3048927034e2482015c02f01ed005616e802f208a00ac0508159002a02e40179045018e31f200ac2dd005e411401580a102b2055c0218001128e059405c8c7b0166005205ccef10836028a050c2dd005e046c09683211ef2078c80480ab203217ec56184930922125c0438d710142359427f8513010a0d0c189402b85ba00bc08a811b02ba02e47bc90190bf62b0c7c0802b19ad057616e802f02ae046c0218001128e) (ReplayFast.packedGroup 6 0x3f4422d813b028e05ec681414781a6051c6878d1312be34420a3cd031dc2051c0c48d7c828f257c2168d8f052e227a09bc073026e04ee0018554826f00cc01880d300e600a401a8027012e04dc31b81951afd04de7258e671a4610b4169889e80ef387c7148e2b01623472036c02100f1009e0138179026e00dc06380771b0235b4036807900ba06246a7406d812e04dc0bc80771b0235fc03686390c62360a03bc097026e0da4063813b1c5201dc0a3806d0c7218c4716414786d204dc0638077006e01e402e817f1b5d04ee0bc8137006e04ec1de807900ba05ec6e1413b8c6e05e404b8137006e399c1de8f870c6639aa09bc03700be0eac03c40858aaa118c298809d010a1092009c5c7002504d622d80b481cb0c541bb406b8a7a0392003c06b000d040e0818006826704ec003412f82ee001a044c089000d04b60c38006824705b4003411f82c6001a03ac075000d04760fa8006820f04bc0034105903e001a080c11f000d03de083800681e314bc00340eda0c2001a074c44f000d037645c800681b741f400340d39f06001a068cf91000d02a62448006813b130c003409b899e001a04bc477000d024e2628006811f11ec00340858cde001a03dc673000d01be20e800680db1064003406389b2001a02ac4d7000d013626a8006808f134c003404589a2001a01fc4b9000d00ee25b8006807300e46f38a73186500e6281895f185d00be20780068057199400340218826001a00fc09d000d005619b8eaf0e4d004e3118fac800f000c069802104b600ac06880070026006c01f8383158617ec19d8c39002a007a015c04f07a2034c07184c9034207ec010825b101a406477f84bb078e025a010c02101d2001a010c89312e620ac017813511de0344009801b01b61cec35a802112620ce400f802b158617ec61c4021805e23bc18d88f5038e01544c2400180020274009c00120c2413401c8321025a04ec0b686b30156037479c84130bf6130c1a7834708ee05dc0148e130c4202142ad801302523e6c02f81990151006e00d80ab01c5006e010806f08f2006c23480e9033a056c03d882b10b612cc2a381488043006c01d809b0042103440d83d11dfe12ec26483f307de104403d802d0ace172c1e4808e8077013c21e801b064203440178003084228ec2c08387020a01b47008df7016e13f4026814f19aa1b9c4f98f590e0204cc6f58153085a3452010ceff01260c843779019013612ec00d806d206a03742ad8551025204dc56185fb020a01140318364803701b4830809d02da135c01d8021068a044c05584b902da134426b906101ba1acc09d904d064204b4207841313fe00b400d4021813a01b405584b902da135c01d800d09a24134830803902763ce43598321025a04a42ad8021010a104c0168177080218841a38046807702ac16d8fb68003041401781d10001008677f90190dde024c0648f6d002603fc055400182c200040f88241005e013a00bc029082a03b4010803b023a19e4014847902020cdc0c083af01ee01c40398ab102460aa47e382530482005c078411d85b619e201dc02908f200ea010c02908f2040408e8615055a0084163411d8cee03b60148413034102fe56f88b0805302fc23b840f0202047416c83050d6612f454c82890252105c0198909029a2a0c2aa838d00ba15642c680ed042e091467c802914fa028208ec0bf08ee103c080811d02520ebc78889090972051c09d83211c91047605f847702020b6c06381250bb6105c23b840f0d1217ec33c8599030a3a2a05fc0d3017e0e0c00340bf81a600bc08240a988ae02a40ab863520ad02a669e813f19b9027e72a8e6b01ea39fa046c50300a6397a030c06118c101de71581791c3d01ae62c816d013e02dc05e8dfd19e6328401e8e4f14e609d473a4055811a3bfc0034003882a105c208819d01a201ac0b2802f0006001c2fd8ac300aa01dc0548cd714da101460e8f79191237e41bb80bd1bda30e40dc811d1c05015620b8411005e000c1c18ac30bf60c840688415017e138c2e98055002a382c6fc8527187101ae0d18411082e0544035819c8347105c11f80d2833b10440274165882e034a035c06b115d04ee359801681a704ec06988ae827703a445741038ce62ada044c4d7011103a6081813b000600bc074413b809e040e81a809b107e041419284bb0276023481a883f1136026c096810300f6068411b881b10b6159c18d84b30ca21cec35a8723038e068c4138d53067207ec13b4103907e3ab41928fd910d2206c42d81c1106503f608180fc811306740b2808905c639320cece531cfa03d4734419b88023afa0c6c8a90aca22c20c2cc7100a639920c1cc07027e304a0bbc4d5074d05262f883e6827304e40a482e30a4e31720a4cc550a0639a209ccc631cfa04e4737414198da39e45008e62821b038462e8c4b12be318a070c0e11ca6140c72d40e194e6014c73e40df811e315462e81b91895023e0478e5302723932047c053140239a2044c1651cb5020606489ea80af05dc2a940498092002c2b48080800f22bc00388a300ae222419580890446058403d81a1069a0d3c06f80e10152069418d8567028209241258893011e1adc0fe82910219050634586d50d3e1cfc85b8140821b02240b081a1069e015c44480e111ea231406f807b0ace0c6c0d280a9069a))) (q (q (ReplayFast.packedGroup 6 0x540a28049194900560008017018e01fc043807b015602b408d808301de3fc40654013802e0004063807f00f6008c00980150c3a003401b4015802e031c0018ead0bf6323c7d783ed002900ee001858100f6000430e800d1916021464340138002005c063807f010e01ec055800300760c7c06b872700260dec30e80b4807702b4041811b01de032c06a80f30095008e00b8001018e01fc043807b015605a4011800d006e00ec2db86aa80770c7c1e285fc806f322c642862f1905008e0008017018e01fc03d816909ba0cdc1b180150dc6022c776401b802e00dc00080c700fe01ec1de837902d21c9401b83bd06f2146405a4017802e008c00d82db1d5a0e0c09580810251006e01780170036049401086888037005c01780010042039200bc023003600040aa803b008a0134017802107f601443858017074e04a4066873100d20054087403b8042008c03f80178036008c16d800d002d008e01080930002006c011870b0076018c1a7812b0252032439880691d7e043c27484dd09ea17e405a403b8002006c201804d015200ec094806b1d7d00ee00d800105ba16e42fd809080470004017801b02aa008c026842f06ea040409582db134e0242011c02f00360554049800100ea018c1a7812b008237440b480b48037000c0364001800601b4000802706fe00bc04b801b007e03b41908123026627cc0888021005201c42c6401b80420004011801b004e0dfc017809700ba0282011c0210002006c063802706fe000c0178097029a014c059805917c22b54773820d00ed006e01783bd2055000601182dd05b60034000801b00ce26aa00dc02f0002008c16d800d05ba00ec7188097007a0d2c1a28b2100de09fc01f813313e6006c0848ba2807b048c037400180460b74000806f00460b742fd80010076019c63280bd016e32ac01e8d00807701f401d812d0046025c0aa82db05ba09f47e8802b011a0d3c1a1811d023e430420280991f2a008422b80650166340204cd05102f9023604b802305b60034010801680fb008c16d802f05ba00ec006806f003700fc190813313e6006c000818280df17c4235403b80460b6c04b815505ba10f4089845b0bf6003401d834f0121019e0108456807717ec001803b00ce151c0c940679a2e04f40588dec8077382c70686271bfd008e0468023007601f40824023812e04ac09480ff011a019c098802b00420a240378022811b025c094812b005e17ec0108689026a055203ec02f012e04ac09480ff00ce04c4015802100df0a240aa804d080101b6010855480cb300465385031955014e1bf805280bb0dfc06080bb00b203dc029c1910149002600183fb005e00240028b43071e0e9c26e84e7183609542bf405180a201745db8053171501762818a73170d01465298a4f12be291a027c04f00a2017409c80551d26149c73c405d80da013c06f805502810146027805100ba01bc2aa813880bb013c02881391e66037a028c05518d9013e027813b06d20434032805100ba3054202813f181d0196028805d14e6101467f404f805e013c0328bcd1722143c0a14065809e01441fd807d085e0e140748f331cfa01942328e8e80fb000c02785551cb501b62878061805e0dd2027c0611896013c634802f085d019601787310d12039a027c04f0c623172027c04f00ca112452c8051020d0196017838480c3018428180651d22065c6c34065805e013e0278097070901862a180e100aa398a02ec04701363df41fd844d074d016e1e0902a8097023c093403980aa3a72016c04b005a00e2025c02d1d2500e675085ab1c2900b601685a70b5a385a016ce970b52383a011c061011a3a0c5398e58800f001c01180f50a4e313a011cc671402397a00ec3031dca0092007c5cd0b0200742aa800f00aa1e0c0aa804f009a158c0168039069e188c0948023033500e602a87830aaa013c099805c803b007402a8555001e1e0c00b858102aa101433c852b019d007602780550aaa003c3c180170b020c7c393800c802f00e46f48dff00a630d2007c55500aa003c025807d008618a403280b4801f012c7aa805500fa003c069805b0ba2155402286290132005c1ff812f106e007403640178aaa174402a804b01323d5403e80430c5201140a580a700f6160431189e71dce02d404f80170c35026603e8043008a0dfc1fd8027025e0c241818d450131029e03e800f01a61554036404b80fa010c2e8855500aa0114093803312122a0c02f814b0096199c04380ab08ae029c02e809f80f605a42bd404b8936027c03d804b1dce160204fc17500b902760ba818c8133016c18a8078810b181404c40778b0201240cf4071894e199a036c8ab1162056456f809f1a4a10c4728405d915622c4454815915be14cc7284031915222ac0ac8166804f00c401380c7012e027402d8f9b00be01c402e86670052124c031806d010a0dcc02c406d80da01dc4af81891b7d01de0c48dc080db387c4af8e288063009c0638097087a01b40398031006a00cc0148127026e051c07580771ad602c46b741479a36347c09d895f1a4101de21e80eb0a8601dc7e8845b028e38843158e26828f150c058818a81d703ac22d813b1c5503ae075813b1c4503ae21e813b01a601dc7178e3b080610b445580a901d504de04b80c700da00cc093803100e600a401a8027026e) (ReplayFast.packedGroup 5 0x1d2c34786a5000a000c1d940059006001c05d80c305fa03cc002813b02b2316a005c02f11522b7c00688b30446030411a8ec90b42002c00789cb02761594027816b1951005600a822f0002008400640018002007a006cadf100600bc0068565096a118477c4015900200044414013802a000400880128007000c0c64015800602e2009c003116100460008174801b05d445440098002038a003c08f00061554004808f000d002608b8008800f025c000800302ea02fc02a802f02ba397c1c28055005e00040ba8003000e1a1c0c6804e800b0084006837f004e0024017800500be1cdc0558087001e000400180bf028a027473e400d82760014017800f2056022400080030139002602a8005804200bc002800900b6048c0008003017e057472f4009831e048c0008030800b000c5684001800a006c001800100f6037408185fb00de0c7c017858100923a92000c00d000200240028013001a000c02a824100fd002602a811480030034000808f08ad0006006808f00061554000800d0c3a006c2888038800b0b740068003000a0d3c047801b08ae17ec03785551d350016001800d011e004c00d82dd05b6010c0028001008e026c00485b917ba03444d380a909d20ff400e8018801303c400680550006023c2aa804305b60b7400d8013000200247b88011002e00543c1802c8023002426e84e10002003404d80470056000c047801300360b7416d8043000a0e3c1fd8011004a2b22004c001001a026c0238003011e004c00d82dd05b6010c00285550046005c20280330012057a019c555021602ec5904023801a023c03040058aaa07840b8816f09ba00147e48016803700040554013800202ac0178012802f17ec03784570359005630e85fb00ae064c74c8c6f0a4e39ea009c003001a023c00985810092013c090805500fe06640b94013801a01544a1400d804200340178012801b09d400640138006000404380ab0026005400b8581018a02540a28adf009239f200bc00d002e08e456a4015802e004c20280010156053481581a68027005400b800101560534001801b00260b2402f80d90e160464311800d002e031c000800300f224240938315066e3fcc161822105ee07b4120401ba056005a00ac017080e100c00080ab001a05340cc902b0027016405981a6801b00bc0098001002e031c03f808700f602ac78380a3063e1c9c30e800d015e03f47fe8dda8027006c0008017018e01fc04380ab0006004c03980350066155400781e9024e00540628095046e03e200ac001002e031c03f80870076069c19b872705ee3512009c001002e031c03f80870156000c009800f01ae)) (q (ReplayFast.packedGroup 1 0x51456f88a91006001c2b2800301b6003c09d8e7c8007200c003815d009a03ea000c021002a000456f8803005200bc44c832d0016130430386590e92) (ReplayFast.packedGroup 0 0x10022007a000c01300020024043802f0042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26243 : (runProg 6 (evenMask 217) (s26243,get4 s26243 0) p26243).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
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
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h20 h60 h62 h64 h72 h79 h80 h84 h103 h104 h106 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u16 (R u15 (R u8 Z779 8) 15) 16)
  have u12 := (R u16 (R u15 (R u8 Z782 8) 15) 16)
  have u32 := (R u16 (R u15 (R u8 Z785 8) 15) 16)
  have u48 := (R u16 (R u15 (R u8 Z786 8) 15) 16)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s26243 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4907 u12 12) u14 14),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1171,Z5785,Z1171,Z1171⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6728,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7668,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u1 Z195 1),(R Z5101 u14 14),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1353,Z6080,Z1353,Z1353⟩,⟨(R (R Z2292 u106 106) u124 124),Z6966,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7821,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z548,(R Z5458 u32 32),Z548,Z548⟩,⟨(R u93 Z1490 93),Z6376,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2525 49),Z7160,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3729⟩,⟨⟨(R u20 Z994 20),Z5616,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1787 u39 39),(R Z6532 u64 64),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2784 u126 126),Z7533,(R Z2784 u126 126),(R Z2784 u126 126)⟩,(R Z4326 u32 32)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4970 u12 12),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1200,(R Z5853 u48 48),Z1200,Z1200⟩,⟨(R u104 (R Z2082 u72 72) 104),Z6803,(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,⟨(R Z3050 u124 124),Z7690,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z296 u72 72),(R Z5132 u14 14),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1381,Z6146,Z1381,Z1381⟩,⟨(R u109 Z2321 109),(R Z7008 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3463,(R Z7845 u64 64),Z3463,Z3463⟩⟩,⟨⟨Z611,(R Z5494 u48 48),Z611,Z611⟩,⟨(R u93 Z1529 93),Z6410,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2575,Z7242,Z2575,Z2575⟩,Z3829⟩,⟨⟨(R u20 Z1014 20),(R (R Z5658 u32 32) u48 48),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1833,(R Z6568 u64 64),Z1833,Z1833⟩,⟨(R u103 Z2833 103),Z7571,(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z4418⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5008 u12 12) u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5984,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2198,Z6835,Z2198,Z2198⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7726 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(R (R Z5158 u14 14) u106 106),(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1407,Z6212,Z1407,Z1407⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z7094 u64 64),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,Z3566⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R Z5538 u32 32),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u93 Z1594 93),(R Z6448 u64 64),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2617 113),Z7364,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3880⟩,⟨⟨Z1116,Z5704,Z1116,Z1116⟩,⟨Z1859,Z6640,Z1859,Z1859⟩,⟨Z2873,Z7598,Z2873,Z2873⟩,(R Z4496 u48 48)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5042 u12 12) u48 48),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1321,Z6020,Z1321,Z1321⟩,⟨Z2238,(R Z6868 u64 64),Z2238,Z2238⟩,⟨Z3243,Z7761,Z3243,Z3243⟩⟩,⟨⟨Z491,Z5425,Z491,Z491⟩,⟨(R (R Z1463 u84 84) u124 124),Z6272,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u113 Z2508 113),Z7125,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3639⟩,⟨⟨Z934,(R Z5591 u106 106),Z934,Z934⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6488,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2731,Z7506,Z2731,Z2731⟩,(R Z4132 u14 14)⟩,⟨⟨Z1138,(R (R Z5743 u32 32) u48 48),Z1138,Z1138⟩,⟨(R Z1946 u40 40),Z6678,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2928 113),Z7641,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4602 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4914 u12 12) u14 14) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1177,(R Z5801 u106 106),Z1177,Z1177⟩,⟨(R u103 Z2022 103),Z6737,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u60 Z3009 60),Z7673,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z5110 u14 14) u48 48),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1357,Z6094,Z1357,Z1357⟩,⟨(R u45 Z2299 45),Z6979,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3320,Z7830,Z3320,Z3320⟩⟩,⟨⟨(R Z561 u79 79),(R Z5466 u106 106),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1494 93),Z6384,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2532 49),Z7165,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3763⟩,⟨⟨(R u20 Z998 20),Z5624,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1800,Z6544,Z1800,Z1800⟩,⟨Z2796,Z7549,Z2796,Z2796⟩,(R Z4352 u48 48)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4985 u12 12),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1205,Z5954,Z1205,Z1205⟩,⟨(R Z2133 u106 106),Z6813,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 Z3056 60),Z7698,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),(R (R Z5139 u14 14) u32 32),(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,⟨Z1385,Z6156,Z1385,Z1385⟩,⟨(R u109 Z2325 109),Z7022,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3500⟩,⟨⟨(R Z616 u80 80),Z5505,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1553,Z6422,Z1553,Z1553⟩,⟨(R u49 Z2587 49),Z7285,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3859⟩,⟨⟨(R u93 Z1070 93),Z5668,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1847,Z6580,Z1847,Z1847⟩,⟨Z2844,Z7576,Z2844,Z2844⟩,(R Z4444 u106 106)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5016 u12 12) u48 48),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1254,Z5992,Z1254,Z1254⟩,⟨Z2217,Z6842,Z2217,Z2217⟩,⟨(R u62 Z3176 62),Z7734,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R u65 Z434 65),(R Z5164 u14 14),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1411,Z6226,Z1411,Z1411⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7102,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3578⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5547,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1643,Z6456,Z1643,Z1643⟩,⟨(R u20 Z2647 20),Z7390,(R u20 Z2647 20),(R u20 Z2647 20)⟩,Z3884⟩,⟨⟨Z1120,(R (R Z5712 u32 32) u48 48),Z1120,Z1120⟩,⟨(R u104 Z1863 104),(R Z6652 u64 64),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u104 Z2878 104),Z7618,(R u104 Z2878 104),(R u104 Z2878 104)⟩,(R Z4514 u32 32)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5050 u12 12) u48 48),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1329,(R Z6028 u64 64),Z1329,Z1329⟩,⟨Z2242,Z6875,Z2242,Z2242⟩,⟨Z3260,Z7777,Z3260,Z3260⟩⟩,⟨⟨Z502,Z5433,Z502,Z502⟩,⟨(R u29 Z1469 29),(R Z6290 u64 64),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2512 113),Z7130,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3649⟩,⟨⟨Z979,Z5597,Z979,Z979⟩,⟨Z1712,Z6496,Z1712,Z1712⟩,⟨Z2750,(R Z7511 u64 64),Z2750,Z2750⟩,(R (R Z4148 u14 14) u32 32)⟩,⟨⟨Z1144,Z5755,Z1144,Z1144⟩,⟨(R u104 Z1951 104),(R Z6688 u64 64),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2942,Z7646,Z2942,Z2942⟩,(R Z4652 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4920 u12 12) u14 14),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1182,(R Z5807 u48 48),Z1182,Z1182⟩,⟨(R u104 (R u103 Z2059 103) 104),Z6745,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z3042,Z7679,Z3042,Z3042⟩⟩,⟨⟨Z281,(R Z5121 u14 14),Z281,Z281⟩,⟨Z1362,Z6106,Z1362,Z1362⟩,⟨(R u109 Z2313 109),Z6986,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3395,Z7835,Z3395,Z3395⟩⟩,⟨⟨Z593,Z5472,Z593,Z593⟩,⟨(R u93 Z1498 93),Z6394,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2552 113),Z7208,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3774⟩,⟨⟨(R u20 Z1002 20),(R Z5637 u106 106),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1818,Z6552,Z1818,Z1818⟩,⟨Z2817,(R Z7556 u64 64),Z2817,Z2817⟩,Z4370⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4996 u12 12),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 (R u8 Z1213 8) 20),Z5962,(R u20 (R u8 Z1213 8) 20),(R u20 (R u8 Z1213 8) 20)⟩,⟨Z2156,Z6820,Z2156,Z2156⟩,⟨(R u60 Z3066 60),Z7715,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z5144 u14 14) u32 32),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1391,Z6178,Z1391,Z1391⟩,⟨(R u45 Z2334 45),Z7029,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3528⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5516 u48 48),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z6430,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2603 113),Z7334,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3868⟩,⟨⟨(R u93 Z1083 93),Z5676,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 Z1851 104),Z6592,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2865 u40 40) u64 64),Z7581,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩,Z4454⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5023 u12 12),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1287 93),Z6004,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2223,Z6849,Z2223,Z2223⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7748,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5178 u14 14) u48 48),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u60 Z1417 60),Z6242,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u104 Z2469 104),Z7111,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3593⟩,⟨⟨(R u20 Z894 20),(R (R Z5567 u48 48) u106 106),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1653 u80 80),Z6468,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2677 u84 84),Z7494,(R Z2677 u84 84),(R Z2677 u84 84)⟩,(R Z4062 u12 12)⟩,⟨⟨Z1125,(R Z5719 u32 32),Z1125,Z1125⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6662,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u104 Z2882 104),Z7625,(R u104 Z2882 104),(R u104 Z2882 104)⟩,(R (R Z4526 u32 32) u106 106)⟩⟩,⟨⟨⟨Z176,(R Z5090 u14 14),Z176,Z176⟩,⟨Z1336,Z6046,Z1336,Z1336⟩,⟨(R u60 Z2256 60),(R Z6882 u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3299,Z7784,Z3299,Z3299⟩⟩,⟨⟨(R Z510 u106 106),Z5439,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u29 Z1477 29),Z6354,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2516 113),Z7139,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3707⟩,⟨⟨(R Z984 u84 84),(R Z5602 u32 32),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1736,Z6508,Z1736,Z1736⟩,⟨Z2764,Z7516,Z2764,Z2764⟩,(R (R Z4170 u14 14) u48 48)⟩,⟨⟨Z1148,(R Z5768 u106 106),Z1148,Z1148⟩,⟨(R u104 Z1965 104),Z6696,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u62 (R u60 Z2959 60) 62),(R Z7651 u64 64),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩,(R Z4676 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4960 u12 12),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1196,(R Z5839 u106 106),Z1196,Z1196⟩,⟨(R u104 Z2067 104),Z6794,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R Z3046 u124 124),Z7685,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z292,(R (R Z5127 u14 14) u32 32),Z292,Z292⟩,⟨Z1370,Z6126,Z1370,Z1370⟩,⟨(R u109 Z2317 109),Z6994,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3422,Z7840,Z3422,Z3422⟩⟩,⟨⟨Z601,Z5480,Z601,Z601⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6402,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2556 113),(R Z7237 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3820⟩,⟨⟨(R u20 Z1006 20),(R Z5643 u48 48),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1826,Z6560,Z1826,Z1826⟩,⟨(R u103 Z2823 103),Z7564,(R u103 Z2823 103),(R u103 Z2823 103)⟩,(R Z4396 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5003 u12 12) u32 32),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1229,Z5976,Z1229,Z1229⟩,⟨Z2160,Z6826,Z2160,Z2160⟩,⟨(R (R u60 Z3073 60) u64 64),Z7720,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u8 Z359 8),(R Z5151 u14 14),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1396,Z6192,Z1396,Z1396⟩,⟨(R u109 Z2359 109),Z7083,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3538⟩,⟨⟨(R Z720 u80 80),Z5528,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1581 93),Z6438,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2613 113),Z7341,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3876⟩,⟨⟨Z1107,(R Z5693 u48 48),Z1107,Z1107⟩,⟨(R u104 Z1855 104),Z6632,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u104 Z2869 104),Z7585,(R u104 Z2869 104),(R u104 Z2869 104)⟩,Z4474⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5036 u12 12) u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1304,Z6012,Z1304,Z1304⟩,⟨Z2231,(R Z6855 u64 64),Z2231,Z2231⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7753 u64 64),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z5186 u14 14) u48 48),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1442,Z6254,Z1442,Z1442⟩,⟨(R Z2484 u80 80),Z7116,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3620⟩,⟨⟨(R Z930 u84 84),(R Z5577 u48 48),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1657 u80 80),Z6478,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2682 49),Z7499,(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R Z4104 u12 12) u48 48)⟩,⟨⟨Z1133,(R (R Z5734 u32 32) u106 106),Z1133,Z1133⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6670 u64 64),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u104 Z2886 104),(R Z7632 u64 64),(R u104 Z2886 104),(R u104 Z2886 104)⟩,(R Z4538 u32 32)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5095 u14 14) u106 106),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1347,Z6062,Z1347,Z1347⟩,⟨Z2277,Z6896,Z2277,Z2277⟩,⟨(R (R Z3312 u124 124) u126 126),(R Z7790 u64 64),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨Z541,(R Z5449 u48 48),Z541,Z541⟩,⟨(R u93 Z1486 93),Z6362,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2521 113),Z7155,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3718⟩,⟨⟨(R u20 Z990 20),Z5608,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1761,Z6518,Z1761,Z1761⟩,⟨Z2779,Z7520,Z2779,Z2779⟩,Z4314⟩,⟨⟨Z1161,Z5775,Z1161,Z1161⟩,⟨Z1975,(R Z6712 u64 64),Z1975,Z1975⟩,⟨(R (R Z2994 u124 124) u126 126),Z7657,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩,(R Z4706 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4910 u12 12) u14 14) u32 32),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1172,(R Z5796 u106 106),Z1172,Z1172⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6734,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2999,Z7670,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z5104 u14 14) u32 32),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1354,Z6082,Z1354,Z1354⟩,⟨(R (R Z2294 u106 106) u124 124),Z6971,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3317,(R Z7822 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z554,(R (R Z5459 u32 32) u48 48),Z554,Z554⟩,⟨(R u93 Z1491 93),Z6378,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2527 49),Z7161,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3735⟩,⟨⟨(R u20 Z995 20),(R Z5618 u106 106),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1788 u39 39),Z6534,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2785 u126 126),Z7536,(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z4334⟩⟩,⟨⟨⟨Z35,(R (R Z4972 u12 12) u106 106),Z35,Z35⟩,⟨Z1201,(R Z5856 u48 48),Z1201,Z1201⟩,⟨(R u45 Z2084 45),Z6806,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3051,Z7691,Z3051,Z3051⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z5133 u14 14) u48 48),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1382,Z6148,Z1382,Z1382⟩,⟨(R u109 Z2322 109),Z7016,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3464,Z7846,Z3464,Z3464⟩⟩,⟨⟨(R Z612 u80 80),Z5495,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1531 93),Z6412,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2576 49),Z7259,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3830⟩,⟨⟨Z1042,(R Z5659 u32 32),Z1042,Z1042⟩,⟨Z1834,Z6574,Z1834,Z1834⟩,⟨Z2835,Z7572,Z2835,Z2835⟩,Z4422⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5012 u12 12),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1251 u72 72),Z5986,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2199,Z6836,Z2199,Z2199⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7729 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R Z5159 u14 14),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1408,Z6214,Z1408,Z1408⟩,⟨(R u109 Z2409 109),Z7095,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3572⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5544 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1637,Z6450,Z1637,Z1637⟩,⟨Z2628,Z7377,Z2628,Z2628⟩,Z3881⟩,⟨⟨Z1117,(R Z5708 u32 32),Z1117,Z1117⟩,⟨Z1860,Z6644,Z1860,Z1860⟩,⟨(R u104 Z2874 104),Z7599,(R u104 Z2874 104),(R u104 Z2874 104)⟩,Z4498⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5043 u12 12),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1322,Z6022,Z1322,Z1322⟩,⟨Z2239,Z6869,Z2239,Z2239⟩,⟨Z3244,(R Z7762 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z496,(R Z5426 u48 48),Z496,Z496⟩,⟨(R (R Z1464 u84 84) u124 124),Z6274,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u113 Z2509 113),Z7126,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3642⟩,⟨⟨Z936,Z5592,Z936,Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6490 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2734,Z7507,Z2734,Z2734⟩,(R Z4134 u14 14)⟩,⟨⟨Z1140,(R (R Z5746 u32 32) u48 48),Z1140,Z1140⟩,⟨(R Z1947 u40 40),Z6680,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2933 113),(R Z7642 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4604 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4915 u12 12) u14 14),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1179,(R Z5802 u48 48),Z1179,Z1179⟩,⟨(R u103 Z2029 103),Z6741,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z3018,Z7675,Z3018,Z3018⟩⟩,⟨⟨Z244,(R Z5115 u14 14),Z244,Z244⟩,⟨Z1358,(R Z6098 u64 64),Z1358,Z1358⟩,⟨(R u45 Z2303 45),Z6980,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3323,(R Z7831 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z562,Z5467,Z562,Z562⟩,⟨(R u93 Z1495 93),Z6386,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2549 113),Z7170,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3765⟩,⟨⟨(R u20 Z999 20),(R Z5632 u106 106),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u103 Z1808 103),Z6546,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2810 u39 39),Z7552,(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z4354⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4986 u12 12) u48 48),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 (R u8 Z1207 8) 20),Z5956,(R u20 (R u8 Z1207 8) 20),(R u20 (R u8 Z1207 8) 20)⟩,⟨Z2150,Z6815,Z2150,Z2150⟩,⟨(R u60 Z3060 60),Z7699,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u103 Z342 103),(R (R (R Z5141 u14 14) u32 32) u106 106),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1386,Z6158,Z1386,Z1386⟩,⟨(R u109 Z2326 109),Z7024,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3506⟩,⟨⟨(R Z617 u80 80),(R Z5510 u32 32),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1564 29),Z6424,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2589 49),Z7290,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3860⟩,⟨⟨(R u93 Z1076 93),Z5671,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1848,Z6582,Z1848,Z1848⟩,⟨Z2847,(R Z7577 u64 64),Z2847,Z2847⟩,Z4448⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5017 u12 12),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1255 29),Z5994,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2218,Z6843,Z2218,Z2218⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7735,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5173 u14 14) u48 48) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,(R Z6230 u64 64),Z1412,Z1412⟩,⟨(R u109 Z2420 109),Z7104,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3579⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5552 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1645,Z6458,Z1645,Z1645⟩,⟨(R u60 (R u20 Z2648 20) 60),Z7489,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩,Z3885⟩,⟨⟨Z1121,(R Z5713 u32 32),Z1121,Z1121⟩,⟨Z1864,Z6654,Z1864,Z1864⟩,⟨Z2879,Z7620,Z2879,Z2879⟩,(R Z4515 u32 32)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5053 u12 12),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1330,Z6030,Z1330,Z1330⟩,⟨Z2244,Z6876,Z2244,Z2244⟩,⟨Z3261,Z7779,Z3261,Z3261⟩⟩,⟨⟨Z506,Z5434,Z506,Z506⟩,⟨(R u29 Z1470 29),(R Z6292 u64 64),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2513 113),Z7131,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3672⟩,⟨⟨Z980,(R Z5598 u32 32),Z980,Z980⟩,⟨Z1723,Z6498,Z1723,Z1723⟩,⟨(R u62 Z2754 62),Z7512,(R u62 Z2754 62),(R u62 Z2754 62)⟩,(R Z4154 u14 14)⟩,⟨⟨Z1145,(R Z5756 u48 48),Z1145,Z1145⟩,⟨(R u104 Z1954 104),Z6690,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2946,Z7647,Z2946,Z2946⟩,(R (R Z4656 u48 48) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4955 u12 12) u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1186,(R Z5810 u48 48),Z1186,Z1186⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6767,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z3043,Z7680,Z3043,Z3043⟩⟩,⟨⟨Z282,(R (R Z5122 u14 14) u48 48),Z282,Z282⟩,⟨Z1363,Z6114,Z1363,Z1363⟩,⟨(R u109 Z2314 109),Z6989,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3412,(R Z7836 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z594,(R Z5474 u106 106),Z594,Z594⟩,⟨(R u93 Z1499 93),Z6396,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2553 113),Z7209,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3810⟩,⟨⟨(R u20 Z1003 20),(R Z5638 u48 48),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1820,Z6554,Z1820,Z1820⟩,⟨Z2820,Z7558,Z2820,Z2820⟩,Z4374⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4997 u12 12) u48 48),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z1214 20),Z5966,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2157,Z6822,Z2157,Z2157⟩,⟨(R u60 Z3067 60),Z7716,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(R (R Z5147 u14 14) u32 32),(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1393,Z6182,Z1393,Z1393⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7034,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3530⟩,⟨⟨Z715,Z5520,Z715,Z715⟩,⟨(R u29 Z1568 29),Z6432,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2604 113),Z7336,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3873⟩,⟨⟨Z1091,(R (R Z5688 u48 48) u106 106),Z1091,Z1091⟩,⟨Z1852,Z6596,Z1852,Z1852⟩,⟨(R (R Z2866 u40 40) u64 64),Z7582,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩,Z4466⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5024 u12 12) u48 48),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1292 93),Z6006,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2224,Z6850,Z2224,Z2224⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7749,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z455,(R Z5179 u14 14),Z455,Z455⟩,⟨(R u60 (R u20 Z1422 20) 60),Z6244,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u104 Z2472 104),Z7112,(R u104 Z2472 104),(R u104 Z2472 104)⟩,Z3594⟩,⟨⟨Z901,(R Z5571 u106 106),Z901,Z901⟩,⟨Z1654,Z6470,Z1654,Z1654⟩,⟨(R (R Z2678 u84 84) u124 124),Z7495,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,(R Z4066 u12 12)⟩,⟨⟨Z1127,(R (R Z5720 u32 32) u48 48),Z1127,Z1127⟩,⟨(R u109 Z1905 109),Z6664,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u104 Z2883 104),(R Z7626 u64 64),(R u104 Z2883 104),(R u104 Z2883 104)⟩,(R Z4530 u32 32)⟩⟩,⟨⟨⟨Z182,(R (R Z5091 u14 14) u32 32),Z182,Z182⟩,⟨Z1341,Z6050,Z1341,Z1341⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z6883 u64 64),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3300,Z7785,Z3300,Z3300⟩⟩,⟨⟨Z512,Z5442,Z512,Z512⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6356,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2517 113),(R Z7144 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3708⟩,⟨⟨(R Z985 u84 84),(R (R Z5603 u32 32) u48 48),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1737,Z6510,Z1737,Z1737⟩,⟨Z2770,Z7517,Z2770,Z2770⟩,(R (R Z4172 u14 14) u48 48)⟩,⟨⟨Z1154,(R (R Z5769 u48 48) u106 106),Z1154,Z1154⟩,⟨(R u104 Z1966 104),Z6704,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u60 Z2962 60),Z7653,(R u60 Z2962 60),(R u60 Z2962 60)⟩,Z4678⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4961 u12 12) u48 48),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1197,(R (R Z5843 u48 48) u106 106),Z1197,Z1197⟩,⟨(R u104 Z2068 104),Z6795,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R Z3047 u124 124),(R Z7686 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z293,(R Z5128 u14 14),Z293,Z293⟩,⟨Z1374,Z6130,Z1374,Z1374⟩,⟨(R u109 Z2318 109),Z6995,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3427,(R Z7841 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z605,(R (R Z5489 u48 48) u106 106),Z605,Z605⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6404,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2557 113),Z7238,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3823⟩,⟨⟨(R u20 Z1007 20),(R Z5646 u48 48),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1827,Z6562,Z1827,Z1827⟩,⟨(R u103 Z2827 103),(R Z7565 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩,(R Z4402 u48 48)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5005 u12 12) u32 32) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1231,Z5978,Z1231,Z1231⟩,⟨Z2162,(R Z6828 u64 64),Z2162,Z2162⟩,⟨(R (R u60 Z3074 60) u64 64),Z7721,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R (R Z5152 u14 14) u48 48),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1401,Z6200,Z1401,Z1401⟩,⟨(R u109 Z2364 109),Z7084,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3540⟩,⟨⟨(R Z721 u80 80),(R Z5532 u32 32),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1583 93),Z6440,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2614 113),(R Z7342 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3877⟩,⟨⟨Z1108,Z5694,Z1108,Z1108⟩,⟨(R u104 Z1856 104),Z6634,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2870,Z7586,Z2870,Z2870⟩,Z4476⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5037 u12 12) u48 48) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1307,Z6014,Z1307,Z1307⟩,⟨Z2235,Z6863,Z2235,Z2235⟩,⟨(R (R Z3235 u61 61) u64 64),Z7754,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z5418,(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨Z1445,Z6266,Z1445,Z1445⟩,⟨(R u49 Z2505 49),Z7121,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3632⟩,⟨⟨(R Z931 u84 84),(R Z5580 u48 48),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1658 u80 80),Z6482,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2708 113),(R Z7500 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4106 u12 12)⟩,⟨⟨Z1134,(R (R Z5737 u32 32) u106 106),Z1134,Z1134⟩,⟨Z1924,(R Z6672 u64 64),Z1924,Z1924⟩,⟨(R u49 Z2895 49),Z7636,(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4550 u32 32)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z5096 u14 14),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1348,Z6068,Z1348,Z1348⟩,⟨Z2286,Z6946,Z2286,Z2286⟩,⟨(R (R Z3313 u124 124) u126 126),Z7794,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨Z542,Z5450,Z542,Z542⟩,⟨(R u93 Z1487 93),Z6366,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2522,Z7156,Z2522,Z2522⟩,Z3719⟩,⟨⟨(R u20 Z991 20),(R Z5610 u106 106),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1762 u106 106),Z6520,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2781 u126 126),(R Z7521 u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z4316⟩,⟨⟨Z1167,Z5778,Z1167,Z1167⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6713,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z7658,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩,(R Z4708 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4911 u12 12) u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1173,(R (R Z5797 u48 48) u106 106),Z1173,Z1173⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6735,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u60 Z3005 60),Z7671,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u65 Z226 65),(R Z5105 u14 14),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1355,Z6086,Z1355,Z1355⟩,⟨(R u45 Z2297 45),Z6975,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3318,Z7825,Z3318,Z3318⟩⟩,⟨⟨(R Z559 u79 79),(R Z5460 u32 32),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1492 93),Z6380,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2528 49),(R Z7162 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3737⟩,⟨⟨(R u20 Z996 20),(R Z5620 u48 48),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1789,Z6536,Z1789,Z1789⟩,⟨(R Z2786 u126 126),Z7546,(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z4336⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4973 u12 12),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z1202 20),Z5859,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u109 Z2121 109),Z6807,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3054 60),Z7694,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z299 u72 72),(R Z5137 u14 14),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1383,Z6150,Z1383,Z1383⟩,⟨(R u109 Z2323 109),Z7017,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3465,(R Z7847 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R Z613 u80 80),(R Z5499 u48 48),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1532 93),Z6414,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2578 49),Z7272,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3833⟩,⟨⟨(R u29 Z1044 29),(R Z5665 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1838,Z6576,Z1838,Z1838⟩,⟨Z2840,Z7573,Z2840,Z2840⟩,(R Z4426 u32 32)⟩⟩,⟨⟨⟨Z88,(R (R Z5014 u12 12) u106 106),Z88,Z88⟩,⟨(R (R Z1252 u72 72) u84 84),Z5988,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2209,Z6839,Z2209,Z2209⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7730,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R u8 Z376 8) u40 40),(R (R Z5160 u14 14) u48 48),(R (R u8 Z376 8) u40 40),(R (R u8 Z376 8) u40 40)⟩,⟨Z1409,Z6220,Z1409,Z1409⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7096,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3575⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5545,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1639,Z6452,Z1639,Z1639⟩,⟨(R u60 Z2645 60),Z7383,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3882⟩,⟨⟨Z1118,(R (R Z5710 u32 32) u106 106),Z1118,Z1118⟩,⟨(R u104 Z1861 104),Z6648,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u104 Z2876 104),Z7612,(R u104 Z2876 104),(R u104 Z2876 104)⟩,Z4510⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5046 u12 12),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1327,Z6024,Z1327,Z1327⟩,⟨Z2240,Z6871,Z2240,Z2240⟩,⟨Z3258,(R Z7767 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z497,Z5427,Z497,Z497⟩,⟨(R (R Z1465 u84 84) u124 124),Z6284,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u113 Z2510 113),(R Z7127 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3644⟩,⟨⟨(R u20 Z941 20),(R Z5593 u48 48),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6492 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u62 Z2748 62),Z7509,(R u62 Z2748 62),(R u62 Z2748 62)⟩,(R Z4138 u14 14)⟩,⟨⟨Z1142,(R Z5749 u32 32),Z1142,Z1142⟩,⟨(R Z1948 u40 40),Z6682,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2934 113),Z7643,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4916 u12 12) u14 14) u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1180,Z5803,Z1180,Z1180⟩,⟨(R u104 (R u103 Z2057 103) 104),Z6742,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z3037,Z7676,Z3037,Z3037⟩⟩,⟨⟨Z247,(R Z5117 u14 14),Z247,Z247⟩,⟨Z1359,(R Z6100 u64 64),Z1359,Z1359⟩,⟨(R u45 Z2306 45),(R Z6981 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3333,(R Z7832 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R Z563 u79 79),(R Z5468 u48 48),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1496 93),Z6388,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2550 113),(R Z7172 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3767⟩,⟨⟨(R u20 Z1000 20),(R (R Z5633 u48 48) u106 106),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u103 Z1809 103),Z6548,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2813 u39 39),Z7554,(R Z2813 u39 39),(R Z2813 u39 39)⟩,Z4356⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4987 u12 12),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z1208 20),Z5958,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2151,Z6818,Z2151,Z2151⟩,⟨(R u60 Z3061 60),Z7702,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z5142 u14 14) u32 32),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1388,(R Z6166 u64 64),Z1388,Z1388⟩,⟨(R u109 Z2328 109),Z7027,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3512⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5511,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z6426,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2591 49),Z7320,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3861⟩,⟨⟨(R u93 Z1077 93),(R Z5673 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1849 104),Z6584,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2853,Z7578,Z2853,Z2853⟩,(R Z4450 u48 48)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5020 u12 12),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1281 93),Z5996,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2219,Z6845,Z2219,Z2219⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7736,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5174 u14 14) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1413,(R Z6232 u64 64),Z1413,Z1413⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z7106 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3589⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5553,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1647,Z6460,Z1647,Z1647⟩,⟨(R Z2675 u124 124),Z7490,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3886⟩,⟨⟨Z1122,(R Z5716 u32 32),Z1122,Z1122⟩,⟨Z1868,Z6656,Z1868,Z1868⟩,⟨(R u104 Z2880 104),Z7621,(R u104 Z2880 104),(R u104 Z2880 104)⟩,(R Z4516 u32 32)⟩⟩,⟨⟨⟨Z141,(R Z5088 u14 14),Z141,Z141⟩,⟨Z1333,Z6034,Z1333,Z1333⟩,⟨(R u60 Z2245 60),(R Z6877 u64 64),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3263,(R Z7781 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R Z507 u106 106),(R Z5436 u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u29 Z1473 29),Z6350,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2514 113),Z7132,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3675⟩,⟨⟨Z981,(R Z5599 u32 32),Z981,Z981⟩,⟨Z1734,Z6500,Z1734,Z1734⟩,⟨Z2757,Z7513,Z2757,Z2757⟩,(R (R Z4164 u14 14) u106 106)⟩,⟨⟨Z1146,Z5757,Z1146,Z1146⟩,⟨(R u104 Z1962 104),Z6692,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u60 Z2949 60),Z7649,(R u60 Z2949 60),(R u60 Z2949 60)⟩,(R Z4658 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4956 u12 12),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1193,Z5813,Z1193,Z1193⟩,⟨(R u104 (R u103 Z2062 103) 104),Z6774,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨Z3044,(R Z7681 u64 64),Z3044,Z3044⟩⟩,⟨⟨Z290,(R Z5123 u14 14),Z290,Z290⟩,⟨Z1368,Z6118,Z1368,Z1368⟩,⟨(R u109 Z2315 109),(R Z6991 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3413,Z7838,Z3413,Z3413⟩⟩,⟨⟨Z599,(R Z5476 u48 48),Z599,Z599⟩,⟨Z1500,(R Z6398 u64 64),Z1500,Z1500⟩,⟨(R u113 Z2554 113),Z7233,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3816⟩,⟨⟨(R u20 Z1004 20),Z5639,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1821,Z6556,Z1821,Z1821⟩,⟨(R u103 Z2821 103),Z7559,(R u103 Z2821 103),(R u103 Z2821 103)⟩,(R Z4378 u32 32)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4998 u12 12),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u8 Z1217 8),Z5968,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2158,Z6823,Z2158,Z2158⟩,⟨(R u60 Z3068 60),Z7718,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u8 Z356 8),(R Z5148 u14 14),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1394,Z6184,Z1394,Z1394⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7055,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3531⟩,⟨⟨(R Z718 u80 80),Z5522,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z6434,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2605 113),Z7337,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3874⟩,⟨⟨Z1095,(R Z5689 u106 106),Z1095,Z1095⟩,⟨Z1853,(R Z6600 u64 64),Z1853,Z1853⟩,⟨Z2867,Z7583,Z2867,Z2867⟩,Z4468⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5025 u12 12),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1293 93),Z6008,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2225,Z6851,Z2225,Z2225⟩,⟨Z3211,Z7751,Z3211,Z3211⟩⟩,⟨⟨Z459,(R Z5182 u14 14),Z459,Z459⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6246,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u104 Z2475 104),Z7113,(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3596⟩,⟨⟨Z908,(R Z5572 u48 48),Z908,Z908⟩,⟨(R Z1655 u80 80),Z6472,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2679 u84 84) u124 124),Z7496,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,(R (R Z4078 u12 12) u32 32)⟩,⟨⟨Z1131,(R Z5721 u32 32),Z1131,Z1131⟩,⟨(R u109 Z1906 109),Z6666,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2884,Z7630,Z2884,Z2884⟩,(R (R Z4534 u32 32) u48 48)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R Z5092 u14 14),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1344,Z6054,Z1344,Z1344⟩,⟨Z2273,Z6887,Z2273,Z2273⟩,⟨Z3310,(R Z7786 u64 64),Z3310,Z3310⟩⟩,⟨⟨(R u15 Z531 15),Z5444,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1484 93),Z6358,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2518 113),Z7152,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3710⟩,⟨⟨(R Z986 u84 84),(R Z5604 u32 32),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1759 u106 106),Z6512,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2773,Z7518,Z2773,Z2773⟩,(R Z4174 u14 14)⟩,⟨⟨Z1155,(R Z5770 u106 106),Z1155,Z1155⟩,⟨Z1969,(R Z6706 u64 64),Z1969,Z1969⟩,⟨(R u62 Z2965 62),Z7654,(R u62 Z2965 62),(R u62 Z2965 62)⟩,(R Z4694 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4962 u12 12),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1198,(R (R Z5846 u48 48) u106 106),Z1198,Z1198⟩,⟨(R u104 Z2070 104),Z6800,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R Z3048 u124 124),(R Z7687 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z294 u72 72),(R Z5129 u14 14),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1375,Z6136,Z1375,Z1375⟩,⟨(R u109 Z2319 109),Z7002,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3460,(R Z7842 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z606,(R Z5490 u106 106),Z606,Z606⟩,⟨(R u93 Z1527 93),Z6406,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2558 113),Z7239,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3826⟩,⟨⟨(R u20 Z1008 20),Z5649,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1828,Z6564,Z1828,Z1828⟩,⟨(R u103 Z2830 103),(R Z7566 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩,(R Z4404 u48 48)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5006 u12 12) u32 32),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1236,Z5980,Z1236,Z1236⟩,⟨Z2189,Z6833,Z2189,Z2189⟩,⟨(R (R u60 Z3075 60) u64 64),Z7724,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(R Z5153 u14 14),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1404,Z6208,Z1404,Z1404⟩,⟨(R u45 Z2394 45),Z7089,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3563⟩,⟨⟨Z722,(R (R Z5535 u32 32) u106 106),Z722,Z722⟩,⟨(R u93 Z1590 93),Z6444,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2615 113),Z7347,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3878⟩,⟨⟨Z1111,(R Z5698 u48 48),Z1111,Z1111⟩,⟨(R u104 Z1857 104),Z6636,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2871,(R Z7587 u64 64),Z2871,Z2871⟩,Z4490⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5038 u12 12) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1315,Z6016,Z1315,Z1315⟩,⟨Z2236,Z6864,Z2236,Z2236⟩,⟨(R Z3237 u61 61),Z7756,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z486,(R Z5420 u32 32),Z486,Z486⟩,⟨Z1451,Z6268,Z1451,Z1451⟩,⟨(R u113 Z2506 113),Z7122,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3633⟩,⟨⟨(R Z932 u84 84),(R Z5587 u32 32),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6484,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2713 113),Z7501,(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4118 u12 12)⟩,⟨⟨Z1135,(R (R Z5738 u32 32) u48 48),Z1135,Z1135⟩,⟨Z1930,Z6674,Z1930,Z1930⟩,⟨(R Z2916 u61 61),Z7637,(R Z2916 u61 61),(R Z2916 u61 61)⟩,Z4566⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z5097 u14 14) u48 48),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1349,Z6074,Z1349,Z1349⟩,⟨(R (R Z2289 u106 106) u124 124),Z6947,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R Z3314 u126 126),Z7818,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨Z546,(R Z5454 u32 32),Z546,Z546⟩,⟨(R u93 Z1488 93),Z6368,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2523 49),(R Z7157 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3722⟩,⟨⟨(R u20 Z992 20),(R Z5612 u48 48),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1763 u106 106),Z6524,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2782 u126 126),Z7525,(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z4318⟩,⟨⟨Z1169,(R Z5779 u48 48),Z1169,Z1169⟩,⟨(R u104 (R u103 Z2006 103) 104),Z6725,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7659 u64 64),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩,Z4718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4912 u12 12) u14 14),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1175,(R Z5798 u106 106),Z1175,Z1175⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6736,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u60 Z3006 60),(R Z7672 u64 64),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u65 Z227 65),(R Z5109 u14 14),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1356,Z6090,Z1356,Z1356⟩,⟨(R u45 Z2298 45),Z6977,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3319,(R Z7826 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R Z560 u79 79),(R Z5463 u32 32),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1493 93),Z6382,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2530 49),Z7164,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3756⟩,⟨⟨(R u20 Z997 20),Z5621,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u103 Z1796 103),Z6542,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2787,Z7547,Z2787,Z2787⟩,(R Z4350 u48 48)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4974 u12 12) u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u8 Z1204 8),(R Z5865 u48 48),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u109 Z2122 109),Z6812,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3055 60),Z7695,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z300,(R (R Z5138 u14 14) u32 32),Z300,Z300⟩,⟨Z1384,Z6154,Z1384,Z1384⟩,⟨(R u109 Z2324 109),Z7019,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3495,(R Z7852 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R Z614 u80 80),(R Z5502 u48 48),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1534 93),Z6416,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2579 49),Z7276,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3858⟩,⟨⟨(R u29 Z1051 29),(R Z5667 u48 48),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u104 Z1845 104),Z6578,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2841,Z7575,Z2841,Z2841⟩,(R Z4442 u106 106)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5015 u12 12),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5990,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2212,Z6841,Z2212,Z2212⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7731 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u1 Z408 1),(R Z5161 u14 14),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1410,Z6224,Z1410,Z1410⟩,⟨(R u109 Z2411 109),Z7101,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3577⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5546 u48 48),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1641,Z6454,Z1641,Z1641⟩,⟨(R u60 (R u20 Z2646 20) 60),Z7386,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩,Z3883⟩,⟨⟨Z1119,(R Z5711 u32 32),Z1119,Z1119⟩,⟨(R u104 Z1862 104),(R Z6650 u64 64),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2877,Z7616,Z2877,Z2877⟩,(R Z4513 u32 32)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5047 u12 12) u48 48),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1328,(R Z6026 u64 64),Z1328,Z1328⟩,⟨Z2241,(R Z6873 u64 64),Z2241,Z2241⟩,⟨Z3259,Z7776,Z3259,Z3259⟩⟩,⟨⟨Z499,(R Z5432 u32 32),Z499,Z499⟩,⟨(R u29 Z1468 29),Z6286,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2511 113),Z7128,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3647⟩,⟨⟨Z962,Z5594,Z962,Z962⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6494,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u62 Z2749 62),Z7510,(R u62 Z2749 62),(R u62 Z2749 62)⟩,(R (R Z4146 u14 14) u32 32)⟩,⟨⟨Z1143,(R Z5754 u106 106),Z1143,Z1143⟩,⟨(R Z1950 u40 40),Z6684,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2939 113),Z7645,(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R Z4649 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4917 u12 12) u14 14),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1181,Z5806,Z1181,Z1181⟩,⟨(R u104 (R u103 Z2058 103) 104),Z6743,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z3038,(R Z7677 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R u8 Z263 8),(R (R Z5120 u14 14) u106 106),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1360,Z6102,Z1360,Z1360⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6985,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3335,Z7834,Z3335,Z3335⟩⟩,⟨⟨(R Z564 u79 79),Z5469,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1497 93),Z6392,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2551 113),Z7205,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3773⟩,⟨⟨(R u20 Z1001 20),(R Z5634 u106 106),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1815,Z6550,Z1815,Z1815⟩,⟨Z2815,Z7555,Z2815,Z2815⟩,Z4366⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4992 u12 12),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u8 Z1211 8),Z5960,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2152,Z6819,Z2152,Z2152⟩,⟨(R u60 Z3062 60),Z7712,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R (R Z5143 u14 14) u32 32) u48 48),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1390,(R Z6168 u64 64),Z1390,Z1390⟩,⟨Z2329,Z7028,Z2329,Z2329⟩,Z3527⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5514 u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1566 29),Z6428,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2602 113),Z7332,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3866⟩,⟨⟨(R u93 Z1082 93),(R Z5675 u48 48),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z1850 104),Z6588,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R Z2864 u40 40) u64 64),Z7579,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩,(R Z4452 u48 48)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5022 u12 12) u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1286 93),Z6002,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2220,(R Z6847 u64 64),Z2220,Z2220⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7740 u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5177 u14 14) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1415 20),Z6238,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u104 Z2466 104),Z7107,(R u104 Z2466 104),(R u104 Z2466 104)⟩,Z3591⟩,⟨⟨Z883,(R Z5554 u48 48),Z883,Z883⟩,⟨Z1650,Z6466,Z1650,Z1650⟩,⟨(R (R Z2676 u84 84) u124 124),Z7492,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,(R (R Z4050 u12 12) u14 14)⟩,⟨⟨Z1124,(R (R Z5718 u32 32) u106 106),Z1124,Z1124⟩,⟨Z1871,Z6660,Z1871,Z1871⟩,⟨Z2881,(R Z7622 u64 64),Z2881,Z2881⟩,(R Z4518 u32 32)⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),(R Z5089 u14 14),(R u20 (R u8 Z160 8) 20),(R u20 (R u8 Z160 8) 20)⟩,⟨Z1335,Z6038,Z1335,Z1335⟩,⟨(R u60 Z2250 60),Z6881,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3298,Z7782,Z3298,Z3298⟩⟩,⟨⟨(R Z509 u106 106),(R Z5438 u48 48),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u29 Z1474 29),Z6352,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2515 113),Z7138,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3677⟩,⟨⟨(R Z983 u84 84),(R (R Z5601 u32 32) u106 106),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1735,Z6506,Z1735,Z1735⟩,⟨Z2763,Z7515,Z2763,Z2763⟩,(R Z4165 u14 14)⟩,⟨⟨Z1147,Z5760,Z1147,Z1147⟩,⟨(R u104 Z1963 104),Z6694,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u62 (R u60 Z2958 60) 62),Z7650,(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩,(R Z4672 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4959 u12 12) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1195,(R (R Z5838 u48 48) u106 106),Z1195,Z1195⟩,⟨(R u104 (R u103 Z2064 103) 104),Z6793,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z3045,(R Z7684 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z291,(R Z5126 u14 14),Z291,Z291⟩,⟨Z1369,Z6122,Z1369,Z1369⟩,⟨(R u109 Z2316 109),Z6992,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3417,(R Z7839 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z600,Z5477,Z600,Z600⟩,⟨(R u29 Z1505 29),(R Z6400 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2555 113),Z7235,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3818⟩,⟨⟨(R u20 Z1005 20),Z5642,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1822,Z6558,Z1822,Z1822⟩,⟨Z2822,(R Z7560 u64 64),Z2822,Z2822⟩,(R Z4394 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5002 u12 12) u32 32),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 (R u8 Z1220 8) 20),Z5974,(R u20 (R u8 Z1220 8) 20),(R u20 (R u8 Z1220 8) 20)⟩,⟨Z2159,Z6824,Z2159,Z2159⟩,⟨(R u60 Z3072 60),Z7719,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R (R Z5150 u14 14) u106 106),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1395,Z6186,Z1395,Z1395⟩,⟨(R u109 Z2357 109),Z7082,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3536⟩,⟨⟨(R Z719 u80 80),(R Z5527 u48 48),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1580 93),Z6436,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2612 113),Z7340,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3875⟩,⟨⟨Z1096,(R Z5692 u106 106),Z1096,Z1096⟩,⟨Z1854,Z6630,Z1854,Z1854⟩,⟨Z2868,Z7584,Z2868,Z2868⟩,(R Z4470 u32 32)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5028 u12 12),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1299 93),Z6010,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2230,Z6853,Z2230,Z2230⟩,⟨(R (R Z3233 u61 61) u64 64),Z7752,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z5183 u14 14) u48 48),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1440,Z6250,Z1440,Z1440⟩,⟨(R u104 Z2478 104),Z7115,(R u104 Z2478 104),(R u104 Z2478 104)⟩,Z3613⟩,⟨⟨Z927,Z5573,Z927,Z927⟩,⟨(R Z1656 u80 80),Z6474,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2680 u84 84) u124 124),Z7498,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,(R (R Z4102 u12 12) u48 48)⟩,⟨⟨Z1132,(R (R (R Z5733 u32 32) u48 48) u106 106),Z1132,Z1132⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6668,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u104 Z2885 104),(R Z7631 u64 64),(R u104 Z2885 104),(R u104 Z2885 104)⟩,(R (R Z4536 u32 32) u48 48)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5093 u14 14),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1345,Z6058,Z1345,Z1345⟩,⟨Z2275,Z6895,Z2275,Z2275⟩,⟨(R (R Z3311 u124 124) u126 126),Z7789,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R Z536 u12 12),(R Z5447 u106 106),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1485 93),Z6360,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2519 113),Z7153,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3716⟩,⟨⟨Z988,(R Z5607 u32 32),Z988,Z988⟩,⟨(R Z1760 u106 106),Z6514,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2776,Z7519,Z2776,Z2776⟩,(R Z4186 u14 14)⟩,⟨⟨Z1158,(R Z5773 u106 106),Z1158,Z1158⟩,⟨Z1970,(R Z6708 u64 64),Z1970,Z1970⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z7655,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,(R Z4696 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4969 u12 12),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1199,(R Z5849 u106 106),Z1199,Z1199⟩,⟨(R u104 Z2073 104),Z6801,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R Z3049 u124 124),Z7688,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z5131 u14 14) u106 106),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1380,Z6142,Z1380,Z1380⟩,⟨(R u109 Z2320 109),Z7003,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3462,Z7844,Z3462,Z3462⟩⟩,⟨⟨Z607,(R Z5493 u106 106),Z607,Z607⟩,⟨(R u93 Z1528 93),Z6408,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2574,Z7241,Z2574,Z2574⟩,Z3827⟩,⟨⟨(R u20 Z1009 20),(R Z5653 u32 32),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1832,(R Z6566 u64 64),Z1832,Z1832⟩,⟨(R u103 Z2832 103),Z7567,(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z4406⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5007 u12 12) u32 32) u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1242,Z5982,Z1242,Z1242⟩,⟨Z2197,Z6834,Z2197,Z2197⟩,⟨(R (R u60 Z3077 60) u64 64),Z7725,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u8 Z365 8),(R Z5156 u14 14),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1406,Z6210,Z1406,Z1406⟩,⟨(R u45 (R u15 Z2395 15) 45),Z7092,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,Z3564⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R (R Z5537 u32 32) u48 48),(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u93 Z1592 93),(R Z6446 u64 64),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2616 113),Z7350,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3879⟩,⟨⟨Z1114,(R Z5701 u48 48),Z1114,Z1114⟩,⟨Z1858,Z6638,Z1858,Z1858⟩,⟨(R u104 Z2872 104),Z7588,(R u104 Z2872 104),(R u104 Z2872 104)⟩,(R Z4494 u48 48)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5041 u12 12) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1316,Z6018,Z1316,Z1316⟩,⟨Z2237,Z6866,Z2237,Z2237⟩,⟨Z3242,(R Z7758 u64 64),Z3242,Z3242⟩⟩,⟨⟨Z488,Z5422,Z488,Z488⟩,⟨(R (R Z1461 u84 84) u124 124),Z6270,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u113 Z2507 113),Z7123,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3637⟩,⟨⟨(R Z933 u84 84),Z5588,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6486,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2714 113),Z7505,(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4130 u14 14)⟩,⟨⟨Z1137,(R Z5739 u32 32),Z1137,Z1137⟩,⟨Z1943,Z6676,Z1943,Z1943⟩,⟨(R u113 Z2921 113),Z7640,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4572 u48 48)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),(R Z5098 u14 14),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1350,Z6078,Z1350,Z1350⟩,⟨(R (R Z2291 u106 106) u124 124),Z6956,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R Z3315 u124 124),Z7820,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z547,(R (R Z5457 u32 32) u106 106),Z547,Z547⟩,⟨(R u93 Z1489 93),Z6374,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2524 49),Z7158,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3726⟩,⟨⟨(R u20 Z993 20),Z5613,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1765,Z6528,Z1765,Z1765⟩,⟨Z2783,Z7532,Z2783,Z2783⟩,Z4322⟩,⟨⟨Z1170,(R Z5782 u48 48),Z1170,Z1170⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6726,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R (R Z2997 u106 106) u126 126),Z7667,(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩,(R (R Z4906 u12 12) u14 14)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26243 ok26243)
