import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s26350 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135017070347386952) (lf 57349) (lf 57349)) (node (lf 16308936883) (lf 105565196386356) (lf 16308936883) (lf 16308936883)) (node (lf 135804116164759) (lf 1130512369261789222) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641205973) (lf 7305658340891777351716) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 13490004103) (lf 8855211861385427648542) (lf 13490004103) (lf 13490004103)) (node (lf 2056381) (lf 9372062982216054931510) (lf 2056381) (lf 2056381)) (node (lf 15101321431) (lf 82472499068936) (lf 15101321431) (lf 15101321431)) (node (lf 208915598770268) (lf 114362363281476) (lf 208915598770268) (lf 208915598770268))) (node (node (lf 10671546503) (lf 9150548917749667250206) (lf 10671546503) (lf 10671546503)) (node (lf 1035937878814244998) (lf 136353133035596) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257863) (lf 6051198666989325418510) (lf 15638257863) (lf 15638257863)) (lf 3342661)) (node (node (lf 15503581351) (lf 6715425586424339398702) (lf 15503581351) (lf 15503581351)) (node (lf 121509793800333) (lf 1130531058946473992) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368016167116) (lf 101165002326036) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 954849988058832926))) (node (node (node (lf 1335435) (lf 1144026468625399884) (lf 1335435) (lf 1335435)) (node (lf 9002857885867424759972) (lf 123157382692916) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120885321) (lf 1130534360702631992) (lf 8120885321) (lf 8120885321)) (node (lf 136905775538391) (lf 7305739406784581795878) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 112711552835723) (lf 7379508364282998194206) (lf 112711552835723) (lf 112711552835723)) (node (lf 532511) (lf 9298077853035035983936) (lf 532511) (lf 532511)) (node (lf 1892581) (lf 8560181037701221892104) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 9076897071433748742214) (lf 3285391) (lf 3285391))) (node (node (lf 1515671) (lf 8855220876281263800364) (lf 1515671) (lf 1515671)) (node (lf 44535120437257) (lf 139652204838996) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196226605860028488) (lf 82472901722126) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3539291)) (node (node (lf 1515657) (lf 7822284274044454305838) (lf 1515657) (lf 1515657)) (node (lf 7583965257) (lf 1044920335097200652) (lf 7583965257) (lf 7583965257)) (node (lf 1144046262788374758) (lf 8560027923010472411158) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 13087637548))) (node (node (node (lf 11074117765) (lf 16913031292) (lf 11074117765) (lf 11074117765)) (node (lf 135801968418983) (lf 7379562420672666271798) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810587) (lf 1044949473161969744) (lf 1810587) (lf 1810587)) (node (lf 9372063017957968363702) (lf 8560226090190170095654) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 95668115988614) (lf 7379562407478526738462) (lf 95668115988614) (lf 95668115988614)) (node (lf 1614019) (lf 9298122889031309770816) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 6789041407241773760524) (lf 7315726437) (lf 7315726437)) (node (lf 3277079) (lf 135255768875116) (lf 3277079) (lf 3277079))) (node (node (lf 14966579351) (lf 9297978762848117375020) (lf 14966579351) (lf 14966579351)) (node (lf 128106595131529) (lf 9371909876321398472788) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052579048063176) (lf 7231952417295469838350) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3162479)) (node (node (lf 11611234469) (lf 117659421818926) (lf 11611234469) (lf 11611234469)) (node (lf 14295916691) (lf 698140415546802196) (lf 14295916691) (lf 14295916691)) (node (lf 16175194345) (lf 7305739397988488773654) (lf 16175194345) (lf 16175194345)) (lf 918833285130903604))) (node (node (node (lf 4765048839) (lf 1080987068958376032) (lf 4765048839) (lf 4765048839)) (node (lf 12416639157) (lf 9298077847537477845046) (lf 12416639157) (lf 12416639157)) (node (lf 8389369941) (lf 16846274670) (lf 8389369941) (lf 8389369941)) (node (lf 136905775554793) (lf 108863999754296) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7748434236364146507923) (lf 9298077834343338311710) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 117111747289221) (lf 136352864600136) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 7674674273965792755724) (lf 16443547845) (lf 16443547845)) (lf 3326247)) (node (node (lf 10773348923200854310916) (lf 116559775957036) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 59928820162573) (lf 9372081019704308629600) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091627) (lf 8560226076996030562318) (lf 139104396091627) (lf 139104396091627)) (lf 3416479)) (node (node (lf 131403384971407) (lf 9150593962542034059310) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510330671253) (lf 1130512368188047382) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007157) (lf 9076689879462610255894) (lf 2007157) (lf 2007157)) (lf 12886237248)))) (node (node (node (node (lf 548871) (lf 954875284275494988) (lf 548871) (lf 548871)) (node (lf 1482805) (lf 9150449850652492824628) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 1130533259983028262) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664461493) (lf 101166076067876) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1646729) (lf 6641611579735509680158) (lf 1646729) (lf 1646729)) (node (lf 1400987) (lf 7822320312737077985344) (lf 1400987) (lf 1400987)) (node (lf 14967038111) (lf 8707610875103090622472) (lf 14967038111) (lf 14967038111)) (node (lf 1139548161054703804) (lf 130855037943876) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14429642887) (lf 9298239963929923944478) (lf 14429642887) (lf 14429642887)) (node (lf 44535120453701) (lf 9298113888429124780108) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 7674512145478718750734) (lf 16040911015) (lf 16040911015)) (lf 3293511)) (node (node (lf 8486322024707295297670) (lf 9371756733043346669614) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707800064226900869260) (lf 1130538755527983112) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298226494919463764140) (lf 7674737328758622568468) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 1134993975838007326))) (node (node (node (lf 1089541) (lf 14362632278) (lf 1089541) (lf 1089541)) (node (lf 9002857885867424645268) (lf 139650057355316) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8120967241) (lf 1130512371275055172) (lf 8120967241) (lf 8120967241)) (node (lf 140204444672183) (lf 7674728331454972461094) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 918828891447050372) (lf 7896017198347805163550) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1040439) (lf 123158187999296) (lf 1040439) (lf 1040439)) (node (lf 1876131) (lf 8707800026287440527368) (lf 1876131) (lf 1876131)) (node (lf 3514795) (lf 9003056057440805912656) (lf 3514795) (lf 3514795))) (node (node (lf 1515657) (lf 6715425585324827770924) (lf 1515657) (lf 1515657)) (node (lf 7047094345) (lf 138552827412566) (lf 7047094345) (lf 7047094345)) (node (lf 136904835915977) (lf 7305649321597894688782) (lf 136904835915977) (lf 136904835915977)) (lf 3473761)) (node (node (lf 1044936279761125512) (lf 109962840309806) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 132505178579145) (lf 1130538755796418572) (lf 132505178579145) (lf 132505178579145)) (node (lf 1144045712696983726) (lf 90170020102166) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 1080971124496269356))) (node (node (node (lf 13221798021) (lf 1008922877850550356) (lf 13221798021) (lf 13221798021)) (node (lf 1107986675685277862) (lf 8265006136212335362102) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1826971) (lf 16846028880) (lf 1826971) (lf 1826971)) (node (lf 9372058511608756486326) (lf 9076734924254977064998) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 5435924489) (lf 9371810767442782191646) (lf 5435924489) (lf 5435924489)) (node (lf 1613893) (lf 9150666030031676768320) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 78074720927756) (lf 7315693637) (lf 7315693637)) (lf 3473693)) (node (node (lf 1843359) (lf 8265006130714777223212) (lf 1843359) (lf 1843359)) (node (lf 8560226109437932765320) (lf 9150666041026793046100) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726091) (lf 9076626824669780443150) (lf 15906726091) (lf 15906726091)) (lf 3482023)) (node (node (lf 15906349229) (lf 138550143057966) (lf 15906349229) (lf 15906349229)) (node (lf 1744981) (lf 1130504671472320532) (lf 1744981) (lf 1744981)) (node (lf 16175177937) (lf 101165136543766) (lf 16175177937) (lf 16175177937)) (lf 900819991971561526))) (node (node (node (lf 10134610055) (lf 1135039060579942512) (lf 10134610055) (lf 10134610055)) (node (lf 16711622839) (lf 131953610063926) (lf 16711622839) (lf 16711622839)) (node (lf 1024093) (lf 16846340214) (lf 1024093) (lf 1024093)) (node (lf 136905708437736) (lf 9003056044246666379320) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 12147925139) (lf 123155906297886) (lf 12147925139) (lf 12147925139)) (node (lf 8412634141899923931268) (lf 9298113886230101524552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 8560172032700990390284) (lf 7449944167) (lf 7449944167)) (lf 3424565)) (node (node (lf 15369347237) (lf 136350985551916) (lf 15369347237) (lf 15369347237)) (node (lf 114912724082885) (lf 9372081032898448162936) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127639725) (lf 127552879132686) (lf 139104127639725) (lf 139104127639725)) (lf 3539325)) (node (node (lf 12953444525) (lf 9372026949020989390894) (lf 12953444525) (lf 12953444525)) (node (lf 990909030104334484) (lf 1130534358420930582) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 66528305913909) (lf 8781587010278994346006) (lf 66528305913909) (lf 66528305913909)) (lf 963875879145463872)))) (node (node (node (node (lf 1204357) (lf 1008918479804039244) (lf 1204357) (lf 1204357)) (node (lf 64324987297813) (lf 7896107282434980642868) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108003719927611542) (lf 11141341222) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9298276040563618382004) (lf 8560181053094384680996) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 11476787339) (lf 95668115193886) (lf 11476787339) (lf 11476787339)) (node (lf 12953559221) (lf 9150485886046581620800) (lf 12953559221) (lf 12953559221)) (node (lf 15101321425) (lf 101164197019656) (lf 15101321425) (lf 15101321425)) (node (lf 1720444884563640414) (lf 8781587036667273412678) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 100615985488007) (lf 9372080983420424912926) (lf 100615985488007) (lf 100615985488007)) (node (lf 5436416071) (lf 9371909871923351961676) (lf 5436416071) (lf 5436416071)) (node (lf 9076870068535266164902) (lf 6789077437138304417806) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178833)) (node (node (lf 1368201) (lf 7822239238048180518958) (lf 1368201) (lf 1368201)) (node (lf 1712209) (lf 698139315498287116) (lf 1712209) (lf 1712209)) (node (lf 110621361578709332567834670) (lf 8707908119275567382548) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 878297596391964716))) (node (node (node (lf 4630585349) (lf 15033172035) (lf 4630585349) (lf 4630585349)) (node (lf 31339772698647) (lf 9371900851529957670964) (lf 31339772698647) (lf 31339772698647)) (node (lf 1549304248956272712) (lf 13154607172) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 140204310421719) (lf 9076680881059448520742) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1171471) (lf 9371756724247253647390) (lf 1171471) (lf 1171471)) (node (lf 1581121) (lf 139650862661696) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 127552476479496) (lf 1892515) (lf 1892515)) (node (lf 3260681) (lf 134154378182736) (lf 3260681) (lf 3260681))) (node (node (lf 1269899) (lf 8264952087519248678956) (lf 1269899) (lf 1269899)) (node (lf 114912455614661) (lf 138553498501216) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175145189) (lf 6789149494732342476814) (lf 16175145189) (lf 16175145189)) (lf 3162467)) (node (node (lf 11745452171) (lf 9371846805035894243374) (lf 11745452171) (lf 11745452171)) (node (lf 131955422757064) (lf 747682759824424974) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129722695761) (lf 7674593214670058078230) (lf 62129722695761) (lf 62129722695761)) (lf 1144021519279570988))) (node (node (node (lf 1543577607) (lf 1135023667417153620) (lf 1543577607) (lf 1543577607)) (node (lf 1515577) (lf 7896107283534492270646) (lf 1515577) (lf 1515577)) (node (lf 2056395) (lf 1130538761970434152) (lf 2056395) (lf 2056395)) (node (lf 66528440393785) (lf 130853024677926) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 149538950184968) (lf 7896107270340352737310) (lf 149538950184968) (lf 149538950184968)) (node (lf 97926681115941660810297348) (lf 9372081002112122585152) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 8707529812508821061644) (lf 6778560549) (lf 6778560549)) (lf 3195173)) (node (node (lf 319523) (lf 109962706092076) (lf 319523) (lf 319523)) (node (lf 15772262603) (lf 9372081013107238862932) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 8781532962685419290638) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3162487)) (node (node (lf 1433647) (lf 9150539919346505515054) (lf 1433647) (lf 1433647)) (node (lf 5704818709) (lf 1130534358286712852) (lf 5704818709) (lf 5704818709)) (node (lf 7986913395) (lf 8781532967083465801750) (lf 7986913395) (lf 7986913395)) (lf 954863182198366262))) (node (node (node (lf 13355901063) (lf 1144052856904466556) (lf 13355901063) (lf 13355901063)) (node (lf 16711622837) (lf 8855392018564662329398) (lf 16711622837) (lf 16711622837)) (node (lf 14832804045) (lf 76974940848136) (lf 14832804045) (lf 14832804045)) (node (lf 136905708339384) (lf 9076897063737167347768) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 14295408773) (lf 139648580960286) (lf 14295408773) (lf 14295408773)) (node (lf 12027736550504451858498) (lf 9298122893429356281928) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986864231) (lf 8560181039900245147660) (lf 7986864231) (lf 7986864231)) (lf 3350935)) (node (node (lf 125906229502117) (lf 9371900847131911159852) (lf 125906229502117) (lf 125906229502117)) (node (lf 130305886871693) (lf 1130484879457419272) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057823917) (lf 134149948997646) (lf 132507057823917) (lf 132507057823917)) (lf 819741998096760862)) (node (node (lf 16174817455) (lf 100067638165556) (lf 16174817455) (lf 16174817455)) (node (lf 1098999269653250196) (lf 16845553686) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905641320661) (lf 8707908120375079010326) (lf 136905641320661) (lf 136905641320661)) (lf 918844286085726280)))) (node (node (node (node (lf 1204359) (lf 1117004870861127756) (lf 1204359) (lf 1204359)) (node (lf 134702322573461) (lf 8265060178308352278580) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839167561) (lf 1130512370469748792) (lf 5839167561) (lf 5839167561)) (node (lf 2023543) (lf 114360215797796) (lf 2023543) (lf 2023543))) (node (node (lf 368653) (lf 9150368773764572102686) (lf 368653) (lf 368653)) (node (lf 16980091053) (lf 7822338327135587500096) (lf 16980091053) (lf 16980091053)) (node (lf 942181) (lf 8707745983091911983112) (lf 942181) (lf 942181)) (node (lf 1148555360443678942) (lf 9076843028238220197958) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1237141) (lf 95669054717996) (lf 1237141) (lf 1237141)) (node (lf 4899528713) (lf 117661971955796) (lf 4899528713) (lf 4899528713)) (node (lf 13282196226605860044900) (lf 8559964868217642598414) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3277145)) (node (node (lf 1515685) (lf 9150404811357684154414) (lf 1515685) (lf 1515685)) (node (lf 6510223437) (lf 828747552983023628) (lf 6510223437) (lf 6510223437)) (node (lf 132507192058031) (lf 6789140491931134230550) (lf 132507192058031) (lf 132507192058031)) (lf 900827139401121836))) (node (node (node (lf 9463472261) (lf 16643981379) (lf 9463472261) (lf 9463472261)) (node (lf 135802102669491) (lf 9298167918430513791028) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827037) (lf 1130534361642156102) (lf 1827037) (lf 1827037)) (node (lf 140204310323383) (lf 8707755006783841157158) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 783713206178758790) (lf 7896026205547059920926) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 565315) (lf 9298113881832055013440) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 134149546344456) (lf 1990851) (lf 1990851)) (node (lf 3457297) (lf 130857453863016) (lf 3457297) (lf 3457297))) (node (node (lf 19059671052) (lf 7822239236948668891180) (lf 19059671052) (lf 19059671052)) (node (lf 114912455614601) (lf 138555109113976) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803273) (lf 8560036925811680657422) (lf 136905372803273) (lf 136905372803273)) (lf 3260777)) (node (node (lf 1417261) (lf 8855355985369596788782) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 1130531059349127182) (lf 1728595) (lf 1728595)) (node (lf 132507192107241) (lf 9002758787979561713686) (lf 132507192107241) (lf 132507192107241)) (lf 1144009973803499566))) (node (node (node (lf 2617368583) (lf 1117010368419266646) (lf 2617368583) (lf 2617368583)) (node (lf 66524816023605) (lf 112162400469046) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510321749) (lf 1130537662727225452) (lf 6510321749) (lf 6510321749)) (node (lf 8121131113) (lf 107764488110136) (lf 8121131113) (lf 8121131113))) (node (node (lf 14161191059) (lf 9371846796239801221150) (lf 14161191059) (lf 14161191059)) (node (lf 112713432342661) (lf 116561655005256) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241445) (lf 7305649320498383061004) (lf 15638241445) (lf 15638241445)) (lf 3162407)) (node (node (lf 1466531) (lf 8265060173910305767468) (lf 1466531) (lf 1466531)) (node (lf 1679437) (lf 9372062999808240975958) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 8560181040999756775438) (lf 68727060930605) (lf 68727060930605)) (lf 3187075)) (node (node (lf 11745419407) (lf 9150548926545760272430) (lf 11745419407) (lf 11745419407)) (node (lf 134704470319301) (lf 747682760361295894) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880275) (lf 8560181045397803286550) (lf 16577880275) (lf 16577880275)) (lf 1144014371850010678))) (node (node (node (lf 4899020807) (lf 7527046288075924013086) (lf 4899020807) (lf 4899020807)) (node (lf 2039993) (lf 9371909859828724056118) (lf 2039993) (lf 2039993)) (node (lf 1826911) (lf 81372987424776) (lf 1826911) (lf 1826911)) (node (lf 2056435) (lf 9002902928456405270596) (lf 2056435) (lf 2056435))) (node (node (lf 10256777044238822162438) (lf 9298113863140357341214) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 118210990497927) (lf 116561923440716) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798631) (lf 127552744914956) (lf 7986798631) (lf 7986798631)) (lf 3547567)) (node (node (lf 10847144907794593103878) (lf 9371954890327439704108) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130306960662733) (lf 1130511267736879112) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104127590605) (lf 8559964871516177481748) (lf 139104127590605) (lf 139104127590605)) (lf 918841536971112478)) (node (node (lf 1974465) (lf 9297978767246163886132) (lf 1974465) (lf 1974465)) (node (lf 7986667543) (lf 828753601303609382) (lf 7986667543) (lf 7986667543)) (node (lf 134706483601589) (lf 130851950936086) (lf 134706483601589) (lf 134706483601589)) (lf 13423370312))))) (node (node (node (node (node (lf 155653) (lf 13690830915) (lf 155653) (lf 155653)) (node (lf 12282388627) (lf 7822284277342989189172) (lf 12282388627) (lf 12282388627)) (node (lf 135804653068487) (lf 936839992360697894) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641205941) (lf 7674593222366639472676) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13490004103) (lf 9150359766565317345310) (lf 13490004103) (lf 13490004103)) (node (lf 1466539) (lf 9372080996614564446262) (lf 1466539) (lf 1466539)) (node (lf 17114603743) (lf 8707601867903835865096) (lf 17114603743) (lf 17114603743)) (node (lf 1711436585663037532) (lf 9003056050843736145988) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 12282224791) (lf 9371909846634584522782) (lf 12282224791) (lf 12282224791)) (node (lf 8486466154191170060422) (lf 138552156323916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 6124985643284297842702) (lf 15638257831) (lf 15638257831)) (lf 3162439)) (node (node (lf 15503646887) (lf 98967723868206) (lf 15503646887) (lf 15503646887)) (node (lf 130305886822541) (lf 1130533257969762312) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368016167084) (lf 7305793440084505690132) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 963857187447791646))) (node (node (node (lf 1597579) (lf 14228414548) (lf 1597579) (lf 1597579)) (node (lf 9002857885867424759956) (lf 131953475846196) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510256201) (lf 1130537659237564472) (lf 6510256201) (lf 6510256201)) (node (lf 136905775538359) (lf 7674674288259443916838) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 112711552835717) (lf 7527082316872943042590) (lf 112711552835717) (lf 112711552835717)) (node (lf 1040449) (lf 9371864829330008408128) (lf 1040449) (lf 1040449)) (node (lf 1925349) (lf 9002902895471056437256) (lf 1925349) (lf 1925349)) (node (lf 3318163) (lf 134153707094086) (lf 3318163) (lf 3318163))) (node (node (lf 12416376969) (lf 9150368781461153497132) (lf 12416376969) (lf 12416376969)) (node (lf 7047028805) (lf 123159664394326) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803303) (lf 6125057700878335901710) (lf 136905372803303) (lf 136905372803303)) (lf 3318163)) (node (node (lf 1908921) (lf 8265006131814288850990) (lf 1908921) (lf 1908921)) (node (lf 7584096337) (lf 1130531059214909452) (lf 7584096337) (lf 7584096337)) (node (lf 1080995317913796782) (lf 8707601875600417259542) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 954870334929666092))) (node (node (node (lf 13221601413) (lf 17046683715) (lf 13221601413) (lf 13221601413)) (node (lf 135801968418967) (lf 7527136373262611120182) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827027) (lf 1130531063778312272) (lf 1827027) (lf 1827027)) (node (lf 9372063017957968232630) (lf 8707800042780114944038) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1006739465) (lf 105563719991326) (lf 1006739465) (lf 1006739465)) (node (lf 1630403) (lf 8855446067257749012544) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 7231763265011608305676) (lf 7852597349) (lf 7852597349)) (node (lf 3375389) (lf 134156391448686) (lf 3375389) (lf 3375389))) (node (node (lf 14966579343) (lf 7379562415175108132908) (lf 14966579343) (lf 14966579343)) (node (lf 128107132035209) (lf 9150593983432754987092) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925227) (lf 7305739393590442262542) (lf 1925227) (lf 1925227)) (lf 3285391)) (node (node (lf 12684992677) (lf 123156980039726) (lf 12684992677) (lf 12684992677)) (node (lf 16309215443) (lf 747682760227078164) (lf 16309215443) (lf 16309215443)) (node (lf 16175194321) (lf 7674674279463350894614) (lf 16175194321) (lf 16175194321)) (lf 12080930868))) (node (node (node (lf 9597689991) (lf 1117015865977405536) (lf 9597689991) (lf 9597689991)) (node (lf 136901614297269) (lf 116560447045686) (lf 136901614297269) (lf 136901614297269)) (node (lf 761941) (lf 1130538762775740532) (lf 761941) (lf 761941)) (node (lf 136905775554745) (lf 8560226100085774745656) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1220629) (lf 9371864810638310735902) (lf 1220629) (lf 1220629)) (node (lf 125908377182341) (lf 138551887888456) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443547813) (lf 101164465455116) (lf 16443547813) (lf 16443547813)) (lf 3391789)) (node (node (lf 10773348927598900822020) (lf 117659287601196) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59928551661581) (lf 9298276037806919712880) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873101) (lf 8781587005880947834894) (lf 132507057873101) (lf 132507057873101)) (lf 3441021)) (node (node (lf 131403384938639) (lf 9298167915131978907694) (lf 131403384938639) (lf 131403384938639)) (node (lf 134705007206549) (lf 936833944711200790) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727329415253) (lf 108861718052886) (lf 68727329415253) (lf 68727329415253)) (lf 12885450816)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963882476215304259) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339638464533) (lf 9298023803242437673012) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553951430) (lf 1130534359494672422) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104664330421) (lf 7305793448880598712356) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1138699) (lf 6715398556030482104350) (lf 1138699) (lf 1138699)) (node (lf 2056363) (lf 7896107289032050409536) (lf 2056363) (lf 2056363)) (node (lf 17114587295) (lf 91268592222216) (lf 17114587295) (lf 17114587295)) (node (lf 1139548161054572732) (lf 134153572876356) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14429905047) (lf 9372026940224896368670) (lf 14429905047) (lf 14429905047)) (node (lf 4899528773) (lf 9371900864724097204300) (lf 4899528773) (lf 4899528773)) (node (lf 16577781959) (lf 8559955861018387841038) (lf 16577781959) (lf 16577781959)) (lf 3342663)) (node (node (lf 1368229) (lf 7084369475098456277038) (lf 1368229) (lf 1368229)) (node (lf 8707854109071898132620) (lf 10402988040) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007367613317292) (lf 8560181044298291658772) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 1135014319085289502))) (node (node (node (lf 872488965) (lf 14362001475) (lf 872488965) (lf 872488965)) (node (lf 1499191) (lf 8265096207105371308084) (lf 1499191) (lf 1499191)) (node (lf 1549291054145634376) (lf 1130531062973005892) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 136905775440087) (lf 8560172046994641551398) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 112161729912970) (lf 8855247890182446678046) (lf 112161729912970) (lf 112161729912970)) (node (lf 385055) (lf 131954281152576) (lf 385055) (lf 385055)) (node (lf 1925351) (lf 9002947931467330224136) (lf 1925351) (lf 1925351)) (node (lf 3547567) (lf 127557308317776) (lf 3547567) (lf 3547567))) (node (node (lf 101165137297544) (lf 7379508371979579588652) (lf 101165137297544) (lf 101165137297544)) (node (lf 5436416009) (lf 139652339056726) (lf 5436416009) (lf 5436416009)) (node (lf 16712016103) (lf 7674584203072756809742) (lf 16712016103) (lf 16712016103)) (lf 3490145)) (node (node (lf 11745468587) (lf 7822320302841473335342) (lf 11745468587) (lf 11745468587)) (node (lf 132506252353741) (lf 10403020812) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974385) (lf 6789149499130388987926) (lf 1974385) (lf 1974385)) (lf 1116987276527599660))) (node (node (node (lf 7231862348606289805445) (lf 1080980466318344259) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1107986675685277846) (lf 9150449851752004452406) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1728715) (lf 1130533264412213352) (lf 1728715) (lf 1728715)) (node (lf 2039929) (lf 114360350015526) (lf 2039929) (lf 2039929))) (node (node (lf 149534520999944) (lf 7527172388865490616350) (lf 149534520999944) (lf 149534520999944)) (node (lf 46734412161093) (lf 9298239982621621616704) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 6124985642184786214924) (lf 7315693605) (lf 7315693605)) (lf 3490077)) (node (node (lf 1843393) (lf 9298023798844391161900) (lf 1843393) (lf 1843393)) (node (lf 1044945627757707400) (lf 9298239993616737894484) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726059) (lf 101164599672846) (lf 15906726059) (lf 15906726059)) (lf 3506545)) (node (node (lf 15906218125) (lf 139649654702126) (lf 15906218125) (lf 15906218125)) (node (lf 64327135158293) (lf 1130517865612050452) (lf 64327135158293) (lf 64327135158293)) (node (lf 16175145169) (lf 7305793441184017317910) (lf 16175145169) (lf 16175145169)) (lf 918834384642531382))) (node (node (node (lf 11208351879) (lf 1144046257687216240) (lf 11208351879) (lf 11208351879)) (node (lf 16711622839) (lf 136351656640566) (lf 16711622839) (lf 16711622839)) (node (lf 15101305045) (lf 6789032397843495747592) (lf 15101305045) (lf 15101305045)) (node (lf 1121531563521933496) (lf 9076843020541638803512) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14295408787) (lf 131951999451166) (lf 14295408787) (lf 14295408787)) (node (lf 8412670170696942895236) (lf 9371900862525073948744) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986815079) (lf 9002893890470824935436) (lf 7986815079) (lf 7986815079)) (lf 3178809)) (node (node (lf 12148056197) (lf 138550008840236) (lf 12148056197) (lf 12148056197)) (node (lf 130306155323595) (lf 698134917183275016) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307900154029) (lf 129751902421006) (lf 130307900154029) (lf 130307900154029)) (lf 3359103)) (node (node (lf 16174669997) (lf 9372080992216517935150) (lf 16174669997) (lf 16174669997)) (node (lf 1098999269653364884) (lf 1130537656955863062) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727329169461) (lf 9002947939163911618582) (lf 68727329169461) (lf 68727329169461)) (lf 1080969474624847936)))) (node (node (node (node (lf 1335429) (lf 1080976071694614604) (lf 1335429) (lf 1335429)) (node (lf 1387172460663054356) (lf 9150485879449511854132) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 1108007568553853078) (lf 16845684774) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9150688575524852891828) (lf 8707755005684329529380) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 13624270987) (lf 7822203200455068467230) (lf 13624270987) (lf 13624270987)) (node (lf 16980123837) (lf 9298059838636526469184) (lf 16980123837) (lf 16980123837)) (node (lf 15101305041) (lf 7305793433487435923464) (lf 15101305041) (lf 15101305041)) (node (lf 140204511772910) (lf 9002947965552190685254) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 118208171532423) (lf 6641611587432091074604) (lf 118208171532423) (lf 118208171532423)) (node (lf 57729796874311) (lf 9371954907919625748556) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 7231799294908138962958) (lf 1908841) (lf 1908841)) (lf 3539285)) (node (node (lf 1908903) (lf 7896026214343152943150) (lf 1908903) (lf 1908903)) (node (lf 53331750395977) (lf 1130484879725854732) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735787) (lf 127553281785876) (lf 140203907735787) (lf 140203907735787)) (lf 810742501865848876))) (node (node (node (lf 2483200005) (lf 15033983072) (lf 2483200005) (lf 2483200005)) (node (lf 65424767508519) (lf 8265105214304626065460) (lf 65424767508519) (lf 65424767508519)) (node (lf 1549304248956256328) (lf 16845930564) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 140204310421687) (lf 107763280150566) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 3154370575) (lf 7084369466302363254814) (lf 3154370575) (lf 3154370575)) (node (lf 21475369016) (lf 7896161332227578953792) (lf 21475369016) (lf 21475369016)) (node (lf 1990891) (lf 9003074032256896827400) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 135253889826896) (lf 3293449) (lf 3293449))) (node (node (lf 19059081228) (lf 9371756731943835041836) (lf 19059081228) (lf 19059081228)) (node (lf 128106595147973) (lf 136355548954736) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899593) (lf 7231871352502177021966) (lf 136904835899593) (lf 136904835899593)) (lf 3342691)) (node (node (lf 15772016811) (lf 112161863598126) (lf 15772016811) (lf 15772016811)) (node (lf 131956429430988) (lf 1130494775464869902) (lf 131956429430988) (lf 131956429430988)) (node (lf 1657386792662171728) (lf 8560036930209727168534) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 810743601377476654))) (node (node (node (lf 2617319431) (lf 1144030866671910996) (lf 2617319431) (lf 2617319431)) (node (lf 35737953558581) (lf 8265042165009354391606) (lf 35737953558581) (lf 35737953558581)) (node (lf 1663131) (lf 15570526312) (lf 1663131) (lf 1663131)) (node (lf 8121147497) (lf 134151559610406) (lf 8121147497) (lf 8121147497))) (node (node (lf 1543675923) (lf 8855337962174994251806) (lf 1543675923) (lf 1543675923)) (node (lf 97926681115943859833552900) (lf 112163608428616) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 8781316788803793485836) (lf 15906709733) (lf 15906709733)) (lf 3260709)) (node (node (lf 1351843) (lf 7822320301741961707564) (lf 1351843) (lf 1351843)) (node (lf 13758980235) (lf 8855446079352376918102) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 9076680867865308987406) (lf 1941613) (lf 1941613)) (lf 3277175)) (node (node (lf 61026049777679) (lf 9371900848231422787630) (lf 61026049777679) (lf 61026049777679)) (node (lf 7852433429) (lf 1130538756333289492) (lf 7852433429) (lf 7852433429)) (node (lf 16577896691) (lf 9002893895968383074326) (lf 16577896691) (lf 16577896691)) (lf 963870381587324982))) (node (node (node (lf 13356032135) (lf 6420241643651337650206) (lf 13356032135) (lf 13356032135)) (node (lf 16711622837) (lf 9298113876334496874550) (lf 16711622837) (lf 16711622837)) (node (lf 16980353237) (lf 6789041405042750504968) (lf 16980353237) (lf 16980353237)) (node (lf 136905574121656) (lf 134152767569976) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 14295670933) (lf 7896161313535881281566) (lf 14295670933) (lf 14295670933)) (node (lf 12027736542807803314182) (lf 9298276015816687157320) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927751) (lf 108861046964236) (lf 7449927751) (lf 7449927751)) (lf 3408193)) (node (node (lf 8412526040113556504708) (lf 8265105209906579554348) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 121510062301381) (lf 1130485978969063432) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104396091597) (lf 6051207677487115059220) (lf 139104396091597) (lf 139104396091597)) (lf 864780749256523806)) (node (node (lf 1581229) (lf 7896026217641687826484) (lf 1581229) (lf 1581229)) (node (lf 1761367) (lf 747687708499165220) (lf 1761367) (lf 1761367)) (node (lf 136905641320629) (lf 9076843001849941131286) (lf 136905641320629) (lf 136905641320629)) (lf 918844280247222339)))) (node (node (node (node (lf 1335431) (lf 1135019264605519939) (lf 1335431) (lf 1335431)) (node (lf 134702859460773) (lf 9371864822732938641460) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120885333) (lf 1044936279022436408) (lf 8120885333) (lf 8120885333)) (node (lf 69826975260727) (lf 127554355527716) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 630797) (lf 9297942726354516951070) (lf 630797) (lf 630797)) (node (lf 1135012671898681516) (lf 7896125303430559924288) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 827427) (lf 9002893888271801679880) (lf 827427) (lf 827427)) (node (lf 3162371) (lf 127556637229126) (lf 3162371) (lf 3162371))) (node (node (lf 10134659209) (lf 7822203208151649861676) (lf 10134659209) (lf 10134659209)) (node (lf 57729259986953) (lf 131955623329876) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282160193960349040712) (lf 8707538820807587446798) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3359067)) (node (node (lf 1351817) (lf 9297978763947629002798) (lf 1351817) (lf 1351817)) (node (lf 7583965261) (lf 891797947766325260) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735727) (lf 7231862349700968775702) (lf 140203907735727) (lf 140203907735727)) (lf 918828892922937388))) (node (node (node (lf 11074084997) (lf 16644595832) (lf 11074084997) (lf 11074084997)) (node (lf 101717107859607) (lf 9372026952319524274228) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810643) (lf 1130538759688732742) (lf 1810643) (lf 1810643)) (node (lf 140204310192311) (lf 8781541983078813581350) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 86871016292486) (lf 8855256897381701435422) (lf 86871016292486) (lf 86871016292486)) (node (lf 581699) (lf 9371900858127027437632) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 135249057988616) (lf 1990819) (lf 1990819)) (node (lf 3195157) (lf 9076897090125446414440) (lf 3195157) (lf 3195157))) (node (node (lf 156136825323532) (lf 7896026213243641315372) (lf 156136825323532) (lf 156136825323532)) (node (lf 128106595147913) (lf 139654620758136) (lf 128106595147913) (lf 128106595147913)) (node (lf 16712081641) (lf 8707610878401625505806) (lf 16712081641) (lf 16712081641)) (lf 3309929)) (node (node (lf 59926403915789) (lf 9150503890549486485550) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839167571) (lf 1130538755930636302) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107217) (lf 9076545764274534137878) (lf 132507192107217) (lf 132507192107217)) (lf 1144021519413788718))) (node (node (node (lf 4764852231) (lf 1135024766928781398) (lf 4764852231) (lf 4764852231)) (node (lf 1405189058262908980) (lf 7822338321638029361206) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 6510321741) (lf 15838961772) (lf 6510321741) (lf 6510321741)) (node (lf 66528306077753) (lf 7674737348549831868472) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013723795) (lf 112160789856286) (lf 12013723795) (lf 12013723795)) (node (lf 125908377215173) (lf 117661166649416) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443613413) (lf 90169349013516) (lf 16443613413) (lf 16443613413)) (lf 3211559)) (node (node (lf 1351717) (lf 9150503889449974857772) (lf 1351717) (lf 1351717)) (node (lf 59928551710733) (lf 9150666047623862812768) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722466349) (lf 8707754993589701623822) (lf 62129722466349) (lf 62129722466349)) (lf 3219847)) (node (node (lf 16040452263) (lf 9298122879135705120814) (lf 16040452263) (lf 16040452263)) (node (lf 117112149942421) (lf 1130494776001740822) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880243) (lf 8707754997987748134934) (lf 16577880243) (lf 16577880243)) (lf 918839888039215168))) (node (node (node (lf 4899020805) (lf 94568603549726) (lf 4899020805) (lf 4899020805)) (node (lf 1548467) (lf 8855446061760190873654) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 6124994647185017716744) (lf 6510338135) (lf 6510338135)) (node (lf 2056427) (lf 108864805060676) (lf 2056427) (lf 2056427))) (node (node (lf 10671546515) (lf 9371900839435329765406) (lf 10671546515) (lf 10671546515)) (node (lf 127008023044231) (lf 117661435084876) (lf 127008023044231) (lf 127008023044231)) (node (lf 6912794663) (lf 129751768203276) (lf 6912794663) (lf 6912794663)) (lf 3195205)) (node (node (lf 10847144912192639614982) (lf 9150666019036560490540) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 121510062301325) (lf 1130512367248523272) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127590573) (lf 82473304375316) (lf 139104127590573) (lf 139104127590573)) (lf 10940039198)) (node (node (lf 131954281660588) (lf 9371765743541136310324) (lf 131954281660588) (lf 131954281660588)) (node (lf 65426780905495) (lf 1130504672680280102) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104933028069) (lf 9076897045045469675542) (lf 139104933028069) (lf 139104933028069)) (lf 954873077803057219))))) (node (node (node (node (node (lf 155655) (lf 13691805772) (lf 155655) (lf 155655)) (node (lf 16308953267) (lf 8265006135112823734324) (lf 16308953267) (lf 16308953267)) (node (lf 122609976533143) (lf 1130517866820010022) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905641074869) (lf 91270471270436) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1122437) (lf 9297933719155262193694) (lf 1122437) (lf 1122437)) (node (lf 1466523) (lf 7527172407557188288576) (lf 1466523) (lf 1466523)) (node (lf 15101321375) (lf 90169080578056) (lf 15101321375) (lf 15101321375)) (node (lf 139104664527037) (lf 127556503011396) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14429708439) (lf 8855446048566051340318) (lf 14429708439) (lf 14429708439)) (node (lf 1035945575395639430) (lf 139651667968076) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577847527) (lf 7231790287708884205582) (lf 16577847527) (lf 16577847527)) (lf 3211591)) (node (node (lf 100617059360903) (lf 8264952088618760306734) (lf 100617059360903) (lf 100617059360903)) (node (lf 8707854109071898132676) (lf 1130534357481406472) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8855504637150434525356) (lf 8560172037099036901396) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 1080953531370700830))) (node (node (node (lf 1597587) (lf 14227767363) (lf 1597587) (lf 1597587)) (node (lf 9002839869819446395028) (lf 136351522422836) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120967253) (lf 1130538758749208632) (lf 8120967253) (lf 8120967253)) (node (lf 140204444672231) (lf 101166210285606) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 94567463469188) (lf 98966650126366) (lf 94567463469188) (lf 94567463469188)) (node (lf 450607) (lf 116561118134336) (lf 450607) (lf 450607)) (node (lf 1990885) (lf 108860778528776) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 135253218738246) (lf 3350935) (lf 3350935))) (node (node (lf 1220745) (lf 9297942734051098345516) (lf 1220745) (lf 1220745)) (node (lf 4899512329) (lf 131955757547606) (lf 4899512329) (lf 4899512329)) (node (lf 132506789404873) (lf 6789140487533087719438) (lf 132506789404873) (lf 132506789404873)) (lf 3375457)) (node (node (lf 1908873) (lf 9298023799943902789678) (lf 1908873) (lf 1908873)) (node (lf 12396716473473078755400) (lf 1130533258238197772) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1144046262788374702) (lf 8781388851895389683734) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 1008900885470511148))) (node (node (node (lf 11074183301) (lf 17047249022) (lf 11074183301) (lf 11074183301)) (node (lf 135801968320663) (lf 105565330604086) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827019) (lf 1130533262801600592) (lf 1827019) (lf 1827019)) (node (lf 9150697582724241866934) (lf 8781587019075087368230) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5435940877) (lf 7822284265248361283614) (lf 5435940877) (lf 5435940877)) (node (lf 1663171) (lf 9150593972437638709312) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 7305550241306580729868) (lf 7047258181) (lf 7047258181)) (node (lf 3391773) (lf 135256305746036) (lf 3391773) (lf 3391773))) (node (node (lf 999886538786652302) (lf 7527136367765052981292) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1044949476249747652) (lf 9298167936022699835476) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449976939) (lf 7674674275065304383502) (lf 7449976939) (lf 7449976939)) (lf 3408241)) (node (node (lf 11611185293) (lf 131953073193006) (lf 11611185293) (lf 11611185293)) (node (lf 14430134419) (lf 1130494775867523092) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856721) (lf 8560117995003019984918) (lf 132507057856721) (lf 132507057856721)) (lf 1008913530995081268))) (node (node (node (lf 10134560903) (lf 1135030264486920288) (lf 10134560903) (lf 10134560903)) (node (lf 136902151184567) (lf 117659958689846) (lf 136902151184567) (lf 136902151184567)) (node (lf 8389369933) (lf 16375832692) (lf 8389369933) (lf 8389369933)) (node (lf 136905775456441) (lf 9002947957855609290808) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5704687637) (lf 116558836432926) (lf 5704687637) (lf 5704687637)) (node (lf 8412670172896167502018) (lf 139651399532616) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 7305793435686459179020) (lf 15369543845) (lf 15369543845)) (lf 3457325)) (node (node (lf 88255274414894044026257412) (lf 123156845821996) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 100344237589254090412032012) (lf 9372063014101892137072) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057873069) (lf 9076734911060837531662) (lf 132507057873069) (lf 132507057873069)) (lf 3473789)) (node (node (lf 1071952929991475342) (lf 9371954891426951331886) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704470204565) (lf 1130517865746268182) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867093) (lf 8560226081394077073430) (lf 68727597867093) (lf 68727597867093)) (lf 13087801408)))) (node (node (node (node (lf 1106053) (lf 963882483530252364) (lf 1106053) (lf 1106053)) (node (lf 64325255864357) (lf 9371810779537410097204) (lf 64325255864357) (lf 64325255864357)) (node (lf 999917328870719638) (lf 1130537658029604902) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9298276040563618513108) (lf 107763145932836) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 9597722763) (lf 7379481342685233922078) (lf 9597722763) (lf 9597722763)) (node (lf 2056347) (lf 8265042170506912530496) (lf 2056347) (lf 2056347)) (node (lf 1843297) (lf 7231952413996934955016) (lf 1843297) (lf 1843297)) (node (lf 1139548160517701820) (lf 135253084520516) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 100615985488019) (lf 9298275992726942973982) (lf 100615985488019) (lf 100615985488019)) (node (lf 57729259987013) (lf 8265105227498765598796) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 6051207674188580175886) (lf 16577781927) (lf 16577781927)) (lf 3457357)) (node (node (lf 11208532105) (lf 7379517380278345973806) (lf 11208532105) (lf 11208532105)) (node (lf 8707854107422429315212) (lf 16845438984) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 108861583835156) (lf 1957999) (lf 1957999)) (lf 1144021518340046878))) (node (node (node (lf 1409359877) (lf 14362894422) (lf 1409359877) (lf 1409359877)) (node (lf 3825655847) (lf 8855392017465150701620) (lf 3825655847) (lf 3825655847)) (node (lf 1549304248956272724) (lf 1130533261996294212) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 136905775440055) (lf 8707745999584586399782) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 918828891447050372) (lf 9150395795362336374814) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1040431) (lf 136352327729216) (lf 1040431) (lf 1040431)) (node (lf 1990887) (lf 114358336749576) (lf 1990887) (lf 1990887)) (node (lf 3178761) (lf 129756331606096) (lf 3178761) (lf 3178761))) (node (node (lf 1302683) (lf 98967589650476) (lf 1302683) (lf 1302683)) (node (lf 57729796874249) (lf 131956428636256) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257865) (lf 8560027918612425900046) (lf 15638257865) (lf 15638257865)) (lf 3514795)) (node (node (lf 11611234443) (lf 7896107279136445759534) (lf 11611234443) (lf 11611234443)) (node (lf 132506252353737) (lf 16845471756) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946281) (lf 7231871356900223533078) (lf 62129856946281) (lf 62129856946281)) (lf 1135014320024813612))) (node (node (node (lf 1105927) (lf 1080980471888609364) (lf 1105927) (lf 1105927)) (node (lf 1107986675685179542) (lf 9298023804341949300790) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 2056403) (lf 1130534363923857512) (lf 2056403) (lf 2056403)) (node (lf 66528440393833) (lf 8707908129171172032550) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 149538950201356) (lf 109961766567966) (lf 149538950201356) (lf 149538950201356)) (node (lf 97926090784102505085681668) (lf 9298276011418640646208) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564549) (lf 7231790286609372577804) (lf 7852564549) (lf 7852564549)) (lf 3522845)) (node (node (lf 15033958558) (lf 9371810775139363586092) (lf 15033958558) (lf 15033958558)) (node (lf 1044949476249747592) (lf 9298276022413756923988) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943819) (lf 7305793436785970806798) (lf 16040943819) (lf 16040943819)) (lf 3195253)) (node (node (lf 130303739076749) (lf 7896161322331974303790) (lf 130303739076749) (lf 130303739076749)) (node (lf 6241820741) (lf 1130531059751780372) (lf 6241820741) (lf 6241820741)) (node (lf 1085498367919587536) (lf 7674728322658879438870) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 12215148598))) (node (node (node (lf 13355835527) (lf 1135043458626453624) (lf 13355835527) (lf 13355835527)) (node (lf 12953526453) (lf 138550679928886) (lf 12953526453) (lf 12953526453)) (node (lf 15101305037) (lf 7305541231908302716936) (lf 15101305037) (lf 15101305037)) (node (lf 136905708437688) (lf 127555697705016) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 117110136283283) (lf 136350046027806) (lf 117110136283283) (lf 117110136283283)) (node (lf 8412670172895966150788) (lf 8855401035659521736776) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274567) (lf 107761535320076) (lf 7047274567) (lf 7047274567)) (lf 3211577)) (node (node (lf 15369412773) (lf 139649520484396) (lf 15369412773) (lf 15369412773)) (node (lf 130305886871749) (lf 698136016694919176) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091621) (lf 9076870019049658892302) (lf 139104396091621) (lf 139104396091621)) (lf 3383707)) (node (node (lf 1581231) (lf 7379517383576880857140) (lf 1581231) (lf 1581231)) (node (lf 1098995421161226388) (lf 1130538756467507222) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 112434528969722038816768052) (lf 9076734915458884042774) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 1135014321366990912)))) (node (node (node (node (lf 1597573) (lf 1080976068271767619) (lf 1597573) (lf 1597573)) (node (lf 99517816152213) (lf 9371846808334429126708) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798001593970114710) (lf 882806692436803640) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298262528114529304756) (lf 9076689887159191650340) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7453250302387237781643) (lf 7895990176750040891422) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12685058221) (lf 9371846814931498893376) (lf 12685058221) (lf 12685058221)) (node (lf 123709958095056) (lf 7674728314962298044424) (lf 123709958095056) (lf 123709958095056)) (node (lf 140204511772894) (lf 9076734941847163109446) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 118209782210711) (lf 6715398563727063498796) (lf 118209782210711) (lf 118209782210711)) (node (lf 44535120453641) (lf 9372062994310682837068) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642313) (lf 7305586271203111387150) (lf 66528037642313) (lf 66528037642313)) (lf 3178841)) (node (node (lf 12416508041) (lf 8264961095818015064110) (lf 12416508041) (lf 12416508041)) (node (lf 5436448841) (lf 738675560435449868) (lf 5436448841) (lf 5436448841)) (node (lf 132507192090799) (lf 134150351650836) (lf 132507192090799) (lf 132507192090799)) (lf 819749701120606252))) (node (node (node (lf 4630683653) (lf 16107462768) (lf 4630683653) (lf 4630683653)) (node (lf 65424767508503) (lf 8855446060660679245876) (lf 65424767508503) (lf 65424767508503)) (node (lf 778315) (lf 1130531063107223622) (lf 778315) (lf 778315)) (node (lf 135805995245751) (lf 7674737338654227218470) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 96217938911371) (lf 7527091324072197799966) (lf 96217938911371) (lf 96217938911371)) (node (lf 1581245) (lf 8265096213702441074752) (lf 1581245) (lf 1581245)) (node (lf 1925315) (lf 129751499767816) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 9003074085033454960744) (lf 3326217) (lf 3326217))) (node (node (lf 156136825323532) (lf 7379517379178834346028) (lf 156136825323532) (lf 156136825323532)) (node (lf 110514274869385) (lf 138554572243056) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712016101) (lf 7305658328797149446158) (lf 16712016101) (lf 16712016101)) (lf 3178857)) (node (node (lf 15771984011) (lf 7822338317239982850094) (lf 15771984011) (lf 15771984011)) (node (lf 131956429430984) (lf 1130512367651176462) (lf 131956429430984) (lf 131956429430984)) (node (lf 1657386792662138960) (lf 8707610882799672016918) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 918829986596020270))) (node (node (node (lf 4764803079) (lf 1008923977362178134) (lf 4764803079) (lf 4764803079)) (node (lf 66524279136309) (lf 9150485880549023481910) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956932425629850) (lf 16846225512) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528440295481) (lf 7674728341350577111096) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10134659219) (lf 9150485867354883948574) (lf 10134659219) (lf 10134659219)) (node (lf 117111747322053) (lf 7822338331533634011208) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 6051207673089068548108) (lf 16443580645) (lf 16443580645)) (lf 3309861)) (node (node (lf 1368227) (lf 112161729380396) (lf 1368227) (lf 1368227)) (node (lf 15772246155) (lf 9150593984532266614870) (lf 15772246155) (lf 15772246155)) (node (lf 68726792478765) (lf 107761669537806) (lf 68726792478765) (lf 68726792478765)) (lf 3342711)) (node (node (lf 11745452199) (lf 8265105211006091182126) (lf 11745452199) (lf 11745452199)) (node (lf 64327135043605) (lf 16845537300) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 107762206408726) (lf 16443662547) (lf 16443662547)) (lf 1080963977066709046))) (node (node (node (lf 7305658333200028598407) (lf 6641602572536254922782) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1581241) (lf 9371900852629469298742) (lf 1581241) (lf 1581241)) (node (lf 16980353229) (lf 78074452492296) (lf 16980353229) (lf 16980353229)) (node (lf 2072827) (lf 7674737355146901635140) (lf 2072827) (lf 2072827))) (node (node (lf 954862087049461892) (lf 8855392005370522796062) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 98531217821732469624815622) (lf 9372062992111659581512) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927719) (lf 8560226075896518934540) (lf 7449927719) (lf 7449927719)) (lf 3473729)) (node (node (lf 10846928735012479320070) (lf 9371909854331165917228) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 130306155323589) (lf 1130494775062216712) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091565) (lf 6124994653782087483412) (lf 139104396091565) (lf 139104396091565)) (lf 900806791725080606)) (node (node (lf 1974445) (lf 8264961099116549947444) (lf 1974445) (lf 1974445)) (node (lf 7986667591) (lf 11007123492) (lf 7986667591) (lf 7986667591)) (node (lf 139104664576213) (lf 127553416003606) (lf 139104664576213) (lf 139104664576213)) (lf 918844288233209928)))) (node (node (node (node (lf 1597575) (lf 1135019269370642508) (lf 1597575) (lf 1597575)) (node (lf 134702322458773) (lf 116560312827956) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510272585) (lf 1130531062167699512) (lf 6510272585) (lf 6510272585)) (node (lf 113038991888536552793096246) (lf 130852890460196) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5167751181) (lf 9371729702649489375262) (lf 5167751181) (lf 5167751181)) (node (lf 532535) (lf 8855355995265201438784) (lf 532535) (lf 532535)) (node (lf 942183) (lf 107761266884616) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 129755660517446) (lf 3187075) (lf 3187075))) (node (node (lf 12416376981) (lf 7895990184446622285868) (lf 12416376981) (lf 12416376981)) (node (lf 5436416069) (lf 136353669906516) (lf 5436416069) (lf 5436416069)) (node (lf 13282196222757368004680) (lf 8781325797102559870990) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3391835)) (node (node (lf 1908901) (lf 9371765740242601426990) (lf 1908901) (lf 1908901)) (node (lf 62128917192777) (lf 1130512367516958732) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773485231) (lf 7305649325995941199894) (lf 140203773485231) (lf 140203773485231)) (lf 918828887084392492))) (node (node (node (lf 13221568645) (lf 16912769148) (lf 13221568645) (lf 13221568645)) (node (lf 135802102669479) (lf 9372062981116543303732) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810635) (lf 13288824902) (lf 1810635) (lf 1810635)) (node (lf 135805189939383) (lf 9076689888258703278118) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 95667109314694) (lf 9297978755151535980574) (lf 95667109314694) (lf 95667109314694)) (node (lf 614467) (lf 8855401031261475225664) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 5460875833932270125068) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 134155988795496) (lf 3277077) (lf 3277077))) (node (node (lf 1302559) (lf 8264961094718503436332) (lf 1302559) (lf 1302559)) (node (lf 128107132035269) (lf 139654889193596) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145161) (lf 8781397854696597929998) (lf 16175145161) (lf 16175145161)) (lf 3342697)) (node (node (lf 164929764360204) (lf 9371864819434403758126) (lf 164929764360204) (lf 164929764360204)) (node (lf 14430150867) (lf 10403037198) (lf 14430150867) (lf 14430150867)) (node (lf 16175194349) (lf 91269531746326) (lf 16175194349) (lf 16175194349)) (lf 819754099167117364))) (node (node (node (lf 2617434119) (lf 1144031966183538774) (lf 2617434119) (lf 2617434119)) (node (lf 1405189058732695606) (lf 7896125297933001785398) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 8389402717) (lf 16846258284) (lf 8389402717) (lf 8389402717)) (node (lf 8121131065) (lf 8560181064089500958776) (lf 8121131065) (lf 8121131065))) (node (node (lf 14161207443) (lf 7896125284738862252062) (lf 14161207443) (lf 14161207443)) (node (lf 117111478853765) (lf 123158724870216) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 7674593209172499939340) (lf 15906676933) (lf 15906676933)) (lf 3260711)) (node (node (lf 29140078338053) (lf 9298077842039919706156) (lf 29140078338053) (lf 29140078338053)) (node (lf 59928820162629) (lf 9372026976508780085344) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792233005) (lf 8781541969884674048014) (lf 68726792233005) (lf 68726792233005)) (lf 3375485)) (node (node (lf 16040452239) (lf 9371909855430677545006) (lf 16040452239) (lf 16040452239)) (node (lf 134704470319253) (lf 1130504671606538262) (lf 134704470319253) (lf 134704470319253)) (node (lf 16309182643) (lf 8781541974282720559126) (lf 16309182643) (lf 16309182643)) (lf 918839882200670272))) (node (node (node (lf 1188989884648439812) (lf 7822194193255813709854) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1548459) (lf 9371954895824997842998) (lf 1548459) (lf 1548459)) (node (lf 8523620447) (lf 7305586267904576503816) (lf 8523620447) (lf 8523620447)) (node (lf 2072701) (lf 8560226106682844512324) (lf 2072701) (lf 2072701))) (node (node (lf 12282159251) (lf 8265105202209998159902) (lf 12282159251) (lf 12282159251)) (node (lf 1035945575462789314) (lf 123158993305676) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040927463) (lf 130851279847436) (lf 16040927463) (lf 16040927463)) (lf 3260741)) (node (node (lf 12282355879) (lf 9372062976718496792620) (lf 12282355879) (lf 12282355879)) (node (lf 130306155323533) (lf 936833943771676680) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307497500845) (lf 7305649324896429572116) (lf 130307497500845) (lf 130307497500845)) (lf 10603749406)) (node (node (lf 12282405043) (lf 7379562419573154644020) (lf 12282405043) (lf 12282405043)) (node (lf 135804116164807) (lf 1130511269750145062) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028053) (lf 134150485868566) (lf 139104933028053) (lf 139104933028053)) (lf 1008916278633300040))))) (node (node (node (node (node (lf 286727) (lf 954875276826345539) (lf 286727) (lf 286727)) (node (lf 8929043885775664726162) (lf 8855301945472603127860) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804653068439) (lf 1130531060959739942) (lf 135804653068439) (lf 135804653068439)) (node (lf 139104664461525) (lf 7305739405685070168100) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13490004101) (lf 9371720695450234617886) (lf 13490004101) (lf 13490004101)) (node (lf 2056371) (lf 109964048269376) (lf 2056371) (lf 2056371)) (node (lf 17114587351) (lf 7305658325498614562824) (lf 17114587351) (lf 17114587351)) (node (lf 1139548161054703836) (lf 129755526299716) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12282159239) (lf 9150666011339979096094) (lf 12282159239) (lf 12282159239)) (node (lf 1646665) (lf 9150539935839179931724) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 7305577264003856629774) (lf 16040911047) (lf 16040911047)) (lf 3260743)) (node (node (lf 127005875364007) (lf 9297969756748374245422) (lf 127005875364007) (lf 127005875364007)) (node (lf 8117504253868195217548) (lf 1130537656016338952) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007368015970476) (lf 107762072190996) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 1116979577060089886))) (node (node (node (lf 7158066364012550996100) (lf 14228676692) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9002857884217955877012) (lf 138550545711156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120868937) (lf 16845832248) (lf 8120868937) (lf 8120868937)) (node (lf 140204444672215) (lf 7305793449980110340134) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 112159649513604) (lf 7822230222052832739358) (lf 112159649513604) (lf 112159649513604)) (node (lf 450591) (lf 117660629778496) (lf 450591) (lf 450591)) (node (lf 1876163) (lf 8560226073697495678984) (lf 1876163) (lf 1876163)) (node (lf 3482023) (lf 8707908152260916215888) (lf 3482023) (lf 3482023))) (node (node (lf 1515669) (lf 9371729710346070769708) (lf 1515669) (lf 1515669)) (node (lf 57729259970569) (lf 136353804124246) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145191) (lf 7231862345302922264590) (lf 16175145191) (lf 16175145191)) (lf 3408225)) (node (node (lf 15637880969) (lf 9371810776238875213870) (lf 15637880969) (lf 15637880969)) (node (lf 123709085556937) (lf 1130537656284774412) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144046262788341934) (lf 9076536757075279380502) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 1008913530458210348))) (node (node (node (lf 13221666949) (lf 963886881576763476) (lf 13221666949) (lf 13221666949)) (node (lf 828762948696850582) (lf 7822284278442500816950) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 2056415) (lf 13959913552) (lf 2056415) (lf 2056415)) (node (lf 9372063017957162926262) (lf 9002947947960004640806) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 5435940873) (lf 9298023791147809767454) (lf 5435940873) (lf 5435940873)) (node (lf 1728707) (lf 9371954901322555981888) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 8559928838321111941132) (lf 7047258149) (lf 7047258149)) (lf 3440925)) (node (node (lf 1581215) (lf 105564659515436) (lf 1581215) (lf 1581215)) (node (lf 936859236700815496) (lf 9371954912317672259668) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040960235) (lf 8560117990604973473806) (lf 16040960235) (lf 16040960235)) (lf 3457393)) (node (node (lf 15906218149) (lf 136351119769646) (lf 15906218149) (lf 15906218149)) (node (lf 8929188018558074372242) (lf 828747553519894548) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175177961) (lf 9076626829067826954262) (lf 16175177961) (lf 16175177961)) (lf 1116991674574110772))) (node (node (node (lf 13355786375) (lf 1135039055815114819) (lf 13355786375) (lf 13355786375)) (node (lf 1515703) (lf 123157516910646) (lf 1515703) (lf 1515703)) (node (lf 761933) (lf 16846323828) (lf 761933) (lf 761933)) (node (lf 136905641238713) (lf 114361557975096) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10182981059645083369476) (lf 117658348077086) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 7822338331541218279556) (lf 7896161336625625464904) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 7674728317161321299980) (lf 1892455) (lf 1892455)) (lf 3522861)) (node (node (lf 12148121765) (lf 131952938975276) (lf 12148121765) (lf 12148121765)) (node (lf 100344827939109294114947084) (lf 9372081028500401651824) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639757) (lf 114358739402766) (lf 139104127639757) (lf 139104127639757)) (lf 3506557)) (node (node (lf 1433773) (lf 9298239972726016966702) (lf 1433773) (lf 1433773)) (node (lf 1098999269653364932) (lf 1130531059885998102) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727597867061) (lf 8707800033984021921814) (lf 68727597867061) (lf 68727597867061)) (lf 954868679756505152)))) (node (node (node (node (lf 1138821) (lf 1008918477656555596) (lf 1138821) (lf 1138821)) (node (lf 64325255864341) (lf 109963242962996) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553951382) (lf 1130538757541249062) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298276040563618513076) (lf 7674737337554715590692) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 13624254603) (lf 7527055295275178770462) (lf 13624254603) (lf 13624254603)) (node (lf 1126003272882405530) (lf 8855337980866691924032) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1585320401457348688) (lf 7674674271766769500168) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9335178535360133824700) (lf 8560226107782356140102) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 118208171532435) (lf 9372062969021915398174) (lf 118208171532435) (lf 118208171532435)) (node (lf 40136939708425) (lf 8855401037858544992332) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 6124994650483552600078) (lf 15503777959) (lf 15503777959)) (lf 3539277)) (node (node (lf 1515687) (lf 100067235512366) (lf 1515687) (lf 1515687)) (node (lf 8707854109071898083468) (lf 698136016963354636) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826572574767) (lf 114359142055956) (lf 69826572574767) (lf 69826572574767)) (lf 783720904101576748))) (node (node (node (lf 2483101701) (lf 15033720928) (lf 2483101701) (lf 2483101701)) (node (lf 3825655831) (lf 9150539922645040398388) (lf 3825655831) (lf 3825655831)) (node (lf 1549304248285167688) (lf 1130538759554515012) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 136905775308983) (lf 8781532975879558823974) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 112161729912964) (lf 9297969747952281223198) (lf 112161729912964) (lf 112161729912964)) (node (lf 1040415) (lf 138551351017536) (lf 1040415) (lf 1040415)) (node (lf 1892547) (lf 8707908112678497615880) (lf 1892547) (lf 1892547)) (node (lf 3211529) (lf 130855843250256) (lf 3211529) (lf 3211529))) (node (node (lf 1269907) (lf 7822230229749414133804) (lf 1269907) (lf 1269907)) (node (lf 7047028745) (lf 136354475212896) (lf 7047028745) (lf 7047028745)) (node (lf 136905372803301) (lf 9076536752677232869390) (lf 136905372803301) (lf 136905372803301)) (lf 3539297)) (node (node (lf 15772000427) (lf 8855337970971087274030) (lf 15772000427) (lf 15772000427)) (node (lf 123159329734856) (lf 1130484879860072462) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129856913489) (lf 7305658333195195957270) (lf 62129856913489) (lf 62129856913489)) (lf 1144008874291871788))) (node (node (node (lf 1006706695) (lf 1117009268907638868) (lf 1006706695) (lf 1006706695)) (node (lf 1107986125593821334) (lf 109963377180726) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728667) (lf 1130537662458789992) (lf 1728667) (lf 1728667)) (node (lf 8121147509) (lf 127554489745446) (lf 8121147509) (lf 8121147509))) (node (node (lf 149538950201352) (lf 7822320294045380313118) (lf 149538950201352) (lf 149538950201352)) (node (lf 97926681079912863791333380) (lf 9372062987713613070400) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 8559955859918876213260) (lf 7852564517) (lf 7852564517)) (lf 3178789)) (node (node (lf 303139) (lf 7527172396562072010796) (lf 303139) (lf 303139)) (node (lf 1044949476249731208) (lf 9372062998708729348180) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040943787) (lf 8560172033800502018062) (lf 16040943787) (lf 16040943787)) (lf 3277173)) (node (node (lf 8707709974640019669132) (lf 8855392014166615818286) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7852433477) (lf 1130533258775068692) (lf 7852433477) (lf 7852433477)) (node (lf 1990771) (lf 8560172038198548529174) (lf 1990771) (lf 1990771)) (lf 12214362166))) (node (node (node (lf 11208417415) (lf 1144050657881211000) (lf 11208417415) (lf 11208417415)) (node (lf 1515701) (lf 139650191573046) (lf 1515701) (lf 1515701)) (node (lf 16980386013) (lf 7674476113383164837896) (lf 16980386013) (lf 16980386013)) (node (lf 1121531563521933496) (lf 130854232637496) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12147925125) (lf 138549069316126) (lf 12147925125) (lf 12147925125)) (node (lf 1630279) (lf 9150548940839411433544) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 7674737324360576057356) (lf 7047274535) (lf 7047274535)) (lf 3277113)) (node (node (lf 99517413499013) (lf 8265096202707324796972) (lf 99517413499013) (lf 99517413499013)) (node (lf 112713566560397) (lf 1130481580922486792) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823949) (lf 130851414065166) (lf 132507057823949) (lf 132507057823949)) (lf 810737553727979550)) (node (node (lf 1974447) (lf 7527091336166825705524) (lf 1974447) (lf 1974447)) (node (lf 9003002017000365523092) (lf 10403102742) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104933028083) (lf 114359276273686) (lf 139104933028083) (lf 139104933028083)) (lf 1144019869408149568)))) (node (node (node (node (lf 1138823) (lf 1080976073842098252) (lf 1138823) (lf 1138823)) (node (lf 134702322573477) (lf 7822338320538517733428) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510272597) (lf 1130511270958104632) (lf 6510272597) (lf 6510272597)) (node (lf 9298276040562678857908) (lf 108862657576996) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1155085) (lf 8855220868584682405918) (lf 1155085) (lf 1155085)) (node (lf 16980091061) (lf 112163071557696) (lf 16980091061) (lf 16980091061)) (node (lf 843877) (lf 8560172030501967134728) (lf 843877) (lf 843877)) (node (lf 140204511707358) (lf 114362497499206) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 7896026205551422750854) (lf 7084333445201925619756) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7047028807) (lf 9372081008709192351820) (lf 7047028807) (lf 7047028807)) (node (lf 108807751488355205487820872) (lf 7674521152677973508110) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3211609)) (node (node (lf 15637733513) (lf 8855256906177794457646) (lf 15637733513) (lf 15637733513)) (node (lf 62128917192781) (lf 1130494775330652172) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735783) (lf 6125057705276382412822) (lf 140203907735783) (lf 140203907735783)) (lf 864785697394393132))) (node (node (node (lf 4630814725) (lf 16107724912) (lf 4630814725) (lf 4630814725)) (node (lf 65424633159703) (lf 9150593965840568942644) (lf 65424633159703) (lf 65424633159703)) (node (lf 1558297154291384394) (lf 1130533262130511942) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 140204310323415) (lf 8560181054193896308774) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 96217938911367) (lf 7822239229252087496734) (lf 96217938911367) (lf 96217938911367)) (node (lf 1581241) (lf 9150539929242110165056) (lf 1581241) (lf 1581241)) (node (lf 1925283) (lf 130851011411976) (lf 1925283) (lf 1925283)) (node (lf 3408145) (lf 129757942218856) (lf 3408145) (lf 3408145))) (node (node (lf 19059671060) (lf 100067101294636) (lf 19059671060) (lf 19059671060)) (node (lf 128107132035271) (lf 139654083887216) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241481) (lf 7674593210272011567118) (lf 15638241481) (lf 15638241481)) (lf 3211625)) (node (node (lf 8633859947400709554314) (lf 7896125293534955274286) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1080987069898653896) (lf 936833944174329870) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1657386792527921232) (lf 8781397859094644441110) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 11678277678))) (node (node (node (lf 1543626759) (lf 1080981571400237142) (lf 1543626759) (lf 1543626759)) (node (lf 66524816023607) (lf 9371846809433940754486) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810525) (lf 1130534364192292972) (lf 1810525) (lf 1810525)) (node (lf 8121147449) (lf 8560172056890246201400) (lf 8121147449) (lf 8121147449))) (node (node (lf 12013707411) (lf 9298059819944828796958) (lf 12013707411) (lf 12013707411)) (node (lf 125907840344261) (lf 9371864833728054919240) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241477) (lf 82472767504396) (lf 15638241477) (lf 15638241477)) (lf 3326245)) (node (node (lf 1400995) (lf 7896125292435443646508) (lf 1400995) (lf 1400995)) (node (lf 1053954476615417994) (lf 9372026971011221946454) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68727060930637) (lf 7674737325460087685134) (lf 68727060930637) (lf 68727060930637)) (lf 3449251)) (node (node (lf 11745452175) (lf 8855401021365870575662) (lf 11745452175) (lf 11745452175)) (node (lf 102762974726246480931749908) (lf 738675561106538518) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443662515) (lf 7674737329858134196246) (lf 16443662515) (lf 16443662515)) (lf 1135007172595253302))) (node (node (node (lf 1122313) (lf 7379472335485979164702) (lf 1122313) (lf 1122313)) (node (lf 16711688377) (lf 9150548930943806783542) (lf 16711688377) (lf 16711688377)) (node (lf 1135030266232471756) (lf 8707529810309797806088) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 2089211) (lf 8560181070686570725444) (lf 2089211) (lf 2089211))) (node (node (lf 47832447049751) (lf 9150539910550412492830) (lf 47832447049751) (lf 47832447049751)) (node (lf 127008023060679) (lf 9372081006510169096264) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798663) (lf 114358605185036) (lf 7986798663) (lf 7986798663)) (lf 3522881)) (node (node (lf 10847144912193109418018) (lf 9150593961442522431532) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 114912724033677) (lf 1130504670667014152) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057627309) (lf 7674521155976508391444) (lf 132507057627309) (lf 132507057627309)) (lf 918821190502998046)) (node (node (lf 16174817453) (lf 8855256909476329340980) (lf 16174817453) (lf 16174817453)) (node (lf 5839052823) (lf 16845668388) (lf 5839052823) (lf 5839052823)) (node (lf 139104664576181) (lf 129752439291926) (lf 139104664576181) (lf 139104664576181)) (lf 13423108168)))) (node (node (node (node (lf 1204363) (lf 1144026466477916236) (lf 1204363) (lf 1204363)) (node (lf 6936804533563976614036) (lf 117659824472116) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8120967255) (lf 1130533261190987832) (lf 8120967255) (lf 8120967255)) (node (lf 140204444672243) (lf 7231952430489609371686) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 5167751181) (lf 7084360459103108497438) (lf 5167751181) (lf 5167751181)) (node (lf 532527) (lf 9150503900445091135552) (lf 532527) (lf 532527)) (node (lf 106994141370981130044981282) (lf 7674737322161552801800) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 130855172161606) (lf 3219847) (lf 3219847))) (node (node (lf 1237129) (lf 8264925065921484406828) (lf 1237129) (lf 1237129)) (node (lf 57729796874309) (lf 138552693194836) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196226605860044872) (lf 9076473702282449567758) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3490139)) (node (node (lf 15637717129) (lf 105564793733166) (lf 15637717129) (lf 15637717129)) (node (lf 6510223433) (lf 936833944040112140) (lf 6510223433) (lf 6510223433)) (node (lf 140203773452463) (lf 7674584207470803320854) (lf 140203773452463) (lf 140203773452463)) (lf 918841537910636588))) (node (node (node (lf 10000375941) (lf 16912449603) (lf 10000375941) (lf 10000375941)) (node (lf 135802102669463) (lf 9372080995515052818484) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056413) (lf 16845946950) (lf 2056413) (lf 2056413)) (node (lf 9372063017957968363734) (lf 108862791794726) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 95668115988618) (lf 9371765731446508404766) (lf 95668115988618) (lf 95668115988618)) (node (lf 680003) (lf 9150548936441364922432) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 5534662810227242549260) (lf 1876069) (lf 1876069)) (node (lf 3162391) (lf 135255500439656) (lf 3162391) (lf 3162391))) (node (node (lf 10671546511) (lf 9150404810258172526636) (lf 10671546511) (lf 10671546511)) (node (lf 114912455598217) (lf 9298122900026426048596) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712016073) (lf 9076545759876487626766) (lf 16712016073) (lf 16712016073)) (lf 3195245)) (node (node (lf 164933992292364) (lf 116559910174766) (lf 164933992292364) (lf 164933992292364)) (node (lf 16309199059) (lf 16845488142) (lf 16309199059) (lf 16309199059)) (node (lf 132507192074449) (lf 7231952421693516349462) (lf 132507192074449) (lf 132507192074449)) (lf 900818892459933748))) (node (node (node (lf 4764917767) (lf 1080987066810892384) (lf 4764917767) (lf 4764917767)) (node (lf 1405189058732695604) (lf 8855355989767643299894) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 794717) (lf 1130538762373087342) (lf 794717) (lf 794717)) (node (lf 8121032761) (lf 9076689898154307928120) (lf 8121032761) (lf 8121032761))) (node (node (lf 14161436819) (lf 9150503881753393463326) (lf 14161436819) (lf 14161436819)) (node (lf 125908377247941) (lf 131954818023496) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 91268860657676) (lf 15906676901) (lf 15906676901)) (lf 3309863)) (node (node (lf 55528894341157) (lf 9371864818334892130348) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388872717) (lf 9298276029010826690656) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016382146554406048989228) (lf 9076689875064563744782) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3391869)) (node (node (lf 96218744414351) (lf 8855446057362144362542) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007206597) (lf 1130511268676403222) (lf 134705007206597) (lf 134705007206597)) (node (lf 9224480056519836713138) (lf 9002902903167637831702) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 918841539252813888))) (node (node (node (lf 1122439) (lf 7895981169550786134046) (lf 1122439) (lf 1122439)) (node (lf 1548443) (lf 9298276005921082507318) (lf 1548443) (lf 1548443)) (node (lf 6510338079) (lf 8707538817509052563464) (lf 6510338079) (lf 6510338079)) (node (lf 208915598835804) (lf 9002947964452679057476) (lf 208915598835804) (lf 208915598835804))) (node (node (lf 14429642899) (lf 8855401012569777553438) (lf 14429642899) (lf 14429642899)) (node (lf 963880284776317062) (lf 131955086458956) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577798375) (lf 134149814779916) (lf 16577798375) (lf 16577798375)) (lf 3293509)) (node (node (lf 11745419399) (lf 9372080991117006307372) (lf 11745419399) (lf 11745419399)) (node (lf 130306960629957) (lf 1044920334828765192) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127393965) (lf 7674593213570546450452) (lf 139104127393965) (lf 139104127393965)) (lf 13087522846)) (node (node (lf 12148170899) (lf 7527136372163099492404) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 891803996086911014) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104933028021) (lf 135249997512726) (lf 139104933028021) (lf 139104933028021)) (lf 1135017065582231619))))))
set_option maxRecDepth 524288 in
private def p26350 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17241d8437982420744161822b009a04fc0ee80bb1ec23d54784800f003e045c202840907fe0de41988f5d09420ba41ba837308aa302c5fd8c07181e302432f859086f338bc5fe8e1f1c5638c422a865f0b22124c71685c906f20eca682c3311a9d1d060648079009e001c0008119024234140ec8d091a8a076c0c9818b1ac63584695865f09d21d0235dc00500021aea682c04d0a1e1a8c02781d90326341434e8d4e9a0b143c03c86a3031607640ed81210232013c278c2c3009a001c0008f5d060a0cc42048d051aa235046938d5309e2197c3a0c4c704161cc628e81631ed21cda34ec3311eb9186e272804905d116462788009000e13042d685450a3a1cd434e87310e82127c30d85908dff1c8c37f46a39a8e08ac064805100a6015402686a31ada375c7988db09adb032403c805300aa013408c81211ada38d472d815503121424281818b1d223c5c7474d6d819201e4029804f009a3cc469b8d7f1c4604fc05c801f022e0fcc2048d6c8d47351c115807900a2014c02a804d1eae1a8c6d781550312143428485030316063c6f08ddd1bb236747af8dc08d4708ac6a38f5700a2014c027804d1e62343c05e8093003e003c05f8149028e3d546d982c9012e01dc35181271b5636e46db85070b86168c0fd83b30a8e06a41c6816708e203d2351c04d04563cc402880531eaa36cc262807900ee00240038001025635d41e882d10dfe1a8c36a809902c206646cb4f57823204847ab8f2b1eb535261e88d488d77039c35d842e9ed31d6c3684f5f8caa1a9278bc65f1e2e1a941e88d7c9eb701e40298055009e013469a8d071a8605540c483d10a12140c6ae8f171ab13d5e0268f31058601e4029804f009a00240008f551e56340c6988d3907a2131432f8f1705a234f437d85070d3e0c1438b83f3085d3cae09f80be9b7301e402880530cbe3c5c79586a5079e0d8c6cb8db91b6a054c02284df038e08740b94f55866e1b5e2808f5c8d4b13a4262800700023cac28e809d0e7a058435286d6812b04c404a4f4f9a7a0f4478b41d583aa0a3a37ec4d104161bf41684f178012000426284e90cbe3d3a6a3cf5b1e2e351c0a48f689e2f032403c805100a601540278f650232048478b8f551aae076471a4f55809a002400082c305fe3d7420484e70a1e14046bf8e491c820f4432984c51e9f147478582d09e2f0b24064807900a601dc026834f068e1404161830507e610240c98d7f1c4635b672483d10cae352604d8f169a8f351c02780511a42014402981d91b79351e7ad811902423da424984911a8e07bc1d84d478592014c02a804f00ee351c1a58d49032634d26a4c05300aa076471f4d47859208ac029804f00ee013416183371ed6351c08b8f5f060a007c09780dd176612ac1ab84549a8f0134029822b1ed601e402784091a8e34e469f809b1e95351e03c804f1a17026c0ed8d491eae351c7aa8d0a9a933d2c6b68f4f1a913dae78481d901763d8400f811707fe304c22a4f6983de0eca7b1c7430e313d8604980ba945f083c5174f5b85920324028805300aa013c03b804d1eb63d847b2813f020a3d8c6ab8f6785860bfa7b2cd1703b236c27b1c13f020a3d7c69b4f6182923d840f783b49ec30d64164805100a601dc0268f611b7a04b40ec814509123d7a7b0c2c900f2014c02a804f00ee013409f810502423d7c69a8d3105860cdc1828d3909ce197c7864f5f8302064c79b834a9eb702647ad4f5d85860c027adc0c9012e3d6423682c900f2014c02a804f00ee01347ad8387058a0d4c05d8d571a6e143c1808193069d3d6e1d381e712a13d660f6814c9e8b0b0c7a24f5783b2062c0c98d2c9eab082c78e4f53842e138c2eb86149ea3007c08b4f4f8cbe3caa7a6c5470b413d2e32984eb1e193d260ec8d129e8f19dc0c485090a1a1a627a2c50f06013d0e0aa81889e83079c4a34f3f81d603c40134f3d8966183a79dc47107d13ce62858f3785860c1279acf1f091d3cce161850f06093cc60aa850f03113cbe37d875b0dd93cb623683a7070d3cae2748f0c8dfb039c37e86bd8e861af2794c5d30c193c4e23683868d773c4c35d4f2788de0a5c792c6750d193c8e3ad86fa9e431b1439346e38ec21b8a78fc75f0e4d3c7600480070002134416781631e371bfc39186d49e3311d41c64f1780120004166842f1e2b1bec789c75b0e2d3c4637487570d8d3c3e29f86708d2719dc3494f0d8012000426282cf0a3a3c2e37d875b0e6d3c26096813101753c1e2a385828ec71ba43ab87629e0b13fc2a04f0389421902780c4ad0966168277fc4a10946168277ec6a90ecd3bee28286408e8f16cc353c6a70e8d3be60ab8159051d3bde1a984549deb19d414c857f0d1d3bce2348ef18bce19fa777c6f30d8b1d843624eed858a0b1c22a4eeb81c617841f54ee988d215643404ee783fa3b960d58295051d3b8e23481369dc31d7c379498d853e0a744c64edf88d219fa76ec4e105d51bde36785a78eb21b622d2c5a50956169a05fc0bf002e0302355c6ab0ded3b6e34e8731093d3b661de83ea9daf05ac0d447458b661a043a2875f8ec21d7a76ac06301751dae3b6876a8d971cd43ac87308d531aa43654ed3813204e4768c0cd0d8a1d8435b4ecf896a12cc25183d9078e00441764ecd8132026c4ad4ecb88be04da764c35107093b1e59983971601) (q (ReplayFast.packedGroup 6 0x144027800700020f8c68c8d0d1a2213a4263851d0e6e1ce434f86a10da21bbc0b0825d037206ec15881fb0b92346a1f1c04d0a1e063c0c58193000a01e40288f5d06620f8c6df8dc50d4a36621f1c04d047602f40498091003e003c06081430a1e3d7419882c3060a3c240c7818b03263cc400282ff00f201441f18da117ce373c3a08d79080f007c007804d0a1e0b0c182818f028e05241ef824107fa0a3c22a840701e611c423983b303ea0a6a203c01f001e03d410482971e3a0d6423b43e3800a01e40288077029204ac1ef83fd080e366c5ef84550e62082410680f507c6374a203c4e91e1a1a941ac83631a9e368a1efc24b081e07f41de80f484770014028804f03b208ec0c9818f1a32197c688423b83b205f4002807900a2013c2038193031634643528d0c800b03240298055009e0134002823b1aae13c471a423b800a014c02a823b1c7d0f661ec83df08a9173e246814c8477001402a804f009a05542e7869d1aba076c28481930312356411d82451a86357c275865500aa013c0c98d5905fe01e400380010316063c6948d43098e147439b87390d3e1a8436886ef02c209740dc81bb056207ec2e48d5a8d3b001468385cf809a13c609f81d90181002600f80ba800b13c416180c900f2014c027804d00120014000811902421a7469b8d7f1c46173c32b865f1c923904204850b06060ccc0ce8e291c060f4437e45cf824204646bf85cf0d751b2e238838a8d7704fc71182c3009a3cac18280bb03ba1284258850b0a02003c00f8e451c82045c6a882491c0607f40f381728b9f048471181191afe0fcc6a48e2907fe10141f9813f180a300c161804d1e5602ec7b081d703ba003c01084551c8a1aec69d8e430aa235041618d510d96380c2e784e5097a0bdc175469d824213c4029804f009a1a746988bb10cae197c69f8d39081234125d8c4f1009e014c34e81211a6204646818bff1761341616183370a020c0a5d8c04f00a62ec45d982c300f201347aa8d47060a34e469985071e9d2ffe278804f00a61a7408c8d0317622ecc03c804d07e635246a38d328d3b0484278805300ee013409f8f2b01763d84784800f003e008434e8f55058606a40f681e717fe34241828d05022d3426202840907fe11546038653181d1a76026813f017600840078f2b1eaa048427882c305fe01e40298077035207b40f38bff0d3a042c1828d058942142c0b981fd04911a76026813f0176007c7848f551ec2048408c811707e6101420483ff08aa1a74198867114a92ffe249814c8d3b2ff46a48bc489e313c4287869c8e333da437646cb89d2002400385450b5a130424f86cb0a3d13c627880c900f2013c0268f3103b2076c0c9818b031e35146b18d611a5604646a88d088d471a8438c842e89e313c43514bd9837207ea351c50f009a3cc434ec2c3009a042c18244f18a1e063c0c5819303b61a8c34e8079009e04640268f5d09e23412351c50f0586013435183048e831344004800107a2082c1688f2f04b51a8e204869d009a3d54351810b1e611a8e03c804f0d451a6633b86988d47063c08c8d0a8d3b07647954591856205321bcc7430ddd0bfe11580c900f201440298055009e013400380010d460de417f8dd71a2a372c6d781d902aa062425084ab09ce1434281818b031e37846ec8d9d1b82131c32a851d0e6e1a7c3688161037206ec6b68dda85ff08ac0288053009e013417f8db11eca3cc217fc2c304560144029804f009a101c6d68bd91a1e2f6c19882ff0e823d7425085070a1636dc6dd8d271b6a164406080bd0286003c0498d748b23014c028804d1eaa36cc03c81d10ca61642203c051009e01342878f310d3a3d221bcc22b019201e40298055009e01341bc84071aae38d40ec815503121424281818b031e04647488e8f1c1e396c6a88d88880f0de40298055009e353469a8f2b00a601541bc8d4d0d46389c0298055009e34d40ee8e3b03a204fc1158079009a02ec090801f1c42045c5ff8491080e38f432b8dab1c72164471b85cb067a0ed26d5c3751a9f17241d94bff845601340298055009e34d409f80bb003e045c0908e21001e3d840ee8e3b03a20b046008bff00f236ac71b865f1bba10041de8e3d0b22353c71c4ddd88aa124c1b983b31b7307c40a64dab85820cf426b87411aeb0bac6a9c3bd08a935361bc86a3045601e402a804f009a001c00081551aa6062425084ab09ce14342818f2b1a9a357c6ac818b031e34a46a184c70caa147439b869f0da205840dc81bb1ab635b61ba85c90b09354e1bc81d9009e01540ed8d5d1a0f015402781190242341c6a1807900aa013c0c9818b1ab234a46a8c20b0e63001c00084e90cbe131c3984d4f89ba0dd417643798d4608ac0648053009e01341bc8f311a9e3cac69b4d4f84563cc47958d3317662ec46a3c33105863d7417f84a1095610141ff874108aa0da41ab800f05d11d062498373075d0de63a081d10d46032403c8053009e046409083791c5234dc6bf8e23027e07747228c0518060b0c115804d01763d84007801f022e0fcc202840907fe392422a86570d7634ec72185911a83390469ec3330dad34ee26e837f05d91aee1e483df0d76083c72343798242074403c8053009e0de46998d31066201e4029804f009a3d547ae8d390a0e142c32f8d3d1a7e164469d8d2786ea) (ReplayFast.packedGroup 6 0x5ee27781511ee605ea6b6c3351eb9357602e815101f235746b64dad864636b27c2c0671eb93e0e01a8dac9f03019c7bfc5071eb90e0626e83808dc31bc43704f7d86a60e2a7bdcbe90a353de6243869884bf0ac412f4f77806a1bbc7858dac9eeb195438b8f7397d214727b8cdb70a3536b615c84c51b593dbe018807c9edb05540d44e5b8576396a6b1c50d047a358a7b5c73108aa03741e34d4381b211521f0c3e11a853d961fb8ada9ebf05440e981789eb701c479b42d185720b427abc15102f539160a884ef1c893d4614b828e9e9f076c0c44de982a238d40e98de8831301bc0aa824503113d3626186591a913d2e016807c9e9301b479b4f3380e63cca699cd330d690ff620183fc9e8b0b0c03884090605357e02e8d5e9e5f11c41f54f2b84661b6438b4e298a0238a278ec5d30c7d3a461fb8e909e37134c2a385b90b093a4615d8e909e2f0a5c10f4e9189f63a44786c2311bd50c06161850106760c023aac61d0eaa1b821f8c62f04990fb61f6843b07e1379e0308de69dbb18bc20842eb85820baa748cdd305e939c625185a29ccb112c222840a9cb70fdc17a46bf8eb21afa724cf510171391e1fc861c8937126c24b8e45846205ea1c0c2c100860e026f3c4f71ba61c5a689c0550eb7379c03e471782a2344a37dc6fb07a21d6c38b843281f3034c07c4e43827e02ea720c2bb046e0fec6f58dd39ba61c2271ec13f1a2d38ee029807c9c731bec3ad86af00f90e061c182e886df0e041b784549c53135c71443fd87fa115271ac4f305e538c630f84bc9c5f015427b424184820a3a3aac6f10ea91d463ac87509c5b023405e4e2b82a2014c689c4f91a2538a619985409c4f0ae401882d09c47151c2d14e218b723d3270fc1b3051d2ffe5ff86fa9c1f00c42094e0382a213e411b817a9bd7054427d817a9bd31c246e981789bcf1ad4378870b1a1d13de15d84f707ea0bd26f0c04702551cf639e86e09bbb13bc118865f1afe2fa46e24ddb9e461c126e9c7230dbd374622283849b8b130428e4dc38a0a192425985a89b7f36dc28e4dbb85e636de3a0873488270ae426683cf05a110462088443082536d60398f449b670ef42074db18ba6138425e4dad87a20b426d5c2c11db9000e02880f9000601f268ec03f1a39369611b8d7e8e7b1bc439e851887f713dc1fd82f49b3f352402a873b00fa1ace39186b29b13142c03383028dfb053c37e4d7f82a235b26bcc151046605ec5f4851e9aef05440bc8d759a0601f26b6c4ef00ba05ea6b1c5d30cc6191217ec2c305f9357e0a880d3046205ec07c8d5d8dba1b063a186c0845301b41804225845209ec1124d5b820a12242074617887e10e434a46118c521a4a2c5c617094a18422c3c58b0946161a34bc2810d2d35461d3846d071d353e232809d0d1a15740df87650dcb1d243724d4d8bce17a455c46e78df21b9a6a4c4ed0a39351e27281729a870f6c22a4d41811a029269fc5d30c1d34e62e984e10c1d08e611c828e9a6f12ec0134d319a6234dc6988e629a6f19747544d3587460e6c57e4d338de21cf2698c65f0cb23992054c08d0151191e77c828f0bb6081a321c643095a191a0c4c50d031134ae05e81ad011a073a693c2c108d611b41764d1f8c8218fc122840c9a3b02340534d1b8262029a68cc3bf0bbd1d363ad874c9a2f023405d4d1582ae06b40134d13846605ea688c01b0979343e27d82f385760bca685c6590cbe39c2684c2bb00c20bd23a7c6d30e861d3a683c1fd051d34160aa85090979340e2d386ac980709fc22a46d18da22ffe3ad86ae97d3169c39a4be58e821c42381c7030eb21ab25f1c01900112ec625e86790bb211520b2c14f1e360592167c2b9059d1d063ac870288a71104229838682c3053c0b0473f89fa1502398c6790baa115237ec20b098e00cc0b146ef898a0c8c28e46d984b61b643ac86ea8d77182c34546a5820a12240a240af89161a5a055c0ab001e02ba350c47105aa0e1a34fc677090e18ec34a469d8c0e17d425e468d8aba1a022afc48309e1150e33a84730bfa1a3a278c6770d2d101e1e9813687c711d434643df8cea1a2c34685d309b612f2182c04705cd0bfe2a68356828701c40a1423b8cee187c34a84430bbd050e16184090a160c12060c4d705c9001e2638160800b0014028800700aa378a03cc26b0ce1001e00282ff019201e40288053009e01dc02682c30476345c6d88f650a1e3cc40c98de50316063c6cf8dc30cbe001c06080bd060a3d74007801f0126345c0a18de91bca0d3c2638be517c60b0c09583df0c760ff42d285a908aa16ac2de84a30a860f842908de705da1cdc0dd83590d3e1cfc2af40079bca13a42638dc30586001c00086a50a3a373439b87390d3e1a8436886ef02c6058412e8209041608340dc81bb056235dc6f58de703f6011c1f284e105da15cc30b86150c4619c211dc053047600140288dbc847708ec28782c3000a01e4028804f009a0f8c7988193080e347468c85c309e20c147ae85a30c760cc42a38d1f1a26346c1b18f4a880f001411d804d009e01441f180bd0126024400f800f0182050c2878f5d06620b0c1828f09031e062c798807900ee04ac1ef863b09e22fa46d284071ba113c62e185a487c707640ed8d1c847700140288193031e08ec6fa865f1b9108ee11d818f0316064c00282ff00f2))) (q (q (ReplayFast.packedGroup 6 0x12f280bc4ad0942184a80ac34f068e140479b50138ae60e32808c45f2011403e22f9009201b3c8424745258a4a0bdc1a2500b889611142075009813204e2803c321063e32c2802ce81193a0cb474250038a920d5a800c4e302e53ffe29d86709ffb189c24386949ff705f41264ff38b3613c24f6c63b1fe5095e7fd8a1304ae27b27fdc25904a629527fcc46f1e493fde1498f249feb10ec2074ff38216092a7e9c0e31fa53fc623286809fdf18a434a468d88ca1a322b8c5ff0d1506160c282468acb15c42b284bc9fdb178476f4feb873616ca7f4c5eb0cfd3f5e237829909063c9434a84f10ad23f5a7edc2991fb53f9e222838a9fcb13741754fe387d63f86225838a9fbf0a64237868a9fbb03cc1f547638ec619fa7edc46f0ae93f6627082e89faf14141ef40e1878203827eac3bd08193f4e2f082228aeb15d47924d9b8a0a366a7e8c50b05f91d8e3b182129f9f0ef41f34fcd8bca3b7a7e5cfcb06c904ee072813a9f971c343644fc98a163e126d7c35708a91d963b2870d06cd321e26d860f0966160263ec0711ecd31ee6d78c7d00c2017c63d4c7d9b5e321c02e8c7c9b5f014402980551b5d1c0e029831909f601f438182f49b3f0cec6cf4fc79f36083435e4fc589f605e27a8c6130c1a07f47a84fc383a208ac1f98fc1827e39260348e48800b001403e4fb787363eda7dfc4830d2936b60368f7e882700c471c841297ff00b47a58bff1b593ef609f81169f771ab4687c7411a1d3ee6277865f0ddd396e01683251cb53ede1678ddb1a1d3eae2728faa8da31b440b14fb58bae081a7d9c04305cd10162028f369f63139402482ec9f5f153c0ab4fad805e01f206cc0d9078d3eae02482ea9f531d0470340e781ce058a716c1d91c593e9e0e98e129f4b0cc43994fa3838a35027b8c4e90b5e3dc2721c0691c853e8626b833d0e653e0e0238f828e67010c3994f8f89ae3e3a69ec0731a793e6e1068f9a9f3f01c436b4f9d89a20b3a7c8c5011f213e6e26781629f3303cc1114f9786a2154238cc1fd04951af638c825a81cf1af40734f958e06381a7c9c0691c593e4619b82289f1f0ccc1744f719ee20bca785c2cf1e16146a7c6c0350416058a7c5c05d04623d5a7b2c439081d3d1e2508f5c9e0303cc76c4e9181fe038272dc3d105a10c0603383008d47381c1fb86a30e0d391603386d68d7b1af43694e1583ba02f2709c4ef02f1382e35685a702f20a947ab438f80a63d2a1c4c389087a0e3a166c0350599348e1fb8d229b7713b46dd4e0780be396a700c5ef097937a605989c09bbb081468c4da789b619ca6d1c3e505d9367625585808a3f147c6ce4da18a0a37a2166c3d10599366e78086489b3311bc3434d978a0e3cda6bec05d1c8935ce38d86c28df71bec37c422f811208ba697c46b07d134b6236838481db03b40704d298986196c28e4d2589ae0ba2117c1a5032208ba691c3f51b4d08be0948f751e8e08bc08f81251a4636647b28e069a47348c56d8d2507ee3802692c2311d2238446be865f1bba384c7054d239b3a35cc6d08d970cbe13bc6878f730e82366c39a83811b8a368a686c4ff0cc23c72680c20301c133662388cd587d2112c1c3451f87ee0fe470a422f823e147c6868f47045e34b46cf8f651a5108be6868cd51a52017c1fb84ed05ea1c1c360812502523404692822f01f1335668680671b120c0c6978d23046e0fe43298a5115de1486135824c8a3f3dd47a3811f19aa386224bc521092e147a66acadb19b203141fb8cd499b3031466c4f8387ca36aa7bac0671ecd35de32a8d769b3f019c6cf4f6b891605127a3c1a51c323d1c0338db09e9b0d4c04a4f479c323d9c6d84e138702384a786c4ed05e53bfe262851a9d23343c6e9cdd31bd5390633985d30ce137a6780863e8e7f3bfc39f4dbf88860faa6d8c32906223842181c50f0605367e2808302880f117c2034d799dda3daa68fc50d1a3d35de2778d788edb014c6bb47618636367a3acc4ef1ee91d5e2798de88ea7014c795474980c23a423a1c1551e8d1cce1608dbe8e5b0c5c7a6449b80ba126a395c2c11b611c8e0308e4087f70aec1fd472180c23c32003c14f000d1aee33a86ba82c7053c0b142cd85720b32169c2b905a505d60a8817485eb0aec17a417982a205e20bbc15102ed1be61918f828d9b1be4366471d8e5a1c72378c72d0e551ad637886b48e131c8c384470d8e921c3235cc7490d711ba63ab86e88d371d8434d471b8eda1c6a38fc7430ea5002e3ac800a893f1ccc24f44378e4210da38dc71b086d1c7638f84368d371c7421b400b8d36002a71ac50705f938be02d8e349bd701846f54d89858636226a3c3191c5d08a616182289a77054c6a34d198cf23462687c0611a1d1a5e24186968d4b04b435242ff858a0bfa1f1c67507c50c1616083048bbf0b0469d40c185820302070c12f01c106de33c85de82af055c0db46958cee1a521abc2c506ad05ce0a9817285cf0b0417342ed85820bb22a8c67b0aa11a2e33a868a8d1319d434446878cea1a1a181c2c30605081e0ac8206878f0b1c1e34145825a0512347c6750d1d0ba616082e885cb0b041724f458a163d12057c677015d3cc60398f308c370b0430d4ef588ea3bd2705ce011c163e262778f729b7f0ddc17442f189da0aec6df82f09f0f0ef42054f7781f6009a7b9c3231eed) (ReplayFast.packedGroup 6 0x75488981fd04c24424598829721263b9c0ef897916ba2d1c04c908d0d921b940df85530ab60f8c58941df84c207f414b814d025a040c841828f03be3daa884d11303aa218488d9109212e07f414b814d025a02bc843828f0a9e415a88aceed07bd444e1378861132a2cc488a8297029a02bc843859f03ba1a9486a8645040217dc11145998ab616624b7c16b044904ce07180f3026e04cc231809912dd4316305909896c30ecc73341d590c2446c84581fd04c2444c8628b61052e053409681d52105446e33b867516c1444e84581fd03ea442433a8297212e05340968103015e0a3c7b585932171442643089e2a20305f484149e3853e278a845c29d14cd24162b983e290c309bc151911b2212444c880886105422414845911d9dd22d72482cee9120921864308978a237444c88d910912c9446e14e8a7b9dd229ea88cc10905f2104288bc43b08960e32889c2a32202444c0fe817d21060532889d113222b0a7453e50ff81e607fc87f5113a18a4402888c11f1ed60532887c681221b3bf483f510b88723f9a884c1e722013b9e8298ee6a20b1d7c7f686c52209441e14f82a313c943a633d81af051d05c614a81710c0608827bbc1011eed277e4ef829f21d1441683b90e4a207180c2978672a2030a7c4e150fd8d8a43f287fc0fb01c143f684e8964958725247748ac2a1f711a487c8136a1c702dc87150f99dfa3b7a87bc1bf21eb1b9436450f381120d32878c2d5203d278614f89e0a1df183411150ed8de60aca875c2d5071143162cd90c49ce3128473850e99dd2247a4efc29f13bd439e0fe8fd2a1cb059c1124b5b96b63ba44bb408382fe020c0d450e3816a009a870c1190445437e29f86728f4f08040db47a58f4a1e9c25e4861a116053242fc85f10c212f286ec2950cee435c718828502a6088286dc6271ef143660ff8026a1ab122c86a50d7852a3b9477c82010979435608c8144a1a711c416a90a107cd4146234905121394346049808d070d42c631c90b0a19f42f4006803d1e6e0d32866c35106a6055a865c1b103c9265614f8994a19301b41a54eef9dde0aca4cac29d1329431e100828ea1030b0416183449ae312942508644844f420411347439ad219646b8406f80de1d0a862c0af0299430e02182eca183176425e50bf80c63daa85ec34f068a019c79b50bb85aa0e1285cc09102ad42de8439057015d42d62458698a167167c25e50b18c6612f2857c55d0b3142b60d78f96a1573b7c07185e107d942a604b907ea14f1bcc852c6c520f5428e2ce8f96a143112c1c24ff18aae3fc284fc0f307d942762349008a13707f4081824aa1330b541f64ee99dd211a477e9008a12f0a7c4f250818506073a10ac215039d41de0718ee2a0e3188c31684bc8b3302740df45958b2a166425e4fb787423eda837c0490149300e23a8c02a0db0c3483b503b862641b25cfc4ef173d404e18c903a97ff0c8c5ff4f7186263dc237dc3230df53fa626190709f8b133c8374fa788ea404a1c7c32f071d3e760298fa69c5b0a5c840406b80d638b2707c0371f39342e0308fc488c311847f44405864a383a1fdc5070809017e02f83fa8433194c68541cd89be073206bc21901ad368e2708da29ff30a4c7fc430380e60c0a69dc0491a75300e33a837506d2300c792509588b60e5c247503188ce40c27e9c4690d8a1d7c09b8fd31dbd424e14b80f30c16088a848c17d048d423e23683ab092942362319008a0f7119c83d508b83fa040c13090831ed6078c05750898b3602ba843c48b0d29421621c84431fbb18147ee50838206091a840c5ff0d1141fe2348138a0fb15fc1f1507b813604e2718c6251c6141e624580af0d2a165c71841cd808207340b9437f86da0dfc22a507780621314276807d0ec21abc3568f230e820b4420d90429f6b00bc263876081af035c7da4e1380a6384a6d1c0471b4539161a08e44a0eb151c839c5070b4141c6275864d0a3941be1088162a0db01847b8506b801a3d727bdcf7b02f141a62d086271fa1419e118817aa0cb17f434540f998b600fc07c5063823e103a3abc0610ead344600e8d10a0c3151c13f844107be41827c6c4d11f1941862248694a0bf0cc482f4f359e6a1a0282fc3750c35416e2de905aa0bb072c1be80aa81f304c407c505b8a12076c71140f98396029202bc05701f141660978131096a12dc01350578a0a168a073c4cf0422039a82ac6f702c12ede0ee80be973f130428d4b6d88d21a025b5cb6d16d6030c0628b7c96d72dac0638b9e96db2db45c780c9176d414e096814ca0a31b343b48680a09f189c205504d87ee1c0a825c4fb1abd40f626e803d067e40f2824c12f02620b0401e8026a08f17bc0db4f3d9e7a160a80ec045203941162598588800b00ac002504380aa0bd2820c2c105860d2a81fc4eb0ca6147269bc12f026212e469b503d86ea0ba281dc05500f940e62558588a06f0fd4381494f8136253a81ac363064e0b3a819c05101f11aee23982970d7540c604f81388adf03cc137812a8ac7158c2b784bca05f0b1c161840ca05b137426d83e6a05712243178115081d40a633d90278a9a1152812c3a905b20d3a089c10f0226009a811c3a90ae611d41de82d50a4a0f9c764869ca04311f422f869aa03f0ef41f4501d843a400280dc2c1058a0e1280cc56d0ac212f2304c5f70c12)) (q (ReplayFast.packedGroup 6 0x466c05c84bc96bb036c147464783c2191a121c27116b9036e12180daa37b33ec0618d6a82b7056c6a5400980d2002408b4949801e25228ddc00f001a02ea860ceed2182115205ccd11004602e28dcc57b0bf61a228dbc34b0769454609686771df2454206dc0db236b176c103413b88c604ea8d9c47307cd46c626d861493bf03f44ef4f998c0a3e62515c5e5145546be1499064a35b072c0fd51a78c42469a8d5c6210786102a8d4c6210c5615928d3c62b0ac52ec62858bb0a0fb0a6483e51a5853217bc34548e985320a3a088c11103ce23a20bec17d04ce420a8d1c553234317848cfcf2f0896464a8c4d1891dc5467613c8672a32711c41c6919307153c467889182a337008400d80b8a333024c1ab5197803e006405e51958c4e36ca8c9c2d50769464669c83ea968b17a45a2518189b60e328bfc63b1b65441e2ee83c5040d43f60818475025a12241de8db30c7a11541a8869c9deb17f477a42a59dc63b7c07182a4a1db1b148c14efda3063bf423050918c5e19c2845c19b0255419623990649e2303947884faf817a05124b2c4ef1ead044608889649f4f15cc3434f51891236ca704c08902552d6e042812a94fb05d4718411196b6044453e4d35863213ec3b64a7da1162aa236dc2c1058a45b47d3462d860e0ed20bac47514f9044608880ab013223a40f78d3482bf17f4336411196b604440a6415d83ba040c7b5411191d22d6c0be8099022204cc4198a2102ba094408190831ff6056413d862d165e0964554415d944220cc0be81d11f5e099c096847506b208ac33a8ce31c4a040c8418dc904f60a0c102805d07c61a2c0ba8579039a0e0c36d8f511c12396479183c902be05741694faf82fa09a408190831ff6056413d862d8c5a270a700c5d30c812d6e0f688e895870a4c3454a7d8af227862fd8686938711d41f1868b0ace15e470048e991d2270a4bbc501097923a64748977138526162fe867292f317f43434977828e0a7c5544949801a02f20dfc1bf21ea40c22c8c5d3202e1902088c11116610a962f08ed8822325941528591022207e4554493183f20532152cb31028e24c409982a5140a0a7c0f78984854b2524152918104b207bc4f04949854a25e44a4897721d925e684e86c50de60acc8c042a5826628844bc8a7d211226541524a7d92f22b0c55482a304a629f2152ca49054a268a561c97921fa1bcc159917f1491277e101909092f344240f79107155124c60a38930927b07740fd4931926211a449e918116b609647788ee105662b0a49ec97915860a7449e41e183c23eba4bcc269020625e43148ffb13be2b0a4bcc97905462b0a79ec19d0ce528d626d8f3c926304cc4988ee9146943ae1d490eaa31f171c338518da2be112c350518b8c0217c4859403b807604aa8c4c2111dbd461e3008672a30b1704057518388c6039409b49778d8a1d7c4bb5181929245ec562517f853a2aa28bed07b1dfa3fc24bbd09d1de625da8bdc5e714f545e62f28a7aa2ef128430751758d8a1d7c771820f1dbd45ce26a860ea2e3026c3414f119e22084a89ac6010979351604b868388d21a0c83f4ce1858e0b041f34c8f99c2323c0618d44a1671674859510184de4402099d135026545be1118045044134d61d98d3519ed44d60f69134a2db008c00a80a4a2d704948b4c19b044934d669a8b2ca2cf11c41c6844b07dd383e1838e0ea19712bc28290cb004d459617b834ca23b136426a822492f344744bc5163896612ac3225161877a457e16a8f3aa2bb136c2c1515b80c6345a8acc4df0b05387e33d8e1ea2af0ef423882d507cd04467748b2c821b04440868026a20307f488050c78cf2431a8aac03f008208928a9c2970ae1354e2388d529f5f02447d7515188ea0f8c2b3912aa29f174c781860ca29b054c0ac8220a297203c40880269af3087c2718222828305046bc50cda19a0a3a8a4c077019d451e23a85730d1d25be077896ea28b12240a251438c52092a8a0c5390ce544fe29d8672a26b44d4099513d8a76173284bc1fd212d44ee2388384a273122408a8144a26f142c3205135828e270c474c2ab11d144ce2a983e2a1f3178453dd0f9213924f653d893c8d071b3434150b9a1720a3a898c5970d2544be21c83e898e70324639512d89163bb2893c4fd224d06160838184a25719d484380af0916141488a5077895e12d42d04feda0ee1b343b48feca2530f0c31085f30f4d1d1e2a98746a17f07f4123406580ca42fa890c0972241443e234910e8d071da4341512789fe1a62892cbbd1716030c5d5415b82b6338a891c4ff0c814486354907ea23f07f43148248a23714fc0d4413382662aa2889c3070a3904ce1588132a21318a484350dd8c5e425e08a824a88cb11941b086809fc711c47f14ee78e9e17b2589c63b0d3104ce151813293c71814430c0f304490756282864882b7030c648413383aa278c5898861212e25e414b85ff04e6026414e8a7d03fa088c110813302b61b2437281bc90c307544f18b13212e218488d829d1dce29f284bc2970bfe09cc716868b087211d427890971e373c6c33950978bfe0a5c345843909e21a542ce859f1c5a09cc2bd883321b9424e29c834c93c70754430899513c617fc14b909720f318a430b868a96bb180c0b68224968f02bc2c990789627218459841df87362c320eac8612236) (ReplayFast.packedGroup 6 0x596268816486e70a5477290e90b4508b621786610c960c1c29d822d06e6100c375819f032e392c7198e531c0a13341e7921b006e3e6c6cf86d30daa0fcc7b186ff085a0b4c2468359076d1bae11684030dd6064c1928c8a8e031c046a58ca48ddb36d464546eb832638ca201c64b0cc210bc116830708063a2c0d2819d0e0232747068e7b005e3d147e382311ba9100e18383250616100c7a281a51949100e375819d08051bae330822d06e60c2c1928ea31d62488c65c44038c9610bc116830b079e100c9058de3093b083424d44038c9610bc1e783250806083424d81a51901100e18384ff1f0a32121b9c391034a1c1a116c22d06e6100c188849d1c4a065c71f449d9c8a0cac69e8c8a8807392c0cb8d3d1c490dce1168373034a38921b9c22d0cc21d343768373188e2fd4195819f17150dce330822d06e61d3437683071e8a2a2c217853509fe192c24e832b1c32054c7d5861b0792126c1078d8f05fa0b04201449d86e63914330822d0e9a1bb41838f4515160b04217853509fe192c64281531f56186c1e4849b041e31e417e84038c42100c3de84bc893708c412d86eb093a169c24d474d9d620cac7228cb88ddb10bc11683071e8a2a2c11885350c960834267878f05d60f2412d849d8dda1bac3a685a709392a2e6f7832b1c8a3202142c285048d1ef61a883e08f1f00a47e34373845a0b04183842f0a6a199433084ff050219e433d8c67189212f4195831102a605548a68b8d187e2fdc6098d9f1e8a08343178bf104621ef2116c2c10a760c1c29a84ff1f4208b47c88bad06e60a0433c828b0cf62efc83484bd151631840a9815506ea073c5fb8c1303ca31740dd81d30f1d0dce5d6822d060e3d1421786610c960dcc6328bef1a7a304466d81a51715336e118802b1f8e06745fa4373860e08b41b9822d060e13fc8354bad845a3e845d68d3d19bd2eb67d0842f060e08b47a28cd71756198467f8bad0c9608c41b9802900923f1c66d43738db214d433084ff05d60ba41b9836907c23eea36cc4031fa108b60d286d91f4248a43258661085e064c9108e73005606746ca822d1f8d48a618c8cf2a4430c6471f46d98cc239cc325842f0326322c652819d1b2a083411686d89c9343bc72446d98db237aa7c5c22b1bd539ce65c83191d453896712831906563a5a712ccad062232926cacc850632385a35ac6b51d2e0c7473d4d81841608346ca4d4b864a39ea383c707193a0c74656470786560c94740470186160c6464e46b585de0c447c546a386a20e2a217c42f0d6a199429a81a519220cac18c8e671cc23e94910442f8cca10bc64892290cca1ad42178c911c8a398429a86611ce60d046c0864b032e389427d86a2885f199435a87011b92352c73083f70cc239cc29a864b0326389468487071ec610bc29f8d809a97199435a84ff066648847d08e67018e08a46a5522180ee338c0ad80c91f22399a7ddced905f936061e483d305d6011c6c047018d6a19943808e6106663d12380c665032638943328fbb00aa3d2c08c8d808d6b199472c86611ce6069464884050e021ad40189221032638ec7124d0989f63422914c11f1b9148863328e5909fe0c1c91052279cc20c2c72c4f8b9d020c2c74b449d8bda12747c5474f8e9e058a912c4f31db5488e0338f54a4430c2c1928c911f0a398290fc27b1e8a0c0c123521d88d60f9a90dce3f061638ca90cc44b087a0f9a90bc4811fa948562218494a4271b541e786ff05a5484623883e682cb0594169520f9c323ac41068e66a41b11b46e88494a417385c1858e0ca4130a4c344520788d63b62113c29502ce089a902c2772281480e2b9897894fb25e4843856714f948061498904a3ff140417e51fd8ace3e5a8fdc5790c0e1a3a8fcc6ab0565447e131911ea1bf09e486f50c581e64312836c05520d9404e0179012a3730a648dc49df84ce277a4b7c26f12dd428e0d990a29f8b00cc7e243fb80e20fea8fbc02f1c31418625690609e6b117479a498b8552262a8fac2a3053e0a744ce4b3f82163b72459c8b305522322574cb3f15e2105c5744b3f883a108c59f51f38a1619224f1c27313c547c620e8423108d3a460748e90a3df11f423f847b120547b627082eca3d7005c00680a4a3d3143c25e4ac19572105c56050c38706430a0dac1b50aa1479e225843d07d503b61e080ec9a0f04b468351e588be3b4a8f1cfab071145568aa80a89d230f1474851e1821642fa8efc61b05ca0c142708224a3bb135c1754b5981362a8a5a0cb59083e10945a04b5996b2105c5a751db852e182434751d988ea0e12822c4a520893db60a98f6c957f05ac0254a8b85d2004c25e41ff951610a455f40ed83fe03b2748c1ff1d2140e62509038a3af1b1481851d589ba0b92861c4dd2185474e8588698a3a319dc68350ef827e04aa559d0ef157e109455951cf820a103286ccef921b20a3a770cee10565473625684a10c19472e486842511f147168e28ab708462a428e4c29d1331471e14e888aa38b10a42128a88a1df107c20b8ab69af335e487751c3897212bc32240198032003407a51358be244d24bcc47312f1470604f855b037d2d760968b5d02893c1e239869d0d15384e2f48f109a070f148da4b4589a63c1a1c7ce131a060e3a51cc4e30c1d28ae5158b45147128ae2f38a2aa37f35a432f8d4a8173)))) (q (q (ReplayFast.packedGroup 6 0x8741bb83750dde1c8c03e876d0d6207441bc825f03f51c8e60484c10ec11bbe015802d17251afe12d819b184e000c5ba80610336319427383170cbe379c5c48505170a1d243ab849716de1cd42d387411bd605e47e182f484b7066c5c68c3f0d7e309c12d84e5058219ec228828d088e10fc0a98bb10dde071c69d820919be304c3a98c688ddf30243918ec08d7f309c12d80030d7e3194283844709ca054c160843f0cf611441468bb100e2130427386ef0caa144428c873b065e1acc0028b971f4a30140638e3d17651bbe2608c6509ce303c62f8053065e337c6e286eb0e76074c3598bbb000a1bbc5d446bf8982309c12d8c6509ce30042888c3b0a0a30e435f87350e76169c3598f9d176a0cbc0028b9d0ddf0714046906e8d7f0cbc5cf45118caa1cf4715425b98ca16ac390825b180230dc02984c10b5a30e428285111875096e63284e5058219ec228828d088e10fc0a98bb10a0e096c62f85ad1d81096e632850704b6315c60584c100a61446197875884b7139416485ad0b5e096c6228e2b1f4a1b7c5d286b3005612661978e3a846b343c39a400383360a1c123819d00062ddc5fd8c1d17ba014c2778499184a144435f8c170dde131433c86771dfe14742d5864b0e423bec11a8c1e8ddf1cec3598a788d7f066c5bb819d183a1444277867b08a20a34223843f02a60b042728bb11832264c2238153058210fc33d8451051a13945d88c1903362ddc0ce8c1d0a2213bc33c86750e5a308c35f8167038e28e460f864b1b891afe2238153058210fc33d8451051a13945d88c19203a2f24016904c8a230c9c18d8c171832142c63244998336000c5bb8bfb00a62f740ce8c1d1b4a1b7c2d386b30e6a12641978fe9184640747a58bc8893306740018c1d03362ddc0fa81c7183e0cbc2608bfb17ba36942d387350c3213bc69e851b0dde08d62d68c2080bf00ac26090348007067462a85110932017c11a87210d7e302426085ad065e000a35fc2350e421954275849900a638ac36f85a70d661cd452b875304121afc53c8c2c8d7f1c8469d81c5174a0cbc00242358caa13ac24c85ab03ea08d424b8519065a0c9c18d84c104b630cc35f8d3a84b730145fe8c0120be302211ac6550e6a1ce439d85a706f21acc7158bdb00a208d412d8a79041234ec5fe405f8a221264609805f0e47014c1978d768d7f08243a9400389d6195428c800300a61d62001c73b0d661cd435f8bdb046a0fe4001405f8caa13ac2d587210e4630245ed8c0b09822dcc28e87350e82017c3c74b7386361e3e3778c008e4319ec33a87208e47014c38b85a70e6a1b7c359865509d61d4c104832f0eb201f40028dc5097e00a40b981c7038a2e92377c67b0cee41ca24cc19d03362e045ba8b730caa1bbc24c8749170a141c5bd83170e4512666d285a70e6a1b7438f82330caa13bc28c84991c8d1d2633d86750b5616b45c18721838e4562377cda50b4e1cd4277819b0cf619e433b815318ca2de4262878f0a322dec2d582c3097a137c5c185ad0b422e12288c19d050e091c0cd86790cee14443908b8116ea2dcc5c484ef1afa142c2d38c650c821cd45bc864b0ddd1c86161867b08a20a34223843f02a61c846038bdb181e01442858bb118ca138c5fe8c0d17c229e2390c0530e42139c2858c5117da35f436f85a70d661cd4197874894f30c9c7b7472180a60b0c33d86790cee054c63284bd097e138c3908be717be29e43244bdf97da318c32d906694f313bc0298679088e19dc226840f0c82192c833851d17be2fac53c873697cf1c846158413189d2f863578a799e461012390c32f064a30aa288c19d050e091c0cd851118ca33fc63d86790cee2f843908b8116ea2e245bc82310c821314325817a8e432f843908a7897c319e433b8be717da2f845ef8c110c9219041f9864b05ea36dc3c74721846234a43908d7d186934a633c86770dba1b7c36086b3000601f41f980310c9230ba53cc6790cee301c6008c0f17fa190426280310c961d82288c19b18f606742738511180e2dd45ed8c0106363e5418d800500fa2e5c01681c5178a40746068d2913273ea439a451189ce066c63d819d0a2214146288b8917da30ec18d8d7d0dbe169c35987350e93001403e8d29175200b463181c5203a2f4a288c19b18f6067414382470a221d241188bf08e93111c226840d09ce3d5c2d387350dba0de4250819d033619ec33a86770c86192c61f874903a2079c0f78583132629e45c08b851706295e26085ad0a31264e273819b13262e046e28b8293271284273876d1326096a3a4c6770c86192c2738f570b4e1cd436f86b30dba0de4250819d03362fc43a485ab03ea295c53c8317170129e60cd831b04b62fd41048d3a94af066c24b8b8104b601f44c9c209005205ca3a4c993060e1d224c9c6770c86192c4c98a79170a313418d825d0546295a53cc6771a920fdc53c4d498b1e29a24c9c3f7132534f65fd8bdd18321c8c6124cff99fe2de418c8c2899ff0c2c1928b7a99bf194c32f8c2499b7142c204864898cb19ec33c81530582139425e4c1189da13bc6004bf5986a30ac1878b80975b3eac1d38fb09517138490347bd872e155c79a478f898a0c346a445ed879e13342f6474d89de1472383c6611a7d1bae2778f7a8da7156479a457188fe3cd2201c29708de15c21dbc4071dbd) (q (ReplayFast.packedGroup 6 0xe4416182c1068a1d2429c80250ca213ec00a80230722187405384b90cfa129c30682c106ba20642f285551d150d76160835c89f7005401183910c3a029c160880906bb026c1ae8cec804b0e4416082c3068a1d2429c87030cfa129c012801d002a12e401188630e9e212427d914b06ba1cf4053809b0266179c3078cea8e9f3bf439e461d88da18723a4c3910e061d2430e846d0e7a3bf427d88488e9320148be88368e7b04cc3e2470387220b0416183450e061cf429c86bf09f61d241d188568e93105c1d1884c8e7b1c0c1c887230e4213ec39e839910311cf620f839910191c8e20b842510b11c86423841f109d1c0e1c882c105860d1c377861d0872047c81746ef8732201235fc805072e20da32ac6c50ebe42ac771435f8912473a1aec35f06ba443a1eac6c50ebe3b8c1ea8ede8ca30b04163846b0ca23fb41f4465185820b1c90e43ef85820b1c362875f1dc63b7c07185e107dd187616282c120360e1c2a985ed812e443a2aac3cf07a243ea28dc2c1186230cc2488eec89f70b1416082c708e20f9c89d83870bc2154c6a244df85860b0419583191ce9130e1d49080893f133c01b874f0bd912660288fac892f131c28d43e5877a44bc7ea431b87d23f641f542d18cb63f1a167c48307690b362378ac2851b142c395425f8c56102a12dc3f717e1095e613865f18a908d619a8f74838b1034321413580b63c3206ac539210102a633c86770a1a08f4320406995ca163c56f40418cf619e416191e88003062c0cc8000800b19e433b913680071b3409a40018006309c00080a9033a301c0028671088e08d40a9843f0cf61144146804118560b045d88c35063201046158c650a0a3134223823502a610fc33d8451051a0b045d88c350c5641c40cd81c50eae2ee403480d51f7907163ab8bb9179a00b469a81d11c91010611a819b059200c412b80411c761abc791825b189613240e28e5b203a2f3212dc67b0cea071c2c4901d06b20b345e6404183360b2412b82350cf6114421f86750082312c0e387210b1207bc2e48c43070e031c7c98bb884af0c1c7a28bf48083313c266823505020a1c0e290e10aa6313c1648451087e11340b9804500822f341f78ba3071a083c1ea8363142d07160188053038a2e8c1b18e39059d08d6029819b0cf219dc25084e309ca30ac0188257186a2fd427d82351eae08ac32483f30e05095e86f8f44846b00c46ba4005833a02a40008c27000619ec33c867702a600146328c2b057208d416184bd097e137c27181691896313c12b84090c7d095e60381510cea0a1c1248c5109f208cc71586510ba21b8453f893f0aaa127a11ac19d000200146328c07033630d45fa8235005719e433b863f0c820fcc1158166800b02a4000819d180e014c001867709ce12bc25082350a16141461a8c4d0056190c1158f570dbe1acc12b8ba30632001212bcc4d186a066c12b8bb90eae0c1c18a8bf50e66310a12bc04102a601a40468027021a2f8a015c3f306321c0c3ab802900562ee47d18ba2846b00040ce8c07184e0a1c1248c510466195c535417784ae29044fe82551521059e6e98d08815300040cd819d1701017e33d8679058625da000cc270006066c143823500be2dd45bc84ef098a02a45bd8167000201645b7814304922e2432a823302ee1d3428c83070e9236b45c2417783362e2426284ef0cf219d439b87351e46169c3a8817703a23f041f9861d0ba20c8c7b98b8705a22dc427186be82cf066c0548b7b09de19e433b8fb90e6a169c38b8f57171208ac66d40a99f720c340308dba80bf08d4261805f015200c4262876081530c6c27680a902ce125a054c31b00aa36ea02fc4c3046a309c001815300be2ff402980a91c56169c39a832f09de35dc0b3cdc50b561c8461640a9985219e433b8c2f04b610242858f45097e1924183822b02f5017e2618c2700061314193805f02ce02a479187370a3a1d346088143181d02a661384c300be0c9c262825f0d661cec3a680a884bf309c261805f04be02a20b3c327098a13ac28e87370e6a3c8c2d38e2b01531014606405f864e1314018867b0cf219d427183e509d6147439b87350e763c8c2d386b31c4e0b3c71583c906b218540b581670b12302402f807d172e013c0548bb287cb138c19384c50cf6114433c828d088e10fc0a98499058612f45d884e70a3a1cec35983e48d7f0f2410e861489330c9c262803118021d3439d86b30931130e32f8c2687cb303c12fc05314f1096e33d8451051a111c21f8c2f18520b0c5d84235984e197c613825b0d7e097c377831b0e4608d401583e50982130c62c873d1c750f96015876084bf1bbc1f2825e846b08d463286750982130c5d38c59038a0e0c81c4235984e096c35f86ef0e460c6c11a874c8e470c6c02a8c650e4600ac5cb81c51a76407460684c30e5a1cd43a08d47181e14146058e2f1ee22ecc602837722a91c8e3918761038e130c80e8c0c8ddf0c6c02a86ef178a197c0168f4b0e461cf635987210e7616ac24b46ef863601541778c650a26066c39e834d0eb60c6c01686ef17960e046f38bcf17a61304282903b17a11cf618d8c6500921cf401686ef038a0ddc6f380a917a62ebc282875717a11cf618d8d1284bf0c6c02a82ef18ca139c27280490a26066c33c867505da3eac3068615069a0ea4325820902ce) (ReplayFast.packedGroup 6 0x146c1d98675096a129c28d8583087e1dfa28dc3e50ff2146c33a84b5094e130c2c486db18b9146e2e58675096a129c2c18c5d0cea12d42538583087e1dfc28d46ef8cea1b6e42088050aba1e8235fc4b50cea129c2c4843f0d7e146c622401d803a12be0128832803b007415186db003a12bc377845f0fbe11f43a846ef895e007436d8778872720141c987f8895f1b6c377401d895e00744224779828e1de236dc4af0db612bc00e881106b61fb415781470f15035621280d51041146e28d88690f5a156c40e477f802a0b141608023014a0e322d0d007200912be25a84af0b422024012878f0efe05341d9847510011dfe1ad8841004a20cc22f88190f1e0e442c6829308ea41dc40083e30aa61dfc24787290d4e16cc41b4819804a0ecc3c7481186b621c23f6c7ed054621c23ddc4b5094e0b14160916d070e0e2423a85828ef3117c23e848f055e1c9c85287788f5309a47fd46bf858a0b041c883850d7d0f56404861d07aa105c41343d587aa20b23abc26b0f510076426881110320ac4246801d0046422405e91110f761d5a426c8190562173a424d0110f59211e8eb87268db741f436d483b85323c92408c819056212340a690871022041408191c2900304b4400482186b621b240cc1f90fc9205e362901090230074011848b21123eba406c48723851dfe23f877e90130d6c420478b86b61e2a400c67722591fd616182c706bd1f1614c85748f7714e482047a983fa450a3d2c47307d109c613890e48f331fd404f87988f470d6c428479f8b8602ba3acc399091d0d76302909e804b1e3c3ac8757068600943c78757074e00743cf835d1e1244921aec67506b91e7e33a80151a360d723c7c3e50ff21e3616182c101120d1a3b6c46f0eb7120c24a402587ca0094420475985820b0c23b875787ca1fe23a4c35b10011af630a86728cab1e3405987ba8a37146c40b855d0f51146e2ab85590f3d12e6240840c87cb1954094851b0e92195416182c109721d5c73d8323023e049474d8de31b1a067c0cb83d12416486c1f2820b1f1a08c421486bc8eaf0b0c160830b062e3a1408f8125032e37546c3904b24351d2616182c1244d146e20e842107e612e428d88630c3a0d6c43243e585860b0442483e510a91cf6237870d89021252381c1ef01791c0618c832f064a39da32ac2c105861c02328c48708a918b61858317192d18762fe861c82cb00dc0b2461d85820b1c8d9451ba3e2215420c884887ab121c1ea44df864632821aec2c5058e137a1adc35b06ba12e625c82c30c3a146c1858c3c8c3b12e4161830b187d146e16182c505820b1c35a84df8926124422a44b985860b0428d83910d690dee37b8f9a86bb0b04161835d09720d6c26f831d06f60ca40d28e7689bf0dec16182c11cea0c8c0d28e8e89730d6c1bd82c106220c2c18b81a51cf90dee1bd82c305820fbc649831119290fbe18e830b193d0dee19284de86bb0d741bd884909720fbc40844b986f612d425784a7097218743468ff10f4a07d442f461d8ece1556354907a879709848f0437b87220d741bd83cb0e4e1b1483f80970ebe2db42a98ee301c60b0476f85e122ce42743d181f50c5a0d6a1e5c35b08d2123c214841d08f211f41f7884f108e0f54429437b86b60c1c1d74365879641ea1aec35b084620ca1adc365106600961ad8555002a008c3fc835d014e0dec01288090c3a026c1d68cf68c3b45f442643ef85820b1c79d8fed0e190f5616182c7209d0dee1b2865110650d96012846906f60fbc1b2835b05821c9c362875f07aa3b8c83f8edf16da038c04b85e10aa6459c41343ef86b60fbc39386c50ebe41fc1b18b6c87df0094234837b891e11e423f847b05860b1c30e4365804a11a41bd83ef091e11e41b2437b86b60b0439383d50e050d9616182c7091e11ec23e880d209e20821adc365004a146c23482c106b60dec32a87270e9220ca1e5c09b1f950dee39e83cb06b60d94012851b08d22124404837b0ea3123c3a7d0a50e4d1cf61e5835b06ca009428d87f908d20b1c39e8edf0ece1aa43788ee301c6457c424874986f6123a39ec3cb0bc2209c386c47119c113ee16182c10a7e11de044834a87970d6c1b2802508d211dc1bd848f0e4e1b143af8ee307a63b7a1adc02508d20b14160843908f211dc24787250e4e1b143af8ee320fe3b7c5b680970aa60e3427d83cb0e360d6c40244fb858a0b0423c802508d210e423b848f0e4e1d7c5b685530d8a41fc04b838d0caa026c4044477804a146c419437b85860b1c23d847d105a413c4224365804a146c23482c5058220cc1bd84fb20fe1b2436286cd0e1a1c9c3b4848f16da10d42a9836507de44ec23b883a89f7025c1bd80250ff219f425382c509720b0404d883b100a1a8430684fb104d1c0e32a88088c3b1dfc8e7882c87df123c23c83ef103111de7e6882687df0b0c163848f083e11fc40691cf0ef10dee012851b106611a416282c1186230cc1bd8eed08f2123c39386c50ebe0fbc83f8b6d012e154c1c684771f9a41ec404437b86f620ea23bc0150582008c0538819013633b21bdc2c1004a146c419867d002a008c1bd8471014e33b404d880486f70b042128439094e12e4011860d08ee1c84745837b205e197408f81211c86056a28dc61d0926146a30ec2c11d0113ee2f28e7e86bb0e9c30e40258ff2))) (q (q (ReplayFast.packedGroup 6 0x42ca1c9c01523150de600a90e286b7005486b42f1802a2d1a168c01521610b3e00a8e30858f00542b242c3802a165215dc01520e1097600a906082270054089425b802a3cfa12bc0152031093e00a9022848300542b1423f802a182211ec0151fad088600a8d1483a7005434e41c5802a0f7a0cac0150979009e00a8026831f0aec912417b9eba12ac1ab416780ce35b208dc03f1a8102a601e82e6800b111c33b844d000a0712034c679087e19d4226860f0b1613841f4405195ee285477e8aea8083235c4508efd119d00ae0e980590dd5009603489a8804713fc31f4007800e31540d18022800f010461f800117ee131c18b800718d20fd432982f0800f010461f8317004619dc02880a9182600ac25080070c8608ac11f825b02cd001e0208c3f004a318418b800117ee13b40118447089a0fcc2068d090246001c0178b8c80a30c5c276800117ee131c32586630a3a319c39b87351ed21d047e28e0717aa04745f84025808230fc18b84ed004619e42238677089a0094609850900a2347c11e81950cc619245c68c6707e6410c6db872c80a3005433c867b008230fc0128c131a0a14240aa83170a26008c12884470cea1134634840b07ea194c5788aef0cd2180c2f0913509c228445738c33079a0f443b14025862e00045fb84c700c20094634903f1b6e13da012c06100022fdc18b84ed098e1414015864b0e9a05ec39a822b0e820092003c00117ee19ec33a87050e123da439d8007092e06e42d585ad0b063172020c04118d2111c143844d00a230cc08d8bf1081e0fe41818c13049e08dc5288323064a31546cf8b8c823701440208c6902363e7c62a411b9866008c27586531ee604745ea405180820144287850118aa046c0c7832f023e2e320c7c04100a2143c280811b1826095c1208b8c823731a462a86531826111c143844d17e2103c12783f9046e29dc6ae82210cd101460208c6900022fdc223844d00a23154263811b207e1cd42d3818f17e2103c6d283031825063e02080510236008c1208b8d04ae063c609425780022fdc6348c55098e40fc017873b0d6638ea120c1230045046e0208c6900a2315432984eb00460cbc1948b8d1892019c7bf903d0452318462e8bbf14ae065439a8c130b4e074c02c817880a319ec33c84d71a223d72020c02304a2010462a842f04ce046a020c50b00823e145c640419e8a2fc4011800117ee00bc028832f00fa1ab42d380410c9602a40028c1304562592020cf4517e200045fb802f065e014403e86b30e76131c3a68db51825008e0008bf700823154120825700462e3412e8db51f6a30fa12ec0410002008c0d442219f062f52020c24104ae309c0008bf700462e34140828704ba31a41618c67044219b410685d114261f1c3a9849f0632304c6198c3f09ae0102161c01504ba31a40118b8d00022fdc017867b0cf2135416184bd00be140c61f903718250b0e12e8c6900462e34613824104ae00045fb8155182608cc3a987c904160c945ea8f831865097600a8241184e00045fb867b0cf20a0414384ff023614d4330822d097a319c110820d0f7d095e613864b04ae046c32b8c6884830b1c12b8023171a0b1c62a824102aa0b0c61f804100022fdc613802f04560b4463384e118660c9c1818677050e042c5f8824b093218bc3588af506f20a8c12e42c7848205541618c3f0082309c0008bf700462e3401784d509ae319c6198f9b0daa1bfc20242c384820b0c0c98c5485870bbc120800117ee008c5c68679088e19dc143844d0586092c7da864b1a3d0b0e0008bf700462e34120824519be3ed2120c22b00022fdc0118b8d050e304c12482471e8a30fc6f586df0d66404a08dc6790cee448a012c5050cf219dc77d864907e60bd418b822d18a9008e613800117ee008c08d81911826069462a84ef00fe197c18b8323187e30cc7bf903d18c231740128a568237090408d81a518a9046e08d8c268583128431f4023984e008c0d28c55023609060c88c12823700045fb84c709de197c28e80258e6e1cd47b485a70dfa35f45ea811b17e1008e62481a50652315200ec28304fa087a00ac025003a00540a6401d895e008c00e812d04820d6c16082c30cea11cc776848905462172161c7f510b50b0620f8241004600741ad82a310e2187443740238482052401187f5054620cc42e841710a5008e16182c70916473c0a4883307aa008a00ec01d015d09d631787a884831f9400ac1f30029035623e8758815b14e433840238e461c8200ac0ad029607e427d81ed015a0e440a58833002a051c1c9401587ca0a4c0fc8023096a07b40ab8275015a0e44160814b10660074253801509e21a4c06a8439089211e4167883704824744792808902e6154c0d485130b6e1d2c37882c487cb02b41c8814b1066051c1f244fb89f60ed21c9c45f07250f963c5847f08be0d6c806884887270e4c3d886551da50e4e23e848f0e4e1b1480882ad0f210b1622f848e81ab0074278880d0d2502b605687bb029620cc056916d058a0e4c350920101aa1e8a1c9c0ad0f760f941c944c3861e3a5a1c9c0ad24021d22056c14b10661e341c9878d07ca005401180ad0f3233da160c4b5094e19d4160858918ba1bbc160c14b1066146c35f83e5087e0b1416083850ff2171c26146bf887e19d425a84a70b06406c35f451b8296) (ReplayFast.packedGroup 6 0x4c86044978026125a223c013088d0436009810c887f004c21f4405802610121f2c01307c90f7e00983de8e6f004c39b43cd80260f321c9c01307250de6009837885e3004c17842d180260b423a4c0130e910b3e00982ce858f004c16342c380260b0a15dc01305751d8e00990488227004c089425b8026096a12bc01304ad093e009824e8483004c120423f802608fa11ec01304791cae009872a83a7004c0e9419580260652013c013004d168602e8e02897703cc25bc78d0896457a073c3d30066039a258c4811e6d12a614b8612837f1124278409f813e06fa0acd0050b423aac1938cac803712048474013803607bc0ac8013107905f623f900e82b31f5c0ac817d095212c40be886b055e1e12258c1590962051c3f544b18fae05f40ac84a98036079c0f687970fde0ad623e86d282fb05640be878f056a1f820bec159106a1f5c00d81e703da1e5c3b9847f0da505663eb82b1091a006c0098159029a12a40be829d0f2a1e2c2db44a983ce006a05cc46b075a125200dc7b7097612a425b84b101721d8c15a801b177a2efc77c47638ec61ede3db81470fc11ede14f87b68da70e8c36947c7a0f640444ae47c3a0f62c5a1eac29307a91b4623a868e805f133c0179013041a1b42073c0d301cd1eee311820504951ee624a81271b7d1ece23985fd12f215b42b0868b0cd209ec2918d1903291ebe29a9186845b19b411686728f371354269868688270c9420941238822048c1a54793890e1e4a378c61104d618a42c98597088e19b225ec6f10bfa12f2390c78f0e411e36238878c8c5b0c643164793821645fa386c46b0e19158e0ac85628b7316e45a2473588e61cd2087c489021d1dee2358fce826b0c4c09a470788ea47ea257c4d50e0d0dc61b884ae8ef315ac856476f86723e023a4c675222910fe33a843e8e6f14348654721825a44aa384c2731f311c16135909084bb12ec12e4703890e182434a46fd890e071614981c4836f08140db4699840603f412344418cea23a215bc09b221d008623e900c80371edc059877a80271d2433a801305323be40f990528027004c01080a50e92006c4174153824e0fa200dc153056e110423a84a90976006c1c883a3073e20d43fb89050ae60a5c34383890f86178416a861310461ecc34c87cc8037054c37e82b70036008415187af015e1c0c70a8f6a8e07040c14e87948dfb0adc8f280b10d4a403c23d882882a7054c3f0458588fa403a15bc1530ec5055622c848e82a707b43bc867505263be422084750d161f5c15b84a902aa004c2c28125023e069404487c70e12054c37e864b235e0bac22983910e061cdc39087930e0a479239bcbf9178e306c7c48c148e0702643ca46fd8f8e466c224844f095212ec3098f3b18061bf48df80c5188d054e8cd815317322e3c39b87048b0b1de48cd9124888319d425b84a90faa1c0c14987791df211047fb85850b9207c48cd8b6a8e07006c01087630ede122c3cd8121028a1c0c3b1876f09161e6c0908145127a13c23cdc7490ec61dbc3cd848b0fae1f5425881550036054c7b687c90f72034406680b10d4a1eec0fd81d107663cdc66e91f71a6a33ba3ddc5c109e11ee63dd8399073e14f43f8476f8fae05643dc817d03de1dbc3ed82a3103d1dbe3b787970fde1fac808847d0fb31b1439390948f731ee43f047d78e9204423eac0770e921e6c3e480d10faa203c1cf80890fe11f561cc839501121ff23e4c79b0e921adc36287c9101e117c09c47c9a14a1ada3e3c15902a63c5a3dfc48309e2170c3b647b985460a7c3dc4779825a19d43bc47bb87320e8c40943f184d60fc23d9c15502b209ac84147b19fea12523d6c5c9039d1e6e04c809b0f351eae15881fa8edf0a8c3b747a38906423a3d0c4831fe51e6622e867e8f1f04b43c7479188ea3e9a3c7c6771df11e361d490ba8f171f5c2ac87d48eff0c7c785477985263be23b7c29d0fb1094e12982b28ec71dec15087e08ea711ac24a474d874e12523a4c1490ef60a843a4474b88de423c1d585731fcd1d260a587e08a3f348c28f473b8112446a39bcb9104162e521f8c10b07e11cd62fe8ed88e47121c8ca472182aa054c390820b17ae08c45f94721978608c45e0470982aa056412347058ede02cc3d946fd81321eaa378c6250c3e095c4bc46ef8ac213c421c84451e4a09f42a8443d887a1542375c2d10d251b7e31b8f788d33094c788459b8b361a6236dc60b1e011afe2808f488d670e8c4b346b1874623aa1f7c70107de1a763168c928cc7005c00680a68cab0d7430d89e28c8b06cc8fe461d89aa3ca2087c3c5021e103a304c6370c6206522edc3910ed916de04c90f720210a96362875f05491656362875f1dc63bac33f4589890611bc0e2c695038a13c22b2c02f00a641547ab456389fe176c0ca4081810e020401345478d1610e422086951df20b3a28ec313074a2f94786451b898a014c53c8d330e99142677790088a070a648d291b91e4a15a40ca41c58a0a3c942a381c489f718a47df44f78a8e141c0ca44c78e620f6430a44bda0ca25e413d823b0d26165c12b44b58c8a474431f44af8a92023c1ab4015802a29f2253c01523a5127e00a91da8933005486c4497802a3c1a223c0152269043600a810c887f005487e4405802a3dda1f2c015234d0f7e00a91a887ab00544e143cd802a)) (q (ReplayFast.packedGroup 6 0x2a3e7c2b91db51f2e1d6875a8f830a8414f88948f6b275c8be89b68f3b23fc8be88dc8f133b4483f4787868a142c85e478385462caa3c0c2a316ad1df6393872f22ea47e23b8c39915f51d6684e907b12ad1d1604b91928e4b2c947748962896b431c25a471da1d22d748cb82068e370e442f646c387460e64587469b891e11f45954617853a22e2308c895055a240a234c47f05561b4c48e44658556277221bc8ff0746117421b887f08f21564278858d0e8910de43f86d311fd101e00883c6876f43b43934361908e425215fc2d920290ae640f82b9083e20ac30b8361057e1fd420387e3053a1f3a15fc81f0ee20ae615c8838857b142c30842b9876e210c7fe82b9080e207c15e82bf053a1f9a15fc81f0fa2105c3e942bda2120d8215cc2b9057a20fc1b08407221200543e5829d0fb90af640f82bd08f6208215ec81f08be0afc15e871b103e117c39287588573119421b82b90d3510de40f8437103e117c15f82bd0e3611a436187250eba038c83f848f1dbe1a0404b83910bc2154c7f1469b86c2207c22f82bf057a202c23d871b08d21074392875d01c61fcc2478edf0bc20fb416d82f107462052232c14506c110de23d882a86c30d843be440786c2051c3be42b9903e117c1cc82b886c3207c23f845f057e0af41b0869b086e1c7436687671dbe101c412436188ca0af415f881f08be11fc38e87670f020d842f08edf107d1e0640f847f08be0af415f84370d9a038c09b436186c20af415f881f08be11fc38e87670aa62db434dc465107d0d8640f845f08fe0af415f84370d9a04e404b91e70d361c9c24783910e3a1d9c23286cb0ff6207c22f847f057a0afc21b86cd02721a6c393848f08ca0d8440d82a10fba0aac3da81e9213a1e723bbc48704fe13c481487028eeb121c1de84730cea1a1c792860704fe1c0c81384f088cb207c23f845f0d361c9c232848e8dfb1384172446588ca04f440f87ed029a185c37e84750732200a30bc3b7108511962328827103d119630b84651071185e09e91af0fda0532232c81f083e20aa1dbc2af0f02119423983b7108a207c22f82bf057a185c36690210e4e1e0c0a38787085204dc3ba80e321e203543bb4783876e21143c181470f0d1e0e422881f083e051c3c14465908a0abc0a38781076e207c23e845f057e0af48108727091e1c743b386170d9a1e1c3c4842908d241fc76f84650eea038c2f090990eed1e061db881f10721dc62128824876f2134422881f028e0edc1578780876f21141db81470f82213440f82af0fd20aa43b847c1908a213413b881f057e0af430b86cd20421c9c33686710bfe14a400987c0876f0af415f881f08be11f438e8767076e1fee5b6883e876f207c23e845f057e0af438e8767076e178476f88490aa62134422881f057e0af481087270c2e1b341498e2d07c61f0606a87c12306201a1dbc553108a4824426884504ee207c22f82bf057a11f438e87670c2e1b34428884b240a08b43fd83b70ffd214640f847d08be0afc15e90210e4e213e1d1848e90970af415f881f08be11f438e87670c2e1b3442583b710cd2136422881f08fa117c15f82bd20421c9c24783910e3a1d9c30b86cd235e04dc09c80e3012e212476f868108ca17842a991e7055e1b2c0a387769093212415787889093051c422c2a30fc5210623981d30d0d185e40f845f057e0af423e84368c233cdc0a1806d1ed5164e3148fef0886081430b86110b2e164c12b89e1032908161029046907b44a471685ff04e6095c315866c906f19d471682970bfe15b42b08546906b09cc302913e90671e142b68561106318ac310819488d30afc15e8468905f11cc345868704f615e42b382d10dd634641e6482d8a923c9212ac2551c251bbe2c986ee8d1f15ec3474723877a122c207459b8c76166a0a2c1050e45044e2448113028920a60d781ad1b5d1e063c084230ee9209e41584171049208e7b587eb00da024c1bc80bc90433ff441547e98f06105c3c047e78fd2105c3f3481f8fda20c236fc5970dbd0d9631d9096838b11cc0e242b985720af41b2481d846e357240cc351032911a677184691ae5204e8f58f66902312046d9480f84b6009c17083e8858717bc161480d85fa3d9c250800d05d12026174877a900b142c114480185ce0b940068f468ffb0b948ea84e10d0d1dc631787708ff33bcc12c8ee08fef0b7480f47f5822a18ec7a847f18d8a42a23efc1fd21b91a860fe826113d917b616a87df0bc2434c90c85530bda1a823f6c7ed02921df23f6c2a10fd91d36236874c8fdf0d4c12d47ed82961f8a3f5c4891fa91f9614b85ff20f1059e28581668acb08dc2b247e186f205123a7c74f01a91a6e15e82bf0d351f7e23890fb1dbe038c3b3912119a91f6e2b381948faf28ac51b8b430bd62d7a3eac5c51e091f361ba91d48f9311f423f88fa8f6f123c23e847f121e109447d40d588b603523d9c3f907ea37023cbc12108211e561d1900e8f1737041fa8dc6842308443c5478f8ba2193c723478b9dce058a1eac4db0a920652009c01307a91e1600987b2897b004c25e41c58026071237ec0130df91c0e00987028de3004c37846eb80261baa040c013010113de00984f68c13004c30445038026140a2c4c0130b110a36009828c802b004c00a44a78026129a02fc01300bd127e009849e8ee7) (ReplayFast.packedGroup 6 0x1c9c362918320fa2be2423cffd1642460c36286f304a629bc31781151dba1ffc17b850290870a8c42183bd20560514422c29d14dd210e7fe8b3d1dfa2c8241fcffd10570a8c514459b890e166a413c8ed08522332402c8c52306227a012c48d004a05323c1c0b3133d18de7a8862b0f05184e2128ae08b4718ec843402583ea0092028cf5d003204aa012c025077a184a012c025238a009402885a30c2708b435245a3853210ec1e1868b0c263c92116c1050912356c402840c821f05dc1594051891a043c41f8050821f0ed408284890d4a1a7c34a8637015e210c244840d087607742d18e231292043c25182eb1d91043e4a4898d05ce1ad2012c025077a04146ad87eb0c5608a43524025891a0ed40518025045a3ff40878a870846209c15689a0845b117c4248851108a11f4247872708461b143af884b1572211c2a98f34804b00947fe810f045918560d58440821f0414244812d03561a94220810f109a2cfc681840c821f36d41f88229095a18ac0878206845b214c4154025804a028e1cf83a315bd009624683b510a2041442a84890c2a10448d5840d0c5615f421d844b078a0e141c580a30fc236ac012822d0252389230ac1050c2a006403382790255215624683b50912214408288550d4a02dc30a840d078a1f8442b80518546014242bce25007a1ad230acf5d0dae12b4250862b0c2a19a242ac7f3004a214e21182a3104d214631386a5216a36b4426c13f082120ae151882a90971d3c54c484794062ae483f9189108d212654489fd1dfa2a4a422cabb108a2832423ce19012e478a422cefd15a1210e0578dad0d4920fe8e2842908460a8c5a7468f853217ec34748398e9e232a415ca95053e26c2413cabb053e274a410ca1501ca2baa110c6271041028611080a1004d209609086709043104485a8dad1ed5207e2a691989037109447246258c4a23da40ac1a91f620d2a405c80b14122b342f58ab69017353450585e51405201e1d183991539200e59f8db507e11f7e13187de8fff10ec7b247fb8aa2065210ac283042915f62be856b0329088611080268fe70e8c1cc8afe804b16940128eae8fdf0254805835510611fb6156898a8fd30e7c57247e78a5214cc0ca47e387322c123e0c3c3081d15ee7a8857b0a851efe6568d67018633da3c6d0290ef11e0e1de844710620b7c908422184423d323c0c39f07322b4a06ac47d01aa123c1d18afe8af715ec2b488308eb310944df40ff821203fa3a3caad084a2a92309c57b0c251c96101844089670d5c25984ab0c811c3e1cc8a968dcf0e6458046c3877a11c47ee46258bd6179445640ff81fe009a2edc5db03ee02722edc09d03d2185c246843720fa077c1d985da8c2f051c04e45db8ee202fc6b3440787460e7c57641df83be1b0c5a9409d8c4a027430b8aa6813b10dc04e87bf080e2c922d9c2591c25101e55386250c2e189455385b3013a10dc241907d080e07ec37384f10b3e176c35d858d0b3a1c3c42087470de91b9e55386250b6610dc04e907d080e162414b86e70e1f0acc15088a904b22402203c4fb080d1b9e37986c512c6423458c46e3857619b22d9cb25154e02743e08afb086e0274241839b0b1213c414c858d20f61b2435385b312c51a6e14c90648c4b052404e4585a3720b3a04ec14d154e0a8c04e40cda1d61e3425b91eb0fdd0276553809d165642243ac409d9646027406687811579033604e843707462a9c06687250b0a2caa066d07d0546117c1d18b1120f61b14393869a813b2c943c18437154e189415088e708be02743718b27085210944b18adb163214248628259143d027622f83a30f6a04e436486b9019a02c414e8f6b020624ec04e8a5c8dc702bc843817506cd18960f387828b3346e428191a5079a189434943678c3e0f3204ec3a308b602742ad86e3212a10d41b3870f0dce1662371c7270dc616621e3c5d901ba0f1a3eec57b0ad20652109c5e101c6084a324c50d0c9116ce2ad85b2886f2ca41adc35b029610da3e9c553222d1e7617083ec886f0d6c21b879d154e1f060a486168f3b1e845928ee903ce258a3c1c759154d10de1ad8aa702921f021adc35b056210da1adc14d154e0d6c3c14725854625d21adc79d03de1c9433b879d154e414c14e87d3210e02bc282859d02ba29dc6b887f906b627ca3e9ca650f53040c31487a88f3b10dc3acc29f138110de21b8aa703e207a439246119dbe025c07191a088d311742478f1f0d1910de3ac8437154e11a40a3861116aa04cc51985e703ee29ec4b9461183ee184444a89d9123a11fc21289cd14f6414480785e10aa610a41c890d3135911a623489d5028e0aac47e4469828e11a2308c2ab11cd11a60fb878908d2247453d900f0bc20e7c90289ac88d318441cf84688f1311fc47346118556234443f90f9240911a680782ab10fd11961cf900e886f2a9c0a3843708ca0abc3084437822207cc21b846903870aac4eb41c18382070c147475782061d5a3acc79d0eb22a9a3b8cde911cd1d660a381f70ee22c344b9875921ea42ba3b8c7b511ce37a43b887888f6b026c04c89568f3b1e7455e89d7028e0aac47f479d8fa6051c3ce446588ca240a3cec7b505561e720efc3a303bd1f4e8be8a9a8fa3026c3c4466b8a7619aa30bc2a30542240a203c2a10c2d002e00586ce8573101c175400b8572))))) (q (q (q (ReplayFast.packedGroup 6 0x54a3f5c6431c02142c3f547d588ea15cc34385ef02ea1bbc16791310329080e13d824681c3080c07580e08e071bbc84380af0a0a2102375c703105e159c2bc85f5079a1baa381d0a3105e2104303859f0dd51b8e1c4838b05c20d4c01344978b3a167c24b423b8bde08ea012c57900491b7e013825b0fa909d637782750e051a3636f868c8d2b17fc13586e281d303a407780268b3309e478745858b3210e427886950b3a161213ac3bd04e90bee89482fa8e4b0a5c2c4471388d60faa34ec2571e49119e23381388cd706ac39244cf8e021a72108c4cf0421098e13190e68a8f40c44a144418bfe38b4131856d0ac20aec335400380061c4a0d6c2950cee17fc71691b90ad2151a086c1fd025a11040d6829521d20432431c28304fa088a38cc86313b5043613185ff02e245bc15d810d0e31218e4e691af13b11e164bc87850ada158415d485f88f62caa3bac29d054222d213ac473205a1dd208ac11504e921764778d4f10f50e5e1cb88ea90b718bc13280ac886b116c21a47f788fa23c23fac7f508151f5623987f68f3b03c43ce462389a61f52127c2a1049d176e01085da840b188c102461d8cc21872263c4e1098d1dfe262877e8a2313bc28847a7853e0a8c150889c8d1b1bbc14b868d047e10ec344856d04ae18243d34765a062251a346c297047e1a2a234c9bd1a9e249a21ac4690d1a157421a8764906720cc4bc451b955e2a5c6a78946890f44a43018194836b0d540da4327864e146a0f1c487162618ec0f1485981fe01b420648578a02102a42ac03d05d9159627c8564905720ac20840d581aa271a429c119023e012c07f41e383c60932428c5e911f1194633b86508f4b0ef43d2484d85ee13fc208484988723742422c3c306fd210e2528f02907f18f4126482b8786190240dc635032906de1e181b68feb062420647ed9b6a3f241264747887610e43ff8fc9081906de31a81b6822723c405989ca803f007c008919702251ba6374867283730a3c0dc91b5081d1ba61a286e90699085633882150ce51ba601e91ec8d7b3e7c2054669887211141c6457b89423672010c1f30041048e17b81230ce1130e72086bc842b138c4184213906219c20dcc44d220e0a3a0b7c3a3073226e206ac0b311d90086246814d00420dcc10a80d50e8d05960ac8cad1d02150428084c281ab15ec0f580d506b215ec10a8021041206e4246814d1d2209cc3c686a502de03bc8778087007a0ed43c18e811b1e38641e8816481ab15ec7fe82150042123422f8807029a084c35c872901aa2ac22bdc48d029a008410a8ffd0fbe1ba217dc5ff22a615ec21d84390c56097c33482f705f61b5a3c6c489020a1f823c1c39f150d1d261568ab08dd31fb455846db88e61b6a363c3a3155518c63c188c28c4f10ec85045a381e645822bdc7dd1c5915d628584ff0699127e3048f7886e70ef41b94215891a053410a83bd00420dce0828d5b0fd615bc0448fc8842b123410a814c849f0a8c14e88be844f0a8c14f89ca842b07d41138373049e0852113c2150042089c3ef849e8aab0a8c59b449f85462112113c6a503ba436a10ac215044e0dce292842505462cea19ac29d053e263a113c021042a1a8419a421580421f7c10a91f484431404208421580421a9431390b50cee04b414a81050442104488c8507017a0dcc711808d042a089c10b8d2a866b0a7414f8991084a2662127c6a503ba02ba109ce9104e604143528379016203bc8a4812a804b11d424f4021804a008419a8213118611fc22f85550d8a1c9c247870f0746211c555824f155d155683d8137152e111e0719160842704b4010802504260cd42238aad0aaa2abc33a83bd09121d222aacef3108e1d9c2aa8a96888f15ec5578847152e1d3c7fe8ab0866b084c0108aa51dfa2abc3a38ffd15621d3c83e8a9684272804010c025088e00841d1839904260a8447588db11da22943fc88ef049e206a109c025088e008419a85a30c6209643fc85750d8e1b1437486f304a60a8c3c69157042645823c6c39914b21fd43f1457587323b2c07191610fe62c0c14c84730ae918c61d186e71666093c4238b388b470e8c2d18259053e384c4df81eb1635168e1d18b3303d60d7e14f89c6866b0a744f885a310550086246814d091204b42238025107e0cd401083bd0f1a00841af82a3167a3bcc42387670aaa2c121afcb3916761d3c4238b008043008415184251641008622f8b1d167600848c14335891204b401286770d4a210c14c8849077a11cc22a8093020a0d7c6ad850b05f241f431880bd04b61f740d5901f05ba0cd4053812b0332073a424c4470d3e212414e842514c5210e41f8447004a210c3fa8849109a0a74536484d9de6211c3b3829d0aaa2962424c29d14d5210e421869f10922c7c12a8a6c90933bf414e8a6290872c7477e8b38907f20ac223883f144a109450e483f8fea20b614e89f08f1b19d43a4c29908e611541af8d5b0a1620b43a44447804a210c1cc84470542229446d907d11de3bf442388e4888f111c7fe82a320fa1f8a223c83f0f1a051415183a307221f8c2238b368f1b1e3477e8ffd05462cf23c6cffd0a4b0a8c59044478aee122409683bd21a60b54238878d0a4a111a421c48d10860532423d1571fda4582421c83f004a210c423857b853204142bd484788be211c23e874f091e) (q (ReplayFast.packedGroup 6 0x25bc14b86d10bee43fc842835d01da1f841c18397080917de0a3803b013a105c23d8aa5201e0a8c4b8403b84e612240828e910fc203bc01d8224804b07bc012452d891204143528e910fc203bc04290ee846741ec52d421796820a8c55941818b921a22012c1470e02027413780250283190c24687f307663acc1198f3307ea3a5a012c29708ea1a2c2fb802507c6159c0ca818104de1aec33a812d091a050411980a3011214b476b81a9043a085c316c28f0362101409542338c863acc7258e67046618b20a0c5f7004a159c0ca818108ea09bc33a83b506d6022429681410352087409547599bde0fe475947018912041474887e101de09bc5ad462d883e29aa26fc47b0f11009625084a30049133e26787010c5a137a3a4c47d10bd03b607683788b07160c8c947198c060f3405746c39bde0fdc74b46b188763f82348c6490ce11a360b683cc8a5b14b429b8194828304b40a046198e4e1b1422f900920fe2504154897e844704b470f823f0445168e0c08ed688b720ac206429580e20a521cbc1b11e990a461d18b36815b176c14880ad0eb2043421b920101560bee3da80bf0ee23322148c10d03be1d6405682ab052223fc21b85db10fe47042db913311b902b60568397021a077c155802110ba1aec41e868d0042116c39386c520620bea22dc45b07321eda1cbc1df055602b4086802106b202ac24683970766026c67b44bb884a2ce2056c0ad07cb0aac0ef40ad8eb20434056426d9f2e0652056c5a311b612ec361845f0c7209b447788e5015a108c46640ad9ffa1fdc9028539075202b42f0861907ca19fc2e6875d0b1a1dac34888f0897700847fe84bb10f50d861b088f08b47236c476842511ca168c41346958b2a1c9a2a3cee911dd12ee3fb86b1201d0d862c788ea86b725a42128960866b3cc43fa42fb9106109443e42b58a8e2a12131c42511d9077e4c181ad897604343ac81df035a07dc13182af05f5098e17d82b508fa11741488749091e1c9c154826311150bee15a889d13d211fc22e83a3091e0cd4153899c856b06b415a82af113638b48dc85690d2a0aa444542b5835a27ac8d782fb13a6105c4ee41ad83f20d6c15a867d08fe0abc0d642b586b621cc44e82b5112d0d6e1ad89c90c9617fc8d7883d240a0d8438c841d13550d8620b842313590d6e1ad847f10d611fc31c816f201e24621adc89b10e622742ff91af0c7211f4449888f084622349028361112d077e3ac81f30eb212ec0868ffd03be0d6c44887ab106a105c4df47ab84e60a9c3d58629223e064c33847ab922a3ba44cb41df8f5611fc41b81df054e1f94435c9250f2a279a3f2d1af0fca264241bc8371391077e3d5847f1ffa105c24689db123a18e40ef900e8f573ff444d8873112a18e441b847b02de403a36dc4170bb51b4e077812a8977271c365875903f2043436d8759112211fc136829108ba1eac25d89210746123c3938fd303fa0a9c48a44bb8cfa353c21484bb0da626e42d189ae8f571eac212891a8f57109436989ce8db7272436d87ab13b2105c35d89d08f57107c21286bb13991d6608685ce8db71b6c3ac89c6866b0cd439347498746225a0d6c92713d21b4c4f5410d835a04340a3899e8e3b12b48bb41ad835a04342eec1471401081e2ee8206835f19dc09690b7035e1c7228dc3a314450a5615e8d97216906b60a3886f021a1d24435851b013a107c14a81ad15590a5628d809d08f60a54363845f091e227c3934295852a1eaa44fc273220a2aba438c417154921be0a38749021a21ac28d809d08f62aac3ca894690d704343a4851b013a21bc3f8c41f1559146e01081470a361a94058845f1556251c1d18ed28a373ff40a386a5020a3a44010848b0cee04b434689490fe2208c6a9851a8fe32ab4552894722f22aba3efc45d07463cd424785530e4e1fc488b47d3a0fe2db404b87d28f5704b4057908720ae14140d784b483ff07fc20f841d15211d260a3810d0e9103b609f80ec88a311448664365875217b219ac29104c5073e04a8404821b0a7c4c1829f021a1eac0e785db083e271a0e7c227039e24643ef82b108be1424807833504a211ec1b247df874627123d5c29f021a271c11383350d4212ea3abd01112451b2e20f85da8977107c21b4469883e09c620b8b1c839f02bc14b86ef0b2e08fc435868882e311f44b6410d839e05c414f810d05460a744c491091301043608681ad23e9073e0b8829f039e260a125c47b201d073e11385ff052e09cc05791511e3638b20b8c46902e209c42ed847b07460a7c4c3845d05463cd42478989053a154c39389810d8a09ac31481030496093413d82830272025c0c581ce84e311a40b8829f130e3ba44894171897605c422e85db08f60e8c24787270d8a1d7c765879901c617841384171897605c414f829d133512ee2d587aa88d30a7c4c1846902e247d4437829d132d05c614a8273025a07f484d817121d20aea234c46905460a744f48757132d11a613986cb13921f7c21b82a308d2249c828841d082e154c4d884bb13a51f7e3ef91f490df09cc365d10305e10d961b2809c8c7311d48a946338c7218cc12086ca901f11c4407481984d604aa365c3890d960b7c40c41178022003408b486d85360a3a435c5bd015d21a66538317193d219e02382e890cb433c8f648419b623862417c1272322) (ReplayFast.packedGroup 6 0x8760de80cd0fc506f60a3824b019a11ec11181ad88be1d444af40cd828e033410e81ad129a0a7c0f78926819b051c0d6807504960e441cf81bd0546107c1198a91019a17b42b98acc84670e4403a9203155e17b43c141bd804a06b41258233073e0e4403a841f037a480c2b980cd15e906f603a81bd15a217b454a41bda0221b24372809908be01d428481bd0b6e082c106855321f6033457b42339452089e1518a00840325142ab894a835b06b43f9847b028e117c807848f0e4e1b14100822385461d3c4a24201a0f62c120d6c147035a0804113847b0f2a08761518946840311ec148900f083e25f20d6c47b035a051c100807502060384246826b0436088c10e82270f2a0ab41518916843b1f84221821d044f0a8c555421d88be11c41d18795091e1c9c36285950546252c2fe821d026d088e148900f12d908760718f2e843711c4007800d01e20b84407812b089600e404383b5070d085e2858f48840329a43ca8936835b051c23d81ad04020aa4148420188be403c247872f0d56094c4a341ad855206b20f1c0890a7e06a4798834a83bb096c8af41d79bda0fdc74a418587322be203ac1d7030a01d40eb829f137d01d60eb818503ae01d401281dd1ffa258422f8509143a096458e41dd8c2e11ec23481d700ea1ea484481dd053a24e20eec795053a29c20ebc07503ae051c0ee84251ffa2ab20eec1d700ea07747fe842506bd07760eb810500ea1a947fe81dd06b6460c36286f304a6116428485b304a2078c53541dd804a07742cd882c83bb02c4012851b23ca0456012892c80eb045403a8185828e2a9208ac52500eb116408a818508fa07748c18efd0d8a1c9c20b8425091e01d40a382ad133d01d61c88617028e1a9438787830d8e2abc55685730a7201d20eec0250bb9075e0a38417013906160a38ab0822b089c0c282a3056206b420b809d0b66045459d4185854600940c286c50de606b41298a6e835b00945144185a3064234499416d84ce3fea056c043221500960d6820902da09cc01280ad021a105c47286051e7a278a0b6c1dd035a075c1048025015a04341008185121a353c46f817f02d906b61048025055606b2100c209004a02b420f896883bb1aec0ebc209004a11a405641858412009420f80ac82ff107c20e890d06ca23520b6c47b083e1e54483416b891e107c1d1897a804b00942468f58828341ec4a240ef8fe60b12076c425166501961d18b328077026c04c8878804b009401d827300ca03bc05a80b701d208940cd803b04e6009407680ef80ca09cc7b58119044a218c121818b033a07941b3866e80cb17cc38c403b804a00ec0328677028e04b42469111016a03bc14b808503ae1262077c03b01de021411940ef804a00ec03280b501d2421c0949101010a35c41c68f2922d100ee01280ef04de0a5c01d81dd01da3dac08c8141216a167c2ce823f04460894100868c82833dac08c82971ae2458c0a0816b12de168c11f416b820203ec09684050e6e06c425a4141852e122c8938563044503be1378025210e00ec0ee8d7101da3dac08c80ef015e0f342fc85d912de218c79791e7080a02ac04a40ef81da3dac08c8101210e00ec0ee8d711e5225bc112840503de02bc6cb819d091a03bc17580a3076a3aac7408e9720da32b2077c34b069a3ec41bb839681db02d405b80e921dd00ee0fe810304c206147b590ef016a03a2012d10104de03bc0929169028e009401d80ef023e02240428233028201fc7b3809d091a0ebc2f086030c0a215435a841701d9050604e848d075e190c3c0875881df09bc01d848d01de25bc11981410ce619b486f853b1fa219541d791df0fe63a5c7588e81195a01542094141828e25bc119809d04de00ec0a040ef84de00ec0558025028e123410b80ef0be6181404e816b02fe14fc686821b0a760ebc08c816c843709bc24690ef03de1fcc1d987be82d709bc0b5421784de00ec0a381dd013a05060f7814083bb0414369823282db1fcc3ac407583ba173201dc07504e605b48b5803b04e6123486f86730cda14ec2178fd101460ed47588cad1d2e00bc0ce8e1882db01d41398025028e17842f9860501de027420e841701da022429f817f02d705ac0b6417f8d2206a20b6c12d0002086c7a9821d0c5903be139852c81db2ba453d895280eb09bc0128147091a03bc4b782330e92085c87f80f321322184076816d08be01d41b981ef0146123a03ac405014a009c3f0807f02fe01d422282fd03de12ac2c142339d221e32077c02501de1d241ae90ff01e6117c15f80ed071a0dcc0f7848f072208cc051438da1fe1014013807f0add0dce1cb80970c310afe012845f01e61d24006808505c22afc04b81ef0c32123c1c882bf01450d7601280ef028e085a077c26f091204143528e9106e61e348a791cd01de02140b581cf0452105421d844b0786183426d84e1223a0e3403581a88507110c3f0423385aa457c8c6844323d6405408f80870fc1073e043812a804b19d414b802503fa040c13081851a0e091c0d8818701d2088a012c35d004a17fc0e790df0f01073e1ae80ab004a17fc4b781470076027414b8417046643fc84280f30e1203b43f091e70506073a119c47b08be123c39386c504660aa483d8b0a8bef2a8c1548a4286bb0a5c01285ff228e051c1ae829105461b1a1aec0250bfe))) (q (q (ReplayFast.packedGroup 6 0xaac0f889a8827f03bc00a8123084648040f880ab027e3ff40a2847f0f02403a0a2c83911b104fe00a841705f5048e211841702463ff409f8141823a2b7a09fc8d911a611f43ca4123880e05f4468411d88fe1e52087c62b0245041614f889a81fb1acc0aa8960801700d40a7800b1f1902d615782ab134d02461c880b5012103be00a85ce81c3105c44940db81fa0382066c47f017b0e643a840b78fb241ea05ac5ed155d02461ce8a8680eb10a44b4406f802a21ea025c2a311e1007e07a812f1a8500560a3804b019a122c33b8075025a009400a86a5020a1e4c1de840d003e2524391806d104646d405e8651012211cc4364015809600540668075004a185c037829b016a1fcc05b919701b6087205bc015016a1fcc1c880cd091a44447b582950f0246141a640b5802a033430b806f08be009414d847b0096043403a80b5016e465c06d848f0e4e1b143af907b20121f1c778895a81b70afc84340b7819a185c05a8015015601d4012848d22223dac0818121052a09cc3cf841d191e46141a68176816b012c0fd406f80960054066848b0cee01d4096847300de1fcc3778703015e421c39086850ada165c3b9881f21aa479a037c0ab03f612f438180af0b7633dc20f8ecc809707bc02580cd127a02ba025c0cd2112033424686a50c2e11ec7b5811902060054025845f004a0a6c055867700ea04b41d987f3091e1c9c39786ab083a02d403782dd05b6101405781b1079a025414785d723cd02d6362802501b60ad412988171269012e00a80ab019a01d4246847321120ecc02580b505ba02dc09f80ae81d71d9454b40b7891603ac35291111ed60a54202834d0362449c04a91e706aa074a05ac075019a0054246908907661fcc087811d016a0ef411640b5819a01d400a84730096422424683b30fe6043c08e813f216a02dc05a825b01de00f41bc82e913be35c2077c61708f6047400a90ef04a203bc39786ab056607fa09fc48b0cee04b440f845507820efc1bc82e30799047600a87f3091a0ecc05580cd004a1a948888f6b0c2e040c0908c8f083a05da025c015091a033484483b300ea11cc025806f016a02dc12d87a507d2050480a406f8d4a088c7b5404b80ea005423980ab00de02d405b825b07d20f041bc808521de0664025406f80ea033400a848d21120ecc3f9810f004a1a948888f6b0c2e040c08c847b07da03bc30385f50e4e1cbc1e686c50d5601bc85a410f828a17f4832861704f602bc843897904760f3415e84dd0f5e1b0c08e83ec81b74044495406f9ae2059408782b4802b051c03a80cd004a123400a814502cd005601280150536033433b8075025a04fc0e681e1210e01bc7b5919712923504125879f0c6501be0128075019a005414d813f039a421c0f08471091619dc096848d020603ec06d806f22c635c41258451051e44443b981570242449c00781730351078617882790f5d07360fd813f804a00540668075091a07bc84382bd0536122c33b812d04663dac05a80b704b6090c08d8d391a7e28d40578f3b1ae2078416283c10472086c6a0411b872602ba075c0eb02321f8200ac075019a07740fd80cd02360af42458075027e3dac05a80b704b6090c30385f5079a19140e99127002a0b548af834b02830f040404015819a122c03a813f1ed602dc05a825b0486181c2fa83cd0c8a129c00a8617083e107419a413f819a046c15e8075002a11c42458677025a1234081810101f6458c6b8814108961dcc893813f05aa0d2c88880b5010104fe08d80cd0cee122c096807508e200540818d7122c6040407d814108961dcc286912703ba009424683b5027e048408c811f0e6e0b840d48cd9039a476219ac1ff053a295208dc075019a07740fd807502360332162d1171e750afe33b812d0de2191c05742738f5e0bc2125d163236a42e2121c47107d60fb41e0823f85c21f82119c471025a040407d80db0282387c147844b0362096c20282e107da12bc8ae9193070a00e48db42238202047c80a411ba16a122c08d80f1823203c407587e083bb15cc381414188e211541a9880e8237167c2ce849703a609ec1f68d1905be0f32066c147019a046c0a082a30e1d050622f847d091e0a8c39386c5201e0502066c14700ea03341118025091a02740b3c105228a07740b383bd09120414206822d00da02f4119915706a6023451a9192846707741de8489020a1034238822d00da02f416a83a921a107761de8489020a1034352822d00da02d40ee4167877a1224082840d1b66142c09686751aa60d440e99157045a451208dc1470236033404e80750fc600941218233047e12240828db3077a1034096867508e60ff40b3913901c208b403680930dbd059e24481051b660ef420684730fd60fac1f380f101d634ec0b387e11f1e0cd409381a8848705c40d6423382361f8c119823f81322c1421a8b3c8467033404e810500ea1224419873501e203ac3f081fa8237051c03a80cd044611c4012809d091204141de840d1b6608cc89c80e1045a01b416a915f22ae203c08d843f1a7e0d4c8c0423380ea033404e8489020a36cc1de840d044611c409687eb000a455c90883fd045a1fa47e4836f06d21efa111c61708e204b42448105077a10346d986370cf60d441fe421d883e1b9a0dec39912bd03360de80cd043a0e641518147152d) (ReplayFast.packedGroup 6 0x26ca048c47f00ca26f405b89e880cb024403280a1004a07140f5810c8143024403280a102ce0432050c06501420a844524091814602440f380248147019405180a1015e0a744fb40af8122019405180a1054203ec45540a38026028c050806508be176c23d80910a36123c393875f0f32071439786ab0e521a9c159829d015e1ea44f840af80ca146c057858d0b6a196c51240a3838a0194051809101420a744fc80fb82ba02ba051c09100ca004c2c281cd14490286032816f14010246032810d0389019600981f50026176c23d81c500ca0824246809102ee117c07d87a901422cd405e812d0236028c24787270d8a1d7c14e813702721a0452f80e3012e06b2050c06501f6082400981770bb611ec0d780650f52117c00985db08f6122c1d1848f0e4e1cbc36286ab230604dc12980e314e602840b840fb88be0824032801302ee176c23d80fb166a045409641ad8aa6467a096c209025903ee00985db08f606bc07d41158382028e08a80a281f7117c1048065002605dc2ed847b07460a7c24787270e5e1b14355829d026e0acc4cd80e304a218a4081824d03222062048c16f00260714032820902ee03ec22f8aab0202004c2ed847b091a06f423880911e6a06b424741bd8026176c23d87bd152d040600988710bb503ee0b7820900ca004c0bb8aae8143046c121879d020203ec1bc80a082ef442414c8585210e187c0bb41af88ba0e8c0e041ad8e4e154c36281858b2a04e4225874480cb004c0e281e1030a06bc22f81ad03ba15fc14c81cd00ca176c23d848d091e0a7c39386c50272025c8c9835103e2079c0de41f18e0e0b4485a8497138d06160f0801302de07340f681c3013a117c0d684730f8a061439386c5053e41ec0f389ba83db070c04e847b08be02f454f41e1839a05bc0e182710139074e36d8012839b107c0be41c582de173a0e1c021002504161508104837b0a7c8e441ad835a05bc0098021013a107c23d81af037a117437381c18efa123a0dec1af02de004c010809d082e107c58e8013035a05bc010809d083e1df40d8c47b08ba1074247871b15c106be0b7801300421fc404e41ad80261b2c59c418588f6107c763848e82fb176c0094177891606ba0b8d07b14c105be0f9801282d7272405988ee82cf07ac0094165813625120aac9491a821a8a0a2d01d0255050613582bb0ce104ee6b283f51aad04b658d8efd1445048e56487bd1599043e294810e823b11c437140fd88d61ee206fc001038102d615080b4819b04bc3354041825a1852019c0df040d005601982108027010400a845f0026033443d40138082004c4aa40ef85aa04dc09c80e3012e04ec84c84db058901d62f682d50722123c39386c50ebe048a009c0fd01de01d4009804112a20b5423f845f023a123c1c885ed12d5047623887270d8a1d7c091896a81fb03bc03a845f002611c400a8041110a21dc42382d50bda10dc1c883a908f6123c44087df0d2903be077920100ea004c00a804101fa21ec23f845f0d66254424787270d8a258c223813681fb03bc9008013235e117c00a804108f605ac39386c510f603f420f82a7127e0aac375875681fb010400a887b055e25b203ac04100ea004c07791af08be11c4020841d086e3ff40b880fd073e123a07ec727054a25aa020c0ef008211fc07e81f90fe6403a07ec041002603f4077811d24020ea42f682ab03da272209dd09922be0efc307411d808203bc08e82ab03da271208ec11d0081048e3e98594822b0e442f687f281fb009407e811520221b343b4812315c6283c7798ae0824703f4020847f01de1e548078adf24021e0208ac0fd008203bc00991af04ee2b8c6a78a7b20a217842a982ab028219cc336852f055e2b941678ad3214626a207ec04108fe1192020c0ef03f2005447580150a8e0054475801301de010400a81228083071423c87948027010400989608083004c02081151dfa25aa020c4250026010407e80ef240211fc22c814502aa3b344ad813b02af0e6480641558026010407e80ef240211fc0ab81550e9e25520abc0ef01fa07c420b9201015600547fe82fa82ab06f40d6414581de07c41f240fd8082004c08a847f23061b1439380fc80df0e8c806404180de004e020801301de005401288e5028a055458f8b1d22f628720aad20108fe06148074145802600540a288e48083004c07780150082239423f8145201e0e7c58f8a7b0bc2481456c4041802603bc00a8041240207c4472847f201e0e6415589b4808300540098041028b11fc3ca8b1a808323d43ca847b0f923ff447940138082051400984610ece1aa480840138026010425d4145804a109451240ed86021042020c04101da03bc9028013004a09dc29c84c309c6138420b843710b607c4077827703c504fe1b0889081db004c076813f08fe3bf43ca8b34827f11fc0128795144503b60098015004a03b409f8efd239504fe4578ee9115503b60128015002604fc07680151dfa2424091c7f70f2903b67fe8417086d004e00981f901dd004e00980ed023a00541318013808203bc13b8145023a048c0be815500260aac0b74155882e070a009c293002605d41f185670a52084a0a2c01511d600543ca87f71ffa137a09fc8ab0f2a11f423d88b11ffa22a2091c1ed01dd010602084230c25010600a842301de0094091813f0082)) (q (ReplayFast.packedGroup 6 0x2b520bbc3d1036105be0ae817d02ee09540b7421f8af21f6a10ec03d1bc1086e10d8e550652395a10dc323063a398a10cc21906560ca41888ca0843321a419783191d1d04d63a0813484231ecc72f420787ea0fdc6f941ff9bca37641848dce83ef0a2441441f3880212cc22a41f1874e04520f6c6571d7d06ae32f81aa817b02f404341eb825e1124227813110b2009a0f4c2870002087a0f0c3531f5d033602080cd00ea096407041df87be1f0416341d3868200f417541cd8cbe07020d8c3230df23c540d8401380261f5a0e2c0130a39070e00989948383004c37d41bd8026247a0d8c013085506be009842c835b004c21841ab802610ca0c2c01313e905fe0098a5282fb004c524417780262ad20b8c013151905be0098ac482cf004c50c415d802628120abc01312b104de00983a48267004c4d1412d80262b1a091c01313c9018e03190c882370b9c7d9803d18dd04562378494822319e433d8194820304047df410d88de140a080c3670abd03ee15d810c81e3004c59640ef80262bf2071c2fd1fa2140433840e180262882066c013165d02f605e88a70bca22ba05ec5e710a102de05b82191cd2195c75d40b78bc2193c10c865d1cd502be1bb8fb28143004c56e409199ce0c8c67a40878c4a243203ec013166101d60098aa880df004c088406584f244fa020c013026500ce0098a66804b0c1c03e40218b1e2cd2009c013004a079c0484013802604b40b7802100ca00cc1518a0680670194020874f02fa11ec22e803300420e8c151848f13fe1c9c362875f1dc63b7c07185e1213210744fe406582fa11ec020845d006600840488065091a28ec50680bd07463cd41508a1b091e154c458829d0e4e27ec362875f01b6040c771907f1dbe038c04b85e12326459c222823e808305bc03a817d08f6004c22f802100ca28ec037804080eb0084113404180ca28fc83d907d143500ce019847d004202440e98a2d00821e540f4892e80830a8c501403380ca28a4010c091002607a40198041010e0284048801303d6004c01080af0546117c0be841d08f60244080847100ea2a3c1d1848f0e4e0abc3af85950552230433f84430fbe0f6c52081030bc2090a057c09102ce0a8c22f817d083a11ec048848d15822a4c56583a3091e1c9c15786c50552231c09b8a4d01c609ac06d810322be086c14140a1802602440f4808700660104048801303d60284151874f08be05f423d8065091a201c247872722ea17dc1358b608143004c0ae874f05462a82043c0a1010e05f420e8065015e2b9403ac47108be05f423d8074815f05f420b806516410286043845f02fa107420b847b0122004c020803300ca2d4457b82d503d62d9c1d1848f0e4e1cbc36286ab027204dc04b80e321320b1430085f10ad61f9c0ae814102e1021e22f817d08f6004c0198091010e02840f480ae8143117c0be847b00ca1f8c0e0408780ca2c5c0ab87c2808305bc22f81e10066004c0be8021083e10740438041014202dc0d887270d8a03bc15181fe816f004c2bb817d083a107c0488acd15e60a8416a83a9096e05fc42480f0814305f420f82a303d901060328af516d20d94020408782fa107c23d8013004207840198087014202dc1518ac8816f05f423d845f00660a8c1d181ff091e3c8407740a180ca2b3c5b281af16d1021e23d80b70546010603280fb16d100ce0b780870546028404380cd08be11f4048801303d6038423985fd1dea0454020803307d6038c09b87f320190456157811481c305f420b82a9148d033604380cd0546004c135829901c211cc2a185fd0d1e15a415d8ddd0cde14ac3ee40e1802605f420b907d1095033604382a3014305f420f801320fa07b2043c17d083e105c0668417083e11ec043845f0122004c07081eb01420104019812308e617f41f580e3026e046c806412380ca048c14e8aba81c30194540829d159d033623d81770026033477a82a1015d033603282a11575021e0be818508f6105c20e80e108be024400981eb0142046c24787270d8a41f4135810308be04dc071812b0272025c0488013019a06ac032907b16162b5c2fe80870102479c1bc8094814302440f5806511f6242c77a884f1e4202820c2c47f00260a8483e80ae82ef01941508ace82e301945688253150505760f48090825b07ac048412380ca105c53a411b80ca0a4208ac065116502de0918a9e812302440a38115054602dc4cf4115816e01944e540b7855a02da086c1030a4103ee032867d038610dc23d845d017a2c5205bc29f0122051c05b40e180ca107c59d40b780ca2ac2057c06516b22a8c22f81570271028e900814c81230244009848d03ee0532048c09111d605f405b847b015e028c1d18091091a038422f82ad091e226c3938f350d8a1d7c2a981370c2204e2070c0131dea0ab420f8898816f0194048847b015e028c1d1848d08be123c39386c50ebe04dc09c80e3012e02dc4888edf23462db205bc0650122028c05780131dea107c48740af82fa024405782ad01c102be03280ae814701940e191ef0122028c03280b711c502be20b88fa81470ab43a7888e814341ec4714091855e0aac032809113d202844e980a313d601944f483a308ba11fc24787270d8a15c42a98471091a0612051c09120fa004a050c1df074611fc22c83b7091d024615580910e9e) (ReplayFast.packedGroup 6 0x62e6d983bd0d79061679284a90d0d060e04e8ff7086d060631087c082fb3a846ef841107f20274166843682e337641fc8e9882df1ac4885838b081e0d4440d40738a1e01cc25841678132257a08dcc8f023631cc660415d877a399422a415982b20d3c05041558002186c7d583691aa5051e0a38b4f0bd628f20a3c5e50bce28c20a0c53d21e504b642282408237031c0628c6a822f0d3410c80a082070d241f780a081f7133c05040f78596028205dc481077a1c3460187a48143028405d8a868143052c05040bb854202840a488cc816702cc75e86531d8902ce32c864f1d7d02b62ad8fea813f0b9417580ad211d024621d921480f312043d8402b84f200aa028c46f00a100ae01585230a5e19f42d580fb006611bc03c85cb092a11142e380519b323c942f7827d0ff500ae33e85ab01f600cc0a5811b02923f6c2018079130a390433986710bf602441d580ab05ca02cc02881191e8a047c267809f013a20c40848561036a02ec429818b005623341578820813f0fcc3248117028d014633e85ab01f600cc33886730bf602cc08d898501220eac17284911fb60e44720814b0292100c3258051013a3f443248103025601dc33e85ab00663f6c0a0812d02aa106404f80f714c5055601d80d10d6e1ae436286f5100a106445b8253114d05060ae817d0d921ae40684103824a40740d44051823619f42d580fb006611bc2018079106218ac2b08f2504fa1544225840d1f0a0142059c6ef059d027e04f8dcf0616376204fc1c1062e372a048c67d0b5603ec01986730bf619c472089850296046c0a48fdb080601e439e81030b9a1db404e86491fa20b942a981550282074405f80b302de02440cd84ce8123086c055809d035201dc092822f025a082c04f80f70122228a059c1d1017e02ac0ae88cd016606120aac117023e051e80081a8828319f42d580fb006619cc7ed8141203a422a0a0c0790b9a154c08d867d0b5603ec01986730bf6261408182e50ce21cf47e88e410eda19240a5809d02923f6c20181a9024a07bc05f822f0282051c5274141825a086c0b7820b013e03dc444411b8cfa16ac07d803308de01e41d685390f961cf408185cd0ac209e44c286730ce21ba4146811a805702ac0ae8ccd19a6333c6658cbd19a21324015410380f215cc0aa85cc81f7059c2b0856d028203ec23781670b8a148c12b9215040903ee07d826502ce15b42b082bb231d03ee0a6816704d615842b6810301f61eec0c1825682cf059c03c817102ea241413d827d1f2e07540ca417182e206042fd853b0281075615d826b030609220c0c0790a7617346cc826b22820eba0b8c0790a7617340b881810d0e09f421e417180f205c4237843b036a12ac29d85cd12f211040fc81d482e301e40da84ab0a7617344bc84411e4a3fdc13e8551089605c40eac3af03aa053409281031a0202020eac3af03aa07740a681031031077600c87051e6d07561a591ed029a09ac081821c82e301e47928ff7094614ec2e689790b260eb417281ef04d23ffc317921f0292070c267817082fb04e4233817c838709ec0c8811f048d061666283f7197d059e2f7820508761a1a0aac5230a5e01e43c889050bde09f413640798b8219f42d58155006601e42b68561028101e603c867d0b56055401987850882170c0c2870504d619cc33885fb1fa20aec050854d043201dc0fa819b010a21046d591d9043602ac105809102cd06160aa85c300f219f42d580330f0a09a433986710c5e3f440508219010a36ac092812c80f3170c879867d0b56055401985c30a0e01e483e857302ea1e4423a85ef032a1534134838b0ce247ac3178d9680f3141c33e85ab02aa00cc3c285c3030a01e431788650f0d061633e85ab02aa00cc134867282ab16f42e085c308de12543b6873d1b323c942f7827b02aa09e404490930ce23ccc1fd824703a905562378f2504f636640aa85ef1ff217042e18495090a1db439e8e3504f219c40ea81c3023e06120e1c2470322061610c8171816a23320b7c1ff02dd027e494809f13dd05be6f28dcd061a375a0aec099129d05562fd82c2828f0a9c446412385d22a2c17340879b56138439583d906a20ba2036c06d1b2d004e043814b0025021e00980e10292021a070c2a11015028e511822716c617ac5a4403380fa03c40a380a303de00cc9008041024607740e1816e806709e429d81ef02aa0ea4900907d0c7200cc006808502ba06a40708f4282bb00344a486a51ece34ec2678170806709e429d81ef02aa1e442f7907d120a09f40ba86390ae640042e18f97032a00cc0d480e18a1a19c2019c5730c7209e429d81ef02ba05540ba83a905d60e44900807700fe047c0c2809701a21ae437a80750066094c07041859e3219a40f041558faa05d483e857308ea44f43388dc30d4a055441840a381e201f4051814781e2051c498415d84f214ec4c24147828e057403a80ef0066429c129415d828e01040c2829d02b9055e04d809902ad07fe0ff831f0626372a11cc4a5058108ce38e8f1c844f179c2f48b4a82370eb429c83450ce239048f94091872a026c08d8090844705fc40441b189ea3d7a0b2c09902c905fe3bd8047240d04ce65a85ad196d04b60968d830646362a096c31706163612091c12302660ab4096412385460a7c091417182e20a740bf417d88c6)))) (q (q (q (ReplayFast.packedGroup 6 0x42c0378149090200640948243024a1fb4208863d048e423c101824d04ae19641298e61043e363212bce6d0586364a126cea304a63af2123c3b1054a091c06681479d4608ec74540cd802602f406682af028d033651385e9163d0066085801904ce033403a82db049708748ee40cd9b6a20fc7ae4019821600341258127003209340668074849b477406682da8497042c133812a848f095c6cc414d85a2089c0508e8481df042c0c7806f09021c3403c82bb092a18f47e4846d01de3d740a6800d0032048c0ac422984ca09240ea8c92843f0f4c5174157860a0ba40ab83e08407008478241fd83fa31041138b7c83fb09941038b7e834301bc401810b090206840fe846b0e1a36cc7ea86350c7a36d47ae800d017604ac0798203043e28e48b981a8843f3c94114821f076102ee1de8481021636cc2358261105e049c05d829283fb099c0d08803021604ac7c181fd01f636d4126863d1eba42fc00c41fd83fa091c20886230575091e26a8db50dae140412680190a8218d4125861c83fb12040fe8db50dae093400c8f270c3907f626a8411081a18d430e843b030906860fe810b02521fb4208863d0c6a0a6c0d0821f1e4a09ec0c88246834307f408581290fda104431e863509020a6c24a83b1034208a20fec10b02521fb42088635242e0494401858b03fa06846bc424b852e08a2121c261024a08940c683ca847f378c1fc8ea4834f39ec13b8e9b05b6069c0108e611e0a195c146403b827a052401d422b813602644aa413d84561e8409e8db88457063c15082ab133d08a6237869c831f052c03741799cda396411f8e6081ef03dc74540d987ba03620a8c369008e0f848ee414f88da3df2078c23b1c2d01ee63a82f319150086078802109ae14dc037807b032e36d403e407b8042068c07885310a6e14d426c8e1909ae135425084bf1d02392c907803702c61b3c2d3807b0abe39c40e88d0b1d2e3e140de407b8b4e135475884d31d5a136470c814f094212fc39f8eaf09ea15140d887cf1ace17441148eb31d2e3e2c421405385c632e2010c4d70a6e0084029807b1b6a0b6a03dcc8b014238ca029c5370042135c25081971f0a38cc11d8e3e8043128429b82c1045214d429882e10e7e0ed426984d51b3205441d883590346136426b84bf00a601ec0d2824b192232dc64e8c85194a151401b8f9b0d9e1b542d3818f0dfe0084685407b834a32e2029c07700f6092c0298e8b04863a8a029c053097e05e472c8e0d1cf63e6c36785a70e2e37ac746822b108505e6029815104863a7c7308e1709ea15147cd86cf0daa169c3e786ff02f2008616985e300410b0629a85370a620b8439f81a309ae06941608c7501423552160c4d909ae1354179807b05c6136426b80a11cb2383474482c11f350bce6488cb71972327464281b1006e0dea171c0a11d150b8617081a30a6e069426b8e5901423242170c1a50a6214dc26a84d70a6a0b848ff8f9f0d3e0ed43bd82e3046229ac1388a6285c737540508c8085c314dc0d284d705b70b6c12a80a11cf50a3e27c828e80fb01f464a82551ce907e61fe8fd081e314c417080f109ae135429b853509422ccc0fc82fd0ef609c458d41f985c614d426b853105c214dc59984d50722068c0d281f904ca197464642f1a21a3f32171c53703a90b8629b826c845f08bc581855b12d50b7e43383e10942055c00b8f5c8597155455541f983f23a4c65582431cfd09ae0988026849732d474e82431d0d08be2ac855712a908b657f8b350aba259a0fcc1f91cf2092c64d41f984d608ba0abc4a305be0d5a0a6c1f9087611ac0ab814c83f303040dec1bd1d02099464e41bd83aa02846564157845a44e2077c43b021610e4206810b04c203366da90be80eb0b2c12a807480fb32b41218e9680eb32941138e9a80670eb42d583a903ea07e403a867d006600ac06681570156099c671407583ea0eb41d481f903de01d40de807d1a9e03ba0dec29f0379075e0eb83f907ea375a16eccef04a633d216dcc9d04763292168ccb104ee3272166c2cd1ac209246ac42cd840e094c6ab42cb9962094c65242c7998609dc66342c599ce09dc67a42c387a61974517422f994608bc65542c18dee06c215fc4811aa50af601e82e909423e1215dc09109710a3e2d082370ea908463c583f7042105f6147817c856b0eb439e42ad824e1eba153c5050e550a9601e8122853710ec3ff8fc909710a5601e82e7052711ac18d429183aa3a0a043c481010e3f52147c3f707ea37ea146cea504763a32145ce531bfa08dc7624287860e145a0d6c30703590a0e18382f484fb0c1c1794137860e04da050c325014109de19180a080f701ec0504273872a0282138c427014109b61d080a084d70c840504269863e0282132c32b0141098e21080a084b71064050425586320282129c3170141092e18a80a084930c440504243861e028211fc30d014108ee18580a0845f0c240504227865e028210dc32d0141081e19480a0838714540504171840e05c20b3c09b02cd06860d081c283ef0a2c0fb402180422cf20d5c32f0355086613c873a836301640d8420b88020f1a0f4c28103d1074e26b81d280831c940204205880601020f1c27903c507fe088877283c33dd48ff815883bb135c433408788d6120440883bd240e142c1f48f5d001a021a0eac31d0141) (ReplayFast.packedGroup 6 0x63c0d0417982f2061c0448085024a048c0a481ea83fb112c0ef41e5878a077a0bcc12501120214091829101da162c0c38247002e01fc08f8129016e00140bc802703970f140ef804e82f304c4148858b016e07f4137823b06c6073c04783fd02f2197c74d40ed830e0494044808502460a4403f811f025205247488027039607941a080ed04ba099c137ce590cbe3a12133c13103d2091c0fe8363039e02ac04781f50476069c1fe81ed84ee07b4736425d82460a441a080ed03d707ac1d842219cf6094c74241fd9d6e09dc74341eb83ea02ac76681ef017e035416341e5830e02241d885c9030d073e671865f19f1072e04281250112005c0a4818f02460a440d040ed833e089430e80ec83431dd40e7418781120b04138811f0e8d05ce11d8e8e82cb094c13b8e7482970abc558400388c6000c1eb411b824a056207cc1c903ea05ca065c21302623bda008c2c104de00440c78a970aa6063c008831f0441006654b839b155500461508081029223c400880cb0292063c2a98309118600640b288e0803323b40b287f911461a843ba40118292063c4618187042602440658019031e0b040f584d303fa06840a582f91c52004420780f908aa0ca41448f09032646b40e581e520ea13dc12e85b881f30d4c1b8819d10a5004600c80cb03d602440c384d303fa068471482f90296084c04080110292154c1608143025603e422a835306a20dc47b080e90c12046c4588259121d03e607c84528343084c160840b068e15d41b6838305b204440d0845483fb0b0408f8301081907ae0c3809101020524478867701120b040ac838305b20dfc0d0c1eb16d5061e16080910196006400381870342077c0fe837f02b1077e1608fc920c50686196811f022d061e16080bb0406215a0b2c09b221e23ba065c1490582045406588ef01963ff41608115055e2cf2065c0cb055e032c7fe812d831e03461508ab081973ff41608115003200440a4818f0102242c464917d0342238c12787a702160fc43dd81870af902060c781490546230a00cc12d024a066c00885c7003219cc1338291063e047c16081812362007474884db0bc209c417980790576142c0ef80ab08ae063c2a980cb1606026c04086b70d8a04e2065cffd0d06059c1518164810301dc04d80d1019609cc05887ef01010066160812d023e01e4179819b024a099c148831f002205240c78553060e089400c8a2706560adc451432b85420caa00cc31f025a04940cd801104ce0a4408f8079060e089416082f30b8e022400c80130bd234c42f3827316110cae4ff880b22e10c1e26d8f2885230ef419540198032081c1484267825a0b0401e84dd04830b4c138412d8b8e045c096801105820c3c13882f3069a3ec4095810b039306a40f78f30825b171c0ac40118022171c0948121060e072400882c102b2045c26e82f90222099c81282411a6e04b2133c129060e09e409081c90022099c0fa815909ba045c18f82c1208a13dc278831f208a190403c4307802204a4183830f02b20b0417991d4860f171c008c2c1002209be1098270802309e40084221856e2aba008c2c1022a00420e4c84d22c906e605d820304410046137858703ce052409481a302b213740938c87060e0bb48dd8011218616042a5857b0222161c090802f03920b045b581b886ab2c1c15b8b4c869b011c2ef434b85820f621a4c50b239a02da046c36315fd01be046806e809f013c037403b807601ba0a7c14f00dd0d06793806e866b3664037432fa42e01ba15dc2bb00dd0ad615a806e82fb05f4037432d897201ba149c29300dd0a5614a806e865734bc03742bf857e01ba039c07300dd021e043806e8037006c03743299e2601ba192cd2d00dd0c8e389806e86431d340374091812201ba04fc09f00dd048e091806e863f1cf40374223844601ba03cc07900dd0146028806e863b1d4c03741f183e201ba08ac11500dd0406080806e821b0434037431b8abe01ba18cc58900dd0c5e3ad806e862b204403740b9817201ba07ec0fd00dd0c4e3d0806e86231e8c037430f8e1a01ba186c4fb00dd0c2e3a5806e86131db40374307a40e01ba17dd20d00dd0bd65d6806e85e7423c03742e39fbe01ba170cfdb00dd08f611e806e85a7349c03742d19aa201ba161c69700dd0b06240806e854b11ac037429b890601ba14bc48500dd05260a4806e850b0eac037427b874e01ba138c49500dd091e249806e84871244037421f88de01ba109c46d00dd073e54f8271153106de25082ea8343221c774891082ff14ec1d8415780c6345a033c0671b2d03ee1a580fa8297134c02f413f97d2444a077cdc907ee398205dc0210a8102d66d38212811b024c0468f2c80f70aac472404f878a12e2022c045039d00be037814b04ce005c085806f005e0aec05d83010e1a01e430e83330d3e16940a480bf0326067405a807b1ade3a24761804f082500be00b806f02921a7c08580bf0b4a02ec1a1833d066e485c208861d01de064c0ce80b500f63a7c7618e1d005e39ba077c1a301771a7c38285a500de052413380b501763ae205ac0b5027d02ee05f8e6f1ade197c06a40199d5209dc73f4017803201bc07781a11006042c408921702fe1dec31e8db501763d74142801702ae0da400382be82af1dec903817f0902001c0ab40198d3e03bc0d081b71006)) (q (ReplayFast.packedGroup 6 0x32c02e8f83077a00ac00b82c1011603a4002812103d1022e1de805d01963e0c149800d001e0b046d98f87024205ec0f48bab07b101a6065805d1f060ef40158017058201a404580e91f0e2eac0b940e99f060a4c0078e010956142c27f835707b22e6c1298ba08117032c01582751a723de203cc00b077a032c02e861b002e0b0419181dd0232049c0e4840c8057017400b801b01d20a9432a83bd001600ac045829107ce054c03c402b8056006c160852f031612bc111408b80ba006c07480f90582022c7ae862b104a36ca07cc3bd001a0a4c15682e8811703a4005801b00ba0cbc090808a81d3006c060c05d019602a605480c100ea017400d880101970174065800b0299032e2e5805d001606f2045c53b0ce2050c07d861b035207bc0c4407981f607d480e81c880bb017413c805d024200cc03c818f061e002c0a482b50116032c18980bf0c6214f4019818f02b2061c3a18aac81972a945578ab11dfa280413082a91489022e019831f02920174187808b06260a8447288ef05463bf412782611161022e005805d00660c3c12881490542239405f8033063e022c22b82b30de61b143af80cb01aa3f340b540cb9ace31d4064813880bb14f40058033022e056402e812b021603a40658049039103a6019811702b213940e440cb858200cc120405d80660244005803302b2011c08c811705f2459400882c100ba084c16b81110196009c074812f06de05bc07c405d801600cc0ac830f008e459417684a303221a7c02e81a103b616a20d0c033002217320c8c00b006605641878fb10392045a0c3c4e1006615d439585d31e521bbc18f863e81ef03dc040c2af010106160c781491185006600c818f030900660c3818f0031061e0a482a111b506161cd814911d60a8400c417f831e05fc05b818505e60a5c10983170a7607bc05f82cd0227044c1518630830b05fc1098317030a09b41654185823e002c361809c83030efc2e9832282ff00f40548d2505d21804094867282f313ac28c8be90b4105466f782691be903de1398b0481eb13f471040ed85ae0b4200ac015196a095474e405f82a2077200ac015014232d200ac0ed002a017c07a8e8702f236d4726821318b60994753836901ee3b040bf8c7d03060fe46f8417f89f2316c1f982c108aa0ffc6f882370b421b74360871f20661e3c6c88f831d6905e674380ed002a017c62d91ff0dae00348ee82bf06d20c3a091c2c103020d4429a819481db005402f8c5b1d0e203416080ed0246003c0068f5d02f6128417283d90445017e6258c2d09ae017a028c79b00a103d600a8c99195e135c28080f520d60ba207ac21309ae2e0c62d91ff0dae0b0400682eb057e0da4138401598b6089c64c8b83040e32a400a8cb31f0631dc0b9821306d203dc6da8ec1191203d41f982c108aa0ffc40e8c7e82e7138437e82e9001e0034406817b069500561038ca91706316c00a8ec102cb1b6407b815482c7091c1fe41558a163f440768f5d001a048a07bc21306d207e200ac20719522e0c62d85d1002a084c1b48db5191203d41f982c108aa0ffc0788c7e81eb060c63e83f918fd005632c8b8318b6186c64188010792005463b880d058203b2078c64d019d03b616f830481c3038413282551d2d038665282491959034e15282131f65033e2e8828e819b33bc11d8ce6817b13f405d40b780163dd2058c0c105ca02a417384a120d6045a052c1a500fb08a403e40a3831e027202cc0591e55017634c83cb01e9013e1068a2480770294055808f064900de01b820702c900de01b824903aa39da01bc1731cf9004e110823b04ee3a6a005c11f024a02240058359009e028c009841100ba192c042819f032e19842178147007613340788d81006e484c0b14085844208ec6c681c11d3501760dc82210476363474d81a70381004e03f80850112028c009805d004e002c1c881250522013c1098017023e04a40a4818f00ee1dbc1808fc91eba19c434984ad094202dc0c2907d06fa02c40f6826e816307ec1cb80b1019e1adc36280bd11ca423444140bd855e2cea05bc3011f9219c47ae91cd06921dbc3498db503360894127880b0516292a051c08900fe021408f80a31f923d7418a81b6814701fc0428089030e002c160876302aa40f4109811f025204940a4818f065e074c6d586870ce6089412680e10179022e1608270809f006c00540138022002c044811f0582189c0ef840c8017022403f8085023e04a40928123030e004c02786730ce218ac02e80270146002c24385c90b8606d2005c6711f9200ac04586730522130c27181910015017608f81ca8017088411d82771cba37646c58e371c22034c02e800a809f004c0c3808902fd00ee325842f1b0e375471983d30043083c24d4013830e022400b807f010a047c1608013004206e429385c50b7e3d74027845b004e06d424f401381da061c1238125011202140918291002e01fc08f81290292004c33a80a305c202ac0f581cf007603340f28f5d202e02da066c4110b22172434340a381120ec40c3401381da0494044808502460a442c581a102f2154c051801301ee0d52051c12501120214091829101da162c0c38017023e04a40a480b7000a079412680bd0386028c09e80cc8387070c12b41e5848e022403f808503ca07f413583fc8343049414880170292) (ReplayFast.packedGroup 6 0x37f432c805b1f6a36a202dc0311bea00646f78077009a03ec6d18dfd1bc61cb40188df5003237bc03b804d01f60bd41e487391ec606ac0cc8dc8807f00c46fa827704a6089c6ea8de3057a3202018c0191bde00140188343076100c664080191bde00141d8818f006100d601a8de2806300646f7833d1baa00c419b8de300aa00140c9819d004a36f46d486af1a6a13447b481d117b2058201acdff08220fd404e4019800a006401f80350492378a01ac05b007e00d46ea839100c31b5c8ff800d061e477202dc03f040e37d201fc359006a375404f82d506420a5c0328df5072200fc6fc805b1902023408b405b806a375411a8de3176e3484062805b19ae07148618062807f37d4030803f1a4101862d780351baa031c6408137046a1c4409a8de2807f37d42d780351baa02fc0ec81d11b7a00fc64082351bc601840e2403f9bea0e4403b80c9071e045c66b803f1af5019601a8dd506420a5c16a81d3066632046f1805500ca37e427980c7019209f46908cd70e1601ac05f86e11b7a07446854065806a3754190829b01ea027c1998de30426060c1fa8dff000a14fc6d0403583aa019c6408065013e00d4164839100fa1afc060406780ca0d6401a82c907220cec19082fb1bc60a6c14b80f500de067c6fc8d211b5213cc02d8e0f1bb609f201ac0650722054416480870722054404f8df5098a0b2403985b10b5e37dc6fc808f1af600d482d8dbd1f6e378c03680671a42031c640408f8722046a043c087065101ce1c881511bea0b240328359013e01cc64081030062031c690806d1bf213a43bf407387220544032809f1bea13141648321068a1e1c85e829700e6019c6ff84e702ae36f46fc86531a4206c45f48286811b031c0368d2080c716c46fb404d9902089c12383311baa01341f9806319ae00fc0bb8d7a80c701345f88bef017237fc1fe8c810662375413d808d012602a2026c0b91bfe142c64083311baa144c79b804d17fe35ec01f806319ad00fe05e80bb1b7a3ccc640822704f602e46ff803f17de2fc4053808f02c502f66408def043602f46de807306423474060c0c71a4102f60938dc9000a144c0ac8c811bde006410d809f070637dc26085b10a2237fc06382171a4102ee640822719020cc46ea83270cbe049c6e440b9866e37d432983390662375427584c522261ce47b180b91b7a3ccc1f981ac81733204329832680c7018c054c0c31a4102961fe8f38811b001417f90031bf237dc2d6808c813f0b0419040958cea1f343fe833506d2022e39884e108aa0f6415c4087888a0c82037c06f1da902161fa823e81030014555407f800a012a03ec34700f901ee1fc80f080cb001400c404f840602f4349404b8a0202ea01ec22f045900de150804a806709ec19f8da3025500ae00283b0803747fc16d400f9f3e0b6a002c00f005614e400280890036019413c81f50ce2050c799812b203a0862015c149001e00cc01b8309005623bc150802b001e00dc01983090626063c15589a4805700dc027803d0056003c14d80b9062605240c7841b00f62682027c2a1001e00dc14d80b906260c440a488e5030a23b47e687670d520a7c83d888e806f00dc040818f156100f60c78aac806f05240f787a680570014051401b801e00cc0a0400f801e172c002800f050a006c7ba880d0299006e00280a300ea006c09282630109006e0158075003600140078285007a186c17484e10472047c09281290166147c0be8225009d00ae007829b0055006e002801b04f219c47e88074803704a400782850ce6006c01e8fd8803700147ba864b024a0212007c005001e006c0bf812900fe00dc6c4867080ff14ec007401b800a006c8ff80e08037003c00281171fa209e4338400f800a006c0078129024201fc8ff81591ece0bf471a880d001a17341858fe501fa15bc38e407f801e04a4070400f831e021c007800506063d9c17e91ff1eea31f400684a103ea06a409582eb01e634ea007c005013a003c03f8117023e05c410381d680ff021c0078117007a022c188800504720bac00781170336022c043800f022e01fc00d8311000a190c06d811d06da00f40138149013e03cc00e809503de02fa04fc08b001e045c00d8311000a0c2c1198091024a0c8a045c08b000a02740fa82631d99003e0438005013a006c26b85c703de027c0a482a5017e09c414d910b03ba03dc011800e8117006c04581a505ba09241038cf08117022c677825518dd022e132824918d9021e00281e1014a00da03cc0cd049207546724069858a081c0ea8ce8801f003c09d405d84260e2a00dc079003601a401b80d30292456c1c0805d000a060c0a482cd03de003a027c04f042101e60d280688047060401140698036038202ec01b01c205fc29d8036803700140fa8812801f098c06a40058036032c02e80a900ba001403480070456003a034c30f058200ae2e184f0801f017400280ab077a003c065802b002e0b0403c80e91b66062c09081ce801f00ac06080051d9a01a2002c2a5061e0ef4065805d0c3600ac00b82c103ee003c1918223023212842068db3000a3d740aa866304fe1eb2007c2c1077a0a940fb830f0c363e0c27082930e66003c3d6827f05021ddc0b9815d03e6021a034c0c1061e0e440a4802b0156170c03c80690d76022c189813d01aa24343e888de8117))) (q (q (ReplayFast.packedGroup 6 0x224080829f0542471a004c27900463d143384001805600040048bb7067e0cf4198827921be166401982a71e9e19ec2a68219102a01240428d1b224900260158001067e0cf4001801f0026006413c86730ce200cc27080250cee0c3416781bf00123b3c0da805b00c20152012c2b1004a02ac151816719f233ec2d68cfc804b079c05f81131ade35ac2d68d688033000c0008013005609e419f833d0662091c00f86730ce200cc27088310212100402381b5004a03fc014804300aa04cc8de85ad09821d8474f401380560cfc19e8331048e137482e8013008e09e43398671016a00cc2a4810908020094892806e802709e4015833f067a0cc433986711c8200cc009824506361922009c2b1002600b40e38218802719cc0f38219102a01cc3058d3a800300ac01a84770006007c1588035007a00ac02680451e720ce40a182170a163ccc3318055224a0064123827921be0864720812b02b600040b481c700960654037854d026646f42d684c10026394201fc03f01150016002804e811b00fc18e4089800a366a043c03f098d021601f83d8810700fc0ff407b807e1cc203bc03f081d01ce002858680e30014484406f807e1152036c03f04e1011600281fb04f2022486f80fb1e72050c0a28082807b007c01a804d0056091c0058705021e188407d814305f209e486f8e09008a02ac80e821903c607640ed912500aa00f433a80a507aa018609991bd0b5a35bc0618cfc807b00140558587026600f48de404585f2050c13c8e090e0a437c06b81e703c6011410a905901bd01566588d69018633e2026c599005500d629f802a804b00fc7848024803f000c02a82a1000a0a8c14e801e8007063c00180808063156c1004003831e2ab403688c3000602747fe814a800700fc0018115043e0fcc018802b001a00d4030811f05b6300c2278094806300fc08a81f1055e00c45584003807e045483e804d021a15a4015852900de027400182c908ee142c2cc406f8a5202d431582f70f2d000e83e869b154a014c17185e1040a0eec04d800301ca2802036c8c3155e3ba41558f41133d01ae011806780c6050c0388f7f0d25008e011807480cb00fc1904063807e0c840064061807e084c83289790bfa05d408a827f0ace467413c836b02be13fc0ff405f813e003202dc03f00860dbc0534051843e014202cc27b0bd900f6002803c805f00140174057800a23aa02ac0051665014e0c78a96809b087c41d404b8baa0362023c03f089a097c088403f831e00fc14b88c305460a6c14b88f1007f0a6c15780d0806b09e40714031800a0ec401881010bf6437a018c18f005b00140fd40259ec21152011c11f001900860a6800f801e003200fc8bb061a242a00dc0890019004e2778231027e35fa006c00d003e006c05b801280370034180800d032e007c006800b0146008400282030cc2051c0cf81290035008600f80850519007e0068019003e04940bf809100160a54051821304e23dd414d83f7004208fc01181d280433a5c1038e9a803f003481e82470016060c1218129024a00ac1b48f75003e0bd40c683c9000e006413183f701de30f46c68e3f01160084751401f801a002c0158f7506d240f41238183048604a409280070032007c0cb83f7003630f40458ea2803f001c1fb8c3d1c2e363404580e70499006e00c825b04c60fdc0778e3f093a385a006c00d002b03840de8061002a3aac1328cb0802b089c1038cac801b006c0068075002a05340038164802b2e2c1138c52801b006c0a68019004a0fe405182c1082236cc17a87cd015e005400f8dab001a36d47bf802d1962322c09984c10ca605e2016c2271c3633e472784cb0376159200fc02507f202cc00f40259976089c75f401f9b6a007c1138e4f019e3af200fccb1197201ec645401b80360bbc16d800500320fdc05181b908220cbc332824a8037001400c801b003e0b6c02380491b1a385c016818f013a08fc0128202805b00640dc8411004b19840738ea2803f006c0068f54803700b401280a100360b041f982db1f2231d4002804b000e006401886670cc236cc80587ff0dda32ec648864b00b213e41048d5f003e31e2018c0a10036001416d804b07e62e2c3258501000e006402983cf035e1c542d383b11b6a084c0918c8b07fa168465d402d800a135c692837505a600b402581b9040608fc0c1402da3ba0f2426b82d31a4a0dd400380190c9600b461e832f030608fc330842f1d46064c0ce82431c7e385c02f8d81093500b669291dd06d23e840038f9123fe449415f4025800a0ec400282db0096192c7c88d55003232742808c31000e084c6da91ff1c660fcc160812307fa115474683b90b4208dc14786dd0ba21b047b18057035e030c001401997e22fbc00c8def000a009413d802d1bea00c46f185011eaa012c18091ff001a320416081231aa602848ee8dd4806300646f7802504f600c412a8c80806300b40d28df4805b00646f7802504f609dc12982271baa378c640800b046900960168d7b004a32040188df5003237bc01f833f1baa07340948dc8805b00940928c80804b01dc02d80251b5206640954025806237d400c8def00ee013402d818f006a04ac6bd802d1bc60154276803f1f6a009432c86ad1c1637f43a08dbd05060fcc6b1405b806237d400c8def00ee01346f180fb1b46) (ReplayFast.packedGroup 4 0x1a9c00a8319015a16341614003800600ac00583770019002e001800700160a84007400b800200ac00c80010016005c0e7812100bd005e009807f19e609546384003802e001c00d801d071247ac01d803900050076055822b002601e403f8068803701b410982a501610066131809c802f001c00b806d00560dd4006c00d023e008200bc213043e01ca003c0070542014c0c7808122fa2abc14c8319002b063c0a54007802a004c0034015855e04b2009c64b0001003e04c8946801301cc0188cfa80030524000400380fa1b5c0ac400180060a840004005800a01aa003c06300ca047c002806700e900064768001000e0034004800f00360d3a007c0070a7e0032004c00d00da002429982d303460872004c06d0426023413c821d23da19ca003c0010242047c00a80070a7e01b4109808d0dd21024338400780da084c0468015000e1ba4338850b1eb5001e29f80148003000c000827b00c6047c004800f04f60ac4031811f001209e429a8119000e091c1bb837506d2004c00c80170cda13fc04187791f2e06cc016401786d20dd413c808505ea14ac29a8051002d00660988e432249005e03d8087032a00747cb401384f214d40038063176e4494009866d007e3ff400b824e802701bc06e84fd0cc2100410580830f3a153c7a68027020e)) (q (ReplayFast.packedGroup 3 0x16cc02088a28017000c00380050d76236c004c0030002002c003800d238241ec36286f3047a0acc12c8874800f000c0038005001645f446d4007800600140078070800b000c006800504f60c24003805911dd001e001800d000a09ec18488e50026004400380970012042c31d816d005d001e13d80ed05a20b640034013831e000400188e508360272002c013000a0032007c00311c2470444281e70209003601b818f0006230a005c00300ad0026000818f0006002417888c680130a74001800105e222f2003c011029e017435880ff06a2182403b4003831e000c03282a1000e08ac0558053128e020407580090d92) (ReplayFast.packedGroup 1 0x292000c0c788c3001a001c0008041001100060008003001623940038005001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26350 : (runProg 6 (evenMask 217) (s26350,get4 s26350 0) p26350).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h24 h31 h39 h44 h64 h72 h76 h80 h84 h88 h103 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u31 (R u29 Z1468 29) 31)
  have u25 := (R u31 (R u29 Z1473 29) 31)
  have u21 := (R u31 (R u29 Z1474 29) 31)
  have u13 := (R u31 (R u29 Z1475 29) 31)
  have u61 := (R u31 (R u29 Z1476 29) 31)
  have u95 := (R u31 Z1553 31)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s26350 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4584,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1287 93),(R (R Z5600 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2231,Z6416,Z2231,Z2231⟩,⟨Z2986,Z7492,Z2986,Z2986⟩⟩,⟨⟨(R u76 Z176 76),Z5218,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u93 Z1488 93),Z5706,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2409 109),(R (R Z6778 u64 64) u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R (R Z3182 u30 30) u61 61) u64 64),(R (R Z7747 u64 64) u128 128),(R (R (R Z3182 u30 30) u61 61) u64 64),(R (R (R Z3182 u30 30) u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z543 76),Z5300,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R Z1814 u103 103),(R (R Z5793 u39 39) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2604 113),Z7039,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3641⟩,⟨⟨(R u84 Z969 84),Z5509,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1968,Z6008,Z1968,Z1968⟩,⟨Z2781,(R (R Z7247 u64 64) u128 128),Z2781,Z2781⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4620,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1355,(R (R Z5627 u39 39) u103 103),Z1355,Z1355⟩,⟨(R u44 Z2250 44),Z6520,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3028,Z7579,Z3028,Z3028⟩⟩,⟨⟨Z283,Z5237,Z283,Z283⟩,⟨(R u31 (R u29 Z1556 29) 31),Z5723,(R u31 (R u29 Z1556 29) 31),(R u31 (R u29 Z1556 29) 31)⟩,⟨(R u113 Z2506 113),Z6850,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3324,Z7794,Z3324,Z3324⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z5427,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1831,(R (R Z5822 u39 39) u103 103),Z1831,Z1831⟩,⟨(R Z2654 u20 20),(R (R Z7067 u64 64) u128 128),(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3741⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),Z5535,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R u8 Z2049 8),Z6078,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R Z2834 u103 103),Z7314,(R Z2834 u103 103),(R Z2834 u103 103)⟩,(R (R Z4340 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4644 u39 39) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1401,Z5653,Z1401,Z1401⟩,⟨(R u109 Z2317 109),Z6606,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3047,Z7606,Z3047,Z3047⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z5258,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5741,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2523 49),Z6890,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3427,(R (R Z7848 u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨(R u80 Z757 80),Z5452,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1860,Z5842,Z1860,Z1860⟩,⟨Z2675,Z7118,Z2675,Z2675⟩,Z3818⟩,⟨⟨(R u88 Z1122 88),(R (R Z5560 u39 39) u103 103),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 Z2116 109),Z6170,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u88 Z2873 88),Z7344,(R u88 Z2873 88),(R u88 Z2873 88)⟩,Z4435⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4696,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u76 Z1442 76),Z5678,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2335 45),(R (R Z6700 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3080,(R (R Z7704 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨Z455,Z5283,Z455,Z455⟩,⟨Z1756,(R (R Z5765 u39 39) u103 103),Z1756,Z1756⟩,⟨(R u113 Z2556 113),Z6984,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3506⟩,⟨⟨(R Z906 u20 20),(R (R Z5481 u39 39) u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1940,Z5868,Z1940,Z1940⟩,⟨Z2762,Z7146,Z2762,Z2762⟩,Z3875⟩,⟨⟨Z1190,Z5578,Z1190,Z1190⟩,⟨Z2180,Z6260,Z2180,Z2180⟩,⟨Z2946,Z7368,Z2946,Z2946⟩,(R (R Z4522 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4596,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1307,Z5605,Z1307,Z1307⟩,⟨Z2235,Z6432,Z2235,Z2235⟩,⟨Z2990,(R (R Z7521 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z5222,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u93 Z1496 93),Z5710,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2421 109),Z6813,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3206 u128 128),(R (R Z7765 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u76 Z547 76),Z5308,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1819,Z5800,Z1819,Z1819⟩,⟨(R u113 Z2614 113),Z7045,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3649⟩,⟨⟨Z988,Z5520,Z988,Z988⟩,⟨Z1973,Z6024,Z1973,Z1973⟩,⟨Z2785,Z7257,Z2785,Z2785⟩,Z4247⟩⟩,⟨⟨⟨Z35,(R (R Z4626 u39 39) u103 103),Z35,Z35⟩,⟨Z1359,(R (R Z5631 u39 39) u103 103),Z1359,Z1359⟩,⟨(R u44 Z2259 44),Z6536,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3032,Z7589,Z3032,Z3032⟩⟩,⟨⟨(R Z296 u72 72),Z5241,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u31 (R u29 Z1566 29) 31),(R (R Z5727 u39 39) u103 103),(R u31 (R u29 Z1566 29) 31),(R u31 (R u29 Z1566 29) 31)⟩,⟨(R u113 Z2510 113),Z6858,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3337,Z7805,Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z5431,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u44 Z1835 44),(R (R Z5826 u39 39) u103 103),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2662,Z7086,Z2662,Z2662⟩,Z3761⟩,⟨⟨(R u84 Z1039 84),(R (R Z5543 u39 39) u103 103),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z2068,Z6096,Z2068,Z2068⟩,⟨(R Z2839 u103 103),(R (R Z7319 u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z4356⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4656,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1408 u95 95),Z5658,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u109 Z2321 109),(R (R Z6628 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3051,Z7610,Z3051,Z3051⟩⟩,⟨⟨(R u8 Z366 8),Z5267,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1712,Z5747,Z1712,Z1712⟩,⟨(R u49 Z2528 49),(R (R Z6900 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3455⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5459,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1867,Z5847,Z1867,Z1867⟩,⟨(R u113 Z2713 113),Z7126,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3830⟩,⟨⟨(R u88 Z1136 88),(R (R Z5564 u39 39) u103 103),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2136,Z6192,Z2136,Z2136⟩,⟨(R u88 Z2882 88),(R (R Z7352 u64 64) u128 128),(R u88 Z2882 88),(R u88 Z2882 88)⟩,Z4474⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4716,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1448 84),(R (R Z5683 u39 39) u103 103),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z6712 u64 64) u128 128),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R (R Z3099 u108 108) u128 128),Z7720,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z5287 u39 39) u103 103),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1761,Z5772,Z1761,Z1761⟩,⟨(R u49 Z2576 49),Z6995,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3566⟩,⟨⟨(R u84 Z922 84),(R (R Z5485 u39 39) u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1951,Z5872,Z1951,Z1951⟩,⟨Z2769,(R (R Z7162 u64 64) u128 128),Z2769,Z2769⟩,Z3879⟩,⟨⟨(R u88 Z1229 88),Z5583,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R Z2184 u108 108),Z6280,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2962,Z7373,Z2962,Z2962⟩,Z4531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4604,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1327,Z5611,Z1327,Z1327⟩,⟨(R Z2239 u108 108),(R (R Z6446 u64 64) u128 128),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2995,Z7533,Z2995,Z2995⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z5227 u39 39) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1527 93),Z5714,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2470 80),(R (R Z6838 u64 64) u128 128),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7772,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z555,Z5312,Z555,Z555⟩,⟨(R u44 Z1823 44),Z5806,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2626,Z7057,Z2626,Z2626⟩,Z3689⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z5525,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z2030,Z6034,Z2030,Z2030⟩,⟨Z2809,Z7278,Z2809,Z2809⟩,Z4316⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4631 u39 39) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1368,Z5637,Z1368,Z1368⟩,⟨(R u44 (R Z2267 u12 12) 44),(R (R Z6566 u64 64) u128 128),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3037,Z7595,Z3037,Z3037⟩⟩,⟨⟨Z300,Z5246,Z300,Z300⟩,⟨Z1606,(R (R Z5731 u39 39) u103 103),Z1606,Z1606⟩,⟨(R u113 Z2514 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3355,(R (R Z7816 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5438,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1845,(R (R Z5830 u39 39) u103 103),Z1845,Z1845⟩,⟨(R u84 Z2667 84),Z7096,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3765⟩,⟨⟨(R u93 Z1082 93),Z5550,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z2079 u72 72) u103 103),Z6118,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2852,Z7324,Z2852,Z2852⟩,Z4368⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4668,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1413,Z5666,Z1413,Z1413⟩,⟨(R u109 Z2325 109),Z6668,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3056,(R (R Z7629 u64 64) u128 128),Z3056,Z3056⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z5271,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1736,Z5752,Z1736,Z1736⟩,⟨(R u49 Z2532 49),Z6912,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3489⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5465 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1905 109),Z5852,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,Z7133,Z2731,Z2731⟩,Z3850⟩,⟨⟨Z1148,Z5569,Z1148,Z1148⟩,⟨(R u44 Z2151 44),Z6220,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u49 Z2895 49),Z7358,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4487⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4732,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1454 84),Z5689,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2360 109),(R (R Z6730 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3103 u108 108) u128 128),Z7730,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z5291 u39 39) u103 103),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1786 u39 39),Z5777,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2586 49),Z7003,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3613⟩,⟨⟨Z927,Z5493,Z927,Z927⟩,⟨Z1960,Z5964,Z1960,Z1960⟩,⟨Z2773,(R (R Z7171 u64 64) u128 128),Z2773,Z2773⟩,Z4207⟩,⟨⟨(R u88 Z1236 88),(R (R Z5590 u39 39) u103 103),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R Z2188 u108 108),(R (R Z6292 u64 64) u128 128),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2975,Z7383,Z2975,Z2975⟩,Z4554⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4612,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1343,Z5620,Z1343,Z1343⟩,⟨(R u44 Z2244 44),Z6500,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2999,(R (R Z7545 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z5232,(R u14 (R u8 Z261 8) 14),(R u14 (R u8 Z261 8) 14)⟩,⟨(R u93 Z1535 93),Z5718,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2492 49),Z6843,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3263 u95 95),Z7785,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5423 u39 39) u103 103),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u44 Z1827 44),(R (R Z5817 u39 39) u103 103),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2650 u20 20),Z7062,(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3729⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),Z5529,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R u8 Z2045 8),Z6058,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2820,Z7309,Z2820,Z2820⟩,Z4332⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4639 u39 39) u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1390,Z5645,Z1390,Z1390⟩,⟨(R u109 Z2313 109),Z6588,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3043,Z7600,Z3043,Z3043⟩⟩,⟨⟨(R Z347 u72 72),Z5252,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5736,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2518 113),(R (R Z6882 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3395,(R (R Z7839 u64 64) u128 128),Z3395,Z3395⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),Z5447,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨Z1851,(R (R Z5835 u39 39) u103 103),Z1851,Z1851⟩,⟨Z2671,Z7101,Z2671,Z2671⟩,Z3797⟩,⟨⟨Z1095,Z5555,Z1095,Z1095⟩,⟨Z2083,Z6148,Z2083,Z2083⟩,⟨Z2867,Z7329,Z2867,Z2867⟩,Z4418⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4684,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1426,(R (R Z5672 u39 39) u103 103),Z1426,Z1426⟩,⟨(R u45 Z2330 45),Z6680,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u44 Z3066 44),(R (R Z7696 u64 64) u128 128),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u65 Z441 65),Z5276,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1751,(R (R Z5761 u39 39) u103 103),Z1751,Z1751⟩,⟨(R u113 Z2552 113),Z6950,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3498⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5476,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1924,Z5861,Z1924,Z1924⟩,⟨Z2749,Z7139,Z2749,Z2749⟩,Z3866⟩,⟨⟨(R u88 Z1180 88),Z5574,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2170,Z6242,Z2170,Z2170⟩,⟨(R u113 Z2933 113),Z7364,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4510⟩⟩,⟨⟨⟨(R u8 Z148 8),Z5213,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u84 (R u76 Z1459 76) 84),Z5697,(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨Z2382,(R (R Z6763 u64 64) u128 128),Z2382,Z2382⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7738,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z536 u12 12),Z5296,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1800,(R (R Z5789 u39 39) u103 103),Z1800,Z1800⟩,⟨(R u49 Z2590 49),(R (R Z7026 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3620⟩,⟨⟨(R Z959 u20 20),Z5502,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1964,Z5992,Z1964,Z1964⟩,⟨Z2777,Z7182,Z2777,Z2777⟩,Z4220⟩,⟨⟨(R u88 (R u84 Z1245 84) 88),Z5596,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨(R u44 Z2199 44),Z6406,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2982,(R (R Z7394 u64 64) u128 128),Z2982,Z2982⟩,(R (R Z4560 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4591 u39 39) u103 103),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1292 93),Z5601,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2232,Z6418,Z2232,Z2232⟩,⟨Z2987,Z7493,Z2987,Z2987⟩⟩,⟨⟨(R u84 Z177 84),Z5219,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u93 Z1493 93),Z5707,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2411 109),Z6801,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R (R Z3183 u30 30) u61 61),Z7756,(R (R Z3183 u30 30) u61 61),(R (R Z3183 u30 30) u61 61)⟩⟩,⟨⟨(R u76 Z544 76),Z5302,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1815,(R (R Z5794 u39 39) u103 103),Z1815,Z1815⟩,⟨(R u113 Z2605 113),Z7040,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3642⟩,⟨⟨(R u84 Z971 84),(R (R Z5513 u39 39) u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1969,Z6012,Z1969,Z1969⟩,⟨Z2782,Z7248,Z2782,Z2782⟩,Z4231⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4622 u39 39) u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1356,(R (R Z5628 u39 39) u103 103),Z1356,Z1356⟩,⟨(R u44 Z2253 44),Z6524,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3029,Z7580,Z3029,Z3029⟩⟩,⟨⟨Z292,Z5238,Z292,Z292⟩,⟨(R u31 (R u29 Z1557 29) 31),Z5724,(R u31 (R u29 Z1557 29) 31),(R u31 (R u29 Z1557 29) 31)⟩,⟨(R u113 Z2507 113),Z6853,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3326,(R (R Z7795 u64 64) u128 128),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z599 76),Z5428,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u44 Z1832 44),(R (R Z5823 u39 39) u103 103),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2659,Z7082,Z2659,Z2659⟩,Z3756⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),Z5537,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R u8 Z2050 8),Z6080,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R Z2836 u103 103),Z7315,(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z4344⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4647 u39 39) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1402,Z5654,Z1402,Z1402⟩,⟨(R u109 Z2318 109),Z6608,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3048,Z7607,Z3048,Z3048⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z5260 u39 39) u103 103),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5743,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),Z6891,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3451,(R (R Z7850 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨(R u80 Z759 80),Z5454,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1863,Z5844,Z1863,Z1863⟩,⟨Z2681,Z7119,Z2681,Z2681⟩,Z3823⟩,⟨⟨(R u88 Z1132 88),(R (R Z5561 u39 39) u103 103),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u109 Z2121 109),Z6182,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u88 Z2876 88),Z7345,(R u88 Z2876 88),(R u88 Z2876 88)⟩,(R (R Z4438 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4700,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1443,(R (R Z5680 u39 39) u103 103),Z1443,Z1443⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6704,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3082,Z7706,Z3082,Z3082⟩⟩,⟨⟨Z459,Z5284,Z459,Z459⟩,⟨Z1758,(R (R Z5766 u39 39) u103 103),Z1758,Z1758⟩,⟨(R u113 Z2557 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3528⟩,⟨⟨(R Z907 u20 20),(R (R Z5482 u39 39) u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1943,Z5869,Z1943,Z1943⟩,⟨Z2763,Z7148,Z2763,Z2763⟩,Z3876⟩,⟨⟨Z1193,Z5579,Z1193,Z1193⟩,⟨Z2181,Z6262,Z2181,Z2181⟩,⟨Z2952,(R (R Z7369 u64 64) u128 128),Z2952,Z2952⟩,(R (R Z4523 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4599,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1321,Z5606,Z1321,Z1321⟩,⟨(R Z2236 u108 108),Z6436,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2991,Z7522,Z2991,Z2991⟩⟩,⟨⟨Z194,Z5223,Z194,Z194⟩,⟨(R u93 Z1497 93),Z5711,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2424 109),(R (R Z6817 u64 64) u128 128),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3207 u128 128),(R (R Z7767 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u76 Z548 76),Z5309,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u44 Z1820 44),Z5801,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2615 113),Z7047,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3651⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z5521,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1974,(R (R Z6026 u64 64) u128 128),Z1974,Z1974⟩,⟨Z2786,Z7259,Z2786,Z2786⟩,Z4248⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4627 u39 39) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1360,Z5633,Z1360,Z1360⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6548,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3033,Z7591,Z3033,Z3033⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z5243,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u31 (R u29 Z1567 29) 31),(R (R Z5728 u39 39) u103 103),(R u31 (R u29 Z1567 29) 31),(R u31 (R u29 Z1567 29) 31)⟩,⟨(R u113 Z2511 113),Z6860,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3339,(R (R Z7807 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z5433,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u44 Z1836 44),(R (R Z5827 u39 39) u103 103),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u84 Z2663 84),Z7087,(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3762⟩,⟨⟨(R u93 Z1070 93),Z5544,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2070,(R (R Z6098 u64 64) u128 128),Z2070,Z2070⟩,⟨Z2840,Z7321,Z2840,Z2840⟩,Z4358⟩⟩,⟨⟨⟨Z87,Z4659,Z87,Z87⟩,⟨(R Z1409 u95 95),Z5660,(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u109 Z2322 109),Z6656,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3052,(R (R Z7611 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z5268,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1723,Z5748,Z1723,Z1723⟩,⟨(R u49 Z2529 49),Z6904,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3456⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5462,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R Z1868 u108 108),Z5848,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2714 113),(R (R Z7127 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3831⟩,⟨⟨(R u88 Z1137 88),(R (R Z5565 u39 39) u103 103),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2146,Z6204,Z2146,Z2146⟩,⟨(R u88 Z2885 88),Z7353,(R u88 Z2885 88),(R u88 Z2885 88)⟩,Z4479⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4718,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u76 Z1449 76),(R (R Z5684 u39 39) u103 103),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2356 109),Z6720,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3100 u128 128),Z7721,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z5288 u39 39) u103 103),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1762,Z5773,Z1762,Z1762⟩,⟨(R u49 Z2577 49),Z6998,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3581⟩,⟨⟨(R u84 Z923 84),(R (R Z5486 u39 39) u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1953,Z5954,Z1953,Z1953⟩,⟨Z2770,(R (R Z7166 u64 64) u128 128),Z2770,Z2770⟩,Z3880⟩,⟨⟨(R u88 Z1231 88),Z5586,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R Z2185 u108 108),Z6284,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2965,Z7374,Z2965,Z2965⟩,Z4538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4606,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1330 u25 25) u30 30),Z5614,(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,⟨(R Z2240 u108 108),(R (R Z6448 u64 64) u128 128),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2996,Z7534,Z2996,Z2996⟩⟩,⟨⟨(R u65 Z233 65),Z5228,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1530 93),Z5715,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2476 80),Z6839,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R (R Z3259 u95 95) u128 128),Z7773,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨Z556,Z5418,Z556,Z556⟩,⟨Z1824,Z5810,Z1824,Z1824⟩,⟨Z2628,Z7058,Z2628,Z2628⟩,Z3715⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),Z5526,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z2041,Z6036,Z2041,Z2041⟩,⟨Z2815,(R (R Z7282 u64 64) u128 128),Z2815,Z2815⟩,Z4318⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4632 u39 39) u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1369,Z5638,Z1369,Z1369⟩,⟨(R u44 (R Z2268 u12 12) 44),(R (R Z6568 u64 64) u128 128),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3038,(R (R Z7596 u64 64) u128 128),Z3038,Z3038⟩⟩,⟨⟨(R u8 Z308 8),Z5247,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),Z5732,(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2515 113),Z6875,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3357,(R (R Z7817 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z5442,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨Z1847,(R (R Z5832 u39 39) u103 103),Z1847,Z1847⟩,⟨Z2668,Z7097,Z2668,Z2668⟩,Z3774⟩,⟨⟨(R u93 Z1083 93),(R (R Z5551 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6120,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7326,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z4370⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4672,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1414,Z5667,Z1414,Z1414⟩,⟨(R u109 Z2326 109),(R (R Z6670 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u44 Z3060 44),(R (R Z7631 u64 64) u128 128),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u1 Z408 1),Z5273,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1737,(R (R Z5753 u39 39) u103 103),Z1737,Z1737⟩,⟨(R u113 Z2549 113),Z6913,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3493⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5466,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1906 109),Z5853,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,Z7135,Z2734,Z2734⟩,Z3855⟩,⟨⟨Z1167,Z5571,Z1167,Z1167⟩,⟨(R u44 Z2152 44),Z6228,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u113 Z2921 113),Z7359,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4491⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5208,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u76 Z1455 76),Z5691,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2361 109),Z6737,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3104 u108 108) u128 128),(R (R Z7731 u64 64) u128 128),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R u76 Z501 76),Z5292,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R Z1788 u39 39),Z5786,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2587 49),(R (R Z7008 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3615⟩,⟨⟨Z934,Z5494,Z934,Z934⟩,⟨Z1961,Z5968,Z1961,Z1961⟩,⟨Z2774,Z7174,Z2774,Z2774⟩,Z4210⟩,⟨⟨(R u88 (R u84 Z1238 84) 88),Z5592,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z2189,Z6350,Z2189,Z2189⟩,⟨Z2976,Z7386,Z2976,Z2976⟩,Z4555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4615,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1351,Z5624,Z1351,Z1351⟩,⟨(R u44 Z2245 44),Z6510,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3012,(R (R Z7556 u64 64) u128 128),Z3012,Z3012⟩⟩,⟨⟨(R u14 (R u8 Z262 8) 14),Z5233,(R u14 (R u8 Z262 8) 14),(R u14 (R u8 Z262 8) 14)⟩,⟨(R Z1552 u78 78),Z5719,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2494 49),Z6845,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3317,(R (R Z7786 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z593 76),Z5424,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1828,(R (R Z5819 u39 39) u103 103),Z1828,Z1828⟩,⟨(R Z2651 u20 20),Z7063,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3733⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),Z5530,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R u8 Z2046 8),Z6066,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2822,Z7310,Z2822,Z2822⟩,Z4334⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4640 u39 39) u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1394,Z5649,Z1394,Z1394⟩,⟨(R u109 Z2314 109),Z6596,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3044,Z7601,Z3044,Z3044⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5254,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5737,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),(R (R Z6883 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3413,Z7840,Z3413,Z3413⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u30 30),Z5448,(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R u14 (R Z696 u13 13) 14) u30 30)⟩,⟨Z1854,(R (R Z5836 u39 39) u103 103),Z1854,Z1854⟩,⟨(R u84 Z2672 84),Z7102,(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3799⟩,⟨⟨Z1114,Z5556,Z1114,Z1114⟩,⟨(R u45 Z2084 45),Z6164,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2869,Z7330,Z2869,Z2869⟩,Z4420⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4688,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1437 u12 12) u20 20),Z5673,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u45 Z2331 45),(R (R Z6686 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3067,Z7697,Z3067,Z3067⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5277 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1752,(R (R Z5762 u39 39) u103 103),Z1752,Z1752⟩,⟨(R u113 Z2553 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3500⟩,⟨⟨Z883,Z5478,Z883,Z883⟩,⟨Z1934,Z5863,Z1934,Z1934⟩,⟨Z2750,Z7140,Z2750,Z2750⟩,Z3868⟩,⟨⟨(R u88 Z1181 88),Z5575,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2171,Z6244,Z2171,Z2171⟩,⟨(R u113 Z2934 113),Z7365,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4518⟩⟩,⟨⟨⟨(R u8 Z154 8),(R (R Z5214 u39 39) u103 103),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨(R u93 Z1485 93),Z5698,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),Z6766,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7740 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z539 76),Z5297,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1811,(R (R Z5790 u39 39) u103 103),Z1811,Z1811⟩,⟨(R u49 Z2591 49),(R (R Z7030 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3633⟩,⟨⟨(R Z960 u20 20),Z5503,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1965,Z5996,Z1965,Z1965⟩,⟨Z2778,(R (R Z7187 u64 64) u128 128),Z2778,Z2778⟩,(R (R Z4222 u39 39) u103 103)⟩,⟨⟨(R u88 (R Z1251 u72 72) 88),Z5597,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z2209,Z6408,Z2209,Z2209⟩,⟨Z2983,Z7395,Z2983,Z2983⟩,Z4563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4592 u39 39) u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u93 Z1293 93),Z5603,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2233,Z6420,Z2233,Z2233⟩,⟨Z2988,(R (R Z7500 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z5220,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u93 Z1494 93),Z5708,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2412 109),(R (R Z6805 u64 64) u128 128),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3202,(R (R Z7758 u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R u76 Z545 76),Z5303,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R Z1817 u103 103),(R (R Z5795 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2612 113),Z7043,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3644⟩,⟨⟨Z979,Z5516,Z979,Z979⟩,⟨Z1971,Z6016,Z1971,Z1971⟩,⟨Z2783,Z7251,Z2783,Z2783⟩,Z4238⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4623 u39 39) u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1357,(R (R Z5629 u39 39) u103 103),Z1357,Z1357⟩,⟨(R u44 Z2254 44),Z6528,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3030,(R (R Z7587 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z5239 u39 39) u103 103),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u31 (R u29 Z1564 29) 31),(R (R Z5725 u39 39) u103 103),(R u31 (R u29 Z1564 29) 31),(R u31 (R u29 Z1564 29) 31)⟩,⟨(R u113 Z2508 113),(R (R Z6855 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3328,(R (R Z7796 u64 64) u128 128),Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5429,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u44 Z1833 44),(R (R Z5824 u39 39) u103 103),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2660,Z7084,Z2660,Z2660⟩,Z3758⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),Z5540,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R Z2051 u39 39),Z6084,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z2837 u103 103),Z7316,(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z4350⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4648 u39 39) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1406,(R (R Z5655 u39 39) u103 103),Z1406,Z1406⟩,⟨(R u109 Z2319 109),Z6612,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3049,Z7608,Z3049,Z3049⟩⟩,⟨⟨(R u8 Z357 8),Z5261,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5744,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2525 49),Z6892,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3452,(R (R Z7852 u64 64) u128 128),Z3452,Z3452⟩⟩,⟨⟨(R Z776 u95 95),Z5455,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R Z1865 u108 108),Z5845,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2682 49),Z7120,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3827⟩,⟨⟨(R u88 Z1133 88),(R (R Z5562 u39 39) u103 103),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 Z2122 109),Z6184,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2878,Z7347,Z2878,Z2878⟩,Z4452⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4704,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1446,(R (R Z5681 u39 39) u103 103),Z1446,Z1446⟩,⟨(R u45 Z2337 45),(R (R Z6706 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3087,Z7709,Z3087,Z3087⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z5285 u39 39) u103 103),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1759,(R (R Z5767 u39 39) u103 103),Z1759,Z1759⟩,⟨(R u113 Z2558 113),Z6992,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3531⟩,⟨⟨Z908,(R (R Z5483 u39 39) u103 103),Z908,Z908⟩,⟨Z1946,Z5870,Z1946,Z1946⟩,⟨Z2764,Z7150,Z2764,Z2764⟩,Z3877⟩,⟨⟨(R Z1200 u95 95),Z5580,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2182,Z6264,Z2182,Z2182⟩,⟨Z2958,Z7371,Z2958,Z2958⟩,(R (R Z4524 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4600,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1322,Z5607,Z1322,Z1322⟩,⟨(R Z2237 u108 108),Z6440,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2993,(R (R Z7530 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R u65 Z221 65),Z5225,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1498 93),Z5712,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2435,Z6829,Z2435,Z2435⟩,⟨(R Z3208 u128 128),(R (R Z7768 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z550,Z5310,Z550,Z550⟩,⟨Z1821,Z5802,Z1821,Z1821⟩,⟨(R u113 Z2616 113),Z7054,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3675⟩,⟨⟨(R u84 Z1018 84),Z5522,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1975,(R (R Z6028 u64 64) u128 128),Z1975,Z1975⟩,⟨Z2787,(R (R Z7264 u64 64) u128 128),Z2787,Z2787⟩,Z4252⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4628 u39 39) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u31 Z1365 31),Z5634,(R u31 Z1365 31),(R u31 Z1365 31)⟩,⟨(R u44 (R Z2265 u12 12) 44),Z6552,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z3034,Z7592,Z3034,Z3034⟩⟩,⟨⟨(R Z298 u78 78),Z5244,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u31 (R u29 Z1568 29) 31),(R (R Z5729 u39 39) u103 103),(R u31 (R u29 Z1568 29) 31),(R u31 (R u29 Z1568 29) 31)⟩,⟨(R u113 Z2512 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3351,(R (R Z7811 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5435 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1837,(R (R Z5828 u39 39) u103 103),Z1837,Z1837⟩,⟨(R u84 Z2664 84),Z7089,(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3763⟩,⟨⟨(R u93 Z1076 93),Z5545,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2073,(R (R Z6100 u64 64) u128 128),Z2073,Z2073⟩,⟨Z2841,Z7322,Z2841,Z2841⟩,Z4364⟩⟩,⟨⟨⟨Z88,Z4660,Z88,Z88⟩,⟨(R Z1411 u95 95),Z5661,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u109 Z2323 109),Z6660,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3054,Z7618,Z3054,Z3054⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R (R Z5269 u39 39) u103 103),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1734,Z5750,Z1734,Z1734⟩,⟨(R u49 Z2530 49),Z6907,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3458⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z5463,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R Z1869 u108 108),Z5850,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2719 113),Z7128,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3843⟩,⟨⟨Z1140,Z5566,Z1140,Z1140⟩,⟨(R u44 Z2147 44),Z6212,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z2887 u128 128),Z7354,(R Z2887 u128 128),(R Z2887 u128 128)⟩,(R (R Z4482 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4724,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u76 Z1451 76),(R (R Z5685 u39 39) u103 103),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2357 109),Z6722,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R Z7722 u64 64) u128 128),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z495,(R (R Z5289 u39 39) u103 103),Z495,Z495⟩,⟨Z1763,Z5775,Z1763,Z1763⟩,⟨(R u49 Z2578 49),(R (R Z7000 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3582⟩,⟨⟨(R u84 Z924 84),(R (R Z5487 u39 39) u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1956,Z5958,Z1956,Z1956⟩,⟨Z2771,Z7168,Z2771,Z2771⟩,Z3881⟩,⟨⟨(R u88 (R u84 Z1232 84) 88),Z5588,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨(R Z2186 u108 108),Z6288,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2970,Z7375,Z2970,Z2970⟩,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4607,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1341,Z5616,Z1341,Z1341⟩,⟨Z2241,Z6494,Z2241,Z2241⟩,⟨Z2997,Z7537,Z2997,Z2997⟩⟩,⟨⟨Z244,Z5229,Z244,Z244⟩,⟨(R u93 Z1531 93),Z5716,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6840,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R (R Z3260 u95 95) u128 128),Z7774,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z557,Z5419,Z557,Z557⟩,⟨Z1825,Z5815,Z1825,Z1825⟩,⟨Z2645,Z7059,Z2645,Z2645⟩,Z3725⟩,⟨⟨(R u84 Z1023 84),Z5527,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u8 Z2043 8),Z6046,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2817,(R (R Z7291 u64 64) u128 128),Z2817,Z2817⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4634 u39 39) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1370,Z5643,Z1370,Z1370⟩,⟨(R u45 Z2303 45),Z6580,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3041,Z7597,Z3041,Z3041⟩⟩,⟨⟨Z340,Z5249,Z340,Z340⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5733,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u113 Z2516 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3359,Z7834,Z3359,Z3359⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5444,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1848,(R (R Z5833 u39 39) u103 103),Z1848,Z1848⟩,⟨(R u84 Z2669 84),Z7098,(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3793⟩,⟨⟨(R u93 Z1088 93),Z5552,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R Z2081 u72 72) u103 103),Z6136,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R (R Z2865 u24 24) u64 64),Z7327,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z4387⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4676,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1417,Z5669,Z1417,Z1417⟩,⟨(R u109 Z2328 109),(R (R Z6672 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3061,Z7689,Z3061,Z3061⟩⟩,⟨⟨(R u65 Z434 65),Z5274,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1749,Z5754,Z1749,Z1749⟩,⟨(R u113 Z2550 113),Z6918,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5473 u39 39) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1917 109),Z5854,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2743,(R (R Z7136 u64 64) u128 128),Z2743,Z2743⟩,Z3857⟩,⟨⟨(R u88 Z1175 88),Z5572,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2156,(R (R Z6232 u64 64) u128 128),Z2156,Z2156⟩,⟨(R u113 Z2927 113),(R (R Z7361 u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4498⟩⟩,⟨⟨⟨Z139,Z5209,Z139,Z139⟩,⟨(R u84 (R u76 Z1456 76) 84),Z5692,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u109 Z2363 109),(R (R Z6747 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7733,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z510 u78 78),Z5294,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1789,Z5787,Z1789,Z1789⟩,⟨(R u49 Z2588 49),Z7010,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3617⟩,⟨⟨(R Z957 u20 20),Z5498,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1962,Z5980,Z1962,Z1962⟩,⟨Z2775,Z7175,Z2775,Z2775⟩,Z4215⟩,⟨⟨(R u88 (R u84 Z1240 84) 88),Z5593,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨(R u44 Z2197 44),(R (R Z6398 u64 64) u128 128),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2978,(R (R Z7387 u64 64) u128 128),Z2978,Z2978⟩,Z4556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4616,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1353,(R (R Z5625 u39 39) u103 103),Z1353,Z1353⟩,⟨(R u44 Z2247 44),Z6512,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3023,(R (R Z7563 u64 64) u128 128),Z3023,Z3023⟩⟩,⟨⟨(R u8 Z263 8),Z5234,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u31 (R u29 Z1554 29) 31),Z5721,(R u31 (R u29 Z1554 29) 31),(R u31 (R u29 Z1554 29) 31)⟩,⟨(R u49 Z2496 49),(R (R Z6847 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3318,(R (R Z7790 u64 64) u128 128),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z594 76),Z5425,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u44 Z1829 44),(R (R Z5820 u39 39) u103 103),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2652 u20 20),Z7064,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3735⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),Z5531,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z2047,Z6068,Z2047,Z2047⟩,⟨Z2828,Z7311,Z2828,Z2828⟩,Z4335⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4642 u39 39) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1395,Z5651,Z1395,Z1395⟩,⟨(R u109 Z2315 109),(R (R Z6598 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3045,Z7603,Z3045,Z3045⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5256,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5739,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2521 113),Z6884,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3417,(R (R Z7841 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨Z724,Z5449,Z724,Z724⟩,⟨Z1856,(R (R Z5837 u39 39) u103 103),Z1856,Z1856⟩,⟨(R u84 Z2673 84),Z7103,(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3800⟩,⟨⟨(R (R (R Z1116 u21 21) u24 24) u30 30),Z5558,(R (R (R Z1116 u21 21) u24 24) u30 30),(R (R (R Z1116 u21 21) u24 24) u30 30)⟩,⟨(R u109 Z2110 109),(R (R Z6166 u64 64) u128 128),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u88 Z2870 88),(R (R Z7331 u64 64) u128 128),(R u88 Z2870 88),(R u88 Z2870 88)⟩,Z4422⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4692,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1438 u12 12) u20 20),Z5674,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u45 Z2332 45),(R (R Z6688 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u44 Z3068 44),Z7699,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u65 Z447 65),Z5279,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1753,(R (R Z5763 u39 39) u103 103),Z1753,Z1753⟩,⟨(R u113 Z2554 113),Z6963,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3503⟩,⟨⟨Z900,Z5479,Z900,Z900⟩,⟨Z1936,Z5865,Z1936,Z1936⟩,⟨Z2754,Z7141,Z2754,Z2754⟩,Z3873⟩,⟨⟨(R u88 Z1184 88),Z5576,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2172,Z6252,Z2172,Z2172⟩,⟨(R u113 Z2939 113),Z7366,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4519⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z5215,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u93 Z1486 93),Z5701,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2385 45),Z6770,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3158,Z7742,Z3158,Z3158⟩⟩,⟨⟨(R u76 Z541 76),Z5298,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R Z1812 u103 103),(R (R Z5791 u39 39) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2602 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3637⟩,⟨⟨(R u84 Z967 84),Z5507,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1966,Z5998,Z1966,Z1966⟩,⟨Z2779,Z7206,Z2779,Z2779⟩,(R (R Z4223 u39 39) u103 103)⟩,⟨⟨(R u93 Z1281 93),Z5598,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2229,Z6412,Z2229,Z2229⟩,⟨Z2984,(R (R Z7396 u64 64) u128 128),Z2984,Z2984⟩,Z4570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4595,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1304,Z5604,Z1304,Z1304⟩,⟨Z2234,Z6428,Z2234,Z2234⟩,⟨Z2989,Z7513,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z182 76),Z5221,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u93 Z1495 93),(R (R Z5709 u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2420 109),Z6809,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3205 u128 128),(R (R Z7762 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u76 Z546 76),Z5307,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1818,Z5799,Z1818,Z1818⟩,⟨(R u113 Z2613 113),Z7044,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3647⟩,⟨⟨Z980,Z5519,Z980,Z980⟩,⟨Z1972,Z6020,Z1972,Z1972⟩,⟨Z2784,(R (R Z7256 u64 64) u128 128),Z2784,Z2784⟩,Z4243⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4624 u39 39) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1358,(R (R Z5630 u39 39) u103 103),Z1358,Z1358⟩,⟨(R u44 Z2256 44),(R (R Z6532 u64 64) u128 128),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3031,Z7588,Z3031,Z3031⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z5240,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u31 (R u29 Z1565 29) 31),(R (R Z5726 u39 39) u103 103),(R u31 (R u29 Z1565 29) 31),(R u31 (R u29 Z1565 29) 31)⟩,⟨(R u113 Z2509 113),Z6857,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3335,Z7803,Z3335,Z3335⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z5430,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1834,(R (R Z5825 u39 39) u103 103),Z1834,Z1834⟩,⟨(R u84 Z2661 84),Z7085,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3759⟩,⟨⟨(R u84 Z1035 84),Z5541,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z2067,Z6092,Z2067,Z2067⟩,⟨(R Z2838 u103 103),Z7318,(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z4352⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4652,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1407 u95 95),Z5656,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u109 Z2320 109),(R (R Z6626 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3050,Z7609,Z3050,Z3050⟩⟩,⟨⟨(R u8 Z360 8),Z5266,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5746,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2526 49),Z6895,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3454⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5456 u39 39) u103 103),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R Z1866 u108 108),Z5846,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2708 113),Z7122,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3829⟩,⟨⟨(R u88 Z1134 88),(R (R Z5563 u39 39) u103 103),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2133,Z6190,Z2133,Z2133⟩,⟨(R u88 Z2879 88),Z7351,(R u88 Z2879 88),(R u88 Z2879 88)⟩,Z4458⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4715,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 (R u76 Z1447 76) 84),(R (R Z5682 u39 39) u103 103),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6708 u64 64) u128 128),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3093,(R (R Z7711 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z5286 u39 39) u103 103),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1760,Z5768,Z1760,Z1760⟩,⟨Z2575,Z6993,Z2575,Z2575⟩,Z3534⟩,⟨⟨(R u84 Z920 84),(R (R Z5484 u39 39) u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1948,Z5871,Z1948,Z1948⟩,⟨Z2768,(R (R Z7151 u64 64) u128 128),Z2768,Z2768⟩,Z3878⟩,⟨⟨(R u88 (R u84 Z1228 84) 88),Z5582,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨(R Z2183 u108 108),Z6272,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2959,Z7372,Z2959,Z2959⟩,Z4527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4602,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1323,(R (R Z5609 u39 39) u103 103),Z1323,Z1323⟩,⟨(R Z2238 u108 108),Z6444,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2994,Z7531,Z2994,Z2994⟩⟩,⟨⟨(R u65 Z227 65),Z5226,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u93 Z1499 93) u95 95),Z5713,(R (R u93 Z1499 93) u95 95),(R (R u93 Z1499 93) u95 95)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6831,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3209,Z7770,Z3209,Z3209⟩⟩,⟨⟨Z551,Z5311,Z551,Z551⟩,⟨Z1822,Z5803,Z1822,Z1822⟩,⟨(R u113 Z2617 113),Z7055,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3679⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R (R Z5524 u39 39) u103 103),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1976,Z6030,Z1976,Z1976⟩,⟨Z2796,(R (R Z7271 u64 64) u128 128),Z2796,Z2796⟩,Z4314⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4630 u39 39) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u31 Z1366 31),Z5635,(R u31 Z1366 31),(R u31 Z1366 31)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6564,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3035,Z7593,Z3035,Z3035⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z5245,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u31 (R u29 Z1569 29) 31),(R (R Z5730 u39 39) u103 103),(R u31 (R u29 Z1569 29) 31),(R u31 (R u29 Z1569 29) 31)⟩,⟨(R u113 Z2513 113),Z6869,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3352,(R (R Z7814 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5436,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u44 Z1838 44),(R (R Z5829 u39 39) u103 103),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2665,Z7093,Z2665,Z2665⟩,Z3764⟩,⟨⟨(R u93 Z1077 93),Z5547,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6104,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2846,Z7323,Z2846,Z2846⟩,Z4366⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4664,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1412 u95 95),(R (R Z5664 u39 39) u103 103),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u109 Z2324 109),Z6664,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u44 Z3055 44),(R (R Z7622 u64 64) u128 128),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z5270,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1735,Z5751,Z1735,Z1735⟩,⟨(R u49 Z2531 49),Z6911,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3488⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5464,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1870 u108 108),Z5851,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2720 113),Z7131,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3847⟩,⟨⟨Z1146,Z5568,Z1146,Z1146⟩,⟨(R u44 Z2150 44),Z6216,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2893,Z7356,Z2893,Z2893⟩,(R (R Z4483 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4728,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 (R u76 Z1453 76) 84),(R (R Z5686 u39 39) u103 103),(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u109 Z2358 109),Z6723,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3102 u108 108),(R (R Z7729 u64 64) u128 128),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z5290 u39 39) u103 103),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1765,Z5776,Z1765,Z1765⟩,⟨(R u49 Z2579 49),Z7001,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3585⟩,⟨⟨Z926,Z5489,Z926,Z926⟩,⟨Z1957,Z5960,Z1957,Z1957⟩,⟨Z2772,(R (R Z7169 u64 64) u128 128),Z2772,Z2772⟩,Z4202⟩,⟨⟨(R u88 (R u84 Z1234 84) 88),Z5589,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z2187,(R (R Z6290 u64 64) u128 128),Z2187,Z2187⟩,⟨Z2973,(R (R Z7376 u64 64) u128 128),Z2973,Z2973⟩,Z4550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4608,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1342,Z5618,Z1342,Z1342⟩,⟨(R u44 Z2243 44),Z6496,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2998,(R (R Z7538 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨Z247,Z5231,Z247,Z247⟩,⟨(R u93 Z1533 93),(R (R Z5717 u39 39) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2490 49),Z6842,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3261 u95 95) u128 128),(R (R Z7775 u64 64) u128 128),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z564,Z5420,Z564,Z564⟩,⟨(R u44 Z1826 44),Z5816,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2649,Z7060,Z2649,Z2649⟩,Z3726⟩,⟨⟨(R u84 Z1025 84),Z5528,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z2044,Z6052,Z2044,Z2044⟩,⟨Z2818,Z7307,Z2818,Z2818⟩,Z4326⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4636 u39 39) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1380,Z5644,Z1380,Z1380⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6584,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3042,Z7599,Z3042,Z3042⟩⟩,⟨⟨Z343,Z5251,Z343,Z343⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5735,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u113 Z2517 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3393,(R (R Z7836 u64 64) u128 128),Z3393,Z3393⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R Z5446 u39 39) u103 103),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨Z1850,(R (R Z5834 u39 39) u103 103),Z1850,Z1850⟩,⟨(R u84 Z2670 84),Z7099,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3794⟩,⟨⟨Z1091,Z5553,Z1091,Z1091⟩,⟨(R Z2082 u72 72),Z6138,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7328,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,(R (R Z4390 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4680,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1420,Z5671,Z1420,Z1420⟩,⟨Z2329,Z6676,Z2329,Z2329⟩,⟨(R u44 Z3062 44),Z7691,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u65 Z440 65),Z5275,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1750,Z5760,Z1750,Z1750⟩,⟨(R u113 Z2551 113),(R (R Z6931 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3496⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5475,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1920 u103 103),Z5859,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2748,Z7137,Z2748,Z2748⟩,Z3861⟩,⟨⟨(R u88 Z1177 88),Z5573,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z2161,Z6238,Z2161,Z2161⟩,⟨(R u113 Z2928 113),Z7362,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4506⟩⟩,⟨⟨⟨Z141,Z5212,Z141,Z141⟩,⟨(R u76 Z1458 76),Z5695,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R Z2381 u78 78),Z6759,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7735,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z531,Z5295,Z531,Z531⟩,⟨Z1799,Z5788,Z1799,Z1799⟩,⟨(R u49 Z2589 49),(R (R Z7015 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3619⟩,⟨⟨(R Z958 u20 20),Z5500,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1963,Z5988,Z1963,Z1963⟩,⟨Z2776,Z7180,Z2776,Z2776⟩,Z4219⟩,⟨⟨(R u88 Z1242 88),Z5594,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u44 Z2198 44),(R (R Z6400 u64 64) u128 128),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2979,(R (R Z7391 u64 64) u128 128),Z2979,Z2979⟩,(R (R Z4558 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4618,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1354,(R (R Z5626 u39 39) u103 103),Z1354,Z1354⟩,⟨(R u44 Z2248 44),Z6516,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3026,Z7578,Z3026,Z3026⟩⟩,⟨⟨(R u14 Z267 14),Z5236,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u31 (R u29 Z1555 29) 31),Z5722,(R u31 (R u29 Z1555 29) 31),(R u31 (R u29 Z1555 29) 31)⟩,⟨(R u49 Z2505 49),Z6848,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3320,(R (R Z7793 u64 64) u128 128),Z3320,Z3320⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5426,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1830,(R (R Z5821 u39 39) u103 103),Z1830,Z1830⟩,⟨(R Z2653 u20 20),Z7066,(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3739⟩,⟨⟨(R u84 Z1031 84),(R (R Z5534 u39 39) u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u8 Z2048 8),Z6070,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2831,Z7312,Z2831,Z2831⟩,Z4336⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4643 u39 39) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1396,Z5652,Z1396,Z1396⟩,⟨(R u109 Z2316 109),(R (R Z6600 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3046,(R (R Z7604 u64 64) u128 128),Z3046,Z3046⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5257,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5740,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,Z6885,Z2522,Z2522⟩,⟨Z3422,(R (R Z7842 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R u80 Z755 80),Z5451,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1857,Z5841,Z1857,Z1857⟩,⟨(R u84 Z2674 84),Z7105,(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3811⟩,⟨⟨(R (R (R Z1119 u21 21) u24 24) u30 30),(R (R Z5559 u39 39) u103 103),(R (R (R Z1119 u21 21) u24 24) u30 30),(R (R (R Z1119 u21 21) u24 24) u30 30)⟩,⟨(R u109 Z2115 109),(R (R Z6168 u64 64) u128 128),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2872,Z7343,Z2872,Z2872⟩,Z4430⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4694,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1439 u12 12) u20 20),Z5676,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6696,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u44 Z3072 44),Z7703,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u65 Z452 65),Z5282,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1755,(R (R Z5764 u39 39) u103 103),Z1755,Z1755⟩,⟨(R u113 Z2555 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3505⟩,⟨⟨Z901,Z5480,Z901,Z901⟩,⟨Z1937,Z5866,Z1937,Z1937⟩,⟨Z2757,Z7143,Z2757,Z2757⟩,Z3874⟩,⟨⟨Z1186,Z5577,Z1186,Z1186⟩,⟨Z2179,Z6256,Z2179,Z2179⟩,⟨Z2942,Z7367,Z2942,Z2942⟩,Z4520⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z5216,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R u93 Z1487 93),Z5705,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2386 45),Z6774,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R (R (R Z3181 u30 30) u61 61) u64 64),Z7745,(R (R (R Z3181 u30 30) u61 61) u64 64),(R (R (R Z3181 u30 30) u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z542 76),Z5299,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R Z1813 u103 103),(R (R Z5792 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2603 113),(R (R Z7035 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3639⟩,⟨⟨(R u84 Z968 84),Z5508,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1967,Z6006,Z1967,Z1967⟩,⟨Z2780,Z7219,Z2780,Z2780⟩,(R (R Z4224 u39 39) u103 103)⟩,⟨⟨(R u93 Z1286 93),Z5599,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2230,Z6414,Z2230,Z2230⟩,⟨Z2985,(R (R Z7397 u64 64) u128 128),Z2985,Z2985⟩,Z4583⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26350 ok26350)
