import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s37742 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17248919741) (lf 9076734940747651481668) (lf 57349)) (node (lf 7895918115861830975622) (lf 86865915412510) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772698647) (lf 819741997895434270) (lf 31339772698647) (lf 31339772698647)) (node (lf 1712329) (lf 8781587004781436207116) (lf 1712329) (lf 1712329))) (node (node (lf 22541129293831) (lf 3227941) (lf 22541129293831) (lf 22541129293831)) (node (lf 87421510402190) (lf 117653516058659) (lf 87421510402190) (lf 87421510402190)) (node (lf 1548443) (lf 900818886352961588) (lf 1548443) (lf 1548443)) (node (lf 14564384921) (lf 8560226080294565445652) (lf 14564384921) (lf 14564384921))) (node (node (lf 112710479093899) (lf 3375437) (lf 112710479093899) (lf 112710479093899)) (node (lf 101716168335525) (lf 819734301314039824) (lf 101716168335525) (lf 101716168335525)) (node (lf 12027736550504451858498) (lf 1044925283906158628) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443547813) (lf 114362363281476) (lf 16443547813) (lf 16443547813))) (node (node (lf 1543675923) (lf 702640711203520528) (lf 1543675923) (lf 1543675923)) (node (lf 12819226767) (lf 7896125281440327368728) (lf 12819226767) (lf 12819226767)) (node (lf 8560262138234951729288) (lf 1153022668803866632) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 909415) (lf 8707755005684329529380) (lf 909415) (lf 909415)))) (node (node (node (lf 1335443) (lf 3227907) (lf 9002983994349209714758) (lf 1335443)) (node (lf 10330428896601853558792) (lf 900812289283219496) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 135802102669463) (lf 7379481348182792060968) (lf 135802102669463) (lf 135802102669463)) (node (lf 7852466245) (lf 127552879132686) (lf 7852466245) (lf 7852466245))) (node (node (lf 110510650499207) (lf 3457325) (lf 110510650499207) (lf 110510650499207)) (node (lf 55528894341157) (lf 6715299469142098378768) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685058205) (lf 738675560167014408) (lf 12685058205) (lf 12685058205)) (node (lf 761933) (lf 134150485868566) (lf 761933) (lf 761933))) (node (node (lf 7527046286980775231620) (lf 3359067) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 15637749897) (lf 702645109048705048) (lf 15637749897) (lf 15637749897)) (node (lf 48933166964805) (lf 1044943975603830854) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577847527) (lf 118761215164496) (lf 16577847527) (lf 16577847527))) (node (node (lf 1946361877) (lf 734173610880778264) (lf 1946361877) (lf 1946361877)) (node (lf 11678351504) (lf 7895963154052764991516) (lf 11678351504) (lf 11678351504)) (node (lf 44535388872717) (lf 8560262102494514708488) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986896947) (lf 7674674288259443916838) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 13221568645) (lf 3162383) (lf 1153056760107286632) (lf 13221568645)) (node (lf 828746454143238280) (lf 819750794189783086) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825655849) (lf 7379481350381815316524) (lf 3825655849) (lf 3825655849)) (node (lf 65426780905495) (lf 90169885884436) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 7379454317793297612932) (lf 3424567) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1368103) (lf 6346391609265000529936) (lf 1368103) (lf 1368103)) (node (lf 12819292335) (lf 1044920335231418382) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 107763145932836) (lf 1892581) (lf 1892581))) (node (node (lf 87420906365063) (lf 3375473) (lf 87420906365063) (lf 87420906365063)) (node (lf 33538124849165) (lf 6715371531134182948888) (lf 33538124849165) (lf 33538124849165)) (node (lf 48933703852041) (lf 7231790284410349322248) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108474212521) (lf 135255500439656) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 810731505810817156) (lf 963853888912646168) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64324987412517) (lf 7527082315773431414812) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912724033677) (lf 90169349013516) (lf 114912724033677) (lf 114912724033677)) (node (lf 134706416615604) (lf 9076689898154307928120) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 2617434119) (lf 3375385) (lf 2617434119) (lf 2617434119)) (node (lf 10478164980977407000588) (lf 100066497396790) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 101716973658265) (lf 7896125292435443646508) (lf 101716973658265) (lf 101716973658265)) (node (lf 972895731106496662) (lf 7969732111551181389844) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 24740957888523) (lf 3195205) (lf 24740957888523) (lf 24740957888523)) (node (lf 8486322024707295297670) (lf 6641602564839673528336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 13288824902) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 129753513033766) (lf 7852597349) (lf 7852597349))) (node (node (lf 44531361898505) (lf 3187075) (lf 44531361898505) (lf 44531361898505)) (node (lf 15906218125) (lf 7527055291976643887128) (lf 15906218125) (lf 15906218125)) (node (lf 128107668906183) (lf 130851011411976) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315742797) (lf 9002758795676143108132) (lf 7315742797) (lf 7315742797))) (node (node (lf 100615582834835) (lf 900805692213452828) (lf 100615582834835) (lf 100615582834835)) (node (lf 103916265447573) (lf 7895963155152276619294) (lf 103916265447573) (lf 103916265447573)) (node (lf 16040681615) (lf 7305649320498383061004) (lf 16040681615) (lf 16040681615)) (node (lf 7986913369) (lf 9003074058645175894072) (lf 7986913369) (lf 7986913369))))) (node (node (node (node (lf 1106053) (lf 17181802684) (lf 1153040265016705092) (lf 1106053)) (node (lf 7896026205551422750854) (lf 900827138461597726) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 65424633159703) (lf 900806791725056030) (lf 65424633159703) (lf 65424633159703)) (node (lf 114912724066449) (lf 1153049057351761932) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 22541666230281) (lf 3227943) (lf 22541666230281) (lf 22541666230281)) (node (lf 303139) (lf 918844286085726280) (lf 303139) (lf 303139)) (node (lf 1466539) (lf 7896125296833490157620) (lf 1466539) (lf 1466539)) (node (lf 778333) (lf 1153040261795479572) (lf 778333) (lf 778333))) (node (node (lf 112709673787525) (lf 3211601) (lf 112709673787525) (lf 112709673787525)) (node (lf 15637749927) (lf 900799095143661584) (lf 15637749927) (lf 15637749927)) (node (lf 12027736550504384708614) (lf 972868789379727398) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274567) (lf 130855037943876) (lf 7047274567) (lf 7047274567))) (node (node (lf 82814444134824463330082835) (lf 783705504496336912) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 131403384971407) (lf 6641539521041959993372) (lf 131403384971407) (lf 131403384971407)) (node (lf 7181279307) (lf 8560172030501967134728) (lf 7181279307) (lf 7181279307)) (node (lf 16040911023) (lf 1153030367264423972) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1153056757825585222) (lf 1409359877)) (node (lf 10330573028832560988168) (lf 963862685005709347) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9076653869361651925158) (lf 7896017203845363302440) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12544308438262711205956) (lf 17181032462) (lf 12544308438262711205956) (lf 12544308438262711205956))) (node (node (lf 84122371432581) (lf 3457327) (lf 84122371432581) (lf 84122371432581)) (node (lf 88255274414891845003001860) (lf 7895891089861657165840) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1548445) (lf 1044920334828765192) (lf 1548445) (lf 1548445)) (node (lf 6376054815) (lf 6789140491931134230550) (lf 6376054815) (lf 6376054815))) (node (node (lf 25839664226315) (lf 3318163) (lf 25839664226315) (lf 25839664226315)) (node (lf 3154485291) (lf 6198817661073102192664) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874311) (lf 1098997066737025112) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 134154378182736) (lf 16577781927) (lf 16577781927))) (node (node (lf 3557007381) (lf 774708756306296856) (lf 3557007381) (lf 3557007381)) (node (lf 3691421747) (lf 774704902110019612) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939109294114947140) (lf 1153049057083326472) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443662515) (lf 1153029267886997542) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 11074183301) (lf 3375377) (lf 11074183301) (lf 11074183301)) (node (lf 972878684850667656) (lf 900815587818102830) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362543157) (lf 7379508371979579588652) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038389123694614) (lf 108861583835156) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 1006739467) (lf 3473723) (lf 1006739467) (lf 1006739467)) (node (lf 88859811084653856798556166) (lf 711647910256951312) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441187619047702584) (lf 828747553519894548) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 127554355527716) (lf 1876131) (lf 1876131))) (node (node (lf 11745239183) (lf 3482023) (lf 11745239183) (lf 11745239183)) (node (lf 11068532865973856059428) (lf 7895963151853741735960) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 99135164195684672269221896) (lf 82472499068936) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1049465172316979368) (lf 134156391448686) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 17044108140563) (lf 756694358065217564) (lf 17044108140563) (lf 17044108140563)) (node (lf 64325255864341) (lf 7527091322972686172188) (lf 64325255864341) (lf 64325255864341)) (node (lf 936861435992506508) (lf 108861046964236) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974935) (lf 8707800052675719594040) (lf 974935) (lf 974935)))) (node (node (node (lf 10134560903) (lf 3375389) (lf 10134560903) (lf 10134560903)) (node (lf 103914386137229) (lf 900819985864613942) (lf 103914386137229) (lf 103914386137229)) (node (lf 101717040758936) (lf 7896017207143898185774) (lf 101717040758936) (lf 101717040758936)) (node (lf 1777753) (lf 7674674278363839266836) (lf 1777753) (lf 1777753))) (node (node (lf 24740957921293) (lf 3162439) (lf 24740957921293) (lf 24740957921293)) (node (lf 57727112241189) (lf 7527046280379342618640) (lf 57727112241189) (lf 57727112241189)) (node (lf 55530505183301) (lf 15838961772) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315693605) (lf 17181229094) (lf 7315693605) (lf 7315693605))) (node (node (lf 1225023080250851336) (lf 3383707) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 25841409253391) (lf 7379508360984463310872) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107132035269) (lf 6125057697579801018376) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693613) (lf 7969822192339821985828) (lf 7315693613) (lf 7315693613))) (node (node (lf 118208171548823) (lf 963856087935901724) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702591025301) (lf 7527046288075924013086) (lf 134702591025301) (lf 134702591025301)) (node (lf 130855844003982) (lf 8781388846397831544844) (lf 130855844003982) (lf 130855844003982)) (node (lf 7986683961) (lf 1153055657374416952) (lf 7986683961) (lf 7986683961))))) (node (node (node (node (lf 1597573) (lf 210014640652350) (lf 1153052359644790852) (lf 1597573)) (node (lf 48929945346069) (lf 963859941058854942) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107957927) (lf 7896107270340352737310) (lf 101717107957927) (lf 101717107957927)) (node (lf 712787) (lf 82472901722126) (lf 712787) (lf 712787))) (node (node (lf 79790579942186610048679940) (lf 3375401) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1351843) (lf 963882481382768716) (lf 1351843) (lf 1351843)) (node (lf 1548349) (lf 7527172402059630149686) (lf 1548349) (lf 1548349)) (node (lf 778315) (lf 101165136543766) (lf 778315) (lf 778315))) (node (node (lf 95118293049477) (lf 3424597) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416524453) (lf 7896107262643771342864) (lf 12416524453) (lf 12416524453)) (node (lf 127008023060679) (lf 972878684984377400) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927719) (lf 114362497499206) (lf 7449927719) (lf 7449927719))) (node (node (lf 12013723795) (lf 89619861864464) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959233624260750) (lf 7526983236581629083676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1925323) (lf 7969885227341442498568) (lf 1925323) (lf 1925323)) (node (lf 7449944145) (lf 9002983975657512042532) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 9076843033735778336848) (lf 2483134469)) (node (lf 119307280507029) (lf 900814488306475052) (lf 119307280507029) (lf 119307280507029)) (node (lf 9076653868811560468630) (lf 7896026211044618059816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544308438262308438036) (lf 7969732108252646506510) (lf 12544308438262308438036) (lf 12544308438262308438036))) (node (node (lf 110512261111941) (lf 3277107) (lf 110512261111941) (lf 110512261111941)) (node (lf 125906229469349) (lf 6420169578360718196752) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592287) (lf 10403020812) (lf 4362592287) (lf 4362592287)) (node (lf 1769680) (lf 8781388851895389683734) (lf 1769680) (lf 1769680))) (node (node (lf 25840603750411) (lf 3228003) (lf 25840603750411) (lf 25840603750411)) (node (lf 11611234443) (lf 6715326495137909162008) (lf 11611234443) (lf 11611234443)) (node (lf 57729259986953) (lf 1099009161364930670) (lf 57729259986953) (lf 57729259986953)) (node (lf 860263) (lf 129756868477016) (lf 860263) (lf 860263))) (node (node (lf 99516339626131) (lf 819744752580083736) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170899) (lf 6641611578635998052380) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939107644646129676) (lf 78074720927756) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1108019665060905138) (lf 1153035864956862502) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 1105927) (lf 3490065) (lf 1105927) (lf 1105927)) (node (lf 253979) (lf 819754099167117364) (lf 253979) (lf 253979)) (node (lf 35737953443865) (lf 7379517379178834346028) (lf 35737953443865) (lf 35737953443865)) (node (lf 135804250415303) (lf 129752305074196) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 11476770955) (lf 3375425) (lf 11476770955) (lf 11476770955)) (node (lf 100616656707719) (lf 6346436645261274316816) (lf 100616656707719) (lf 100616656707719)) (node (lf 175926223028280) (lf 10403102742) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892515) (lf 135250937036836) (lf 1892515) (lf 1892515))) (node (node (lf 96217938911367) (lf 3252619) (lf 96217938911367) (lf 96217938911367)) (node (lf 11611234469) (lf 774702703086764056) (lf 11611234469) (lf 11611234469)) (node (lf 99135754527527676485861384) (lf 91268592222216) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13355938164705535279146) (lf 17181868148) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 47830836387863) (lf 783715955829489692) (lf 47830836387863) (lf 47830836387863)) (node (lf 93091568025198314593337364) (lf 963856087936139292) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027415751) (lf 129751768203276) (lf 14027415751) (lf 14027415751)) (node (lf 135805995245751) (lf 1153035866164822072) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 11208351879) (lf 3490077) (lf 11208351879) (lf 11208351879)) (node (lf 846763051944411276) (lf 963870386754863158) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 499755) (lf 918829986595995694) (lf 499755) (lf 499755)) (node (lf 5973401673) (lf 7305793440084505690132) (lf 5973401673) (lf 5973401673))) (node (node (lf 42334217674757) (lf 3293511) (lf 42334217674757) (lf 42334217674757)) (node (lf 31338833158153) (lf 7379481334988652527632) (lf 31338833158153) (lf 31338833158153)) (node (lf 125907840344261) (lf 16509747227) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906709733) (lf 118759604551736) (lf 15906709733) (lf 15906709733))) (node (node (lf 9731956873) (lf 3506559) (lf 9731956873) (lf 9731956873)) (node (lf 11142112669538808283150) (lf 7379517368183718068248) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128106595131529) (lf 6789149491433807593480) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726061) (lf 9076626836764408348708) (lf 15906726061) (lf 15906726061))) (node (node (lf 100615985488019) (lf 756691603313459230) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002857885867424759972) (lf 7379481342685233922078) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436448841) (lf 7231871351402665394188) (lf 5436448841) (lf 5436448841)) (node (lf 7047159865) (lf 9002902928456405270596) (lf 7047159865) (lf 7047159865))))) (node (node (node (node (lf 1597575) (lf 3162371) (lf 8560226107782356140102) (lf 1597575)) (node (lf 31337759285257) (lf 819747502097350696) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015777091735) (lf 7379472340983537303592) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134419) (lf 101164599672846) (lf 14430134419) (lf 14430134419))) (node (node (lf 79791760605869320014209030) (lf 3309867) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1351717) (lf 6198790635077291409424) (lf 1351717) (lf 1351717)) (node (lf 4094074925) (lf 963880277192015936) (lf 4094074925) (lf 4094074925)) (node (lf 1728715) (lf 118757322850326) (lf 1728715) (lf 1728715))) (node (node (lf 6346382602072256233604) (lf 3408215) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 128105521160357) (lf 6346382606463792283672) (lf 128105521160357) (lf 128105521160357)) (node (lf 15503777927) (lf 972885282054144068) (lf 15503777927) (lf 15503777927)) (node (lf 16040927463) (lf 130855172161606) (lf 16040927463) (lf 16040927463))) (node (node (lf 1677893651) (lf 918813493921603600) (lf 1677893651) (lf 1677893651)) (node (lf 11611218065) (lf 6641584557038233780252) (lf 11611218065) (lf 11611218065)) (node (lf 59928820162635) (lf 7969930263337716285448) (lf 59928820162635) (lf 59928820162635)) (node (lf 202317522337872) (lf 9076843009546522525732) (lf 202317522337872) (lf 202317522337872)))) (node (node (node (lf 4630814725) (lf 3293449) (lf 9003074076237361938520) (lf 4630814725)) (node (lf 101715094446217) (lf 963864889196724268) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825655861) (lf 7527172394363048755240) (lf 3825655861) (lf 3825655861)) (node (lf 48934106587159) (lf 1153040261392826382) (lf 48934106587159) (lf 48934106587159))) (node (node (lf 110512261243017) (lf 3424565) (lf 110512261243017) (lf 110512261243017)) (node (lf 8412526040113757855906) (lf 7379400270195359711248) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 516151) (lf 1044920335097200652) (lf 516151) (lf 516151)) (node (lf 843877) (lf 1153035863883120662) (lf 843877) (lf 843877))) (node (node (lf 9961448981879698046982) (lf 3391851) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8633859947400709554314) (lf 7895918115857467949080) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745221) (lf 7969624018563054534664) (lf 57730333745221) (lf 57730333745221)) (node (lf 860201) (lf 17181638744) (lf 860201) (lf 860201))) (node (node (lf 99516339626117) (lf 83567380529176) (lf 99516339626117) (lf 99516339626117)) (node (lf 8929043885775664726162) (lf 7527055294175667142684) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130305886871749) (lf 7231790286609372577804) (lf 130305886871749) (lf 130305886871749)) (node (lf 7852564533) (lf 9076680890955053170744) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 4764803079) (lf 3162391) (lf 4764803079) (lf 4764803079)) (node (lf 1269907) (lf 900818886352986164) (lf 1269907) (lf 1269907)) (node (lf 94298575369917379513745432) (lf 918828887084367916) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 118211661586583) (lf 17181081620) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 13624500363) (lf 3506497) (lf 13624500363) (lf 13624500363)) (node (lf 6715398561535624495238) (lf 7379454313390888255504) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 614467) (lf 11141341222) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 108862791794726) (lf 1990851) (lf 1990851))) (node (node (lf 6420178585566483398790) (lf 3449251) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12684992677) (lf 6641611576436974796824) (lf 12684992677) (lf 12684992677)) (node (lf 110514274869385) (lf 114358336749576) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943787) (lf 7305658340891777351716) (lf 16040943787) (lf 16040943787))) (node (node (lf 84022336846697872777953286) (lf 819740898585133084) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 134702591025331) (lf 6641584558137745408030) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027382927) (lf 17181016076) (lf 14027382927) (lf 14027382927)) (node (lf 135805928128694) (lf 8707908139066776682552) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 13356032135) (lf 3473695) (lf 13356032135) (lf 13356032135)) (node (lf 10551960982613777399822) (lf 109955995164736) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11584834534455200006170) (lf 7896125293534955274286) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 5973286937) (lf 7674737328758622568468) (lf 5973286937) (lf 5973286937))) (node (node (lf 86321394720907) (lf 3424585) (lf 86321394720907) (lf 86321394720907)) (node (lf 10920940896786378440740) (lf 810727102059282448) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8412634141899923931268) (lf 828752501791981604) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 134152767569976) (lf 16443613413) (lf 16443613413))) (node (node (lf 14026940557) (lf 734170311808974864) (lf 14026940557) (lf 14026940557)) (node (lf 16040452267) (lf 918817891968090136) (lf 16040452267) (lf 16040452267)) (node (lf 128107668906121) (lf 1153012773199069192) (lf 128107668906121) (lf 128107668906121)) (node (lf 1067481769849749676) (lf 8560172045895129923620) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118208171532423) (lf 783713201077731358) (lf 118208171532423) (lf 118208171532423)) (node (lf 9002857885867424645268) (lf 810734798640676894) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1513254010118275088) (lf 8707691942095406694412) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1693418338057388088) (lf 8560226106682844512324) (lf 1693418338057388088) (lf 1693418338057388088)))))) (node (node (node (node (node (lf 90117) (lf 16443613373) (lf 8560262135479863541828) (lf 90117)) (node (lf 7896026205551489900690) (lf 900806791724818462) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 65424767508519) (lf 7379517371482252951582) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027399313) (lf 9002947933666353479692) (lf 14027399313) (lf 14027399313))) (node (node (lf 40133315338247) (lf 3309861) (lf 40133315338247) (lf 40133315338247)) (node (lf 104464276209814) (lf 117658683621440) (lf 104464276209814) (lf 104464276209814)) (node (lf 1564851) (lf 918833285130879028) (lf 1564851) (lf 1564851)) (node (lf 119311441666201) (lf 9002947938064399990804) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 112711552835723) (lf 3391821) (lf 112711552835723) (lf 112711552835723)) (node (lf 128104447402149) (lf 7379517363785671557136) (lf 128104447402149) (lf 128104447402149)) (node (lf 12027664485213765386246) (lf 1071946881670430756) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15369543845) (lf 118760409858116) (lf 15369543845) (lf 15369543845))) (node (node (lf 3422724115) (lf 734173610343907344) (lf 3422724115) (lf 3422724115)) (node (lf 16040583343) (lf 6198817663272125448220) (lf 16040583343) (lf 16040583343)) (node (lf 8560262142083443769480) (lf 7305793433487435923464) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449927727) (lf 8781541981979301953572) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 7158066364012550996100) (lf 3260675) (lf 1153040265150922822) (lf 7158066364012550996100)) (node (lf 10330573011789929414664) (lf 900827139132686376) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 135801968418967) (lf 6715425583125804515368) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973254165) (lf 129751902421006) (lf 5973254165) (lf 5973254165))) (node (node (lf 92919001325703) (lf 3522861) (lf 92919001325703) (lf 92919001325703)) (node (lf 88253503491431971867082756) (lf 684626312492679184) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1548469) (lf 747682759421771784) (lf 1548469) (lf 1548469)) (node (lf 761885) (lf 135249997512726) (lf 761885) (lf 761885))) (node (node (lf 7527046286980976582788) (lf 3391835) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 128105521160329) (lf 7379400274593406222360) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259987013) (lf 1044949473161969744) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 127557308317776) (lf 16040911047) (lf 16040911047))) (node (node (lf 3556974613) (lf 711652308504789016) (lf 3556974613) (lf 3556974613)) (node (lf 11678318736) (lf 6420241642551826022428) (lf 11678318736) (lf 11678318736)) (node (lf 51132727140365) (lf 9002983960264349253640) (lf 51132727140365) (lf 51132727140365)) (node (lf 13651122103080490516530) (lf 8560118003799113007142) (lf 13651122103080490516530) (lf 13651122103080490516530)))) (node (node (node (lf 10000375941) (lf 3211535) (lf 9076897093423981297774) (lf 10000375941)) (node (lf 972861642219094152) (lf 95668450885678) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3825655833) (lf 7527055302971760164908) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038939215151174) (lf 91269397528596) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 7379454317793767399558) (lf 3178809) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 30239724216359) (lf 6420178585559972954128) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819292319) (lf 10403086356) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 108862657576996) (lf 1925349) (lf 1925349))) (node (node (lf 9731956871) (lf 3408241) (lf 9731956871) (lf 9731956871)) (node (lf 59927477723173) (lf 756688304577249304) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729796874249) (lf 7305577260705321746440) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108541542600) (lf 17181769832) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 810733704834072708) (lf 963853888912908312) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 33538930286629) (lf 7896017197248293535772) (lf 33538930286629) (lf 33538930286629)) (node (lf 130306155323533) (lf 91268860657676) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023543) (lf 1153030368606601272) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4764917767) (lf 3408153) (lf 4764917767) (lf 4764917767)) (node (lf 10478164998020038606868) (lf 100060054945846) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 101717040857256) (lf 810743594733699118) (lf 101717040857256) (lf 101717040857256)) (node (lf 1108004270019068054) (lf 8560027921910960783380) (lf 1108004270019068054) (lf 1108004270019068054))) (node (node (lf 42334217674763) (lf 3227973) (lf 42334217674763) (lf 42334217674763)) (node (lf 1384489) (lf 6715389541134645952528) (lf 1384489) (lf 1384489)) (node (lf 1728707) (lf 13959913552) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 130853024677926) (lf 7047258181) (lf 7047258181))) (node (node (lf 44531361882121) (lf 3219847) (lf 44531361882121) (lf 44531361882121)) (node (lf 130303739076749) (lf 7895990173451506008088) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502125705) (lf 134149546344456) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315742765) (lf 9076545771971115532324) (lf 7315742765) (lf 7315742765))) (node (node (lf 118207768879251) (lf 900827138327379996) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702859493557) (lf 6641602572536254922782) (lf 134702859493557) (lf 134702859493557)) (node (lf 16040648847) (lf 7969732107153134878732) (lf 16040648847) (lf 16040648847)) (node (lf 7986913337) (lf 1153051259327840312) (lf 7986913337) (lf 7986913337))))) (node (node (node (node (lf 1138821) (lf 16376496316) (lf 9003056050843736145988) (lf 1138821)) (node (lf 1253401) (lf 918823944785068062) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 918821190502973470) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14027432081) (lf 9003074034455920082956) (lf 14027432081) (lf 14027432081))) (node (node (lf 40133852274697) (lf 3260711) (lf 40133852274697) (lf 40133852274697)) (node (lf 319523) (lf 918844280247222339) (lf 319523) (lf 319523)) (node (lf 1466523) (lf 900819985864589366) (lf 1466523) (lf 1466523)) (node (lf 761939) (lf 9003056024455457079316) (lf 761939) (lf 761939))) (node (node (lf 95118293082253) (lf 3244369) (lf 95118293082253) (lf 95118293082253)) (node (lf 101716168335497) (lf 918813493921579024) (lf 101716168335497) (lf 101716168335497)) (node (lf 14430052551) (lf 1044926383417786406) (lf 14430052551) (lf 14430052551)) (node (lf 7047274535) (lf 134153572876356) (lf 7047274535) (lf 7047274535))) (node (node (lf 10134659219) (lf 810737552788455440) (lf 10134659219) (lf 10134659219)) (node (lf 131404458746023) (lf 6715326497336932417564) (lf 131404458746023) (lf 131404458746023)) (node (lf 5167996939) (lf 9002893888271801679880) (lf 5167996939) (lf 5167996939)) (node (lf 131407344877742) (lf 8560262117887677497380) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 8560262142076933308496) (lf 2483101701)) (node (lf 10330573028832560971784) (lf 783720904101576748) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9076653869361651925142) (lf 819747495453573160) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544200349672228290580) (lf 6125057700878335901710) (lf 12544200349672228290580) (lf 12544200349672228290580))) (node (node (lf 92918464454789) (lf 3506479) (lf 92918464454789) (lf 92918464454789)) (node (lf 88255274414894044026257412) (lf 5829873768000938803216) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564735) (lf 1098963530357309448) (lf 1564735) (lf 1564735)) (node (lf 778271) (lf 7305649325995941199894) (lf 778271) (lf 778271))) (node (node (lf 17043571204103) (lf 3514795) (lf 17043571204103) (lf 17043571204103)) (node (lf 3020251147) (lf 6346391613663047041048) (lf 3020251147) (lf 3020251147)) (node (lf 44535120453641) (lf 1071984265065775208) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 135253889826896) (lf 15503777959) (lf 15503777959))) (node (node (lf 83417800140907063963435012) (lf 783715955561054232) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3557187603) (lf 7379472334386467536924) (lf 3557187603) (lf 3557187603)) (node (lf 100344237589254090412032012) (lf 1153052355618258952) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577880275) (lf 7674737338654227218470) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 13221666949) (lf 3408145) (lf 13221666949) (lf 13221666949)) (node (lf 972878684850651272) (lf 918829992434565166) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 31339638497305) (lf 7527082324569524437036) (lf 31339638497305) (lf 31339638497305)) (node (lf 119311441748167) (lf 114359142055956) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 2885787659) (lf 3506491) (lf 2885787659) (lf 2885787659)) (node (lf 88859811120682653817520134) (lf 7379409277394614468624) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441187619047702584) (lf 972862741596012564) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925351) (lf 129753378816036) (lf 1925351) (lf 1925351))) (node (node (lf 96217938911371) (lf 3506545) (lf 96217938911371) (lf 96217938911371)) (node (lf 11068532857727317475340) (lf 6420241640352802766872) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 99135754491495030974873608) (lf 6124994647185017716744) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 128108541313192) (lf 135255903092846) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 47830433718291) (lf 756690503801831452) (lf 47830433718291) (lf 47830433718291)) (node (lf 64324987297813) (lf 7896026204447548293148) (lf 64324987297813) (lf 64324987297813)) (node (lf 1062963875027697804) (lf 114358605185036) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 974903) (lf 8781587028970692018232) (lf 974903) (lf 974903)))) (node (node (node (lf 11208302727) (lf 3391773) (lf 11208302727) (lf 11208302727)) (node (lf 86321998758028) (lf 918834390481076278) (lf 86321998758028) (lf 86321998758028)) (node (lf 101716906541208) (lf 819750793988456494) (lf 101716906541208) (lf 101716906541208)) (node (lf 5973401673) (lf 8560117993903508357140) (lf 5973401673) (lf 5973401673))) (node (node (lf 42333143965709) (lf 3211591) (lf 42333143965709) (lf 42333143965709)) (node (lf 31338833174537) (lf 7895981161854204739600) (lf 31338833174537) (lf 31338833174537)) (node (lf 6778626117) (lf 15972810779) (lf 6778626117) (lf 6778626117)) (node (lf 7852564549) (lf 107764488110136) (lf 7852564549) (lf 7852564549))) (node (node (lf 1225023080250834952) (lf 3408255) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 61026049810471) (lf 7527082313574408159256) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912455598217) (lf 6789140484234552836104) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315497005) (lf 8560118002699601379364) (lf 7315497005) (lf 7315497005))) (node (node (lf 100615582834823) (lf 963859940924637212) (lf 100615582834823) (lf 100615582834823)) (node (lf 134702859460757) (lf 7895981169550786134046) (lf 134702859460757) (lf 134702859460757)) (node (lf 130855843971214) (lf 9002749775282748817420) (lf 130855843971214) (lf 130855843971214)) (node (lf 7852597337) (lf 7674737355146901635140) (lf 7852597337) (lf 7852597337))))) (node (node (node (node (lf 1138823) (lf 210014640521278) (lf 1153055658179723332) (lf 1138823)) (node (lf 31337759301641) (lf 963857187447791646) (lf 31337759301641) (lf 31337759301641)) (node (lf 101717107957911) (lf 7896125284738862252062) (lf 101717107957911) (lf 101717107957911)) (node (lf 942163) (lf 1153003977508569102) (lf 942163) (lf 942163))) (node (node (lf 79791760533807327459983364) (lf 3424553) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1368227) (lf 963882476215304259) (lf 1368227) (lf 1368227)) (node (lf 4362575925) (lf 7896107283534492270646) (lf 4362575925) (lf 4362575925)) (node (lf 778267) (lf 107762206408726) (lf 778267) (lf 778267))) (node (node (lf 112710479093893) (lf 3490133) (lf 112710479093893) (lf 112710479093893)) (node (lf 11342749833) (lf 7896125277042280857616) (lf 11342749833) (lf 11342749833)) (node (lf 118210990497927) (lf 1044936279022436408) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798663) (lf 118760544075846) (lf 7986798663) (lf 7986798663))) (node (node (lf 14161207443) (lf 79169334018064) (lf 14161207443) (lf 14161207443)) (node (lf 11745468585) (lf 7895918118056491204636) (lf 11745468585) (lf 11745468585)) (node (lf 1663115) (lf 8560181037701221892104) (lf 1663115) (lf 1663115)) (node (lf 7315726417) (lf 9076770951952484466724) (lf 7315726417) (lf 7315726417)))) (node (node (node (lf 4630618117) (lf 3178761) (lf 8707908156658962727000) (lf 4630618117)) (node (lf 101715094462601) (lf 918828887084204067) (lf 101715094462601) (lf 101715094462601)) (node (lf 1515577) (lf 900812289283194920) (lf 1515577) (lf 1515577)) (node (lf 12544308438262711091220) (lf 8560027918612425900046) (lf 12544308438262711091220) (lf 12544308438262711091220))) (node (node (lf 92919001391241) (lf 3309875) (lf 92919001391241) (lf 92919001391241)) (node (lf 99517413499013) (lf 6641530507245635469328) (lf 99517413499013) (lf 99517413499013)) (node (lf 532543) (lf 738675560435449868) (lf 532543) (lf 532543)) (node (lf 2097368) (lf 9076536757075279380502) (lf 2097368) (lf 2097368))) (node (node (lf 25840603750407) (lf 3260771) (lf 25840603750407) (lf 25840603750407)) (node (lf 15772000427) (lf 711652308303462424) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852101) (lf 1108016360619688046) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274537) (lf 130856380121176) (lf 7047274537) (lf 7047274537))) (node (node (lf 86321931657349) (lf 819738699561877528) (lf 86321931657349) (lf 86321931657349)) (node (lf 16308936883) (lf 6715398554930970476572) (lf 16308936883) (lf 16308936883)) (node (lf 100344827939109294114897932) (lf 81373255860236) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2007157) (lf 1153049059096592422) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1006706695) (lf 3522833) (lf 1006706695) (lf 1006706695)) (node (lf 221203) (lf 98960341893155) (lf 221203) (lf 221203)) (node (lf 4362543145) (lf 7527091331768779194412) (lf 4362543145) (lf 4362543145)) (node (lf 119311441649815) (lf 130851816718356) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 13624254603) (lf 3408193) (lf 13624254603) (lf 13624254603)) (node (lf 127005875314855) (lf 6641584550441164013584) (lf 127005875314855) (lf 127005875314855)) (node (lf 175926223011896) (lf 738675561106538518) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990891) (lf 17181212708) (lf 1990891) (lf 1990891))) (node (node (lf 10671480967) (lf 3375481) (lf 10671480967) (lf 10671480967)) (node (lf 11611234445) (lf 7379472332187444281368) (lf 11611234445) (lf 11611234445)) (node (lf 114912455614661) (lf 101164197019656) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040960235) (lf 17181884534) (lf 16040960235) (lf 16040960235))) (node (node (lf 47832447000599) (lf 783712101566103580) (lf 47832447000599) (lf 47832447000599)) (node (lf 93091568025198314593222676) (lf 7527172387765978988572) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16040730827) (lf 130851279847436) (lf 16040730827) (lf 16040730827)) (node (lf 135805189939383) (lf 8560262128882793775160) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 13355835527) (lf 3522845) (lf 13355835527) (lf 13355835527)) (node (lf 1302559) (lf 963870381587324982) (lf 1302559) (lf 1302559)) (node (lf 516147) (lf 963865983540789294) (lf 516147) (lf 516147)) (node (lf 48934106505241) (lf 7674728321559367811092) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 42334217805837) (lf 3342663) (lf 42334217805837) (lf 42334217805837)) (node (lf 57728185999397) (lf 7527055287578597376016) (lf 57728185999397) (lf 57728185999397)) (node (lf 112713432342661) (lf 16510050422) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 127555697705016) (lf 16443580645) (lf 16443580645))) (node (node (lf 14026940559) (lf 3539327) (lf 14026940559) (lf 14026940559)) (node (lf 11142328850567594852390) (lf 7527091320773662916632) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128107668971721) (lf 7305658325498614562824) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676941) (lf 1153022670682914852) (lf 15906676941) (lf 15906676941))) (node (node (lf 118208171532435) (lf 774708756708950046) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424759956) (lf 7527055295275178770462) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 44535388905489) (lf 7674593209172499939340) (lf 44535388905489) (lf 44535388905489)) (node (lf 1693418338862825560) (lf 9076689904751377694788) (lf 1693418338862825560) (lf 1693418338862825560))))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 9002947965552190685254) (lf 1204363)) (node (lf 48929945329673) (lf 92369916002344) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802505339063) (lf 7527046293573482151976) (lf 135802505339063) (lf 135802505339063)) (node (lf 16309182611) (lf 108861181181966) (lf 16309182611) (lf 16309182611))) (node (node (lf 79791760605869320014209028) (lf 3375405) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 29140078370853) (lf 6346364587667236257808) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094074909) (lf 963882476215304256) (lf 4094074909) (lf 4094074909)) (node (lf 1728667) (lf 127553416003606) (lf 1728667) (lf 1728667))) (node (node (lf 7526974222789667537028) (lf 3424599) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 128104447385737) (lf 6420169582758764707864) (lf 128104447385737) (lf 128104447385737)) (node (lf 8486466154191170060422) (lf 1044942876092203076) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 134153707094086) (lf 16577798375) (lf 16577798375))) (node (node (lf 29139004465171) (lf 963849490866135056) (lf 29139004465171) (lf 29139004465171)) (node (lf 95669055717520) (lf 756690503600504860) (lf 95669055717520) (lf 95669055717520)) (node (lf 44535388921869) (lf 8560226073697495678984) (lf 44535388921869) (lf 44535388921869)) (node (lf 202317388120144) (lf 9076861023945032040484) (lf 202317388120144) (lf 202317388120144)))) (node (node (node (lf 9463472261) (lf 3326217) (lf 1153055659521900632) (lf 9463472261)) (node (lf 119307280490633) (lf 963864884029186092) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737953558553) (lf 7896107275837910876200) (lf 35737953558553) (lf 35737953558553)) (node (lf 65426915254343) (lf 9003083042754686468110) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 6198790635083801870468) (lf 3522869) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8412490009117514285188) (lf 7526974222785304559632) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228243487) (lf 10403037198) (lf 4228243487) (lf 4228243487)) (node (lf 827427) (lf 1153040261929697302) (lf 827427) (lf 827427))) (node (node (lf 87420906365067) (lf 3457387) (lf 87420906365067) (lf 87420906365067)) (node (lf 1417261) (lf 6346436649659320827928) (lf 1417261) (lf 1417261)) (node (lf 48933166948361) (lf 78074452492296) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047028777) (lf 129757942218856) (lf 7047028777) (lf 7047028777))) (node (node (lf 6641530511650192507012) (lf 900803493190197272) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482805) (lf 7895990175650529263644) (lf 1482805) (lf 1482805)) (node (lf 112713566560397) (lf 7969660049559096819724) (lf 112713566560397) (lf 112713566560397)) (node (lf 958517) (lf 1153029269094957112) (lf 958517) (lf 958517)))) (node (node (node (lf 1543626759) (lf 3211543) (lf 1543626759) (lf 1543626759)) (node (lf 1269899) (lf 918833290969448500) (lf 1269899) (lf 1269899)) (node (lf 101717107974313) (lf 963864884029161516) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804116164759) (lf 6125057704176870785044) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 7453250302387237781643) (lf 3522881) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8486322024707362447522) (lf 7527028265980833103888) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 680003) (lf 12348489755) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 114360350015526) (lf 1990819) (lf 1990819))) (node (node (lf 1187857) (lf 3473785) (lf 1187857) (lf 1187857)) (node (lf 11611185293) (lf 6715398552731947221016) (lf 11611185293) (lf 11611185293)) (node (lf 119311039013063) (lf 118756383326216) (lf 119311039013063) (lf 119311039013063)) (node (lf 15772246187) (lf 7969741127546529169444) (lf 15772246187) (lf 15772246187))) (node (node (lf 84023517546404981246148614) (lf 89620667170844) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 99517816152213) (lf 756691603112132638) (lf 99517816152213) (lf 99517816152213)) (node (lf 16040730767) (lf 6125057699778824273932) (lf 16040730767) (lf 16040730767)) (node (lf 1112522164304265398) (lf 8781695115361749106744) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 7305658333200028598407) (lf 3490079) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 86441664369572064459407374) (lf 109964249595968) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564861) (lf 819754092523339828) (lf 1564861) (lf 1564861)) (node (lf 729113) (lf 8560181044298291658772) (lf 729113) (lf 729113))) (node (node (lf 95117487743115) (lf 3457353) (lf 95117487743115) (lf 95117487743115)) (node (lf 10920940896786378440712) (lf 7379508356586416799760) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1026930679425286276) (lf 882795697320525860) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676933) (lf 135252279214136) (lf 15906676933) (lf 15906676933))) (node (node (lf 14026940553) (lf 684626312694005776) (lf 14026940553) (lf 14026940553)) (node (lf 12819226791) (lf 963853888912883736) (lf 12819226791) (lf 12819226791)) (node (lf 8560262142083443769540) (lf 7674674271766769500168) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1957999) (lf 1153029267752779812) (lf 1957999) (lf 1957999))) (node (node (lf 118209782210711) (lf 810737553727979550) (lf 118209782210711) (lf 118209782210711)) (node (lf 1499191) (lf 7379508364282998194206) (lf 1499191) (lf 1499191)) (node (lf 14027432137) (lf 9076626823570268815372) (lf 14027432137) (lf 14027432137)) (node (lf 1693417238545760312) (lf 8707800059272789360708) (lf 1693417238545760312) (lf 1693417238545760312)))))) (node (node (node (node (node (lf 155659) (lf 17181868268) (lf 9002983993249698086980) (lf 155659)) (node (lf 7896026202252887867526) (lf 900809546275553310) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 30239992635415) (lf 7527091324072197799966) (lf 30239992635415) (lf 30239992635415)) (node (lf 1712273) (lf 8707836057283482812428) (lf 1712273) (lf 1712273))) (node (node (lf 13745036271621) (lf 3162407) (lf 13745036271621) (lf 13745036271621)) (node (lf 104464276209806) (lf 117653516083264) (lf 104464276209806) (lf 104464276209806)) (node (lf 1564843) (lf 963869282075672628) (lf 1564843) (lf 1564843)) (node (lf 14564270233) (lf 1153035863748902932) (lf 14564270233) (lf 14564270233))) (node (node (lf 86321394720901) (lf 3457357) (lf 86321394720901) (lf 86321394720901)) (node (lf 12416524455) (lf 7527091316375616405520) (lf 12416524455) (lf 12416524455)) (node (lf 12027736542807803314182) (lf 828753601303609382) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892455) (lf 127556503011396) (lf 1892455) (lf 1892455))) (node (node (lf 5570224147) (lf 711647910458277904) (lf 5570224147) (lf 5570224147)) (node (lf 16040452239) (lf 6346391615862070296604) (lf 16040452239) (lf 16040452239)) (node (lf 8560262142083443753096) (lf 7674728314962298044424) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 909359) (lf 9002902910864219226148) (lf 909359) (lf 909359)))) (node (node (node (lf 1089541) (lf 3293443) (lf 1153049061244076102) (lf 1089541)) (node (lf 10330573028832560988180) (lf 918826693899681832) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 135801968320663) (lf 810740296198815784) (lf 135801968320663) (lf 135801968320663)) (node (lf 7852466197) (lf 130851414065166) (lf 7852466197) (lf 7852466197))) (node (node (lf 110511187370119) (lf 3359023) (lf 110511187370119) (lf 110511187370119)) (node (lf 88255274414894044227608610) (lf 7379382255796850196496) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12684992669) (lf 828747552714588168) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 17181098006) (lf 6241755165) (lf 6241755165))) (node (node (lf 1171471) (lf 3440987) (lf 1171471) (lf 1171471)) (node (lf 8560118005452542083208) (lf 7526974227183351070744) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 40136939708425) (lf 1044953871208480856) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 129756331606096) (lf 16040911015) (lf 16040911015))) (node (node (lf 29139004465157) (lf 756694357796782104) (lf 29139004465157) (lf 29139004465157)) (node (lf 11544101008) (lf 6641602571436743295004) (lf 11544101008) (lf 11544101008)) (node (lf 59928820162573) (lf 1153040260990173192) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577896691) (lf 1153022670817132582) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 11074117765) (lf 3244303) (lf 1153056760912593012) (lf 11074117765)) (node (lf 972878684850667668) (lf 95662008434734) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35737953542185) (lf 7895990184446622285868) (lf 35737953542185) (lf 35737953542185)) (node (lf 103366625961301253300994070) (lf 101165002326036) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 7379454317793767399556) (lf 3359035) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 88858040197222780681601030) (lf 6641539514444890226704) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819226783) (lf 738675560972320788) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 114360215797796) (lf 1990885) (lf 1990885))) (node (node (lf 96217938927759) (lf 3441009) (lf 96217938927759) (lf 96217938927759)) (node (lf 59926403915789) (lf 7379454317788934766616) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745161) (lf 7674512142180183867400) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108541542568) (lf 130857722298476) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 810733705035423876) (lf 734173611149213724) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 31339638464533) (lf 819740898383806492) (lf 31339638464533) (lf 31339638464533)) (node (lf 130305886822541) (lf 101164465455116) (lf 130305886822541) (lf 130305886822541)) (node (lf 974963) (lf 7969930289725995352120) (lf 974963) (lf 974963)))) (node (node (node (lf 4765048839) (lf 3424537) (lf 4765048839) (lf 4765048839)) (node (lf 10478164998020038606860) (lf 900819985864507427) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 101717040857240) (lf 7379508373079091216430) (lf 101717040857240) (lf 101717040857240)) (node (lf 1108004270018969750) (lf 7969741118750436147220) (lf 1108004270018969750) (lf 1108004270018969750))) (node (node (lf 15944059559941) (lf 3293509) (lf 15944059559941) (lf 15944059559941)) (node (lf 31338833174565) (lf 774698305040252944) (lf 31338833174565) (lf 31338833174565)) (node (lf 1613893) (lf 14496784472) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 134151559610406) (lf 7047258149) (lf 7047258149))) (node (node (lf 1224988445433233416) (lf 3416479) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8707709974640019669132) (lf 6715425574329711493144) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147913) (lf 135249057988616) (lf 128106595147913) (lf 128106595147913)) (node (lf 59930564993069) (lf 7231952429390097743908) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 87421443301511) (lf 918823944650850332) (lf 87421443301511) (lf 87421443301511)) (node (lf 101716973625493) (lf 774706001621647390) (lf 101716973625493) (lf 101716973625493)) (node (lf 130855844004038) (lf 8560027917512914272268) (lf 130855844004038) (lf 130855844004038)) (node (lf 7986815065) (lf 9076870042139403075640) (lf 7986815065) (lf 7986815065))))) (node (node (node (node (lf 1204357) (lf 7986864223) (lf 9076843027138708570180) (lf 1204357)) (node (lf 13745439023113) (lf 918821190502998046) (lf 13745439023113) (lf 13745439023113)) (node (lf 93696104730989123407855638) (lf 963857187447767070) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14027399313) (lf 1153056753933271052) (lf 14027399313) (lf 14027399313))) (node (node (lf 40134926016521) (lf 3309863) (lf 40134926016521) (lf 40134926016521)) (node (lf 352291) (lf 963880277192015939) (lf 352291) (lf 352291)) (node (lf 1400987) (lf 918834384642506806) (lf 1400987) (lf 1400987)) (node (lf 761931) (lf 90170020102166) (lf 761931) (lf 761931))) (node (node (lf 112710479126669) (lf 3375445) (lf 112710479126669) (lf 112710479126669)) (node (lf 128105521160359) (lf 963849490866372624) (lf 128105521160359) (lf 128105521160359)) (node (lf 15503794375) (lf 1071947981182058534) (lf 15503794375) (lf 15503794375)) (node (lf 7986864231) (lf 135253084520516) (lf 7986864231) (lf 7986864231))) (node (node (lf 12013707411) (lf 819744752043212816) (lf 12013707411) (lf 12013707411)) (node (lf 131403384938639) (lf 711654507326717980) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679563) (lf 1153029265873731592) (lf 1679563) (lf 1679563)) (node (lf 7449976937) (lf 8707836070477622345764) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 9076770976141740277840) (lf 4630585349)) (node (lf 84122774184073) (lf 810742501865848876) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076626847213796245654) (lf 7379517376979811090472) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544308438262711205908) (lf 6789140487533087719438) (lf 12544308438262711205908) (lf 12544308438262711205908))) (node (node (lf 92919001325701) (lf 3162419) (lf 92919001325701) (lf 92919001325701)) (node (lf 99517413531813) (lf 6198808649475800924176) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592311) (lf 1107970729612066824) (lf 4362592311) (lf 4362592311)) (node (lf 17248755921) (lf 7969732112650693017622) (lf 17248755921) (lf 17248755921))) (node (node (lf 25839664226311) (lf 3162467) (lf 25839664226311) (lf 25839664226311)) (node (lf 90068884478223274941366282) (lf 6420178589958019465240) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333745223) (lf 1108013062084804712) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870068535266164902) (lf 17181573200) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321931657363) (lf 783709902542848024) (lf 86321931657363) (lf 86321931657363)) (node (lf 92487031301390908245950482) (lf 7527046286976412385308) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100344827885064449117683724) (lf 1153055654153191432) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577880243) (lf 1153030367398641702) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13221798021) (lf 3440913) (lf 13221798021) (lf 13221798021)) (node (lf 1269787) (lf 918829986596020270) (lf 1269787) (lf 1269787)) (node (lf 3825639465) (lf 7896017206044386557996) (lf 3825639465) (lf 3825639465)) (node (lf 135804250415315) (lf 118757188632596) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 2885804043) (lf 3522875) (lf 2885804043) (lf 2885804043)) (node (lf 88859811120685952352403462) (lf 7526983229984559317008) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1441187619047702584) (lf 1044920335634071572) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990887) (lf 130852890460196) (lf 1990887) (lf 1990887))) (node (node (lf 10671480971) (lf 3539313) (lf 10671480971) (lf 10671480971)) (node (lf 11068532865973856059404) (lf 6641602569237720039448) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 99135754527523827993837576) (lf 7305586267904576503816) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 128108407095464) (lf 17181818990) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 17044108140551) (lf 774708756574732316) (lf 17044108140551) (lf 17044108140551)) (node (lf 93089501971846011145191444) (lf 900805692213428252) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1062962225558880396) (lf 118756651761676) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986667575) (lf 9002947957855609290808) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 13355786375) (lf 3440925) (lf 13355786375) (lf 13355786375)) (node (lf 103364630364308) (lf 918834384642531382) (lf 103364630364308) (lf 103364630364308)) (node (lf 516157) (lf 7896026214343152943150) (lf 516157) (lf 516157)) (node (lf 729175) (lf 9002839851673342902292) (lf 729175) (lf 729175))) (node (node (lf 42334217707533) (lf 3227975) (lf 42334217707533) (lf 42334217707533)) (node (lf 57728185999399) (lf 6715398548333900709904) (lf 57728185999399) (lf 57728185999399)) (node (lf 5167947781) (lf 15973179502) (lf 5167947781) (lf 5167947781)) (node (lf 7852564517) (lf 108863999754296) (lf 7852564517) (lf 7852564517))) (node (node (lf 79724190736521) (lf 3441023) (lf 79724190736521) (lf 79724190736521)) (node (lf 34637770711055) (lf 7896017195049270280216) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107668906181) (lf 8560027915313891016712) (lf 128107668906181) (lf 128107668906181)) (node (lf 13429720636300764741676) (lf 8707691955289546227748) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 118207768879239) (lf 963856087936163868) (lf 118207768879239) (lf 118207768879239)) (node (lf 134702322458773) (lf 6641611579735509680158) (lf 134702322458773) (lf 134702322458773)) (node (lf 130855441318030) (lf 9076536751577721241612) (lf 130855441318030) (lf 130855441318030)) (node (lf 7852597305) (lf 7969885260326791331908) (lf 7852597305) (lf 7852597305))))) (node (node (node (node (lf 1204359) (lf 210014103650366) (lf 1153056757691367492) (lf 1204359)) (node (lf 48929945346057) (lf 774711505823563816) (lf 48929945346057) (lf 48929945346057)) (node (lf 135802102669491) (lf 6641602578033813061672) (lf 135802102669491) (lf 135802102669491)) (node (lf 7718232147) (lf 90169483231246) (lf 7718232147) (lf 7718232147))) (node (node (lf 79791760605864921497911300) (lf 3457321) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1400995) (lf 5756068777307456864272) (lf 1400995) (lf 1400995)) (node (lf 4362575917) (lf 7896125297933001785398) (lf 4362575917) (lf 4362575917)) (node (lf 680011) (lf 108861718052886) (lf 680011) (lf 680011))) (node (node (lf 112711552835717) (lf 3539285) (lf 112711552835717) (lf 112711552835717)) (node (lf 15637749925) (lf 5829873772398985314328) (lf 15637749925) (lf 15637749925)) (node (lf 15503909063) (lf 1071957876786708536) (lf 15503909063) (lf 15503909063)) (node (lf 7986798631) (lf 127556637229126) (lf 7986798631) (lf 7986798631))) (node (node (lf 7748434236364146507923) (lf 900799095143686160) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745468561) (lf 6346436651858344083484) (lf 11745468561) (lf 11745468561)) (node (lf 1679437) (lf 9002902895471056437256) (lf 1679437) (lf 1679437)) (node (lf 202317522370664) (lf 8781695104366632828964) (lf 202317522370664) (lf 202317522370664)))) (node (node (node (lf 2483200005) (lf 3211529) (lf 9003056061838852423768) (lf 2483200005)) (node (lf 119307280507017) (lf 918828892922937388) (lf 119307280507017) (lf 119307280507017)) (node (lf 35737953558581) (lf 918826688061112360) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761367) (lf 1153011674090078222) (lf 1761367) (lf 1761367))) (node (node (lf 110511187435657) (lf 3375413) (lf 110511187435657) (lf 110511187435657)) (node (lf 125906229502117) (lf 6715317483540607893520) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309039) (lf 882790748511567884) (lf 4228309039) (lf 4228309039)) (node (lf 2097360) (lf 7305658333195195957270) (lf 2097360) (lf 2097360))) (node (node (lf 9961376916589078724614) (lf 3309923) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11745452171) (lf 7379409281792660979736) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874309) (lf 76974940848136) (lf 57729796874309) (lf 57729796874309)) (node (lf 860261) (lf 134154915053656) (lf 860261) (lf 860261))) (node (node (lf 99516339658901) (lf 83567178965016) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282388627) (lf 783712101364776988) (lf 12282388627) (lf 12282388627)) (node (lf 114912724082885) (lf 6051198665889813790732) (lf 114912724082885) (lf 114912724082885)) (node (lf 958579) (lf 7674728341350577111096) (lf 958579) (lf 958579)))) (node (node (node (lf 1543577607) (lf 3490067) (lf 1543577607) (lf 1543577607)) (node (lf 1286299) (lf 98966985769012) (lf 1286299) (lf 1286299)) (node (lf 4362543129) (lf 7896026213243641315372) (lf 4362543129) (lf 4362543129)) (node (lf 135804250415255) (lf 134150351650836) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 11476787339) (lf 3440961) (lf 11476787339) (lf 11476787339)) (node (lf 100617059360903) (lf 6715371526736136437776) (lf 100617059360903) (lf 100617059360903)) (node (lf 565315) (lf 1044920335768289302) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 101166210285606) (lf 1925315) (lf 1925315))) (node (node (lf 11745222791) (lf 3408249) (lf 11745222791) (lf 11745222791)) (node (lf 15906218155) (lf 7527046284777389129752) (lf 15906218155) (lf 15906218155)) (node (lf 119310502125765) (lf 107761266884616) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906726059) (lf 6789149506826970382372) (lf 15906726059) (lf 15906726059))) (node (node (lf 47830836371475) (lf 810737553593761820) (lf 47830836371475) (lf 47830836371475)) (node (lf 101716973740197) (lf 7896107269240841109532) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027415695) (lf 134149814779916) (lf 14027415695) (lf 14027415695)) (node (lf 135805928259798) (lf 8707836081472738623544) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 11208417415) (lf 3359007) (lf 11208417415) (lf 11208417415)) (node (lf 10551816850382935736334) (lf 109955995140131) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516139) (lf 7527172397661583638574) (lf 516139) (lf 516139)) (node (lf 5973401625) (lf 7969876226739257507860) (lf 5973401625) (lf 5973401625))) (node (node (lf 81000833945388945089052676) (lf 3375433) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 57727112224777) (lf 7895990169053459496976) (lf 57727112224777) (lf 57727112224777)) (node (lf 1026932878649893058) (lf 2097307) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15638241477) (lf 129754720993336) (lf 15638241477) (lf 15638241477))) (node (node (lf 9731940489) (lf 98966985793588) (lf 9731940489) (lf 9731940489)) (node (lf 11142328850567594852366) (lf 7896026202248525037592) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311039013001) (lf 7674593206973476683784) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906676909) (lf 7305793448880598712356) (lf 15906676909) (lf 15906676909))) (node (node (lf 118209782145171) (lf 774706001822973982) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002839869819446395028) (lf 7895990176750040891422) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5436448785) (lf 7969741114352389636108) (lf 5436448785) (lf 5436448785)) (node (lf 1693418338862825528) (lf 1153030369411907652) (lf 1693418338862825528) (lf 1693418338862825528))))) (node (node (node (node (lf 1335435) (lf 3195139) (lf 9076734941847163109446) (lf 1335435)) (node (lf 48932092846101) (lf 900812289282998307) (lf 48932092846101) (lf 48932092846101)) (node (lf 101717107859607) (lf 7895981175048344272936) (lf 101717107859607) (lf 101717107859607)) (node (lf 1089988771729391762) (lf 114358739402766) (lf 1089988771729391762) (lf 1089988771729391762))) (node (node (lf 84122371432583) (lf 3391789) (lf 84122371432583) (lf 84122371432583)) (node (lf 55528357437477) (lf 6420151563962208682000) (lf 55528357437477) (lf 55528357437477)) (node (lf 4094009373) (lf 7896125307828606435400) (lf 4094009373) (lf 4094009373)) (node (lf 1663131) (lf 129752439291926) (lf 1663131) (lf 1663131))) (node (node (lf 7527046280383705464964) (lf 3473751) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416524425) (lf 6641530511643681980440) (lf 12416524425) (lf 12416524425)) (node (lf 1646665) (lf 1098986071620747332) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 135253218738246) (lf 15638257863) (lf 15638257863))) (node (node (lf 1946329107) (lf 734172511369134104) (lf 1946329107) (lf 1946329107)) (node (lf 11678351528) (lf 7379454319987958022172) (lf 11678351528) (lf 11678351528)) (node (lf 59928551710789) (lf 9002947931467330224136) (lf 59928551710789) (lf 59928551710789)) (node (lf 1990771) (lf 9076897052742051069988) (lf 1990771) (lf 1990771)))) (node (node (node (lf 10000343173) (lf 3195149) (lf 1153056759033544792) (lf 10000343173)) (node (lf 119309428007061) (lf 810743601377476654) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362543159) (lf 7896125290236420390952) (lf 4362543159) (lf 4362543159)) (node (lf 48934106488855) (lf 82473304375316) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 7379382255801213173892) (lf 3359031) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8412526037914533249156) (lf 7895909104260166680592) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 516143) (lf 738675560569667598) (lf 516143) (lf 516143)) (node (lf 843843) (lf 91270471270436) (lf 843843) (lf 843843))) (node (node (lf 96216999387275) (lf 3244397) (lf 96216999387275) (lf 96216999387275)) (node (lf 24741897609229) (lf 6420223625954293252120) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259970569) (lf 1152999579059339272) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047028777) (lf 130857453863016) (lf 7047028777) (lf 7047028777))) (node (node (lf 702645114753925252) (lf 918823944382414872) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 31339638579237) (lf 810733699129049116) (lf 31339638579237) (lf 31339638579237)) (node (lf 130305886871693) (lf 8559955859918876213260) (lf 130305886871693) (lf 130305886871693)) (node (lf 16443662517) (lf 7674737348549831868472) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 2617368583) (lf 3277079) (lf 2617368583) (lf 2617368583)) (node (lf 1286173) (lf 918833285130903604) (lf 1286173) (lf 1286173)) (node (lf 101717107974297) (lf 7527172396562072010796) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804116066455) (lf 6789140490831622602772) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 1155085) (lf 3547567) (lf 1155085) (lf 1155085)) (node (lf 8486285992611741450374) (lf 7895963147455695224848) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 12349300792) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 118758396592166) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9346855575561) (lf 3506553) (lf 9346855575561) (lf 9346855575561)) (node (lf 15906218149) (lf 783709902341521432) (lf 15906218149) (lf 15906218149)) (node (lf 128107132035271) (lf 127552476479496) (lf 128107132035271) (lf 128107132035271)) (node (lf 1071986469458493610) (lf 8560036937906308562980) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 84023517546408279781031942) (lf 85766403784732) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 134702322573461) (lf 7379454321087469649950) (lf 134702322573461) (lf 134702322573461)) (node (lf 16040681671) (lf 6789140486433576091660) (lf 16040681671) (lf 16040681671)) (node (lf 135805122822326) (lf 1153049060304551992) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 1122313) (lf 3178789) (lf 1122313) (lf 1122313)) (node (lf 105014031999119) (lf 112161125400640) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548467) (lf 7379517383576880857140) (lf 1548467) (lf 1548467)) (node (lf 5973286937) (lf 1153030366190682132) (lf 5973286937) (lf 5973286937))) (node (node (lf 112709673787531) (lf 3490121) (lf 112709673787531) (lf 112709673787531)) (node (lf 10920940896786378424328) (lf 7527082309176361648144) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1026932878448541828) (lf 891802896575283236) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676901) (lf 17181376568) (lf 15906676901) (lf 15906676901))) (node (node (lf 936828446616682632) (lf 702640709056036880) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11745419407) (lf 7527172385566955733016) (lf 11745419407) (lf 11745419407)) (node (lf 7969930299079227113608) (lf 8560117987306438590472) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 909419) (lf 7969885242734605287460) (lf 909419) (lf 909419))) (node (node (lf 118209782145159) (lf 819744752982736926) (lf 118209782145159) (lf 118209782145159)) (node (lf 31339772796967) (lf 7527082316872943042590) (lf 31339772796967) (lf 31339772796967)) (node (lf 1712333) (lf 7969876222341210996748) (lf 1712333) (lf 1712333)) (node (lf 17248985325) (lf 8781587035567761784900) (lf 17248985325) (lf 17248985325)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 17181868220) (lf 9076770969544670511172) (lf 77978150488493595035746308)) (node (lf 7896026205551489900678) (lf 900806791725080606) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 65424633258023) (lf 7896026205547059920926) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027432137) (lf 9076770938758344933388) (lf 14027432137) (lf 14027432137))) (node (node (lf 22541129293829) (lf 3211559) (lf 22541129293829) (lf 22541129293829)) (node (lf 1335331) (lf 918844280247222307) (lf 1335331) (lf 1335331)) (node (lf 1564827) (lf 7896107282434980642868) (lf 1564827) (lf 1564827)) (node (lf 119311374549144) (lf 8560262109091584475156) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 95117487743109) (lf 3178833) (lf 95117487743109) (lf 95117487743109)) (node (lf 11342766217) (lf 7896026197850478526480) (lf 11342766217) (lf 11342766217)) (node (lf 98531217821732469624815622) (lf 882796796832153638) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 129755526299716) (lf 7449944167) (lf 7449944167))) (node (node (lf 5570453523) (lf 783715955024183312) (lf 5570453523) (lf 5570453523)) (node (lf 131403384971431) (lf 6420178592157042720796) (lf 131403384971431) (lf 131403384971431)) (node (lf 1663051) (lf 7969876220142187741192) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 9076689887159191650340) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 872488965) (lf 3326211) (lf 1153055658313941062) (lf 872488965)) (node (lf 84628054252196339615170568) (lf 918826688061136936) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 7010591510958326464662) (lf 7379508369780556333096) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852302357) (lf 135249460641806) (lf 7852302357) (lf 7852302357))) (node (node (lf 110512261111943) (lf 3408175) (lf 110512261111943) (lf 110512261111943)) (node (lf 88255274378863047984037892) (lf 7526956208386795044880) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1548461) (lf 972862740790706184) (lf 1548461) (lf 1548461)) (node (lf 778327) (lf 6125057705276382412822) (lf 778327) (lf 778327))) (node (node (lf 17043571204107) (lf 3490139) (lf 17043571204107) (lf 17043571204107)) (node (lf 1400875) (lf 7895909108658213191704) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 1071975468972752984) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577781959) (lf 130855843250256) (lf 16577781959) (lf 16577781959))) (node (node (lf 1946329093) (lf 774702701744513048) (lf 1946329093) (lf 1946329093)) (node (lf 1466419) (lf 6715389547731715719196) (lf 1466419) (lf 1466419)) (node (lf 59928551661581) (lf 9076842994153359736840) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662547) (lf 7674728331454972461094) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 13221601413) (lf 3293455) (lf 13221601413) (lf 13221601413)) (node (lf 7969822186296669536392) (lf 900815587817930787) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35737953542169) (lf 810742495222071340) (lf 35737953542169) (lf 35737953542169)) (node (lf 103367511432038939215151126) (lf 107762072190996) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 1138699) (lf 3391803) (lf 1138699) (lf 1138699)) (node (lf 88859811120685952419553314) (lf 6715326490739862650896) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 105015575691422) (lf 747682760227078164) (lf 105015575691422) (lf 105015575691422)) (node (lf 1876163) (lf 118758262374436) (lf 1876163) (lf 1876163))) (node (node (lf 10671497359) (lf 3457393) (lf 10671497359) (lf 10671497359)) (node (lf 11068316684945203691532) (lf 7527028270378879615000) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 99135754527527676485877828) (lf 8559955857719852957704) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1049465172316979368) (lf 135255768875116) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1237015) (lf 711654507528044572) (lf 1237015) (lf 1237015)) (node (lf 64325255864357) (lf 7379517370382741323804) (lf 64325255864357) (lf 64325255864357)) (node (lf 1062963875027697860) (lf 107761535320076) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 974951) (lf 8560226100085774745656) (lf 974951) (lf 974951)))) (node (node (node (lf 9597689991) (lf 3490073) (lf 9597689991) (lf 9597689991)) (node (lf 85837127663780156267462668) (lf 900819991971561526) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 833265998702641304) (lf 7527082325669036064814) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1108003719927611542) (lf 8560036929110215540756) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 42332338626565) (lf 3342661) (lf 42332338626565) (lf 42332338626565)) (node (lf 22542605918217) (lf 7379472327789397770256) (lf 22542605918217) (lf 22542605918217)) (node (lf 5167980613) (lf 15570526312) (lf 5167980613) (lf 5167980613)) (node (lf 7315693637) (lf 135251071254566) (lf 7315693637) (lf 7315693637))) (node (node (lf 1225023080250851340) (lf 3359103) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1433647) (lf 810731500105793560) (lf 1433647) (lf 1433647)) (node (lf 119311039013061) (lf 17180983304) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315693645) (lf 7305739405685070168100) (lf 7315693645) (lf 7315693645))) (node (node (lf 100615985504407) (lf 918820090991370268) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702591025317) (lf 7379472335485979164702) (lf 134702591025317) (lf 134702591025317)) (node (lf 114362766901390) (lf 8707601870102859120652) (lf 114362766901390) (lf 114362766901390)) (node (lf 7986815033) (lf 1153052358839484472) (lf 7986815033) (lf 7986815033))))) (node (node (node (node (lf 1335429) (lf 210014640652382) (lf 1153049061109858372) (lf 1335429)) (node (lf 31337759301653) (lf 963857187447529502) (lf 31337759301653) (lf 31337759301653)) (node (lf 93696104730988573316399126) (lf 7527172388865490616350) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1728595) (lf 81373390077966) (lf 1728595) (lf 1728595))) (node (node (lf 40134926082057) (lf 3326247) (lf 40134926082057) (lf 40134926082057)) (node (lf 417827) (lf 963882476215304227) (lf 417827) (lf 417827)) (node (lf 855787295240175770) (lf 963870381587300406) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 778323) (lf 91269531746326) (lf 778323) (lf 778323))) (node (node (lf 112711552868493) (lf 3391829) (lf 112711552868493) (lf 112711552868493)) (node (lf 128104447402121) (lf 7527172381168909221904) (lf 128104447402121) (lf 128104447402121)) (node (lf 13490512007) (lf 882806692436803640) (lf 13490512007) (lf 13490512007)) (node (lf 7449927751) (lf 17181474884) (lf 7449927751) (lf 7449927751))) (node (node (lf 14161191059) (lf 819734301515366416) (lf 14161191059) (lf 14161191059)) (node (lf 131404458745999) (lf 7379409283991684235292) (lf 131404458745999) (lf 131404458745999)) (node (lf 13758980235) (lf 7674737322161552801800) (lf 13758980235) (lf 13758980235)) (node (lf 7449976913) (lf 8781623046772594769956) (lf 7449976913) (lf 7449976913)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 9003056057440805912656) (lf 1409392645)) (node (lf 101715094462613) (lf 94568939257900) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651826838) (lf 7527091329569755938856) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12544308436063285182484) (lf 7305649321597894688782) (lf 12544308436063285182484) (lf 12544308436063285182484))) (node (node (lf 110511187370117) (lf 3195187) (lf 110511187370117) (lf 110511187370117)) (node (lf 99517145063557) (lf 6346382602065745772560) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592303) (lf 140747891343368) (lf 4362592303) (lf 4362592303)) (node (lf 17181638864) (lf 8560027923010472411158) (lf 17181638864) (lf 17181638864))) (node (node (lf 25840603766799) (lf 3195235) (lf 25840603766799) (lf 25840603766799)) (node (lf 11745468587) (lf 6641539518842936737816) (lf 11745468587) (lf 11745468587)) (node (lf 48933166964745) (lf 140753058881640) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908841) (lf 127557845188696) (lf 1908841) (lf 1908841))) (node (node (lf 99516071190675) (lf 810737553325326360) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282405043) (lf 7895981168451274506268) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939109294114947084) (lf 1153056753664835592) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16309182643) (lf 8560226090190170095654) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 7231862348606289805445) (lf 3457297) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 237595) (lf 963865983540641827) (lf 237595) (lf 237595)) (node (lf 3825639449) (lf 819749694476828716) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748119) (lf 127553281785876) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 9597722763) (lf 3350935) (lf 9597722763) (lf 9597722763)) (node (lf 100617059377319) (lf 7895918111459421437968) (lf 100617059377319) (lf 100617059377319)) (node (lf 175926223028284) (lf 1107970730417373204) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892547) (lf 134151425392676) (lf 1892547) (lf 1892547))) (node (node (lf 11745222795) (lf 3539315) (lf 11745222795) (lf 11745222795)) (node (lf 11068532865973856010252) (lf 6715389545532692463640) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 99135754527527676485877768) (lf 90169080578056) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449976939) (lf 135256305746036) (lf 7449976939) (lf 7449976939))) (node (node (lf 30238650343447) (lf 774704902311346204) (lf 30238650343447) (lf 30238650343447)) (node (lf 93091568025198314593337380) (lf 918820090991345692) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1062963875027648652) (lf 127552744914956) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7986667575) (lf 9076734934150581715000) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 10134610055) (lf 3473693) (lf 10134610055) (lf 10134610055)) (node (lf 103364630364300) (lf 963870381587218467) (lf 103364630364300) (lf 103364630364300)) (node (lf 499763) (lf 900815587818078254) (lf 499763) (lf 499763)) (node (lf 5973401625) (lf 9076626827968315326484) (lf 5973401625) (lf 5973401625))) (node (node (lf 42333143932933) (lf 3260743) (lf 42333143932933) (lf 42333143932933)) (node (lf 57727112241161) (lf 783705504295010320) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681079912863791333380) (lf 16375832692) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 114361557975096) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731956877) (lf 3473791) (lf 9731956877) (lf 9731956877)) (node (lf 61026049777679) (lf 819738699360550936) (lf 61026049777679) (lf 61026049777679)) (node (lf 119310502109321) (lf 1153011673687425032) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726093) (lf 9002839860469435924516) (lf 15906726093) (lf 15906726093))) (node (node (lf 118209782161559) (lf 756694358199435294) (lf 118209782161559) (lf 118209782161559)) (node (lf 6936804533563976614036) (lf 783713200876404766) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1712209) (lf 1153011673955860492) (lf 1712209) (lf 1712209)) (node (lf 7852466233) (lf 8560181070686570725444) (lf 7852466233) (lf 7852466233))))) (node (node (node (node (lf 1335431) (lf 1720439936224313406) (lf 7969930297422576746566) (lf 1335431)) (node (lf 48932092846103) (lf 783718705078321192) (lf 48932092846103) (lf 48932092846103)) (node (lf 105015777091751) (lf 774711499179786280) (lf 105015777091751) (lf 105015777091751)) (node (lf 16309215443) (lf 91268994875406) (lf 16309215443) (lf 16309215443))) (node (node (lf 79791760605869319544422404) (lf 3244331) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1466531) (lf 5829855753602429288464) (lf 1466531) (lf 1466531)) (node (lf 4362575901) (lf 918844280247222336) (lf 4362575901) (lf 4362575901)) (node (lf 12765570287955020955674) (lf 114359276273686) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 112711552966797) (lf 3359063) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716168319113) (lf 6198808653873847435288) (lf 101716168319113) (lf 101716168319113)) (node (lf 14430036103) (lf 936856485035114564) (lf 14430036103) (lf 14430036103)) (node (lf 6912794663) (lf 129755660517446) (lf 6912794663) (lf 6912794663))) (node (node (lf 1220629) (lf 918813493921341456) (lf 1220629) (lf 1220629)) (node (lf 11745435793) (lf 6420223628153316507676) (lf 11745435793) (lf 11745435793)) (node (lf 44535388921925) (lf 1153030365385375752) (lf 44535388921925) (lf 44535388921925)) (node (lf 202317522370640) (lf 9003056033251550101540) (lf 202317522370640) (lf 202317522370640)))) (node (node (node (lf 4630683653) (lf 3227913) (lf 1153049062452035672) (lf 4630683653)) (node (lf 119309428007063) (lf 918828887084392492) (lf 119309428007063) (lf 119309428007063)) (node (lf 31339772813337) (lf 963862685005905960) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106587207) (lf 1153022669206519822) (lf 48934106587207) (lf 48934106587207))) (node (node (lf 110512261177481) (lf 3391797) (lf 110512261177481) (lf 110512261177481)) (node (lf 6641602578041397330052) (lf 702640711002193936) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228309023) (lf 936833944040112140) (lf 4228309023) (lf 4228309023)) (node (lf 17181638864) (lf 1153030366324899862) (lf 17181638864) (lf 17181638864))) (node (node (lf 9961448974183116652550) (lf 3342691) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 15772016811) (lf 7526983234382605828120) (lf 15772016811) (lf 15772016811)) (node (lf 44535120437257) (lf 7674476113383164837896) (lf 44535120437257) (lf 44535120437257)) (node (lf 860233) (lf 135254426697816) (lf 860233) (lf 860233))) (node (node (lf 99516071190661) (lf 89620398735384) (lf 99516071190661) (lf 99516071190661)) (node (lf 16308953267) (lf 7379481341585722294300) (lf 16308953267) (lf 16308953267)) (node (lf 114912724082829) (lf 6124985642184786214924) (lf 114912724082829) (lf 114912724082829)) (node (lf 7852679221) (lf 8560172056890246201400) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 2617319431) (lf 3195157) (lf 2617319431) (lf 2617319431)) (node (lf 1302683) (lf 98960543318068) (lf 1302683) (lf 1302683)) (node (lf 3825541145) (lf 900814488306450476) (lf 3825541145) (lf 3825541145)) (node (lf 135804116164807) (lf 135249863294996) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 13624270987) (lf 3473729) (lf 13624270987) (lf 13624270987)) (node (lf 127005875364007) (lf 756683906530738192) (lf 127005875364007) (lf 127005875364007)) (node (lf 581699) (lf 11007123492) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 107763280150566) (lf 1925283) (lf 1925283))) (node (node (lf 11745353871) (lf 3424633) (lf 11745353871) (lf 11745353871)) (node (lf 130303739125901) (lf 7895981166252251250712) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147973) (lf 108860778528776) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 7231871364596804927524) (lf 16040943819) (lf 16040943819))) (node (node (lf 47832447049751) (lf 819744752848519196) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716973740181) (lf 7896125283639350624284) (lf 101716973740181) (lf 101716973740181)) (node (lf 16040730823) (lf 135249326424076) (lf 16040730823) (lf 16040730823)) (node (lf 135805928259766) (lf 1153040264211398712) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 13355901063) (lf 3440927) (lf 13355901063) (lf 13355901063)) (node (lf 10551960982613777399830) (lf 109962102112320) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 417835) (lf 7896107279136445759534) (lf 417835) (lf 417835)) (node (lf 729161) (lf 8560172037099036901396) (lf 729161) (lf 729161))) (node (node (lf 81000834017446539126980612) (lf 3408201) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 57728185999369) (lf 6715425569931664982032) (lf 57728185999369) (lf 57728185999369)) (node (lf 918844288368394372) (lf 747687708499165220) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638241445) (lf 130854232637496) (lf 15638241445) (lf 15638241445))) (node (node (lf 114908697043081) (lf 684626310546522128) (lf 114908697043081) (lf 114908697043081)) (node (lf 11745452199) (lf 900803493190172696) (lf 11745452199) (lf 11745452199)) (node (lf 128107132035209) (lf 8560036922513145774088) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906480301) (lf 7969876235535350530084) (lf 15906480301) (lf 15906480301))) (node (node (lf 100615985488007) (lf 783715955963707422) (lf 100615985488007) (lf 100615985488007)) (node (lf 9002857884217955877012) (lf 6715425577628246376478) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5436416017) (lf 7674674273965792755724) (lf 5436416017) (lf 5436416017)) (node (lf 1693418338862694456) (lf 7969930296323065118788) (lf 1693418338862694456) (lf 1693418338862694456))))) (node (node (node (node (lf 1597579) (lf 3219847) (lf 8560262136579375169606) (lf 1597579)) (node (lf 48932092846089) (lf 900812295390167080) (lf 48932092846089) (lf 48932092846089)) (node (lf 135802102669479) (lf 783718698434543656) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852417093) (lf 118756785979406) (lf 7852417093) (lf 7852417093))) (node (node (lf 92918464454791) (lf 3440941) (lf 92918464454791) (lf 92918464454791)) (node (lf 55528894308389) (lf 6641512492847125954576) (lf 55528894308389) (lf 55528894308389)) (node (lf 12685058221) (lf 10402988040) (lf 12685058221) (lf 12685058221)) (node (lf 14094516378) (lf 130851950936086) (lf 14094516378) (lf 14094516378))) (node (node (lf 7527046286980976582794) (lf 3490135) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 15637881001) (lf 6715317487938654404632) (lf 15637881001) (lf 15637881001)) (node (lf 44535120453701) (lf 140750642962500) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 17181491270) (lf 15638257831) (lf 15638257831))) (node (node (lf 29139004497941) (lf 702645109250031640) (lf 29139004497941) (lf 29139004497941)) (node (lf 95669055717520) (lf 7527028272577902870556) (lf 95669055717520) (lf 95669055717520)) (node (lf 59928820162629) (lf 9076734907762302648328) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986913395) (lf 1153056755543883812) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 11074084997) (lf 3244301) (lf 1153055660595642472) (lf 11074084997)) (node (lf 119309428007049) (lf 819750800632234030) (lf 119309428007049) (lf 119309428007049)) (node (lf 31339772715033) (lf 783720897457799212) (lf 31339772715033) (lf 31339772715033)) (node (lf 65426915254295) (lf 8559964871516177481748) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 7379454313395251101828) (lf 3408183) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8412526040113556504708) (lf 6198817656675055681552) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 516127) (lf 828747553117241358) (lf 516127) (lf 516127)) (node (lf 106994141370981130044981282) (lf 101166076067876) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9731956875) (lf 3285391) (lf 9731956875) (lf 9731956875)) (node (lf 59926403964965) (lf 6641584554839210524696) (lf 59926403964965) (lf 59926403964965)) (node (lf 57730333810761) (lf 81372987424776) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108608430249) (lf 134155988795496) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 810733705035423890) (lf 918817891968114712) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 29140480991253) (lf 7379508363183486566428) (lf 29140480991253) (lf 29140480991253)) (node (lf 130306155323589) (lf 82472767504396) (lf 130306155323589) (lf 130306155323589)) (node (lf 16443547829) (lf 8560181064089500958776) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4764852231) (lf 3293463) (lf 4764852231) (lf 4764852231)) (node (lf 10478020865789331144716) (lf 963869282075574307) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 101717107875993) (lf 7896107278036934131756) (lf 101717107875993) (lf 101717107875993)) (node (lf 1108004270019068102) (lf 7231862348601457147924) (lf 1108004270019068102) (lf 1108004270019068102))) (node (node (lf 15944059559947) (lf 3178821) (lf 15944059559947) (lf 15944059559947)) (node (lf 8486322021408760414342) (lf 6420241635954756255760) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630403) (lf 13154607172) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 127554489745446) (lf 1876069) (lf 1876069))) (node (node (lf 44531361898509) (lf 3539321) (lf 44531361898509) (lf 44531361898509)) (node (lf 12684992653) (lf 7379481339386699038744) (lf 12684992653) (lf 12684992653)) (node (lf 114912455614601) (lf 129751499767816) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 8781397866791225835556) (lf 1941613) (lf 1941613))) (node (node (lf 87421443301523) (lf 900809546141335580) (lf 87421443301523) (lf 87421443301523)) (node (lf 103916265447589) (lf 7527028273677414498334) (lf 103916265447589) (lf 103916265447589)) (node (lf 13624729743) (lf 7231862344203410636812) (lf 13624729743) (lf 13624729743)) (node (lf 7986913385) (lf 8781713129760258621496) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 13745036271623) (lf 3195173) (lf 13745036271623) (lf 13745036271623)) (node (lf 855771350710796430) (lf 112155286855744) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1548459) (lf 7896026217641687826484) (lf 1548459) (lf 1548459)) (node (lf 14564384969) (lf 7969930269934786052116) (lf 14564384969) (lf 14564384969))) (node (node (lf 95118293049483) (lf 3539273) (lf 95118293049483) (lf 95118293049483)) (node (lf 11342766245) (lf 7896017190651223769104) (lf 11342766245) (lf 11342766245)) (node (lf 1630279) (lf 972867689868099620) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 108864805060676) (lf 16443547845) (lf 16443547845))) (node (node (lf 1204243) (lf 734172510832263184) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 7896107267041817853976) (lf 16040452263) (lf 16040452263)) (node (lf 8560226109437932765320) (lf 9076626821371245559816) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449960495) (lf 8560181053094384680996) (lf 7449960495) (lf 7449960495))) (node (node (lf 6715326495144419672198) (lf 89620801388574) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638441930791) (lf 7896017198347805163550) (lf 34638441930791) (lf 34638441930791)) (node (lf 14027432081) (lf 7969930265536739541004) (lf 14027432081) (lf 14027432081)) (node (lf 17248985277) (lf 9002947964452679057476) (lf 17248985277) (lf 17248985277)))))))
set_option maxRecDepth 524288 in
private def p37742 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4616400848ea223137c2ac9110a3071e9437f86dca3031bfc889517f89ba41aa8bec7130c82141a8bdc097107324a441c5179846a01a4060442f8e4e01b428d442d885a120c21751778de61d22875c28921d545d6444884592a221128b9c6530a3545c6006800903fd45be0048200a2db0a2c17582c9223e025a445c28b0302083c20082cb03b6222c42ec93f10b945ae191857901850fe630286b087eb0fe423e83f4a2d3142c32f50b380f242ca8b3c5690dea1d0a8b2c03b0176004c08e4207840e391410d8ef0840f086410f8e4c8407081c00a8202888b11148af5163a2c6459476482f11de5459617a82f71d7d458e6ae8d5305e6353a8b0c291008a0ada8afc45708a62d9a8aec58d0bcd085e10b8e4d1de2083c74c4217a2ba391410b8e3ca2bb08741088e90a2b7006c08090749143252445048a391ba228a8acc32906e9455e3a9878aa2ab033c08c4285890211ec1425153829a008a8a8c41b082a123a170c4c3098a0b828a7c4c1084d453636d8022a297062c10051498d82451e361878a9f933f1c7e5878d1f9141868308374854f0a240188345054d45160c581c0a287033c0ac47dd819e04723ecc7d90d9a1f72843c257210e1a7a8a0c293227f1ca4170513d92e6233623c88dd119944ee206913992da23064ac88c0a26f137437f84fca173131485c426f84aa09ba89ac0cf023544ce14a8331004544c665587e1194d445e02c9116a25f100c16548e99066206e40d88e90a0944b600b86dca2571c5c282c4d70a0913d626e84f4a2530e0c3c55127847211aa892c4d700ca141a891c3af091d448602581bca23f2214419511d8326193c30e511b86161c9403582dc90ff21fc88cc9631069241e8818906a22f135c2828095222b23a44b0883292cf259c4b4890c92232564488511389ba15bc888c04109f5443e36e87ab0d3d44362b68742a2171c643a25109888611546455107800e21f44b08818a20b12bc2654957892e1332414c82912ad13be26a84ee9b7300c401c8db88a03135c280510392c223a2880c69d0b9143fe14482a6a1fb01a405e50fb80da179a87cc0790bcd43de6798ce50fca339a87ac4d50dc614d427750f3907e2202878c58d0b9143be1aa848ea1db1e9c34f50eb878a1b9401a82a88247062c0de411f823e002c091506f898641ba874c251096e073c13b480f8f92203a2d9c257050516b62d6868d0b650716323891b10ed06fe0df800d03890316148803f0e020f9c18b82bc8187031400480c2a1cf012c27b50d58c321764330481f906a2076003881f103916de06985b7023921964ac88649c371bd427a4e178526107418682de8103015402b805900a601440408e1b1d2a3b641be829321c63c5470b87291e3a1f9c7768305083a0b6270bd0e31e2a0a4c87382e11dda10943f38f1c81071b94153408182c6015402980811d2e1764708408182c6015c02980510102387476d837d0e56438c49e90e71e46109477787e71e550206040807f0106015c02980511c2e1cac2ad90e721aa176487190e91c41435639590e70ab60df486a90e99c3e1fc470c50e78526439a2adc4df0ab54356149872b06fa38842ae830921aa4372873c305083a0b7a86ad0d505bd4396328851aa1c70a4c38f830905b943863798744a1bf0edc24750dd89be157438e851aa1b70ebc21450d98096070286bc33b074143560f78b449c2f176470b50d189ba4342869c4dd0522013401150d189fa17ec27d485792c6215a867c5d1219b196434f50cb8e06013427c50c992c621fa2adc6530ab6146a863c18d091d036e12d80da86ef0dec1bb848ea18b16342fe85c8a187006c10450c18e520b7a85fc18b03fd42f630386b0a177176c2f18f10a173095c0ab8284927b0a4c39582e0907f254441f48bb92a224f2417c82f117542de2518808a16b258c47050b38e560b7a48bc969122d22764b2889c923f24ac48f491b9052246a857c255215d23964728929110542c645c895910d942be254826ea15b12cc25e8c6ea157251c3cb50a992ce25a445a50a78e361d0a821c7cb2085429636087d68e9b1d343f587ed1de11d3677987ef1e5d1d2e3a586c10e99428e77c8f350fe23cfa850c7210fad427e3cc894792ce25a44a0482b9056251a84ec431213712241c85099822609ba84bc295052e123a84ac7e30fc23bc2849c58f0d3d424625387771015423e3f087df1e5d42361748ed0a11720ac4278166a113234c435c96510d5214646c8167105b20b4428508783260a0a45bc965116d421627084e30d3d420e33686110c5942063088646a0ff04541598364a0fb0ebc83dc32f093e123a83cc197044941de25081b504d920c641889170c8d41d6137826b09420702839c477081941c622f8248a0df095c0f38282a0db0c7c1d1506b8dfe13ea834c87d110b25844425067a09e1342832c9730996236e41788da925b206c49686bea0c3418440a506388be028c0f58248a0c325bc454c949115122964b488a4a0bf062c011505d84ae0a1282dc2af0649416612884b1099e09e482bc8d110eb25a443a505592e221ee495887aa0a725a44b35051899e413e4b3896911a1413612a8117209712941374871905a21c2425c24f01d20994269c16710d62594425426d84aa09b2268c4d308da1342824c43b095a1342246c75d091a1a7a823c5910bc9) (ReplayFast.packedGroup 6 0x461a494c4dd2305249e03291d0924b135c8be491380ca47d2041c2890105203e353880e91bb1bd48864263849e098a13ac25104e909e61288278854b0a2415242ab85120aaa151c28905450aa614482a884cb093c1324267849e099a12fc24f04bd0986127826084f7094413d427784a209da166c28b05990b1614582c48a0f135c28342c985160b22163c28b058d142626b850890e72374439485391ba214a459c92b11650626495818891fb24ac48948cf925623f2433c92b10cd209e46788269077233c41d482592522092478c92911e1217e494885e908f24a4423475192921d42482c949120923ee4a488fa912b252444a484f9292213a47cc95911f122e64ac88b891272564449492392ca248a458c965116122b64b288ac9207259448148c792d2231a45ec9691179215649f885490472544411490b92a2242a44cc963113120f64b1883c912f258444b481992c220623d1c94f0f451d4649d8750924724e43a846bf926e1afa490c9350d7d232e49986be919324c435f4697924a1a5a463c9210d2d22ce49386969163248c34b4479919611e2457c8c908f122b64638478875b22cc1d64899915e0eb244bc8ad0759215645883ac865b22641964823912e0cb20c4c8550311001e41180069043208400348199032001a412c825000d209e4138006a393017c8e55195847a46528b5c23f22d546a603291a8885f137c217511d8a5e4722170c29305c10a9e37482a689c7138c88e512b80ca44aa6dcc0351b7143ae17990eaa1cf13748734e1b89ba386a2adc0770ab5412e12a904a832b09640ca4339852a0ce216ec29305b90b6e14982da84d70954135427184aa09c215fc291057d0af614882bc85730a4415c42bb85220aea16cc29305b113de26e84f689fb137427e451b89be146a1dcc29707711876271861c856f0a4415b428184ae0a0213fc25704fd13e626e84f8884b01d421252178e4e485a70bc0751c2d475603891d4927b01e449e50cb89ba432a447c4d70e2e46a444788cf11e644ac3388508a4cf170427c52658f962ad2931c1df0045498618e925f82ea02ea92ec13b0045496e1ee848ea4b301ac149830706fa0b7292bc6ff2221495618e81710175473e0b89198a237158c26f8651085d41f637d91ce87170e8c83d83a4870f130483e42df861601ac149911b0e4a0e1c1c582dea4a70eec0e0525180d60c2c8db524f919e223a8efc2ed23bd49360648134a497163c2e542df85be4926208848ea48f16342e552458e421f52921c0410ade45e2920c753208d43060ba835f22c910961498425218148fe40e88eaa47b1a64333523b86ce04da91cc58d0bc948de14982df05ba10441bb51b7852646da487c965121d48d6182921aa4674224264521d89ae4872918d0ed0d3e064c30e522f831e1a7a916d18d0fa942ce14980790e560c1485982dd0fff10443ff8376a4570a2c1b782c885970a2c16551df85161c2c8ef52298946123a913c305083a11a28d1c28b23960dbc8d148e98e1223a2912c15d012944fe03a8293084a44fa911c7090a09486e149921aa44300a410d8096a43f053c011521d8c7a141a90dc41d216546de39491b6a433060410881daa41708e4905517380ee45ca90bc4df00ee197428d488b80c2222a90ac3210e8d484e190874aa423001409b520f84e60802420c9611081476e11b91daa41b08ec905c03d0181469e37a91a689f7137402384faa413031c09b48c592d2231423c51b98e3a46e2903c6cb0e8948161af817ca4070a2c1fd8415059a0e6e1b3839aa4031e943ea51ffa3ca472a8fed1f90125479e31e91e6a3f71bc404c51f99076233c479850389ae140a8f3c4d723cd47de25183eea3cf0bac38b91e723eb10048d451f3847647c601e80bca33f01948cf91a8a3df0a4c85951ed845a03028cec0652339467e8cf888ea3d71bcc88551e989ba13ea8f3d1910a0d479609b884511d9478e37991bf8e361d12470c8e112c601948df51c38e3e0c3c2b891c290b3258442c51e18d761ae48efc4010595477634c865ea39f137402391cea3b71954210820287af0f841eb848ea33b46748c8809aa34301648d08096a3b316342f4409b8516026a20ac41508360d7a141c2832285475e0c081daa2e71c7426f856122e547561be90e2a3a71b3c36880228827104c24751d189ae10248be91a92323464447851cf8b8a13e22ddc5bb0d3d46e637a91b8a39b195c34f50e589be1c6c2b090e4a3971c3c28251c980b24672497c963125e1afa877c779100643ba8e3c29305bd471638e855723871bd43a451c187d21f028dfc8eb225546f68d08092a377006c090512f8516015c04dc715225d02663a9877880030264000809aa373155c3a151b7883e0b7a8d3c4dd234d46d638b9116a3670cdc2475119a23223828d8c269038546be145871508120b2a8d3c04b234d46b638f91ab86121d128d4c28b0e2e0b2a70bc71f1c2d469e2b684faa34b0fec31a87daa1431c5c14584d721421f6436986350f16141c1b391a391e2464416451a19076467e46788f32255467626b87130c76141a8cdc37f21c5466611f831d018541ae004801920d50d7e1af8353091d465e85a88eaa32b002400a919387d207028c8c9291119206e40d88dea31f1c84850918d8da61e2a8c5c3610b8a04728c4c64f0d3d461e1af826922a9)) (q (ReplayFast.packedGroup 6 0x3de27c0c4ef0b2a04727bcc7ed1d8a1e4c3ec8f9f1f361ff47ce4e5b911a23c489587930fda3e247c087fd1f0937766f48977063a072c05380b905c614742b78ddd1a023dfc7ae8f6b1f16017c8ce912b129e48c48cf8f9911e63e541fd8721249e081416481931bdb0d9c34f87570f15377618e80a7017202dc05882e30a3a3b146ee8f671eaa467c1fd82050036462c3c98f6c9bbb15bc6f6856f014e02e405b80b105c6147476287f11efa467c1fd82050036462c6ee4de9863a072c05380b90ac615646f4917d1ed23d943118e5c9bd33b146f48ec89bdb1fc47ad4de98fe225ea6eec7931f1925ee3f38f930fda3e443d292450f223e3a4bbc31d0396029c05c82e30a3a3b144bb92131bba49846f4897b1eb23de47ab497b8516396c4bd84d51ee937a66f08ddb00be253c8cf8de90fce0fec83a8dec92f7032402e92311cb63dd4019897aa4c3147417180b9242615bc3f892549bbb3d9c7aa8e5b1bb949567be8f5b1cb6378a909cf7f1eba379472dc05d0192057c895919f11da0fec422820304e604d24bbc31d0396029c05c80b71d8a158c2ac897692f7428446f888510320b2c0bf83fb040925de4bb917d1c823afc10e8ec692ef49bc8c1897712f605fc0c58ec12426396c6da8e6300ba0324019927aa4273b044bb897b006e49847ad8de31f16017495741cb839601ac909910d2355484e18381caa14300cc9334eb39f0a2c463d292448397484c0e54a0383a6141a0e5ce1521422c4475981cb24aa280c39c8ec8a4ab428474641cb83963acc850831d05c63a347618ebd25363afa0e5ceb316224284762806d24ee495406180c102b60094020803b007a072a501d2a725424aa20e5c2811d1a016c95692b11822281c0e58a0301923702958c05b1d923af40e481d11b823b041458a8d255f032493d52ad80b626ec75e8dc11d9a4a5c064836f2557210c09b52a9968a30ec0e88bdca54f2d1461d81d31859495618e842f24a93ac675787911d614a9623d84309043208409b5295808249c637a84f89d672c443438eb2a4631c2c38b8f7ea2db1c6c3a44eb39d8a45b403690ef24e12c4635892311d662c44850921300764a540ba92a380d60c1c05f5295847e4a52718c7f11c614a86261827ea53710048cf523180da10bc8779231047e495692a8ebea53317a42c6929381a6046a939c3b1032948c603690ef085e49ca759cec51d6648c49498ec4a5230c3c03580bea4db1c6c9004eb39d662c4401d915d09ed3ace588803b24d92c466e08ec521424a44588823f253249bc7598ec125361684762823b1d8249bc2f5871921e22c3c0599177253f39043138ecea53737047629291162249bc850823f25323acc76085a1253549ee93d9266a5373b1493785eb21e22c3c059809d1d7e3b2461c91a305da3af2759c06d085e43bc886842d1d663afc764929b1d79280e09a8a0310414a6691892939d86147c760523180da43bc76085351d912086422882096232c4494892990de63b1c76086211d9d206e01992670e12206a8c3c30700d6468a7bcc70900be00cc40d92669623461c11c8ec524de48c49488f79214217ac5888ebf016602748d192931d79461e9489186a53b242c4715231a52210bc918529b88020bb461680b316053ace7578ea90fce3aca918d187047248c28c3cec724c239027bcd18700da43bc7bc8f770a6a3e2a94cd28925054a5e02e828b1c8237047468181005e032440e4b1196223b0c763863d1d194a5675e8ebf25274a4c2008e8ca5274a4c1768ec8a527467c7615291808247a427b928f8df6491a946cec90fe23afa945cf691f160bb47ad5275808249b60369274a46f48dc936528980da43ba943c7190bd54a1637a91e8a50724d42f552818b1e036a84ec4c1213949fe20084031d6549f62d084eea4f7206446f50a1a4f201a4850800d230549e611a86b0a4df38540af8dc0a46348c49374f798a7e14cc7bc52778e46146a93ac51b0d8247a2850d0a100d249d406082331d7d49d618e8ebea4e73b2476387e51da149c6764853f1d8d49be7b4926d9ee21f947b5526ba32246a2933c5a121e9428603490a1018245e4116923121de17ac38c87471c823b1c37a92618c463b02850c3212141472e8e5912aa14342840349231046a02f49309266a4d31bec27c526780d20c1c0ba8e1523063b0c75e8dc100be05fc0c584d7051644ac0648e4111d600bc40e5261a42e495676487e71da148de3f487f11f3148c676387f11d91428685082350d0d48b634c85e6a1434284762516d9d8e149c76150a185c60c84183916d242e428429f8ec8a3eb11ec21451e781f2008a8bec18b22fa452a8f0c4a104dd474609b9175059145b68b68f7d0a523e2a8e5c8f3249e0b228d5c5eb23470dfc8c9c72505b9461e8c38f7d0a3e3dda8c3c5330a4e3dd2850ce311f163d6c7c9805d2142026a8c1c20122fb0814261905ca1431c2c02e888d11e242847be85290a0945b629f85271efd4436395851aa1df1c7428d50a382622072850d2170fce3e4a83ac721214125a637c90ee92cb42149184963860a48da4b0c05722d9256612a907490971274425488f80ca223a4a8c7212459253e38791a2929301948f3474d8e9a428a49fc4dd24cd24ee01d92609273019c92a4937847a464a49ac719242924ce03091e092631bc48d5492b82de) (q (ReplayFast.packedGroup 6 0x4876325869e9bc3011c6f05213843e0002907c305074924fe37a8569127d480e0268eaca3bf012c8bf493f808e24fa8d6c55723d13ab61818eac9eef1bd47bb519d8bbe1a7a8c9c3190dee45961f282bca0db0f1c83650f58de61d0a83ac6ef09dd41b637682a89f3f1bbc93e4f9b8e1e3e6a7cec5690e8d3e6e0138163222d3e6638e87469f2f05cc1cf4f958a3a1d2a7c9c71105913e466f488329f1f011c9424f8d8dea15b43a44f8b885a10046164f8980f2258a7c3c71100ae05841b78095223e0b227c2c5730e953e0e38e8f818ac21d227bfc0c906de04da7bec0751d593de61ac89630d820af415d83d506a20ddc247841705b10d661ac83df056d3dde2ab84f89eeb1cac16e4f7186a2123a7b7c38120d93db6013815d1ed3014c8e4911501253d9e03580c09ecb08d487e4f63806e0f141544f6180c21004165469792221a5a7afc3af098210aa7adc10f0b9d3d66034823301810c6e18d803f00d63ab27abc6f705753ace37a91109d6337a443e4eaf8e321d0a756c71f0dee3aae8e382dd057a0e1c15d4ea9a27a2042753c70305753a368c385ea9cc3010427b4e5b86b60aea719c069046602ea716c4d7247e25da70ac82711e614226f7d0c908720aa26f6d0c9055137ae0368565017d379e0208571017d3796250826c9bc3170427b4ddf90fa0aa26eec03924a60aa245fc70b05de0b221dfc8351066432444282a921fe0b241658499077e0ca425a88ad117e103267ec05705de48824bdc18b24ba452a1c6c38d232507660c0820f03b125de031921c8007000c70a435786ae1d544bb4927875e0fba40dc72905b90b7e19b86dc83971a642f440038006072c76282df124e4944768881b0af23b1c3f08ecf0de646b240dc05f0a3a494476887130a0a23ac85a830b00d63b2440d8ec70ade08fc76090a11c5e3702493c2df09fe000c0e58ebf124e15e476387ef0fd238ca493cebf1d921f9c3f68ed11bb63b3a40cc69d0bcd0f8e8cb91c885bf000c0e589271bba25ec272872f103233f42bd8ddf047e0c2c9288f870fbe3e142f582df07c611aa6efcf670fce1fb47c38f851bb71ca49004db58eb225de0688338924f249c4bb8ec292f725ec7bf85791ef925ee2b185651f15206640c81ca9037206c764497783961594764492780061cbc40dd28d0fca494476848198ac63b1a0bfc7191cb9000e70a81cb000615e43584003924e072c4bb800302fe206475e8ec71d92072c2b7851d1d8a44ac479924f11d61c5c02f84d71036056c0af926f1d823a344bd803b1c5e477c00a8ebf126e376a40dc1cb0ade1474762912b11d642d476090a1103605d46e0481b83961474762912b11d642d402f88f3249e15bc76090a10e2e135c40d8ebf1b6a00f405d91951bb7335c6e08ecf0fbe396c7684db59d8a25ee85a92971c8200dc87a85950b3e398249dc59f21e9206e176919f08862a6240ccebd00be147489588f3249e3b1c11f8e2d1d9105fe0e5817f0ac63b0a0bfc9771d8d000e4bb892703961474762806912f638bc9378de100be24ec0018f5d1036376a001c1cb09ca017c76284d700d238bc937851d05161c5c89588eb11da23cc85a8845249e37940bf8819026a000c87a859f1bce45f46da86271bde1ff46f5493b92763d6c2b78f569277017c27f84d700d238bc28e828b0e2e44ac47588ed11e621149278de5127615bc6ef817f249924ee92a893b251537866f08f590ac63d6a6f0cddd12f601a4145805d1bda158c6f08f7e9bdb01741458f8b1032378a6eecddd0ac637b26eecf7d0ab23dda4bdc23504663e2c4bd8f6892ef3a9c6ee81cb0cd213942bd8ec90fd61f9476889771d9d3a9e27f8ec90fca1fac719ce330bd5377676081cb0ab23dfc3f287eb1bba3e1a483d12b120e17e2730cecb1cbf0d848b24e5d8de21d1272dd20308d105fe85a805d051609cc1008203229605fc1fd82cd0262207472d8ddf006e36d272dd0a1005e397a6f0c8191bc124ee03482331276378c064813504e608048a5817f1cb639826f2c0691c5e3794064813504e608048a5817f1cc6396e01788269c673b445888ece9c6301848ef481989aa032485080331032237a717c03b24bd20664208819026a05fc9074e2d9d7e477c74649278642249a715c7ab248937b62b78f749bbb3e1458885ea92ef1c9c900492783960b8c28e831d12ee249c7ae8f6b25363dfc2b18f8b246e1fbc39392011f2d249e4bb831d05c6072c28e89271c5638b4200919f1bba38ba493c97703963b14493831d1cb9249e18e82e30a3a37b47188f67124e467c7b883fb0fb138c62b18f69246e1fac39392011edd37b602d851d23be2234478912b0fe225ec2b187e70f223e1c3f68eb31f0525de18e81cb05c614744bb8e2b1c6638b46ee8e2f0fce3de48cf4de9a20644aa6eec5631c6125de18e82e30396147476289771d4e3aa402e8ddd1d56467c75883fb20ea49fa6eeceaf063a3aa42b187f11d5925de18e81cb014e02e405b80b105c614744bb8de91bba396c6808f7f1eba3dac02f912b129e48c48cf88f31f2a0fec201924f040a3e6416481930e4237b272dcec51cb639767aa87910fce1fb47af8f6316223d8272dc2e31d8a48c472d8f671eca44ac371919f11d60fec85a82050036062c3c98e5d1eda00dc1b08f809cb701741718ec51cb60b2c04d8f7987f6) (ReplayFast.packedGroup 6 0x107416c540586de1c448e854038d5609e2a00ccd905de339a9ffc7270a354ff634e8f750bc94fee0b18cb0a7f3415c2664f7580f23dd29fbc8a111ad4fd6355930920aa43a27cdc52b1f354fce3788746929314bc4a453f1842a18f495d53ef8e2e222a9f6c6c70d92008a9e6c6fb008215ac9e653bfa77e337a9f5c4df0bc9434e12c825b09ba01040114cb5961e2ae40798ae69967096412d8cb321a632d29f4c69d27cf05fc2f253e58e3e1d129f1c19d10394b5635592d4a7c345b433153df8ace13d265ac027005a32d2186c71f0619332e313862119950c361868744a7bb1bc43bc86cb0e8543ce87980f6996700ac0138cb2a70301249c053db85c61d129e7c6fb279d4f5e37d93d6a7b3159c9e753d78b7e0262283c0590a0d4f561f681c2a7a7096412a81bca7a31bec9e653cf8b7e13d28a6c25904ae194c10046d984b2096c36c914ca79b16fc27c53cb8a3a47a29e3c05905e24f1a9e4c2eb278f087c04b51d384b2096c8e953c584b2121c24582570402082411b8428a77b4ef415353c395ce2eac0758c5ca78301541068090a77f33842918ce6a77b220c41c92aca2cf1c648b353bb89de446404a51d78c6a0fec02a820d23ad4ee638f82dca76f19442154d178962133265bccb70b4a167c65a4cb7996e169c68b53b58e12445a755c72b00f23aaa9d9c3e705714ec60798264a75f1d5c34f53ada15e010c9b553ab83e607e4011538187da4e029d4c7bd0f7e1b729d3c08902d54e9626181fb0b654e8e36686c10f814e8626181e704fd4e7e0f48280a73b07a42d9539b898607dc13f53998dfe477c8f4834f822609c21a5c34f08e20d2a9cbd05310ea12fc9a682790ef604942f6523da47a17b29cac49d01d209929c9cff91b36149480c53918d0e0fe29c7c1430a2e17aa9c6c2d108594e2e90e85e6a71312a440353878c2219bc3164473889211ca9c2c49526614e0e2ff90f0a7031c0415f45978d2a165c315537f8a2e17b298cc6a9097e184435087bb26314df6167842ca6f7112421e8c7ca6f31a041fc537783da09229bac81325964bbe22492eea6e71f24995537192da204a9b7cc5f0ed632729b6c10d215d4dae254826ca6cf12a49b390aea6d31f2c64553678b8620229b2c4cb26c7413c4095361821a09aa9afc72905b54d7630c8194a6b7145c8ae5359807a02fa9abc5fd0d614d5603882d8a6a70ca43b580f306994d4690b910d08514d3e3c2934d897e1aac40a534b905e1fea9a4c499053611341e953478b26036a9a2c6fd05754d0e0a491d88d7b1be435e8778a31b1b348c653418f56187299fc41d00ea42fa99ec7f72596204a89cd139102d4cee03a82d8915721ec45543cf88ee0f3a99cc78510214cde390878aa66b1c0437e880aa667065c316533186520d3245cc4a91011227e2c685c688e71eec24a932911a6132c23a8473069a0f4445c889ea653227445b9328a65f11cc1e8532d8a3217aa995c6110cda191a994c34d08ee0f42993c68f0c5920be417895ea623164c988532585aa453a991c4b325f31a9c97c53218966204a98fceb50c8d4b6685587970d224b644a1531d855a0ec41f7531b8c224c6633687c90c5a259c4095313820e4c4a98bc2ad07dd4c563c28814a62703ec0115311827e036a987c60b0d614c3637d91e8922b20bc48a530b8f86071c21653098d564b02983d04b04da010c07f81ad00454c1637f84f8a6071c9416d53018f96204c96587f4a5ff184435187bb03521fec31692fd91fa2572439c87312294bee46d895ea5f31f2440952f78e721e6a97ad0af06c22022979c2ad07e14bc641587988217042c85752ef8f761fda976c5150db94bae3e58c92a5d3181435a52e78d021aca972c6810d614b8e39c87f4a5c31e1485552df8d02145c0f68664a5bb4b3496052db8f961032855d0ab10294b6648185aea5af22a41b94145898a051296ac4bf10264b4e82a8278a5a343b43e052cf833e098a8b8d17122f14b363fb92cb905225b2964c8b312e14b1e3088642a58b1f3c40952c383a61032960c4b90f96204a95ed2bd0b554afe0d48266828b051482e52bd920a21ba75ac91f12e1218e43588629c17012415b4e05838e1f0c2154df99bf238143f78e0a9ae7213c43c4d4d898249241c84d4b9d6a353403280631a95353675a8d7300c2353275ac05500ae016475a52bb80ae14bc38b8097222a141a95cc22d22954ade01f82baa513159494452b584323d8c43f8000a567010c0e182550d3d417e037905ea5631c5c16452298f820ebc91452af831a0ee23acc759091d4aa6372802b106a20cc864888501060aa445f849906524aa2956c09701020002954c70b00ae22fc16583a9096a22be1ba88a9115d4a9e88b927f8bea49fa94dc6f70e894a5e2b691e8a51b056c88b438d80e20e32851c0432362070c84b91e68d7b1b4c3e041d990662164442883505163d8420081810d7a0b1485181d8a5170f14151527f91c213ba93ec5610e9549ee43f82a8a32701248c94ddd8dde37723d4c7a9077146c602191b09d571c0c0268eaaa4df012438083ed0579499e02384f6a4c31c0c02684fc8eb31d6419c525f805a025a92ec18f0c39495636986c30f813e5e1be8f96a44b009c0299224a4a7062c1f281c0a4a3159c8f4524d8ca61554886523f86220f9c15e52378e0601348f452318ba2)))) (q (q (ReplayFast.packedGroup 6 0x4b820f3c1e70986109a8c8c58d0bfa172a8bdcbcd01d6325a898c5f502cd43e687c85e8a25b012c986511d81d6099287cd14300e61792869c03f0626341a1b1c04506c60afa7ccc58d0d3d3d8e2dc869e9a6700b4384867b012e20cc881866d0a0d34c617085b284d3010c13491bb236134a60c687a8917f015c45f4d27a1923772692c04b09f9348e38f830f0e8d3486034818b045a081268ec97723223d8268dc6510fb13466658815d1975343603b92171a1934561e582a89a271bec9ec4d1186220fca687c5550bc9343632993c49a0b17ec8ae4d038bae0e42511c25904b6288c50f802291cb1bbc4724ccd80ca3332472c03911c9253e032894e9a0300e437790fe99ff0c0c6514cfb803244b2472c4ef11ca43fa669c56927a1333e664821922f6220a666c7172395332e37792b499931bbc7b14cc199822a7c0d08ab2998306a40d18a94997f21f442c81da997b33a465cc6fb008e171427e4cad8dc613ba655c55327a1329e287807a9947011467d442599d210946538cab0e3a328c3bd869d0bca0b8c300874a99571bc49ed4ca78de20b8c8df4ca385c605fc6538ca30de233541718d0d1a06349c69982eb06ba34549d987e11a61329e17190d2994b01246834ca3994633143fe8cae9947331466a86f105c646fc8988cac884b33a466a8cc505c6328c21286fd06ba4ecc65294011952329c3f58caa994b33a421286fd05c60d7465193b319aa341c0268049001246dc6528d19199634a2652ccb9194a333a65ccca50fca3332652c6231a361fac68e4425a85233146508ca5197e00240388cbd084a056c0ae8d05197110961718cd519463314650842519a632946928cbf00f2348431e852f1a0200ac10a805523f932fe1718cd519463314650842519a63294680802b1a4a085402a869b236e34b43318cbf198220cc049851d0a5e44346904cc18c7e085402a82e32206210442c911d1a423dd48f7836706fa0fec65e921103b532fe6628ca1194a09540ad91d3197a05740b08cb91a460d842e1811e884b096434d825700ea109420e921b0cbe0822652c2f519ad328e6628ca3194a4f84a124ca5994a4fb46544ca3998a328c66a82e31a0e0d7402480450012009402691a319fe3e5c64f8cc519460b8c65f8cc100a633246928d131972346c29d821f019205740498f6910663484420923b1ee9332617b8cc91a1e188c6884cff99460b8c00491a327a5328e9f98ca919460bb46524cc19a2a0bdc6954cbf99820bdc65f4cd599aa3314171869d19fe43e47cc86f127cd43e617194229f330b8c34e8ca127fa504434e90f91941341612a825b1f3133fe1718cd527d233fc1b082e31a0a00246838cd5198a509c6504cff85c634140048d0719aa331467f942b194201e4038915ca8570b8c66a93e98de23e0c9f44d039a1a0b9c6814cff85c634140048d0719aa331412a825b0242509c65086f119fd509e038817c9a0b335466282e31a0a341c1ae8045240f0e740a4817c99ff481c67f4d059a0a3354171869d284e4f9e7c193e6a84f0b8c6628ca1234633549e9c69d27fa17a2685c04b27a5341666286f10dfa33da650cd0b194232a267cc149008605f267bd427193d3356682860319ee50a41718cd50dfa0d747c282e319ce0bbc17b8cd919ba46dc9d98cf30fbe33ba66ad429284e50a41718cd499ef50a417180091a0e33e266ad41519ed32f666082f51979334e66a82f519a550a66628c9e9a0b331464f82e31a0a508e1ae83a4a7e74fcca114d0585c633e6a1394150ae633de9a28cf905e20bac67b4cf99a0a0b9c67c542799ae0bd467354259a260bd467c53e185ee4f82685d4251a160b9c680542585de0bd467b54239a260bbc6824ca199460ba465054218df613d29f9c2f705d6342a9f6c2f305ee32829f0cca905e234029e6c1ef04894d1638f93f2a3a7096c12b837d02b143de11680ba9f330d8408c4cfb8dfa0d8c15d4cc599f6331466c89318e3e24c2662ccc519ba0b8c1728f989a13342417982ed19ed342667c82e91a0933ee66282e319ba339c1798f98998b0b8c662823f1a1233ec8db90f721a71bc49f24cfb998a08cc11f82e30d36434c67d86f10aca4f8494450d399f60b8c3a582e30aee4fa2684c2e300ce01ac0368d0919f70b8c67d8f999f32335a684c69d02fe17b2662c2e31f32331412c825719a201a410081ff0842107466b8d0919f53e6601f8d069a131d2c34d85650af2197a662ccc5007a010466f8cc319ea1ff43138cee99ff1bc43bc4cc78de23e62662c1c705c61a746628cc7127233fc0608e2f0176474c68490d30b924d143bc83950e8a0b8c8e982dd19f6335a9a2c25904b64fb2869c69b0ae215bc86985590cc20a4c67d80029a13096412d86d50dae008a67fc06d1272331440c4cfb99b20ba46734cc785c6341a662c17b279a0b8c06180bb0aea15dc03593d3198e341c6628cfb0c4633fc1748d2499f733ec1748d1a998b33341748cc49a0f0d749a24cc79a12341c3118cc6a83f1ab4404523f8e0248faa0ec6f7062a1d1aa0dc87f21d5506657080f315f94f7e37f93dea82f41a487f45058a4a1412a0ac31f1f09504e12c825b052601e40115411a34617a2a07c69d04b6095c0ac83850bc9503617b821300014ff61be807123464ff2a05c2e701295026036804121a6156436484f8a80f) (q (ReplayFast.packedGroup 6 0x4bb62f485eb0b224bb2a9dc6a70f9e4b14337861103a64c7a702c6ab097e21d48298e048e030fbc38083f2aa73056c1d055378f86199aa9ac4c3085154ce03b8204a84f0ebca1341c58d5219bc0e2545b87e21bf4a2d5531825e4b526b9cd7302c954be01e81bcaa5b25c443d91caaa57414c9a25529a8d60d32908c4bd114a4842a8ec4972a3a549e25984ceaa4b01bc0ff552388ae0224115436b896a414c45e836b118954860239154aa3f133ca8ed08929f9546e3c29061897a4182a8cc59f20e9545e25e878506e94c9e434886d20a624449938814aa2b17dc0b555138e6e1e6a6bbcf750bd535c63e686110cda075c323481f903e025a6b4cd711ad20bcc6bb54c9a992354c76a82ef1de55446347890f0c59543e1f4936aa9e753cc46852d98bea12f43c292d8aa1b1cbc192550b893e4dac1f4950090c7218c11554fd8d4653f2a84d36b2a0f0fa4405550583ca0a02a81c7f50c4a1fe2a80d0af06c2202aa7fc6a3092e53f60d08262a9f70ba476a54f983d64c92a7bc7cb0fed53d643494f3a0a6528625a94a0a9e306849c354ef86ba0fc2a76c01305b153ae35584bf075e10a4a6f947d8f86071ca3e54e981d6098206dc0ff01b5539e2058280a9cb1f2496a4221832e0882a71c50d0bd5071630881c4a8f712fc355947b2699100e77484031df953862918d8ea9bf0ebc21354dd8b6601bc82e54db893e06e40888270817700ec05d42b5893e0ad2a6cc58d0bd93aa61fe8ea8a9af142c2f254d5807602f2a69d05310210ad615a86f307e1534639b8798a99f187434f54cd8d5212fc96281d728f5532ea6582f105d63af2a65cd5105ca353aa64d4c905da0bac6ae54c99dbe0bdc6a854c790e64e1a798cf311e661e347974ea9896a100c1b48ea8a98b0bcc75e4e1180e201d470854c389764152429c853129953063e18816a38f01ac8e350558f0a511482a934ca97f1f0c3bd8810a97b1d7c3cd54bb8d4e4c52840c66f210152e63e181c7086152be98194aea96f1aac87454b580ea48f2a59c00905b152c69168660a95f24f49aa85eaa95b0ec40c583eea957234426854a982b60e92a53c7c32689529624183b12947102c82e54a18f964ce21b5c36b1021521e24b9486a93f07a41225413893e504c1f7549d88ba4f32a4dc75f06994cb63c48023243e4cb2a4cc6fd07ed1d7619b875ca8a351443305385a7ee4e12a4bc50b0af95256a32911ca9271ecc3fa54918ebe1ff41a4829907e1523e351826289a703ac269548d890a0d92a45c1b707dd522624b911ca90f1a8c132548580ce01bc12154838a1617aaa40c5f328ff139c2d6547da68a51ee82a82769c0b4d147028276a8f31a642e6547788a61342a3ac29728b151ce0f493b2a88b1aaca225211a4220dcaa38c82d02d1498e0f29262a8df019c05f5153822e09c2845d08b10f1102e0a9915286d711dc1b5840aa8db12ec13c521f82aa487a0a8c259076241ea0a5c15102950d3e0dc834ea85b04bc25d942ca8d72284437546980ea0b72a33c1b10372008aa32d089099d518e82b84cea8c312c422a93f92395517e82b82788297052c011545d87661ec2a2dc3f107e6012415d486790ce23623aec5910eb951661d88022a5e34bc446b545799460fdaa2ac7b307ed514e0d88022905b20b446c54518d32179216fd09705be123aa27c0451ead513616082faa897010c08e544984de09b402187dca88f3b7c77387df1dc951160978278a887075c13a54418d8a1b043ed543fa8260fdaa1ec48f212e0ccc36e53eb89c24faaa1dd3f921d13dc624f83d51ee150e600d8204a86f41a4154543581ba05aaa19c06b05b150c606a8338a85f0aa483482caa85b1aa413c542b896209e2a14c8db099d509e261848e9cb7011472d542591b648eaa11c45109a1504e2448364a8230d9419783a2a74f03b49d354058a1619920ecc06103b14f2625e92e0a4ff17dc93f530189724c027bcc3011ef134ce2918d329a4715dc6914d1d8e2e3472346c05d2809165e3468596a78f015c9e453c18a5e4f1a9dec03127793e263958f88a3ff017c8ff4f7d86063df28adc00b22b54e6637f9398a62b12f498a528f8b1a4a3a68ac6ed1a29141602c8504a5eb00a49e052f3894e4bd2967c49b259d4ab601392aca517127c9794cfd8a8a33f28c5c03525153e7637a8f9c9f3f00c47cf4253808e462a0c4c2530311225e1478896875b0a3c1d64855851e215244cc28f11310cb6146832c90470a3441153e1893a4ec29a2c6ab27c14b1625c92c4a0eb00e483a533f86124d12958c0652561453603b914ca57308bc99f524d80d24ae21acc31106b1426603b924c9257010c495492580c62492694c25521310d8e37e836287bb0f7469454018dfe34929fec4df28253a9e0268ea6a52b15c494a510d80f244329f9c4bf10ea414c35593e104ee1f0c0e38662879f0f3c1a353b18d4a4ec29f6c6a5099a42249d853e984de4f9e9d6811ca7c312fc40953db859e453a962c6a725894f6635384b30f924d8c91d53d38b1a17f42f453d1892a13229ccd39909e94f163519394a23b1a9488e53b3898a055c13f53078e4e195c28d528fa51e172295ac4a5260d48ee22a84d0a43707ec95041c5838a09da908d053102a204434984071189474e13c8d7302d1472e35481d104ed46ee0a3817ca36f051c82e51b18966) (ReplayFast.packedGroup 6 0x345601a8d14aceb1bcc186555d829e55723aec7870eb959ce0158ec4877f00d41df52a985de4aa29f1c4d527c50f3e24c83cea72f1aac9cb531b8d4e4c6a994c499265138b60318e2c92f701bc4bd535180ee4d429bac4b326e951d6250946728ea0fdab2fc4972cbd59c63299658acdf164cb0b566d9b0e14d46d0566b87e2477c1f75669803606f2b33c5e90b260482b32c49d04c9598e255848e809f0acc027566180260024090565fa4660992b05d60b2805597625891ca92af12c44ab546d825e51b2b2dc4c7091d596603b851aacaf004c0048118acab011c27c565387da5932b28d43f09ed58beb168d872c5e3682b27c6c10a355936251880aac97120c23d83f0ac9347742f656478036003408e56458b4e372ab21c18f03795906286872cac7f14f47fb542784ae509ab1ed23706b6173ab1dd46704d958e606e9637892e0992b16d62d2006149480f563590d6234cb19c4b3099958c6b168d872c5f148c6c8562d8a6214f47f6562b892a549ab14d0cb09ea439c37f83f4ac4f1bcc37b83f0ac3f587c27b5625a0ae552247ec8fd11b150fe026943eac471f2c5e553ed893a4fb2b10c4a32752202ab0fc4a10372011c138561d87620ecca67561b894251d41f983f10522519ab0cd2cb0ff544fe89f865e9a630a4414983248e531ca489f8d30ac2f55ec09041098212008ab0ac6fd256d584e3f68eeeac233bb46a98ef71f363712a7dd4fb1d7d517e1fa83f3093e0aeaa1ec49f28793e8e80b902b0a62366265bccb719d13d7675f83451de93d56241847b07ed013e0db804e9b6336c47aa8dcb02ba35627aac15f02c234d270ec06d007e02fa6d8ce1d1b62058c69d4d6d8962517a6b5cb41087a2d0a6b4cd6d1eaa35ac17482f51ad13d566b682f705da35a26b5cd6b05de3d526b6cd6d1eba0b941788d689ebb3e8c1738d7c9adb3dac7ae82eb1ad9583e0db81af081550fe24f8047009650fab06cdcd1b9e1f946eb560b90ea52aab04c51b0d9a187232bc6572339581e0758ba8a8b3425ca2c848eac0b043413756038e22222ab00c6990bd957fe21e8aa0a8e351c426855fd88862c02a1cc013287157ee0a3939eabf3005400481c2abef17c4a8955f5a7c24224aa450658966419497c5591ab224cc2af9c4c3236d4ec6079876b2761556eaad896eabe31274a7e5591ab22226a8a3d10b0e32451aaf7c1eb05aa10b2667c02d199d57b62c685fb0b8d5496aea95248eb3006c1da8758abd704440d982708847119477e419188460642aeac01b002a0562887d085221d06460c887ad07714afe24d92bea7434dac0d695d527414afe35192bea8670b64a1980750481575e0d995d6ab0f0784ac355e9a0ca4b12af3d2cb0ff157960eb913aabc707b40338248a86b50d48575153894a454aaf0c6832809577e0d6936aaaaf12e4aab5445897a5112aeec0dd215d576e24983d0abb31c2c3888794abaf044c13555d5a75a052aae9c1fb276557461b083a0ab9f1bb487f436ba0a60dac34992c0ab9b55bca6a55058816541401155cb8e4e443aa96c4bf2a5a4be2ae4c00b00360702ae3d36b275a0702a3ec4c1059e12fc35593db28fa10a2a51c255212e34a42c6908729455716253848eab871bfc3e055bf893656faae0c7371e4556fe858957eab7b007400b8158ab7719dc3fd47838f061cc43cc55b98f9a19b43fb55b7886e1032adac7af0c320ee2984d04f26110f360cb83ccaabf12ccaaf51398abe02f2207c4b92272103aad9c01b023556c62738546ab5f124cad055ad892e133aaabc6a72aad56ae21e94f32ac90dae1d4836aa92b125ca4a41dd90b20772858c1a9216156a601d811aab4f074c89d55a5876a10aa1b5c7cb06d5568eaca84ccab4312ccac4559d91a2414c97c554190ea414ca01934d024a5672428c85109a1543603e82992a192586297871712c153662c6837f29b255042f4559f835236caacec77b0721566e3af87948f731d7c3dc559992d64be23dcc7b310151e963d287d68f6f1edc3dc86beab2f06a43dd83d0ab2b234c435957eab2718443155591a0a64c52a35c12524354ec6998946b2761563e3d293a30fad56363449314ab170b3c84e5453a8a621b2ac4c4490999561e1da93daab0b0e141d0513b89721f3c89d92c4904f066c0d28826ab071bdc15e558190ea500aabfc49b0d4606a4131557d8f864c82858d0b107a153eea7d8ef2aaf7011402183eeaa5754ac4685579892a0d22688cd1107ed55de24a834ca6c74d8c2685575801206f2a2dc4a328b6202aab9c4a300224ea4ab8c3f300920fc2ab7c01300120472a45c2af291555b635584bf04ed55ae01d92a2a80712fca0155698a1648f2380c701007e0fbaa75c4c1059e53aaab3c33502024a02ab2c4ad0991558606e9560aac7142ca585561832e09c2aafd0651029557619a9346aab720ac3ca5559a69a12fc35592d28e030fbc38082baaaaf1f3c40b55558f0e1e2436e41f78ef64d320f8c1f703e2008aaa9cd5d1aa20ba46a7529da53a3e7aaa8c0bb0076004c08c5385a70a55221a7c4a1069d4b0e3e692c2aa9f3ad4321554d8c321a7aa51d0852945552e2c993e8aa931254267554781da1dacaa2c6a125b1550e43a88a504ea0dc40e382c1084d55062fd910caa7f21dca29c8650449456e250825520ee34a48ad94531bc954f63d98197270d))) (q (ReplayFast.packedGroup 6 0x498e0089262a9cf0044a7353a180224e82aaac0112aa9456e008915aa5db004497654a58022529290fc011243d102e008840aa65b0044996414b8022052a16fc01105bd4ad600892b4a75700449d553a980224ea2851c01121454c4e008931292f700444bd5133802244ca36ec0110db9008e0088022ae8314dca8c568989ae5a226f7c70b00ae0bc40159741059637bc22180969bdf1b946f78834ae83015c37282f10056221c44690c910720aa42278096ae7f0d84b4f573d80ae4aa4a05573b82c2445a756c0491d593aae17f8eaa9c3b0c4c70e5739846e159c9ef86870b6a4622b9bd6b110655cd6b9a8d570a423552b9ac53b0a5e3bfab99c06b060e483240dc81b08560b62b98c02b00aa025ab97c18b045a00f4693572d85ee34ca4b0c21f12c15cae035830f241944667cf91192d31502e02b940a8fbb17043ee5729a2061402a03c37d280d5afe0ba919886170c2cb5f57278f760aa2b92c71b0fa930b63e58c2cae470c74b57417782ee5352b90cc23087a3092b8fc03d00d208b405e571d8d821f52843c18f210e5c6e23d826cae230434b889360ae33095c35891890b655c5ea328264ae2b111cb7b571383420982b88c58d0bfe44b62e5912d21e147fe244847f07dd479e06491fe82130a6c1a540fd802203f40844105802204148f3570f9d22354c1068e44ab87570c5a18449167d570e227845518492e660d18b98ab3f32e4ae1880aa2df00348b7531781e6567a0dac1b5262d5c3622e8f5eae1719047895709892e55929bac7c926e95c1e3bc880aae0b234468b57038926111c2665633892e58ca667c2f1199d34ee6ab8d61129e34ea89ecee71e960dbc7134a7b82f242ba270cf331e26387c4a78edc89bf374c76683451e89007e25e913c8023004426f84e1003e29ec35685e4ae0314a42a18d82adff043c2e456bd898616ca511cd8d1446365ab22c5a10b3e3742842c4b12a91288e2918da88dab12bc26746cf9e02591479246c7821e4312008c6cf0daa1e2c00884df09c25af226ec5e7024a500a00cd6ab11e5004636786d50f16007c36384df0032004426e86ad0c0217f484284810e86202466a80990726288ab7ec1a129d1288e9df8a22a76312749d84e098e723822b7dc0eb1bb15be625895acadef597482b8d16adeb14c46c24863a9fa068443156f385ce3b12b78c19f04495bbe35196ed8f76420ab1ad63504c55baeabf88730c595ba62738f00a91f21aca4756e7821a09c2b72d2fb0ff54fae25993eaad0b128c1f954cb88a63bca9f5c4932b3a568267ac3a9087257922e6c5c702f2173253dccf5210928261fb823d07e1278e79a8ef1078e3b1a3a4d4cb2d0905663118eea803f1d2436786c70e86278c26f801909c2007c30085e727d628241c2815894131b5430093eb0d9e42e43c549e38e921b3c36384df09ba1d0c3a2860d016e15f23a4c7492dca29ec25984df09c2421412b82551412278c24b84cf272e2342b72c4df09ba18042bd56319caa3a623a4c6770e9258c41908f2f2dca148c26e8f02adcb137c789474989be3c4c28e86cf0d8e1d2426e96d99e5e148c781563189ba137cb1896d92c5b58b429785450a763fbab70c5210a5a3622b18c6c70d9e1474b7084dd09be58c43a18da0adc31b1c367851d09be5b9429096e0adcb137426f851d0d9e1b1c6c18d870a5a1d0c6c456e38a72364ab70c5390e86364ab6fcf031e2614946ad56dda0d241b2b6cc51d2db15b6e0d08e4cadb31b3c3638742a9c314f4a7056d7875e127c98b56d5851a0a3c45652bd81d64af2b69c86d122218aab68c7c90fe55b3e2d28f06ad9b15dc3a55249882e4922b65c6c10d961de25cccb9903422cfab64c15d01215b1e02981610a860252b62c0552d89280e442910314060b2ab62c02b04260bc404b5697819205748ff4e95808245fa373c6e72d2d395672a8e950c7e3c7272ac63d0c763a8a312c6251c8e188472a46258c4a188c78551078302441a470c51f11c25462b61c5710dea24d2b60c56d246d5afe11f80c0a1ef01a487b4e1d8abe3872b5ec3850bcd5aee02f9222ad2f00ccb4b56b987f618d469056b78e121412b5ac0590052086404b516580924592897c2eb225d5ace46f96b1a20614123a3c7190e8d5abe0bd80c2ad5b0a2c3cf84090d7e5aae92782cc9c3b05ec70e53b7a3de4edc88656a980aa084c92f56a7805a24eab52d1f9012d494e0249252ad473e449104f7f80ae05747bf56a1a2122dc421e8b76a6f74dec6458439190149ae9359124ad3f05bc3ee569d831608c410255cb89be572a9eac04d27a95a6e3c68f46ad33009c0b18094ad2f169c277525f8a7a497ab4ac7c918d95a4eaa982f505de3af2b48c1a128a653f2b47c4af099e11c41ba5565887a559268ec2e51a3947b6034803d23d921fe43f906cad1b122c2438426ad17019c05e544f862a513aa05c02b2815513e1ad944ea42b15dc90a51258e2e4492b44c70f12595a1e1e58e68ad0b3afc76a82e71aa55a0e01c82aa8edb1d3c3b655f9abf24d62b40cad101162ceaabac0152ae9569e1d495a6acff1804358491f923e2572b3ec4bf25f156262499588acf71ce4779513d865244f498a567980e24ee2b3bc8db09a1540625395009ae31aa46b854e98d4a53a2699c0591a654f0601593c0a88712dca21558788be561aab5c1752ad5) (q (ReplayFast.packedGroup 6 0x4192325c58d00421b6c86293571ec61794325861caf5f127c1f749b188aa10f44d857ad81ba4312bd5c6a3034258d2bcac4ab273a5e52bd4c449087a2942bd3c295052e33b424757a581ba4afabd1c4b1095a12bc4fb906f147d3f8622d8fe0af43236c8824a11a5f22842bcfc7cb13615e760a391828807100c7a9579bac0a1de2919c49724655e664ce89c527ea275abcbd34d14153a266d28ebb041a3a22bcac4b1095a27f2bc9c67b2d2128b6249849514595cd6194878524215c16074825e9cf3275c3e689ea935f39e44d756df899a5a4e97d87f882cb05945288a61088e26c2b24c6c90db61f02b0dc2e32b471b443648744935f26bc0d4899caa6b0a4c00b8021052e0804a9a8204aaa75cd4b6f5543ad26554c76f82e71d9154c68679648a9531aac97054458be2139c7fc50398f9e40e2a17c4c12a8139e60d081a313a9350e6a1942f1cf214dc738542f8a4a14ac7394d439a86350428f8d44a81f183c31552298926568a872c1c72ad935ce4bf905513a128f630086ae82cb059421b8435136d05964d7843b14a902060ad800f002e007404094a9281e48a43d990e502ca586c08c8dc506421fb46e7416582b60e84a54940f2a6235cc04090e500fa28b485c829713f651f44fd8297147a50bc19484bb02ca550c4244d73aa62439403e92290f66503c040829109861304b2589fb285e28f46b99444aa731b4414986db0faa10b2a98c7bb24514396a078293052e43948a79538a1cb0a44a548293281e0c9491482e30102005c1fd95311b82370c6e28d350dda0f1c01582a910fa220c4428839235244bc6e48dd721ca485c6e6851d278d54c60ad800f003a046412a9530a4535e64b82808102b61b2400782950db60074bc78119196248a2bc7c255052a0a5c254848eae0b056c007801d0102375408c8cef2a6312a4bcb542f93f604bc51e540f82b6003c00e83fb010252a422d845f281e046401095c6a81f42bc1488dc10d92003c01086db037636cc01a940f07961f046ea540f8526370c1488dc105c60c7c18e8dcf1a6a1b943858057285d26a651689a9033e273268cc293052237046e182e51b8928e60ad82572b7a337468c831d193d079e0ae8d66810354e404080e903ce037485c8a39215e271251cc4c105260a5485789db097e4f44401d54111a10b1e6b684d08103079cbc78a150102116c5168a2f09260b1c40190b913e65c1414982952a81200e0f3978f142a0204517845b145a124c51584af0992234443a8803274a4fac51c4803945651144f942c7898613044f98a2b025e582a040d5390522079c75f803105263b5466e978f142a1b4436486db052e0fec1b384c127b60b7c2148081110e432415390ff1dea1bb44018ef8810346a416382c51dda1c2c04092171de615946a941e78866056c149829703ce5e5421441e7a81e10ccbc986d10db61f543e18293052e079c4f981ef229e54c45155793a81e26a422a8a2ea81f5e4cbcc940f052256dc07497a0ab6f335c1a28ce8a81f5e4c21997992f360a4c14b842701d2056c0078017004256dc2f7979f017a5e7484b825719760804285940eaf3f5e4cbcc82972b6e058c07482952f3d56debd197a501d2037436b86c90ef242bcbce95b7212e022c67185fb13bd5e960748295052e5e7e64f979eaf4703a40ad86d70d92003c00b80bd0ef25e7484b85fb19c55e6e07680e902be0574bcd97a1852a0a5cbcfc48f2f3b128c25489d52b6e111c4ed579b82b6003c00b8255193e338c4f285fb01795e660ad9794af2703a42198293052e079caee89c52f26453c21689d10f8654c2bc9c0e905260a5c0f389c5038e07bc4f586a92f255e5e84b979589820e82bc9c0e913b65896258962504ed5bceb798edaaf2313041c8578f85c652a2adbc99d01d226a281cc3a92b6d3f8616790da9fab40e47ea87e11fc140e63f187e920715e36b708d82af17004c004811aaf13142c68253f9a7f209da992c3af26495dc600980092ee15e1e1d7845d07e55e1635280eb2cbd5e0e77d8ef10fca3bcabc0c6a503425c4c273886f10da2414488977f8b561a5431554638962518ca36577d8bfe491abbdc14705015de682683a0aeef236caa45767898a5d9aa58d4b10bd6071c3bd947aaeeb19dc2738f02aee71eec98d5771a4c60504140576f8bfa1ad2bb6c7bb0c595dae30c81f30cc54e1e259845525f2413cb194877a70e21dc8e553478a1619820a7c32f01fe053c9a357698cf61154b485635892e58d2433c22b10ce1332416c82d02d55d9e82e80110b6554fea9f8276aecb128c403551f892e547a919d23329f95bae35181a92dd507160e881c490ef244443b57638a6e4462a0bc02b05ce015ca0b82caaec3503c40c575f815e02940115169a45a45a29ddc02d0a6e015c9dd575d819e010c00852138a76484abadd05d08f609bab0acea72c2a173abacc4a904da09bc9d6905d0b66033c0085757806a068c6f65755841a5cc2ba9c7530e461b72ba8c053004e5b22ba7cf2b1c4e05846b2574d8d565d22ba5c4f302261722ba4c4bf10ea414ca0188152e8f04943bd93d2ae8b1c941bf924905b55d0e0238cb909fa417e37f880a8023004482f563b802258eab0dc0112c3551d60089474a87b0044a1e562180225882b07c0112c1d51660089458a8cf0044a3341f1802207c2a82c0112a09) (ReplayFast.packedGroup 6 0x5e5c2fa8fca935726ac82a89a093ab046c4e8950f2c92274608d815b136d271633f967e8103046cbc7815b1352020426289b7aa020e82040c11b135226dcbc784c72a0202024dbc11b2f1e13040b2811b20ee5ea44db8a5113f61aac4dec7cb20ce4c824dbc165023641dc36d84a91352202c3af936b215e0374acf978f09561eec24990772f521b6c36887d7032e0a4c1488ef91e163d3c7678ee5099a08e411786ef0e2a234c6b18ea108124ca4a0b416582365e3c36886db136e41dc4d48a550f7626f44e284c102ca1f5c7a749c593fe056c36b86d1148656f43c58ce1025e38ea4dec6d70da21b6c83784c514c21f5c3c58ce1208526de08d978f02b61b5c36886db136e26f426184c514c21f5c3c58ce10f96110c7f284652a160e824dec9b70956056c4ff93f52f92130453049a98d921b6c83b87c0933b128c3e044d38946509a201c5f509a652220b2c293052e1f0c3e587c914c22a0c0f784c10861046e08d89df138a05944ed899d13ca48ec8c8877711a2020482989d082cb27144ef840302360a5414889d502ca129c1b28777137a29f20b2c021001e06ec040846502ca371472280e9135126f64de8a5b08aa275e259922893ab27544de951d14f92756251800f00420a5c14891910ffa06f41fb49c593be100c0ad811b0da21b24007859513aa128c4e280eb147217d46e586010d5a1d0c27c8a9114ed2716149829513b6267491d84b311a2414c4e89427138a50bc6b949d193ae5e64a5090b913a12756368800f00421b6c0dd89d508ca1f5c0b28efb1a6237124eac2950522020425383650ffa27540758a391b8237546d983cb14a927564f593a513a928e614a829701d65254658966293bf100c08d8295052228e44ef906f0102129c1b2877714d6275614a829101020d943af815b052e27544ed89ff01d612fc65897c90982123a4eac15b096652544ea89c50bea1124b0586ab1ae642ac092877b2f2129ae149829514b629f450584932b4212cc82a88d1285e292a4efc6d10db61f5c4ef89eb151236e4b3f935714d536e6364800f0d0a47a48628a6a95131b44364800f002e008454480eb0d5a1a140e191e90a3636e24f5c9db13aa4fac4f54db985260a446e18dc11b8e37246e58db90dde49fa544c5950da21b24007967f0e8613e45448e7901d64efa4efc6db0da21f5c364800f0d0259fc9ab874309f229ac54489df152234c607587cb13ad2a466e68dc70a72373a4efca7713be5e54a4a4a899bae3c347a08f3701d614e44ef4a6b8da21b243a186db0fae29ac54487cb0e6e3d0251cc40302361b4436486db094634c4a4f87d7147242e4548868125ca59fc3a1945913ca29f45358a892f2a125c21e87cb0cee1cdcb6f54598d92003c86886db0da21f5ca2c89d713be1f2c2738f0ca8b303acb0653bf9b9a1f946e74a91802e008410493bf28b22a42a4fc4a3052e0a448c893570ffa2822a2cc293001e0a5400b801d01d6370c6588dd71b7e516420484ab292a29829dfc9d713d653344e24a9194d6282ca668a909473046c2018d310dae1b443c58a390d624d5c2f797cd2f823384bd197ce9a63128c14a82970522020422e97bf06c933863c28a429473128c0ad8295052e0a4450487fd06ca0e8250fc6a727912696340949e8fb706a4bb944038d662694340976f0da2046c36d8a1f046a08fca9c87db0526100c4eb96fb14d5287e14882930da21b2435a86010e86550c51c8325143e1cdc7a14a3985220a4c36886c90d6a18043a19543001e5dbc27c815b002e1acc4d286810a361b6c010861d041608dc6a58a391a62327c66f8cd919c24efc6738f9124bd34c61498295052e123c34f84a70ba617541c883a0947310cc4d2976f0d921b6c23d84ab100e1f042308a1b13925e1451249a58da21b2435a86010e865dbc08d815b001e0a5400b8297017a269469884332fa2129c1c98a39091e12acbea89b7133a5e144de57d5afa629dc4ef978515115f4e0458d66afa31b5c3648779010220242518464934b0a44149815b001e005c05e86d10d921d0caa18a1f134a1cdc0458d5caf230a4c14a9790af9f125c26788d111a6414c435948914965284535411b82b6003c00e811902361ddc364800f002e008436d858d26ae17f42e391e90cfe155430e97610b7523961b3815b0dae1b4400782912f1e130c3c587851d9a0e8c1d082e306764134a8092f3226e5f3c78485f70bea239249bd36b001e00849c48efd126e1acabe7c6db0da21f5c36b83670f161e14be6c6d10d923d2c79386010d5a1d0c79987e51e795f2e3bb8364af93290c4c8905513fd5f0e097908aab031b5c368912908f60a541488399072a56041b2817502f25f0abe3c23708d15f0e36886c90e8a5f0cbe2cf451e4e1e4c79e57c38da21b243a282930522550c3c28a16af831e144e857bf8ffa0fc2bddc29305223b8c76682e91e79560630283612b020e6436b86d122525eeabdcd7b91ca55eee36885eb02fa005cbdd80b52f7b4b9428d57bb82fa17ac00780170182158c1fc57b99c9e1e4472557b7892e1a9413157b38f0a51eaac0c395073212ac23d817102de0a541488365021604940a3958113921b4414982912f6556063af95811486286c4ff87850e725ed6aad934caf673974aa15581892e1b44364829305221d14267954311a256044f757b188a6))))) (q (q (q (ReplayFast.packedGroup 6 0x5d7472b4d7380de01cc72a4d638436085472b975d1d4534c6254880a99d70034004820499971c64a0e4a9186de3dfc8ba92b09513124cb8a4a838d465c4a538c1a92ddd29ae29796e094cf0bdcb544a618a6a538221bc4372b4d24de253893694b700f487b4a55af1e5d62528c5792e5528fe117925294730c84b664a2d8a525aea508c6ef2d0528161b78ea893ff015c95449fd806e4f8a3acc2590eb127ee257938493d75084b2849d5894258ea245c48b2c3925d61ae963c911f0df4a6c47b188864b0a26fc00f2ae5101e368932c86eb0bc4665436988c2522a1a0c29729490cf62c685ff0bd10a1e1db87b0822f12a48488777022e454c937941083074d5c1fc93e881031b5c368912901020b8cad197ba810325e47a69581067a35840ba8dd302f63c9c1ba81711c4a03241488ecd0062275402e840713d633ac04084ab08f60a1c14b8369080a1ff47a484df0682223c26788c511a627f41e0886b1102220c41f80f50d46098c0cb818307ee25d441244df806227fa202c29109be285419097c487031b5c36482910ef2137c51a43758dae1b241c0433d9e9a0a44766840712f256044ea808108f61b5c36886c9001e007417389fb12f2560406e90af067a28bc447849d13b50cf606e90af12f227541488ecd2b020dd4173836913d633ac255833c86eb0a44766802b13aa0b9c7a6840712f2560404086d70d9238940b9816f1e4e374c1ba80cb070316542d287791e890dd64bc8e2502de42bc1c089eb114a560467584ab06ea290c19ec405139a2312065c33d019627fe87990fe880b0a44766802b13aa0b9c7a6840713d622944bc9581095611ec23b846f099e235c41584051c4a0dd41c0816f1456374c1a289fd0f2a21f444288be880b0a4476682e71e9a101c4bc80810dae1b44364800f003a10144fdcdd302f23c9c4fd877902423d149b5880b28023c242cf93ba93f705e4793802b05ce101c2ca89fb2776202c78497c521ea46e428e91b51e311016092807d1e9a0a44766840712f203740be85ef0809101e37486ed080e3d121b4c33d06d228541cb8a2a880b0a44766802b05ce3d344fe84050f3127f615382a91e8a0f04203c7fd1e911016385805d10fa220c44288390596489420384050a3a14c47a58e9f242e3c62447c9eb114a25e47a6958119d60a4476684ab08f61b5c3648a2f111e1ff43bc8f490dda27f477b8a0514360e5c18f831d14863cf46b08329005623141e089ff1e4e182439b8a76940b1b441718e5d2f7527fe1488ecd14360aa41cb831f063a220c5218f3d1ac220e4b63837493f716540ba85c51ac23c2417393ba911f25e4ac08a2f13d633ac1488ecd13aa0204255847b0da23d1426f87690ed60cfc0bc8175118a3c9cbe28d6105ce4eec4058a1b1e1243d418f856d23723bdc7998f1907fa223a4f5c9792b020a4476689d5095611ec434889b11a225044f589fb099e28bc4ff876b068a29f4b0289db0d4659924ffcceb05223b347a680811e8a1e541a687970ffa0ba406e80310bde3d2450d89fd1dee0c746b0817d00ae150c09292a9012927f614b829108660f1c1f88a5493f70a4476689790dae1b244fd8a2f093a0d0c4ed979b1e8927ee4bc86d70d920a5c14889cd09a2125451690af26d6581421983f102f250043bc8a351e4e3c242cf8f4493d725044688471099e28bc194833f14861e541cb82e91435275636b86d1052644a477149cd892a125c4e649b78c1a26a634286b093231b4400b814707f257ec3028685131b146c2f5498b8dde4eea4c3c9ff0d564b4c9a749838d4a597a4bfc5f12dd125e6040897912fe264424b84b31316133c468887520a626a44db898328064d149a78125130e5e443e5898c936f020426284c3130e52844c6498b81022644259897912fe125c26788d120a626a44c589870f0a5e9c25383a093170a4c14a9541131526a636b86d10ef61e2c9a6898ba172260a4bcc081132227544c1936b032e5e3c25586ab13d625e483b89a913161eec4db8987098226343e589b12152204a4dbc367136d27ae22a93f5131a13044c389e5a0ce4d3a4eac081132242bc254978f0dae1b4436d84c50986261c4c6878b0f0a1f5c21e87cb1fca26dcae89509135211924d8c4350752576a4d0d08d1dcd24de14a82912f95239666c8cbb06de33b20ffc4b32929059624d911c82370a5c14891f68103059408d978f010223942628021002e13040ff86db0da21f5c4d884ab09a223448298937134227544e889e50f9627f24f2c4d111ae23ec468905310ea4d34b0594b70ef60494533923d0bee1cdc33e808b13bf13fc2a749d5942254b49fa8a7093a319fca0249ab8a1645a24d0c4c1098a26c426888d120a624dc010801703fe1b6c36887d70956056c364800f268a2044508877b070248f42858743017a281439b808b1b4d24de4d0979f26892396040816502365e3c4e889ab098626c40b286db02361b44bc784c30fae1ecc255893709a223943fe88d111aa28fc82988290f962044b4d87f493570594040811b2f1e12ac4d5845509a2234482989d50f864d1499c89f693ab0594040811b2f1e12ac4d5845509a2235443284c70dae1b443c589d10952095436482930db60a5c14889d5085a071ca9a89df0cd21f0483c83ee93bf1344468905310ea071c0ad95bd2ada27dc3c293d32a62) (ReplayFast.packedGroup 6 0x1c1c7738f4b00f2215e18291a28e8f02447548f408357395c79b80e11aca02447a0854500b206ac77d82f70a0f23a4b5a41ab81223d0472b8f3701c235940d582339da2013491f86b8835710cc02c870909fe086c2a2802919e21b9417a8097106a20cc86491030552141c4bb83bb1caa0efc7738305083a118a070cf3701223d0472b804119a63b443728d230e8e3c7438487f11df60c746e488eb11de23cc42b90c910ba493c70a80e11d4608cc91384691dce0fec17491a881c300d4144818100c6084431e92191c5a0fec063846908c602d41dd82ab03560cec070825d0232375a70acf3701223d043f58e951e9d37260488f410e1201044bb8ea31eb238cc2b581711e5628b471347479e6e02443a38f409a4701040488f410a3a14b429f8f1d1e5601b40bd8e25017d334e0488f411e6e372406286b8926b44ac7734747a4ae1ae63f58f4e8bb7150c2ec8f2a8123176c37a8e57126a15b43a380911aca3acc94140919cae176c49a87471e56389c04886b9250e3e32495cf691e951ae637a8f8281230584014805305c60c7c18a83091df63b44773892b078a024441a81d921923a8c15491730d723c74548c52b2e751d1e2b68e27127e50546eb8efb005e28e46b2892b0e8e0b8c18a83091da20f147b64747927e375c37a8f9d0e8e471438f8f4b1e3a3b9c1758a90926b176c71386f51cae3cdc6698d651d6601042b88321126a3c747a584d700be1c3c79e893f1a4605ec6eb8ee7017e00bc064828b00d23a8c72a81811c293cf675986f50ae24a0a669cf370bb6389c72b807d00a600a410d8cd31e7a0b8c18f831506123bec1258ed1078a3db4795974f0a82024c6b988351e3a43242ab82a9154a1ba4821817c9edb3b9c7138053127e375cb6488351066432444282a305520a9c19d86b91e8e0b249eb913c9e7b389c37a8f3d127e15a43a391c51bae3d2c78e852f1ed93cf6713807d1e565d3c2a08d73238a3c726b9c053012620cc881912b1ed23b9c8cd8f4a99a7395c79b821b0052176c713805300fa00246b98ea300ee01d478e8ee70a5e1c5c6698f3d2e9e46f279ec6f5127e15a43a38dd71eda3d2a669c52f0052014c171831f062a4884b9d8efb1da220d479590c9127e334c8c58dd7068a3d1a6b9ce571e6e086c01485db1c4e014c03e81c7048635cc171831f06123bec77381d92ea202446eb893f2e9d35ce03e8f37198e3b446b18ee700f60b9c38e8557168a3e742a08f2a9ac7389c029807d0e3e01e47ce8f1d1caa5d3c29791fc998f01f479b8e27289e375c0ae888b00f6199472a871f15523e740be45db9cae176c004806f00ce01cc0388ea31aca3c74773820d0052452c76883151eae560cb608f371ae614bc663911522491e762b6874a8bb7176c768879d2d823cda3ceccf30bb63b444458f1d24063b9c0268e570f3a3594014821b0a5e0c547ab95831f22331e02b8cf3278e024c77d815b1ede3dc2445c557246d1e762b892368bb7395c2ed91d51dcd176e6f38d6505ce176c78e855721de178c2ec86351e963cac388878f1e8e331c18f8efb1ac6222c2a08f3d1d45176e6f38d6505ce00d41448cf309ae1c5c1028f2b127e375c2ed8f4b22a645a42978f37282a3bec8ba8f470dd20d14153874f282e21f449684010f3a3a8c2ea84e30d3d45d62b485bf1c3545a617391a0a2a7086410d8efb282a3cda102c7171bce359417382050a564a328a5cde71aca0b9c01586f5001201bc0398ea31e3a4fc494b8f36840b24e47a08de71aca0b9c102831f1df6452c28e852b0a823c7479b90ef0bc6469c32986351e96395cb018ea2a29724e47a08205063e3bec6f38d650056015c173892b012e20cc8dc90f79bd23c726b1cde71aca00ac17380571256025c41a90c920da3d3c4199103110a1bd46798635224a3c742ab91df0bc6395c7a583c50e2213d41548f610dd23a8c7a386591ec524ae10f82191e6e469c72b420592723d046f38d6505ce00ac02b86f521ee454c2ab856d1e3a3cdc9f88ea322d2395c025818b040a18d4935912525760fec479820b217e20ec13e96991bae24ac27e94a30379081649c8f411bce3594173802b22a6155c78e856d1e6e4fc475190f722d2395c0c5805719e645d44199699012e375c1058d631256452c10284c3212d45d649c8f411bce35948a985571e3a43dc6f4516992723d046f38d6505ce3cdc02b96a2a2a724e47a08de71aca0b9c87b86f515b2058c27d8dd6a24f34547a750f78dea14ac2a08f1d1f063cda6f3c06702e20c846f349399272375c067816f04a61e4c7a34939824a33c449c8d650a86058c3c8973c9273019c0b880410f223d2c1c290f70ade3cdc89389391b91449e05c83a2a1ef010405f90f3863a3bec3f88f3721674604854c7ed1e9d42362ec8f1ca0f33f947a550558bc6389a821d07d1e8d3f962eb8f2a9f97175c7a54f7f9a263d1a7a4c71700ca5cbc44388eb05965ae48924f3d8ca63cda772c2f71ac93b8e8c38f4b1df60bcc76890d32d353aa63f88f369d4301ac01f8f789d3f3cdc1718cf30fe21fac7a98efb1e9e031476882e91dce42cc73cc72f1cf2389c8c38f4b1e1a3cdc28e8f1d0af647240bd88eb241e432419d86231422395c1dd91269cf305c41be83a29c773404773866d10fa440c8924e25863a37263f88efa9b7344646678dd71b4f)) (q (ReplayFast.packedGroup 6 0xac01a804d1e82469c79b93f10e2e3a8c5488e2700de0812119c6ed00564f041e382f124f5013601a8091009a50047a782330ace0382119c04d1e5610749308ed0809b013477382331e3a024428e807d006a13c41808f2b083a3b4414182e100e201d477d8e272e9e3a8c5169115281910760268ee704663c7438482f500562a44713807105050c06048851d006a159c2e085bf1e6e375c7a383011da20bd49de820b042a1c0c75143018b8202442b384f1009a3b9c03e803500960a0c170801500ea09244ac81bc809b024428e80350e160bbc1808507106a20cc8649103009a10742b385530b8216fc79b8f1d1bae3d1c4bb82a71d4628fc768441d812201342788301006a176c20e8ed08bb73cac02685071066221445f8367106a4324177807d0056020c49c833b0f263d1c2e2817d074101361778091006a50047a787eb1e6e15542b392611e3a3cac0268ed08a0f015c17780910a3a01f401a85071da200aca05809704161ae42b38f37042a3a8c2ed87038316012c2e0895902451ae679589392e9d141e18080350e061076188916486030bbc048851d006a3bec6f78ed1083a0c046eb835b270242a220ec0351066221471887ed1d463d3c0c59401270241349ea4301804e015c28e9699278e0c02119c07904650c0679585671e6d0b861809164850700d40258cf305060bdc17a8efb1ef23b42141c2331e3a1c2414980910a3a00d4679841d1e961c941bf91a310ae0bfc77d8ed10fe200ac79b85671e562a44713850702b6058c6eb975d05060b848a1450780564ed220ec2331e3a1c2403e80910a3a1cbc01a804b19e6141c79b85830fe23bec1828f791da21ae46eb841d1d4608544bb91152e61107614980350096062c95c841d05b20d9c0a596971c4d1ae62838f37006a17042edd4010d71141e6558090846702442a98f2b04660efe3c88f4a846708cc42b8efa846702442aa8ea8812300d48ef8f4f0fda3bec01a91df1e9e024411e80e18fd63cda048c03500964c347a390e719e61d1c04885b5245d024602590d921ce06f41f085c104dd0136385802b1c2900d60488f41006a3bec1df804d05e608ca026c0351df602447a090a9077e013478e80351df603840488f411cae46046b292370a625ad4a0d8ed0877f013478e80351df603840488f411cae14742b78d6505ee0164283404d81c215540268233a46e3b42026c0e1006a3bec0488f41009a42cc6b2404d809a00d477d80911e8208cc7738cfd1bdd08ce01a8efb1cae01f40488f4121d6220c41c82f301c215546799099221a3a8cb6292f50bb648c4ba7404d806a3bec07080911e82395c67987090e161c1c78e8ee71e9615547559099221a461c1bf8ed11d4618d46b2893d21d60154106818107f632fa01ac0911e8200d438488e91e3900d607080911e82395c67982331dce0c1442c8d65006a00a4768804d0e060d647558f791cb60aec78e807100ea375c1a885311c4e3a8cba2815d041a24aa01ac0e104663b9c18288591aca02447a0803523463d2c1df8cab8ace23ba1dfc2331dce0c1407088591aca00d48d18f4b01223d0417a83bf1bae41f4b4d403581223d0417a8e57006a0384038807900ea389c78e8ea30a622a44baa8f2b106a159c864906b224d2166020856f047e3d9a1dfc2331dce0c140708e57077e3d3c8c08d6510b232acbaa92251d46389c708940690b302447a08e571b92150c42d8f2b2192348a1dfc2331dce0c1407080911e82395c68a887d10b20efc6e48d650082334a6e4c51d060a14c478e923523de44348eb8ea2877f395c68a888310720a241198ee71bc23594baa92ad1d46082c913423381223d0472b828b077e3b441748dc91bc2359402b8233008e375c7168f4f1a2a21f444188392d3248947958e271bd24232716c233008e375c14583bf1da202447a082e91b9237846b2805701c2395c6798cab2d325d5479597391d4532ae41a90c9054e27fe7a382c98ffa3d4a119c28b077e3b440488f4105d237246f08d6500ae395c01a80e119e208cc6eb82c91e9e1bfc8f485550ace3c747958f9b152227fcb4c42c980ae02447a082e91cae038468a887d110620e4b4c8f2b0ace32ac87b423385160efc76880911e820ba46e48de11aca015c0708e571c5a3d3c68a887d1106221441c82c928160d9c0ad8f532ba208cc7a34e2d81223d041748e57006a038437f84fd23d217042aa8f2b1e3a385649c8a911c4d378672b803501c201042b79181063a473c11f924301825afc5108f4f1c4e3a8c0288dd71a2a03248834dc9877e3b4407080911e8233f46b28041063a334a67ec51d01223d0417482c100ae14c42a18f1d1e5632ac02385d71bae348c43e888519fa0b22691c0e1054e3dfa655ccab1e8e348c1a28de11bad348e0488f4105d2395c01a82c1010621f444282c90bae33f62ec913c99a7147411f80c12d5e01b479585291e390efe02683111a0e3d1c0708091077e3d023a3c7931e550efe7a982338f2606ae3568f2a81c302447a08f370e8e3bec11980911e8206ac78e87471df623a479b80e11aca395c0148cf10dca0bd46698ee700ae33f41df88351066071c864888504860aa416583bb07f61192669c0911e8203846b282f503563c743a38efb1cae3cdc10d8545246a01e4182824323462d147a5855311df1e4479548e98e16) (q (ReplayFast.packedGroup 6 0x18d4475912480a3009c77380111e1a1bbc2b98eb1055241b41dd8f4f274643d201bc0271dce0bac02b80111e1a00b428e85250a7614dc78e8f371e561c748b985d91d4643d42008f4f20da21f444282c50bae44f2013c309004d00d629296b4804f004478680271cae00d46b280371da247547138053018e3bec7ca8cce806f00dc01a8d6523aa513c713815d1bad00de0708051006a35940088f0d004e395c01b871f23aa389c0298093106a43241418efb01ea4a6c76840f585e23322049cf95012503860138e5700223c3401a8d651e5614dc07080c71df60dd47688051006e4754a278e271bae014c06485a1012620d485a883d09de03d435d89fc81c34754ba740c780223c340138e570c4e0812028c0351aca009c72b8219041a3bec70b8ea2806b004478680271cae00dc679831b00d63b449dc8367006a375c8ea8e27019228e479585a102be461c7a5805101ee0d147a3933f0a3a15948f38f1c80a320fc471878f1f3e3d1c28e933e806b00ec02880111e1a01ac0138e570c463cdc2bc830b0182009c72b871f048a00d42bc91771e9d01460088f0d00d6009c72b8e2f046a01363118f36806b00443138f0c804f1c7c14980270c6a00d46b28a5100d6471c01e92891e6e4ee42608e55045a296c926897b20b900d61708f2b00223c34679807d005a14dc0268ea300aa00d476891931d5a49bc77d80711e9e084cba786eb012620d485a84ef0b3e16847a38cff1bad00d60268ea305c23cac03e871f19e6014477d91d5006a0b6c20b8411073a48141d1405180223c3429b802d00a25b140638f4e809b0b84795871f052633cc0c58e1700ea51a477d8ead06ce04f4768804d1e3a45cc79b821f01c200447868537005a014c0b09763012e375c419804310824824011404d99e601d47568ed11c2e3bec38f9469027a062c0088f0d05c23cac29b802d00fa0a4c27f80592ec636e46eb974f0086013404a857d106a08c469342e18e3e0044786874b0ae63cdc31090e11e9d0146b6282f110fd009e0138051050700447868f85050506263108f4e80a30044786802723263b44795818927723dd4028806b1e3a3594292850311d642d4ba08f470de20c32141cf370c420816b3a8f4e83133cac01ac37f1e961e3c01a404d9e564cfc1bf8f470f1e3d2a013c74b004e359477d8cf3009a3c742b0855d00f23dd479b8ead027a3b448ea80111e1a18847a78d651e565d3c90980c7906a42d4ba089fe809b14740088f0d004e35940168efb0e3e13fc02c804d2cf24ee4a3482db1c4e3a8c9cd8213018e5d3c8fe40c78ae609243328b63167204bc3018aa8809b475477d80271aca04f428e80c7009904f667982f11da201247ab958306f60f6c83d40c7804e359402c851d1df6004478685731e6e140c479883b0c424f047a7926f1da101366b2805900223c34016974f23f20252013c29300d600f49dc8367004e47b40c58a5b0a3a1594011815b027a3c740638e2700be4794281402780d64ee438f91c7098233cc18d8ed11d463d7c21580270a3a15dc2b28f2b1e3a018c02640e1a3aa389a026c0111e1a140c47590b52a3200d64988f46804f00f4149806b0e3e471c1da802309124ee42608cf32522428c9884011802235940268f41004e470c7734027806a01347a091a71e6e00446b28571004e3c7416080650e2e03848f68ea31caa379cb618f3d227a5abc11c85091df623cc20096aa81c301347a0801101230c846b2404d804e3c740088d65006a024428e804d1da203840c488ed108a0a0c713805f05c201a41168a5b1c5e056c6eb80c9026a09cc92690bf0c6a0fec1028ee705d249aa102c091002235942b582051e550b860088d65012215ac013828305c23a3477342e1804e00446b280910ade3cdc72a8ea3031223cc92780e1009a3b4428e8f1d006a0ba4718926b0fd63bec1fd8f4f04720fa42334283809a3b440088d65012215ac79589391dce08168c383be831303840088d65012215ac795856f1e6e14740138f1d0e1200d44bb8a2d1d46389c0b88a5a81c300448798d64809b02440088d65006a01347a7940127020fb4937904d017206fa026c091002235942b780e0804f00446b28eb30ab202447a04011809a3d041028ed10022222c78e4011806a01347a082051da2464c77d8cf300960a0c7518f7d1dce0bac02b828b234e3cdc10f8291032e33c426b852f05c2389cbae80111bae031c01392ad103e258495d8835106618dc41e888523520ffc1fe8189246e49842b485951e56058c07a80f7093a0ca423c42e1840a3b440268f4119e600d402582831d463df47738717234e3cdc29791931df60bac4a78f4b0e320c54a278f9d1bae3cac0138a90850700d40268f41234e3cdc1028ed123263bec10f807d19e6071c12482831e3a25247738ead060601c46634283806a01347a091a7040a3b448c98f371df6155c8ef82338fde3d3a102c035009a3d0437a804b040a46b478e4205805600d40268f41234e3cdc03e852f040a0b8c17382f11dce3bec8ea871f1c2e389c7ce8ea32e9e08546b18d72840b00d40268f41234e3cdc297805909fe00ac1028ea31caa0854b524205840a3b9c01a804d1e82469c79b852f005601f470b80751df6087c1198f4f23be15a48ea8e272e9e35ca102c035009a3d0437a804b040a3cac2b491e8840b) (ReplayFast.packedGroup 6 0x3d3c7a987fd1e8e5a9c0d54189804e3d040c48f4b11de06247a58305006a359402890c903b208146eb82331f2e389cb4b8367073908ce0138f4100223c3419d835d1da20bd46804205860a05e41b083a483b3009cb4d8f4083130c1401a8d6500b2009c7a080111e1a00b402890b5195a16548648cf30e4a0e3442b837f05b6389c00980090822105c91188f31076062479581d91e8e1b9c6eb817906be04720ecc0111e1a00b40138f410dc633cc3a98d0712d23b447a782f52e4d06260088f0d005a009c7a085a112765b1c6eb8f4705ea328c7684051804e3d0439c8887106a00d46b280111e1a009c7a080511e6e34cc3f587f11e3a3d3c77d88e902fe497c311820b042a395c75183e9246a119477383fb059505fe02b80551dce48d4751405180a23d4a070c0271e820d9c1bf88bf1dcd014641a80271e821cc40288f1d01c23d2c3c881aa81c3004478680351aca00b40138f410bc6389cb638fe480a323ac0088f0d006a14146b24035804e3d0401a8ee7230e3d2c3c68f4700a23cdc3f580e080a3004478680271e8200d477391871e961e347a3830700d648340288e5682bf23bc7a54093aad60c1c7ba955d06f60d9c8f783fb0e564964713910d0c6a01ac14980271e825ccc3298e571d46060402d80931df64edc10783b503b6008c42d803f219243ac7684093aad6375c06480111e1a00cc26a8cf31d424664768815b0512208201ac0351da2024c8698f46812700d4768803f004e3d040088f0d0f263cac1898e1d02f65abc78e80bf012642d43738dd706b6595c83b82b6812701944759222806b009c7a080351e3a024c7a387930f1a41e2049c0351e3a01b404980e185923d3a049c0111e1a009c7a087eb0c4e1fb479b8e571df60c749064091a43a3cda041c0111e1a00e40138f4105d21b8c47590b5219232b404182a90b2a0cec3b583bb0f763d1c35e8f4e809b1b4c3bc403580223c3401c80271e820ba43718035063a3bec02688eb11e6432492782a9087246a2026c0271e820194911403580ca004478680271e8200d4795817b244600e417488eb11e64324927808325620cec1cd403580223c3401c80271e820ba4371927f15b205d40b88dd71c4e42848cb8a2c804f004478680271dce00d46b2809101260384768804d1cae057c11c817f2416030cb57806d02ea3cac78e8dd72256465c7cf417f804e3b9c0708ed1006a35940268e5702be08e4049809100223c342bb85651e563c7489588eb11c242d47a390751f3e16546eb81751cbd057e0268e5701c23b4404980351aca009c77380111e1a3bec172817f1e6e057c2b28f1d1a3a3d24751415f81c23b440138ee71df60b940268e570126024401a8d6523da057a0bfc0e11da2009c7738efb05ca00d46b2804d1cae00f404980910af245e40afcf8b1d4501360088f0d009a024401a8d65027b15e43a540f787c63d2a070c0351aca038479b857901221d2a070c0f71cae464c07040f78022188c78640e19df6024493782328127024401a8d6500223c340498f370a423c742998f2b0e3a05ec90a8deb0de600f43124091806a0242049c51d006a35940088f0d01263c7428f8a391e55024e0088f0d006a3594036871d241a45dc72b86271e9d00d60088f0d006a3bec049853b0a6e3cdca0a8f2a8127024c0088f0d01c21bcc0c440e180223c340498189006a3bec070831f23821b343a240e1812600440708f0c812700d477d80271dce015c0088f0d005a3cdc0498ed105ce0c7ca0a8f2b2232375c07b8f4b1f0e389c0b7813d1f063c7466688e106ce3d1c1b0839e827b1bc43c78f4681ef3cdc01a8efb004e3b9c0498ed1282a3cac18f80111e1a05fc7a3874b2e82158487b88de81273cdc01a8efb2326395c18c86f700223c34a0a8f2b22163d2c3c78f4700a33d4c31380378ffa3d3a01ac0271dce015c0088f0d005a0bac01b8035111a20e447893c7012e3cdc1098ea322e603d201bc0371da20044786851d0a4a3c7438e941c806b009c77382eb00ae0044786802d006a237c473883b278e025c79b82131d4645cc87b4035806a3c7401b8ed1004e3b9c175805700223c34016807d00a2389c06385d71e565d3c04a80931d4624cc0ec84ef1cae167c18a8ca51e8d024e0088f0d006a3c7401b8ed122e63cdc3108f4f012603863118e5681270c549374051806a3c7401b8ed1004e3b9c17580111e1a178c7a587111ec23a8c18a944f22e6375c79b86e70c463d1c6528e56806b00dc7688291004e3b9c175805700223c340168913256246a4751836707f60144479883b278e00d404b80951e6e395c105815b0092062c049840b2a49024e01b8ed1004e3b9c175805700fa5d3c0638573199501460138934806f009c77382eb00ae0044786802d0dde00dc6678e5700a220d441990b52192440c68082a920da0cec1de83c301263cac07085d901eb44ac78e40e19e9e1bcc19d80111e1a41d42ca9103110a009c77386ef051613546788e27018e02647a3833f0eca175c78e871725624494496836d0c2223343d140c79dce3d2c89e8f928127004478690750b2a009c7738057005a4464ba08dd71e8e010c8fd973f1e963e1c7134051804e3b9c02b80111e1a00dc6678e5705d610cc016807d278e5b1404b80951e6e3a8c105818b22e63c740288f2b2e9e36e400795351a4e)))) (q (q (ReplayFast.packedGroup 6 0x76625995f48103062414a8297010233844e681d8852f1b5c368878b003a062414a800f0242057c4bc8605052e425c24882b703b23c9c6e985a50701076667097c10966133c0ec88d111a6414c43582bb27c24d3c50542bba69e27ca15bc9790c0a1b5c368878b0312057c08d82b70526003c1488f251abe3d147658ee11f36015c78b97630f223c1c7bb8f3a856f007400781211ba10a5e4bc860519d2338c3c78cec852b057c4bc86d70da20a4c14a8297052256041ca83992b8a129c50b836502de1e2c472415f92f21b5c3648295052e1de4ac08395073257140af8a171436272412b84af092e27bc0f3c4cf11a206ee829934e823725e436b86d10d92046c0dd8779072a0e643c582b6837725e40ba817102f606240ad86d70da20a4c0dd910123b2336465d8cb12d8601740648ce70e161e2c1b391d08377046c4bc817502e205ec0f381bb21e1079e36b86d10bd644a4400909683771b24888411b92f205d40bd924712f205d40b8817b052a0a4408d8481103250241b28cb7196256dc51a411b92f20a5414b82bb12f205d436b86d1001e008485781e7212e44a415b831d016606ec0de811a856f25e40b8817b05b506ee4bc8175215e05ec0078021064202cc0dd41e792f205d4857817b03121b5c36884a303ce08141cb832101661e2c0078021037706ec4d797b8840b28943b58a1483cf25e40c4817502e205ec0ad86d70da20a4c6e88ee11c46032434684050f160e5c5128a1501e627220c4c2b712f208140b8817b05c60a4c148818909021a746848cc50bd2202c8f58ce683130b8c0f38979040a0adc0ba86d10d921b6c14b82c9073a42bc17082df10025df43a2829305223464a7d845303110bae36796452d9d0b864bc817105c605ec36b86d122520b6e2f586d1001e005c35885632f7a0302164c979052a0a5c15dd5812b890ade4bc820502e205ec17186d70da2003c00b83f9047e03042358563094620642f59129212d0a0e89485ea846711ac6b4420585260a44b0d954283cf0b8c14982912b463b4c7a182e91dd1076651595f5149506ae25784b113ed062651789db01e629f20bfd77b002e00842f5899107f2194c8c1415f84aa129484b4093a0a621d4355809304ed03de3e5801081eb1f2400840e1838e54da063c6852cfd031630085e881274c2c9a24091898a5712041ce2903ce3762038c53b1ab9014e33f86b080a31f2497c86752bcd00de2d0851f20ea465c492402780b60324410401180223c340138f41006a147429185350a7a14e478e8f2b1aca3cdc01b80931c3a268201bc0271e82004478680350a7a359429a8f2b0a463c7401b8e1d1da100de01b8efb006a14740088f0d004e3d0429a8f2b0a463c7404885391e6e14f46b28051046a08ec7518e5721d621f44428f6101263b9a028c0371df600d428e80111e1a009c7a085351e56148c78e80910a7a359403685391e6e024c0bd8ee723e602f472b800d21d621f44428f611d46194c2ec9182806f009c7a080111e1a00d429e8d650a6a3cac29c8f370a3a08fcb91403580223c340138f41006e35940418f2b00a23bec01a8835216a5a9c7a38f530ffa42a201ac027002200dc01a80830afe3cac6b28f4100e2014c1df4071804e00d40088037010615fc2c28d6500a23bec7868f4114ce3a8c329802d00e23cacb638e27012e5a6410582191bae54d46d34051806e359401380350022020c2bf817f1e563c3401680711e821e443c98f4b1e8e3d4c062883510664324442823301c201441ce83111da103160138035002200dc041857f1e1a35940168071012a178cba740838c0200d2029c05320a900de0138f41006e3d1c3a38071006a009c7a080111e1a15d40bd855f1e6e3c7471287f10fd63bec7a780c5074a3b4419d8e791c7500de8698ed1006e3d2c8c38ee70106009c7a0803505923d3c3f58f370ac603d201bc0271e8200d43c88f2b1ea615d479b87eb006d01c601a80271e8200440388f4701ee3d2c0638d650f223cac2ba8e9e818f057c77382e3004e3d0467982f705ea3bec0638ed082bf009c0af8f4081ef009c7a080f71dce057e17782e91aca434c76840f785c6009c7a08cf301ee031c8c38ed105ea3592038c0350022009c7a080711dce0bbc6b28e9f0aea1d1a038c0350022009c7a080711da20bd46b28e9f230e15d40af407185c6009c7a0807123461e347a540f7804e3d0477d8ee31dc901c617180271e8200447868cf300260024038806b00f2389c6b28f1d05ee3bec1ac818906b60d446eb974501ee1b9a0c4c359056e0aec1ea86c10d860ddc16d83392491031e37e835d1a0e0ae4005800907be0f544b183770d960ce492482d88123009c7a087071f95014686480111e1a009c7a086e305521eec01b4035804e3d040088f0d006a35940168051216a32b42ca90c90dc61ce40488f2b0b421e4449d8dd71e963d1c7a983610ea61ff43bc8f4f0dfa1eec1548ed08123009c7a081891e3a33cc7a980c71dce44342eb85d11e961e347a387fd1e9e1fac04840c7806a35940138f4100223c34016873903123c74160805703563cdc33d85d90bae025c88f80c68313009c7a080111e1a00d46b286e30e12062477382ef1a663cdc0ec81ab1e55076601692a683571ab47a94189804e3d040088f0d006a359402890b503123becb9687ed1e6e) (q (ReplayFast.packedGroup 6 0x13422bac6690d71152e36d85750abe152c4f085f12172274c3c287370f32250482994a1297627649d289ec8e071cdc84f94a08a9742bc36d8a55098a4eb42af854b0e060e841fc80f92ef60a543434703a75a4dac85786e701f20e822a5d0af01ba1b6c52a84c509864eb49b585950abe042c07f86e70dc6152c5248989148226b4045882d2091152e85780ff0216295426193ad26d6157c2a546e38be217d44ca454b8f0a1b9c26a84d70dc629a44c789b30e6e022c3cc854b0dfb233c4a546e7835a0bda371c4d509ae1b8c0d8831b2c3e0bbc0fc80770fb21f2c7f946e38f0a10f4a50896f12e620ac46d8799220a1cdc2498a588dbb068c43346db8aea271c2af8a070be2135426b87370cee151c46787370be2252c4ae95f70f321d7c3b587851a6227d44fc87b30ff6114c1c989f08aeb15d424b855f0db617c4503899509660514af98a4914d253cc26746db8aea1b6c4c2855f140e135426b86051e023c448dc95c08db7125c2ba855f0db626542598737217226243c292f1099d1b6e2af81450c0a135426b8f011e2246e479187370e72292451093b1073228c2368c6d10d5609442af84d509b6135c26c86db13c217c435088b3118e25c447a8901269a16a43c686770a8d1b6e35284970962094426d84d90daf22cc46c84ce8da3094426d84d913ce1a8c35588b311b25be2364c4a52096003c136455f8abe59fa35ec4552f0918ce259864a8aeb17d4319455f8aea19a433f86850abe12cc32586b913851aee3dd96ea8d73135426d86a303425b4ca7f41838fb2060a2afc575096619fc334855f0c96284c4f68a5509861f6407b8a728c97136c26b864a8d2f1f24346d54f25f1192e3e492f90d4e553a324c8b12b3118de43994fc8aeb157c50086010c6e277452a86b10986131433f868514c6291454289b903a652843538eb50ae918de12786010d46157c50084db09b242e40298a45150a52ec35392c88c67135426c94890d4a4af2317c9cf13a60e4c4e5462588aa58ca310c2c10e72022417d457589b6135c3e7864883ef15d4092827925aa21ec3e1897103ee18042edc50b23ba535a2dfc0b502f915d628594b08abf157cb3f441d8aea10722afc6690cfe1a142af89c30d52136c26b87c90aea190a2b2ca7f13264db44ee455f8cfe1594487855f0cd21aa42ab8575923625b4b3e455f8abe1a843518a9313da2a148268a3b0ae742142b8d74d11a1159633f866911a624642b286890aae48ec54245658cfe1aac48c866904a2136c26c85570d2e157e33484d509b618ac0cb81a126d627b22abc4db09ae074432245538c5e1a2c31945078812505a282c29928a9140e281900f0a4a4092281c53d0a623fd2222c4452b85120607597c328d911e61d7968488cf136426d88b0883b1a2c344840b8f92190a202c76f035510063cc894726990ffe21e844308722d9a1feceeb1de6148c77642eb80e643ba00ec2eb00390fb60d6810481370b9404d43e3808215c494243df808656cc0de43db83e216ca1eac7172e6e5cc20b4c7390112115c97b8799045205a417e82fb0ff61fe43a7878100b61bb4b5643c38b1a0a5c1e0c255210e1a7a1dfc4a928910ef62fe915c873f120c84d439b8bfa48e200cc065003244aa1c0ce4506f70dec0d181a916450dee5df81a116d102ee0b680ba801f003cbae4375801e5dc21b6c00f2ebd0d660079752867f003cbb34105801e041207ec00f01f90c6e00789d48633003ca3a4311801e5882186c00f221d0c2e007960e8607003ca334301801e572a0f8c00f03e10bde007950485e3003c93142ef801e539a170c00f27410b6e00795548593003c8ad42bb801e4bb215bc00f243d0a5e007840a8297003c0a54295801e4eaa149c00f27510a460079312849b003c95a4205801e24a20d5c00f0db9008e007802280c301848d74189933a20120c1c7cd002105fe0ba954282bf1284b02411ba1d2415c82440cb8ef234c2010c3292a2d0076b228dc6802f04340a3975a801f003c9748978801f00742c689790bfe1b5c368801702de003c89485e8801f00744bc801702de16342ff811b0312056c364800f0196425c40085c723d2008436d97890c3a16ea065c5950d920a4c00782911032336466b8ce3193e032c4c591e919bd032e28e82930522336466b8ce3193e502c41a90b520ea337c65e85570f26339a00bc01d12f217fc0c4977d21e2200400b8a1b072e032c84b815f0b1a1b5c36893570f16343a0afc6d70da21b2453b874319c21e2c39b8d2a8197005c4bc818914360e5c521801d0956032c0928147130d032e36886d722524f4a00bc6d10dae005c894848712f20074bbe85ff0c95005e4bc817f072e0074bbe87fd100217fc878815f0b2a046c0c4978f212e273412b8c9f0356005c659824d12f2056c3648293001e0a442678cb119de336466b88d10dda032c46283c10552220c41c93cb281505fe4bc801d02be17fc08d920682bf043c49b40818bfe0434923401d83120a540af811b05260204698978f0956007450d839d142a081485c84c113de286484286ab11a221d4829956d10261024770401d8da21b5cbc79129095225e436482930db60a4400e860504de060c9b5816f238217ac192856121e902064bc86d70da2020485c878b028e18140bf408183120a544bc8081072e286c5128a151392) (ReplayFast.packedGroup 6 0x42442c687770d3e1e9ca3c92470dfe4344466c00d0c39222e0d1976c819b0334567888b019a2b3c4668abd2a3a2c32466c8cd14a9222e554906f11152336261888a917f12cc8289314819b12fc0668af5269e25cc46d88bf161a133c2498aff20ee48ec55448bf819a2bd49a7897311b612fc55e95ad161921661d7845b28f9211e960904f2ac9033635584bf10b22bfc4238255161a124c26788d111a6235c43a9053113a22dc44a956d2806204c40a81c7024a1f0c3bd84a908921f2c583958b213a0b5456e82c1079e2bac066824d15510f3e14d82f90fbe4d24ab083ce91172c1c43fc7d901ed216635584bf108e0954250907715524fd458384c1075e0e1c8d9848f15d60c9c19a8b0d2476115424a88d111a6582caaf93f920a62274092877b038e204c3e1909d05ae0b54188829306061d7c1fb82992af1211e55e846706ce12fc4cd8b0d092e133c46888d310ea21acab69403290e5d3458997b701de060401340cd93ca2bd419786ab0962094419d960b0236134458388d1070e130443a905315fe123cab6881509260e9c0e6877d118a033409b88470659215e3f4801090831bfc27a41f1866a07c241fc147067920f630b945c891b16443b8848c907712bca4a48398a1616342fd85e48c13182412a858d2f125d2c34f813f02861864011482d815a561c05180228e8f0a5413f472baa92024c46847078b82135a2dec4a90c8a4e642de826a8daf029485786d18202044c01146b9820a42ba346c6f30de234c2335c5170cc1192e0678243290a00ec01145db902620543e1877b0bb5155e1949060827704ec14085572eb5191602591df261a34c2319c3c51de116f665c8d308acb124c3dd87470999157e0a382812eb64eb42abc0f90529152e30c81f3036249ca2a4c1e103d6041227dd36b028342bc07c93ad0dcd04ee0a0813b0045024e04982cf0749136e9b590af275a040437344d98f921ae226bc4a92e8609ac025940109fa1bec69844d5834616f2233c4fb08ce157c26d84d714f22a1433584d513721a9c26c8a0120de298c25c87cf0d19136623384bf0c95135623384fb150a15244ee824f0d46068426a855f14f219ac26d862b121a136c26c86a7118d152627d8467150a157c53c866b09aa136c12e86d10aae246448e890f11f618ac35085650a9615222abc4fb08ce2a14353855f14f219ac26d84d70aae191450081c703a618ca368c467032e068c6f28a568d73113c3fb464b89f62a142af864b14f118ceb5e8a628c5f1cdc3f9457581861d2c6ae454b88ce157c2fb8a7889f715d42a5868108ce26e42af8a790cd2135426d84d90be217dc53f89930aca093c35181a10c56243446386ab1402051c27d45758a96119c2af8a790cd2135426d84d709b215d450082510d561cdc2a388f5118e1a84ba48a7e8b534f3c9ef88048aeb119c2a593a514c6095c26b87cb0022346c32a864d1e220a042ea869e8a97119c2af8a790e6e19dc26a84d70a951536467895c88cf15342ba84670b52279c25984970c962a4c36893a5217229b4ad58a4c8b531b5c9ab86690a9a18cc35c86a3049e157c34384b326ae153426d84d90c5e1aacba688b311a224344b885a9102518ce31989ec8daf15d433b855f0a9a135c9ab85fd0b1a1b5c35c8707138e095c9d284fb0d3e48744ec81470c9a1f2c4c085f720391c1e22a974d29551b5e9ab86810aea19dc259854d09b613644cf824f092e1a8c383872b0d561b5a383d3570d02163412b93a50d3e26cc32680f68a9b119c416857526d6065c2a6810b133217dc39b84d509ae19dc2a388f711f2243c4a285530e0e1e6a2a6d36b032e42bc233882d0aea12cc3258a930e6e135426d84d7146e20e430280f907f24b9433489bf08aa4f4446888d311ae2354829890f11f620a431585530a9a1fe434487bb011e1f0c3e5931514ba289c5368a4d06360b3c22d81fd085920e651b936b032e12cc39b84d509b6135c4cc85f70cee151c47a88f711fe414c48788db0c56154c9e886890fc6204a416c55f0aea1cdc12a84d5209a4d5c2fe858d0d3e4db4857936b275a063c0808023105a1a1c30e823d0d8a1b3487687ab23d21d0c7db900b0fc64032416d38b02aa0e823a3c8fd0aa516f63dd85528aeb157c2338a8b0aea27849ab8669209a28c424a825509aa135c2598633151a1a044dd8455215e4dac266819711a6243c2a987b31a6216f42e2921d1dfd15d62af87470cd215d44dd86810c662a323a3c55f08ce1d1a410c04722fd1e8e14a828089f716343b285fd27a60ef428a878b0d861d4c8c884fb0b8d1d962c682572766055c9e983bd0f124334b2c46d188ce1b445064747a6ae2a2a138d0e724ce09c2325c6710c950cfe252904b01fe09b4088833e8e57271c35c89a28a93135426b808b0a91060e1fd81828dc71f64008462f8cd21a04317906f0fb2004431987cb14e518be3198a128b5713dc27a80092c9d16a633484d509b618cc2d586810b5227b22d5c4d509b6267c2d4c6290fc658ca233c6a108cd152e7818f2f23723c4a233c4d509b2136c2a586ab04a2231c48086e30b521dac2d580dd08ce25ac9a788d10962133c2688497215e114c31746e38a961aac12884d909b6231c46884b10abe17c43719549099e28c424b810b13c11c96020870b80da02f2383c75f0f6634c236dc8db087a))) (q (ReplayFast.packedGroup 6 0x562c0ed82cd16920eac1e788231189054612a864511a221d48299403269a4d14092877b0f96538c2f485eb16ea164c2c8850f02a119164ec84d1070e10f45ba4565895217d40b284b304aa15943228c11190e1aac24984492b5e4dac82c93f92abe234446981970f7604940e3877b20a622dc4d883d1268a324c1d387c306ee4272322c5f509ce19dc26b862192023c022b2d07716fe135c343867709ce24047fb403582ca00d460986ab27ea115491d82c7192a234446b812510ea414c44a956d269a4d140e381998ef61f0c84e958b0c4100d60b284a9096606642fa825506ce159422a84d111a6235c46a88b7109e22544158865105219ec0b4803501ce0a3c4df8a5e806b19ec22a8bff17c200d40d189bf25de0b3c2608225074e52e22b2c5f509660d9c91d867b11a6235c46a889d109e22544158865105205a42b280e727ea29bc42c8a288acb00d42608387075e15945f5403591ce1f6401a419988aa134446b884f11f620ac0cc462d85aa42722b2c48f092a120619389c8833317d439b867d2bee022c49285a70aa105962628a54818b033404380c502ca2f5c24b8c79095e133c4e688d111a6414c43594a1192a41bca7f8b8082cb031406689cd14aa130c4c440c5819a021c06284b3292a2eeca618b9302ca2c9c837899082cb12cca4a8bbb29862e4c3c289e90bea48ec46888d720a620aca5088110e6a1e5c3c1877f0f3225843e2875f0e5e1cdc261892117aa23c4300850120ba42ecbe240c5810e033425981652986293c0738b6320ee031c9b58c69018a31da073c6ab0bea115491d960b11a2235c095812710ea414c427882b2ada20549a2873503921e043be87c51242209404280e702d5059624084b302ca2ce483b80c726d62ffc0628c1082cb12045fa8785141e12cc2fa923b11a2235c829884f105620443c1877f0e6a1f1449090af01ba0594898816b005204b409481991049120652a84c326d61f640cb801113161f2c0b28b750026551c4c941658f0a17d491d88d111a6235c829890f10564c543cc86890d1e24a43f2862c818b065c224867709ce1592043c9ed181a12040668c9b0bea021c62d80ed0ed605945e886a527c2212c4378125120a20ac2d785870f2e57dc3bd80c482cb326c0b2936b018e191464c867709ce24044bf416593da303424084a9097e326c066808718b61dac35585f521561dec076891d024a2dec4298c990c02552c2f4415189520ebc42c830305260c44a2b826a829f005428d4087894e1aac25f832f193617d404388090ebe42ac3bd92f317a203ac48e8125029e13041c98391186e24c41b08e08829f323c3ec87cb06c23832043cc9b0bea12fc197833b04a20d9c540814f17a203ac48e81250256049c426887f09820e4c61b873908021dec3c0839105ae1df416a8151190a126c0b2886910de414c427882b268a05ac39a87c5010e24844648825091b208c1d588c482a313041c383af08ba054412d869b0046123426f484d923a04941978b7b10fe13041c98c370e72115c044840102d61dec4268391112651320a7cc9b029e27bc9b580c70c8a326433b84e711fe25fa4f7c255094e1aac25f832f193617d45bd887f09820e4c2478c37076a1ce4044840123a61dec092839105aa4eb401140c5818a32624f6d0b90903033464d85f518e627b460689ef17a21aac24049ef9936303409785f52bba24724f6cc73193603344f38bd12762316c25386a501d61e1425e899f16f64b643af880b0f660684541867b264d279e52a84c310fd2786223867b034615924eec4972e2d276e1c98ba093b35524268845516ad2756aae802293a7044401149cf892e124c5e149cd9826530c63c485d8e724bdc3dc87f4800f076c42e8006911719ec44549cb866a0c0a4e4c0ed0ed60d324e3c7750ee206aa4e1cb27292a2e024dfc7bb0346576a39ac7350ece1e6a3bfc77f0ec21e5a4ddd52b2e1126e63e58c8e93671f2c618414b898a266c4d9814b20b926ce0ef85b2935f1cdc20049ad8082092a4d1c7d9131600424d0c6852179004e4cd84a5049a09b400986e6933f41bc43fc87f191d267685c8b9291e712bc479499b894a57aa4ccc5f72a252656412892093271f2c62a49918fb2588c008498f8e7211343fd498b8f965a524c4c7d9130f03dc64a49858f9632524c0c8d310d653fa4bdc0c31ad125e649c88d092ef562c1d2496989e2227a4b0c4552f0a2f2a35ecc130d7a2e4a310c621187923362b884ce88cf23348f4416988ce05a2013c467004d207e233881e8f6f119c3db482788ce209a003c467000d232623388c89243119c490492f88ce24ba35fc4670d7d232e23388ca925b119c496482588ce209240ec4671039257609281c70501252e25884af17e9252625288e2928f0b0c6db493b8e6e1fe249cd74d17d51b3e8c8930d2189007600e86ce926f1ce417d45cb8b0e172a2f9c0eb0be619e4bc04935ae9a21a2499c75f1257163444f869f09ca503a494c7df0f312496045951490a7022c2fb873702d6214c3cd491da116500a48cc50f0779244e93390e704d5240678788ff8d5a3c0a47ec4e50c510b261a782c90d0e0f0c287915c91eb128447148f3895a31b2477c14b2acd036e2c980da91d310eca1d48e78f96301a472c739269211349a548e384de09b402188e189860f6c067905c919f) (q (ReplayFast.packedGroup 6 0x45241ac493d927a28343304a158e3a197a3a3d3550e8d284e0478862941f06fc72c4747a43653b43a34a0d927a44fa505c68d0e85141e38a850693e302c4279857e93a727c433245118a221d123c5d6f31ab1078e0f189d28ea71d4c38c878a940f1c5c2844a018256049c41249ff91ce119a4fec3c72d0d1446288871b0cc906562448195226527e636290a48e8f486ca59874693ef1f9c00849f5a30e35da4f9d14526d527c630b87d693df49a48ef880a850f185c14345138a260b4403d42878fa20a1a179c57b05e6160a4f6c5150e321792172d4fb05ca0bb4a6242e59d920b9476f42f3808244da10ecec5043a0bcc1728fae843b3f1c1748fa0840f081c69f8d53043a356a4ecc69b13b127aeb6c8f1293d3096486349e7927a450433249e1af16535216cc93d26aa4c0c16c935f2969174e2e9869e93b74c3487849d9ab6a123a4e9c683268d27362a285391b090ee60f983b892c325847a149c7858630d24e1cc8d09ce322a4e0c49f20fd26c647382b6933f13d437f89ea933b142ca284999892e549a4c8c29526b926261f3941092f31c7433249618a463c7a49cc1a92c6924ce5de81a116cd24c65e6957f19010246197809092574e945e249299e223c8c29185311e0201046ac4925808249a248cc4af2b1117762ee921c91cf0964aa646bd8082012c12141038d7a040c01148c9a46e4c341b248b5abfe2a8a44dc4552bf9224e23283ff1de122461b78edc90ff1294136485f8ee249546984853938e0c421ffc85307fe217a0fac1fd03ea008a42fc45508922d92429c3ff16de113c63d484d888630aa425c467215d209e1d784308d7b1af401148238fa61f4467d477fa7262984b7a8fea822303fc0884703852e18648ce86608dcf3eec6c085251f85140e2818a228d7b44cc940411182220a52322c03d04d518a64e38d308acb0ccc1b24505ac021982246c1ef2e19078e0f681e288cf03fc4e943d1865e1304ae3834f876a571218cc4a50c32412c136811103810bde036913883c7078c01142df8d06008c1b6937681b7152ca6d82ef052e07e414a913301b50b269ce8483273e07a40a682f70dce4d720dac4a503690a7e1db9724809b123c1ee92af1a621b14026425f802a00240e041dd8f0a1c0a0a8d521113d03162c9830280ff4d9c35b403580fe0314066803504be07740a8829f175e15cc5c9429f8966125c0748979099d07763bb919101ba05460ee8b93053e5d34468815083bb12cc0ee429f9776530c5c9425fa172031403f80350742163412b869f0c1e17f48488777119e1ecc876889f01ba139437f846712ca4ecc259825f018e0774593425fa4762344469905310d6243ca7f867b1776563431441dd892e1a8cb8b41998cee039e3dd87fa80ff03140668035209a039c259807f03ba031c0cc41dd93b215c459c4199a09a16342fe85bd218a171c06e875f0332552446888d72e9a20ac4cc8c1083332fac14f8c5e80ff031401a904d01ce033491d88d11272125446a886511ae213c46988b7113a5d3422a84b30b2a19ec16f834f0a3a06645ff89bf13c2068c3dd89b107a60eac83a8867044a237c03f81dc8333066412f875d0621097e164810101ba06642c685fd2e96095434f875f0ee61dbc1a5829303560a6430d825f06310d3e60885bd2f5a249216fd77900690b261a7826b2aba06c4181825f856e2462073c58d0bfa136c358936b275a0f0416481c0818b00d406680c517a2039c5e880cd181a530c63986ab2e9221a412f93c518b50a7e2fb8737123a5d1c200425f8eee464408a875d0bfa227c848917f2afe321418881998a1a1e241cd40e7933e2dec073819918e5039e12b8b7b0bfa039c62d849d0b1a1a7c9d98157098a071c0c983bd2a66187433d96910f561ebc219845708520b3c61b419984ae17f40738c5b01d212740d086a3150619ec437886d11422444499933081cf1ddc46780dd03421a8c541867b10e624aa062c035019a279c60684a90bfa16348268c5b2e9a25040628b7b018e32642de85f70e6e52f42e340c5ae9a254c48688b511362244430858d0bfa19ec0628c85093213540d1844f0f7613941e890c50b8e11dc06e949a818b4fd4647867b298631cc2458859186e1ce422b80892a460bf43fd81970a09021e84e82d705bd00d60628087019a00d40738bd704be06645c0425f892e12cc26788d7112a234c43588d120a621d454790b91826500cab69345269a04940958127038e1f0c4c287c50f8e1dec3be970d2b1642746448c3d0582112439c82fb05f2057414f825f104e1afa0cccbd7092e12cc26788d7112a2344829887508aa42e435e86ab296e4fe4a019345269a32540e381250331039e0668087018a00d407384b3292a27a42fa8367138642e45c9825102a2234446b887520a620aca01956d268a1cd4092812b024e071c3e196230f8a1f2cb8689cf17864d343e3877b0efa562c49088c91742217c97b81db0ed612320a8d08509a22ebc22989da81cf0334259949513d2039c4ce4035806a05445c09077018e322464e84492b5e0b3633b87bb0e6e5b920a8c4a902ca12cc1b385f50aca18040638b3913820944355815116da124c22495af20b24fe4aaf88d111a6235c092812b024e071c3bd87810efa414c44e88b7112a20ac9a287350f861f143e58921125e23245ba885f110e) (ReplayFast.packedGroup 6 0x5a3c36a86910d121fa43e287c7025a11c41b9828b0596223492788f10a12153c2a3815d09d216bc3b086be85e71e1408584a709a2234446b9053105652ec3cc8797006a1d7c698872f29421cdc36d867f0c02142c17946db966a238c5b846458216129c59688e316b6191482593ad0306037407f803510a20a5409282808a272a7454b88e31542119e36d94a0888b023408584b3094e119c2fa94c3088a180428988d12b5e13445ac843310ba1912289c6ab20a628ac97c8034888b2d7c2898b49133e19dc27384448a271cdc26888d711aa20ac41495f70ebe34c43d995ba88cf1aac25984a7153a1e149a789e5117e51ec4b5896f0866112421e8471038e243c4548a9f15420dcc83082ad075e0b0409283f107de109c3d987fd0d42065c0d8848521060d9401a84670a26301c4d78aa490bb0ab41d784d707de4a2c053867f0a1620ec190857a814f1ef40d88255014e18742c8869e9077180433f9496888b23fc780408d894e07fc1cc8b6d095e1e140468601088a17d441d8b1504ae21744b78973115220ac46d87972d1e56bc36a84d10ebe049458e8471086610f44058373163e1efc3de82c10986486c1d7943d21b62c44a71485d8f0a52eca508811006a2c7c3e181fb13a111163008a95092e22fc35380530069023635594c3117e125c54a401987260e5400c8b79168e12cca3b84530e72234482988bd25f22e04222808d166d11161978257098a574c9d995c516e6071c1d392da811b2de42598aa7168e51dc468905325f22e04070850b0e962df4061808d1ab900662538393072a0cbc1b38c3104aa0cfc5a2844515462d0c59985f50e7221741fd838716ce1134779868d0e964f943a2851d0c0214347d080191f7921765068b6f268a11044b6896f105220ac42e4445894e0cbc12a8b45067e12cc65e85f516fe2ca422294770e72234446b88d520a620ac41492f90f324bdc42e8035101a1d7c69887b30ff619a42ed874b166a030c0468d7c96ff129c12a832f168a12cc22284d111a221d4829956d25f24d140e380350f861f2c26b8b7f07a30e1c1e84b7f96821ce44e8874b19722dc2222c453088a10f45bf4cbd89662a5c54c845328ee1ce4468887520a655b497c9345038e00d43e189d10e962a9426b8cb989ce3eda36dc6db12e526ee3e589ba986303140ff83951972014c01a8c31194a0e4c3a2871b01e930c619784a7072642e461887391e46339c2fa8aa3168a532a65cc60103fd32ce9308364994b129c3ba86f310152dfe52f8b4083ff07fc5bf85f119662db41d187370f0a32947918a4b1e4d32963568cb70642329438e8e1b2aa532de33b8f2e99670e643a587370c0a3c8a0ffc4a7065e0e4c1ca874b0186301c0ff87371e46357467386ad168a3cbc85c853b1e0a432c8b18c3196522a6458b8b43097e52525bfcb7716462dfc5af8c31095e125c26788d12be6414ca508b7099573fe4815853b1b353296253874321ea1dd44054c3196ee2c8c59a8b5f092e1aac45f41ff96ee2c8c0ff8aa4968b11ac52f8468818b4bcc5a240a784aa0a4c3de81b10a1a1cfc30e857f0d3e029c0624c078be217d4552434f865e13041a74b45894e20245a292e90d6a1acc3348d13120218042738b7e968b2d1430086b4968b129c40492e906ba0e4c769874b01863d0c6b382f50e6e2d125e5d62f2c5a5e325bfcb7f16bd2e6659081a916cd2cf65ae845316792dfe5528b7710762c8a5b6cb5d09662db25a4cb4916b919163228b5c96db2d7454e949516352da64d3815b06ce05145838b2a96cb2d9407680eb16312d9654a80f315352d262248b588bb718042ed4b07aada2894a014831960e4b3a345c68b10612c4e0e981d118090f3696281d307992c36434891721012c1e0cf945295ff0ffc2328e9095eb074c3e7908095d710a41da820095bb139c73a4acf82de42ba55ec45b29bd2aa61a891fe952711a47484a8f866a297a546c3af08b60ab41f7953d251507c60f89426889703b43b5879b069654340b541c1a28a56940e043cd8f9e4c7a1a4c49908960a6c084834901ba11dc1e64a8b872e2f6a542c42101e927ce9d689f294ff1f6407a48e9896223a253ec495092e2eb253cc60f118d29de24a849315c10286050807a94db29b458c4a73903a4aaa537c8e72b8d29b68428b2094d306fc6d94a678ffa3ca2531c2cf0649297e260912294bb139c5fd4a5b892a2f8a4f4c9e903810f361e6826a81e303c40134a59ab86112c8af4a578292288a528d3e101e654a2527c49d10c5293628580e09123387c4488f32949745247574a49889e5bc2070d05310ea4e5cab693450d320382522c29328b927be02589ee8a27029c28949bf88aa26fa501c6ef2ead018e0318a0286b346341ac4a43893e4c720dac4610369135633d84d480331c5c00c41838c6a060a520c55924e91c962ac87248177019c05d4a3f89823f8251dc4b127f1280e38b8a02946f074c81c4a3584162e62518c497117d28be0929060945b12bc2588bf2945712fc285887520a609e413b8125038e520c916877b2982199a514caf9037e4c5a513c4932abd13b626a84eb89da13ac4ca4a258302009a511c603290528860798ae494371dac3cb4a19a09e285e24a9104941b1f2c5b7470b8f0a31c2322c43d16b50afe322870a808b0afc024804504d5191601d864486b3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31605080c516c212bc5aa84952c562344452905306521e1490892f9269e00845b98b8128d62cda062c0a102122d2c09484af1632125c26788d120a64be49a794a116ae03149d28b4e8253028408483a1169642bc07c936b032e1e1425783f90cd2059c59589e5269a51ec0948453089210f44b581c70ebe2cec5a68b4f121e34c418d87b3013e0b440a185530d424c6c273807b16ae142c5a941678952238c2af8b4f03062d5a094c78513ca1aaca3d8453089210f48d881c716762d345a785f106362d4c04f82d10286329a084c0a1021212543b581d916360ca4b1589fb117e1e144688b650d56484406295f3163d042605084a90212125425984cf11a2414c09480ed153a4d3c2894129892a12cc26788d71056213c469890311a2414c3b589fb153a4be4afb85f502d600d45af85ad00fa139441d4109892a1dac85780dd13f612cc30284cf11a2235c829882b25f257dc5b1805316bd02860948b7916a21dac0508aa30bea03b40848b2127c21274434886f14a2414c4278905105611d40b585ad00fa139497c95f7006a20ec5bb410982522d440508b7902ca2ccc55180ed0bea24740958127024a12fc3b589b5021200d497c896b12de25c444e8903109e20ac43d834b0b5a05ac97b95f72ada00e40ea881e82131aac25f90ab0ef604245bb860129050426afb8943120651fa050c129028a2ccc5bc8b5101422c845a8849d0ed6294423a93e110de20ac43490530d562054b3e95f70ef62dec52b8b768143051459984bf215e03e406e8b790ed605243028133026e2dec97c896b12de25c444e882b10f657dcab68b77038e04245b3831b0a1e0b54050410982120e5c5a1413796f2014c26b897f16ed04ce5069345002225bc3ec882b00a657dc5bb412982520954254816502662d5459b84b3210a234446988d711aa21d4829889d116e2254414956d28064be49a69345038e04945c0877b0f861f2c4e880e116e62df428b909d2b161cdc33b82c1168e114c1e782f90ff62dac14c87b314be0ebc4e583f6826704cc0b284b3026e2cac54b876b2a9217d407688d111a6235c8298903109e20ac97c85ad02d657dc01a84e500fa20ec59a41378966059c09b8a9b0bea269c46888d311ae21d4829890f105655b4a0192f9269a4d1439a81c700b600d43be87810f861f143e5892f13a2216c5a981db0d4219dc2738185030218aa0b3c4b30ed6552446888d710ea414c415956d28064be49a693452bee071c09280350ef61f0c3e5897713a22dc2099c165095242bc259813316561dacaa488d111ae1814829882b25f257dc59c8053166904ce25981332a9204dead784d128ee2d3421e8b3b10b22d3a099c4b301ba056c12a836711a2234c43a9053113a55b4a0192f9269a4d140e3805b024a1dec3be87810f861f143e581330ed655dc1a5828d064e0cac09b8843125e0a7415083971682297c59f4133969e2d5cac5860514ae2cec3a58b530e7217c47914129825229f45aa8b250966133c46888d320a621ac97c8b8102ce2a9c9ca868902664c8459b87cb2ba62dca0b3c129096629f426788d120a64be45c08875028a05243028b370d5655b49a6934501c228ac0e3877b0f861f2c5be85e916e61cdc34e958b213a2d1c0b3874b1f12532a094c19d096604cc06293b304ca552409484ce84cb071c2598b6511a2234c82988bd10d6227497c803503f607fc58c8a95163e12544e487cb087a41ca0ffc6a52c6d04ce09988d111a621d4829886b074a55b4a01934d268a071c092877b0f861f2cac58aa1169e4f1458f419d828a031425886050266234446988d710ea414c435882b25f207fc24b819c83ff1aac58c8b270ed628acafb8b22833b1a949f097b704ca00bc5b4416788fa11ec23f84a32a8211ac70291ee826712c4ad68a6c8253125c58c40c5962a0764595408daada500c9a2818102661f2c0034019811a0064062810b074503160468019094e04a45bc8b21018a07fc12786a502ce2ccc1d1860d00a62dec0c195f316dd059e5a1873916ba1e14a61934f0d5651ec2008aa312d625b44b7882910561e54177875f0b322dec40588b10f921ecc31c87f28253023400c8167033a2d1c5b08b2528ee114c24b88d113ca41948298128833b07fc0ce82f3074612bc222897311b6133ca3b8497162d111625792f929420bbc59c95f316e90bce0ce89e50d5622fc24b8453162d0bbe3068052833b2c6c5b68b3d092e4194306805316c5059e0468019094e2024062875f168e2d84a3b873911ae20ac3c28794825b563ca80408d8032129c0468b7916c204b40858aa729862cdc471846716e504b65bc84af164a125c26788d120a64d3ca5d8129a9422cdc5c093a516e5023600c84a7018a02345ae87850252042c55185f529862ccc471904b275a283400887d9231e0444793828105de1ab486a4129811a2d744da82e303fe2c8428e8399154617d407589c5006a52ec4b5896f10d6213ca74816702d604b40948029033a207a046c4a7011a042c22285130bea191417987850bea12cc08582e3094e10f427486db138a00d4a5d86a70f9225b44b78973117e4f2448d88a91056236c23887670ec21e643c1968f06e61fc4096828b0596467c44386430c2a24ba274c43d0f0a17d425987370f3225044a18945129a414c452890311f2236c98a94bb1022) (ReplayFast.packedGroup 6 0x1c7c2164d19ac0e3162325d39f059207a43254d138f92588a687d65729a934268b08e0b04d518ce76386331c99223625d888c9a0f06845cc4cff8eee3d6a521c01b1485207e40f810713b9290e23081b71485103e07d840e83c718640f14cfd8f962f1267dc66d26e932ce22e8cb280af00ac02b4a19a4ce2862073c44f01cd33ce2578372879b1a9c1e64b698d4653c2077c6a101dd29163539372939b19a44e647038d9a29121a7c14316d10cc612c834e8123095c04840fb81f60cc2276c67b09d90f5629283d48b53095c38145678ace16a2678cfd51e8d01d603a90e2865b21d412884bf28060cb44624c2d985a0042677cb25048133b6226885c99c3062c104482f8f76113439e882f269133660f7907094c7240c487977e93ab117c531410d8da22752040d60508fe4d840d695d7021a17fc9888b3706da020266bc68303de2672669c1cb06b248b20f0c1e10045070e0e18259245d333e8378b0085c32acc9f58ab6809b0bc4262825726d60b8425493e9066a0132325c00d0366192c13548ef897a5dca178d5d72766077c47782f099931eec6644ccb88be4df2664c4392b711b6e1d484390db5331e592966121860482662c7cb0ff12416482937e997f04bca72475d8eba06aa65ec3af27b50cb6500832c9973011c9824ad793762b5a659c3af29f206dc547c25b151d0fae1f5925a994f004474b86411e2130c626082d5104d0b5e16b8826980f21645ca48738b1a0adc28a82db0bd90b1624e95292cc9015e02b82e7286e0b12361c6c10d8621ca5e5c9b12f1117ee2fd8582936316344d84b818f7a0b6a4edc9db004529aeb178bcb2c5a29acb714b7f8a56407a5bec48908fe55c25bdc63514fd2de675c8fd1041e3a125bac73f0e8206aa4e9d4ff173919864e9866093b70cd4940469d81521a72040c081021a276a5b9c0cf00452db6a7f8aaa96d71e14bda40ef81de069c1304b698bfe4d6a5b2c59d11612d862c3848a96b353345d94609895218225abc64100212d5607580e9189526e63e489b891fb1ecc47e4b49888653da517c785145d20fe3bd883e93bb46dc242977b23764c444ee4b47a07a3f5c3f390368b7f023c17d41e5abf6051cbbd81df03ca17fc8ae80fd23b216fc93b4b41a7b200d259fc03b22a91cce39987812f692cf6888817c966f17fc988840f02f90f6e26183da962327345884b2788fa4a92592c00d001208224e6cb25139a32aa592c5330a7e15046c44b1f9c9a38f410a8d3e963b366c7d1852d1b1d2c46b368d9895eb012c27c4aa780ee080254ecf251e7614d47834a7982e2446c2f54a6d831644824e5c9cb1d6a555a52bc21b1aa1206e40d842694a3498400e4a2d8fbe0042515ca2d24652866a108cb2942f09241f48242905f20bc0cc4a0d821e1ddcbbe49fb83421a8ca6349dd81520bc247ec6a70cda184497c816712d6161c48788fd0b8d27463e5952b2ac9272e3538af48e0309040598700936b18443368642934f4e3c082499589465242486c7c7124120c6a9596328b971a8c35f8a710c22037448685cb118d1a2e0cf82250d1620c22e6c58d0b9924560a4891481cf19ec073497f816641c24bbc49d26a5259e22b873900a1257633a885c8d171a2c430464988821922065c6d30195251643495f08c131824b734941839e110cbc9493bab2a56ba48ed2d712dd24562c6833d120b1a7c30b82da91f3051c2ff91d906b245723b4c7691329220e2c688828db729c448a86da91e319c449d48ab896622aa441c8e70bfe0cf48ae83590a2e220a455d59d2a9120f63de883c911b510c4559158910703f49234609821a16342ff8609225921ce3b9831085d71254175404589524cd4022485d8f924b34a5d485b85363daa207c1430045075e35584bd03ae1f3caab840f12de11dc96b48518c224b24aab4843abca11bc40a481fa36e5dec24281df03ca0bc41489310902b12ccaf4476784a21d9a3c1c6a513b91d9e24b84b32c66234cb6a86ab092e1a9425996332cbe28ecb1a88d101de060443a802704f11d862f1817c8db7126cacb46d589364afc3dd90b08d7f4afc4398a708d77478c1028fb68d3b027401146498e72540a301c44927a106de0d781b7004516fe30185be86630cc49884645889255fc844895687eb0fd43fe94128c73184433686ba851b0a3414788c48b331e142738ffc85670acc01145138be21cdc289457b8cfe15ea2a7c43d294225cc46d896f115225b446087cb220a11c4237951712ba10322a3c5f10e6e17ac289ca4b206113a68c6861c818b4be44b380c488cf59f43e4867112da20a4317444588b60fc21e7d4a1087a2862175c2eb26610be6350816685e71a84bb94299a69e124c224829885d74fdc50b4299af4225ca132c2eb0bd1076e355825114f24fca046d4bb0119067623f833527d104162508de50362041413741678c22192209bc883055104ce98495ae82531f2435394bb1d6a4caa084c5e90bd6164c2878302818b19b4ac940a18d6a1acc2ea91888033006405080c516a22de43b58b5d02122a8c2fa80ed27921a2496c410996ba2de49d88b21095242bc0848b3311c6283400887d902f204da084cb7927622c8485780dd0f0a12f43b583290d564d3c9e4896b12da25bc30283f90be2227448d88a9105604dc099866906960dcc3ca8b7b07f60ba48cf87c9258d)) (q (ReplayFast.packedGroup 6 0x13411c822d013212a4857807f006a09549728013275a16dc34f86170d020efc9f480d100e213a40698d27239a052c39b8f2f10ae5e0a069c0b9074901c603f80350d024dac026823901321d34009807f006a1a049b5804d045a0efc857956f275a026406380bf25ca1acc3fe807d04aa16dc06e85ef01a61f0c8e685ed0ef601c411784b301ee2042117c0f7268a30246058be50e6e1dac33b903281ef25bc427816a80e3004c03f803526d6013411683bf215e55bc9d68099018e02fc97285b700fe00d434080710966004c53b825501a61f0c8e685ed0ef6414440840d399960e82038cb090e6e32da026c07f006a09549728013215e4eb42db869f0c2e12a402680710d1a1f0440585c32d96031c505404d802601341d0407181ee42bc254801300fe00d497280711016170c34096cb0ebe034c2198255275a16dc34f86170bde0a7c3eb822f2cee2532117c79b145a07b207bc22f018e42bc254801300fe00d497280711016170c34096cb0ebe034c12a93ad0b6e1a7c30b80dd0bde0a7c3eb80f72a26250c48181ed0f765204641422f818e01fc01a8681095201c4405801325ca1d7c06984330bde08bc53b84b3053e132c46b882b2a260b1a117cb0915f21cdc33b87bb206907b679a81ed1e7d01c69b580d3045e12a4857807f006a09549728013275a16dc34f86172b3e011434086b30ffa4e8c3e086df018e0a7c3eb86610bae4d5c90782f10e6e3cbc0388f0485e3004479887e51dbe3cec7648d5d1d36141c3b5840919210b7e3b58c0a81ef03dc64542c795962bec0998b02853f117c1d240d3895242bc03f803504aa4b9400993ad0b6e1a7c30b959f0d02092406981ef0cb61964535814ba6f65e0a04cc07f006a4dac11d822d0d1a02640a5424da54610b20f6c7e50021034e85793ad26d606b416f80d30d06095412490cd0b061c1c2c0414b9416429c4bc40ff9622273407f8cab0a6e400a07fc5432c7d026605c8510802709344cd801500260adc009814b065e01fc01a86812096037412681ed25ca17bc252826d04aa217c06392df0a2e141469387d30fa21dec16a91510726282c314807b24de01f404c829f14161294197825522a2217c0a580ff0e6e0b1c229844908022f6214fc16b05ca21240708bdc81ff1294197825522a2052c07f8737058e0a7c226840117f10a7e0a5840117b503fe1728c32813303fc14f873701320b1e7e986bb0a423efa14fc2e515b103fe56489af16110266224845315a5004e03f8035049a07b4252826d20961a0412a885f00264b7c3358617013213a4ac783571015026603f80350d0209340f6904b0cd61a6496f8255104645249bf84152bc501fe83b809900fe413416382f1083a42bc02280ff17c61254832843d08a62fdc14f8bd881ff01fc8268099008a42bc20e86350f9259f400889730fb2236c14f908528ee305204cc41d058e01fc1788bf9209a42bc02287c9268a25b448d8d7109b231ea03fc0c700fe18d412a84a926d642bc1df93e9035a55bc069869f2c121874b0086c50f4e0264405407f818e1074163833f094a09b40cb83b700fe2ff421c8bfa80ff10741638635066a03fc03f8a7e866b0b1c31a86b1066a29fa07fc24d002a266c252826d209603fc356823b047a101c505839306b654048b187b308ce309a21cc4b309ce1a8406243b799062fe464084e70d4212fc062433589820954252832f049a437c247801505aa055430e85d3073d01fe260825509524dac9d69389117206b437c87c1076e437c1978335033a008c03f919529f110769f584bb0f920b1c0b2841d0872300220eccf526d606b40cb967d097e1eec336896b12da5dcc233841d121e20a43508c8b09fe154c3f98c8d0d0a139439786d70b011cae2588803099d12ee9f584bb215e011426cc3a5053f0b1c31a958708be136436880a329f257bc14f89d489b30b1cac384a9098218d412a819d27d2437c06994ce897741bc163824d072612941368197209a12ec6058bdb0f921eec350844d25c64bf4b7644bb8f7619b4354863504aa1304252832f21be54049d187d52bde10cc25d443988721eec33686a725b912ee3e484bf26790f56076876b06950dc6286875c85f312cc39542f389664d92163cd6305e641dc16390af26d606b4631825517da094425986a70c6a1f24008934109b24acc633858705f10b1e6b18b7b05e60f5425d82c720ee0bcc31a8255197e2f8c9b590af035a1364aa38bfc858f0bcc252826d032e09340f5904d095e41dc1638bfd0d4203140638a5c858f12bc354812f11de50b4163847110f221ec21988a912e20dc416094a7085912ee83b94c317f10f5683b82f3158a2be412886a9097659f44b58973121e236c1ea962b15c10f56336936b032e413457e82f90d42165c062859d25c10bce6b182f285cf0b9c1ea4d63a0de2dea477c6a928c50bce9f5863505e6575c12a80c70d9e577c26c42f3a6d6065c17944e9a55e596a179c2f318162fbc35088ee85e713a425f94c305e631c2274cac926322c2a26cc58d0bfa1a7c27490f8866313644a9895520a622dc997881285670cc41594d518f662da2699d52d15912576227895c999307ac22f938c996721ec4b892f88567127c22e8a8f19660ebc49394f90565247e3e6932b123e3322695d08f0021349e28287890cc1348e06989649a3b) (q (ReplayFast.packedGroup 6 0x9ee26086ab0962306442c82cf1892124c22397030e5628ec468837901a7071c829957d2b15024e5d4827b01a62c64223849301262e1491d906511a22ebc9d290b9174e0dac5d140d381262e140698ba928e62e8c8378ba708f312e42a740d3975e1a9c13d80d3175109ee0498b8521722e8c5d484b3174a024c5c284a30a9e2e9c26193a5284e0b74a18905c84f31154832409397521aac25f8093174e052e21e87cb26c5024e0a58aaf29862e8c25f8507163209e4b0584d1024a234446b905301265d3447d934d268a4be422f8bad0ef613745d78b950bea2eac39c856884f3052c55794c317461124229858082972ea40a58bab04f6124c5d285530d5611b42838b1907f21a043568baf0b7e4be42338bad12e21ecc23c887b2c9a09e40928358829709ec2498ba508da141c58c86850c1a02d40298baf25f225b448d8a451ae2071c0a58ba684f709ec5d685b70c0a16fe25f8bab0a0e2c6435084e70b7e2ebc97c8467018a25b43d987bb032e246c5d28d7109465e1c5d345bf8a0e4b9458c45b78a0e2c64342860d016a014c2db427b8a0e2c6430592e504f611e45d58685016a16de25f8baf25f225b448d8507163235c45228ba7038e09245d4845d00e111e625f85071632182c9728baf25f225b448d87c90d5619c40a485b7077909ee25f85071632182c9728baf25f225b4414891b0f9209ec8a4918d12a24c3c4d08eaf0b1a19a45d5862f0e6e23c46b887bb0f6634b42198ba7174a1a7c92e847884f712fc2838b190c164b945d792f912da246c3e486ab27a6049413d8bab0ce20e6c2dbc4ff258d09ee25f92f912e221eca218ba70d5609ec0e3850716321a144bf8b952f622ea22a9c50716324b9c2a94581980e2e922b4c0e109fe19dcad84553975e154c9748aae8aa72ea42588569174a4be4a6194cd12e62e8c5d388db0aa515a69f58ba88aa751dc60345119d6a29120fbc67f03ed141e2838ba883ef18040fb450788aa141c5d2952d27ea2ebc5d389e51746130442c8b950e72508c46888d710ea414c44a956d268a071c3e18827149a0b042df8baa8a0f1aac223849309625c0c4748a3b2abe234446a8ba7038e1dec43a90531052500c9a281250f8622fc33d87bb1746263cac58b948a0b116c65e44e983de578226ec7c30f9200d40f7956880eb560c03a874886b316342fe83bd06b217a20a8c5fd02a2464226dd65724ee0ef226cd55b101d12ee6618c9f041a3342027c107009d12d63a2910b29c5103e207817c894b27e48f4442b92ca593216ec4a3284e130c12b83af0da61b2c3aa875b0faa593434f89650c3a10ac413801508b60b7216bc4c10fa60b5a21cc1971bc9107624e9704882b1af427b440993f2429a0fbc6ab03ed07b669581ec878711acae183b7946a39121abc57f0d5a16021a1cf1b1dfe189c72443359c96393c2948e4885e33ca43138e4a85cf359c1068e58859b033c0b695a8859341dc02642c7889e1a2a153d0e700961b3a14fc67f2179071635481d10cde071443b87e32a7d094e35884db0d0e136c2c6974b07860a041428d0500ee45f4136416387824e2c23d8d29052d052e22e824881df125cb7b409780da146a02cc5df2439003e6a98ebf00560b8c76a83250e2e003c77580591c322a4404b40599d7e354c02c80979dde15a49e780ee80b3049438b802b19b614ac8959117199a467c475815b02c612d48648dc5019e094c77a86e921fe0aa4194834307521e3c457400f8e2e149400796b320e9003e171814b1c321c5cb5885250dde0164015883310fa502c04b8d01055203b419d81a31b8a003c722414b8a4a1bbc02c802b029613bc2ca829f106621f4a058097244a3404154815b0416371419d81a32c8e39140218ddc853f14946f4414b8e2e5aca007c0430a4a5a7c00785951d2241d4173806311bd03be75f8ef50dd20a2449f8dc51eba0a9c43e80ef1df21bd43a191670e363bdc008874f0f3e5a22077c93f1b8a0a9c44088bb0dd2354c077852f1de24f7c87a85950e321db477b40ef9d620a9a04cc5251d623402038c2c701de41bc0a28071029611244db88f30c060b3404c414b91e60a7a077c2c700e20b24178864502960d9c1fc8685182206a441780ee8297031c0a58c1085e3112425983f90d0a2f54166860285932ffc5e181d9210a15c464442c7915601c20ffce552e1600420ccc10f232103be5fa839717c101c6038819901ee03bc5ff89cf0d5622fc1ca8c6881df03dc0ad8a0d018e0e5425992f912e221ec4b7882b12d60b240778bb117820b1c5df40ef90d61a9c259824f092e5b5445f956d04f2319c0ea81ff01de009a164cbed17fa2fec163c7850be2534214fcc7f0a9e31a2117d091261e1ecc334885c833303dc22493eb0332031c1174199a7d60e540a5c4490332052c3c289d71775066639b844917ea066497d8918845f275c5ea414b8d56112451340f78c0a207a04cc4b31926153c63b407180e231345d2824f09661f2435392f912da25c448d887b0c2219b43518a451166190c0e3858709fe5dec30284dd17c501c604c849301ee01c435580d303521a8c49a82628133026407bc14520de4fac2598c550a9e311204cc0710d56034c04c86a1089224e2038cbeb0d4e01c2069ccfb175d026667d8c6080e333ec5f5404d80fe00d49d682c900fe00d4340935726d6) (ReplayFast.packedGroup 6 0x35a422a84690246174c1db421d8e96329425a40fb873257cc02785950032159422a8605021611a48db84ab08f6120c1ca977b2676051c1fc80fb02fa490c2a9829500a615a401e803f0e96174c51a837b0be208722a9c7d90aa6344c3c18eeb0b423bba2b2d5f32ef603ec2b28107052a18963ec86248ba711a41f745658b2a16fc2b245c3828e5dec0be85eb0ac645e22dfc04f0032051cbbd95f307f203ec1cc82950216181433f92e90ad211a40be91ed034600fc1fa89328ad30fe4bbd865501f60a548db848508f657cc1cc8147009e181433f92e90e9611a40be91ed007e0d941fa87fd07fe39bc73687df1cd5159602781472ef657cc1fc8399072a33ac302817d22f2158c2f5918f0c49154e7e78dfb0b423ee21d8cc8d1396326a1afcbd713962f22117c74b01fd084658f8211041a086c74c42119ab608446a440a996d63032027c3f90d0a129c1cc80a906be08bc02788090d5a283439b899f0e96154a027c35f045e1a14054877706c20d74a10804f0762103e3fe92e88763129c4038a090d5a0ec4207435f8aca0e5434280f7098e1a043ec84a707321d2c08580a90ad200444dc80710b7e170c1f383d92a8633dc1af93552b8a05f41aa941e8b87129c1cc8395100e202c356836106ba05f49aa95428b7f53248b1943306ba594a2b2c68501ee0e643a58681021602a41ca85650ad2170c64c85bf0f9211741d780112992376c23345c3872a0e6408586810d0a03dc25385650ad21d2c054807108ba0ebc8b1855f06b60d7440486ad19fe170a2b4cc3b18662f745ce8c210d5228c22b2c7370d0a129c117845d075e157c1cc874b015218142a94467894e53bc405422f8d0a03dc340810b073201c4233873b045d119e61b8bdb0ad23092117c10b0d0201c434280f7072a08bc5f78b8d181a2fe435184bd0fb508be085868100e2129c1ca822f089a3214631878508ce1ee4bda422f82161a04038866902160e542b2822f177a15a63dd84668acb321463986ab262a1eecb0c422f872a4bfc6318785080208bc2f88c828abf48dcb3545539aba3c8c29b8f0487971dfc1e585370a3e364a1e5cd890a563fba0f2c4a70ee21592054c17b25ca042c0548071079502a60f2856902f64b9405a810b0152157c2c0823b0ba50f2e0f2817b0c52154c1e5462984760fe20f2c17b03ca1ac21e5c17b24f20f2a312c9b900210f2e05480b5094e16dc0bd92e50ad2042c1228669079516de986917f10150f2e2df84a702f605c40ba8399072a33fc2db87b310161d7c869800307961eec64143cb8e960f2c31245bf979a326431c8c80879712fc1e58c1f0be252a21e5c5bf07961cdc2268e6a8b7f321463185f10d524f222dbc74b0b7e1ff431786290b6d18be6378c33193233b464046298be21cdc8174625981a180e6048bef0be2287a2e9c3990e96129c0ba817b072a2aa41fa88c921a625d4b2687b30b7e170c00e85d30e6e532c5ef45d38d56119c5eb8a3118f1170e00e8c9d18722f4c60787c908a620c22dfc5bf003a325a2dfc01d0b6f302c2338c9a8b0305ec358456982f61ad22afc17b0aa708fc3584547aa3e0062283c497128113ee22982f289bb19b43088696881b41dc0af801886eb12c4659965c858f127c54642838cea0b1a043c4c1010d079611a817105010516023927081ef57ec0f280f706ea051412b8605236e051cbbd83f909f62774241847b046208dc26e828310165b2c8ab898c85074e8c92a851b050504ee09d95f3002e1034257977b038e141c64985118a224be2283c40d08f2005a09dd5f3002e1034257977b03d204ec2a78b7082775dec0f9813b081a57cc00b84af0a0e234c435854f0a2753fc5e3413ba75a04ea283c4790c4a2f1a206d5f3081a2ddc00b87852ef6051428381f303f2144c47c80fd2ef9144ebbd81c7002e1e142068b770a0e157c5e681a103f207cc0a38c8b2942325c5e6860512d625b444e886512ee315c14883f902fa19a4884807d044d141e64589cb1931103664580170f0a5dec0f48c992aae25ac44e84fb01ee07945e68c5712ee325a1e6c7370e7230ea00bc507028a0f342a38017274a12cc206801916b6182c98780530cd22d7c39b843d0f961fe44a99053107e2042206c3cd0a8e005c206977b038e051c30293a5028a220c4e283f90aa619543298bb317722edc2f587cb0a2510361e685470abe005e283814516c612cc2b48bbb0216311424a858127a2234446995f3028e5dec00b88bd113a31b4bad81c718f203743b5834d08ee262c20645818876111c63688f518d115a60a2850716c648cc21d95f318d9154e24b97688a8f18d40a295f313450f36af9977b028a31ac2838b5d04ae19ec97483cd18e60fe48c485470b1a31c22a3c1450a0e2d7433d83cd18e61f2c0a38546879b18441e645478d5a19fc32a86530a8e31ba283c14504ae41bc1ba8605236e5dec0f295fb103e277427d848308f6071c1fc969d046e13740388c6318d631cc353891e89bb585c69183f286d753fc00c40d384e612cc10584c110b20b3c1cb80d306d6312409292d52c1605540fb87c308662bac9be40d39682137435584b10416022cb40885915c229dc22397032abe582c51d88d10ef6049406944dda476137446885f70be25d3457444dda47619f439b88d111ae038447d89de86d72d0413d84b103ed)))) (q (q (ReplayFast.packedGroup 6 0xe6410181bf14b201d4360846b072a5c3ca3494c8820f00dc085804f0732080c0df8a5900ea1b0423583f9072a1d2c2bc86f72e1e51a43a44075806e0e64027846b021603bc07d83f9072a041c3a5856d0af21d149f2867f0d8e1c6c00c842d040645bc03a4107806e0e640278605021603bc07d83f9072a056c09e8199040a15fc08342058732013c01b81990d8e00641ca83f901f603bc085813d1eea296423581bf04065c3c6b4865322de0af2101c1bf078506661ca8399009e0fe407d80ef021600dc09e8a0d08d6006427a8a590cfe06fc27e916f2e1d04f6235860502ea05c44fa8195077a04f4020856f09f106562b1911b00da10b4060865322dd04f6862801914b211ac302815b1dd63b5477683fd1b8a0d7c7774107837e01841bd8e471c9e34fc724802d2d6e1c2488b88eb05ea42d47208cad12ea0d6a030c3cb0efe2984b804037893e181408583f9009e0e641ca833b02b6041c101803703320654102806106a6007409e8dd11e4a3b2c783821d0a3a1d2c54e413d8032181400e82b50776056c148874b027a14740be91d50f161e3c2fc89092192451c7848a111d990a46302801d056a19a440587b307d21ce43fd8e4f12be068446d84d1179d087694e85f880c303bc1018037040a0654027819900320fe41d7849f07761814085839906760d940ba816f05220fa419991512492123c0088419043a550c15a80611d3a106c6af406180c23b142cf8ec080c31ba4152887d110a10fc76d80611d2d10fe2cf87931e09103e28b850f0d0d0cce40c914d09750a4624f880a840b127c1f3880a832b00dc0cc9261006e066424f9743006e127c1ca8365066610fc99b843f07f2181453c83f9087e00dc302817d028608140ca8290840b19442aa93fe832b18140be814301de080c21f841f07320fe43ce954301f6476c01b849f06ca0ccc02781990032056c2f28699040a541c0ca4205804a50fc0258205082e267c382851d222e103c78b443f806e127c1b2848507320fe43ce804f0332006410180ef0c0a03ec405899f07d2460489b867f001245bc41391a30522105c2078e9d0837083472844179d360834727440f8f261e3479342919abe35643c78d60806f2834027801906aa0d841fc92e901de0ebc24f860502160e643fe8553006e123c66a8cdf19c632c42d082b4806f0d7497487fd093e03bc1d7855305560d84101860507f20e6420b8419083600443ba82911db6370c7478ebd1dae00dc76c8f83288d0aae1558ecf0dd63b02155c6ef0dda3c2a148d2e901de1dc43ba82030836004420c84170216013c1ae849f075e1ff41fb9575032e154c00c836107f2041c1dd860507f619a41cc83950676056c148807d02e204f490685630456334c28e867f0a0e218443280030ef6414c46a84d1096a103c21f887d055628440188dc6887f2214881806122560ba478a440f9d2e3a4c2d08dbe85231c54207941705223522207cec51b82353c76085a1277614dc483954324fa3b0a148c715282e34d46aa8d590b4200dc15a8d571f06550a101c1070c0a0e641ca840f1dea3bbc3c9878f1de6451c77b410781de0ebc24f860502160fe402783990866080c5068019081e4ba423382b506b6249ca008291020e007215acc352a3a2e7a083c04f2aea0e641ca810702de048c21f842c8523042c027849f124e55d41d7846707320ad42b28311240216440f288e70521159630287d30e421c9c34394e302e20d5a207c0ef075e127c1ae840f07e1080e219860507f2013c1cc8565021e1634b7f919104061e741ae91628acb013c22b80188aa749841fb86fb1a49141eb20870310a512d64078c9a856b0ad48df443f9eea46aa21dcd411a8a14d46a3435f8b42241a077ca0d01de013c00c80fb07f20e64085860506be11a41db867f08762f6c9fa8c2a887711542688eef11a621ac2f889d2876f1f6400883b18f9226ca1adc35b06ba29421afc39907f20d7c09e804f08d20e5430294af05ca18141af83f90732013c50680ef072a52bc2348175027a0ec42b790d300390ec617290d3219600721afc399009e11a41ca8605295e1d241cc83f9141a0e5430294af009e11a41af80ef06b60d7400e435f8f3a49846b442d9a43a5822101c58d0bfe05c42b7804121f60302077c0fb07f219a4027839900320d7c077820305b23234085867f1792324424b8a1285b30fe407d80ef04060e641ca82d9009e00641af810b0cfe11a43a583b1181628ac5c843b180320d7c0e78e9122e25322101c04f00320e6461a8bdf185e042c2838b9e81df0e64027801906be03ec10183b102160edc64a8bc901de30121dbc04f01f60e6400c843b04060eda21dcb13039e304a1dbc01906be2a4a1d8c04f003203ec1cc8395186a31c46468c0b0c0a073c16194af1d1d0d7e1af8451087e32321afcc35087630ba07dc39507320fe407d810b0aa6013cbbd95f319d612d400c835f06b605d430291b708f6120c99d8147076e18921afc605028e57cc334817d0b8601f43bd835f0762125c22a88628aa746dc242847b028e5decaf983f9009e0e6432981f903e619fc1de829114321d2c23480190b7e04ec22a83fc896b051c2ff810f22ba47640be806d0ac649da07dc565009e165400c91b708f6120c1ca95f307325dec99d81470216181407d8175020e0d6c1dbc469043a) (q (ReplayFast.packedGroup 6 0x119428482e307760abc4758ed32192435c151409984de04449f440838032130c88486ad095611ec04c803d008609bc041833481331314261801922120e8c17186ad08f65c6c1dc8f4d1e3e3bf472c8567100e47242328f0f07ce23ac5018ed280c704b401280090142130c262847b0906078c1cd80190c6a051c13e89c50132085c0ee85e50d6a09b434c86670e5227e427a829722120bc41a082e3060a391471e8e491c8e390c232806307760abc43e8e410dde0aa2182c39b003227e427a837b055e0c141fb8f090ffa1e3c7834341818611a4b87430585c60abc1fb87fd0f4a1c1438d83051e321e4478a43058a0223ac5018ec90f263b2a178ce4b1e223c9c7808eef06f61c3c2808469055e23ac1718a031d890a5e0a38297081217dc49442978736102449485f105e107760a3812503c6095c2ea869f04da19341dc86ad024a006400881dd11363a9477e8e59041a473c6b341dd84da17bc00c81dd08aa0a5a0eec34119fa17cc0ee8c8c852f022c2f79470842f026405089c504fa078c1cd801928a20844b918216813302844e2827d028e04b400484c3098a0e6c01e804b00920a5c4f3866503c60064204954307420cec33d8098852f028423d812d008609bc025803d138a09f40a381250986131425581e30736006414b85e50d32199c4fc90a700c2442419a8351192e31bc8bd85f50f0a380214bc0a108f604b4021826f009600f44e28147024a130c0f1839b04ae175434f864d07721ab400c82971136140ca0a86e6852f5f4c00c412d8142120c14b812d06090a5e2f685930f4504b605084c308f60e6c0a3814d04fa0a5c30c866706a6152c09693e886a7028413e82970c32199c26189f902a613144e2839b21ce078c0a380bd024a12ac00c9135037e239c85385d500c2442419a83a107460ab4027875f06a2325c637917b2a890d461b6923308310cd655c923316110c160a68991052d080e1618d1901d22f3a0fdcd0703462ef2050c0a1236e42e423f847d04ae57141d041f9858632d2050c0a10b66417412b85d523120e6c302814d07ae049430081fb03c6006434f865b06b6064627a942120bd03be33e89ea814316cc0fd819103c60e6c00c85eb208e051c0a681570d6250c41eb89c50caa0f6405080c30e8e03bc0fc806121ce48dc4cf8353146a0cd20fcc35106a630b2077c1e308d102860f181910b6607ec0f981f9208e17ac35889c5014219541ec815728620e6c0a382970702080c1aa830501de1192101c35504050e06219801907fe4424b14838123e201821ecc39b0bd6051c0ab943100321d2c1a891d506420c7c007889b221217dc0458d588143095c05043d78d924fa2007c00f1dd902667898d5b1d8e3c0c04c8edc85573b7452b8e42832342e412b848f073606444e282ab2c5250841ec880a855716cc82e8125138a46dc0c8942714aa078c1cd801904ae0aac2ea869f2312196c1adc35b077300449b487cb06d90d6e33e87371e5e28e4aa94341976a17cc63842f187962c2a155c19104ae123c1a089c529ba16cc8db942714aa0e6c0f186350d621ad432a83b905e20aac2fb85f106b60f2e582834388f22bca155c01107460b8c15583d707be47c4b0842ab804a0eec17182af05560f643fe8ef70f1e3bd2155c2ab06864a7c760434386860aa4389972910f90bc62478eef1e020f5c1ec82f08773006444d9109011617dc1c083dd23e2367c3f18d9c8703006444d91090bee022c2198d5929aa00fc1fa83a086a70b8c4bd419184ae123c1cd8191274a16cc0f983530f521b14369970683230ee452a81e3037e0e6c2d981fb03220d4c1ff846513b21b1432f867f14321d0c1fe838087731b342d9835383f60ee2161c0eb01da024a0f1c68103d227142018405015a0f2c9cf8197058651cc8378125273a12ac325935703c657ec35885d90cca198438d8a6b06da106435183528833153c5db4405a73e07a42d443cb88064e74241939f03d2090c9ae83ca880757eca3983a286db32445e3840316050b0ea3981e920de4e7c0a989e7029a4e74241864b26ae078cafd840504864d74166829706da02b4233841b0586106433b8edc88335dd420c42c398662c24637917b058637c43118df48837106c6198b0918de45ec4a3441b8cee399456e8419938e31c2202c1e920de4e7c325935703c657ec1858405107609242198419052e010c233841b177a2be46408c8301d6139c21f4467991a322c4e18bc5160203ac21fc6771bf9106e1d4883b26ae1ac42ec86650cc21c6c5358c9716122f3407586d488334e7c0f4800d0b5110169cf81e9007a16a21e5c0ad052d078e0f486bd273e053414b81e3274a1294bb543c38ee610121afc58d19a6171a123d0e709ee0104123435b96122c2c57785f10b310d4e24b946504c50cce3af878d292634c217ac45b2dad0af64f2876685231e542d28798843b1ce4b729476840b2f3c5e687392889080e7e482031fbe1e4c7ed42039f92080c3c88fd884071e3c7e44199832a14a46d04195821e04f429f85271b2504f62a1854116fd043e58e8fa30a8a14bc80c41079e461e3c79d40fb88aa2132077c72d062101d602991e8809f11eca464037809e181403a80370032043c947403780ea00dc1cc804f08d6181407780fb07f20e54083817113ea06548a485ea820f041c01b810b009e) (ReplayFast.packedGroup 6 0x42bc06e825113ca582c9a681c901c20a3428a8a0b055e1d7c3c68106855f0d2c1a6802b065629ca155c20b27210aa6bb7801882c717f40b142a388861f2c5a4933d12aa1a24a884297854640fc14b904485470a8c3ef87eb20790a8e82087e1206d0a5e3f2903a84fb345cad7849518910136340827d07f2013213ecc8114ea1a040fc893110d221b448881db90ea500cab6805b20a606a43dd86a10d5612fc9f981db1026183c2c585890f8e1f14bb6863109d61fa41d595be84a7315c62493eb18bd061648186a1116216c40c2861309d5058e358825504fa16340b1825284fb16342fe971904a509ee16481f884eb12cc24b825d0436133a110c6a303f1086e469886b03f252240ad963701be03949ca849704c62a1c468905325f200d40038c0f03c600fe01f8018800f414c43a8497280655b49a2934d298626ec02d81810f8a1df40038825075a0cb210bc13b1611085655982c3178108465aa9418839f10ec0e78e730a8639da0e7c53d0a6e3a020aec2110031020e04193c2810b12c40ad949503f20b2400c845509a2234443a956d042a12c4a4a81f902b60b2400c845509a2234443a956d239600d43559053264216f43e381c92806049c0958125296e03bc3e2934d0efa530c2fa88d710561cd4469890f02ba12a40e78a470cf6248407084ed09d6280415f8c6511fe021422d8d7a839f0b8c0e780ef072612c4a4a81f904aa085c13d42158bea115426888d710561cd442788d120a621d4258949503f2072410a8089010a2874355940326424d343be87c51402243210ac5f5286905760ad84b1292a07e4164801908aa1344468887511aa219446989030bea22e43af815d1e5a071c0ad82c90032115426888d7105622e43af87970ef64e243d986f90962234443a91cb006a23544148255043601f410a87f70f86088491e92f3077d08862e8923125a23f5c1f48e888437115426888d7109e50d20aec27704ea1a4434485af01ba0574110826a842f1aac2fa84b102b60cec24a876b210a0be482c90ab11a604943bd889d090235320fcc217171e086c5e686ab03f20a5c5df849327d656bc2248133053228ec179955f17aa23440778bb7038e1f0c3bd92e50d024fcc66586650d361d2c13e85d903da1ffc84e4297842e2e3c3558bcd052e03bc21e89bc852f07e410b8b8f0d562f3422e827d10b22edc45f94c3092a2ae41cc8baa84fb2f345ce874b08a659ea0fcc217171e1aac5e68b2308aa4fd4a9689e501de2f545db81f911a2235c43a9053112a50acab6934d264204940e3877b0f86562c84e80e1173a1d2c160873905f63bcc673841708d60f847c441f9842e2e3c5e6845513ca2edc9fa80ef097e5c0ca3b81f884372f3410b8b8f04fa086c077813d27ea4b9c591427d977e4fac5ea92e706f6283a10dc21b1dfa5d9422e845b0f662c8c5ce867b0439086e10b8b8f08aa10f42298449164603bc5ce8bbf25ce21645ea8bb70f924b5409792e91571085e5e6821720de03bc21e84ad083251cc2628bd50b6620540e3846f2275085e5e68b2309664f645ea93a501de42e420c41f9977e21645ce41a58216004a0ccc03717cd04de46896f881df322c077813b180606642588b71027a442409b86ab2a3e2f1c9b6810b215e4dac6488c5101ba065c24a876b08e6557c63e877b134d03be6458b0314ca069462884a7096607e426888d110ea414c97c8c93042632442fa9495178e0b245b8827100c6300c09b960b2ada4d349a28127025607243c0877d0f8a13ac780406384aa036c0778a6f063246742f080628427129c2fe8777041b464444f81150b6d07e62598b03034a3144b5082c9178e125ca4a84cf19221a8c469877710d658e48c841dd88ea0b120d2cb032c56234c43581a52d420b249e28bc6834b58ac468905316060cec0d28c03026e582c9a6974d024a1dec64885e903b203b42fa8593178e4f9c6e541a5896658ac468905325f2324c469886b03c62dc4289819b867605941d04199826e4b9409e41378bfa32442f786ab14ca12cc3028b03292a2f1c1648b7103323144aa484950ed603b446888d311ae416443a9053113a22dc481884f105655b49a283d5139216b49d3816b0f36072437284770072083410987df1402576c09b41998c0a2c0c2598c91292a2f1c0cc860505922dc4a96923b1926234407085d10a2e27fa0ccc605160612cc6489495215e2f1a0cacb7719164fd4604413d8dc61f249754013a0ee004a003c1a50336067c0034139897a247440b412d84d609b4a6a80670509046e355811a8223078c01a410f895a111c91940d981b2123a077c9f3050102860878195027a06646c840998d8a5c72041c33b03f232d40748bd280bf547c584403f992e547c5e940258e2248aa005c39b014211ec096800b00c617ac302828101321804b0085ed0986131424181e3004a477449e89f90812017c00c803f01060124aa1867b09c1020e155820708d20b8c2708083043634ea01fc0c32e3e00fc171808306f65c8c1f740839ca63924707894f1c85017e00c84f501dd00961cd80a1025a018c2f586050502180400484c3098a078c00c82730c6a19543568083002200940458e291e9a3c7c6b3870d00be53542848dd911da032442281391c523d346b3836f01860c1c7744025804a226c7148f4d1e3e3bf4386805f2f8e))) (q (ReplayFast.packedGroup 6 0x21d482988a12ada500c9a693151026071c02d81c9024a1dec63787c3072a562c62b8c33093a03cc3b58457055e218a089c04d03f200fc0768c9727c200dc62b40ed807e57cc604804d03f22834ba6894518ad01360769711009903b601f804d04aa3e640b18c090b1a17f458482c916ee530ca968c6f193216f447380ec8203299c792404d895209b40cb826f01ba00fc64b8a750226013463787852a8a2c2410b810b1812315c12886ab269e51ecaac97b527920ca44b5896f00b604c439883f9121e19a42cb875103090136254826d032e00fc64b8165181212fc350810120ee320402697731931040601f81651812040462b84a904da065c9d6826f00320654a96867b193204549f481f5022e32043dd88e5072e30ca08bc03f10b20c6c619874b05aa4c941f2817e822b2a3cae44113807e325c3b58c5702162c240d2810118de530c6048a550986018c09e4101834a095401f816507a20652076c89f218a185c3b9811310e60f0a042d3a501dd017e2fe8151248e136c9e940558eee129c106403f807e017c02a82e3020100fe02f8055007e0214565857128ed021604281f9007e0b2402f8055209a03b4ba688d1210a508c5a9408580be12cc24b84cf11a25d342598497099e234c435805f290e037407491910eee2f9a02fc4b3010a017c0fc8497099e088410d405f810a017c02a803f09660b2400c942308a2022446888d710ea414c44a8115181e1aaca61811b2c1609dc9a2934d18ea03bc09281c70f861dec84e82c1126d045602a8085007e0b2400c942311ae20ac427808905c6030c2fa816b095203743a5826b0e724bdc4f785a71b11021602f8055007e12cc5878acb0d5604ec22994770e7203bc4f2960b057a234446a8199024a07e443a9053105212a41648277268a4d3400c81c70f861dec073862d15f62a3c18d405f80aa0b8c01f84b3010a51dc468905325f200d40f1801900be020c0fc405f807e12cc02f408580aa00fc042827b03f10216171808387460cfc1d24055807e12cc02a8ad9010630e4a4a808503f22f74254816511c630842a780ee810701540418bdd02031d9401f83a2810700fc02a974d11a25be484281f9022e306202ac03f00aa020c0fc81c113322344469905310d6040408a8acb278a2f9a08ac497007e4c8c01a81e30d4653f4b1b8b5301d22a92080c4b303f226644689053007e1ddc97c8035020204548c841018bfa1ddc84880d3913e1bfc03a408380aa00fc259904d01060b2407694c30ae631045a9974d02362344077970301a503b60b1904d17ce12ccaa488d3113a23444529053092a00fc12a85fd1f3203b45f88021024a16f41af40ed8b1a12a412a85bd0b8e17243af877301ba044c080834d064e03b407792c5006a26c447389050da103b6260848f21be0ed420383c28107413401f808315ce15cc5654083895200fc0b2904d11c62bc457383cf01dd015601f84b3036a03bc21e87cb00aa07e424b970905e62344344905304ea597ca50808307262bc202ac0ef0f96095402a8165027a00448c7800b0cae19741404055807e0b2400c87cb087a01542598acb181e17d491d88d111a62354829890310525284409881101da2fc20dac055007e094c26082cf036a07e412a82c90952295400c8acb181e115426888d311ae2274427882b04fa0e4c5f384950bea27242258327082509f601f84c114aa2b2c22a84d111aa20a44698903116e234482985f5059e12cc55e8bfb092609f43e182f3102203b6348868906660e4c2d780ed17cd09f621883a7137d06d602a803f096606d401f906f00324e1cae9803484a7015401f825300324f6401a827d274a2b2a13ec4b300aa094c00c923b11a2414c46b882b11a6243c13d81f90952238c6078bf10bea1e1498a8a1b0f322044344868f17ce1f7c3f2827d11162fea13ed33305e909ee12e822104e9094e01f84b3059241bc0fc81b5959652546074055807e1aac09d80ef00aa0664a6189e5117e0a6457d8455092e12541d7801903f206d4573419995e2021463a40558726015209dc03f27ea26ec13d801880ab1aac25984c110b20b3c02a827d11a221d4829954104ee4d1424494b880ab00fc219844905f2312201fc15b00aa00fc129813b03320aac62e82bd1376114c22480ef1832216462442ab872a066602a849702761aac45f803f006e310209dc03f02760662129c03f0276066402a81c1892e041e25988cc807f12ccaa488d120a64be402a81d904ba041c64e860525ca00fa083c60b09665524468905325f2015409d974d18224b94a8f8b3480ab12cc083954911a2414c0fc8055081a042c97c83f926d642bc9b6819701ba00643408c8726de11ca083c1f900aa10340858b5307f21a04129405583f2042c12a813b0966082c97484a926d642bc9b693ad032e115415583f90cd21ab402a8be70d564fd44f2953f01de31040e384c1020e124c624810510b20ebc99282d50e9630641f290c12a85041e085813b17ce279462084c10966065c355953f038e082c12a84cd2abe0bcc468877b0f8603840a4938f0a2a42740828963038101569b5936d05560fe43348455215e03740cb820b0276056c25984952a92219c46a807d10ca08940e38055181e1dac23982eb17f62fc40828149271e103c1bf807a80ab0154259954911a622744689053092a) (q (ReplayFast.packedGroup 6 0x23448298485a69a52845f495f318a50f9e22a9067002e2fa4a968c611886121422a934d0ef6052430283f9138a17a49c78669065a164c18d83e71895121622a80931302024c53e910512ae1212202c40514fa1332242c01717d1101600c840d0902312c4b68829080a4fac6304405a5ca183419687bb08091206991937918c105ce0bc81732eb511ce4d480f688d31dac5b544678e46178c28d844bacc205f20a8c1512bda15541de443f9d4e171c65185c887e70fccb21945c884b1804285857a87770ee421f434d8e72115c3e489670cea11d43fc834d1146257a177c76b08950a760a493d323221decacd418789660e5c0ec876b092a16541dd83fb08ce094435582ef08e6112c23484252a921ce439992f714be234446997b5064e414c146889d0efa55e44629577268a0a743d085a30b36232c463818710a911a65d089b708d111ce259977712990bbe259876b092a0bbc22594291299119e259876b092a42e41cb8b83084a5524229814914be235c832837910562e4c511846688d3518400c44678332119a0ddc1bb10d1119e198879a8897066421fc32d0f3510ee120824b00c2331c2718d0d233a05f2218c4952ded106e0cc832d2055085e048803f042e23da20ccff927ba3fea209c01908131a040384407877e3cba202c3bf0ff5100e5c680eb18150fde1fb8f151e5e0d4478242398472031c11f93571cc21d2c1968e4f1e5e188c78243fd9e723c3c1e88f4287ef0fdc1bd83d11dfd0fde78983531e050fa6797863f1d350f9e3dd820c87cb02648b640958a3a02521f0c51d0bf10f6628e84ee80031474000403f8aa200fa1ebc53b007d0f5629e803e87a314e401f43bf8cee00fa1dcc5f7007d0eb629b803e875714d401f439d8a8200fa1ccc673007d0e56338803e871714c401f43818a5e00fa1bdc52d007d0dbe295803e86db14a401f435f8a4e00fa1adc525007d0d4e291803e86a3148401f43418a3e00fa19fc545007d0cd62a1803e866714fc01f43318e7a00fa196c737007d0876229821c865712cc26e419d865e067218cc11317310c16259851085f7082c52c413b8aee04ea17cc16d167d009602e802485e3056c16442d5802a290a161c24f0b950afe33f85da82cf1a9c0b342ab84d600f44ac42a386b2173213fc6f515e909f600c81bf0226396213dc533007d09d6826801884a70e7401b83a2845f19e401f42219aba3c8c0b08e2083130624404421b8142018433f84f483ff07fcb18408b811600fa10bc6a114c5085602c851a8423084410a420dadca56ba103c4551615027e055809f004507ee5cd81a9184907e6020816883b7092c1038018839f00fc32f90a714d5072e0c7819302bb090c0ae41c1801a005406040ff81fe161401f41b5845e00fa0ccc5f1007d065666982db0395061601f81cf21de350a0bfc50d29c61c640304169a4d2417c27c413d80120034bce820082770c8c3a54131807e2584787411b8df6444a08bc6751491044e10581fa81f71f2406640ef81de115c229844116dd03be07d8d6a81db226c45a4027830200c4013408f811e00fa050c583014200fa06ac4b3010901862bf8061007d034e535803e8123139c01f40858d4e1f2433a933c80b72c34a7e404d889e19d43e486a7066100fe076803f010a326402d8b09009a07e406a80ef0f9e1f64336809118ae03a47039357023d024601f80d31812044c637809101aa03bc25c808519321a9c02681f90d46093c36d8c8116c2059a089c03f094e021464c80d501de1f3c25c80ed0d4e01340fc86a3049e1e1442886b126ae1f642f78c97032219b4970859d200d035601f80851932184435380d31812095c02681f90d46016c584824f20de2ddc0d086391902035462b838718de42b40899315018a325c8bd896b16ca5512089d0910eee17f447e40d5807e034c604804d03f2016c8378085193218e464084a3284e0ebc5bb866f0342130c3518b0906764e54434886d122e21945229523038e30cc13f845b27b6035416e833881db00fc04280d3181203b4837813c81db1a1c042c03f01a6302404293a526d2004468d86550b6613148c7800a810b00fc0698c09010a00fc0698c0900b62c2402681f926ae45ec0f190b916ee31bca7a8a8281c312e415140d3807e03b464c804d03f2016c58486a301c2530c63785fd2e9a21a49ca893118ae0cbc3bb90911382034a070c03f009a016c584917b192e03b464c81f904e6530c2fa8c6f022619a43408b77032a2a0c434886f10da21d482980e1109e225441588651052500c9a686510ca605a4092877b2b1630ca089c03f009a07e402d8b09298631bc8bd8c9701da326425f86ab0d46044c9ca893129d22a0c62b8b77056603bc9b4881312da20a432483931865044e01f8c97009a07e402d8b09298631bc53a886910da414c9f98911268a1a6c0ed936919020ebc42c84c1071503b601f80ed2a5a2dda076c0ed12d659f2076c03f299a03bc02681f900b62c24351886b272a24c462b87c925aa04bc1598c6e80b703b402d813c81db056c01f80ed042e3022076c03f04e6016c9bc819480b700fcaf98c090c0a016c5bb92e519320fe43348611009a07e435187c9097e1aac127967d25aa059c4b681250b0e246c32184ff0bcd016e01f95f3181212fc355815b14ea01340fc80ed192e19ec089886910de) (ReplayFast.packedGroup 6 0x58a41d7874b04a60f8403dc4c1221a4d448a7405d8092006401b80b308be03dc02e840d075e0fe4342962900f618140308309062a4f74251964d07de49b4118842c80f71a1405980f708be443403d905b0c0a443401b81350a3605cc393813f03c210b209ac073089501ee01b90ef0c0a01ea07bc68119b1027e118854904d5017600c804908be02cc01b805d07f21a1434084091226027c97486ad00c201148868324813f006402483f90d0a1a0422f8037013d017602e83f8813f0c249ee80f70e364e8c04f40f78e8643d404c809f901611f48fa405d872e00dc00b86850d02017433484bf065a027c3dd80d998c6311c2348c82814f1eec642409f80ee316c64d8c730ed602a203bc7c925f24b2c3f9405d981a302c0a086028093006402483f90d02017431286810d0a19a4219803700e211843ec84b300ee027c0538986813f024c5d08d13013d029e00893ed132501de01b85290866419202ec01900920fe411e936a809300644db80a7003203dc059805d00ee012420692e9006e02cc8868077002e012406c936b0d5a04f40be83ed0a320114505832481b32c940d9824080ef005c12481db00ee3382024c017016604d4886803725d21ab403d90ef0a360c94366843b009204f40b9407b8012050c0b9405d814e006407b83f900f64ba400b80b3026a0e5c01b86ad00c2131c3ec831527ba01746748f47137201c4251964d0f7a43d436581ad048206bc1ee83eb0c3a036419c41ad802e00dc0e1405d8d5a005c09a803700ba01c401b8017094606b40cb82410387331ca56817d0286082202ec7d9028226e412884b500ba06646388c9b18b232345e7878f111a075c24e8a04835b00dc29487d92a4e0044469948f1a25062e6b38f0f028f0d6c78f407b8c0a4dac00c83f901ee02cc00b80a7026a01841848231035a1ae4567807a82830b7c5f240d981b21a7a07bc019014e03dc0bd80b50e96027401b8e61076e1444886851b05ca1b0495b40f78032029c07b868502821d2c00b814683131b3436096cb0311051e09a860500c1050630282530032029c0a08cf90032029c07b82530d0a443401b8149028e05ce0be84672ccd051e05387d901ee0064342874b002e00dc2068d091ad20ec40a3817317b630ac67a8c2482e74fac611972110862f620a3c74b079a30f40cc90308283005c01b8241029205f49b58cc6827b01cc09f85df036e008c0d681c2826b13dc8738cee82433b14b3980391b0903e607c8ff106de362a07cc3ad095503de00c8249014e005c0ed818b041201dc07b80f90e9629ec05040f98c1a135c2be40f78492005c0ed818b041201bc01b8cc70c0a05f2053d3790031027e198954908a65a4a02ecfcf1afe0dbc7e040218716356200bc0a7002e11e401b80a72be6008402e977b038e0c1462a405d8c0a014c04f402181ee142400c80a72172094c171801704e6056c22a8005892a0ca43c284af27a223444699053114a5cd444e8811262a008467987150d26017414582cb115a221c44487a1108a04d400280c911320bac1a382a10ec624ba07bc60508e5029e30280a7024203dc04fd77b03e646dc284847b028e42e412986b10ca6002c2f381911496164c04f806081ef029c09080f7236e142423d84832be6051cbbd90b904a603e40be831d062634841f789b90fb20ffc77d41218a1257cc0a3977b2172094c05b89c502fa11cc07cc037027a50e409040a782e61ac435a90b904a64dac9d690af159e4db452a814102ea238407c8281052a062ca9986872b8e135c1ab944f063e029cb25452b865a3d0a294c497092a024a293c4a51ab11496235874b1af913b66ae84ed1ab5148e7878f2d06823c7a290cf0f1e860eac79645118a22148478283411e2914861d5836d1dfd147e19683950ff114766b689568a2711741d782410e0202cc23d881a85d357644918795125a0ba46ef40e18cf60382288cf111e020d4c791450984ae42e40a3850905010b3e19784c1070e27a20f8c5fd22ba0d642aa889e81630ebc51f82cf03e255c4058926d20b514262fe91d91f324d5c8c684e28a0f10cc21645038116359a280c2b71f320e6c30d82da89fb02445e744ef845e13ba27ccda907a23632277c0911b0d13b61e88d5489d736946d4837b1b2d139e6ab83511aa9138600890951df21fa479a44dd80225e0c3f487e71e5d136e03f8034899b1ab46d444b5a00240741ad8d9e894b3c8c1ea8f0087c30f8425244ab9b2a0d046ce44a59aaa35741a98d568913121493b9298890b457494985e689031eb43ea443987ee012c4d643e79a9219046ab43e187c23c141ad8f1487c30e2c1ea8efe81bf0a2438880250e9e221c92787b71bd9000600080df106d0396886842c81bf242c1f040078872006400383e715d20bc453e9526800f0f9c574843900320bc404986a314fa28cc46888d320a621ac991957f2c6e098c6308c4b01ca037c0cb8681000e2fa40f489a50486118411c4007a0a64c8c003443989661154a8f867b0126135c2408405189648ec46a8865087208aa240c3e715d201f40458481284a25ca240d32310763182202c4930db90f9e20283e70031101620284851885101685c8be909621224105848112e6236c202448988a60e5c60d4485890a12bc1f3897311b62464625840d14fa133a242c78509090f9e1f387852476))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc189832101560c1c8f086b107de59ac091842d0ca2144202cc09d07f2181433f809f08f60ebc219855f090e0e5c02c91490bba3abc03040598cfe027c23d83af0866157c00a8455090e0e5c01b80a9016605bc02c90c500c24f7400e870a81674e3c082803702fa17a49e9966e815319fc7938d61075a3c2204fc3af0866027c55e90db03fa041432a85810946197432a865b002a082c05483152c4e0fbc8538a6d0c1a15f2054c32501420ac4306860b2196073a04fc3af072e0054219820b006e0b4c18382ff05a20c2408284a307e20fbc3df8293013e02a43fe87590eae18140de91210b8e086c02187608153005421983af09460fc43de87bf07de027c05480b3043e3cbc356867f2cd602d678283ad094902ce65486050576411c02c86b081530fe433f832c813f42dc3b7875528020fac3598d2f195e347c33f83d4813b005417d820b01de094c22a8433075e130401b8c17002e2f6c00f8c37002a128ca2d8a8f0f7e381443495f1173609546f281b9020a46cc0fa8051904630c2024c455002901166f291e102de042200fc0490c16005c00a8045013a014433a87c9003e2e3404f824f0d4606845f784bd018a059c27285870b91012600a952d013a011400b80491719027e00a8017072e2f6c39c84570ff203e44ad4049813a005c01b8be5093a050460580f3009102760228015006e0202028c045002a00dc028808188aa0176294906480a305e406e8045002a005c01b801f171a2f9424e86a700921d7c0a086a303420b0c1338bf910da59344888d5080931a9c00b803717ca017400a4045813a0054040809f01521aa4024805105f60e5c6318329002a0bec1cb8c63086600dc9b690af008a03640ba872f0fce02163c28325058204e2028c05100920054040809f01521aa49b690af00e20374ac8834d18c60e5c612405180920054040809f0152294c0e886a90cea11c423684912c0a09b41378071032e03743e4896725f202140288c2512d625b44b786e1072e2274432891b1056318c1a582270c8e1e1401586950c2a0ba409c40a988aa10c204fc0810092005401b809d06ea311a04ec0150102113c35486750f9212fc3dd933c8103012400a8017006e020422a93eb14b64192040c01700922fe401b808126da0502040c017006e2f9424c80150d4e42bc06e805dab220d345458bee8093057c8f0810502f205bc0ba804909ae18d400a820b07f24ba4207868706ae17ac397877b09b101260af8015002e00dc00f93d90281007ea968015813e017434280490c164b943348017002a04d4196801f08122fe46068b8d0f7629c448789552da1007e024809f00ba163430592e5006e02cc36184a30916094c21f8149027d005602e80490102027c02e86850092182c9728669002e02d400a8397097e02cc00f8c7317a2029c642832d01521e1435181a90ebe4c9cbd29190803f0e5c25f805d05c6027c3428669006e0cb497c87c900ee25b448d88290ff21aa412887bb0f6a29146b88c47177a318c22c81d5093a007c44b88c2802b02d402e809f0d0a1d2c129809f00ba1a14024860b25ca00dc2c68149111e10fc2f4915d0f120de43c39277002a002404e8b3701ba050caa18c3717361afc61241438946122c1498a08816b012402e809f0c164b9401b84090d86128c05a82530b1a0524245843f027f17a45c08a08816b027c02e84090167017423083970092128c04f86850c164b942c6848b0abe43140b782a280bb02d401b8b51002e2ccc024860b027e0e5c5a187390b1a052421f85e922ba02cc3c487870ebe0c4444f8b6708d6471402e413f806e02d45a88b5d0652005c599809f00921aaca8d812503e2220c34340b5816a012401b936d0a52041a09ad36d009103e6415829c816b0124bb78049016a46442598037002e2cac24a815b26da2c5412780f916520e5c596835906521e140028125086611248ac88af165e229c1d3889d132903e602491910c164a3c01b80171656125404f82e319aa114c129891520ca2ce205ac0490b1a027c3058017006e05bc0ba915d27a61c8c05a8359072e0de41bf8b29087e335472e8801168a35a205ac09f0092182c0b7915d113e15549e9872302ea163400b803711ba02d4596839706fe1e1c594843f062208ca05ac049002e027c305915d27a61c8cb3880371656056c1b383cf04a6220c8c68b3105c644349228507000902ce024860b0e725ed43bd9342813f4d5c024407b97de155c5f2404987f2181402440718ed6320a02ec44d10b5012600c804900ba02cc05a8681013e01c411b823103d601ec34280370e9603e40308185221a59640fd86c1057235a207cc07b0d0a13d493394210dfe05f4340880b013211f423d825306fa10a205ac01900920174059807b0d0a02d43a5806109ea499ca1086ff02fa1a04405809904a60df459340cb81f2406c6ce835b1ffd02d605a86810d0a443401b936b047a10b439392010132032c3ea40b58d0a1a04886807b006e04d428d872727462c9cb65880a80f71a043428239013a08d4730807b016a1444072c42f01c902d69dc83e5085901ee0ba807b076a557434e407b8d0a1a040b88235047201ec746914e816701740248019006e0ebc22e80b302f602d404e85810d0208d411d8e610a2601ec09ec74b0a2102ce1fc80190092117402e86850d02) (ReplayFast.packedGroup 6 0x1c469b8df3087a015a077cfb501e637da022d64d023e03bc07c83c7078a011474140f9823e59347e6804513f903be03880ef1ddd01c60388c4681df115420940ab9ffe03cc70140a9800a047a04fc6f10de602ac358964d0d1a202c65283210bfa02a430282110612047c37b83a106ce03bc36f87ef0fc634e46f18df51c0e027c02b40ef823e1bcc6ea40a988fe11ec302831f0dee1bd4379874106420c241d080ef0152176468140ef878e03bc6a740f38b4e0d1400b40ab8e820c7c37a8321015503be4f183d71d81039e0198f00811f023c6ba40b38166051c48040b7816e36b2071cfad06b635e206cc0c51ab624041ad8f12818b139c1eb83811dfd02ae7788d5307ae3baa054c0ab015102de809835b204d02d66c08dab1b5a36346b7802500725b72059c0b307020f5c7fa40b39b2e0d446c640ab8156362c1a88d9481570e041eb8ff081534014810835b1b45029e142880a813f0fec4fc409d80ca281a04ac0951fee36141c08fea812b02541eb835b202d02566c783511b31023e7d3835b1f5501269188686808b00dc134880a806735641ad8f10803f35541b78efe802f001c62c40158e8206641dc85ef0dea1bc40028015113e1bc43798ca52c9a1a345748afd157611249f584b327a200d446992e510d60daa00ac89f1615003e28886ad07ed0016007801f002a082c01b83f90cd2023c0028c5b215e4dac0bc81970d0e005c3bd8785008a31cc64280a7072e239461b4017803e0014007808f26da326c00b8c0d097e1aac01b8c5b0ed600cc350936b032e42bc0ba817901ba135c12883f90cd20054105934d2f6a42ac4b5872f1206243c0308597081e22c42d881050c3e4ca46424005811e4db400b801f001e023c04a801504160fe4343860d009200dc5f58495182612cc26588d311ae227445b882b000a2f843b5873906921e5404e8bfe800b00dc007801f002e2fac0ad82e3072e00145fa4095802a003c1fc808f012a47840bc804909a22344829820b0d0e4d3404ec77b00890256258800f003e027424a8095013e0e5c0f38c68813f023c12a800f003e0054105803704a6342461490af26d612a4ae3846b02ea06341bb8748812b02742588015011e0fe4334800f041600dc0ad81a3088e5c0c46988d5113a22dc4878865044a08ac0e6809f1a121a1c235860d1dde3afc015829b012a20d426a89bf216a5d8c23b97412aed027e171801503460fe4334844709625c0c46a8865044a07340e4822b11a6243c45b889d013a1254007820b02b61a1c3dd84d5137e0f4c01686ef08ee0a3c04a8835216a20741ec80e30ed655da04ec01507f2003c00f8037189a111c04e8c1d072e2794622409d8cd21eec10e408f813a023c007801f002a005c0548397013e2f8422897aa813f023c258809e8153023c00b800f003e252c04fc09d002a0124919409d801e007c00b809d072e2eec0478b930092279204ec08f003e005c0078b93096200dc0498529002a0fe433482531742114426488d510521ce43fc80e71786128c6898187020e2f5a047c01f001e2f4400f8037001e316c00a95f110de2284434849d002e0fe4334815b00665e4c4318c0d039a07248298875093a2a04a01934f2e9a326c3b580f3055d01663518bce801f003c1fc4033802a115c02c40278a4e009c6aa83ab1ab9009e19a80b4801f19fc013825305c60164019831f011e0c541848321065a003c8dc809d1aa60eb4775408f8d5a3bf2019c08f0cfe00cc302832d002a082c05a809f2242342c15386190b76439a04fcf23082e0dbc3298f14811f19fc0198605065a02d43048912806719fc013825305c60cb402c8ef3004e094c18e867f065a3572013c09f002a115c33f83970e96005404f808f066202a4013820b006602ac48980b30a4a018428b810481670054105817503820aaa055c3970e9600540478331015219a401b8d5d1e4639840cc8205149e3162019c67f072e1d2c04f8331002a023c019816f02ea32a48ae85dd067900ce0a4915d218a4a3c59e40278cfe0e5c3a5809f0662005404783670cd2082c01b815b08a202a401980ab09a2357446a817102ea0704b0a952f10ca38846e78ec91c9e08a4144802681570054105815f26c2149412f920c8067005404f84510cfe0e5c3a58331011e0d9c334815b09a2357446b88d502e205d4730889510ca38846e78f0505fa08ac114803305122892054c17b0999027e33f83970e960cb404f86ad1e85027e33f832d0cfe0e5c3a58f230cfe0e5c3a58199013e095433f83970e9605249c5858d122642bc7828175075a357204fc397002a0ad467381490b1a4e2a04eceef063e3c8a02cc01f002a00dc22a844f013a0e5c02c8c4718c63214302809f00e2320c9d88bbd138a0cb40cc89130122106204fcc63003e32141a7858d0c16005c5fc89c5065a239c07e92470ebe2daa02cc09d072e00542218455003e00dc02c8c5b191e027c0af8bd1093a53f400f8017181a06ec639409f803e31cc302803718b600541058c9b27622f448f086b102de1a1c082850f02ea128412a83af0bce17ac2c88db5091e44a426b817e80b302741cb80590c0a0054221845518d6014c1968037189e027c5e2815f2c3e32344e181990ed6106204fc037189e005c6008015037657c202cc09d002a10cc10583af013e11ec02c817502f6)) (q (ReplayFast.packedGroup 6 0x3620bac6ad0ffa1bc485384e0828f051c084c10909d9051e356814709d9052635394bb268a4c845f74147867e0f5447f41099e5e0f5c7824107806e005204ac147020d023604a808d012a05246c383411b210416082810882df1ac451c87190736031494a827f02dd05ce38d801082df076c18f874a829302541b783ad1fd9029605780a5017202b4340935709ed02be05792e5014a052418e8681014602b42e888e70046096c8e684dc82db0cb410b41678d024d5a0a4c0af014a02e434083f6815f0c84052c0af02ce1a04034806d014a02d40a483f6815f1a0411c816d007a0914057816f0cba13740b8c71d002905be057874b047202bc340843882db1a04002967f017d059e0b3800502be08e4776416787c600140af8f150fe20f8c340800502be010480f86b10ad645fc3f6902082bf01040368559017d056e17693ee8293199438d8660828f05241998146829305241af827b1fdd05267fc83512031051e083837b07a23faa0a1c5292a4d050612d9092827f04e400a869913d904e600a8087142904d61df841a805f00bc583410f802a021c4bc410b800a0e92084cf031e260d047904107820e3fdc7f6836d2005041e083901706a640aa083c3410756407a082c1051e220d44780410586be09ec77f4037806e5b2a07ec7c9008903e69c1816d077903ce2fe877312d101ee2fe915d070a0e6a03ac36700ea1ddc1d0407580f600d41b3858d0bfa464444f90f9008e452403a407b8f0a0d9c2c685fd0d4e01ec8c890f9231a18d492280f480f71ddc1ac812500f503be24f803713125932071c10b002609d206fc3b9033201c200ac74b002a1d0a062c0c51ab63c4c1ad8f0281a70e5403b40c981160ee40b540b7a1da143c36c40b58d021ac405b80b501ee02b422f81ef013603240f7868126ae02d422f824707ed03262e891cd27fa5a3205bc005016a03dc056845f03de093205ac681000a07bc05a845d293a09249ac932504a502d6340800503de02d412493cd059257e205ac68126ae00140f782390486439c05a809b01a6175c2ec83a504a60cbc2608391083e1044331869b2b8902d6340935703de08e412190e70369026e3a5845f002a026a059c33f07ae403a04ec4f91b49026e0438d1d0e8502361ce835f04f6360a043c74b002a429a041c0410b6d01c65858083159a1aac0438abb092e01c457e89bb160a02342298adb10b222fc579408d810e2aec0418acd00e22bf44dd8b050d56125c258899705e6419468b851d0f86033446888d310ea414c43586a329fa58d4b2f8019034e0324246808d15e5021e0388afd20ee006412a8083159a11549fa8b05010e234468b849515d20e1c04d408780e22bf483b801901062b349fa8b05075e54b406686ab0942095443a90532ada500c990934d038e04943e1877b107a02745478a5f18620cdc16b808706060a4ca4c8310813b020c566807115fa41dc00c845501372794579407181362aec16480191616020c56684b10f762a2406681f700e1026e49d8b0a81072c2c04e8afd013600d4059801920de2c1421a83a908f244ec0418af2816702cc26184c5079502ce04d803514aa4e1c55d409ba74a2c1404e8afd08f22bcca39816501362aea04ec09d003241bc58280b3019a51cc1a140b3813a00648378b05060a071c2d984c5068502ae0f18064813f078c00c409d813a2aec47a8b0502ca0d0a04ec2072f55026e087801880bb3adc31f902880a301740668ae500a22a6c16480930a52078c56086ab137624ec5718ae1013622fc56f409b83c62b043558859091a2b443e184fa80a3026c56093f515c62b9422a89e515be12cc02e80cd2466024c254820b26d604549f4829f00a22b843dd807080a34eb40fa84a904aa13041d7831b0d8646cc028409b95ca12cc22a9233012612a40b288e315be11e457140718cf61154196820c80bb2b940388ae100ba2b8c3e4932312e221ec04d8ac12cba2a6c16485290089026e83788f515364e1c049405d887a0174164953b153501c6038809b153501c62498071013a027c57184a911c65184560409f895a28da04ec8c112da4c8a04dc2c900e1020e0e393b280e318e404940658fb203ec00840638cfe28f2022c6a70966414499040398c4e00fa016c74b002a3aba015c005010500960d28062802b01c400a8045063e1bdc37a86f30e820b8c1908309004a36348098fa91ef600ac836887d110a440c8979015005a3fd42ec85d7242e027c808402d8d821b148d491a50139009637986f70dea009407180b7016635bc6cb803920da019443e88852206026c8d4809d1b5e0fec31a9440804b1bcc37b86f50bb2175c05a802d07ae3d342ec86f30dee1b0405580251dd102ae71c8e350ab6037a012c02501563b4a05acd3d016a35e206fc0ab013e3ba2055c887219241b47a8409f8e2200947b08e1280e31d0400a8045063e1bdc37a86f10de61b7c1718fe91ee63eec7f1803906420c246c08fa506b63f0c2ec85d71c6e037c7f34015808a00547964057a19e5962022c045063e005437b86f10de61d04b26868d1016329423e847b1e4a1ab42fe8605023e37e41088cf1013227e402b8019037e08bc319405781ee07bc1878426808b0c7c00a86f70dea1bc437986df013e1ab4762889f2c9a1a34652804501560014190830907420d9c07783c70422) (q (ReplayFast.packedGroup 6 0x23c043c107052d017602e800502be043c01a8115010e40f20afc05d000a3a9431e810f006901760028171021e00d4043805c82ab002401380fe8087010cb348118825b139486241158c8218ec75d410980860454167944a801b003401d82aa80970024096804b04aa01cc004812d0d5a16f4030802d001501ce329807280971ad402582552462002c016803681f318dc5b440578e3a015a073c07907ed032e1de80188183010407c40bf821246a2052c1a303522c5203cc0090d0d004e17180e7002647142fe80790aaa1ac203cc09b01ce004c03c85fd0b1a1ac417180a50d0e48dc650921c814b01b4065401381ce17f417190f1014a01b401d80130ac61ac2009c0c1002602fa052c15500f20b8c052954282ab0b8c2fe812101ce1c743788f810d61039e171800500f60e8a072c0090d6102ee1de85fd21e202ec030407985c601e2065c15f0ab2010400980c080f3032c7ba80790bfa468c1be91d881970ef41c6839a81730c8c23540afaa5a06d2056d57523e102960908ca32189026e0049356804f08b402f401387f200263428009005a05c41cd8e1b0026007c356818a80131a1400486ad0a55002604d868500261a0407380270b5600246718335193d026e34280130d023c8c00280df19ce039c004802681070ef41cd8e2b12a23e640aa9760802708d4009405f818e013e02784ff014a10bc002801300da43bc01a8011065a0fa2027c04f010e0014009866503fe00d2027c09700264d5c20a800e8027001416480970d0a1a040098083009e02bc0208a4102360ef4367805f28de019c1c9914281071ab43428681005a4a24043818701be06b2027c685012e003c3428681000a025c0369277010602b402780df0135013e16486ad27a643c402791548137025c11f86850d02063a041c06d0d0a1a040028097047e02fc01d90c501be063a009d77b050216cc23d801302ce268426d809b05f2020c862409b8026013e4d08212802716cc23d93b30502025c00982cd0136031c019804f0626094a04dd3b30741004e0099448812f028c30080a30bfa025a02ec05d2045025e05c8097013602bc098409b882a0ff204bd2e70136028c05c910d012e01b493b85d9073e38740658e6107f9032e36086cd047608fc0c484a7100e5ebc3e040b99472028e002976f0145026e002809b04a5028e35b868501be3cb204dd2e70172028c22f80e5014602e404d80cb08be09141fb91df0e99028e06586b7006a028c05c89a30fb200440ff910d0bae43742ec83e90fca2242065c0350172032c21780f4819702e40658a39038204c2065c0b9033205bc0654199814602e487781988387005438e818a838317f4057418f8d5a3bbc944842f13ee3c8a00fc01f02e2009a09ec18f2c86448402190c480970954302813d009609b443f826b0fba0a12096c12d007a5c7cb458280837b193c10041bb8b1a0c041cd41b994422ada0dac005006906ce353832a835f0c7411c4145a26a1212046c08d028a0282080c0052f16146c87786c12caa03fc166803b0911025634080ff020202520d2caad157e2b5c56a410189fe0292073c101034900860bc83bd0736040479180212175007e00f80e6835b1a0401a8235194d05e6016839a82df5dbc057410182de0dbc19a8f14801304047b1930d02f2003400482d8834f18440d08a830d465b4a0d2cf1100423c8a0cccf2d1e860eac19a8f0f1482359a0c6cd0b0279061e2c68265073503e607c94d52189061600283210185012e023804b04d505feb4583bc82fb0ee4660417baae20fca0bcc5b9284105d63568d6682df35741b68d56803f007c1a083ad1aad057672582191ddd04f6873804b0b8216d4928869f0d8a04f40c786810c39053e2fe8018828f05bc00a413d8096063c4ac9642824317f444f4109a0d23452083c5fd108104162fe921721ce0572080d1911f32011c8f486c50d82053c30e40d98d5a5dba057c56f1cc100c627f80c305c60c841838313063a398c7408e671cd60d7c05787171d0e46040208f651d165a2c71f86ed078e3d8444390c920da0a94018833b1b7a0ef4ae640b386f60d4c1b68e731cfe46048cc8e830fda39a2057c0af06da0eac73840af9cf60d0473b409d89da04241ea833f1e05023e04e80b3206e0f5480440379e3e00dc1a9838b1b1900de6d4835b201d00ce0028037015e1ab43af80df006645cc90b8104806702bc356803701be023c01989250196030a019c03328423c02047c2352842149c7809173006501ce140851500e500dea108037015e1ab404781070a21023e01b80af0d5a023c9ee8510811f00dc05786ad027a0d7419d82e3011e02bc01b86ad01970c84288408f815e1ab406f803700c21bc4853802d002a1c7c25a85e50e0a352c04787fd0d32032c33380d9006a21f444287cd0595036609095cf1d8900de06c80370a2a1c7406f80af0d5a1d7ca1086871e461ab40808527047e584a06cc0af0d5a001406c4105820228b479140d981be00541968f2280e701cc10a40afa84202bc00a80d90e3a0412057c6b1015e0064a10822f11fe051c79783d51ab5051e0a385d1284205d434f87fd00da4c1c0f6417599be33941e88ce6828f50841fb40afa8420fdc0579421028e1ac2057d4210ffa13fc057842f03d9036600a871d279e036209dd16f21f9036635681750276) (ReplayFast.packedGroup 6 0x2c0408005098616cc9d281c7060a0332040c001003242e400284b32a3e2ad423c8ab080170014005805112920094032400b801600140cd400b800a0004038801903b20cec22a84b301024f4401a88d111ae414c452882b05de19fc2858087001604940ab877b22b22ac2011c0230206033c925409b800a0e4c569400180024d5a041c1e9014101562fe858d23b2179c05b82da809700140254001800a17f42c6800100f2020c12b921d27160e6c02a95848107000403c85fd0b1a020c12a8097a43a4e2c0028079001216f49d6968b0145020e002809b0002084c0288083020a552446888d32e9a21ac5b64083800a00042fe8009152e0154002800900262a6404d858d000201e447385fd00a212544e88aa1033e020c0fe86532ec24622041c005001214140b78a9f12762a52000c0050cfe033407a80ed000a19fc04c85fd0b1a004c0048595010614342b185550faa480486286d30062424404b830d154e010c6718c9f09760002076c00502c619fc066809b034e03b40e3830481db00140048a95092e5af40769064834f00140b1867f019a026c0d381c703a65af4259951f1569069e002867f019a0c1404dc0050136069c06681a900122a8ca968ac900d7130cb5e905d038e055c03541a9a17a4d5c03c81a7853e17f4002809b065a02d455186b5274a2b242c688e7034e04848c885bd1f1e448455b81a11c9d069e3af87fd0ede1dcc14381ab0a2a0e6c3bd97b480f7158403d409b813600145518b01034e4fd456441a7800a2a8c0d4822f16021d9457781a7259652820d4c00503522c020d3c005034e2c020d4c0050c0e26840298aa32a7603320d3c0ed065a33120cfc0050741066615684448327122c688402fa69e00ba058c45b016100862fe802082f70ecc0bd418f8a020ef2098c66f034d003e0078130817306bc05c418d80be285a0c5c60713e1062608a89f2830f180466b417f8c0226720b7c1152b8d057e004906280bb180402e415b8c0e5d2a094c60129ad048e02f8242822f0024125403184b200c2050c0090141045600282c8820f111c2024105897e00142598ac88193001403694d48167001410181b900e1028602f824880c715740b84059800a02840318033179e1d7c065801900e2316410180b3093a0164a7e82c510d211d482992f9006a19fc0ab80878c02021a031c00500e2032c00c8bcf2eca320c0cf8807094e316420e886d10ca21bc42780b3040603249d98063038e045c01a40a1800a032c00c8c0b097e04149c48d31006654b40504105800a302c06c8c8300e2032c00c8bcf033e043c08381051015043e0028bcf0936032c03880191816113ca9680350d62014c334808b10c5041e60581070d5a59fc0194107800a03646418bcf019600640cf8071100e0416253811f040629a206cc4bf020a07dc06c4105819602bc00c40d9800a01c4a618c710196006404593f5065a323442c8574819703943008005019630d419880d9006a00243a583951e5d036630080cb186a078c60580b5191a0cc43e58441268a25b441480d7877e1fe2065c0cb03c6302c35586010196078c60580b5191a12dc00487cb065a4d144b8887b04ee071c08784068197001401a80d70196302a06bd06f03063232065c005006a0014300807105e20024a61839518e20e4c08f82031b9902ce3af8005179e31c462c80710652080c02c82c4814307dc01a406f80de02fc06185fd019601842788c9f00220e6c2c680b30e424ebc186406f800a02fc0658c9f006a17f4050858d07ce1a7c03784e281975dbc1cd87190bfa163405f80c326ae15b42e38c9f1f3239749208b750f5e179c3a9838f07124612061c07926ad02fe9ab85fd0cfe0082051c67f073617f40308719014501be00481930b1a17f42f3839b00de06f485c918c816738ac1cd40a38bfa0054030409784aa0264186408f800a4992043d483297e26aa035c00502522bba015c3af09864174015825702460f6c06b869f12ca138c362945e80bb19fcab14047808e2dca025c67f009500e622a84d111ae235447d8865105219ec04583b9065a08ac01c87fa809312fc0fb40418d52074433a81a10d46071423680f92d221f8c02d403d8c2219bc31540378f922612018c61b1f31000e02e8041006e082cb91820b009201040028003006e00c401e82f7026100c60188ea48093001401b8ea50092017410580c3064600c202ec041006e017c0a74049806e009c0c24041806e017c1548005006e000c75286b70a461484036916b23e600c677e820f1cb1000e0028037012e00dc061831d006e010405e806b0e4a012402e8ea5011e000c31a83e322fe021c05180311f664fbc7ee40a3806e3a941b680b31fa2056c7d840879f86409c3f690248007023c01b8041017a01acb458725010e012402e8ea50006028c8c0803501962de40e980bf1cfa0db401840bf841e3f0c7f480bf1f49032eb4580ca8147012435b408fa1ce00dc020808e810f00dc8658041010e023e392817e810f025c01b405d85c6028c0614049806e01042fe84f6806f017400486b5010e00dc0e18f42806f017435a80090cd21cbc0478037195e0122047c3d51201021e0c6808701b20062043c2e71d490176357805d011e041c81b80871b4a0e2c0829022820f0174083811509d60cfc1c09024822b0414047410780ba)))) (q (q (ReplayFast.packedGroup 6 0x567c16a8252828b1aac1098049036a1f24b3e94e512da049448d83bd027713fc4da413382e205e2086c171005a17aa077d40102a9032625980ec8183030407780c881830ef40a980c1022d04262c6815b04aa063c287810c81bf03cc7cc85fd032a0f0c286861d031e037a064c0c921890006b7e8000807300e40004005800a0422021c005008502b600280ac825f00140be412b8806000203ac00500e9049e00289e0823f0eec000411d800a054208cc41d0001045e002968a8223001468741058772000207dc2210001022e045800081ef00140ce40f1800a0f7a077c0050e4903b6a4a800081d70014bc540e9aa460002073cdb10001037e00295d481af0014aa840d5aa8e0002067d4c30001033688e8000818b001487c40bda7f60002055c00522a9029e0938000814704ac00040a1800a02f204ec0e90001026e0978000812f03ac000408f8bea0002044c16b0001021e0448000810705840004081800a046203fc005023901a6138805080cf019c0348280806b000400282f1001a43f2005c005006a0e640054077838e0282038c0050076051202fc0050002006435a8dd90c022784281401580f21ac400a85d50ba20a140c8814701cd005603c82570d3e005430e81df00be072a00ac0790d6600cc35882570d8a1b3487684f5002a029c2ec80e680d705d400f4063818a018c04e4065938a09542c685fd012e4d5a005c001000a022c13981d11ab604ec74c4001800a002c0008065003219ec038806b094e12a42518ae5023e28a455b406b800a0004038806b006a271406f8191010101ae002800b00ee2adc000806500320104a9d8ac900d62c0203bc005001600040328019095201dc57c84371602238c6994077800a002c0008065003254b4a9d8ac911ea2c02032c00501060004038800b00ca01fc55b86a501ca002435987c90c0200cc1ca832d25f201dc4b5896d0f6621ac414880b2c9a147c24884a715f20f2405982668107001400584b9199e0412032c005006a0014072800b0c02078c05a8ac916020cb43e5934512da20a403280a10866035a032c0050016078c56480e50c0202d458087cb268a25c443d90e480bb19a4b3f822e80a302441178620805f115406a400b801600140178111096600bc00492f900a20c140e382810616048a028c02f12e6236c2598051092e09cc05184ca80a300141648065005f00141648009000201c402e8aab0d56021c02885290ed6211c55a802f155a03f439c80352f6a02d40f7877b02fd00be002802f0106017416480872aba14a455586ab108e2ad422f882d02be03dc08b80cd036e4fac5594087800a0b2402e8aab0d56021c55982e10926112409980352abe2ad43bd81870169021e00282c900ba2aac01782b3011d017600486b1000a0414043809b0156014424b84cb20ca235c46a8035105620a430084a7065a02d402e8ac710161f2ca4940ab800a000403893d111ae20ac30082ee81370014043802f000201c42298abf072607640284087800a00bc1b3800100e226ec15e81d908a61124028809b0566021a017c0050156125c1278105000201c43c184cf11a2234c43597b7019e414c43a828d005d033e00281050156125c26788d710562344829800100e21e0c5618785294252ec4088291158e00d43e184e9065902ae00282c900122aac55887850d6259fc2f7832d0801021e0028ad507262bb2041c00500020374038808309661e0c00282c9155601968378ab500ca11e4a398ab08107001400082c9023e021c041408f800a0b2455a843d011e419c9a24083800a000406e8071015612c43c180050156020c00082c9023e2acc14c8393156102ae00280dd0592000403884b30146260c555906f0155028e002843d08922b148378af68107037405184b3000a0b2400080710f062aac837806508c6020a051c00509620b2400080710f062acc55687bb043a0efc33680490069021e00284a709620b240008071010e03741b0878310161ecc35580a304a62ab415984530e724c0455a40a3800a0b24004839315625ecc0e3818c810f021c00282ad08c20e4c1648009000201c406787c301da028c07d96f911a6235c435882b2f6e065c1fa941300ba1cbc3f28b4681db0ab416a8461094e00241d78cc925160da489983650ffa1aca067c2ad03ca11841c980cf075e0bd4945802705260b4c0b98324819f00141648009000201c405196f911b221c4bdb819707ea1aca051c005156a2ac421e89e4810f001413982c9000201c412982b3034a51dc46888d320a621ac04397b7011e4d12043c00528ee235441488d710561ce422984a70002540c07d805d101603bca0887b324c2056410e405d8ebe4b942f7879a8017017400580010032028c002800109ae041433d807127b200d40678abf010e001401a883b06421092067c4550002508c39c821d11a2235c46a87b320a620ac41493891a621fe4019875f057e20343ca40a3800a000400c80a32a5a033205bc90f058d028e00280010032017433d807109ae0124043c0df01030244310405d800a002c00080190cf61154082951f12fa2aaca9693f513ca00d455a8ab101022ab4a11821d2c1623443d987bb024a21d4559956d2eca59340e3805d006502060028001003211544f286ab00e20e4c42c8051023e06fc66096251b66582c0e480f08017) (q (ReplayFast.packedGroup 6 0x23c02d803c803b00b40da804104f2010401681b5003a011c84887b301f1011e00e8041006a095c01681b5009e025c023404f803a0104014802d036a19d4027808f007a0144b3f405b805a06d433a825d041603c4b6d4051894e00b40da825d041603c40d080f90f66201c3568e4a809f0074020803504ae00b40da80478c7253f4a9d8c8310d232341c39053297631c201ecdcd1bb21ab46e5401d807a001c020801d005200b40da86750c2253f4023813110d2139448b804f06ad00f6020801d005200b40da86750c0e1a8c0d0861129fa21a44368917122200f42728061009f13fc353840a808f010401681b50d4618e4a7e80f910d21ecc8299765100a311c3af92f9013a0772020c041008e1ddc02480dd024200b40da84e50261012601a8257005a233a023c029093a125c24d849108de11b401a802d036a311c97c896712da305c46087b1189e00340cf4041805a06d4020846d25f225ac43580008083127424b849b08de11b4238801d005a06d400b8c830d4e1f2497c896712da30d446082ad0f620e4c6468c7108b6021201ac003005a06d433a81a10c7254745fc87c9030600cc60081c7006a53f4434886d20a621940a480e90a0a2f6a01ac003005a06d431c951d17f2060c60083af09460684351846d093a259c98d8be517b61ecc0cc40338f921a9c840805b123611b49b8401d805a06d49c380290c0200b40da8675006a0074047803300de01143e4953b0c72323464184d300220264936964d24820d543bc40338052158401940358052180401a85610d6100d600180870052180401a8bdb008245741cd8157228d01060148601186a023c04b825d0416010201ac02d036a00a4300873f006615b401a80490bce164c023404980521804022814d008f011401681b50f921a9c12e820b00221f543ec84810da60f6cb5e81c708420a0c26f81bf1906023c0ae4045800609741058c0b0256023c020cdcb034203c472540358e5e0e6c090877b0ebe1362019d67f005100b64e28029811608bc196825d0416068401480ad030a393a014c1050039001e12e8097013a001c059401d803a359a006c0b12765000e001800d2a5a004a006c003001a004e4e281b4801b003408a800301c600642c6815b00261aa407984bf2cfa1f244b6896f123622a40148b51005a2d7404d878522b100b608a801904aa04ec0c74029acfa25cc46d84bf0d524fac0a584d12c56033c5a7843316962ceca758b4c8007003408a80030032008e03280c2803b35643568d5a8007000c006c00d015e0124006801d0045007e196801e804708bc1968023003f007c7a140238046386c082803900a22f3a00fc32d1e5e1ab400f400d801a00a44e2800f877e003a014c0190092008e2fe8133003d003600e800d036a008c30086b1001200645908013162e1f2402283930a51008e0da8395001e030c00c400f865a00247978171028d003635584bf019e2c6c0048bb5001a1804196814b176602d40da93eb01fa0e540698bb10a523cbc3d983af08ba4a2c3a5400d819e00345dc8009001e012409f8134801f033c5da8bb9011e00240da967d0f924fac5ac80fd12e62ec429488db075e1174a3b8b970cda0bd4945902d24da03ba006c273019e2ed42fe80130b1a5d345cb88d12c561344ad78143004210f45d8877721222ecc1d782d5232204841b48821018a008c02489511991002e08280688007022c02e820b0052003401a80a1022e000c03683bd095205a4007872f005a0434b0086ad001500a66ad85bd00d5008625484a70125002e117800b02723cba00fc32d020a3c8a00ec01d04ba00cc014801f00f24d5c014401fa6ae163447385fd0012010400f802102e2145c90e80fb193e338c02380bc808304448c8811b218900a612e80a9008200a40598dd88083097405480290166013c00480cb0d4a017c031896b12e221ac43d82612ada065c0204063acfa4d140da87cb016a313a02fc49d019a21bc41582ee809f04140388dca805312fc0828251092e04dcb7c80c910ea414c14688d311ae005ca01956d269a4d14435884f1056027408c80a7014606043be87810f8a022408f80290ed101060e3812280671804029801d006606d4a9680c7003100ce12e803326ae26842b785790ac643141de80bb031602aa019c19f006601ec9ab403384ba5dbc01987fd100203cc02093d310720494a7281b48083163430082db00620104004867f009e43141ab80430bc6042c44783790706064c1b1832508ca437c64f8cbb0106338a027c60109e6171415b80e6808318042fd80ff0a1e178c27985c513b500ce12e811d26ad00760a28041077e129c020805f00121acc019880b009e032c04b801d1b9a32e4048890080bf013c2538041003a097400c822f00c6025c02f80718032022c11786ad1b9a356c075817680c7097406c827d063206fc02bc6ad1c990076082825d04e6015c00c808b0d6a3564019812703f2007406c810f1905015e12e800901961abc04b80331016015c09f88410129015e08281b5072a37fc080807101190106b3f80090cfe006402081b4809f040c02784332df2234443a80772ad9013e08184a70012031c3588191065a018c0d7804f1de6337402b8146820712c42a340fb8bfa0cb407d40558eee464409084f301e6424425383bd27a60154287918d0206) (ReplayFast.packedGroup 5 0x4e0068007000600045e7808f0cf62e349d289c5178a33f404584fd065a110c01f854d0ff1003622a84d10072234482993230025001600180070002082c006867b000a2e440df8b89011e029472580571cb10016001800508aa001c26b800d0cf6006c5fe84d1011e00e4468801720a64c8c0da401b800a001c26b84b30f7619ec083807d011620ec01781b4802f19fc3008425107602e47e24005800600345fc87bb0346038460080071816023c25482550cf6082c857936b01ba00145f7895d036a2714045816c801b001c105800d0952238c13690af275a06240b795c900fe0a041e085df004a06d43ec83ff08ca2bfc5ab8eec801b005c0068029001a4f640094017801a005c22a820b274a108a006c20b00022ef418c867b0039001e000820b2ede001c00d800d004608bc0148bbd0632007600e87bb036a03844954029845e082c0df845527b206d49d2846511263914356812f1ddd008e14f90bd036a19a49ec801d8002082c5de83190d4e1f2422787bb009a11b499e401b8006001c0008b8d00724f64303805303690036006801b274a030a00dc00d04160304003801b011608bc12b8d5b00e602fa006c0072ede082c14f81b500365af4542800d075e134cb5e90bd053e181c251802b09e655ec5be87fd0b9d006e0008d130dc5003614f82570946130cb5e84d3001a41742c6842b05ba1ddca184007800e019400bd3d90369001e0b1800304aa163403a8bef004603cc0ad81091796063c01880df06e10006a8e802d036a000431c80068003000400e802d036a097410584a3006a095c00b8029003604b40984029805a06d4000801721221ecc4fd8a82803700ec06b80430102006c2c7814101a2122c9a0861d091e43b40bd83171ea9005e04e80dd005a06d401a80170d4e00cca9d81c7189e4a842698125064e546c9d98c3e802f012400040078002001c06e809d0092311a003c003003a001c01d8bf9000201f401681b50cea09741058113150621b443289110456088c5b483ff038e1ecc95090910155001e0018bf904ae000400e8029005a06d433a825d04163e64862813d0ade044c6dd4001805a06d433a825d000202a40038017011e00f200bc001002e1274a8e802d036a097431c80f919061ecc25180591015000601681b5270e129c00e807d005a06d433a825d041606840208045012e023c000886d10ca24441158b690f661fb401e88071e5e03c43568e80808b000c01681b50c72302c6418257008d010601681b50c7200740148577008a095c0208c83008f1a9c019953b038e323495084d3070e0494193951b18e1010600e80290af200b40da8675012e))) (q (ReplayFast.packedGroup 4 0x4e001800d022a004c2598785170e03b424b8bf301fa059c5fa40138966000c08a801328ee549c0a1849707262e0a009c003022a234446b88d520a620ac4149323036a004c0728601016a0cb45c5843d0fea1ecc2fe811f17221d7c3b580211015004e4689053264606d4409868911aa20a4469886b01da125c1318167138a000c05a832d180a10f4a81400d801a12cc408896f115220ac000800309665524267849700260064595904d1629004e00184b3099e125c23884d1087a10ccad79477022a050c5c18b8917160acc15682f5170e009c1b9968f05820494192872f0f32041404780551721003625994d311a1002e000829f013d001e35880070cd2007a003c001001204cc00c40058f9206d2000c0050946000400588e3000e012c3ec80f50369001e000800709ae002c00284a311c600346f281b11096019c35880db0fb21804008808b09de00da006c001001605940cf400b8006000412a80050946001c006801717de002c0da953b00263002005c9c50006003400380050002302c251800a802f000c605808f0d4219ec06a878517ca005c0da89c501160cb404887990dfa00fa00bc003097a52eca9d896712d6300405b8bda802703dc52f400180060014000800d171a004c0da86a72a762f1426184d3064e42e482e8a2f1769) (q (ReplayFast.packedGroup 2 0x3e6400587ab1c561f5436581ba801b095c001c003001a003c00981150bfa18043e587c9036a02d46008b8b096603b460240138002053c007c00d000b001c0298004801b003400986010002000c0078b3280270004001800d01ca2cca006c003000200343bd8013003217f42c6839b000e13fc09481b31671) (ReplayFast.packedGroup 1 0x50006078c00040058006000400280152cfe0024000c00500020062002c5fd000e00140084007800600342fe800701e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37742 : (runProg 6 (evenMask 217) (s37742,get4 s37742 0) p37742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h42 h56 h60 h63 h64 h80 h88 h96 h103 h106 h112 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u112 (R u109 Z2358 109) 112) 126)
  have u111 := (R u112 (R u109 (R u103 Z2410 103) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s37742 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u126 Z3199 126),Z7746,(R u1 Z3 1)⟩,⟨Z560,(R Z4211 u96 96),Z560,Z560⟩,⟨Z1368,(R Z5247 u96 96),Z1368,Z1368⟩,⟨(R u112 (R u103 Z2061 103) 112),Z7012,(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩⟩,⟨⟨Z147,Z3491,Z147,Z147⟩,⟨(R (R Z772 u80 80) u111 111),(R Z4529 u96 96),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u93 Z1487 93),(R Z5598 u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u112 Z2275 112),Z7266,(R u112 Z2275 112),(R u112 Z2275 112)⟩⟩,⟨⟨Z282,Z3671,Z282,Z282⟩,⟨Z1017,(R Z4838 u96 96),Z1017,Z1017⟩,⟨(R Z1786 u39 39),Z6378,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2557 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3979,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u88 Z1182 88),Z5023,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1868,(R Z6838 u64 64),Z1868,Z1868⟩,⟨(R u63 (R u56 Z2792 56) 63),Z7534,(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3321,Z7779,(R u65 Z31 65)⟩,⟨(R Z586 u16 16),Z4275,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1396,Z5330,Z1396,Z1396⟩,⟨(R u42 Z2150 42),(R (R Z7076 u16 16) u80 80),(R u42 Z2150 42),(R u42 Z2150 42)⟩⟩,⟨⟨Z174,Z3531,Z174,Z174⟩,⟨Z901,Z4739,Z901,Z901⟩,⟨(R u93 Z1532 93),Z5974,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 (R u42 Z2334 42) 45),(R (R Z7304 u16 16) u80 80),(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩⟩,⟨⟨Z298,Z3733,Z298,Z298⟩,⟨(R u88 Z1034 88),(R Z4910 u96 96),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1820,Z6578,Z1820,Z1820⟩,⟨(R u113 Z2612 113),(R (R Z7461 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u42 Z472 42),Z4054,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R (R (R u88 Z1251 88) u96 96) u120 120),Z5082,(R (R (R u88 Z1251 88) u96 96) u120 120),(R (R (R u88 Z1251 88) u96 96) u120 120)⟩,⟨Z1937,Z6863,Z1937,Z1937⟩,⟨(R u49 Z2908 49),Z7580,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3382,(R Z7842 u64 64),(R u65 Z65 65)⟩,⟨(R Z612 u80 80),Z4375,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u60 Z1422 60),Z5421,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2209,(R (R Z7188 u16 16) u80 80),Z2209,Z2209⟩⟩,⟨⟨Z191,Z3575,Z191,Z191⟩,⟨Z936,Z4769,Z936,Z936⟩,⟨(R u93 Z1590 93),Z6146,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z331,Z3826,Z331,Z331⟩,⟨Z1112,Z4940,Z1112,Z1112⟩,⟨Z1836,Z6754,Z1836,Z1836⟩,⟨Z2670,(R (R Z7477 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨(R Z509 u106 106),Z4097,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1316,Z5118,Z1316,Z1316⟩,⟨Z1963,(R (R Z6932 u16 16) u80 80),Z1963,Z1963⟩,⟨(R (R Z2996 u106 106) u124 124),Z7703,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3432,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z693 u16 16),(R Z4470 u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1453,Z5475,Z1453,Z1453⟩,⟨(R Z2237 u111 111),Z7208,(R Z2237 u111 111),(R Z2237 u111 111)⟩⟩,⟨⟨Z255,Z3633,Z255,Z255⟩,⟨Z988,Z4800,Z988,Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6314 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z7418 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z360,Z3866,Z360,Z360⟩,⟨(R u88 Z1137 88),Z4970,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1852,(R (R Z6789 u16 16) u80 80),Z1852,Z1852⟩,⟨(R u56 Z2737 56),Z7498,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z541,Z4151,Z541,Z541⟩,⟨Z1345,Z5202,Z1345,Z1345⟩,⟨(R u103 Z2019 103),Z6950,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u60 Z3055 60),Z7724,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u126 (R (R Z3208 u110 110) u125 125) 126),(R Z7753 u64 64),(R u65 Z19 65)⟩,⟨Z564,Z4216,Z564,Z564⟩,⟨Z1380,(R Z5258 u96 96),Z1380,Z1380⟩,⟨Z2069,(R Z7026 u64 64),Z2069,Z2069⟩⟩,⟨⟨Z158,Z3501,Z158,Z158⟩,⟨(R u49 (R u1 Z840 1) 49),Z4554,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1493 93),Z5619,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2297 45),(R Z7277 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z286,Z3690,Z286,Z286⟩,⟨(R u88 Z1022 88),(R Z4849 u96 96),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z1791 u39 39),Z6422,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2578 49),(R (R Z7449 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z429,Z3995,Z429,Z429⟩,⟨Z1190,Z5060,Z1190,Z1190⟩,⟨(R u45 Z1879 45),Z6842,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u103 Z2832 103),(R Z7538 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3333,(R Z7796 u64 64),(R u1 Z37 1)⟩,⟨(R Z590 u16 16),Z4289,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1408,Z5346,Z1408,Z1408⟩,⟨(R u42 Z2157 42),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u42 Z2157 42),(R u42 Z2157 42)⟩⟩,⟨⟨Z178,Z3540,Z178,Z178⟩,⟨Z907,Z4745,Z907,Z907⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6006,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u45 Z2395 45),Z7309,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z303,Z3756,Z303,Z303⟩,⟨(R u29 Z1044 29),Z4921,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1824,Z6642,Z1824,Z1824⟩,⟨(R u113 Z2616 113),(R (R Z7465 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u42 Z478 42),Z4062,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u29 Z1255 29),(R Z5091 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1945,(R Z6873 u64 64),Z1945,Z1945⟩,⟨(R u113 Z2928 113),(R Z7596 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3392,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z616 u80 80),Z4383,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u60 Z1426 60),Z5433,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2215,(R (R Z7193 u16 16) u80 80),Z2215,Z2215⟩⟩,⟨⟨(R u1 Z195 1),Z3594,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z959,(R Z4773 u96 96),Z959,Z959⟩,⟨(R (R Z1627 u16 16) u24 24),Z6190,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2510 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3830,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1117 u24 24),Z4946,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1840,(R (R Z6764 u16 16) u80 80),Z1840,Z1840⟩,⟨(R Z2678 u124 124),(R (R Z7483 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z513,Z4126,Z513,Z513⟩,⟨Z1323,Z5129,Z1323,Z1323⟩,⟨(R Z1972 u110 110),(R (R Z6937 u16 16) u80 80),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7707,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3451,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z714,Z4475,Z714,Z714⟩,⟨(R (R Z1464 u96 96) u124 124),Z5515,(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨Z2242,Z7240,Z2242,Z2242⟩⟩,⟨⟨Z261,Z3642,Z261,Z261⟩,⟨Z993,Z4804,Z993,Z993⟩,⟨Z1724,(R (R Z6330 u16 16) u80 80),Z1724,Z1724⟩,⟨(R u49 Z2529 49),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3881,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1160,Z4981,Z1160,Z1160⟩,⟨Z1856,Z6793,Z1856,Z1856⟩,⟨(R u56 Z2747 56),Z7515,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z545,Z4165,Z545,Z545⟩,⟨Z1349,Z5213,Z1349,Z1349⟩,⟨(R (R u103 Z2027 103) u111 111),Z6955,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u60 Z3062 60),(R Z7731 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7765 u64 64),(R u65 Z23 65)⟩,⟨Z569,Z4230,Z569,Z569⟩,⟨Z1388,Z5271,Z1388,Z1388⟩,⟨(R u45 (R u42 Z2084 42) 45),(R (R Z7053 u16 16) u80 80),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩⟩,⟨⟨Z162,Z3508,Z162,Z162⟩,⟨(R u113 (R u65 Z866 65) 113),Z4598,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1500,Z5663,Z1500,Z1500⟩,⟨(R u45 Z2303 45),(R (R Z7296 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z290,Z3710,Z290,Z290⟩,⟨(R u88 Z1026 88),Z4862,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1799,Z6506,Z1799,Z1799⟩,⟨(R u49 Z2588 49),(R (R Z7453 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4006 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1200,Z5064,Z1200,Z1200⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6849,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u56 Z2846 56),Z7549,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3341,Z7806,(R u1 Z41 1)⟩,⟨Z595,Z4331,Z595,Z595⟩,⟨Z1412,Z5357,Z1412,Z1412⟩,⟨(R u42 Z2161 42),Z7088,(R u42 Z2161 42),(R u42 Z2161 42)⟩⟩,⟨⟨Z183,Z3559,Z183,Z183⟩,⟨Z924,Z4754,Z924,Z924⟩,⟨(R u29 Z1556 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),Z7316,(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112)⟩⟩,⟨⟨Z314,Z3769,Z314,Z314⟩,⟨(R u93 Z1076 93),Z4925,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1828,Z6690,Z1828,Z1828⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7469 u16 16) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z491,Z4074,Z491,Z491⟩,⟨(R u93 Z1286 93),Z5102,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1949,(R (R Z6886 u16 16) u80 80),Z1949,Z1949⟩,⟨(R Z2942 u125 125),(R Z7611 u64 64),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨Z88,Z3397,Z88,Z88⟩,⟨(R u45 (R u29 Z634 29) 45),Z4422,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1430,Z5444,Z1430,Z1430⟩,⟨Z2223,(R (R Z7197 u16 16) u80 80),Z2223,Z2223⟩⟩,⟨⟨(R u65 Z226 65),Z3614,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z970,Z4784,Z970,Z970⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z6234 u16 16) u80 80),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2514 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z343,Z3854,Z343,Z343⟩,⟨(R u88 Z1122 88),(R Z4955 u96 96),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1844,(R (R Z6780 u16 16) u80 80),Z1844,Z1844⟩,⟨(R Z2705 u61 61),(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z519,Z4134,Z519,Z519⟩,⟨Z1330,(R Z5142 u96 96),Z1330,Z1330⟩,⟨(R u103 Z2004 103),(R (R Z6941 u16 16) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z3041,(R Z7711 u64 64),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3456,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z722 u110 110),Z4490,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u29 Z1470 29),(R Z5533 u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 Z2250 60),Z7248,(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨Z266,Z3649,Z266,Z266⟩,⟨Z1003,Z4816,Z1003,Z1003⟩,⟨Z1750,(R (R Z6341 u16 16) u80 80),Z1750,Z1750⟩,⟨(R u113 Z2549 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3885,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1169 u24 24),Z4992,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1860,Z6807,Z1860,Z1860⟩,⟨(R u126 Z2769 126),Z7520,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z550,Z4191,Z550,Z550⟩,⟨Z1355,Z5225,Z1355,Z1355⟩,⟨(R u56 Z2042 56),Z6961,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u60 Z3072 60),Z7738,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3317,Z7770,(R u65 Z27 65)⟩,⟨Z579,Z4266,Z579,Z579⟩,⟨Z1392,Z5317,Z1392,Z1392⟩,⟨(R u109 Z2122 109),(R (R Z7071 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩,⟨⟨Z166,Z3524,Z166,Z166⟩,⟨Z883,Z4735,Z883,Z883⟩,⟨(R u29 Z1505 29),(R Z5711 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2322 109),(R (R Z7300 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z294,Z3718,Z294,Z294⟩,⟨Z1030,Z4906,Z1030,Z1030⟩,⟨(R u103 Z1810 103),Z6542,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2602 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u42 Z463 42),Z4015,(R u42 Z463 42),(R u42 Z463 42)⟩,⟨(R u88 Z1239 88),Z5075,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z1927,Z6856,Z1927,Z1927⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z7555,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3357,Z7824,(R u1 Z45 1)⟩,⟨Z605,Z4346,Z605,Z605⟩,⟨(R u60 Z1417 60),Z5373,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2193,(R Z7157 u64 64),Z2193,Z2193⟩⟩,⟨⟨Z187,Z3566,Z187,Z187⟩,⟨Z931,Z4758,Z931,Z931⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6078,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2490 49),(R Z7376 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z326 u39 39),Z3803,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1091,Z4931,Z1091,Z1091⟩,⟨Z1832,Z6724,Z1832,Z1832⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z502,(R Z4079 u96 96),Z502,Z502⟩,⟨Z1304,Z5106,Z1304,Z1304⟩,⟨Z1956,Z6907,Z1956,Z1956⟩,⟨(R u60 Z2961 60),Z7695,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3422,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4431,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1434,(R Z5455 u96 96),Z1434,Z1434⟩,⟨Z2230,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2230,Z2230⟩⟩,⟨⟨(R u65 Z239 65),Z3618,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z983,Z4789,Z983,Z983⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6298 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z347,Z3861,Z347,Z347⟩,⟨(R u88 Z1132 88),Z4966,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1848,(R (R Z6785 u16 16) u80 80),Z1848,Z1848⟩,⟨(R u113 Z2720 113),Z7492,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z533,Z4143,Z533,Z533⟩,⟨Z1337,Z5195,Z1337,Z1337⟩,⟨(R u103 Z2010 103),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7718,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3464,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z748 u16 16),(R Z4515 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5553,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u42 Z2257 42),Z7257,(R u42 Z2257 42),(R u42 Z2257 42)⟩⟩,⟨⟨Z275,Z3654,Z275,Z275⟩,⟨(R Z1011 u24 24),(R Z4827 u96 96),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1761,Z6358,Z1761,Z1761⟩,⟨(R u113 Z2553 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u88 Z395 88),Z3974,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u88 Z1178 88),(R Z5003 u96 96),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1864,(R Z6817 u64 64),Z1864,Z1864⟩,⟨(R Z2783 u120 120),Z7525,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z556,Z4199,Z556,Z556⟩,⟨Z1359,(R Z5236 u96 96),Z1359,Z1359⟩,⟨(R (R Z2052 u39 39) u48 48),Z6987,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7742,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u126 Z3202 126),Z7748,(R u1 Z4 1)⟩,⟨Z561,Z4213,Z561,Z561⟩,⟨Z1369,Z5248,Z1369,Z1369⟩,⟨(R u103 Z2063 103),Z7013,(R u103 Z2063 103),(R u103 Z2063 103)⟩⟩,⟨⟨Z148,Z3495,Z148,Z148⟩,⟨(R (R Z773 u80 80) u111 111),(R Z4530 u96 96),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u93 Z1489 93),(R Z5599 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2277,Z7269,Z2277,Z2277⟩⟩,⟨⟨Z283,Z3672,Z283,Z283⟩,⟨Z1019,Z4839,Z1019,Z1019⟩,⟨(R Z1787 u39 39),Z6386,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2558 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3982,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u88 Z1183 88),Z5057,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1869,Z6839,Z1869,Z1869⟩,⟨(R u56 Z2794 56),Z7535,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3323,(R Z7781 u64 64),(R u65 Z34 65)⟩,⟨(R Z587 u16 16),Z4276,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1402,Z5340,Z1402,Z1402⟩,⟨(R u42 Z2151 42),(R (R Z7077 u16 16) u80 80),(R u42 Z2151 42),(R u42 Z2151 42)⟩⟩,⟨⟨Z175,Z3534,Z175,Z175⟩,⟨Z904,(R Z4740 u96 96),Z904,Z904⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5978,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 (R u42 Z2336 42) 45),(R (R Z7305 u16 16) u80 80),(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩⟩,⟨⟨Z299,Z3735,Z299,Z299⟩,⟨Z1035,Z4911,Z1035,Z1035⟩,⟨Z1821,Z6606,Z1821,Z1821⟩,⟨(R u113 Z2613 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u42 Z475 42),Z4055,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R (R (R u88 Z1252 88) u96 96) u120 120),Z5088,(R (R (R u88 Z1252 88) u96 96) u120 120),(R (R (R u88 Z1252 88) u96 96) u120 120)⟩,⟨Z1939,Z6866,Z1939,Z1939⟩,⟨(R Z2916 u61 61),Z7582,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3384,Z7849,(R u65 Z66 65)⟩,⟨(R Z613 u80 80),(R Z4378 u96 96),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u60 Z1423 60),Z5422,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2210,(R (R Z7189 u16 16) u80 80),Z2210,Z2210⟩⟩,⟨⟨Z192,Z3581,Z192,Z192⟩,⟨Z941,Z4770,Z941,Z941⟩,⟨(R u93 Z1591 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2507 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3827,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1113,(R Z4941 u96 96),Z1113,Z1113⟩,⟨Z1837,Z6755,Z1837,Z1837⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z510 u106 106),Z4099,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1318,Z5121,Z1318,Z1318⟩,⟨Z1966,(R (R Z6933 u16 16) u80 80),Z1966,Z1966⟩,⟨Z2999,(R Z7704 u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3433,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z694 u16 16),(R Z4471 u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1461 u96 96) u124 124),(R Z5510 u96 96),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R Z2238 u111 111),Z7209,(R Z2238 u111 111),(R Z2238 u111 111)⟩⟩,⟨⟨Z257,Z3635,Z257,Z257⟩,⟨Z989,Z4801,Z989,Z989⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6318 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),(R (R Z7419 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z366,Z3868,Z366,Z366⟩,⟨Z1140,Z4973,Z1140,Z1140⟩,⟨Z1853,(R (R Z6790 u16 16) u80 80),Z1853,Z1853⟩,⟨(R u56 Z2738 56),Z7499,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z542,Z4152,Z542,Z542⟩,⟨Z1346,Z5209,Z1346,Z1346⟩,⟨(R u103 Z2022 103),Z6952,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u60 Z3056 60),(R Z7726 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u126 (R (R Z3209 u110 110) u125 125) 126),Z7756,(R u65 Z20 65)⟩,⟨Z565,Z4218,Z565,Z565⟩,⟨Z1382,(R Z5259 u96 96),Z1382,Z1382⟩,⟨(R u112 Z2071 112),Z7028,(R u112 Z2071 112),(R u112 Z2071 112)⟩⟩,⟨⟨Z159,Z3503,Z159,Z159⟩,⟨(R u49 (R u1 Z846 1) 49),Z4555,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1494 93),(R Z5653 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2298 45),Z7280,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z287,Z3691,Z287,Z287⟩,⟨Z1023,(R Z4850 u96 96),Z1023,Z1023⟩,⟨(R u103 Z1796 103),Z6426,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2579 49),(R (R Z7450 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3998,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1192,Z5061,Z1192,Z1192⟩,⟨(R u45 Z1880 45),Z6845,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2835 u120 120) u127 127),Z7546,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3335,Z7797,(R u1 Z38 1)⟩,⟨(R Z591 u16 16),Z4314,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1409,(R Z5352 u96 96),Z1409,Z1409⟩,⟨(R u42 Z2158 42),Z7082,(R u42 Z2158 42),(R u42 Z2158 42)⟩⟩,⟨⟨Z179,Z3542,Z179,Z179⟩,⟨Z908,Z4751,Z908,Z908⟩,⟨Z1553,Z6018,Z1553,Z1553⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7311,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z305,Z3763,Z305,Z305⟩,⟨(R u29 Z1050 29),Z4922,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1825,Z6658,Z1825,Z1825⟩,⟨(R u113 Z2617 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z480,Z4066,Z480,Z480⟩,⟨(R u29 Z1260 29),Z5092,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1946,(R Z6880 u64 64),Z1946,Z1946⟩,⟨(R u113 Z2933 113),Z7597,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3393,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z617 u80 80),Z4386,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1427,Z5434,Z1427,Z1427⟩,⟨Z2217,(R (R Z7194 u16 16) u80 80),Z2217,Z2217⟩⟩,⟨⟨(R u1 Z200 1),Z3595,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z960,Z4774,Z960,Z960⟩,⟨(R (R Z1628 u24 24) u64 64),Z6206,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2511 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z340,Z3831,Z340,Z340⟩,⟨(R Z1118 u24 24),Z4952,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1841,Z6766,Z1841,Z1841⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z7484 u16 16) u80 80),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z516,Z4127,Z516,Z516⟩,⟨Z1327,Z5132,Z1327,Z1327⟩,⟨(R Z1974 u110 110),(R (R Z6938 u16 16) u80 80),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7708,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3452,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z719 u80 80) u110 110),Z4478,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R (R Z1465 u96 96) u124 124),(R Z5521 u96 96),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨(R u42 Z2244 42),Z7242,(R u42 Z2244 42),(R u42 Z2244 42)⟩⟩,⟨⟨Z262,Z3644,Z262,Z262⟩,⟨Z997,Z4807,Z997,Z997⟩,⟨(R u42 Z1729 42),(R (R Z6333 u16 16) u80 80),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u49 Z2530 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3882,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1161,Z4982,Z1161,Z1161⟩,⟨Z1857,Z6795,Z1857,Z1857⟩,⟨(R u56 Z2750 56),Z7516,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z546,Z4166,Z546,Z546⟩,⟨Z1352,Z5216,Z1352,Z1352⟩,⟨(R (R u103 Z2028 103) u111 111),Z6956,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u60 Z3066 60),Z7733,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7767 u64 64),(R u65 Z24 65)⟩,⟨Z573,Z4231,Z573,Z573⟩,⟨Z1389,Z5279,Z1389,Z1389⟩,⟨(R u45 (R u42 Z2089 42) 45),(R Z7067 u64 64),(R u45 (R u42 Z2089 42) 45),(R u45 (R u42 Z2089 42) 45)⟩⟩,⟨⟨Z163,Z3510,Z163,Z163⟩,⟨(R u113 (R u65 Z872 65) 113),Z4599,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1501 29),Z5666,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2305 45),(R (R Z7297 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z291,Z3713,Z291,Z291⟩,⟨(R u88 Z1027 88),Z4870,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1800,Z6510,Z1800,Z1800⟩,⟨(R u49 Z2589 49),(R (R Z7454 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4007 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u88 Z1228 88),Z5067,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6850,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u56 Z2852 56),Z7550,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3351,Z7818,(R u1 Z42 1)⟩,⟨Z599,Z4333,Z599,Z599⟩,⟨Z1413,(R Z5363 u96 96),Z1413,Z1413⟩,⟨(R u42 Z2162 42),Z7089,(R u42 Z2162 42),(R u42 Z2162 42)⟩⟩,⟨⟨Z184,Z3560,Z184,Z184⟩,⟨Z926,Z4755,Z926,Z926⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6046,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),Z7318,(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112)⟩⟩,⟨⟨Z317,Z3771,Z317,Z317⟩,⟨(R u93 Z1077 93),(R Z4926 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1829,Z6694,Z1829,Z1829⟩,⟨(R u56 Z2635 56),(R (R Z7470 u16 16) u80 80),(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨Z496,Z4075,Z496,Z496⟩,⟨(R u93 Z1287 93),Z5103,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1950,(R (R Z6902 u16 16) u80 80),Z1950,Z1950⟩,⟨Z2946,(R Z7622 u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3399,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u45 (R u29 Z637 29) 45),(R Z4425 u96 96),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u60 Z1431 60),Z5445,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2224,(R (R Z7198 u16 16) u80 80),Z2224,Z2224⟩⟩,⟨⟨(R u65 Z227 65),Z3615,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z971,Z4786,Z971,Z971⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6238,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2515 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3858,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u88 Z1124 88),Z4956,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1845,(R (R Z6782 u16 16) u80 80),Z1845,Z1845⟩,⟨(R u113 Z2708 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z522,Z4135,Z522,Z522⟩,⟨Z1333,Z5148,Z1333,Z1333⟩,⟨(R u103 Z2006 103),(R (R Z6942 u16 16) u80 80),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z3045,Z7712,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3458,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z724,Z4491,Z724,Z724⟩,⟨(R u29 Z1473 29),(R Z5536 u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2251,Z7249,Z2251,Z2251⟩⟩,⟨⟨Z267,Z3651,Z267,Z267⟩,⟨Z1004,Z4817,Z1004,Z1004⟩,⟨Z1751,(R (R Z6342 u16 16) u80 80),Z1751,Z1751⟩,⟨(R u113 Z2550 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u88 Z389 88),Z3886,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R Z1170 u24 24),Z4993,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1861,Z6809,Z1861,Z1861⟩,⟨(R u126 Z2777 126),(R Z7521 u64 64),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z551,Z4194,Z551,Z551⟩,⟨Z1356,Z5226,Z1356,Z1356⟩,⟨Z2043,Z6963,Z2043,Z2043⟩,⟨(R (R u60 Z3073 60) u64 64),Z7739,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3318,Z7773,(R u65 Z28 65)⟩,⟨Z580,(R Z4270 u96 96),Z580,Z580⟩,⟨Z1393,Z5318,Z1393,Z1393⟩,⟨(R u109 Z2128 109),(R (R Z7073 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩⟩,⟨⟨Z167,Z3527,Z167,Z167⟩,⟨Z894,Z4736,Z894,Z894⟩,⟨(R u29 Z1506 29),(R Z5719 u96 96),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2324 109),(R (R Z7301 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z295,Z3719,Z295,Z295⟩,⟨Z1031,Z4907,Z1031,Z1031⟩,⟨Z1815,Z6546,Z1815,Z1815⟩,⟨(R u113 Z2603 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z465,Z4025,Z465,Z465⟩,⟨(R (R u88 Z1248 88) u96 96),(R Z5077 u96 96),(R (R u88 Z1248 88) u96 96),(R (R u88 Z1248 88) u96 96)⟩,⟨Z1928,Z6857,Z1928,Z1928⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z7559,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3359,(R Z7831 u64 64),(R u65 Z62 65)⟩,⟨Z606,Z4347,Z606,Z606⟩,⟨Z1419,Z5376,Z1419,Z1419⟩,⟨Z2197,Z7167,Z2197,Z2197⟩⟩,⟨⟨Z188,Z3570,Z188,Z188⟩,⟨Z932,Z4759,Z932,Z932⟩,⟨(R u29 Z1567 29),(R (R Z6110 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2494 49),(R Z7382 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z328,Z3806,Z328,Z328⟩,⟨Z1095,Z4937,Z1095,Z1095⟩,⟨Z1833,(R (R Z6733 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u56 Z2647 56),(R (R Z7474 u16 16) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z506,Z4083,Z506,Z506⟩,⟨Z1307,Z5109,Z1307,Z1307⟩,⟨Z1957,Z6910,Z1957,Z1957⟩,⟨(R u60 (R u42 Z2962 42) 60),(R Z7696 u64 64),(R u60 (R u42 Z2962 42) 60),(R u60 (R u42 Z2962 42) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3424,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4434,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1441,(R Z5458 u96 96),Z1441,Z1441⟩,⟨Z2231,Z7202,Z2231,Z2231⟩⟩,⟨⟨Z244,Z3619,Z244,Z244⟩,⟨Z984,Z4790,Z984,Z984⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6305 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z353,Z3862,Z353,Z353⟩,⟨(R u88 Z1133 88),Z4967,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1849,(R (R Z6786 u16 16) u80 80),Z1849,Z1849⟩,⟨(R u113 Z2726 113),Z7494,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z536,(R Z4146 u96 96),Z536,Z536⟩,⟨Z1341,(R Z5197 u96 96),Z1341,Z1341⟩,⟨(R u103 Z2013 103),Z6946,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z3049 u124 124),Z7719,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨Z139,Z3465,Z139,Z139⟩,⟨Z750,(R Z4516 u96 96),Z750,Z750⟩,⟨(R u93 Z1484 93),(R Z5587 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 (R u42 Z2258 42) 60),Z7259,(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩⟩,⟨⟨Z276,Z3656,Z276,Z276⟩,⟨(R Z1014 u24 24),Z4828,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1762 u106 106),Z6362,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2554 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u88 Z398 88),Z3975,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u88 Z1179 88),(R Z5006 u96 96),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1865,Z6831,Z1865,Z1865⟩,⟨Z2787,(R Z7530 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z557,Z4202,Z557,Z557⟩,⟨Z1360,Z5237,Z1360,Z1360⟩,⟨(R u103 Z2057 103),Z6990,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7743,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u126 (R (R Z3205 u110 110) u125 125) 126),Z7751,(R u1 Z12 1)⟩,⟨Z562,Z4214,Z562,Z562⟩,⟨Z1374,Z5249,Z1374,Z1374⟩,⟨(R u112 (R u103 Z2065 103) 112),Z7017,(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩⟩,⟨⟨Z152,Z3498,Z152,Z152⟩,⟨(R (R Z774 u80 80) u111 111),(R Z4531 u96 96),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u93 Z1490 93),(R Z5602 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u112 Z2286 112),(R Z7271 u64 64),(R u112 Z2286 112),(R u112 Z2286 112)⟩⟩,⟨⟨Z284,Z3675,Z284,Z284⟩,⟨(R u88 Z1020 88),Z4840,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R Z1788 u39 39),Z6406,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2575,(R (R Z7447 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z421 1),Z3983,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u88 Z1184 88),Z5058,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1870,Z6840,Z1870,Z1870⟩,⟨(R u63 (R u56 Z2796 56) 63),Z7536,(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩⟩,⟨⟨⟨Z35,Z3325,(R Z7786 u64 64),Z35⟩,⟨(R Z588 u16 16),Z4278,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1406,(R Z5341 u96 96),Z1406,Z1406⟩,⟨(R u42 Z2152 42),(R (R Z7078 u16 16) u80 80),(R u42 Z2152 42),(R u42 Z2152 42)⟩⟩,⟨⟨Z176,Z3536,Z176,Z176⟩,⟨Z905,Z4741,Z905,Z905⟩,⟨(R u93 Z1534 93),Z5986,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2338 45),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z300,Z3737,Z300,Z300⟩,⟨Z1039,Z4912,Z1039,Z1039⟩,⟨Z1822,Z6630,Z1822,Z1822⟩,⟨(R u113 Z2614 113),(R (R Z7463 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z476,Z4058,Z476,Z476⟩,⟨(R (R (R u88 Z1253 88) u96 96) u120 120),Z5089,(R (R (R u88 Z1253 88) u96 96) u120 120),(R (R (R u88 Z1253 88) u96 96) u120 120)⟩,⟨Z1940,(R Z6868 u64 64),Z1940,Z1940⟩,⟨(R u113 Z2921 113),(R Z7587 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3385,(R Z7852 u64 64),(R u65 Z67 65)⟩,⟨(R Z614 u80 80),(R Z4379 u96 96),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1424,Z5425,Z1424,Z1424⟩,⟨Z2211,(R (R Z7191 u16 16) u80 80),Z2211,Z2211⟩⟩,⟨⟨Z193,Z3589,Z193,Z193⟩,⟨Z957,Z4771,Z957,Z957⟩,⟨(R u93 Z1593 93),Z6178,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2508 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z334,Z3828,Z334,Z334⟩,⟨Z1114,Z4942,Z1114,Z1114⟩,⟨Z1838,Z6756,Z1838,Z1838⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7479 u16 16) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R Z511 u106 106),Z4122,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1321,(R Z5127 u96 96),Z1321,Z1321⟩,⟨Z1969,(R (R Z6935 u16 16) u80 80),Z1969,Z1969⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7705,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3434,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z695 u16 16),Z4473,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1462 u96 96) u124 124),Z5511,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R Z2240 u111 111),Z7220,(R Z2240 u111 111),(R Z2240 u111 111)⟩⟩,⟨⟨Z258,Z3639,Z258,Z258⟩,⟨Z991,(R Z4802 u96 96),Z991,Z991⟩,⟨Z1712,(R (R Z6322 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u49 Z2526 49),(R (R Z7420 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3875,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1146,Z4979,Z1146,Z1146⟩,⟨Z1854,(R (R Z6791 u16 16) u80 80),Z1854,Z1854⟩,⟨Z2744,Z7512,Z2744,Z2744⟩⟩,⟨⟨Z543,Z4154,Z543,Z543⟩,⟨Z1347,(R Z5211 u96 96),Z1347,Z1347⟩,⟨(R (R u103 Z2024 103) u111 111),Z6953,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u60 Z3060 60),Z7728,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3228 63),Z7757,(R u65 Z21 65)⟩,⟨Z567,Z4219,Z567,Z567⟩,⟨Z1383,(R Z5262 u96 96),Z1383,Z1383⟩,⟨(R u112 Z2074 112),(R Z7036 u64 64),(R u112 Z2074 112),(R u112 Z2074 112)⟩⟩,⟨⟨Z160,Z3505,Z160,Z160⟩,⟨(R u49 (R u1 Z849 1) 49),Z4567,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1496 93),(R Z5654 u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2299 45),(R (R Z7293 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z288,Z3707,Z288,Z288⟩,⟨Z1024,(R Z4853 u96 96),Z1024,Z1024⟩,⟨(R u103 Z1797 103),Z6434,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2586 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4002,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1193,(R Z5062 u96 96),Z1193,Z1193⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6847 u64 64),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u56 Z2841 56),Z7547,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3337,Z7801,(R u1 Z39 1)⟩,⟨Z593,Z4318,Z593,Z593⟩,⟨Z1410,Z5353,Z1410,Z1410⟩,⟨(R u42 Z2159 42),Z7084,(R u42 Z2159 42),(R u42 Z2159 42)⟩⟩,⟨⟨Z181,Z3553,Z181,Z181⟩,⟨Z920,Z4752,Z920,Z920⟩,⟨(R u29 Z1554 29),Z6022,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u112 Z2478 112),Z7313,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z306,Z3765,Z306,Z306⟩,⟨Z1065,Z4923,Z1065,Z1065⟩,⟨Z1826,Z6666,Z1826,Z1826⟩,⟨Z2626,(R (R (R Z7467 u16 16) u64 64) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z486,Z4067,Z486,Z486⟩,⟨Z1278,Z5093,Z1278,Z1278⟩,⟨Z1947,(R Z6882 u64 64),Z1947,Z1947⟩,⟨(R u113 Z2934 113),(R Z7604 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3394,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z618,Z4387,Z618,Z618⟩,⟨(R u60 Z1428 60),Z5437,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2218,(R (R Z7195 u16 16) u80 80),Z2218,Z2218⟩⟩,⟨⟨(R u1 Z206 1),Z3596,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z962,Z4775,Z962,Z962⟩,⟨(R (R Z1629 u16 16) u64 64),Z6210,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3832,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1119 u24 24),Z4953,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1842,Z6770,Z1842,Z1842⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z517,Z4130,Z517,Z517⟩,⟨Z1328,(R Z5138 u96 96),Z1328,Z1328⟩,⟨(R Z1975 u110 110),(R (R Z6939 u16 16) u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u60 Z3009 60),Z7709,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3454,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z720 u80 80) u110 110),Z4479,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u29 Z1468 29),Z5526,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 (R u42 Z2245 42) 60),Z7245,(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩⟩,⟨⟨Z263,Z3645,Z263,Z263⟩,⟨Z998,Z4814,Z998,Z998⟩,⟨(R u42 Z1730 42),(R (R Z6334 u16 16) u80 80),(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u49 Z2531 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z380,Z3883,Z380,Z380⟩,⟨Z1165,Z4985,Z1165,Z1165⟩,⟨Z1858,Z6800,Z1858,Z1858⟩,⟨(R Z2759 u62 62),Z7517,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z547,Z4167,Z547,Z547⟩,⟨Z1353,Z5222,Z1353,Z1353⟩,⟨(R (R u103 Z2029 103) u111 111),Z6957,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u60 Z3067 60),Z7734,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7768 u64 64),(R u65 Z25 65)⟩,⟨Z574,Z4254,Z574,Z574⟩,⟨Z1390,Z5314,Z1390,Z1390⟩,⟨(R u45 Z2095 45),(R (R Z7068 u16 16) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩⟩,⟨⟨Z164,Z3512,Z164,Z164⟩,⟨(R u113 (R u65 Z875 65) 113),Z4733,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1502 29),Z5674,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2306 45),(R (R Z7298 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z292,Z3715,Z292,Z292⟩,⟨(R u88 Z1028 88),Z4904,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u103 Z1808 103),Z6518,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2590 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z455,Z4011,Z455,Z455⟩,⟨(R u88 Z1230 88),Z5073,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1924,Z6853,Z1924,Z1924⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z7553,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3352,Z7820,(R u1 Z43 1)⟩,⟨Z600,Z4334,Z600,Z600⟩,⟨Z1414,(R Z5364 u96 96),Z1414,Z1414⟩,⟨Z2189,(R Z7094 u64 64),Z2189,Z2189⟩⟩,⟨⟨Z185,Z3563,Z185,Z185⟩,⟨Z927,Z4756,Z927,Z927⟩,⟨(R u29 Z1564 29),Z6062,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),Z7323,(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112)⟩⟩,⟨⟨(R Z322 u39 39),Z3773,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u93 Z1082 93),Z4927,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1830,(R (R Z6716 u16 16) u80 80),Z1830,Z1830⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R Z7471 u16 16) u80 80),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z497,(R Z4077 u96 96),Z497,Z497⟩,⟨(R u93 Z1292 93),(R Z5104 u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1951,Z6903,Z1951,Z1951⟩,⟨(R u60 (R u42 Z2949 42) 60),Z7689,(R u60 (R u42 Z2949 42) 60),(R u60 (R u42 Z2949 42) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3408,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4426 u96 96),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 Z1432 60),Z5448,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2225,(R (R Z7199 u16 16) u80 80),Z2225,Z2225⟩⟩,⟨⟨(R u65 Z232 65),Z3616,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z979,Z4787,Z979,Z979⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6270,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3859,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u88 Z1125 88),Z4957,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1846,(R (R Z6783 u16 16) u80 80),Z1846,Z1846⟩,⟨(R u113 Z2714 113),Z7490,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z525,Z4138,Z525,Z525⟩,⟨Z1335,Z5151,Z1335,Z1335⟩,⟨(R u103 Z2007 103),(R (R Z6943 u16 16) u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7713,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3460,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z745 u16 16),(R Z4513 u96 96),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1474 29),Z5542,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 Z2252 60),Z7250,(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z269,Z3652,Z269,Z269⟩,⟨Z1005,Z4820,Z1005,Z1005⟩,⟨(R Z1759 u106 106),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2551 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3923,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1172 u24 24),Z4996,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1862,Z6810,Z1862,Z1862⟩,⟨(R u126 Z2778 126),Z7522,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z554,Z4195,Z554,Z554⟩,⟨Z1357,Z5229,Z1357,Z1357⟩,⟨(R u56 Z2046 56),Z6964,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7740 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3319,Z7774,(R u65 Z29 65)⟩,⟨Z581,Z4273,Z581,Z581⟩,⟨Z1394,Z5321,Z1394,Z1394⟩,⟨(R Z2133 u106 106),(R (R Z7074 u16 16) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩⟩,⟨⟨Z172,Z3528,Z172,Z172⟩,⟨Z896,Z4737,Z896,Z896⟩,⟨(R u29 Z1508 29),Z5755,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2326 109),(R (R Z7302 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z296,Z3721,Z296,Z296⟩,⟨(R u88 Z1032 88),Z4908,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1818,Z6558,Z1818,Z1818⟩,⟨(R u113 Z2604 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u42 Z466 42),Z4050,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R (R (R u88 Z1249 88) u96 96) u120 120),Z5078,(R (R (R u88 Z1249 88) u96 96) u120 120),(R (R (R u88 Z1249 88) u96 96) u120 120)⟩,⟨Z1930,Z6860,Z1930,Z1930⟩,⟨Z2893,Z7564,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3373,(R Z7832 u64 64),(R u65 Z63 65)⟩,⟨Z607,Z4370,Z607,Z607⟩,⟨(R u60 Z1420 60),Z5384,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2198,(R (R Z7173 u16 16) u80 80),Z2198,Z2198⟩⟩,⟨⟨Z189,Z3572,Z189,Z189⟩,⟨Z933,Z4762,Z933,Z933⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6114,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2497 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z329,Z3813,Z329,Z329⟩,⟨Z1101,Z4938,Z1101,Z1101⟩,⟨Z1834,(R Z6747 u64 64),Z1834,Z1834⟩,⟨(R u60 Z2648 60),(R (R Z7475 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z507 u106 106),Z4086,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1309,(R Z5116 u96 96),Z1309,Z1309⟩,⟨Z1960,Z6911,Z1960,Z1960⟩,⟨(R u126 Z2979 126),Z7697,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3427,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z671,Z4435,Z671,Z671⟩,⟨Z1442,Z5464,Z1442,Z1442⟩,⟨Z2235,Z7204,Z2235,Z2235⟩⟩,⟨⟨Z247,Z3620,Z247,Z247⟩,⟨Z985,Z4793,Z985,Z985⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6306 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z354,Z3863,Z354,Z354⟩,⟨(R u88 Z1134 88),(R Z4968 u96 96),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1850,(R (R Z6787 u16 16) u80 80),Z1850,Z1850⟩,⟨(R Z2731 u125 125),Z7495,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z538,(R Z4147 u96 96),Z538,Z538⟩,⟨Z1343,Z5198,Z1343,Z1343⟩,⟨(R u103 Z2015 103),Z6948,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7722 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z141,Z3488,Z141,Z141⟩,⟨Z767,(R Z4518 u96 96),Z767,Z767⟩,⟨(R u93 Z1485 93),Z5588,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2262 60),(R Z7264 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z277,Z3658,Z277,Z277⟩,⟨(R Z1015 u24 24),Z4829,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z1763 u106 106),Z6366,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2555 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3977,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u88 Z1180 88),Z5012,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1866,Z6833,Z1866,Z1866⟩,⟨(R u63 (R u56 Z2789 56) 63),Z7532,(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨Z558,Z4206,Z558,Z558⟩,⟨Z1362,Z5238,Z1362,Z1362⟩,⟨(R u112 (R u103 Z2058 103) 112),Z6994,(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,⟨(R u126 Z3195 126),Z7744,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u126 (R (R Z3207 u110 110) u125 125) 126),Z7752,(R u1 Z18 1)⟩,⟨Z563,Z4215,Z563,Z563⟩,⟨Z1375,Z5252,Z1375,Z1375⟩,⟨(R u112 Z2067 112),Z7020,(R u112 Z2067 112),(R u112 Z2067 112)⟩⟩,⟨⟨Z153,Z3500,Z153,Z153⟩,⟨Z830,Z4553,Z830,Z830⟩,⟨(R u93 Z1491 93),Z5611,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2292 u106 106) u124 124),Z7272,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩⟩,⟨⟨Z285,Z3689,Z285,Z285⟩,⟨(R u88 Z1021 88),Z4843,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1789,Z6410,Z1789,Z1789⟩,⟨(R u49 Z2576 49),(R (R Z7448 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3994,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1187,Z5059,Z1187,Z1187⟩,⟨Z1871,Z6841,Z1871,Z1871⟩,⟨(R u103 Z2829 103),Z7537,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3327,(R Z7795 u64 64),(R u1 Z36 1)⟩,⟨Z589,Z4279,Z589,Z589⟩,⟨Z1407,Z5342,Z1407,Z1407⟩,⟨(R u42 Z2156 42),(R (R Z7080 u16 16) u80 80),(R u42 Z2156 42),(R u42 Z2156 42)⟩⟩,⟨⟨Z177,Z3538,Z177,Z177⟩,⟨Z906,Z4742,Z906,Z906⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6002,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z7307,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z302,Z3739,Z302,Z302⟩,⟨Z1042,Z4915,Z1042,Z1042⟩,⟨Z1823,Z6638,Z1823,Z1823⟩,⟨(R u113 Z2615 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u42 Z477 42),Z4061,(R u42 Z477 42),(R u42 Z477 42)⟩,⟨Z1254,Z5090,Z1254,Z1254⟩,⟨Z1943,Z6872,Z1943,Z1943⟩,⟨(R u113 Z2927 113),Z7589,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3388,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z615,Z4381,Z615,Z615⟩,⟨Z1425,(R Z5432 u96 96),Z1425,Z1425⟩,⟨Z2212,(R (R Z7192 u16 16) u80 80),Z2212,Z2212⟩⟩,⟨⟨Z194,Z3591,Z194,Z194⟩,⟨Z958,Z4772,Z958,Z958⟩,⟨(R (R Z1604 u96 96) u127 127),Z6182,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u113 Z2509 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3829,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1116 u24 24),Z4943,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1839,Z6758,Z1839,Z1839⟩,⟨(R Z2677 u120 120),(R (R Z7481 u16 16) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z512,Z4123,Z512,Z512⟩,⟨Z1322,Z5128,Z1322,Z1322⟩,⟨(R Z1971 u110 110),(R (R Z6936 u16 16) u80 80),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z7706,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3437,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z696,Z4474,Z696,Z696⟩,⟨(R Z1463 u124 124),Z5512,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R Z2241 u111 111),Z7221,(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨Z260,Z3641,Z260,Z260⟩,⟨Z992,Z4803,Z992,Z992⟩,⟨(R u42 Z1723 42),(R (R Z6326 u16 16) u80 80),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u49 Z2528 49),(R (R Z7421 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3880,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1148,(R Z4980 u96 96),Z1148,Z1148⟩,⟨Z1855,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1855,Z1855⟩,⟨(R u56 Z2746 56),Z7513,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z544,Z4155,Z544,Z544⟩,⟨Z1348,Z5212,Z1348,Z1348⟩,⟨(R (R u103 Z2025 103) u111 111),Z6954,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u60 Z3061 60),(R Z7729 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7758 u64 64),(R u65 Z22 65)⟩,⟨Z568,Z4229,Z568,Z568⟩,⟨Z1386,Z5268,Z1386,Z1386⟩,⟨Z2083,(R (R Z7038 u16 16) u80 80),Z2083,Z2083⟩⟩,⟨⟨Z161,Z3506,Z161,Z161⟩,⟨(R u49 (R u1 Z850 1) 49),Z4597,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5657 u96 96),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2302 45),(R (R Z7294 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z289,Z3708,Z289,Z289⟩,⟨Z1025,Z4859,Z1025,Z1025⟩,⟨(R u103 Z1798 103),Z6494,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2587 49),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4003,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1194,Z5063,Z1194,Z1194⟩,⟨(R u109 Z1906 109),Z6848,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2843 56),Z7548,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3339,Z7805,(R u1 Z40 1)⟩,⟨Z594,(R Z4326 u96 96),Z594,Z594⟩,⟨Z1411,Z5354,Z1411,Z1411⟩,⟨(R u42 Z2160 42),Z7086,(R u42 Z2160 42),(R u42 Z2160 42)⟩⟩,⟨⟨Z182,Z3555,Z182,Z182⟩,⟨Z923,Z4753,Z923,Z923⟩,⟨(R u29 Z1555 29),(R Z6026 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),Z7314,(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩⟩,⟨⟨Z308,Z3767,Z308,Z308⟩,⟨(R u93 Z1070 93),Z4924,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1827,(R Z6670 u64 64),Z1827,Z1827⟩,⟨Z2628,(R (R Z7468 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z488,Z4070,Z488,Z488⟩,⟨(R u93 Z1281 93),Z5096,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1948,(R Z6883 u64 64),Z1948,Z1948⟩,⟨(R u113 Z2939 113),Z7606,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨Z87,Z3395,Z87,Z87⟩,⟨(R u45 (R u29 Z628 29) 45),Z4397,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1429 60),(R Z5443 u96 96),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2219,(R (R Z7196 u16 16) u80 80),Z2219,Z2219⟩⟩,⟨⟨(R u65 Z221 65),Z3613,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z967,Z4778,Z967,Z967⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6226,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2513 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3841,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1121 u24 24),Z4954,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1843,(R (R Z6779 u16 16) u80 80),Z1843,Z1843⟩,⟨(R u49 Z2682 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z518,Z4131,Z518,Z518⟩,⟨Z1329,(R Z5139 u96 96),Z1329,Z1329⟩,⟨(R Z1976 u110 110),(R (R Z6940 u16 16) u80 80),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u63 Z3018 63),Z7710,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3455,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z721 u80 80) u110 110),Z4489,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u29 Z1469 29),(R Z5532 u96 96),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u42 Z2246 42),Z7246,(R u42 Z2246 42),(R u42 Z2246 42)⟩⟩,⟨⟨Z265,Z3647,Z265,Z265⟩,⟨Z999,(R Z4815 u96 96),Z999,Z999⟩,⟨Z1735,(R (R Z6338 u16 16) u80 80),Z1735,Z1735⟩,⟨(R u49 Z2532 49),(R (R Z7436 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3884,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1167,(R Z4991 u96 96),Z1167,Z1167⟩,⟨Z1859,(R Z6805 u64 64),Z1859,Z1859⟩,⟨(R u126 Z2768 126),Z7519,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z548,Z4190,Z548,Z548⟩,⟨Z1354,(R Z5224 u96 96),Z1354,Z1354⟩,⟨Z2030,(R Z6958 u64 64),Z2030,Z2030⟩,⟨(R u60 Z3068 60),Z7735,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 (R Z3237 u61 61) 63),Z7769,(R u65 Z26 65)⟩,⟨Z575,Z4258,Z575,Z575⟩,⟨Z1391,(R Z5316 u96 96),Z1391,Z1391⟩,⟨(R u109 Z2121 109),(R (R Z7069 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩⟩,⟨⟨Z165,Z3521,Z165,Z165⟩,⟨(R u113 (R u65 Z876 65) 113),Z4734,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1503 29),(R Z5708 u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7299 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z293,Z3716,Z293,Z293⟩,⟨Z1029,Z4905,Z1029,Z1029⟩,⟨(R u103 Z1809 103),Z6538,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2591 49),(R (R Z7456 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z459,Z4013,Z459,Z459⟩,⟨(R u88 Z1233 88),Z5074,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨Z1925,(R Z6855 u64 64),Z1925,Z1925⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z7554,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3353,(R Z7822 u64 64),(R u1 Z44 1)⟩,⟨Z601,Z4335,Z601,Z601⟩,⟨Z1416,(R Z5367 u96 96),Z1416,Z1416⟩,⟨Z2191,(R Z7127 u64 64),Z2191,Z2191⟩⟩,⟨⟨Z186,Z3564,Z186,Z186⟩,⟨Z930,(R Z4757 u96 96),Z930,Z930⟩,⟨(R u29 Z1565 29),Z6070,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u112 (R (R Z2487 u80 80) u110 110) 112),(R Z7369 u64 64),(R u112 (R (R Z2487 u80 80) u110 110) 112),(R u112 (R (R Z2487 u80 80) u110 110) 112)⟩⟩,⟨⟨(R Z323 u39 39),Z3774,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1083 93),Z4928,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1831,Z6723,Z1831,Z1831⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7472 u16 16) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z499,(R Z4078 u96 96),Z499,Z499⟩,⟨(R u93 Z1293 93),Z5105,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1954,Z6904,Z1954,Z1954⟩,⟨(R u60 Z2950 60),Z7691,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3413,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4427 u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1433 60),(R Z5454 u96 96),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2229,(R (R Z7200 u16 16) u80 80),Z2229,Z2229⟩⟩,⟨⟨(R u65 Z233 65),Z3617,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z980,(R Z4788 u96 96),Z980,Z980⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6294 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3860,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1131,Z4960,Z1131,Z1131⟩,⟨Z1847,(R (R Z6784 u16 16) u80 80),Z1847,Z1847⟩,⟨(R u113 Z2719 113),Z7491,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z531,Z4142,Z531,Z531⟩,⟨Z1336,Z5159,Z1336,Z1336⟩,⟨(R u103 Z2009 103),(R (R Z6944 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7717 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3463,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z747 u16 16),(R Z4514 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1477 29),Z5545,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 (R u42 Z2256 42) 60),Z7251,(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩⟩,⟨⟨Z270,Z3653,Z270,Z270⟩,⟨Z1009,Z4826,Z1009,Z1009⟩,⟨(R Z1760 u106 106),Z6350,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2552 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z392,Z3973,Z392,Z392⟩,⟨(R u88 Z1175 88),(R Z5002 u96 96),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1863,Z6812,Z1863,Z1863⟩,⟨(R u126 Z2780 126),Z7524,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z555,Z4198,Z555,Z555⟩,⟨Z1358,Z5235,Z1358,Z1358⟩,⟨(R u56 Z2049 56),Z6984,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7741,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3320,Z7776,(R u65 Z30 65)⟩,⟨Z585,Z4274,Z585,Z585⟩,⟨Z1395,(R Z5329 u96 96),Z1395,Z1395⟩,⟨(R u42 Z2144 42),(R (R Z7075 u16 16) u80 80),(R u42 Z2144 42),(R u42 Z2144 42)⟩⟩,⟨⟨Z173,Z3530,Z173,Z173⟩,⟨Z898,Z4738,Z898,Z898⟩,⟨(R u93 Z1531 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R (R Z7303 u16 16) u80 80),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125)⟩⟩,⟨⟨Z297,Z3722,Z297,Z297⟩,⟨(R u88 Z1033 88),Z4909,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1819,(R Z6566 u64 64),Z1819,Z1819⟩,⟨(R u113 Z2605 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z471,Z4051,Z471,Z471⟩,⟨(R (R u88 Z1250 88) u120 120),Z5079,(R (R u88 Z1250 88) u120 120),(R (R u88 Z1250 88) u120 120)⟩,⟨Z1936,Z6861,Z1936,Z1936⟩,⟨(R u49 Z2895 49),(R Z7566 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3375,(R Z7841 u64 64),(R u65 Z64 65)⟩,⟨Z611,Z4374,Z611,Z611⟩,⟨Z1421,(R Z5420 u96 96),Z1421,Z1421⟩,⟨Z2199,Z7182,Z2199,Z2199⟩⟩,⟨⟨Z190,Z3574,Z190,Z190⟩,⟨Z934,Z4768,Z934,Z934⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6126,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2505 49),(R (R Z7400 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3823,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1102,Z4939,Z1102,Z1102⟩,⟨Z1835,(R (R Z6749 u16 16) u80 80),Z1835,Z1835⟩,⟨Z2664,(R (R Z7476 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨(R Z508 u106 106),Z4087,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1315,Z5117,Z1315,Z1315⟩,⟨Z1962,(R (R Z6917 u16 16) u80 80),Z1962,Z1962⟩,⟨(R u126 Z2990 126),Z7699,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3428,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z692 u16 16),Z4445,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1447,Z5467,Z1447,Z1447⟩,⟨(R Z2236 u111 111),Z7205,(R Z2236 u111 111),(R Z2236 u111 111)⟩⟩,⟨⟨Z249,Z3632,Z249,Z249⟩,⟨Z986,Z4799,Z986,Z986⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6310 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,(R (R Z7417 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z357,Z3864,Z357,Z357⟩,⟨(R u88 Z1135 88),Z4969,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1851,(R (R Z6788 u16 16) u80 80),Z1851,Z1851⟩,⟨Z2734,Z7497,Z2734,Z2734⟩⟩,⟨⟨Z539,Z4150,Z539,Z539⟩,⟨Z1344,Z5199,Z1344,Z1344⟩,⟨(R u103 Z2016 103),Z6949,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u60 Z3054 60),Z7723,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨Z146,Z3489,Z146,Z146⟩,⟨(R Z771 u80 80),(R Z4519 u96 96),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1486 93),Z5592,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u112 Z2273 112),Z7265,(R u112 Z2273 112),(R u112 Z2273 112)⟩⟩,⟨⟨Z281,Z3660,Z281,Z281⟩,⟨(R u88 Z1016 88),Z4832,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1765,Z6374,Z1765,Z1765⟩,⟨(R u113 Z2556 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z406,Z3978,Z406,Z406⟩,⟨(R u88 Z1181 88),Z5015,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1867,Z6837,Z1867,Z1867⟩,⟨(R u56 Z2791 56),Z7533,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z559,(R Z4210 u96 96),Z559,Z559⟩,⟨Z1365,Z5241,Z1365,Z1365⟩,⟨(R u103 Z2060 103),Z7009,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u126 Z3197 126),Z7745,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37742 ok37742)
