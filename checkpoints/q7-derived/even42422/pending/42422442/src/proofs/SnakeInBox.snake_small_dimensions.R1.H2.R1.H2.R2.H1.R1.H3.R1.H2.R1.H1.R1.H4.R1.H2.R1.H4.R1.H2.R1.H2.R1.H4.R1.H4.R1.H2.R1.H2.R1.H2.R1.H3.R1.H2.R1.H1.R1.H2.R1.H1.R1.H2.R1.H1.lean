import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s24965 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7822194189957278826520) (lf 57349) (lf 57349)) (node (lf 990895282651873428) (lf 1130533258909286422) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1468229559387750471) (lf 792714902036152340) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 15906726091)) (node (node (lf 84122371432583) (lf 109961766567966) (lf 84122371432583) (lf 84122371432583)) (node (lf 1053937981860438154) (lf 1107976778201088038) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16040730767) (lf 130853695766576) (lf 16040730767) (lf 16040730767)) (lf 1720445434319454270)) (node (node (lf 9346855575561) (lf 7896161326730020814902) (lf 9346855575561) (lf 9346855575561)) (node (lf 3691421747) (lf 1130538761970434152) (lf 3691421747) (lf 3691421747)) (node (lf 5839069209) (lf 8707800048277673082928) (lf 5839069209) (lf 5839069209)) (lf 3424567)) (node (node (lf 7822230220957885309060) (lf 1130484879860072462) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1466523) (lf 9445399575458545303564) (lf 1466523) (lf 1466523)) (lf 1892581) (lf 3383707))) (node (node (node (lf 4630585349) (lf 117657945423896) (lf 4630585349) (lf 4630585349)) (node (lf 55528894341157) (lf 13288824902) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874311) (lf 107762206408726) (lf 57729796874311) (lf 57729796874311)) (lf 16040943791)) (node (node (lf 1006739467) (lf 105564659515436) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577741) (lf 107762541953080) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101206729) (lf 130855037943876) (lf 15101206729) (lf 15101206729)) (lf 3326211)) (node (node (lf 97316511015049) (lf 117661166649416) (lf 97316511015049) (lf 97316511015049)) (node (lf 93089501971846011145191444) (lf 8707493781512778776584) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1827027) (lf 9076734940747651481668) (lf 1827027) (lf 1827027)) (lf 3547567)) (node (node (lf 118209782161559) (lf 1130517865209397262) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685058221) (lf 7231916387398939181068) (lf 12685058221) (lf 12685058221)) (lf 6778560549) (lf 6715317483540607893520))) (node (node (node (lf 1105927) (lf 95667980976156) (lf 1105927) (lf 1105927)) (node (lf 1324114369164197927) (lf 747687708499165220) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 114912455614661) (lf 936831191234314262) (lf 114912455614661) (lf 114912455614661)) (lf 1675403390463148084)) (node (node (lf 95117487743109) (lf 7896026214343152943150) (lf 95117487743109) (lf 95117487743109)) (node (lf 34637770711055) (lf 1044942876092203076) (lf 34637770711055) (lf 34637770711055)) (node (lf 134704470319301) (lf 135255500439656) (lf 134704470319301) (lf 134704470319301)) (lf 3277079)) (node (node (lf 14161207443) (lf 882790748243132424) (lf 14161207443) (lf 14161207443)) (node (lf 65424633258007) (lf 108860778528776) (lf 65424633258007) (lf 65424633258007)) (lf 761885) (lf 3318163)) (node (node (lf 31337759301653) (lf 792718756500865044) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953575583) (lf 108861181181966) (lf 12953575583) (lf 12953575583)) (lf 7047274535) (lf 7822194185559232315408))) (node (node (node (lf 11208351879) (lf 116558702215196) (lf 11208351879) (lf 11208351879)) (node (lf 15637815461) (lf 792724804284579878) (lf 15637815461) (lf 15637815461)) (node (lf 1663115) (lf 135250937036836) (lf 1663115) (lf 1663115)) (lf 16577781975)) (node (node (lf 9731956875) (lf 1425454) (lf 9731956875) (lf 9731956875)) (node (lf 35737416622097) (lf 1130534361642156102) (lf 35737416622097) (lf 35737416622097)) (node (lf 135804116164807) (lf 7674728331454972461094) (lf 135804116164807) (lf 135804116164807)) (lf 3326245)) (node (node (lf 117108525670547) (lf 1130494775330652172) (lf 117108525670547) (lf 117108525670547)) (node (lf 1405158271937331224) (lf 7674728314962298044424) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 1826975) (lf 3162479)) (node (node (lf 1269787) (lf 16845553686) (lf 1269787) (lf 1269787)) (node (lf 140750441922748) (lf 82473304375316) (lf 140750441922748) (lf 140750441922748)) (lf 15503777959) (lf 105562780467216)))) (node (node (node (node (lf 1161938600137375748) (lf 6715398552731947221016) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 10551960965571011592206) (lf 1130538756467507222) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 14430052551) (lf 936830091722686484) (lf 14430052551) (lf 14430052551)) (lf 9224444023324234301610)) (node (node (lf 13490004103) (lf 1294366) (lf 13490004103) (lf 13490004103)) (node (lf 26941055082509) (lf 1130511270421233712) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040648847) (lf 13153894456) (lf 16040648847) (lf 16040648847)) (lf 2105473)) (node (node (lf 44531361898505) (lf 1490998) (lf 44531361898505) (lf 44531361898505)) (node (lf 16308936883) (lf 1130537662861443182) (lf 16308936883) (lf 16308936883)) (node (lf 6510157849) (lf 936856480001851448) (lf 6510157849) (lf 6510157849)) (lf 3359035)) (node (node (lf 30238650327059) (lf 16845488142) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056347) (lf 96766418878476) (lf 2056347) (lf 2056347)) (lf 1990887) (lf 3506559))) (node (node (node (lf 4630683653) (lf 86871887822876) (lf 4630683653) (lf 4630683653)) (node (lf 1315106070263537668) (lf 15570526312) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 57729259986953) (lf 134150485868566) (lf 57729259986953) (lf 57729259986953)) (lf 13651122103080490516530)) (node (node (lf 13624270987) (lf 7896161321232462676012) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488486564) (lf 114359611818040) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839167571) (lf 114362497499206) (lf 5839167571) (lf 5839167571)) (lf 3211529)) (node (node (lf 114910844559501) (lf 1736788) (lf 114910844559501) (lf 114910844559501)) (node (lf 103915996881045) (lf 81372987424776) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728715) (lf 8560226107782356140102) (lf 1728715) (lf 1728715)) (lf 3342661)) (node (node (lf 100615985488007) (lf 1071941932995690510) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362592311) (lf 936825693676175372) (lf 4362592311) (lf 4362592311)) (lf 15638241445) (lf 6420178585559972954128))) (node (node (node (lf 4764803079) (lf 98966515908636) (lf 4764803079) (lf 4764803079)) (node (lf 11745419399) (lf 137999715598372) (lf 11745419399) (lf 11745419399)) (node (lf 114912455614601) (lf 9445624760937472376854) (lf 114912455614601) (lf 114912455614601)) (lf 16443662517)) (node (node (lf 702640716170477700) (lf 7822284274044454305838) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 97318524477583) (lf 1130534361507938372) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510330671253) (lf 140753461313646) (lf 121510330671253) (lf 121510330671253)) (lf 3490077)) (node (node (lf 29139004497941) (lf 1130517864806744072) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968418967) (lf 130851011411976) (lf 135801968418967) (lf 135801968418967)) (lf 123160135106716) (lf 3490145)) (node (node (lf 3825410071) (lf 882790749048438804) (lf 3825410071) (lf 3825410071)) (node (lf 864796144030826654) (lf 130851414065166) (lf 864796144030826654) (lf 864796144030826654)) (lf 7986798663) (lf 7379481334988652527632))) (node (node (node (lf 13356032135) (lf 6641602572536254922782) (lf 13356032135) (lf 13356032135)) (node (lf 127555161342116) (lf 1130511269750145062) (lf 127555161342116) (lf 127555161342116)) (node (lf 7315529741) (lf 107763280150566) (lf 7315529741) (lf 7315529741)) (lf 17249001717)) (node (node (lf 96217938927759) (lf 7822320306140008218676) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879702701) (lf 1044949473161969744) (lf 11879702701) (lf 11879702701)) (node (lf 135804116066455) (lf 9445669805729839185958) (lf 135804116066455) (lf 135804116066455)) (lf 3260711)) (node (node (lf 117108525703317) (lf 882790748511567884) (lf 117108525703317) (lf 117108525703317)) (node (lf 417835) (lf 7674737322161552801800) (lf 417835) (lf 417835)) (lf 141302345490641) (lf 3539315)) (node (node (lf 1302683) (lf 1130494776001740822) (lf 1302683) (lf 1302683)) (node (lf 1613893) (lf 9932570644) (lf 1613893) (lf 1613893)) (lf 1621353597059760200) (lf 116557896908816)))) (node (node (node (node (lf 1138823) (lf 98966247473176) (lf 1138823) (lf 1138823)) (node (lf 122606218043535) (lf 11141341222) (lf 122606218043535) (lf 122606218043535)) (node (lf 14430036103) (lf 9076680871163843870740) (lf 14430036103) (lf 14430036103)) (lf 15906717924)) (node (node (lf 110511187370117) (lf 98967589650476) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926403915789) (lf 1130517867491098672) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071978771065159822) (lf 15838576696) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 3162371)) (node (node (lf 44533509398541) (lf 8265096213702441074752) (lf 44533509398541) (lf 44533509398541)) (node (lf 1482805) (lf 5239505895649074839560) (lf 1482805) (lf 1482805)) (node (lf 761931) (lf 1153029265336860728) (lf 761931) (lf 761931)) (lf 3506491)) (node (node (lf 87421443301523) (lf 792718756098211854) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362575917) (lf 114358605185036) (lf 4362575917) (lf 4362575917)) (lf 7315726437) (lf 6420151563962208682000))) (node (node (node (lf 11074084997) (lf 7084324429206577840156) (lf 11074084997) (lf 11074084997)) (node (lf 15369347237) (lf 15973179502) (lf 15369347237) (lf 15369347237)) (node (lf 7047028805) (lf 7305658333195195957270) (lf 7047028805) (lf 7047028805)) (lf 16577880275)) (node (node (lf 24740957921293) (lf 117659287601196) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709976289488437388) (lf 130852286480440) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16309215443) (lf 135253218738246) (lf 16309215443) (lf 16309215443)) (lf 3326217)) (node (node (lf 7674638247921714299016) (lf 1130481580922486792) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1098981675319574692) (lf 7305586267904576503816) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1663131) (lf 3260743)) (node (node (lf 6715326495144419672198) (lf 1107970730014720014) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228309039) (lf 9445831921022773657612) (lf 4228309039) (lf 4228309039)) (lf 16443547845) (lf 7379409277394614468624))) (node (node (node (lf 2617434119) (lf 7896071240443822080028) (lf 2617434119) (lf 2617434119)) (node (lf 1035927981531652230) (lf 1130512369127571492) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128106595131529) (lf 96768029491236) (lf 128106595131529) (lf 128106595131529)) (lf 1103514964915290292)) (node (node (lf 774704907479523460) (lf 109962840309806) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8781505959783715651750) (lf 1130538759554515012) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1098999269653364884) (lf 9445525689442251440164) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3473695)) (node (node (lf 46731190509573) (lf 1130537656016338952) (lf 46731190509573) (lf 46731190509573)) (node (lf 1107989974220161174) (lf 7231862342004387381256) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 778327) (lf 3195235)) (node (node (lf 3825410057) (lf 936833944576983060) (lf 3825410057) (lf 3825410057)) (node (lf 96718788228421268288241712) (lf 9445471634152094990350) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 16577798375) (lf 95667175669776))) (node (node (node (lf 40133315338247) (lf 95668115193886) (lf 40133315338247) (lf 40133315338247)) (node (lf 127555161325704) (lf 1130517866820010022) (lf 127555161325704) (lf 127555161325704)) (node (lf 12249124504285802430476) (lf 135251071254566) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 17181884660)) (node (node (lf 10671480971) (lf 117659824472116) (lf 10671480971) (lf 10671480971)) (node (lf 11879702673) (lf 1130537660848177232) (lf 11879702673) (lf 11879702673)) (node (lf 1108003719927611542) (lf 7305793455477668479024) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3457325)) (node (node (lf 99516339626117) (lf 936833944040112140) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548459) (lf 8707800026287440527368) (lf 1548459) (lf 1548459)) (lf 140752589668572) (lf 3252619)) (node (node (lf 10478164980977407000588) (lf 882790749182656534) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125907571875973) (lf 130851816718356) (lf 125907571875973) (lf 125907571875973)) (lf 15638257865) (lf 1179664)))) (node (node (node (node (lf 1089541) (lf 7822320290746845429784) (lf 1089541) (lf 1089541)) (node (lf 999903581552459918) (lf 1269816) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4899528773) (lf 90170020102166) (lf 4899528773) (lf 4899528773)) (lf 130307833233580)) (node (node (lf 13490069641) (lf 100067101294636) (lf 13490069641) (lf 13490069641)) (node (lf 97318390243469) (lf 1130533260654116912) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223433) (lf 108864805060676) (lf 6510223433) (lf 6510223433)) (lf 3227907)) (node (node (lf 10035389090457605734408) (lf 117660629778496) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 31339638464533) (lf 630578718380752904) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810643) (lf 9076689904751377694788) (lf 1810643) (lf 1810643)) (lf 3408193)) (node (node (lf 100615985504407) (lf 1130511268139532302) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094009373) (lf 135249326424076) (lf 4094009373) (lf 4094009373)) (lf 7315693637) (lf 83572547584016))) (node (node (node (lf 13221601413) (lf 6641611578635998052380) (lf 13221601413) (lf 13221601413)) (node (lf 125906229502117) (lf 16510050422) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436416009) (lf 7305703369191469744150) (lf 5436416009) (lf 5436416009)) (lf 2007157)) (node (node (lf 86321394720907) (lf 98967723868206) (lf 86321394720907) (lf 86321394720907)) (node (lf 61026184060967) (lf 891820488761327684) (lf 61026184060967) (lf 61026184060967)) (node (lf 7852433477) (lf 130855843250256) (lf 7852433477) (lf 7852433477)) (lf 3457297)) (node (node (lf 10134659219) (lf 1130493675550572552) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 91268592222216) (lf 1499191) (lf 1499191)) (lf 794717) (lf 3391821)) (node (node (lf 7896026205551489900678) (lf 738675560972320788) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516143) (lf 91268994875406) (lf 516143) (lf 516143)) (lf 1892455) (lf 6641602564839673528336))) (node (node (node (lf 10134560903) (lf 109961632350236) (lf 10134560903) (lf 10134560903)) (node (lf 11879637129) (lf 1130537657895387172) (lf 11879637129) (lf 11879637129)) (node (lf 1044945627757707400) (lf 114360215797796) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7986667575)) (node (node (lf 81604190059559036492267526) (lf 116559910174766) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8781505959233624260750) (lf 1044943975603830854) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7986667591) (lf 8560181053094384680996) (lf 7986667591) (lf 7986667591)) (lf 3195173)) (node (node (lf 86321931657363) (lf 698140415009931276) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772813337) (lf 882780298319167496) (lf 31339772813337) (lf 31339772813337)) (lf 1843423) (lf 3211625)) (node (node (lf 10268885140) (lf 1130534358286712852) (lf 10268885140) (lf 10268885140)) (node (lf 11806492703664571351088) (lf 9445615749340171108366) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 16040911047) (lf 7822239221555506102288))) (node (node (node (lf 9740205138888510980100) (lf 100066161770526) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15772000427) (lf 1071947981182058534) (lf 15772000427) (lf 15772000427)) (node (lf 14966988999) (lf 108863462883376) (lf 14966988999) (lf 14966988999)) (lf 2056435)) (node (node (lf 11745222791) (lf 7896071254737473241142) (lf 11745222791) (lf 11745222791)) (node (lf 106114751766673) (lf 1130534363923857512) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839167561) (lf 9445615768031868780592) (lf 5839167561) (lf 5839167561)) (lf 3211569)) (node (node (lf 7822122132367603810436) (lf 1130537656284774412) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564843) (lf 78074720927756) (lf 1564843) (lf 1564843)) (lf 843877) (lf 3187075)) (node (node (lf 103914386137229) (lf 936833944711200790) (lf 103914386137229) (lf 103914386137229)) (node (lf 125357748953220) (lf 7231862348601457147924) (lf 125357748953220) (lf 125357748953220)) (lf 1908937) (lf 85772107743256))))) (node (node (node (node (node (lf 90117) (lf 7895981166252251250712) (lf 90117) (lf 90117)) (node (lf 990895282651873420) (lf 1071941933532561430) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1468220762355195910) (lf 7231916391796985692180) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 15906726059)) (node (node (lf 9731907719) (lf 116558836432926) (lf 9731907719) (lf 9731907719)) (node (lf 1417261) (lf 1130538757541249062) (lf 1417261) (lf 1417261)) (node (lf 16040681671) (lf 134152230699056) (lf 16040681671) (lf 16040681671)) (lf 1720445434319323198)) (node (node (lf 26939175854093) (lf 116560447045686) (lf 26939175854093) (lf 26939175854093)) (node (lf 7717953587) (lf 1130534364192292972) (lf 7717953587) (lf 7717953587)) (node (lf 6510256201) (lf 9445669811227397324848) (lf 6510256201) (lf 6510256201)) (lf 3178809)) (node (node (lf 1237015) (lf 698140415144149006) (lf 1237015) (lf 1237015)) (node (lf 2056371) (lf 675616913677795340) (lf 2056371) (lf 2056371)) (lf 1925349) (lf 3408255))) (node (node (node (lf 1409392645) (lf 123155503644696) (lf 1409392645) (lf 1409392645)) (node (lf 1315079681447600132) (lf 16845946950) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 44535120453641) (lf 108861718052886) (lf 44535120453641) (lf 44535120453641)) (lf 16040911023)) (node (node (lf 9597722763) (lf 105564659515436) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884133) (lf 138001863180344) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027399313) (lf 134153572876356) (lf 14027399313) (lf 14027399313)) (lf 3350935)) (node (node (lf 114908697059465) (lf 117661166649416) (lf 114908697059465) (lf 114908697059465)) (node (lf 93091568025198314593337380) (lf 8781280757807751200776) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1827019) (lf 9445669822222513602628) (lf 1827019) (lf 1827019)) (lf 3178821)) (node (node (lf 100615985488019) (lf 1044920335231418382) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685058205) (lf 7674638245168773726220) (lf 12685058205) (lf 12685058205)) (lf 15906709733) (lf 7084252365015470014480))) (node (node (node (lf 1006706695) (lf 95667980976156) (lf 1006706695) (lf 1006706695)) (node (lf 1324114368627269638) (lf 1130494776941264932) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 128106595147973) (lf 7674728322658879438870) (lf 128106595147973) (lf 128106595147973)) (lf 13724904574675183108148)) (node (node (lf 95118293082253) (lf 100067235512366) (lf 95118293082253) (lf 95118293082253)) (node (lf 61026049777679) (lf 1130531062973005892) (lf 61026049777679) (lf 61026049777679)) (node (lf 117112149942421) (lf 140753058660456) (lf 117112149942421) (lf 117112149942421)) (lf 3375389)) (node (node (lf 7748434236364146507923) (lf 1130511267736879112) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 114358336749576) (lf 65424633159703) (lf 65424633159703)) (lf 15101305045) (lf 3375457)) (node (node (lf 1677910037) (lf 1130500273425743892) (lf 1677910037) (lf 1677910037)) (node (lf 12819292335) (lf 114358739402766) (lf 12819292335) (lf 12819292335)) (lf 7986864231) (lf 94567664025616))) (node (node (node (lf 13355835527) (lf 117658213859356) (lf 13355835527) (lf 13355835527)) (node (lf 15637717129) (lf 1130500274633703462) (lf 15637717129) (lf 15637717129)) (node (lf 15772246155) (lf 140748495257636) (lf 15772246155) (lf 15772246155)) (lf 16577781943)) (node (node (lf 87420906365063) (lf 100067638165556) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416605713) (lf 1098987171132375110) (lf 35737416605713) (lf 35737416605713)) (node (lf 118211661586583) (lf 8560172046994641551398) (lf 118211661586583) (lf 118211661586583)) (lf 3162407)) (node (node (lf 117110136283283) (lf 792718755963994124) (lf 117110136283283) (lf 117110136283283)) (node (lf 1405158271937314840) (lf 8560172030501967134728) (lf 1405158271937314840) (lf 1405158271937314840)) (lf 1843297) (lf 3244399)) (node (node (lf 237595) (lf 738675561106538518) (lf 237595) (lf 237595)) (node (lf 1153027620231151792) (lf 6493929535256949604372) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 9076870068535266164902) (lf 7896107262643771342864)))) (node (node (node (node (lf 1106053) (lf 95667712540696) (lf 1106053) (lf 1106053)) (node (lf 10551960982613777399830) (lf 1153006726825377814) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13490512007) (lf 7305793440084505690132) (lf 13490512007) (lf 13490512007)) (lf 1941613)) (node (node (lf 84122371432581) (lf 95669054717996) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926672416805) (lf 891809493645049904) (lf 59926672416805) (lf 59926672416805)) (node (lf 1071978771065159878) (lf 13288128568) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 8657838145)) (node (node (lf 44533509398543) (lf 109964048269376) (lf 44533509398543) (lf 44533509398543)) (node (lf 12282388627) (lf 1130538762373087342) (lf 12282388627) (lf 12282388627)) (node (lf 1549291054145634328) (lf 1044942872669356088) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 3391803)) (node (node (lf 47832447049751) (lf 738675560569667598) (lf 47832447049751) (lf 47832447049751)) (node (lf 9224227824150015983770) (lf 9395699724) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1990891) (lf 3539327))) (node (node (node (lf 4630814725) (lf 6420241642551826022428) (lf 4630814725) (lf 4630814725)) (node (lf 10773348927599370608644) (lf 16846225512) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 5436416069) (lf 135249997512726) (lf 5436416069) (lf 5436416069)) (lf 16577896691)) (node (node (lf 7453250302387237781643) (lf 116559775957036) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707655931444491223180) (lf 138002668585016) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7718215763) (lf 127556637229126) (lf 7718215763) (lf 7718215763)) (lf 3227913)) (node (node (lf 114910844559497) (lf 1753174) (lf 114910844559497) (lf 114910844559497)) (node (lf 134702859460757) (lf 9445399573259522048008) (lf 134702859460757) (lf 134702859460757)) (node (lf 2056403) (lf 9445669823322025230406) (lf 2056403) (lf 2056403)) (lf 3162439)) (node (node (lf 118208171532423) (lf 1130534357884059662) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362592303) (lf 1062926485121597452) (lf 4362592303) (lf 4362592303)) (lf 16443613413) (lf 6641539514444890226704))) (node (node (node (lf 1543626759) (lf 7822239228152575868956) (lf 1543626759) (lf 1543626759)) (node (lf 15503515783) (lf 882795697320525860) (lf 15503515783) (lf 15503515783)) (node (lf 128106595147913) (lf 8560226081394077073430) (lf 128106595147913) (lf 128106595147913)) (lf 16443547861)) (node (node (lf 774698310208405636) (lf 7896071250339426730030) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131403519221927) (lf 1098986071620747332) (lf 131403519221927) (lf 131403519221927)) (node (lf 134704470204565) (lf 135256305746036) (lf 134704470204565) (lf 134704470204565)) (lf 3359007)) (node (node (lf 46731190542357) (lf 1130531058946473992) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968320663) (lf 134149546344456) (lf 135801968320663) (lf 135801968320663)) (lf 6510338135) (lf 3514795)) (node (node (lf 31337759285257) (lf 1130511268542185492) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581121) (lf 134149948997646) (lf 1581121) (lf 1581121)) (lf 7986798631) (lf 7822203192758487072784))) (node (node (node (lf 7305658333200028598407) (lf 7084324430306089467934) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1044931881714614408) (lf 891803996086911014) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 7315431437) (lf 108862791794726) (lf 7315431437) (lf 7315431437)) (lf 16577896681)) (node (node (lf 10671497359) (lf 109963242962996) (lf 10671497359) (lf 10671497359)) (node (lf 106114751783085) (lf 1130531063778312272) (lf 106114751783085) (lf 106114751783085)) (node (lf 1108007568553951430) (lf 9445831935316424818726) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3309863)) (node (node (lf 99516071190661) (lf 1130511268005314572) (lf 99516071190661) (lf 99516071190661)) (node (lf 11584834534455200006170) (lf 8560181037701221892104) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 141302345474257) (lf 3195253)) (node (node (lf 1269907) (lf 792718756635082774) (lf 1269907) (lf 1269907)) (node (lf 5704851525) (lf 107762072190996) (lf 5704851525) (lf 5704851525)) (lf 1621353597059760200) (lf 116557896908816)))) (node (node (node (node (lf 1204359) (lf 98966247473176) (lf 1204359) (lf 1204359)) (node (lf 855771350710796430) (lf 16845684774) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1035945575462789254) (lf 8560181044298291658772) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 130307833233580)) (node (node (lf 13490004101) (lf 98967589650476) (lf 13490004101) (lf 13490004101)) (node (lf 90671650296583557193433100) (lf 1044931880975925296) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1071978771065127054) (lf 15972810808) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 3187075)) (node (node (lf 44533509398537) (lf 116561118134336) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339638579237) (lf 5460866824533992112136) (lf 31339638579237) (lf 31339638579237)) (node (lf 778315) (lf 1044949469739221048) (lf 778315) (lf 778315)) (lf 3522875)) (node (node (lf 100615582834835) (lf 85221681070094) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362575901) (lf 127552744914956) (lf 4362575901) (lf 4362575901)) (lf 7852597349) (lf 6641512492847125954576))) (node (node (node (lf 13221568645) (lf 7895981168451274506268) (lf 13221568645) (lf 13221568645)) (node (lf 12148056197) (lf 16846274670) (lf 12148056197) (lf 12148056197)) (node (lf 4899512329) (lf 9445480645749396258838) (lf 4899512329) (lf 4899512329)) (lf 16577880243)) (node (node (lf 1946296333) (lf 1409068) (lf 1946296333) (lf 1946296333)) (node (lf 1433647) (lf 138004682096696) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 140750776959046) (lf 14430134419) (lf 14430134419)) (lf 3162383)) (node (node (lf 936845489248256136) (lf 1130485978969063432) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1098981675319574676) (lf 7674521149379438624776) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 9224371956932425629850) (lf 3293511)) (node (node (lf 7895918115861830975622) (lf 1130538755930636302) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228309023) (lf 82472901722126) (lf 4228309023) (lf 4228309023)) (lf 16443547813) (lf 7822131135164449013776))) (node (node (node (lf 4764917767) (lf 105563585773596) (lf 4764917767) (lf 4764917767)) (node (lf 11879637157) (lf 1044925283906158628) (lf 11879637157) (lf 11879637157)) (node (lf 128107132035209) (lf 11006312484) (lf 128107132035209) (lf 128107132035209)) (lf 2023543)) (node (node (lf 1171471) (lf 109962840309806) (lf 1171471) (lf 1171471)) (node (lf 8781442908838841073806) (lf 1153029267149291588) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1098995421161226388) (lf 7305793448880598712356) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3490079)) (node (node (lf 46732801187861) (lf 1130538755527983112) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107986125593821334) (lf 9445471630853560107016) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 6376054815) (lf 3309923)) (node (node (lf 84122774184073) (lf 1130517865612050452) (lf 84122774184073) (lf 84122774184073)) (node (lf 11806492703664705601592) (lf 7674593210272011567118) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 15638257863) (lf 98965710602256))) (node (node (node (lf 40133852274697) (lf 95668115193886) (lf 40133852274697) (lf 40133852274697)) (node (lf 3154485291) (lf 1044926383417786406) (lf 3154485291) (lf 3154485291)) (node (lf 14027415751) (lf 140748629475366) (lf 14027415751) (lf 14027415751)) (lf 16510779624)) (node (node (lf 11745222795) (lf 1474612) (lf 11745222795) (lf 11745222795)) (node (lf 106114751783057) (lf 1130538760359821392) (lf 106114751783057) (lf 106114751783057)) (node (lf 1108007568553853078) (lf 7674728336952530599984) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3359023)) (node (node (lf 117108525670533) (lf 1044920335097200652) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548443) (lf 9002947931467330224136) (lf 1548443) (lf 1548443)) (lf 1153045214564942032) (lf 3277175)) (node (node (lf 10478164998020038606868) (lf 1130511268676403222) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 125908377182341) (lf 134150351650836) (lf 125908377182341) (lf 125908377182341)) (lf 1908967) (lf 6420169582758764707864)))) (node (node (node (node (lf 872488965) (lf 109961363914776) (lf 872488965) (lf 872488965)) (node (lf 8191210140077751713934) (lf 2056248) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729259987013) (lf 91269531746326) (lf 57729259987013) (lf 57729259987013)) (lf 15906668716)) (node (node (lf 13490135177) (lf 100067101294636) (lf 13490135177) (lf 13490135177)) (node (lf 130304007577765) (lf 1071953478740197424) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436416017) (lf 114362363281476) (lf 5436416017) (lf 5436416017)) (lf 3260675)) (node (node (lf 79724190736521) (lf 1572928) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325255864357) (lf 7231754255613330292744) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810635) (lf 9445624786226239815748) (lf 1810635) (lf 1810635)) (lf 3473729)) (node (node (lf 118208171548823) (lf 891797947900542990) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953559221) (lf 140746884644876) (lf 12953559221) (lf 12953559221)) (lf 7315693605) (lf 6346382602065745772560))) (node (node (node (lf 11074183301) (lf 6715398554930970476572) (lf 11074183301) (lf 11074183301)) (node (lf 1026919682631049348) (lf 16846340214) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729796874249) (lf 9076590800270807924758) (lf 57729796874249) (lf 57729796874249)) (lf 64329148440629)) (node (node (lf 95117487743115) (lf 7084369475098456277038) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026184060943) (lf 1130512371275055172) (lf 61026184060943) (lf 61026184060943)) (node (lf 5704818709) (lf 134154378182736) (lf 5704818709) (lf 5704818709)) (lf 3522833)) (node (node (lf 12013707411) (lf 1130494775062216712) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 96766150443016) (lf 31339772698647) (lf 31339772698647)) (lf 6510321693) (lf 3457357)) (node (node (lf 7896026205551422750854) (lf 1130493676355878932) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516127) (lf 96766553096206) (lf 516127) (lf 516127)) (lf 7449944167) (lf 6715389541134645952528))) (node (node (node (lf 11208302727) (lf 109961632350236) (lf 11208302727) (lf 11208302727)) (node (lf 15637815463) (lf 1107975678689460260) (lf 15637815463) (lf 15637815463)) (node (lf 1044949476249747592) (lf 127554355527716) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 13798700558169410289718)) (node (node (lf 9961448974183116652550) (lf 117659421818926) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1450033) (lf 1130531063107223622) (lf 1450033) (lf 1450033)) (node (lf 5839052823) (lf 9445624768634053771300) (lf 5839052823) (lf 5839052823)) (lf 3227941)) (node (node (lf 99516071190675) (lf 10403020812) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953558553) (lf 936823494652919816) (lf 35737953558553) (lf 35737953558553)) (lf 15101321375) (lf 3260777)) (node (node (lf 84122707067016) (lf 1130537656821645332) (lf 84122707067016) (lf 84122707067016)) (node (lf 141300197744817) (lf 9002947934765865107470) (lf 141300197744817) (lf 141300197744817)) (lf 16040911015) (lf 100065222246416))) (node (node (node (lf 9740205143286557491204) (lf 105563719991326) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11745452171) (lf 1130534359494672422) (lf 11745452171) (lf 11745452171)) (node (lf 16040730823) (lf 114361021104176) (lf 16040730823) (lf 16040730823)) (lf 2056427)) (node (node (lf 11745353871) (lf 105565330604086) (lf 11745353871) (lf 11745353871)) (node (lf 12953460881) (lf 1099005862830047336) (lf 12953460881) (lf 12953460881)) (node (lf 5839167513) (lf 8560181059691454447664) (lf 5839167513) (lf 5839167513)) (lf 3244337)) (node (node (lf 7822230220957885309074) (lf 1107970729880502284) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564827) (lf 9445372553860781031436) (lf 1564827) (lf 1564827)) (lf 942181) (lf 3219847)) (node (node (lf 121506572181645) (lf 1130517865746268182) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026937276696404100) (lf 7231871355800711905300) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1925227) (lf 6420178589958019465240))))) (node (node (node (node (node (lf 155653) (lf 94568200896536) (lf 155653) (lf 155653)) (node (lf 8117414155484147122316) (lf 1130534358420930582) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1468229558448218118) (lf 7305703368091958116372) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 16040943819)) (node (node (lf 10268778631) (lf 116558836432926) (lf 10268778631) (lf 10268778631)) (node (lf 26941055131661) (lf 138000520904752) (lf 26941055131661) (lf 26941055131661)) (node (lf 13624729743) (lf 135251742343216) (lf 13624729743) (lf 13624729743)) (lf 1720445433782452286)) (node (node (lf 44531361898509) (lf 116560447045686) (lf 44531361898509) (lf 44531361898509)) (node (lf 12282405043) (lf 1130537662727225452) (lf 12282405043) (lf 12282405043)) (node (lf 6510256153) (lf 9445831940813982957616) (lf 6510256153) (lf 6510256153)) (lf 3211577)) (node (node (lf 30238650343447) (lf 1130485979371716622) (lf 30238650343447) (lf 30238650343447)) (node (lf 1400987) (lf 9445408582657800060940) (lf 1400987) (lf 1400987)) (lf 1990885) (lf 3441023))) (node (node (node (lf 2483134469) (lf 1245208) (lf 2483134469) (lf 2483134469)) (node (lf 1315106070263595045) (lf 13959913552) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 7047028807) (lf 114359276273686) (lf 7047028807) (lf 7047028807)) (lf 131407344877742)) (node (node (lf 13624254603) (lf 109962706092076) (lf 13624254603) (lf 13624254603)) (node (lf 130303739076749) (lf 108862053597240) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206673) (lf 135253084520516) (lf 15101206673) (lf 15101206673)) (lf 3547567)) (node (node (lf 114910844559503) (lf 1638472) (lf 114910844559503) (lf 114910844559503)) (node (lf 99517816152213) (lf 9445363544462503018504) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056415) (lf 9076843027138708570180) (lf 2056415) (lf 2056415)) (lf 3195205)) (node (node (lf 118208171532435) (lf 1130531059349127182) (lf 118208171532435) (lf 118208171532435)) (node (lf 12684992669) (lf 9445525676248111906828) (lf 12684992669) (lf 12684992669)) (lf 16443580645) (lf 85771570872336))) (node (node (node (lf 1543577607) (lf 7379508363183486566428) (lf 1543577607) (lf 1543577607)) (node (lf 1324114369164140550) (lf 792723704772952100) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 110514274869385) (lf 8560172038198548529174) (lf 110514274869385) (lf 110514274869385)) (lf 1675403389523623988)) (node (node (lf 95118293049477) (lf 100067235512366) (lf 95118293049477) (lf 95118293049477)) (node (lf 91276186993368266130636814) (lf 1130533261996294212) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 134704470319253) (lf 135255768875116) (lf 134704470319253) (lf 134704470319253)) (lf 3391773)) (node (node (lf 1220629) (lf 1130512367248523272) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 127552476479496) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 15101304989) (lf 3408225)) (node (node (lf 31337759301641) (lf 85222083723284) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819292319) (lf 127552879132686) (lf 12819292319) (lf 12819292319)) (lf 7449927751) (lf 94567664025616))) (node (node (node (lf 11208417415) (lf 117658213859356) (lf 11208417415) (lf 11208417415)) (node (lf 15637815433) (lf 137999849816102) (lf 15637815433) (lf 15637815433)) (node (lf 7315529797) (lf 96768163708966) (lf 7315529797) (lf 7315529797)) (lf 16577650871)) (node (node (lf 96216999387271) (lf 100067638165556) (lf 96216999387271) (lf 96216999387271)) (node (lf 1369121227842879504) (lf 1130537660177088582) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 135804116164759) (lf 9445615762534310641702) (lf 135804116164759) (lf 135804116164759)) (lf 3211559)) (node (node (lf 86321931657349) (lf 85221546852364) (lf 86321931657349) (lf 86321931657349)) (node (lf 516157) (lf 8707745983091911983112) (lf 516157) (lf 516157)) (lf 8657838161) (lf 3285391)) (node (node (lf 253979) (lf 1130493676490096662) (lf 253979) (lf 253979)) (node (lf 140750441922736) (lf 90169885884436) (lf 140750441922736) (lf 140750441922736)) (lf 1908841) (lf 109960827043856)))) (node (node (node (node (lf 1138821) (lf 7379508360984463310872) (lf 1138821) (lf 1138821)) (node (lf 10551960982613777399822) (lf 11007123492) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 118210990497927) (lf 7674728321559367811092) (lf 118210990497927) (lf 118210990497927)) (lf 7315742765)) (node (node (lf 9731907717) (lf 95669054717996) (lf 9731907717) (lf 9731907717)) (node (lf 59926672416781) (lf 1130512369932877872) (lf 59926672416781) (lf 59926672416781)) (node (lf 999913480043151502) (lf 13959299128) (lf 999913480043151502) (lf 999913480043151502)) (lf 17248821441)) (node (node (lf 26939175837705) (lf 109964048269376) (lf 26939175837705) (lf 26939175837705)) (node (lf 16308953267) (lf 1130538762775740532) (lf 16308953267) (lf 16308953267)) (node (lf 1549285556453179416) (lf 1062957271447273528) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 3440955)) (node (node (lf 84023517438318590189256710) (lf 747682759824424974) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1548349) (lf 107761535320076) (lf 1548349) (lf 1548349)) (lf 133056612319460) (lf 5756068777307456864272))) (node (node (node (lf 9463472261) (lf 6641602571436743295004) (lf 9463472261) (lf 9463472261)) (node (lf 12148121765) (lf 15838961772) (lf 12148121765) (lf 12148121765)) (node (lf 57729796874309) (lf 140747555733526) (lf 57729796874309) (lf 57729796874309)) (lf 16443662547)) (node (node (lf 1155085) (lf 116559775957036) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486540) (lf 138004279394360) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430150867) (lf 129755660517446) (lf 14430150867) (lf 14430150867)) (lf 3260681)) (node (node (lf 792713258540826760) (lf 1835104) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 134702322458773) (lf 82472499068936) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728667) (lf 9445831952908610863174) (lf 1728667) (lf 1728667)) (lf 3211591)) (node (node (lf 118209782210711) (lf 1098963530759962638) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592287) (lf 8707800028486463782924) (lf 4362592287) (lf 4362592287)) (lf 15906676933) (lf 6715326490739862650896))) (node (node (node (lf 2617368583) (lf 100066027552796) (lf 2617368583) (lf 2617368583)) (node (lf 100617059360903) (lf 1130511269615927332) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107132035269) (lf 9445669796933746163734) (lf 128107132035269) (lf 128107132035269)) (lf 16443547829)) (node (node (lf 774704907479523466) (lf 105564793733166) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 131403384938639) (lf 1130537660042870852) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653364932) (lf 140753863966836) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3408159)) (node (node (lf 46732801155093) (lf 1130533257969762312) (lf 46732801155093) (lf 46732801155093)) (node (lf 855784546461073558) (lf 135249057988616) (lf 855784546461073558) (lf 855784546461073558)) (lf 794719) (lf 3539297)) (node (node (lf 1677893641) (lf 891797948303196180) (lf 1677893641) (lf 1677893641)) (node (lf 70922862534705) (lf 135249460641806) (lf 70922862534705) (lf 70922862534705)) (lf 6912794663) (lf 7895990169053459496976))) (node (node (node (lf 1122313) (lf 94568603549726) (lf 1122313) (lf 1122313)) (node (lf 127554490237064) (lf 1130512369261789222) (lf 127554490237064) (lf 127554490237064)) (node (lf 12249052440094292082700) (lf 114360350015526) (lf 12249052440094292082700) (lf 12249052440094292082700)) (lf 17249001705)) (node (node (lf 11745239183) (lf 109963242962996) (lf 11745239183) (lf 11745239183)) (node (lf 97318524526737) (lf 1130533262801600592) (lf 97318524526737) (lf 97318524526737)) (node (lf 999917328870719638) (lf 882802288551723056) (lf 999917328870719638) (lf 999917328870719638)) (lf 3326247)) (node (node (lf 117108257235077) (lf 891797947766325260) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564861) (lf 9445624753240890982408) (lf 1564861) (lf 1564861)) (lf 1153045214564942032) (lf 3277173)) (node (node (lf 1269899) (lf 1130500273559961622) (lf 1269899) (lf 1269899)) (node (lf 11953940565910847266820) (lf 108861583835156) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 197919140266056) (lf 117657408552976)))) (node (node (node (node (lf 1204363) (lf 100065759117336) (lf 1204363) (lf 1204363)) (node (lf 999886538786652302) (lf 11812429872) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1646665) (lf 8560226080294565445652) (lf 1646665) (lf 1646665)) (lf 130307833233580)) (node (node (lf 10268844169) (lf 7822239236948668891180) (lf 10268844169) (lf 10268844169)) (node (lf 90673421238059478307651596) (lf 1130531061630828592) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1071978770662473870) (lf 16509747256) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 3195139)) (node (node (lf 10035389073414974177288) (lf 116561118134336) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 31339638579221) (lf 76974940848136) (lf 31339638579221) (lf 31339638579221)) (node (lf 778267) (lf 1062963868517138488) (lf 778267) (lf 778267)) (lf 3350935)) (node (node (lf 118207768879251) (lf 137998239203342) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094074925) (lf 129751768203276) (lf 4094074925) (lf 4094074925)) (lf 7047258181) (lf 7379382255796850196496))) (node (node (node (lf 10000375941) (lf 94568469331996) (lf 10000375941) (lf 10000375941)) (node (lf 15369412773) (lf 16846323828) (lf 15369412773) (lf 15369412773)) (node (lf 57729259970569) (lf 792716001547780118) (lf 57729259970569) (lf 57729259970569)) (lf 16309182643)) (node (node (lf 3020038157) (lf 7822230230848925761582) (lf 3020038157) (lf 3020038157)) (node (lf 61026184060971) (lf 138005084799032) (lf 61026184060971) (lf 61026184060971)) (node (lf 1089988771796639890) (lf 127557308317776) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 3244303)) (node (node (lf 936845489248239752) (lf 10402988040) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1098977826827436180) (lf 9445408580458776805384) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1810525) (lf 3342663)) (node (node (lf 7896026205551489900690) (lf 10403086356) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 516151) (lf 9445408583757311688718) (lf 516151) (lf 516151)) (lf 15369543845) (lf 86871082516496))) (node (node (node (lf 4765048839) (lf 105563585773596) (lf 4765048839) (lf 4765048839)) (node (lf 11208532105) (lf 1071946881670430756) (lf 11208532105) (lf 11208532105)) (node (lf 1044949476249747652) (lf 107763145932836) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7986896983)) (node (node (lf 17043571204107) (lf 7896161322331974303790) (lf 17043571204107) (lf 17043571204107)) (node (lf 8781505959783715651726) (lf 936857584546742342) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1098999269653250196) (lf 8560172045895129923620) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3522847)) (node (node (lf 46732801122309) (lf 698136016963354636) (lf 46732801122309) (lf 46732801122309)) (node (lf 1107989974220062870) (lf 7305658325498614562824) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 778271) (lf 3342691)) (node (node (lf 84122707067016) (lf 1130533258775068692) (lf 84122707067016) (lf 84122707067016)) (node (lf 11806492703664705601584) (lf 9445480641351349747726) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 15638257831) (lf 98965710602256))) (node (node (node (lf 9739988966106397196292) (lf 98966650126366) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745468587) (lf 1130531060959739942) (lf 11745468587) (lf 11745468587)) (node (lf 16040730827) (lf 11811618864) (lf 16040730827) (lf 16040730827)) (lf 17181884648)) (node (node (lf 96217938911367) (lf 7379562420672666271798) (lf 96217938911367) (lf 96217938911367)) (node (lf 12953460909) (lf 1130533264412213352) (lf 12953460909) (lf 12953460909)) (node (lf 9076798001593970114710) (lf 8560172052492199690288) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3457327)) (node (node (lf 117110136348821) (lf 1130531059214909452) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056381) (lf 9445669789237164769288) (lf 2056381) (lf 2056381)) (lf 140752589668560) (lf 3342711)) (node (node (lf 10478164998020038606860) (lf 891797948437413910) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 125358554284229) (lf 135249863294996) (lf 125358554284229) (lf 125358554284229)) (lf 15638241481) (lf 7379400274593406222360)))) (node (node (node (node (lf 1409359877) (lf 116558433779736) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 13154607172) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 96767089967126) (lf 40136939708425) (lf 40136939708425)) (lf 1957999)) (node (node (lf 7379382255801213173892) (lf 7822284272944942678060) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103915728511117) (lf 1130537658700693552) (lf 103915728511117) (lf 103915728511117)) (node (lf 6510223377) (lf 127556503011396) (lf 6510223377) (lf 6510223377)) (lf 3285391)) (node (node (lf 97316511015053) (lf 116561655005256) (lf 97316511015053) (lf 97316511015053)) (node (lf 64325255864341) (lf 7305541231908302716936) (lf 64325255864341) (lf 64325255864341)) (node (lf 2056413) (lf 8560226106682844512324) (lf 2056413) (lf 2056413)) (lf 3506497)) (node (node (lf 100615582834823) (lf 1130512367651176462) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953559213) (lf 9445471633052583362572) (lf 12953559213) (lf 12953559213)) (lf 7852564549) (lf 6420169578360718196752))) (node (node (node (lf 13221666949) (lf 7084333436405832597532) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 17181139072) (lf 1368103) (lf 1368103)) (node (lf 7047028745) (lf 9445525681745670045718) (lf 7047028745) (lf 7047028745)) (lf 64328208916533)) (node (node (lf 95118293049483) (lf 7379517380278345973806) (lf 95118293049483) (lf 95118293049483)) (node (lf 25841409253391) (lf 936856485035114564) (lf 25841409253391) (lf 25841409253391)) (node (lf 7852433429) (lf 135253889826896) (lf 7852433429) (lf 7852433429)) (lf 3277077)) (node (node (lf 14161191059) (lf 792718755695558664) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508519) (lf 9127264264) (lf 65424767508519) (lf 65424767508519)) (lf 761941) (lf 3211609)) (node (node (lf 1253401) (lf 747682760227078164) (lf 1253401) (lf 1253401)) (node (lf 12953575607) (lf 9529917454) (lf 12953575607) (lf 12953575607)) (lf 7986815079) (lf 7084324422609508073488))) (node (node (node (lf 13355786375) (lf 7896161312436369653788) (lf 13355786375) (lf 13355786375)) (node (lf 15637733513) (lf 1153011674963247140) (lf 15637733513) (lf 15637733513)) (node (lf 1044949476249731208) (lf 129753378816036) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16577880279)) (node (node (lf 87420906365067) (lf 117659421818926) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737416622125) (lf 1130533262130511942) (lf 35737416622125) (lf 35737416622125)) (node (lf 7986667543) (lf 882796790993584166) (lf 7986667543) (lf 7986667543)) (lf 3260709)) (node (node (lf 117108257235091) (lf 738675560435449868) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953542169) (lf 1152996279987929096) (lf 35737953542169) (lf 35737953542169)) (lf 1827031) (lf 3309929)) (node (node (lf 10268885128) (lf 1130538756333289492) (lf 10268885128) (lf 10268885128)) (node (lf 106115624304816) (lf 9076734911060837531662) (lf 106115624304816) (lf 106115624304816)) (lf 16577781959) (lf 7822284257551779889168))) (node (node (node (lf 9740205143287027277830) (lf 105563719991326) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15772016811) (lf 1098969578946330662) (lf 15772016811) (lf 15772016811)) (node (lf 14027382927) (lf 127555160834096) (lf 14027382927) (lf 14027382927)) (lf 8658018415)) (node (node (lf 6420178585566483398790) (lf 105565330604086) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 864788446912544912) (lf 1130537662458789992) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510272585) (lf 9076689893756261417008) (lf 6510272585) (lf 6510272585)) (lf 3391797)) (node (node (lf 7822230218758660702340) (lf 1130538755796418572) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2056383) (lf 5534689831825006821388) (lf 2056383) (lf 2056383)) (lf 942183) (lf 3416479)) (node (node (lf 846763051944411276) (lf 1044920335768289302) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125358554259588) (lf 9002758786880050085908) (lf 125358554259588) (lf 125358554259588)) (lf 7449976939) (lf 86871619387416))))) (node (node (node (node (node (lf 155659) (lf 94568200896536) (lf 155659) (lf 155659)) (node (lf 10551816850382935736334) (lf 1130537656955863062) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12027736550504451858438) (lf 882786895388934164) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 16040943787)) (node (node (lf 110511187370119) (lf 117658348077086) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926403964965) (lf 882802294390292528) (lf 59926403964965) (lf 59926403964965)) (node (lf 14966907023) (lf 140749300564016) (lf 14966907023) (lf 14966907023)) (lf 1720439936224313406)) (node (node (lf 26939175854089) (lf 117659958689846) (lf 26939175854089) (lf 26939175854089)) (node (lf 12148170899) (lf 1099009161364930670) (lf 12148170899) (lf 12148170899)) (node (lf 5704851481) (lf 891820483057057848) (lf 5704851481) (lf 5704851481)) (lf 3277113)) (node (node (lf 47830836387863) (lf 10403037198) (lf 47830836387863) (lf 47830836387863)) (node (lf 2056363) (lf 90169349013516) (lf 2056363) (lf 2056363)) (lf 1925351) (lf 3473791))) (node (node (node (lf 2483200005) (lf 86871887822876) (lf 2483200005) (lf 2483200005)) (node (lf 1315106069726666756) (lf 16846028880) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 4899528713) (lf 127553416003606) (lf 4899528713) (lf 4899528713)) (lf 7986913395)) (node (node (lf 11476787339) (lf 109962706092076) (lf 11476787339) (lf 11476787339)) (node (lf 6936768500368374268044) (lf 138001997414456) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123159329702032) (lf 140750642741316) (lf 123159329702032) (lf 123159329702032)) (lf 3178761)) (node (node (lf 114908697043081) (lf 117661971955796) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702322573461) (lf 78074452492296) (lf 134702322573461) (lf 134702322573461)) (node (lf 1826971) (lf 9445831951809099235396) (lf 1826971) (lf 1826971)) (lf 3293509)) (node (node (lf 118209782145171) (lf 1130533258372415502) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564735) (lf 882782497342423052) (lf 1564735) (lf 1564735)) (lf 15638241477) (lf 85771570872336))) (node (node (node (lf 2617319431) (lf 98966515908636) (lf 2617319431) (lf 2617319431)) (node (lf 12282355879) (lf 90170355810340) (lf 12282355879) (lf 12282355879)) (node (lf 128107132035271) (lf 9445615753738217619478) (lf 128107132035271) (lf 128107132035271)) (lf 16443662549)) (node (node (lf 6346382602072256233604) (lf 7379562416274619760686) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91277957943850287122169870) (lf 1071964473856475204) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134705007206597) (lf 135255903092846) (lf 134705007206597) (lf 134705007206597)) (lf 3473693)) (node (node (lf 29139004465171) (lf 936833943771676680) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730989123407855638) (lf 129751499767816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 14832803997) (lf 3473761)) (node (node (lf 1677910025) (lf 137998641856532) (lf 1677910025) (lf 1677910025)) (node (lf 12819226783) (lf 129751902421006) (lf 12819226783) (lf 12819226783)) (lf 7449927719) (lf 6715398548333900709904))) (node (node (node (lf 13355901063) (lf 1277980) (lf 13355901063) (lf 13355901063)) (node (lf 96768164659336) (lf 882796796832153638) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436383245) (lf 11140530214) (lf 5436383245) (lf 5436383245)) (lf 1112522164304265398)) (node (node (lf 9731956871) (lf 7896071253637961613364) (lf 9731956871) (lf 9731956871)) (node (lf 1369129474381430800) (lf 1130538759688732742) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 135804653068487) (lf 9445624769733565399078) (lf 135804653068487) (lf 135804653068487)) (lf 3227943)) (node (node (lf 99516339658901) (lf 137998104985612) (lf 99516339658901) (lf 99516339658901)) (node (lf 499763) (lf 9445615746041636225032) (lf 499763) (lf 499763)) (lf 12987084341976450695248) (lf 3482023)) (node (node (lf 1286299) (lf 747682760361295894) (lf 1286299) (lf 1286299)) (node (lf 140750441906352) (lf 91269397528596) (lf 140750441906352) (lf 140750441906352)) (lf 197919140266084) (lf 109960827043856)))) (node (node (node (node (lf 1204357) (lf 7822230218754297856024) (lf 1204357) (lf 1204357)) (node (lf 105014031999119) (lf 16845668388) (lf 105014031999119) (lf 105014031999119)) (node (lf 15503909063) (lf 8560172037099036901396) (lf 15503909063) (lf 15503909063)) (lf 7315693613)) (node (node (lf 10268778629) (lf 7084360466799689891884) (lf 10268778629) (lf 10268778629)) (node (lf 59927477723173) (lf 936845489918836784) (lf 59927477723173) (lf 59927477723173)) (node (lf 1071971074081079438) (lf 15570108472) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 17248813248)) (node (node (lf 44531361882121) (lf 7896161332227578953792) (lf 44531361882121) (lf 44531361882121)) (node (lf 1089971177462849682) (lf 1153055655428358260) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 778333) (lf 1107993268392067128) (lf 778333) (lf 778333)) (lf 3473723)) (node (node (lf 84023517546404981246148614) (lf 1130494775464869902) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362575925) (lf 108861046964236) (lf 4362575925) (lf 4362575925)) (lf 1876069) (lf 5829855753602429288464))) (node (node (node (lf 10000343173) (lf 6715389547731715719196) (lf 10000343173) (lf 10000343173)) (node (lf 11611185285) (lf 16846258284) (lf 11611185285) (lf 11611185285)) (node (lf 44535120437257) (lf 9445471638550141501462) (lf 44535120437257) (lf 44535120437257)) (lf 16443662515)) (node (node (lf 1946263563) (lf 117659287601196) (lf 1946263563) (lf 1946263563)) (node (lf 8707709974640019669132) (lf 138004547862584) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916691) (lf 134153707094086) (lf 14295916691) (lf 14295916691)) (lf 3293449)) (node (node (lf 936828446616682632) (lf 1130480481410842632) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 846776247694688404) (lf 6124994647185017716744) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2056395) (lf 9445831958406169002064) (lf 2056395) (lf 2056395)) (lf 3227975)) (node (node (lf 118209782145159) (lf 1130537656418992142) (lf 118209782145159) (lf 118209782145159)) (node (lf 532543) (lf 9445669791436188024844) (lf 532543) (lf 532543)) (lf 15906676901) (lf 7084261372214724771856))) (node (node (node (lf 4764852231) (lf 7822284264148849655836) (lf 4764852231) (lf 4764852231)) (node (lf 127005875364007) (lf 891802896575283236) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455598217) (lf 9445831926520331796502) (lf 114912455598217) (lf 114912455598217)) (lf 16443416757)) (node (node (lf 774704907278172292) (lf 105564793733166) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7010555477762724118670) (lf 1107993270875504708) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 990909030104334484) (lf 140753998184566) (lf 990909030104334484) (lf 990909030104334484)) (lf 3440927)) (node (node (lf 29139004465157) (lf 1130534357481406472) (lf 29139004465157) (lf 29139004465157)) (node (lf 1107989974220161190) (lf 140746616209416) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 6510338079) (lf 3162467)) (node (node (lf 3825410069) (lf 1130512368053829652) (lf 3825410069) (lf 3825410069)) (node (lf 11806208975238779568176) (lf 140747018862606) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16040927463) (lf 95667175669776))) (node (node (node (lf 13745036271623) (lf 94568603549726) (lf 13745036271623) (lf 13745036271623)) (node (lf 127555161342088) (lf 936839992360697894) (lf 127555161342088) (lf 127555161342088)) (node (lf 12249124497688330010636) (lf 130853024677926) (lf 12249124497688330010636) (lf 12249124497688330010636)) (lf 17248985321)) (node (node (lf 96217938911371) (lf 116560312827956) (lf 96217938911371) (lf 96217938911371)) (node (lf 12953460911) (lf 1071971070926241872) (lf 12953460911) (lf 12953460911)) (node (lf 1108007568553951382) (lf 891809487940681776) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3375405)) (node (node (lf 117110136316053) (lf 1130512367516958732) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548467) (lf 8560226073697495678984) (lf 1548467) (lf 1548467)) (lf 123709958095056) (lf 3162487)) (node (node (lf 10478020865789331144716) (lf 137998776074262) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 117111478853765) (lf 127553281785876) (lf 117111478853765) (lf 117111478853765)) (lf 197919140249672) (lf 123154966773776)))) (node (node (node (node (lf 80273610948740) (lf 105563317338136) (lf 80273610948740) (lf 80273610948740)) (node (lf 999903581552459926) (lf 16845766704) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 44535120453701) (lf 9445669795834234535956) (lf 44535120453701) (lf 44535120453701)) (lf 15906717868)) (node (node (lf 110511187435657) (lf 7896026213243641315372) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390292621) (lf 1062946279485440048) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 17180917816) (lf 1712209) (lf 1712209)) (lf 3219847)) (node (node (lf 10035389090457605750796) (lf 117660629778496) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 33538930286629) (lf 6124949611188743929864) (lf 33538930286629) (lf 33538930286629)) (node (lf 1827037) (lf 7674737355146901635140) (lf 1827037) (lf 1827037)) (lf 3375425)) (node (node (lf 87421443301511) (lf 882790748645785614) (lf 87421443301511) (lf 87421443301511)) (node (lf 4094074909) (lf 134149814779916) (lf 4094074909) (lf 4094074909)) (lf 7047258149) (lf 83572547584016))) (node (node (node (lf 11074117765) (lf 94568469331996) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499013) (lf 16509747227) (lf 99517413499013) (lf 99517413499013)) (node (lf 7047094345) (lf 7231916392896497319958) (lf 7047094345) (lf 7047094345)) (lf 9224480056519836713138)) (node (node (lf 3020136461) (lf 98967723868206) (lf 3020136461) (lf 3020136461)) (node (lf 26941189316623) (lf 138005219033144) (lf 26941189316623) (lf 26941189316623)) (node (lf 1744981) (lf 129756331606096) (lf 1744981) (lf 1744981)) (lf 3408145)) (node (node (lf 1543675923) (lf 16845438984) (lf 1543675923) (lf 1543675923)) (node (lf 1098981675319459988) (lf 90169080578056) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 6510321749) (lf 3408201)) (node (node (lf 7896026202252887867526) (lf 16845537300) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228243487) (lf 90169483231246) (lf 4228243487) (lf 4228243487)) (lf 9003074085041038983332) (lf 86871082516496))) (node (node (node (lf 9597689991) (lf 7822320292945868685340) (lf 9597689991) (lf 9597689991)) (node (lf 15637733541) (lf 1098968479434702884) (lf 15637733541) (lf 15637733541)) (node (lf 936859236700815496) (lf 108862657576996) (lf 936859236700815496) (lf 936859236700815496)) (lf 7986896951)) (node (node (lf 25840603766799) (lf 116559910174766) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781505959783715618958) (lf 1130517868967493702) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1761367) (lf 9445615761434799013924) (lf 1761367) (lf 1761367)) (lf 3178789)) (node (node (lf 83418980840614172431630340) (lf 1130484879725854732) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953558581) (lf 9445480638052814864392) (lf 35737953558581) (lf 35737953558581)) (lf 15101321431) (lf 3178857)) (node (node (lf 84122707067016) (lf 1071941933398343700) (lf 84122707067016) (lf 84122707067016)) (node (lf 11806492703664705568816) (lf 936826793187803150) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 16577847527) (lf 7379517363785671557136))) (node (node (node (lf 79791760533807327459983364) (lf 100066161770526) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11611234443) (lf 1130533259983028262) (lf 11611234443) (lf 11611234443)) (node (lf 14027415695) (lf 107763951239216) (lf 14027415695) (lf 14027415695)) (lf 17181868264)) (node (node (lf 10671480967) (lf 7822284278442500816950) (lf 10671480967) (lf 10671480967)) (node (lf 11879686289) (lf 1071984265065775208) (lf 11879686289) (lf 11879686289)) (node (lf 6510272597) (lf 8707746005082144538672) (lf 6510272597) (lf 6510272597)) (lf 3178801)) (node (node (lf 6641530511650192507012) (lf 1071941932861472780) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564851) (lf 9445831918823750402056) (lf 1564851) (lf 1564851)) (lf 140752589652176) (lf 3449251)) (node (node (lf 85837127663780156267462668) (lf 1130512368188047382) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 116561655931012) (lf 140747421515796) (lf 116561655931012) (lf 116561655931012)) (lf 1908965) (lf 85772107743256)))) (node (node (node (node (lf 2483101701) (lf 116558433779736) (lf 2483101701) (lf 2483101701)) (node (lf 29140078338053) (lf 16845930564) (lf 29140078338053) (lf 29140078338053)) (node (lf 5436416071) (lf 10066788374) (lf 5436416071) (lf 5436416071)) (lf 1648378493627318318)) (node (node (lf 1138699) (lf 7896071249239915102252) (lf 1138699) (lf 1138699)) (node (lf 130304812916909) (lf 1130538758212337712) (lf 130304812916909) (lf 130304812916909)) (node (lf 53331750363153) (lf 129755526299716) (lf 53331750363153) (lf 53331750363153)) (lf 3293443)) (node (node (lf 114908697059469) (lf 116561655005256) (lf 114908697059469) (lf 114908697059469)) (node (lf 64324987297813) (lf 7674476113383164837896) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810587) (lf 9002947964452679057476) (lf 1810587) (lf 1810587)) (lf 3522881)) (node (node (lf 118207768879239) (lf 936833944174329870) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953559197) (lf 9445480640251838119948) (lf 12953559197) (lf 12953559197)) (lf 7852564517) (lf 6641530507245635469328))) (node (node (node (lf 13221798021) (lf 7895990175650529263644) (lf 13221798021) (lf 13221798021)) (node (lf 1324087980348203014) (lf 17181925504) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 99135754491495030974873608) (lf 882787994900561942) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 1675403390463279188)) (node (node (lf 86321394720901) (lf 7822239238048180518958) (lf 86321394720901) (lf 86321394720901)) (node (lf 61026049810471) (lf 1130517868833275972) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327135043605) (lf 140751448047696) (lf 64327135043605) (lf 64327135043605)) (lf 3162391)) (node (node (lf 12013723795) (lf 137997836550152) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508503) (lf 107761266884616) (lf 65424767508503) (lf 65424767508503)) (lf 6241820701) (lf 3277145)) (node (node (lf 13745439023113) (lf 1130494775867523092) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575599) (lf 107761669537806) (lf 12953575599) (lf 12953575599)) (lf 7047274567) (lf 7379472327789397770256))) (node (node (node (lf 10134610055) (lf 116558702215196) (lf 10134610055) (lf 10134610055)) (node (lf 11879620745) (lf 1153059504323035172) (lf 11879620745) (lf 11879620745)) (node (lf 1925323) (lf 134151425392676) (lf 1925323) (lf 1925323)) (lf 16577880247)) (node (node (lf 96216999387275) (lf 123156980039726) (lf 96216999387275) (lf 96216999387275)) (node (lf 26941189365777) (lf 1071965573368102982) (lf 26941189365777) (lf 26941189365777)) (node (lf 65426780905495) (lf 7305793449980110340134) (lf 65426780905495) (lf 65426780905495)) (lf 3309861)) (node (node (lf 99516339626131) (lf 747682759690207244) (lf 99516339626131) (lf 99516339626131)) (node (lf 1405154423445291032) (lf 7305793433487435923464) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 14967038111) (lf 3342697)) (node (node (lf 10268868744) (lf 1153006726691160084) (lf 10268868744) (lf 10268868744)) (node (lf 1153027620231151792) (lf 9445831922122285285390) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 16577781927) (lf 105562780467216))) (node (node (node (lf 9740205143287027277828) (lf 109961766567966) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 15771984011) (lf 1130537658029604902) (lf 15771984011) (lf 15771984011)) (node (lf 14966988943) (lf 129754184122416) (lf 14966988943) (lf 14966988943)) (lf 1720445434319454302)) (node (node (lf 1187857) (lf 109963377180726) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 1108013062084804712) (lf 1466419) (lf 1466419)) (node (lf 6510272537) (lf 8560226095687728234544) (lf 6510272537) (lf 6510272537)) (lf 3359031)) (node (node (lf 7822230220957683957892) (lf 698139315632504846) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466539) (lf 81373255860236) (lf 1466539) (lf 1466539)) (lf 1594336947366314084) (lf 3359103)) (node (node (lf 990878240020267148) (lf 1130531059885998102) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630279) (lf 9445480644649884631060) (lf 1630279) (lf 1630279)) (lf 16040960235) (lf 86871619387416))))))
set_option maxRecDepth 524288 in
private def p24965 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7245f04e33839e070c60f461b827205da30bc5430add160e30d85830c2d1bc63b386f09c6316fc2f54e2f8b6a08ea261c4c30a6538b62ff86249c57028c063421986e60db42ad82189c5303c400b4e27878a0f1c1284e258b6a08ec0ba83fc9c470f0c1a64e218b02160c3124e1f8d1a15d270ec7150ebd386e2d68d789c33170402a8e178bd61a4e34987569c2b009414882269c2704e40be4e11814603f2707c55d0a65383605180ca9c0b05847024e0b8bbe09422bbc5170aed38262ac856f0aef146c24545758aee145c2ba471386d61c843894e07868e1dde3c287018eee1c02702c54707ad380e15482b104ee03226c5c3c71b15080e0f382029c03028c0644dff83da079c0644dfd8ef61daa6fdc277002d375e0248dd69bf30cf41224df78d4e1a4e349872b080937d62e684049be701542034df18dba1db63b2876c9bdf0c141c54ded86e60e141534deb8bb616326f4c2451bcf355c3534de580ae2f1a6f1c0790db31b646f0c77b0d511bee3b886fa9bbf17a46eec2431bb7355c3ab4dd98ef21bda6ebc4051bab01e46e9c72b0ef21a9a4edcab50632276a318c58d0cf218c42994dd18dae373e3bc872a9b9b016404e462d8cf218b26e4c5590add18b631685329b770c642cb80270451363e2ca84310bd53576028833b048630961af86e30ef21c0a5e3c275014e03f25bccb790222040c5e14b7996f2042c5c840d1827205e2066c0cd001a0342288c49d022d11c61e28d5c88df07941d9818504150f9e2b383d50e921d2c38e421783d2085a0c0c46f0a2211c20bdc17b001e06021f2c3e706da0f923a7c03d07ed1a5e259847d09d91a5600486970d291c1e05280ca8dc3159c342869d8efe1d0a164c2eb1ae501c62d383f480df01140238049008603fc038806f021a1d3c3708bc1184631e463582c90d3a16e4383475b8b2e089a383c25b195600041298c570e0e322a34ec04104b632ac00082511916094c1a58c571962165c2de869c8dc3043c02280430dc2309423e8bb28dc3043c02480430dc21d6c5e18d8f19711d6e370804308fa11ec5e446e18e9e0434087806f00e203fc023804300021b8463d8bc318da0b2412d8cb504a616ec6468c590e0f165c34ec5eb0eb21d6c34b869d0db21c1c113836105060f2c17e46e1808e010c6dd86e1178e096c23e8bc48dc336ec3a7806f00e2011c0218dcd178e16ec2f280410bc236241a5847d1312261c5de8bcd0dc2104c239847909ae138c6e485329b9b36ec3a7806f00e2011c0218bc70592261c4c485e10b7617940208bbd0dc2104c239847909ae13a42718533179a37266e48361079619d42b5868e8dc311045df86e104a62eda263c35109de0c14256817e8983130426385329b9716ec2f64dc98e061c1c349869d0ede1d6c32d857b0bd536860008da09b8f0c341c54dc5888e370e2e984129b830c141a74dbf807a05f26decda70e0936763bc87568e7f1a7439f850c995b04e40db4c1b8eca1c1a3a7c10d008a011c0218041067232b43a78bb3183630741648d88995b0ce40868071008e0124021804100022f0463c8c6b059209442c085870b7217541298cab18ae165c2f587590d2e1b64113828305221854656474f821e011c021874f18da2f1e23e8bb88e9f0ce4086810f008601046c4874f18f60b245e1474f80820ce46c485e1021a043c03880470092010c6de8d9d0882104c2748d8d08fa11ec5e6825b05d22f245e2874f178e16b430d4dbd867201046c48071008636ec16582c904b6094c5e48bc50dc22eda6ddc10d021e01240218d8c9b7300fc00b4db7896e14326dac5ad07f936ce6d685ea8ec31de43b04db188e611e427185329b5f26ac4d485329b5b369c3ac4dab8b6a00fc1fc474f8b8616442fe85eb0eae1a4c3a786570afd36a639e8da78ef61b626d2c4bb1031368e01d832d02f91b862dd8595000217ac05a875f044e1a8e35186e0815707b40554da18b2a17ac6bd83ec9b2f1d9439f46d5845e005a16ac47d08f60b52352c6d50ace1a943a646cb9b2e1b2a6cfc61d05a936765df8c77059231a26cdc13903611ade2a286b69b330e941004d978f021d0a6cac17302c2005a6c9c15d02da005a100c547040136460b280169b1f12042448ca89b1b31ec5dd847d18f1362e2b081e901f608626c4c5e104a1360e0f38d828d7b1d9435e4d878ef61c926c2c6c50e89360e1cf82028e4f1c9c3a086de9b0317e422e4d7f833607726bec5f90ce935ee392877b0eb135e62ff86129aef0bbc1ee4d7584ea0b426b9c39d07b90b661bf82d89ae306840eb4d61875235826b7c7190d8b1df43624d6d845a0e841534d6b8e321bf63be86fc9ad30c146b3c27507420e2a6b2c3a302ce0f5a6b1c20303fe0e8c0be4d6186020d1a6afc16f03bd35760f48199042d356e2d883fa9ab31b5c6abc7790dc535563c583d10e3f1a9438f4d538d261d3c2bf4d518f0e1bd63b386f48de71e043794d4f8272005a6a6c1e90431352e25684d09a9308cc1364d478e2e35163c086ca9a871e24369c74b0da51dfe3c0877e9a830dbc1a74d3f87360f7269ec3a1055134ee2bf87570ef21d3a69cc77f0f021c5a35bc3a504050f66362877d0d6d08060f3816904010f5e0f3820086cb0f641b283d69a6f078c29d839303e534d60f2854f075a082a699c09b03bd34c630483850a65) (q (ReplayFast.packedGroup 6 0x7241b04ebd80a63af2397c3bd07bd187e0278e8505761cba2fdc5fb0c3d3cfe6bd85ec9e7b149c298848c9e770aec30f4f398b463aca79bc4cb07f93cd62c386109e6713340be4e5187823942719cee71c653b360288ecc9e63150c2674f0b9e163aea797cf2b0bd917be75d8d570bdd3cb62b1868e9e571d5c794cdcf1be939662ff8e589e4f165477c4f258b2617aa791c59d07d93c862ca877c8d331a6406d4f1f80663c762d383f89c8f0adc7234f1b878a084a78cc30702851a6635a86989e2f148c2b74f1587f20fdc2d884d08bdf1d5c2f6c5ef0af217b2789c55b0429306662b84db1831356e2658d5a9e2301746e14f0f949e29442994f0d8ac20852734c0591cd13c2e6ed8f069d77013475d4f098b82090a783c5950bd135066a083de850b0a1418a869a9e0b19dc31586749d47013c7514e739ce637d2781c5ad07f13bce09c8e689dd31484294848c9dc702e400b4edd8d1a0f92765c55b1a993ad62a281fe9c8f036c72382429d4737d42e682b71ce53a666e485591de91af635e80089cd306cc0db83c51ca315846a64e498bc2104a6cecdc90ab236726b1c4451de506d602f81b49ac317047244d31885239423c0c1e71ac51df62e08ee28ef3170476e47738b8a3b2a3b8c0470ee11da602a8e688ecf19ec6984765884a3ad23aac0431d751d4e0238e748e97014474c474980aa3a8a0f9c1e303e5081e0f28206841b079410641f583c607d20fbc1e303ed07be0f181ee83e3078c0f8474186ae3582105c1e5041508260f282088e4310c477446bb8e421aea38ac74b0e911a8638a86a08d631c54358469f8e821a7a399c7410e651cee3b3873a8d731d9c35c469b8efa1a6a39cc77d0e711bfe3c086fe8e1f1d943b946918ef21a42314c7690c5115fe3aa857e8e1b1d4c2bf436b8e1a0daa385c70f06d51a6e385836a80131a6c00446998d320022348c69100111a7e34f80088d431a840044e9f83ce3a7a742c04f1d0939de02a8e769d03109c7404e158b3638526fac0551be90b261df82c88d6f079c35b414383d6050a31bc6790c6d07f60f381fc83ff079c0ff420583ce0812304c67b0c1108560f48214843707a410d421383d2084a3b5c5dd0ed536260348d889e030dfc1bc834e9cc716fc73184009dff12b42754efd8322005a77dc4311dbd3be62e08edb04893bde193838a8563118429942ab85560dc41584ef58a361242779c0331de316c41fc4eef828a0762769c4311da53bb633284ee9dd7028406d4ee980523b4a773c5171b3b146c24646e38b7e1b8c6ce8e309ad316b47484711878635a2364c6c906d61d2c3884ee5862205f2395c51909d51b8e371872b048a101c19c84d7036d37766e582b91bb93b8e15c8dde9dc316fc3494edf8052363c6bd8ed28dc315343704edd80fe3b6e6ed85ea9db316542df8e169daf14a427a4ed58aba13ba769c5951cad3b466b783ce899304f429944c38992130a767c2c304853b362e08e969d973a141618e729d9316fc6fb4ec7820201e2762c0650696382a761c5bf08093b0600e81cd00f53afe07980169d7b136c2034ebb8b8239d275cc0a50a653ade2ca85bb0bd13ad62c98e309d6717fc3084e1d8d6238742f44eb19c3a1ac2757c72500f53a1e6f3807489cf139c743477b890e14ca3b5c06709d2104a31fc77b0ed618fa756c00701b53aae3b987650dd201fa249c03d07f1123e247852309251dc619e8c2500fd1ace3bc86b28ec71dc43b14dd99bb20b92384c7810e120daa754c5f70b193a9e09b81c3097600a40ab4e6989b639a2752c5a31af139a62e68e691d470cec73b4e6f805e02723bac0551cde39da376c65b0eea1bb226ac66506a5134e269851909a93a3e02a8e8e9cdf39bc3764ea18cca13c2734ce69080d1cbe06d86b50e5d3a7e2a381fe9d3b14a429184ea9bb337643714e9b86e20b3a35fc7790d7d3a662bc8e978676091274ac48d1d2714a42754e9180720fe2747ce6b1cd201fa746c0491ce339c403d4e699cd21cca745c5a300723a2622183f89d0f13842994e858b8a1012741c1a103b93a060248e6a8eeb1c543ba47518ef61d442bf476f8ef21dba002c005031d37e6023807f8b9637e203ec07d000201fa73fc02107d939f62e68dd69bc309f41c547259bc21c9273dc0211cb939e62e58343048939de2e682449bd3071419d8de900f939d615b82429ce71ccc73482429ce31ac4737c7150e6a37d2736c03501a139ae2e484d9080d390601e81da8ebf1d7c376429d984a390214bc29d052e0e2a734c7410dd5399e15080ca9ccb16442f54e638bd639866e787569cbf0ae41214e5d8b3a12e41f644f38bf2116a278c4f10a4213ca72dc4ad09dd396631585b10b19395e25d83ec9cab01140c7800500f5394e1a18e408ebf1c543af85e689bf172426f84069ca338c4024875d1c9f01ec357c7410d5d39362ee835580ba104a1a9c35306ee0d52725c02d023638320dac1b7036a003c075809c9c930cf41228ddb0bd9391e37386b58ee21ad2722c00f001606c2721c00b036539062e0805104891b063b286c0866f12946e44335866e0dbc19a4e3f83ca15341dd86831a86082a71ec55d081213aa71dc5431c73155c2b74e378336157c2774e3582d2151c2684e338ab215ca449c38f0722224a0dcc1d1039a2fa20dac1b9002606d25f0ce3317d2) (ReplayFast.packedGroup 6 0x1247d150a780f2012451050a58a62149c24550a380aa1df2850c0a10206187a84fc47b157142760248406a1371d642f650998bfe37aa84bc4a3026942562ca8597150e00fc52250938b7a17aa847c237054d4236024907f83a201ea54bc5870c3124f6834907f152e258c8468a87007a2704019893d007e291400c81cd211e109c21c8a8b151e11f44c8804302023854848c6d900e9423e019893d007a27040e6803f148a0064841d0831c29423683f896308d62a5a83fd07f1459422e2df84250bd14226510841b1451421e20d8e30a0ff41fc4ad50858876122456c50838dbe1abc0375081884e10e456a507f86e60e14156828d11651be66d386f8a0fb072c550507b88fa2bba83cc1cb148d41de7588078a0eb011c72f5073a0e60aec15b8a78a0e714c4293851f0a5a263415c8daea0e3379c03c506f875a0f4a836c5bf1bad36ce6d9875aa0d7369c3ac85e6a0d307ac0f68016a0cf02dc0fa46058cf6181429950658a8e02a4051853306ea080a831c53b1fe141860d281ab002d34ee19690488c1f183c3068d3aa0bf0f142af81ad042d417629d904ca0b70f140cc8212a0b3157c0cd8214a0af157c0cd8216a0ab14ec8268d850acd414e294852309dd41463bf8d45077640cc106861d01a6125276bc55d1dae1252827c4ad0aba102471e84ed1c7f194c0c18e3ea09b0e6405881f49a7734ec2f4504b8b161942824c5b304750b5e2ae841109290b4e16b837905a5411e2ae819509dd41160b48e9ea05b0e8c8165043848e0d4a820cf0105a140fe0cf81dca07b15146b2503b8966050a81cc3bf1aed40de1df839f0d1a0f8281ac76b1c920d3a819c3bb0aaa1a12818c461015540be1df82f307b940b60b381fca057151419b4d9f81a6367a814c3bf07c1409e2a18fe2a04b05140ef5023873e0f826c8c09503ba04b40ef813900be037c6c85021812a077a80ac4612029407e1268e22a03b0ebc341501b877a0f72777c1831ddd405e0609016a0331a2480050178176005a80ac0e10155404e17b822d04cd40461828332a01f16b41fd4777868e1ddc341500d8a8a1adc1eb8035017a056400b500b8e021b3a7eec3a51fb912be25781429fbb15147ee50098a8a3fda803c08503b93fa6116833085d70e741758fe8a00b12b42765003881e1632800c4a50ae93ffe0b783329ffb018400b4ffb896a3f227eac5851fa93fe62a2868d1fef15642b84ff58ab611c2074c3c701d13fce1dd86831a8608327f8c14903e53fbe1bf82a89fdb12b42664feb82ea0f5a7f4c3bf07c53f9e32c86829fcb1a347f04fe38aae15c229ec3950a7a02dc0a981f681d303a47654fe18a8615c27efc2fb07c93f7606182029fb70a9c7ecc2790c213f5e01e8f029fab162c3084fd38306194c1a84c31848e0b3a5aac54504052cc61de83e08a2302d406b82df041a144435c86d0965f30c4598805500a62cba598cc3116aa01445984c31808a011c0248c309ba7011c21385cd00f6374c2034fd18b423dda788c44b1e213f3e7c3831b1f053f36021810700e93f2e0e58f750db201f2393c02b1f0e1c9c72e4fc9806a05fc0f381fb0a65353e02f8d4e9f8f17341214fc59eee04346f14fc38d5e01f2303c60707153d160308f44858f165c00f86a90d4e369c6ab875b04523c241ca8273058d1c2e2af821680df01ec037807c858f17040238f09048a0c041d882c70dea1c2a7e0c5c11f7f165c2f44f2380420744757ceaf1cb93b4e00e8ec10e4a3b4a25fc4bf1e453ef60108d309f7717042f546ef8b82363a34ac0a1047e0af606c81890d290a562cb801f0b82010c35486a71b4e355c3ad82290eaa3c241228301072a0af416087090dde0a527dcc01d0866395a7dbc31904453ed62cf831f00ea3ece36c82289dcb1684772462f8c5e0c3a1b1c3cd06c53ec63568c1b06bd3ebe35780749f5b00e41fb4fab820e375a7d4c5971eed3e9e2da803f07f93e9603c8f658d5e3d927d1c5bf0852007c7ccc5971f313e8600d8dd68c0f181c1404f9f804201ea7cec13d09693b1e00d80431d8d3e6e00d85bb021e3e6670e80789c4b0b0c78440c79c4a031a7cbc4411d2106fe0df807a9c2f16ec70b4f958b42395a7c9c5a11f23089c1418e0c9f1f169c2268e909ab700f46ad4f8d8b3e3dda7c5c5a71d111dee242877a9cbf171c72f4f898b8e1d4a7c3c31b1f0d3df62e3801b02023df27c3c59f04513e1618283509f0736f41af4f5d89763d727c0c5c704853dfe2e3804702123df616180791bce090a7bdc0431d0a374c03b4f79884217a27b8c04d1ee13dde0128289044d3dd60148f73863208a274bc0511d2d3dc605081031c8d3dbe02a85c10b2a106c70b4f678056106c7b382289ea33d443ac4f6d8a2e13ba7b5c19502853da673a8ddb1b1d3d9e6d387591c613d963ae85ec9c1f12b47074ed5895a3b527b1c5210add1a8e01585a11cae0c6439486a304513d8679486d69ebf00c41554f5d8b42089c39383ec8f631f8c3ca81870f613d6e1bc82ac8e7f3af426d873f0e613d662e08f579b763d562cb8db29d4f00a409b86bd1d4d3d4e2ae84ea9ea3369c1144f4f86763c9a7a6c02b0b2e17a43ac8da7044e3d2e1418e4a9e9317047834ee580560fb411484b71dc93c2e2e08f0a9e8f011c7604e738b9a015415c8e729e8b0b347a1c5db04a13d061e2835086c3))) (q (ReplayFast.packedGroup 6 0x79c06680ff13ea1aa403c80491572273452785951f962a924faca2d1b4e27d44e48a4b0b2e08a430a831f0b562b2a4facd8720da1c844e644df945a079c0f68a8b0092137c4ad80790d521abc6d3875d12c6033c84a8e3092c728b414182a50eb629124adc1e703da256a26fc04903ce07b407f84df0032032226fc0ff03ce07b406480ff12c5000e12584df0005258e2df81e7006e2914066828313e9137e07f81e709be01242df89631bfe033400c8037050629544fac75b1ba210124b1c5bf03ce258c6ff80cd003200e401b82831496165c6d949638b7e01243498eb689bf079c56f8dff21be033400c803715720a0c5278eb71b5a1d6a001c24b03ce137c4b1800320da2b7c2dd8ae91d6e16543ac875d1b0e1abc1f6807900fa12dc02281bd13ea2a940e58e6d13992ba651681eb03da2ae401c801713f201047cc4ad98506033a30fc1e703da262c06480cf023e0a9462c4003945a07ac0f680190006007c4d189f90c3e3ff44c549f98a62079c293851f0a5a07b44b98f0e9347079c0f6897314a9262e0f381ed12e6262a4b1c24b145a079c0f689f912b700644d144df849628b40f381ed09be17044ad8a8b12c6375c4d1c01f148a25ce15280ce92b7256c26f49638032375a4adca310b82011c6ee44df849628b40f381ed14d63e8c52082a5006e033a125ca2d127a433402089630496018402f84df12b625cc4d1895f14d6279c00d85bf00f229ce35389fd9b9e3af24d1c93d0496018426f8a2d12c6256c4b9805f008243342e089a3003625646f489649347170449e8041219a01e43538d571e12268c15c8dd71515268e2e090cd1bae2b7a4b9c93d00824334549897314e62bdc00d90b492b737b44ad842715b1256e214895a89bf092c240893d049601844b190cd1346137c56c897314e6006c73e44df92c6092c4d18a2d0bfe433426f85bf1bae25a42d6861089bf258c49e8041219a137a4d1d07715d210a456a44df95b225b456a801b08763e92125c963127a01048668a2d0496137c56c8a8b133625b4050895b1d8e1a9c6ab86b31d7629ac06d82b305762b7c2ed8e2c92b7105421a8dab1571137e49e8041219a137c21485bf1f4216fc21489551bee256a26fc93d0082433454989731346006c21380790d4e355c26f89fd00ca29cc57dc5cd0ea5137e5168a93134625cc49e842721422bdc866896300da060c03585db09be0acc71644df884e010400d80790d4e1acc775424b92c624f402090cd145a25746f680790d52369c12584de94a7092416744df95b22a2c864875b149d092e866895d145a258c6f6906d127a01b4135824b00ca4334020895d145a258c6f680790d4e373c3548da71526294c4b989a313fa3f447e290a109be2b042cf8af715fe396457d4ded9bda43542138ad912da10d455c8e1b215129864c58e8514a927e686a8a8b15262a6c2dd8dd692c724f4036806912c609aa4d4c4411e0525c62e38e5f04860b0c4c84963927a018c034804112e211ec87289a915362a1c53089911526258c21a8f7c935327e47c489a91346263479089969f13256c35386af1aae1d7487587551f122bda875ca7314f23adc53350e5888236aa4fcc4151b5610f44d6c433158125c649e90cd21d625c421e843915d125c6031806700d201044b8897313fa268c53990c721c925c603185310a4e26b424840d9933e27e44b88a6f12b6006c05082b701b126b651685ff0b5e17642c6806300ce01a402090ed131a260c4aa85c1003601e435386af1aae1d7472985e91362164c31589aca1db01a44ad86a71aae3aec508495b9d8e256a875c37b127a018c1c28069059e28b453089911526258c547801b08763dfc54d90e98bfe176431250b394de0adc4cf4eada1662982407c4bd063a203a6dbcead031d278e2d6843d0a6207ac293851f0a5a07b401e90db002e3c3c03285bf13c6071c26d8ebd0e62365c6db83fca1cf06840ec47258e4a3b02872c01b1d8e028406cc0d90d4d438e15b81c506763f346f3823ea1c3356411350df807237fa86ec41d0809436e0f581ed00d2005a6f1c5a10056378c1134691808e01e206cc6b31aae08fc06c81890d21436621d85c11f3142162aa820ca0ef108c8424941928241dc55e50d79a8e0f4a86aca9308522a2a869c719079d3e6e21d85971f3537667d486f98df20b9235ec2b91bb2397a0abc6bd02ad43462138768a19f071c26d8dd2a19b24f450a895b020604344c380571269432e2d68033089e0fe2844d08914393d567aa8fa8a173068485c50c98a62149c28f852d12da0a2478750c793460adc53950c594820adc4c550c394823aec52950c18b4618527e0cf2b1f8142fe1c2837b03da07a407e848905a142961ff90a4a12342447db50bd886610e455e50bb83a22a8285cc66506a127160e889c4a16f0c6440650b580f2379c72f4e87808e3a1c72f50b392be29e453590a1131924f60f681eb06e60e1449e86d5054d25a600d802112d142c63e787df160f0b743e14ae395c62c1c74289aca15f17146eb50ad92ca2a945508a47009216847e250ab92f62b3c7e88a5a927b160c49e4e47809a391a4aec01f0036257269dc03b1a7537560248dd51d01251e2198427157125064a0843508762af24a0c947085a2502854c5310a4e147c2968f0f15be16ec2cb906b1f5141de83b8f069f47) (q (ReplayFast.packedGroup 6 0x2554871896486c70d8c2338a6686c7173c1b1846713e1173e2338aa086c7438c233899681b3010456a90db00ce018c06c411f823e173c4b4895d1f4e000c2e7811f00360124866896503a201f43538dcf1cd625ec2e886ad1b2e355c516824b04d624f41ff8a15096e143426d895900be01941b1862a8b9f047c00f8a0d145a092c0f381ed12e509ae00f802103ce07b414a896912e6292a08fc0490496000c51681e703da173c135878d052a37fc08f80cf01fe0a0c15280790d4e373c5308de3132e3a14563478d84d642923aac11312c51ca650e8de314190af605082bc8b9f24f41ff8003145a0b348528a2d00060ffc49e82cd0092433403c86a71aae285412582950b9e18ac02480790d4e373c12b8a610d52369c1ff90ad1f0e2b8c3358dd5215518ae1ff8ead20e63f1a2e7c049219a01e43538d57127a01845188e5f14210b361c2837b0bfe173c31282cd0902294a166c5310a4e0b3431243638a62149c71682cd81f2123214ac44d1e05092e50a800b127a00dc01a80390032092c1358295059a0d8c024862b0e52072c3aa807b0aca1a9c6e78a608eab2b1c4cb81071ef51ca6005893d006a00644eb895b215d18ae55889930b8a3eaa2b2c4df0396393c36f436395722734527899b154a16840838fca859b079c005893d007200d4125826b052a0b340668283006e00644da8a0d1eba2872166c5310a4e047c2454295801624f401c894684d728b479c8002849701b4125823d04d5092e001800b127a00dc01a8039070a0dcc293837b0a3e0e04296824b14220a542238dc505aa3624332832f09de133c0d082cd06c6292c55090bb216d0d8e0e68da4852b092c005893d006e00d401c836302260a521b1c003001624f401b824b0072006416681cd00fa1aa43568d871b4e306c1b18aa11f2a291a1b1c00b127a00e401a8037052a14b428f84cf00320d8c52584bb097e295c33783730a4e0dec28f83df0ada29741e6856512210d8e18c84df1f0e2b2c337836315a5187e2d08fca89bf16847ba43e987d21e4c0a5879e87d3054c0a6878c859b002c49e803513690a5655e89d118b21a8c554426b801624f401b8266849710cc005893d006a00e44e48a6720fa002c49e80370072292c01a89c900320e141bd90bd08fa0b5455089971b120c647e683391f61000e001843d0006092c51684151ad226b20f0c037002d000e514806d0006078400c90db04dd07861668003049609ac0f0861f07fe436c01c909f15790786125800304d6078486d8039006a00dc39441e18496000c166826b03c228b40f581ed052a36e41f48c5915de2a3c537859712810a5653384df008e2a1c4cb8107052a01e21f4c5ad1f2d0a56543907312fd078651680ad03c2079c0f6800b008201a403180cf1bfe1d5415280ff1352292c03c8a67052a265a135c2cd0006092c51681e703da0fa4315826b00160104031875508f637fc06780ff05060a9403c8de3148a43144bf4755951e1d54537461f88f629bc023861f08f612243aac99f020e41c43aa426b8c56092c0369069006e09aa4c5c10700f125fe35386af1aae1d7478490ea9283011c3be44df80da034c85f84df01fe047c2dd8a6f008e2502315c2cd0006092c86d80350c562854083898b13a211f44bf498b9316041c26f85bb1dbd262e244847b151e258e083899e92b72704083897e8c57092c00190db006e00d42ca82cd12b618ac4e88eb708f6275a315c5ef0d52361c390461f88f62a3a2f7c1cd00f9137e29885270a3e14b483d8dae859b000c12582cd09be00e401a80370bde187c31584890e5216542f6895b8eb21d746c38da70d5e0fb403e89c512c641e2394ca4b1392165c56385bb0bd21d646d38dbb154118ae01c861f006e00d45168729149627244cb8597008601e435486af1b4e1d7411485e9063e16f42dd8acb159e18ac56347298072187c01b8035092e01b451681e70e5204cc066828313161aa43578da70eba1d6c75b8f07137216f425f895a931701e402189868e5307a43948d870d621d6403c807d1e0e010c02281bd0b7a260c4d8834b1c89258e0a6822892b7295452d8a570c5717fc31585ab1bd5187e0f380ff02260424543899109122a6c2dd8f070eb2369c4b180cc8bdf137c00580030bde03fc0898109217e26422f7c24b09be00d416685ef00f201f402381cd137917be12584df006e00d401c82cd00061abc3ae85ef0c3e011c86c461f8d5e1d743548d87145a299c87589bd0bfe176425f8f0714fa16f42d58a810c5616322f7ca4b1e92290226fc00321b6092c0368a2d03ce07b406782a504d50b36001824b145a079c0f680010032007c4ad90db0226033c14182a514821af44d185ef0912262a001c24b00da28b400184df059a0064010801f003a27e430f849703ce07b406782a513ea292a30fca2d03ce07b430f80cf054a292c4dc85ad07fa132c4f18a572186376c3b242cd83ce07b41668ae901fe0322574cae9059a41b451681e703da2b546ff811f019e266c14182a50086293c03c86d90eb52ba6166811315d21aa48534ae9822628b429881e70a4e147c29681ed1b4e033c14182a50eb641b478749f588b635a2166ca2d0bfe27d401b800b050603041668da70eb62832166c2cd0e5a3b0c51042cd83da07a40248047008629ac4cd82cd01f927d601b80350072) (ReplayFast.packedGroup 6 0x17c6a64ed9874205c406281fc9da71dfc4ae4ebf98ca2eec1618c809d5b145c28d84949d1701640d84e89978e38441564e87881215742454e7b86fe0a9a73ac02d01392a1e2ae8a869cdb1e0c4ae4e6b801a03f2733c4b50a65055e25e81569cb3154c1dd895d03162ba2192c3250715395e13c8a8a9b8b158410b8dc51a99393e2fc826c9c9300b41534e2f8ca61a1a6a1c275059e35d4069861d1a86421211cc2390ee534fe1df82f51a7d38b617a83e49c53016c7054e2780b63d0a712c02f0669350e6a190329c4703141534e178cca06b41a84dff8aaa11ba6fbcee909d937b61828acb0e2219e46f64681860e04e419745158a2a1a0a15fc2bf0d0137b61828711078619ec1274de9833607626eec55d1305376e03682709bab193c0b783349ba3194c30e86869b8b06441a24db98c9a08d419a427d84fa2a2a543ca8709d936ce20484569b5f2ac43564da586f20aba6cfc3930d59359e02b805f03ad30c62fc867694b7296c3c54b798812123a583c08f03bd2bfe0cf840d09e12bde24d83eb03012bbe4b18ae99a86082a571c9631fa6082a56fc6c505c62b6638c83d495ab40cc6cf90848d2b066c34a4ad388d63422567c67b04f20e2a565c3a1047219341984369832e3bf21a2c0f71c510afe1b482bf06892b1e1db820c957b03e475f40f583d60c1c6b340ef81ea03ba55cc5490a652ac66b783d49553066434a4aa59a8e0f5254dcd4704192a4e1bf8371066103be0778016951f056c00b4637861218da545c45f0c112a1e294848a95030f5c1018035019529f610183d7006a383253ccb79171231ec0828bba94df043c5c44a6ba1ae11ba533cd47079d298601c83fc85030bf464340a7814e0a024b4c54712d1296e38f83d294af0eb410649978746265a52ac18b0aa6082a331c16f09a5093e2c6865f049e0d3a32fc65f0cc61632529c3051e81293e1d183d6949708b41384a478aba1242522c40909e114461db85109483009c7da4a318b823da2063c03f018d18be20d862e852b108414a4a2d808e438a514c5c11cc928860f39064942b011c83f4a11884e4232506c0252105280e2188ed293f316847b349f58b7e3de24f8c42d1e1527ae2188f2693cf106c76c49e38b620fd24ebc593212527461708b06939b012486e49c98966411a4e2c5551fe527061cb8ff080df006c03749bd87423fa24dcc43d1e8d26d60138fb69363011c71240298052395a4d6c0391ccd26a60268e7492e70e644b949638aaa258a4aec3b512b9268e2eb8e2c933f01547e3499b886639ea25fc029097d265e2a38fea93270f047654991873e080234ac56112b10c9e2d7869482770c9c09d43638b620d8a4c6c4511e3d260e0348e4892ff00fc7174977877635143bf897692f70f0482b49778aaa258c1058653030613ba4b9c54120cd25c62a08ed120cd25b62ad857092d30f5c10180a31b2925960b9820492c70eec341495f848e388a4aec5511fcd256e2aa8d450efe082c19f86828d5b15043564959878e03ec10d4955874a40324a3c1ad1e352506248851b0ad924461d1820082af028401181568fc7154c0c3820a8f9b03ac09747c98ac21ec60758d4c8d3b1a743414793878630c23c8c199078a0d323b9c3a10ee51e361d0822d0ee73fbc7f4475580c2382a394c03d0986403a356c0b303e91a5601b82a5047518be01085951a6216fc2ca8e3100421d643ab8d871b9e0fb427d909c8c57389c10b45cf803e165c698413b827618ba298c0471e11149e6c38da71dc90d8e01e8f36859b112c78f42bd805616841f641b780b204e40e981b683c307ac0f681e0852b015470b426b86763be208fc05f037501062ca84310ef9000e0018935008209ac0f581ed0106005a020c26b008237fc49e4041811228b41c2852706f614b414a893d219a017402d805700b20b3c2768041057a0b345498a8b13d6047c26d87e2859b0a5449e90cd06f6016c1c28057059e0af4020805d0a4e14b402c84ed145a07a4863811f059a02143d842cd93ce0adc4c1411fa112432c21b811e857b0174293852d00b213b43e487cd010a14043c84041852a24f402e8a2d059a017402042959bfe09ae005802d1279092e02a8772823f42cc54740d98056168411340418a62149c02b8494800728b4001824b008203644a38295210103661258003145a14c41c2852706f6436c06c893d00c60b3c2e784910496436c516800300820a5408f843314cd047e0018a150082092c86d80d9219a24f40318a2d06f60e1416785cf052a09ac2198ac721763a1a06cca2d0496436c03681e703da033c1528266808328541258a2d000607ac0f381ed01b20a54135811f21b6111c23e847b002e010403382bd1bfe033c07f8283054a1ca215ec37b070a0b3c8398381219a01e435486a71aae1acc1b1897112be26344f382bd069a22f21b1c5310a4e147c296897714f236bc34a8a0281b3036408fc11f14410366125906901b2000c5168e8b0496436c50a838503ce0dec0f6804100c60b3c2e7897306c5173e2e98e2c86c71d541b181e703da29545638ad91bc50d8e0f381ed15b21af45208de314cd036606c8a15023e24f48668041145a000c2d1896d003601e43538d571e7a01845358e5f1d662b7a06cc24b142a047c49e90cd01b2010451680030b46436c03380631d1225a41b1895f12b2)))) (q (q (ReplayFast.packedGroup 6 0x3f2a5aecb5d03a210cc6884b5d96ce2d7420c81c916da1dac59a46419be2190266dccdb0832335a898c545040944be2a18d4aa25b12846e44fff860a3ffa1e8c35707a1440e1cb81f2a0c7440c2474f1b8a823c6a508c01f1421248e1c989229bc3150c4b64621872e418a1c2c0f31bc109f6310827c86e70e14001860b06e60ab2895c01f18b11b8e02a86e29f2700ac7c950518aaa41424b8c39912e140d6033903491770ed445d4f4787263d1a11cc5a50471249e1cc81f492470e64451491f924e248c27b891e924f13f42818926846f05ac11b832e9e8f3d1c0fa430782b60c1a894c5b107f9449e1d687e2a24b035c56351238aba13b2871c3631525148629090e2a243019c20946cb8d96159a88fc5e10b19447646c84f711b9246648a84f71231221e44384f71109446e2a786c30d8a35143a2820d0216159a881ca47082519163229103164e044c5e1427f84fe182288bd1170a9a43bc3c4469d8d3a159a88cc54d07cd445e2a6901ca22b0ddc1b683309d273a4c24a4015802a003c0654b9188d62e42889c13d02f1122e292852f0915444629d87a6a21f0e4c0fa510182ce077a7cccf991c1920f624c9100860f12cc1834831907a20c4170882a907b0b8c16f883c975b0a2c1448baca21b36ac1fa874f0b620cd26aec5c71ab9442e2d383faa21314dc48a4f6b846600f419a4b1f963e207c27f8926963f141427b8820962b0ef41df8d888f672c7c5b8846b16c11e3e3c785050f6529be58a8a6e8c573b1427545df8bbe3b143154307860e3daa883c49912192a5e2c08a96a20b0eb41ea51038c8a041c0858b4281fb003400580fca20312743f350ff8a7614dc4304ad395a63452547c035151d43f63628972a1f7314c1488c9094c316b45304bbb87260e4441b46cb8d96082a322cbbb0c8a31ea87cc05104d543de0b5815b06892c5658a8b91021a2d0a58ac11102262c52537cc7b14de2cea87ac15b02d62af2879c19b09d943c602f80611dd531be15d82b718dd43be38a8566a1db153c1d690eb8ace1b2c10650e38a52125286fc3910f891a06116868095ab1dfc6a2827505da0f0c56a50dd81d641627f5c013001605fa323c6471fd543664b98d6f1f2943561e287c8a193364c0ef47b18ac20f043d850c78b56412e8258610a18b0c04844456580421592861c07b0db2089a85fc547040539ae02b8e6b01393c061238f010f2542f60328250a17717cc33a50b7894e123a08fd0ab023d1bfe85586fe8c0f005418586069c4708bc71150b5818a42ce0b281fc827f0d2409f50ad805a3802855c015002603f2854c48909021152853c5b10ca1429611d803b03bd04fe09f8633061d0f3e18083b3079d428628c8e3ca13f16ac3285065832641926aacd5512b942763278ffea12b062c70350938306194c069861d20a62bba4b2c547074a03144b24b31873a2cc2805c3c3201514562ae8976857f1dfc28a82bea11b197425884ea9e6f0d1479b80168c631774318508984e60e5434d4fe78b0216bc7bc4aef8aba3f9c523495f8786091c1dd855512be2bbc1a750858c5a1942841c39f1e3d143e28781f2a1030d641a346358c6a12cc187430d861a0d3a6a1c2e9048e0f0c6a14ef58a2e3bd26bac2e9048e0f0c6ba4a5b875e296a83fc44901392ebe5d7811102262c925d7cbaf021a2dd283ec015001e032283dc015019141e66a2877f15a941de17a901a9b5f0e4c6d750738812116a191c30106ae0c8a836c6650ce9411e01680c8a08316043124d7385ea0f046b947418cb21d026e8c269208e09ba1a8c36f06a1351e6a38a5487bf0eec2aa82ef077e091c83690410da61a243c483df06de0dc41a78dd105a141c62fc826ea0830f0c12382ef20da1b4c3c489632066194c30e9040a0db0bbc1dd85551f62082c069818320cf1e4c1bf895ea0cb0c2c4af504780624122703c3b50cb2381c4ae501f85de0f92807c24d059d40366a28fb0a01735143bf8ae306fe2b52801c1a11da914fe1cb853f02a607ca7fec3a907a52b561dd8ad49fe700bc0bb4a55876629527f8c4ad1c6d3fbe2e886669ad71b140f943cf8316154c1a3900b04150c8e1e78d6b06453fae325858c9fd300dc01a832e8c8b042459d46418c8a15ec3204fe7892a10242534fd38c0212527e5c00b02f10cce199803b06613f1e008800b0195256e1da895b0d853ede2aa83bb04153ed61dd895a9f630eec8424d77877e0e6c6bb4fab881237de2ae8df69f4b16ac30c4fa380ca0b4a52dca5b0d09378613d90308c2716bc309424f860a1934324824e8c4719ec6f041a98c42188c2c641a38352068c00b4fa18b0618221a0c3b50aaa258c1a0820a9f3300d401b83349f2f12cc2994f9587220f527c4c491091e117c8014e17878a385a0bac64f0a8e05d2571c555077635143bf8ae29efb0cbc2d983329ef7194c27a417582ea352a7bcc26904e2016c1284f75875e0f527b4c35b079d1bfe02f81b0857f0ec43bf86ff057e1c227b3c3c11a993d762b084709e8f35bc1e94f43894e32fa7a0ce110016380279bc1971e193c9e29f8393029607ca790c19d203d39261d082371c913c7e1e083e08bb7176c3124aef8ca6060c5774f1b816607c2785c0bd01553c261a28f0c8c6f12c432e86490c6d3bf634483e495d30eec2aa8ae92065350e1dd8d429dd70c141a64edf842e) (q (ReplayFast.packedGroup 6 0x2b6c11f8b3515f1047e5ab8dcf1aae097c12a837d0706270c08f834d046a170475d81b500a23a5c72f899515663af42448aa6836b19e4292852b13de26140da8a09097e27dc27680550cce397c2eb8a04897f19ec29783890a4a14742ee863116a616bc4f98a0108ca11f44fd41b5867a3a3c12089f705721224502411f8bda1d646c3811f0b7217040da411f84aa097c5ab89c31aae19e408f82351d76091419c84bf134226ae2ee89a789d2199a4d0cdcf1aae397c12283390cf2268433385d71bea2b824d0c4d7080e288a25fcb571aae397c25f8995156612247948aa6897f2d5c6ab8e5f1b9e01fc4d98b0b091237d4573423584aa284a0dac255006219ec33c851d0a562d4c2c68a690b6608d453f84bf137e074c09c8f32823f098c12a825f16ae270c2f687591b0e355c33d852f0cf20e24292851d0002047c0da85dd09d21dac3188b530cce16cc19c89a114d2397453f49a19d76090415c89a1133239744d749a1a15228ca0dac2550369047e12a811f036b288c02a8a12823f095408f8a1314360cf451d411f87060df412a834f04be2d5c4e18d570cf60e1c33c811f059e06d44f68ebb057226ac2ec8b530b1a26642d7847b134e11944d049ed8cf619e44c782bb14f617645a9858d14d216bc23d8a7708ca29c20dac241117a263c224809914e2042c3e3411f84aa2d5c6ab811f0482284a08fc2551426095412f8b5713860ae41c1837d069e14ac08f84451c7a12240db8ac91df6276208fc26304aa0acc1c1837d069e00c433d86790ce616cc2c6840f036a02546e2811e9387355c5318a850b823b344f685ed0eb2361c54c8a9f067a01fc73b8a8d0062270c54485b5153b11141fc49c3800200c477d8da11cba270c25b8a9d065a074c7094a999aae2a1476689ed1b9e19ec29783890a4a14746fa8a8d0bba1dac3188b53089216bc5448a9108ca2a625abc75704c617b45154b538cf619e42da858c966b0adc24489a4965729d4556867b070e14bc33c83890a4a0df428e83830b6a1114318858d16020d3c2ec833d05a22be415c88bc964b16fc2e08a6c961f175c3124a5f95ba432c56b4a5d955e432c5554a4195b62b0c20e894a9417356406c49df8516089a408c5b1225d203e345901c8edb1654843474b873e07f2321c4b90b3a190a381c4d90b92196a2bec5c11bbd13861d6854f07cd11e62ad83c1042d055e14590c2803337f439e40058cda001400c825d18e5006600c84150cda2d74336866b22720064002913d227e055c2198b4e82af349c6728b671a36095c12d847d19ae33e45ec801f1f9a1b647c340058cda0064653866d082a1064002876b196500163368433000a055c1318b4e800b19b433591390032001420c8433047a34b46978c4f16ee11f419d82651e222f7c682847b0cca0adc16988c282af19b489c8019083212e40ab8cdb18920c6c3a541578cda19ac89c8019000a12e42ce843302ae00ac18d8f870e961b5c36e8c4d166a355c3b6847d04ca190c5da8c3d0afa26a20abc66d0cd644e400c8005047a297c6178a5d18b22d4c19d81c908fa11e41328f1117a2334423d866509c20adc23982d3117e14cc4048543012a2bba002c415092e44fc89b826304ba3c443b584d702ae10ac6938cd71a22311c381833b00a2072435f80051f9d055e2158ce4803344e4335866d02ae00644088415083e10e450589df14821dac4074a4184c6095c5ab4a0b96da0974673480f859a10e45a98f8b06363dac01e880e902310546978ce904ba095c12d8b6d16ea44ac62c8d030ed63e2c0e88f87102200e436f8045175e3eba00cc1570cda006465f474b83921c1200cc66d0032107c65940198cda19ac0ab89df003210543a584391b5631623a5c2cd0cda19ac0ab89df003210546d58b528e0b0cec1af87030e0a355c3a549df9a5e10e41668b76803319b40ab84150ed6006440847058e0a1c0c6fe8d57226920466268439059a2cd200cd13906760062407cb2b03b6204200cd139082a17dc33682cd07f2006401e8b2b1f9d055e2fb85d102ae201633c867b0b19055e69584150ed644e4335866d02ae3e2c50581c9161e147c2968f6b007a00cc0ed89df09a2203a0abca41082a34ac23c876b227219ac2e8866d059a3c74005803d007e055c2098b2b03b608f4270847304ce14cc038912f0a8e129c17b880482af34ac1668a41082a11f43b58f8f227219ac2e8866d001600f42098b2b00e244bc2538b2516ae33ac6198bd517fe011418e813702ad2c9612d812c948334ac23e84150ed63e3c89c866b0cda2ec45c28b7b059a07240258b2522822e7c12b825b1f162e745d2803d020e29045c051419f1e19b489c84151a561dac5c281c90cd62ec419d8f1d003200fc7e78b9c9a572634695866d084e32ca695c66d169d30966128e7696db2db421384391a552db65ba841f16d92cae0e881cf165544de89b8d2b0856346a89fd13f16ce10ac5ba513f887210cc691513d8832109c5b3513787fe107c89b513b803e01e289cc66d192d37ce2e68df2a26f348c20c8d2a9a2334446938cd7188e33940e4833b06360d7a89ac6430afa3a5a320c02b09720c6c3208f869be337c41144c09863e3022115c02b04552ac65588d36a2670c6c3ea48238aae4012402c805016e1fda40ec81d1046206e281881a8d3b153434e4fcb8026) (ReplayFast.packedGroup 6 0xce477c426b886a3cfc50d8295086a165413586af0eba3eec2c845b983a2101a135c02114360a541358591933629fa14ac4350b2a008433d86790b660a542de85eb0eb21d5c3ae8d871aae1abc73f8df9096e1944119822d065a18644df8a77039611ac03d807d12c2010c07f8e0d131d0a562d984350b2a19ec29786790712149428e85910b1a18c42dc85eb0eb21d746c386af1cfe0a5425b832d0ca1164621a8595004229b47dd875d0d5e09aa14aca8313ba011c0e58406849719ec29783890a4a147456886311575031e50d811f0bca09bc06385d904960a542f185910b260d3458245e380360744698424b8496132c7d34295823e1794137829516a616442c98979160a0a6454b42959436047c2f2826f018e176412582950852386214ac42916a6074414a801b12c20a644bf8d3b14fe1d943ab875d1b9e1abc740807d150603fc2eb8a7b1d0a3e644c7429583a21a4c698829b0b2634ec53f424b849626fc00e834d0d25092e0e8842900920ffc5a985e5023e092c22d8e71085200742f189d31ad23a3c4ea89dd0b22175c14a89d8849707442148b53007e184c00e85e302520a647478e0d13ba26042eb824b13b11a4e53b81d10b2234c232ac6931e49184e2148e8c8bc7006c00e89568bb3031c08f893b084a3cba063cb530b7216d408f85e504de286c33d852f071214941be851d0706031c49d89450c6217641a78953129e0cf41a6894d0b2217f44fd87590ea219542078906818f2d4c08f85e504de031c2f18add05362a5a2f1c0c71436047c2f2826f0b6a19ec29783890a4a1474318834d14ee1de466240c79436047c2f2826f0c262d4c2ec85250b6a147433d852f071218c42c885b9018e178c50940c78b222d4c2dc8a831616011c21e81d11cca15f43ae82c30d5e26cc4dc806f00fa2774063897c8c27164450d811f0bca09bc5a985b914da178c57385d715c2184c3ab875d1aae1abc4d8899d087a07444dc806f00fa273c4b780c781fe0a6405180c68c272d4c2dc89fa8bc71d7c6fc426b887a28520dfc11f13860984135893f14ca2ab44f780470b8206fc55b85e30c262a8c783875d0d5e071c2034613823e24fc1308aad0bc6011c33d852f0712149428e85b50c622a9c77085250a3a19ec29783890b6a18c4553811f127e098455685e30b821d9455a86130536399455746138a4a147433d852f071216d43188aa71a76271c2f3c01d219d178e21a842915462a9c2ee8b52837f047c135893f14ca011c4f789c304c22ab472986eb1aae1abc3ab85e3087a275c55a8d3b138e00740df45e3938609841358aad14ca27bc7298d570eae170414d89fb155d09ae4e18261023e19ec33c826b0ca6184c2f38a7513fe011c6fc81c50dca1bac35789331586008403d8075148210bc5758771062225d44d282310bc616324d2c5cb209208ec57e858f0b5e189c57a87510bfa11ec57c4975806e25d4080847d134924ce1308a751bf21bac35781c50ca62d4c2f1897f06221dc22f1c26114ea011c14c8975003601d4080810f134a2bac23e84810bc5179e4e1826b0c260d344998a770b2210f42f349338b7a184c6fc8d570eae27ec1a68a2e8ef3011c21e8d608bcf16f42f38933008e1de2499c75d0d5e1d5c35f89e9067e071426e8e54869b19ec1a6461384c2047c4a5893b1266394c6ab87570dd21c3c19e85c10bce15ec26e865a869b0a6c309426b9386098408f834d04d6252c49d893312a6170476685dd1aae2d4c3ab8d8f128509ae33d852f0712149428e826b14ea27a45418045038a17743188b530b6629a453f89ed080d09ae023826b0b7217745808a091d9a07143758d570d5e1d5c21e8a00880f10d47cf426b808e19ec33c8b530b1a163c2d9840713ee1704023826b0bd627cc50389af935e1d624fbc40713fe2b0c57e81c500423aba4f6c6a9135f361c4cd4407887a10cc561434d938609841c1837d069a047c4f68b53135e2cbc20389f7129624ec7a7894293ef101c5138a04880f19e44ff8a0913ee27cc592866709ae101c730876c944f0cec0e28a270e923b3456d4a278cf21ba437586c10d5e395403d84d70042199c5684a0594ea27a45368a69038a16547de49ed823e2cbc4e182610b7227b453a893b13d229b42148a73038a10a4037807b12c2007414c89bf1a7629fc4fecf2513fa1d5a4f6c5b9023e2cbc4e1826113da175c580895314122b9c2148ecd038a1bac6ab86af0eae2806037807b1e4a25f400e8b0d053234ec4ee49ed823e2cbc4e1826107060df41a68909067624cc4ff89f708523b844f649fb8b22179a4f6c93313fe28142148dca9387047c13785f3023e09bc2d48804935f26bc4a18427157526be20c8433128926a60268a30934f109455349a1886210dc55f41b5886e289a08fc9a1023e06d42188a1e9343047c20a80310b6a0fe24c2c66109d513362128a22897f10942188aba846b432c58241b584c628aa08fc263023e08d40da8ada846b047c1318b5704aa3ca453a41b5823e098c5ab8d57155a095453a825f152a06d44ff8679046a269415b804d135208fc03f85b90672269c580423584c6095412f811f152a2cac5ab8d57155a29d433d83870a5e0e24292837d0a3a12241688af90b8e0ae41208235067a18c458042359586147429585b315fa133425c88d6836b01443a4833b1cbe))) (q (q (ReplayFast.packedGroup 6 0x2aac55182d5053a00cc2dec75f1ef108d611a89a7156a10c42f185b1154508d621e85bd084a10dc21886550ee208d433d85e314be12fa33dc5b10b562b1211acaf1046a2b3232ac431086e109433d85e3049616c432a8af08497092c4d0467b8cf619e425f8ae515c216c46f54771884a00dc2dd8771097e2b945288d5b139e27ec6d68dba8ee310dc21e85bd0bc61d8457885b113411d8612c85fd0b7611f44fd87570ec2285c79d89888ebf42e404e45bd92a21094218894514ea250a0dac31f0bca00dc0da826c899b10f449f431d86ae3ff20dac31f0bca00dc0da8268853b0f74252868e836b0c7c51f85250a3a06d414e87710cd20c7454189bf0b7a3bec534803314ed0c7650d851d0a4a0a743b88a0f136e17042cb8dbb039e0c6477d86dd1b4e306c3ac835f1f760cf421b866915e62b4486589fb19890a765098a1b13c20cec02889eb143e00cc6ad8a76836b0c7c51f80370a4a147453d81b51492290c2e0829d063a1dc44f2875f1d990a7601b8a49148613344f281c906760a72266c03714b20e0c1ba83310bca14bc292851d0a561dc426889bb097a23a421286730ed63c3a0dac31f0bca28fc292851d036a1dc418e86730ed613323b8c02f03a61dc2266c31f147e06d401b838306ea0cc447685250a3a12fc019877103a629da0dac31f099a286c0da8a7b142643e44f041b580ba14941be81b5092e04ac23d82170862271c5328ab3154627bc52e85c100a227ec3ac87571b4e355c70a824312ce0acc1618e111329271e1c1803706ea0cc44e38a7f15230c6c47949c793c217040e4833b1d2e1ba46ab8c1b0eae0d7c4e3831b219627ec58249db886e276a511c43715d9133618f84cd1446286c509876913c128ae2128ae506362a9a18fc31f1455276e555831b15e1271e551831b15990c7e33c867b15210c7601b831f1492296418e89ba863f276c18d831f138d2a462f98ea88ee3016404e812b05f61dc2542c047227529ee01b85970b2629622d4c43d0b5129de28e852b1e29281e5038aec93bf00dc1c38375054e35a44ef4a0f806e283a53ac5b10bc529ce0938e7494db040c5364711805e01640e9809c8dab0eb41c9853b03ea1b1488d8ad886e70ab415480a30da903d61e18275060a1c4407a81ed06e63fa400b90f1201d29c61bf8371065d29b61448dd8927b02fc77141e183c224f2533c00f1c85298e1718f949483125c8774a35860a2b8a4d8c38f1469203e6a2877f1a6a26c44074a3586ba0f4a4a5c393129515ce28e85250ae528be0698a2e94670ef47c24a3198e2331c1618bcc945f31bc75f49a58a9a2692513c54d0acd1f8e1dd87e294130a441448d00940f00dc62c828b1521277e1c389de940b1a247ef4a0194ce449a4ffc39b0e5d27de2a6867e847708ec13849f388ce11945ca49ed87560f524f4cc9b172232da4efc0370551277604b813283e3051405681f093b30e7c81c49d78a760e4c27049d5878a06647c246638c9e198a4e9cc8b167a10a464749cd883a2d124e5c55f21e5270e04b81de936735bc0f949b18306194c27849af994e12ec5fb49ab812e44024d2c49d0acd26762a6880e93370e6c328498f99120f3463b49818ab625f62a2857092f316ec4fd497585e203b4780496f867a30924b5c419167d1b2e2a783b30d9525863b48c949277189c49d495785ee08b415549538bf2026c22c43e387360f8a4a5c3af07a525262348c9e82af166c0ab493b8b3e00ac6f8864280eb040403a41c58086042421d8078808b011400f81c500f524de49b8c2309ba32c249bc4db09b230aa499c93317d612e45f94933897a12ec6514931899e3bc4268492f8b36277a3bcc5ff208218423b8c56f0d1d06fe2e08113037d15f6023857c8ea339746bd8d8e8e7f013c761469383921cfa0dbc33909ae06da30cc7571b9e17662df89cc8b67012400e81cb00f5164633d82cb0bb509ae391811f9b9e273201bc11f006e095c13586190bc22d4c2c884310866252a2c8c943087a2b0a135c61904d6176401b82570bc616cc2c84691808a071420345919456164451a465588f62c22309cf6500f909ae50f826b0c2600da318c1d100f918661358a228c2716d451185e38cf619e488f4591935e17b2135c11f126e09ac01b8257145509ae01b867b0cf216fc21485910b6a37ac135867b1cca372c3088b028b2310a4024803704a6178c3098a8515462ad42c88233045a1db4010875d0d5e01e407f810d020e259c70689948c2701244f386128b2316cc33c8651096e1db46bd85908c2707442f18acd085216fc02484050e6a1ccc358875d00f601bc732801d12d62b144e58327865a0c9a2f1c4290b7e012432a45d9823e24da2d4c437129116462ca84351cfd0d362f684151b55092e23d8ac8837f17a4758869080ff017c656403780fe00dc51540c78dd61abc50a407f8b5217cc4024037943606fc08f85e504de031c125893b12863dbc4a2807f009a24c408f803708fa252201bc11f08ce24bc01b8299052b0474706407f823e3dbc4a285c10cf21bbc3ab8d5700fe09144a983391355092e063811f0bca09bc125804913ce10a42df834d04d710a40248ee08497031c08f85e504de286c0df826b14d2011c2e0824b1bf2355c3ab89fb05290d367328295869a2b12125cabb0cf22b4412584e90bba1dac2c78667082a) (ReplayFast.packedGroup 6 0x6de0db8ca5086606fc66081b7194a007c02380551962149c5e6847d197a044c0fd8de3198e119414188bd9d4a3312293c1070a4d06fe0db8ca50b42007c0238055196210d43be81bf08a7114c66341b7808e015465881b71982170445e8e5f1d76331c2448bcc917b007c3728d571b4e2aac7d4892f082a2e64298cd69198906de00f804700aa32c422181b70a622f3415b85e30d521a9c6d38d57125e090c66285791ad23ddc5cc453180aa32c423e8489197a07ec66341b7887206dc65e4527856e015465888bd125e036466282830a4e2a9c66045278b8210d42938530954f3a946638433154d22f602386d70dbe355c3578e5f0bc6331c217845388f632f20dbc055196211f45e68f8f173206dc146c47b198d06de2e38f7080ab01540db8427169906de02a81b7083232920dbc98d1559015655682db043a2ac45a681b7197a114c02a8ca521963e3c66282ab051a229202acab1169a0ffc45e805519292ac600f8ab3197a2ac45cc810d1cf92ace00f81131cf92ac600f8aad1f1e32942d08f290dae24bc1138aaf998a0a0c2c14aad99823f042128cc09557165c3ab85e8836f06dc7e08cc092c33cac4fa41b79d462f340db8b99005a3ca408d86d71f2632942288d69198a166c497828b192a009c1128bf50636356c66541b788ce32942288f6105b63e34665866f153d015655585cd00aa08d4372872d048a06dc6f947d78fae22f402c809d03a62aac64a48bd9962258461547d7847a017404e8c95155a30ac1a9833b0fae22f4663847b091232f40858bcc917b0b6c11e861d05722abc45e8cbd05a711f41694aaf9ce632c40fd8b4d00ba171c07f810b02222f345cc802d14c232947a68cc10896027464a8aad18563a5c3728da71f252ab60e98aab8d462fd2530c2db043a08f4166826883f7044c553413d803e07ec5e680a3147228ec03080171b2a04f45308ca5085e42bc3bd8cb0954f2a146f390748c27097c12a82a5190a31c4725861317992a962ca825f04b232546308c7121f21a8c3778c2b15472fd411a8758953f32546428ccf07ca0f34485462d842a084c28b862c953b10cc7914a9b826e0cfc0e0818e94130e4c38b87191a8a1b1469a81c303e5148e5048ba286470e3c19144838a46120a54cc39b1e3d14462a785108adb150c2b64a978a8627ea4a7c55f129d2a562a18fec8e7f108439f422b8b4208aa15fc3b1057d2a461788d908c0f07ac303432387520c8a127c3c3049d2a362ae8f889513168c7f34a83804a3f1211cc5a3047129fe256893e94f70eb45314a7786da1f2253acfb1057640ca534ca2f1d7e2f2415c8bb893af15047a3410587260eb42a789d707aa041454d4a6587262ac2241c529090613aa52fc3af14bd1ab61cb86ac94bf1a2c88c472588121c9252ec409101d2966204852094a30e4c2a081f2949b03ac2528e98949305146b5428d851a2e1c1458b888adb155c2b646c98a9a1a1215ac77f0e120ad4342453d8d9214f2521c4a11c3d28ae2a2912c94471a248044a1f9b623a4a50bcbfd09722fea509c5430ad9283e5f5841917d9281e0d084d493f71564250856c93df1a6c869477789d613b432981830eed27ae22284ea93cb0c646dd81cf1f0527860808b4e93bf026c72749db83922cb24e7c28d18ba0a2463f428d85220a3462849c7860242021e7c357079d26fe047822f04cd26ee008800b019126de86b820a8cc7198c6d58dd4934f3f9432849a187560b7486c4999875a0b845529124932b14e424e84e093271874370498b81d63c324b5c68f190d259e6fb848f030618745744479873e15145aa847907ad25466a68edf12d1253e25981a509dd11e623c8655132525362a79124928b0e4c0588adf124d250e34589b0927f102489140f384ea02f4079903092730e4c4d9894a91db351469a4771895a38f23b7c4a10ae91d8600f804721c209123afcf870c4e1b5c3b7865a810f024404380168e4b3ba471e467b8cca06842784655814600d46a7463b9a9a18b61b682028c27013472f45e38086262a2f0c62d09821942084ccbd179a04245a645bd8aae3bfa2d4c59d01b208a431d860e8b2317040238597003e164412285a900f60d647a88fba8b53165c70e45918b82149e2cb8eda85430a8414a42c7808e0b1c54244cd80662a7225fc1091bad0e0e0898612863f1c947dc42d585aa25ac5a042d58866109c64c424b80660fda11ac13903a600bc29341b58216036a034c925036a0c7c51f8037070e0dd41be8383046a18e419884cd00d2268425f847d087a10c44a18a4d0496266412c831b15120b5415d88b680d328fc18f806903690a762dd8dad13f501a611a8639006e0e0c1ba83310b2610f4212843700d22944515894515ae432c56e829d15c216ec4fd87591b4e0894145825915190a7601b8a510b222a344ef828b112101a621b843d046a18e401b838306ea0cc42f285e30b5a16f403485a904b21952034c0691306178401b838306ea0e1c1be847b053a253a2dec5e30b5a01a44c185e1087a00dc1c183750bca0e1c1be867b129a288c14ec03304b20b5414e85bc8cf710dc21e84cd046a18e401b838306ea0cc433d8a91127119ee2f185ad046a18e401b838306ea0cc412c87610cab277c5038c5913b62242266c5e5006e0e1c1ba837d0706269c2668437086201742f0898304b2)) (q (ReplayFast.packedGroup 6 0x3e9a03ec01d0caa2f340838cb10b7e01dc20a801d03a201f4129c6af06c61d747928cca848b07ec6588c9503a2173c1298c6083f701dc20a801d088232f40fd8cc70b760914642825318c2007c7df875d0d5e07145e68c9503a201140378c2b0caa2e62122c077088232f420a83830487074464a41fb992a01dc2208cbd082a00740e88383190a094c1658c611b12007c19c8fcf02af0d8c66540cb84aa318203bc5e500eb00746ad8672804f0964638401d992a01dc65880751982009c5a6843d003a32145fa80cb18c216447ab89e518e216ec19c8cc705963622065c0751982009c5a6843d003a32145fa825318e23d944dc407797ea009c5a68075198210f40248c951d9216ca013c02718c201dc00e8c8500ea33045fa825918e23d6464a407780ea33045fa8425086e32c465e90cb08f633146638c95053a36ea013c01d04be321200ec075004e01dc658801d01963182085cdf518e1032e66084250bda1d5c12a8f2918e101de01380751ac619ca013cb4d00ea330400e8c61004e1abc3ae834c804f01d4660801d18c22fd40138cbd21ca36ac658841500923b02013c43b022617ba00ec01d179a01d45fa802700ee087416d827080ef330403b8da70eb2042c06582431961032e6628cc10912032a085c5970b5a432c65e89f5099a32c203bcfa90eb63d2c5cc401d80ea330400e8c610b2e01dc0858b4d088a113c6588cbd0e7e39844fa410b80ee105400e8c6100ea33045fa80270bc6055c35486af198a369c3ae85ad0eb60a0c6bc8cc70b763efa03bc01d18c20104638807519822fd4013807705660aec663810b198a07ec0ab8b4c83f7389c19c81fa8487165c84541fb992a01d466089e517e9055e03a8cc1003a31845fa8027125e1b7c357843d0bc5042e00e807505b616b41fc803304e101de5368b991ad201dc6628cb1125e0a2c36d8da70df61d64172810b197a11ec065c979198d01de2df85971ad23314835892e803b01d46608bf50b6a01dc011801d17322d3412a8c711d761bac39980cb19621cfc65e844f1d2101de03b8b4d04aa01dc5a68075198231c475d86eb0e66032c658873f197a113c6d540cb8b6a133203bc07519822fd40e68dab082a01dc6588441070632f203bcdab082a3f343538dcf00863b0a03acbf501962f3403a8c8500ee055c65841bf807e31820abc2cd169a00747c5803f007231845cc8289192a07444da86d91f9901de03a8c8517ea01dc65e8f8f089a2e640df8c711b56055c63041bf889a01046d58c6080ef01d4642807704ba31c4020826318c101de5fa8075190a032c5e6804f021601dc0658075092e04cc5a68c8503f62fd203bc41508a22d3400e8e7d039a31c403b86a90d4e369c6e784050af2095c64a8f7318c1047621184be80eb01d41328b4c80eb032c5e68bf500da010c00e81cd04c2096c64a81df18c20c6403a8cbd021210e403b811d0d5232c46d3844304521e542cd8531025d01d66388bcd00863e3c5cc80750d521a9c6d38d57044608a470a82830af233141218e1b1461047602180770d4e373c6fa825b18e1032e5fa80cb00be015c031806118562d3465885e718e1032e0658c61007e0474658412184c2321201fc03f1f1504760658c6104c62d3412b8c7117ea073400e811c81972fd40658c7104b632140908cbd1f1e11f45cc8cb102af0a24013825d169a04340248c9503a24242090cbf5019631c4090825b190a055c0df81fb80da044c21c81cd03be1e520abcbf50242096c6428451169a044c0e68d330f2d048612d8c85004e169c07f8121082a11442218b4d1962073402490af02ae331c7598cc48243096c6428121037f09745a6412181fe125c013806d0872073409a807d1ad21aa46628da7125d032e0208c8504ca2d340908cb10886370c23e8cbd192a10e40654121808232141328b4d004e073408ec4271d19032e0208c8504ca2d3400f804703a201ec3548da71f0e332c3538dcf0b4e28e451d84d71be632c42218487090a13041fa405581962e640908b4d086e015c0208c85023a00e42e085970bd21d643ab8da71aae3ca46588445013a32546dd8e9700a904860658b990082321408e80a3135a33142e08597146e011c00f843b145215f43ac87570eba369c6ab86af0eb608a4122807b051e0a1c18083b106d61c040e389c68197034c0208a3701962d34023843b021e3e6c16340cb8b82165c0208c8500ae04840658cb1084206fc04d8c950ed23d5c6158bf502721b8a0dfc033013a32542e087691eae01520dbc1d317e9032e0198041190a048402b85c10b2e111404e8c95086e3d5c87c805597ea074c6154041808232940db8b4d00aa298465840418082032c65e404180822f3402a8cb1037e01045e681b7169a015465885c70856119c5cc802d02363d34660844b0fad06fe2448cc6819701045e6805508fa32c2020c02b00aa32c415b804d0196042c65e847b198e171c72f86e50dce369c3b1892f01b2331414181bf008233020dfc5a30bf61852065c2b7019632f44f88cc1037e07ec37c80d883f70a0c14588bc837f015465881b7169a112c02e85d3009a034c663906308be1af4141828b21823312065c1b7169a06fc5cc802d009a0154658847b024e331c2e38e5f0dca369c06c82830196027c72341bf809a01546588fd10dae355c2338e5f08a5) (ReplayFast.packedGroup 6 0x2fd403a8c6101360364141802d1dca026400a40798036329400e8cc10b2a1d646c383ed096e1d5c6e78027089232c43a880291d7a332c5fa8c2b03a608d409c8da318c101be00d8ca50056032a02ac01d1982006c5528ca4804f009c5a6801d1982006c652806f00aa01de3178cb080df00747b28cc080ab015465e8c95003632940138b4d004200746608595038a1a445e68c2b0912331c2dd85eb08ce1d645cc8d871f7219545fa4055992a006c6528027169a007466080550eba186465886af08fa2f3402185b880ab006c652801d1982165471880458bd632c400e8cc10b760a32013c01d1982009c65885bf008a31c400d8ca504aa318464a80550eda3d5c55140559856014c00e8cc10036279c6524027803632940228c7104aa318464a86a317ea00746608027190a37744c18055046a426a02ac01b194a09546308c950e4e332c00e8cc10056165472d84ef096201543ac8da7125e08a46628311213d015600e85ed1981009e0138045808a318412f8c8500aa32c40378ea3179901be00e8cc1003632942ca804518c2097c64280551962428c663806f090232f2037c01d1982006c652859512c101560228c6104be32140378055179901be00d8ca5003a33042ca89f1009a32f43be828c80ab01740228c6100aa331412f8c8500620074660801b194a16542448cc70efa3adc02887590eae30ac6c38d570c262e642338cbd024600a40db809c80ab0114630801d1982170400d8ca50b2a17a43ac87571b0e355c2358b9904be321464a8ebb1d9a2f3461586550e422fd2022c01d198201543ac804480ab006c652802b003a33046d3875b050601542c18cc480ab0074660801b194a16540158da704521d6c6c382bd008232142e0806d08ca183c23585a9197a12ac181862902561aec08c87e4808b006c7a48ca4803b01145a6801d00aa31c2022cc95003a31c400d8ca500420114063806e80eb006c652802908ca119c5fa8cc5064e2e62037c06f18c20074638801b194a008403b8bcd00ea30ac516812080eb0074638804700363294010807700da01d4658807d08f6042403c86a70d6632f45e6806f18c2019c0548bf5063e15e42cc8753198a321414d8ea481530074638803b0272005c130809f190a0adc0da407780ea32c40378c61003a31c42448cc720ea048203ac06f18c200746388047003632940108749133e39dc61582b3067201dc39a86b100ea01ec03c8bf5037a03fc01d813901520d1437f40a980de31845e68107024101de00e810a80df007463880470036329401085a1008a15945fa806f0d521a9c6c38da71b9e03641148f8705060c4c18b8077197a02a423e8df5196102a666585a50506006c65282bd1b9e355c00e8c710b4228dc5e6807d1af23314143860d08f632c42e6899f1be6354c16084a90e2618a203ecc71198e28c47c040778036329400e8c7100823214010846708ca2e6466280351d4a0a846638f7f179901be00e8c710036329402280211429011600d84331949007600d8ca504ba2d34219807717ea006c652825718c2168412e8b4d192a096c642801d196201245418b99008a1aa46d3806e808b006c65280210bc60114122406f8036329412b8c6104b6321412e8b4d004224bc55780d8803b006c652825d169a008464a825b190a095c630807d0d521aac6d386fb125e03647c38cc50506332c3378ea5199e331c1e6801d088e2a7a00ec25b190a095c630801b194a3f445cc807717ea09745a68cbd00de007415d82e680fb01dc5fa801b194a09745a68021192a096c642825718c2178c0228bcd185611f432a8cbd08ce2e6203bc01b194a09745a68021192a096c642825718c2072c26f86df0d5e3f345e68075196211f465e806f085e187a03ac41d0b6501be65e8b4d0226096c642401d8036329401085a1044e0a0c2328cc51d4a331c01a8bcd1f26028c07f813d019d006e00d8b4d003a3304037825d18e101be00e8cc100362d3402ac26504c632140208c60803b01d4630801b169a01dc2278cbd082a01bc65885bf003a01f43ab8dcf1d7a1cfc6158bcd00aa31c412c8655190a3d545cc407d80ea31842cb8077082a01bc7188cb080eb00740ab8077082a01bc65885bf00ea27f4615407580362d3403a825518e101d600d8b4d00ee007409c81d300ea332c2c98059082a01bc3718cb080eb132c6d1406f80362d34166844500e9006e03e8cc1021a318400d803f1961006e00e807d198204346308c95147200f40df8c2b04ae31c409c81d11476109c0fd8bcd00be19546a78b990152006c0378dd30d4e135c6ab8e77067206ec10884c31f4d07ee0868c6100fa330412b8c71084e32540e8812115f6041c7e186ea837f01f4660810d18c232540df8cb121a2095c63841bf80fa33040df810d803a01f4660803d1f1632c41b18ccb192a167c00f8a1106363eca03ec10d18e207ec658807d18c2090c2e7407d821a01f4638410d80ee105400e8c95021a16446428c6104a60a245cc829912fe34ec665859321f230ac32a828b02523e9c4cb80cc8517105403681090c61094e2e08077082a094c00e42898036105450a410d821a0b6c2f2806d04dd091661586551799043603e82db0bca376a03ec245190a07ec65885bf00ee105464a807d1732006c0868dd680fb32c42df8077082a01f46158693096e))))) (q (q (q (ReplayFast.packedGroup 6 0xb62079c0ef06c2132c26f8ed90a7203cc24e89a521da1d0c06b8d451bfe141446c834d120903ce29c855d0a9e12744d290ed0e86035c405880f12ee03cc208817289bf042c2ae897706a1042e1d285190966042c1eb80c502f9133624e85390a9e159c3a1881f101e102440d44cb86c203bc261c1210e8635147db894d119e205c0c28d4311f912fe02e907e86c303bc1b085390882153c24e89a521da1d0c0698d45101e34d40c1848703ba01746fd836b002d0d8607783a504020d847d880d30a720eec48a849d134a140c2ae86e10e86243430e8a5912ed03be25f88891236018c1d280ef018a3b640fe803b09820e94203827505d20a9a077c91b01de101c03182c10983204c28288ee880f14e41c783af093a269452f874d05c21c7c4d8880a8583157c15d82c11e12101c1bc8edf1bf503be2af83c71a9a085c0d280ee897f113c19184bf10fa127429c89a50e9a1c7c43a83af0dc218741c7828f06ae35d443c44bf90fa127429c887305c2297c1c788748957067c80344a9882213c2244c195002d121e0ca815903b1113e76c844e890b37ec1c54453802e021c81f444f82ce0c1c81680bd002e067c0ec444b854e0aac2d18fd880c70e942a3810b00c60f5a203c36b20c10b0615d82c086831a2c3f0432388820c8682b837720b2066c0788f37048a40ea110c54f0d4a25320aac38f075e0f5438b877f12c635147db87190dfa055431e82210645087e062801682ab1dfc81985c30cae062410f857f02aa1a8210fc3950efe40cc2e18d450cae3ed41a081890642087c110840680131b040044141828212d2224c3c31469110e2a28441074a25541eb8011048911061d290b488770f046e28165160d10be05e85191e6e0da40a144078d3e1c320dbc3a103d20c140cc83c520b62b3c87b81b6880b0594062874a87e719e46e341a384ee068a023c04713d10e0e7d6874f1d690dae2308f0a82230b8c089410586b629aa081c6d5020a040c08890ec86c335141a8c743024101e676c8d65205a059c28c80bd06d201e41bb81431e6d07961dd81e51a8a1dfc1a08708869b0c144af43278a820eec4eb895b221d0c7e366878312c63edc329818314650c5e49e90b2858f198432e858c842312b428a418b8726062c2a989b6838b0eac10841738966005a031c1f902e60b1c32a896900c6071210dc55f20c2086a189c4990acd0c0e8298a4685cf104489142d9827a009c71f9122859b29dc10042cb8146075c6b3802d002d02060b38307205a24f40cf808103ad08d634186850ca6187411a41ff86021dda0b0c55f132e12b42a381e702c2352c1eb84cf03fe192c1b6837507de178410b80a520c105862af84ad02c205cc1638a2120c2005c20681c4858f157c256854703ce08546a6863b20c20df475c42c19db20d1215ec19b02ce076215dc4b3034a057c78c419d833a075604a81d4833b064c0ce893c854318b406ec0e301ba005a14ec3c11b890a6e6ca8e9e85330e7c1e08950851f1a2c1e9428d83060d42145c68d12f90a2626e8962850f4184789425780d214ca129c3f9152909160ac8f36848715141d286b70caa0f5a11fc3051c2d08e628c9122846b102474e8e86844f15142b7421185c236ba0fdc09703b5072e2048966838b157c80241bf873637ba0dbc3051efa197c7c241b5875e09cc1c889ee831f0f0c12382d106fe257a0bccd450efe29d20bbc12102af36143564027807e151c0f38409004d04f601f855d0a8e079c25684eb1c7a009e20880691c1e117c230802681b73224647841b191502a60318dc280ab44547754051975a148a023c04700a9001e19d81c900a20adc05486e50dce1ba46d386b50d82306c06c818f06c2001c17180da825700d483d8178824f0ba43c941238be608b469e82390ee609e4324858c824314e44d241138722297a086c01702ee05f405e90be82170e94101410986ee0b62083cbe9019f033c08387f502a62062083c149029a215a067c845101a052c47440cb8bfe3f4a063c127005a015c700895514e502a615b804d047d02860288e7880fb07f40ff836d00f3145c10b40778386073c61a40758a8a3722037c5390d9501564f98b8c808f27a44f98948808b060c7bd40278c8e009a021cbcf13c22e6a020c4c307e641a201fc4ad0aba103c4c240278a8e36546a54021807e009c0108cba804f098c5a1825718da011c6468a9d007e326a010cc9b04c6095c5a18c6d191a10cc0108a150d4e355c6fc866b0035007602580a10d31006e00e8cc100363294218801d004e006c020845d00822d3400d8ca5003a33042ca80430d4e1abc6e7875d0bb20112021c041169a009c00e8cc10036329402a847d0812102c5e680431406101c5fa81bd038e3bcc6154055803632940208b4d003a01dc6604041803a330400d8ca500de31c43778027008232f42248cb100de3cac638404180ea331402a8c8500de31c40208c61003a330400d8ca508ce27c45cc8bcd054a392a03ac01d198201bc63885c1004e006c65285950bd21d5c7948cb10892119465e406f804e0074660801b194a01bc2df8cb1089232f403a8465198901d600e8cc100de16ec663801b194a17fc2f687591b0e369c12a8c610056036472e82831f4a332a037c01b194a0074660806f0b2a17a403c8cbd08ce2e643ac8d871b4e009c3a880291996) (q (ReplayFast.packedGroup 6 0x17e417a84b784de12a6138855d081211647d384ad200a3b1471e40bd8a5a02f2227c3dd20360f0437f42ad8a0a2472154c1d116850a6601482c900520bd4013839d053217dc1548263055a42b4155cfdb05550ab614c82a904c617dc0148563094e009c17a839d055a023c70187790c2210163008a46855b129c20242a98ac600a425382f5004e0aa44bd82ad1e8229ba1edc22d152635b2156c5630052129c25442a98ac600a425382f5004e0e7415483dd14de0f047a042a985ea101214cc029107a158c25380270a720bd4344839d089e25ec15480d31e8242ac86683db1bca35b415382ad053209543bc8611140e162c1878acf074e069c63d8c6d19720ae443943db85ea29ba154c02905ea158c41e84a7073a12a41ee8c7b196a406c5e18379096e0f6c15444b79b56095464d89a918d912a617a864488eb362470584f0889f129c17a8d73080a3d047358a6e880b191453c89bb1ce90f6e7bc836b95123cd21b0c4750a65042e204855d0215009e013868902190b0614c84b70559042e3928361091e3ba433080c58c0a1892013c10b00520f942b18029004e042c1ed839d07ba0ddc1bc901b1a7e3b64160844f045a26f4062866906d50f6e1ce83dd06f235b21b5ce1100be12a21b0c519081224fc71e8ee70cca1bfa0bed0ab01fa05f214cc2ad0b5e0a9a013c027021b042c1f2802882170bd4014402780520b2401340bd8a5618d41c54027805202f41ce8e050a8e360c0798027027a019402c866d05ea09ba05ec029073a41dc2ae8299005223640f3839d0216101424385270812114c84680bd04ee0dac18782030e96146428e893f1c7a0e2c0e9866d0eaa0f6c137410b85321274086853910e6042c2a785670e8635142ae8029073a158c17a83dd06f20e9c1b081a70416034c0c184ed08221024253809d0c8903162ae80c50552362454484b781961842244c4b10c6a2b3c2c64299893a043429c8221111105ce6c4866d0baa42f427840c584d2099c33685f90be6129c73580c5013a104474a40c5818a39142448302821b00a41e0855f042e132c3a5839d1dbe25ec0d2810d0532353482f81e70ac60bd4017839d14de129c23e8172886b10f42188b60882b1a2c48d402992361a2c014431d8306018e6a28fb6805300a448d404f91ee0fac47a403f82d62c1a014c0291e5a07fc18e8c3106c634ca014c0291e5a018c256864f09ae07fc20a8409007e32cc02787330eba10d2031c0630b2110d62fc8ccd0eca330a206c409150d018e0318867081a0482214c2e111c110363a286c51b3d101e430850310b5100e17089ec820714ec08144018a7614dc42743f1893a08821a5c0331e0500fe2048cb3082a0ce471e893f06961dd46394029805212b425b806309ae3cb40ff8415081238f449f8665007e32cc02787311b2e14340de8e4507e2186c5fb404f880637d4200804f18e617145e78f4519910fc63988d970a1a073c64b403f895a38f4332893f0812105401f84b709ae272c0d281ab1b1632cc1288c731bea1cc46cb850d192e073c0e88bf71fe62d3a0ffc563107a3d0a0e1c1c303fe106c4e641ff995610d45a041c3993232742148b3e831b00c42db409183d63e5a029c0331c8100a6029802900c6063449f84b303ba0764048817e831b014c2ae8f2d0052018c2b18a3d147e06342728ab9032a10242ae908d08be118416384df010e087c1f88458831b00a4029809b063a17e40ef83630ce5014e2b184a7107a3cb465f402980c6158c0bd80290a29010e3fe8505110500a60318563008607fc204817b0aba135c332908d081a006c19c84151e5a32cc2e484010e5a1cc46c3870f00521c0a021c0630ac607fc204868f196605ec5fb841509ae010c61681370386014c20187310d82063426684c28087018c2b1854903fe10243478cb3147a28fc2ae908d082a135c0218407036212cc275853308be0b1c26f858f1cc6330a021c9bb00be016402144079b16101c2b2c9130a0a205a014c57b0c4e00a466690a7194d1456191840d8d1e2fda0ffc06302f6158c34781ff17ed0fa64e9803301b50c8e1f487ea83ff033c2818509103d06be10f893e834f153c8754173a11a1454187856482c30b8443840ef835e069c00b406382c203bc03181ff02e61eda102c3af0e861d347da871f051d018e031816101de07fe3f585030fcd05860b080ef03fe08143f083af0f6e1f541c7832307a60d5c20687da8647153452e8716840b05840778323040a153429c8653133a1e2438a8567092e1edc4e280d303950c8e0b0853906451036204867a864703bc3d783230ca6081657f90a104090c8e2a689c512c6034c3c48a41039507fe19181618b2605d44b2854701de0e940b08e0507ae0434206813d0a9a05d425686650aba05cc3d787ad0f560ebc1ab81fe82c305842c9c0ef0b231e642bfc5050fd508161d28167060e08122bec5191ed915e625691228acb2b3c26f4553959e1842192c037064912263128779091114c61d783b91175149e28188d2899702f42654523868a12cc3bd91228a2b36fc017845889bf17c42fa858c881f103c33084f08997031483044c18a3602aa244c279055d101e20384c086c30e94711434d8a42448a18ec40912a50b661c7831c804f12b40139122843f067c2444205840a03ce05e821e81df03bc0798173895a) (ReplayFast.packedGroup 6 0x35f461890830cca219c48481e312e60e6428286c30e1224a4180864f11e50c0e0048a05022d0b7e1dc90c4851b0c0c36142218e5e19941464117822e12743f88117093200243d88925104a2224827822084f321648278278822f23841ed8117001108862828928822f008429c854d0fe20884444855f116614e42b387470d720b7c05a811687b70f6c27684a900110f6e1ed8539144e1d0c3bf854d07721452276c3db09da14e42a785670e861dfc6a284f50a1a20241d98515894608d2286c54f08de141482788be89eb199440585050ee22362022c409008913b629c854f0ace1d0c6a283db076e069c10580d3030613062518faa89531ec4439448585f6406a1edc00907b61ec424243db8a72153c2b3874304220ab215ccc7b19720ae46364213845a405c4ab821307b50ab62b1881d0a120ab2242c87f0a121ff2022c77f1a8a15748288fb712c614a402244838f4a25cc3e14117822e034c7b3446390da25cc41343298d16445a147c3af051d062e1d9818a862f003c18b40c7818e392a122c16504890b0629d8a0885030a04160432586520c920dfc3bd037d113e20a892c881b0084495412784ea049a1b5c3b50eed0ade1d689b681eb15644a04027874203d2004c0270d160adc00483658932249215bc009004e0d941d78497056e034c444854f041a1b4c3c4823486cb127424b82b701d600843e787c3075e0aec2a6871706071dfc11a417d8f061b344b190331f6e3ec4329861d0306034c18140278012441c013841502eb21ec8278564804f009c00440af877610242ae8d450efe083410580d303062de4774861d1c5e13d2013c49d0abe125c24c890b0fbe03ac204802716f212342eb8482801310540be84d706ca0dac29c8009101621cc2a783ad0ace1d3438f89b1117205d428288d8801314e400488730a9e0eb42b387430e8a1d346a286c50e3e082c0e0884280131fec1d6854f0fe614e488b856721da1d0c3a2874d1a8a1b1438f820b1a6e443c4a5813700962a6c01180af00110dae46783658a72246c1d5882502fa15342b387430e9a351438f888902f2082c0e4836483830e4c69b81c120dd0c3e2518b7882fb105448d836b004205f429c87d1022222320bec91b06d600840be853921be0c3c3e2436b923603ac4a3840d0a720ebc462880b06b615342b3874d0e3e252c1b5817110851036412853912360eac0758947121215341ad85670e9a1c7c4a1894b11e605c443342c984e60b221b5c9b111710d361ad890885770eac15d430f85ba297a15dc2dd1f290a8641d82d9107105c62af82bb02e202fc05c80dd20c208520b8c55f057605c4150906101ba09fa164c39903c60c0429e4171874605c40fe428185c60b84446417d80423cb40be82c105fa1054643417d882a0084796817d05010b0646682df114109fe6a68379098218ea0f0c6370c9a16320d8c46304fd05f64e882e31115043638e8715144d00a6134826f00620272010c02905920082037cd8900de448a062c031005e29c4724409380660ff2037cd890c550086086802905ea0e7480d8020804f102479e80c48043143401482f5073a01bc01080611d120dac12840218a1a01bc01482f5004e0e7401080571bca38442768d6d0126026c20486ff14fe05f47d384f10cd224cc3f4409380520bd4037850d1bca015c7088d6d073a3a24544883d00520e7427681e11d1242ac0698689004e14e4308858b061e2b3c1d381a70f69008601482f504ce09bc83882310a1a01bc07e80270ac6129c41e83f90fca008416a406f8ac6113c0378d891c4e38a402d81b1012641a42ae848f1d5a2bbc76b852f143d06c67138d890ac642da037c44f00de026c286868900520bd41ce83dd06f20e9c15b8497004e1534204855d00520e7429c82c10ace1d0c6a2877f069a060c74581b1041638143c742b788121032037c50d0d1200a417a80270ac6129c41e8bc318f6323463682b70f8e0cec037444f80520bd4242844f02e612a2227c02905ea41c424240c5881215745bc844f1dd20312242c55d00520bd41ce8563094e20f41ee8a250a2a2c547738ee9090a123a28ac4a704ce09bc010840c80df1ea403787c68a1b35cc01442a79bf60a9a276cbc71c220a9a268c31b18110d36278834d0ca618744fb44cd9f4e438a261c22d14e235b2244c4ad096e122404e40ab84ee02aa25bc033005e133a244c05900ba4012242c6050bb5113e2048ee6881b1574247848d1d3a117c58743738cd213420d8ce45137606c214cc55d042e06941a242798fee141442f4027804e0432052c0a50ced06c683d81b0842716ac15541b98a32145c4c240a588aa116c044c0332251009e01482c9004d00de0dc8b29039e2cf2013c2990052009c17a85f9013612da013c02905ea0a64013839d014a406c0148213012602241ce82f5089e0bd42fc847504d20784118822d006e034c344839d0aba1024522893f081e401416385190966444c24490ff04f2148c1b983a713462f8420687ff092e069a109c39d05ea113c2fc826f00c2406c23a40a5853200a401384c301260e7417a901b0bf202947bc8e030217160479a40a58052009c14c85390812157484685630986024c044839d05ea406c3448037045a0784109810b07ba125c1bc83a70582411c052899315dd084e1ce83c10426069418784848987))) (q (ReplayFast.packedGroup 6 0x159c0698183092e13046fb86630822101c80b8a6504ee05140d7416f807e238448d82bd1112153c5dd89990fe2057c2a780090756075438b8d45041a34d406981830982198c203816f14c90af6444800901020ab629c83f10fe107561d583d50726219a0dbc4090946025c27941af8682005a0cbc5f70ce50386256855d0812128c04b845707de06bc23080e1091906260c1816f828a07520a1c095202504de0b78d330cc5008e29d83ad0a9e1d0c3a28d450d8a34d41068d37026e443a00ec54f1a8a3ed469a820d1e8e24e40c48023003901e60e082ac807f01e40a18197117200fc467419786d2050e479807901c6065c3d88143068e24620cbc0e3007e038c03c8415032e008449581b7057a1f841dc853b11f6196424e869c832f10540e082bd0fc20ee42a688a104e6417482a81970d86125c24f88fb0efe242c4ae823512550af615e803f807e0a7215ec855057a24ac1d18201061313dc48a419787720c1482d89d50f22034c329823d0d06354416240bf893e415203cc0bf117201e418480bf0d160d9c424819181d615843e4898b06da06440cb893d062e09fc79b436793420d9c448446f8f920de44c587cd202a11ba184c0bf029e204a05fc0bf00f20c241b4834722390da60a7880a8613050c004423787420c22046c08d026905c616e883482bf0b7445940bf817e01e407183a10f920f3c1bb823681c7053c41240bf8d1601e40af81711aca40b405f80b901c505c603c817102bd050e0a1816b0286066c1a0c08b03ad05c6459853917760eac16e82bb0e2e1dfc07585611316065c3648a5f0c3a125c2488461061e0da404581de82bf01e41e5856308e205c44cb83410c3a03ac86a898b0d1e2f3c1618c731b120194756815e8683053c1a0880309ee2002238c471029e1fe21a0c3ab06820aea238c9a1029e201a1a0c7170efe1b22194c02d1c55061629d868b028d01e647081850652103403c87d50d1604847ae87431da6239203cc0790fe10c26327909d1ffe19dc33883091fdd01e63458185065201e417083ab1b5e219a194c3290faa0ca41e58341030a13b40b382bd0746293c49582010a2e11c486f83ab09fe0b7427b87c089ff0f5438b84f70efe13d64ae87d889db1f144d087a686530b841e58563082a0ab617e896a822312740884185829e1a2c3cc881310160eac156823f163e265c32787f9030a14ec4a28806855b1e640048539093a0ab41944435875a2802137c26f04ce17dc852422189da10d411044ed885610dc21c8b62895f2dbc2128b688953019c0d941cd839a2ce210ac097212d050e82c830701b9038e1b485190a2e085c10a837701c60374547814288df022c1b4430b86160574257446388ba25fc138444fa04a07da1f1c2df0f0504be24b812e82a302540ee4137826e054400e421b88c2086a118c3cf011608c21efc09703b90bc6178906686cf02541b340e785ee04b413b80e7002d0f6e25189dc879f1f244c583790322065c1b4901720290ece1d78d5486d70c041ab909486cf0bdc118c98b01d606440cb9017025906762fb823104e1049e82281690339048e17b80950245037e176824720ca037c09341238246292a06fc0e501be26fc00b43478cc6025c6af430f82b605ac00b427784ee4052186c4a108120c0e2bb8e3885e702a424842ad902a1964410428d8ab63f92140c3c3048e197c1864179875e1b0c362817915b109ee1b8827b1501080e4b9900b0d85057e1d18a4f02be24f410142798cb20f3a0dac2dd06ae0c040da418b86ae062a110cd1d08662dba0c2c3a103d20f14182901106660cc45678acb064a197c0c241ff85c21fc20e0c2812161068e27b88ac830b068c52941758f7a25cc3d1414f801213fc49540279bda0e240134147875e2512021c49702f900260048d8b0086209209ec14f028e007208bc2e307222652021c0430ac6113c021800905de3bf2021c8890086045c24e883d209e15fa08bc54f0a72159c3a180430012158c09e868f022d04f629c854f0ace0f7c1814117808a07fa082c3af14c5010e0e081170012041414681750a7203b42ae8043027a125c24c887f12120bcc204835b0a9a1874774836b06ce296a09ec6530651010e09e804282eb09e4082c117044214e4004854f051a0c3c2b38497121211bc0c283b30d9e1c040ba835b020a0d9c1a3865305590c3e146854f06050ab6076813d0e4a0ab2160c2f1048e0264838428d801219944ba4117822e07061108414822f08840e0811710f60b042a685390ace142424b846310fe0ebc14642c18e8a1b142314117822e05d62848174838307044444279844221f20e0c2210012153c29c81c10ace142424b82c102ea09e41d685090a9e0e4c1ed81050d8602bc47f417582ea242a160c5090cca0c3c08bc11707260f6c160906f0d860724476430f921603b439241c1861e153c3a187450e9a3514362871f08de23f469a81c110990f6e69b83930582073c837430f95aa1d0a110c00913b20882179c0ed061d088600483db1112219c17983bf0a9e1a241f188f30c421b0c6a2846f1f6e088448443db80120bcc44481170a9e0efc1ed8d4520f211bc1bf8ae312110f6e29c86c3138225cc4798d3f11650c0e3a18d4508de242208bc50904f10026470811700120c0c01083b90d1220943f888b30a2209cc4448509124a) (q (ReplayFast.packedGroup 6 0x159c24b817d0406241a0e5c04311e5020641a90ff03d6153c0408567092e217c20384f70396218a0f5c043108d04f61c9853b075a153c15981eb0e2e1c646a286c51a6a08340f9813d03e907ae1d68f9505b20b6c481895f06fe1e4a0ebc6b30d7e36da0dac5f908c506261c9853b0e861d146a286c51a6a06240f94081875a1d0c3a68d450e3e34d416c8f95030602020d7c0611111068e4b9889d032314fc447416f80c220a20b3c061008621d2040c08105e224220abc17f03d6132209bc30106ae381a091c1690a8e38d4267864b1d21044e0ab856681bb0c5c06e8926814b02943f040dd872a0ebc0898285051d02960b787da80f3010c0bb888e80c3029403085611b1601e41e0829d1dbe003404790c88117125c099406180c20414484406181ba04dc091816700c20d5c04588b082cf029416690dd106504de06e854d00c20ed4052813703c6362c0b382df0f061a0c3298ff11255059e86e88dc826f037405282cd21ba219206ec0a5059a0374159803f12ba1e2c38f813705b21ec44514137814a0b3406e83b1056600fc180895d0f0642240f1839502e21ec442940dd9b1622346c58539108625743c5871f00c20b641ca8d8b0f061b143d880dd016e025c2274123916225ec4514111871e059a06ec4fd118d0296052843b01ba0294088807d125504460918d8b11b200fc0218f5d0222227444a889305c2059a088c5390222245206ec12301ba1faa091c4f71256029403ed05903360c840078165059601f206ec191014b04dc6c5803f02ee04dc6c5803f072e048c4bd81e301ba02943e587c10fba0ee415d8273036a1c6434d87d905fe0f1485c4123826e362c01f81771b1600fc09b81e301ba02943e587ed02461f0209bc85f01bb14dc06e81370a9a018429f86c30d8a1dfc3a284f70ace140c24b8d8b125625ec0cd81a3081208d427886650a61068e4bd890c826f037405283cb1b1600fc0a983af0382299206ec0dd021a25ec42a40dd8a9a362c01f83af071e0f2c05287a510620f5438b877f09ee24ac29b83e70a06125c11a885a814b435409b8d8b01ba1ec486e80a48117415c1bb819b20b214ec49c81452076022c0eb40a583c600fc0528901115223540da890e814b078c052816f112a268445f416f92ba34e416c41379b1600fc06e90d5109604dc86e885c826f25743c5871f05b2068a06ecd8b007e05bc29f86c30d8a1dfc38c813709ee00fc06e8105035d03760cd90590a9a4074329894f03ba022e04580dc835f0b6446082bb112d05be3d88d8b21ba13dc428883f02de20ca052cd8b21aa232447b80a51cd9068e3d8884e82e30b740b3c357076504de3d8804309ee04dc6c587c921ba43541d3889f11960b2447c4137807e1a5447341239eba1f641f184f4821b13dc495410583320542052c89d05be23da040c171108101866c5803e8087018418880430579018604080a50622010c03088e1076e152c08282bb0e2e35143bf820b09ba2672082c3110086018427e84d7123224343278f2d186101e62b18078814b0c440218061014a13dc071839b060a427449440a58622010c0308e591211020604083110086018405284fd09ee158c34788ab0c9e30c445340a5860a0c44071804300c20e6c84e81a2813f34cc3df40818622010c04f80608087038c09b80e30086048c6c58081110e362c040856302ce21bc1e585390c6e1a3c052810d020a1ed20b3cd8b010235dc43e4081808602040b381af01c5059e071804302ce0204184892b049e13dc48483670fd1093e040831e82cf059c1d181e7060a0f0c1279010813f396444d408186120f2c2b180e30086020431b868f013e14e41c880a509c20b8c3f8409f86120f2c2b180430d1e0fbc04f40a5892e160c41e840904fa137c052409f8622038c040830702ce36e404f8497107a026c2fc9072813f153c2b190ed0ace1d0c6a28d350306012c0ed808f0136021404984a7002e348c60b809f1d4d0c26071804302ce40841dd892b1aee0c221ddcd7722121f842a78563093a159c3a18d450efe0eec7db86850d3a424c7d843ef8a6e22b200ec53b02060eb400e43998e860814805882e8087010c1cc43ab81360772021c043125213dc28187f11256249407684a30395010e02188b2863f068c49540438086219a057c92b09ee2182021c399008643fc82686c50d863514057892b14aa13dc18f8902815f0e642a79055093e125c87f904d0d8602bc4924043a1fe413436186c50a9e415408183ab008624aa1d5cd4514aa13dc22488f68733362c4444369819a0e121b3cd4714f5092602f8fa281070cac77b406b81060924035424f8c46093a1a3c37f06e20cca1a0c2331c490c5e1cc853b03e5058e0b1801685af0e6c81442ad85da09d41d0908e842716142c0866683cb17e41384123812a4402030c92b0246238415e80610d1207947ef87f10a2222ca0f2c2130041018647082bd024600240f2802105f201820f2c009055a020443388b304e625cc1cc86c30d8a079418f8908857b00fc444421385f20f920eac65503b906be48889ab123d05be4d0886482871c7438a81210f6d048e20a892b11c200fc48d800911120af40b7840d035e0b6c030c3a1060e18dc04a81230286084c0ce86112132018422f82d6835f002429c854f060e0eac0ea87170e3a351438a820d1a6a) (ReplayFast.packedGroup 6 0x7f421783d680d715840b28159048a0d1413f4061940a1052013c02703e5010e09190448047038c00ec045003a0be40118365012a03942a780bb0a76007402282f90ace1d14362839d07ba0e9c0d380d303be07c40964027828a4082011c3db013e085200ec91b01ca04bc035804505da007404b84a3021900760118929008a0bb401380bb008606f407f801d11e5008e05d83930a76018402280ed056601e405d854f0a76010c0de80ff003a039c0118567092e259c20880810a0623aa040c081060e005a073c4f70a062482030c54f12062474030831280d704bc072804505da03b403c80bb0a76039c04b84a3026202b488786c31a8a34d40c181fb1b26102c03540e786ca039a097c0e501ce02ec1b28097072601142b1868f11c205e469b814505ee17e483886751d8a07ea086c19d03ca360411783fc81cf153c05d853b03ae159a072c04505ee01141188888817f0c5405f40c3879e030423740bf87720ad205dc867008a110406183a503fa056404a80e7008902e61c7814680d70394035408b8b0a0a02040c0c10559010e141804280f302ec13b406f837a053a031c1e90a4501863458204808b22cc021c1af0172011402180610fe24174361904f010101860d780b900c6010e03081af0172010c2a787e7107a4152030c1af0a9e02e405f80430fe101460288c58808701e40d7854f008a018402182fb012a01bc1c681512042060c0a280b90a7607cc36186c51a8a1d14104856701a6022a05cc04500f22644433406fa05e3f7c17d8095090a09bc0a8902100ca05b40ae81bb04a205cc2c0823a808b22cc494812f035e01bc3f884f7125601141a840af83aa077a04fc09703aa270a037c929013e01e405789c302ca056404b839f205e010c08684531d0602e46c185190a2e01bc17d826e815f04bc494409f813e24a2031c9c307be05140c1831700c61b0a04fc09f00f2010c0978097015e270a097c503124902be0ee819502fe00ec17d81e4813f027c0e5839500c2010c87f891f015e025c2a78143138607740a28183032605fc01a81f30d861b146a287450412159c069812e8287270c04b8feb03ba049e09c81ba80f3246c03c88b2822f060c0a84079824e01e408b412780f2049c030816702860aec16c887903421994821887280f3049c03c804302de23cc2a78391012a05442438e830306067c69a82b7127a35141ab8a910e2e0aec462416f82a201840938079032a067c49e9045110a140c0db888082bf05a425681231d3d045e08b87f0828f0ea41e84127824e0ebc531813d8e3a1c5409041278fe204f449581af00f2049c02188f304f2242209ec92b020713dc49440dd82a61d0a04fc061110d02066a2877f027901e604080d3013e0374081806110fa14ec0af8175028e01e20afd00d0d85051e826817482070204069809f01ba03b40a381890a9e010c08181a2828f018404f887c82071b0c4678d45158d037642a809f82fa03740b7854f0102034c1d6820d1a8a1c5c36686c51a6e0514081814700861ee416c87bb21ce057c04f417d82de051c06e854f0102034c1d6820d1a8a1c5c36686c51a6e05140ef810300860aec3ea81b505b2023c3ed87d102262af20b7c06110da03740a38061030a1ed20afc4fd1255051e06e808101a6051c076854f075a08343668d450e2e43f41c983d502be22320a3c19100c2037404080ed134221ca089c1930615037604080d30086044c0b7854f075a08346a286d30e2e1e240a3879b105a0e3c16c83d5105e0b6c06e8830828f0eb41c88a7b05763e54837879f0f3a0b6c1ab80dd0f41044e040816f0a9e034c1d6820d1a8a1c5c07688370576210a06ed0330c3a063a040c0610086020406e81470a7605f443587bd111e153c24e811282fb018404080dd028e21f42a787e1093a41520a3c85501bb018402181eb01ba040c0a3817710d1051e29d814681bb02043e181f503d6020402187d30a9e037424b84830d861b146a2877f02fa34d44ce84dd0fd907d603080810f6d07ae03081eb104e010c08b882d071e14e41f88995024220ac16d839883d702043d341d78e861d146a286c51a6a3bbc69b40dd8a76078c2b387450e9a1b1438f80dc836b1b0c29f87ea8313228c4b986c31a8a1dfc108813d9f6e258c26e892a8103020448d40e1833e0b9a040c8b3010206bc0708867134225cc3618d450efe084469a899d09ba236a070c1af0102219c0708189115e010c44882b3027a075c44c41898086224427e818b114a0b0444c40e1836a0384159813d031224220ebc1a105e106261d681ea81c314ec2a78043031223c42b3849901c223aa0dac04309fa075c0c581f5012e128c1d690d905b606d20fac3ad11fe07ae86c82db0405075e47589730d8635141608a5511c50646030886e8103020403089130802010c27b885503221b143a2887b0a9e159c24b817d122d06464b9819082a735143bf82891f6d00761c983ad0a9e14fc0a986c302f229946a2801d1a6a083427b82e50096075c37b413d85b2007438b4081835e02040e5813d115614fc3618d451a6a13dc2818183115e1304452413d835e02040e580ff03d6268409e88d683d702040e583ad0a7e054c3618a651a8a0b7469a84f70306140c0f588d10982236a0f5c3ad010243fc0e5815314ca14fc362871905b213dc16d854f0e8a)))) (q (q (ReplayFast.packedGroup 6 0x3bea00ac825028a04ac09d8e6f04ce0bf4157860b00fe0054645407f83a201fc59b8727169502ee88688250176036e73782d481770cd433580db039e2fb42128bee817307345f340b58e5615c203ec0b3016a20da037c74f07ee00cc0ed4063a1ba1a540cd897b0abe417c82c905700fa07740ec80f106fa051487b802f1e6e018c4e485350ca61a5c00e85750fe21a2405c806f01760e4c081406f919e23141c981f30d8a1c6416c806e8173210c42a884d05c221241ab838f060202e415f8716820726cc20141019882071c5ad40f981f210e421b841f16d503e6257843d084e34a207bc5191ec503ce1b68da481d303a462f859d18a903a62d0859f1945039e6868d1508ce2eaa072ca5110c103562aa80d481c70a7c2a940df8a363c5a06ec57d1b9103561c983ad04161b3452481de818740f441240bf91e6053442f40bb803a1a3448d40b1894a185a057c6891fc502963468a98814704641ec81ee813f0bbc4704097908602c4446408d88f20072045c36f1cf5021e228803307f502066d4800880030cf4313875f0cb60004755407f96522d1c7eb8b3e80f7136c65540098012142a037cd8b038a22da032c0a30236411a025c5071229010e2a28d650085010617b808c802300442308040809304cc0578134808b0e4c7688f26803f0db47ad4015967a314c00f8c6704ce09b42e68015191201145de8049084e375a022cc53167a286450d804b191a1134022847708fe1ca4030c03703be2092025c5cd003e108c6fa8dd70e5a03fc0878da7171600e405189ad1922166c7c84049823a04046468f8f1715005600a8bbd0b9a047c20e85a10092007c35386d70e462a1403d80d904520fb405a8283029a2e2c0258be8802b10742d08049003e01841f680650d4e1b5c542807b1d8e036411480ff037a2e2c141814d002a2fa401a8ee480cb107479440618b9a09aa025c035052901166298c910b36173459e801f1f1e2e2c87d8e150ec21b5c36f83391b9e1abc8678427183e28346f98ec7037a00dc26b807f1779009e013886712560e4402290010d122224479810501d224240b888e0808b25cc361831d02a1009e49580270096406402281051132045c09b404b808a2242013c867004e40644798889031622cc06f8908804f40641c98541111223840bc8026808b129406140439236007451580131256057c03e8889007e22cc4798013125600742ab85450ae21a2453d87171a8a28ac38c87391f6203547db804b0efe40cc17180431252249448480b515ee17f40aa4043802624ac00e85570a8a15c43448a7b1b921c6c35c82e3007e160c24b8e83140e01b412a8259139e046201fc013125600742558954804707fc3e84013802640f400e401391e600740119037003a402400e86890026008c26b8045007e362c032804300c2242413c806b022101960b490451f8e3ad40ec80150375011600e8955010a00744aa81dd00ca017c0c1803f004609d4344801305d20b3c12483a70c3a01142a886850f0a1c043a0890880c31f6c1b587b6808b3664021c90d09f2245201fca2b0039004e00e900900460f0c00e854509ae1a242a8801302d23664100904503b2077c13d836f071a02b40368e4b1456010c81a85211b92091c3c9861d092e0d3c16d86530cfe1e1c3c586b90e3e3dd408c87e0802700743448a2b00d2008c00e803f0a8a37242ac84d70026160c13e8044807f3ad45aa838502ca056401f4045803a1514011827b0786135c0f38015008a077c0b281f90e0e0fcc7fd4045805a1c1c0458e66802715641e1854503ce0e9413a895507e60e2c009824d01f212d41b08108807f005c1b78f208047007481e88f3004600fc0228ff508f215144b68443118a233c34481c10221011600488df007f00fc011801d1fea11e42a2896d0d12246c1708111121100fe3e88045007e15140118ff512da1f6c0ff868902210116011803f08f21f8201fc0090fdd008e4708023071e00743f885511112288c4cc402392363fe400ec92d001300746c580088043240c5548882803b008c004803f00c205dc010801d1085008e03080230fe10086037801d00120084405401d80de20940048097003a027c0308009007e011409e8080808b0184004803f02ee215200ec09f003a01840118798803b018400e8045081a44442a68009007e02ec3f080a50f4e416c0cc8113017e03dc07885671b2620f404381da817f078c1c783b90e861d143a686c50e3e440c1ea80bf07a502ee030801d008a103427b87ea813f00240108824812f01846b98044801301840118009111102061c7840280131fc4004892b00c20374090406b85c621b2010c06100d60112004c061001200840224061882a0204344806115322222030c08100c21a2407180970042103411b8102812f020434488b305ae01843f8851111c10206479841501c6018434487f10102264481183e5210624a41d383bf111223844a680d70da21bd42818925012e38b4459409785b60a0c13982c51a6630c411e8d3b13bd0206344901f0d120f9416d8867072e01843f888e101020f044bd8f1f12560e7445982730162417436186c71eba158437986f11212353414984fd0762034c10e8925058a08f44ef40819112153c03087f111c2449436686c50d5901ae0408159048a01ac00880f2810311046e28377074a) (q (ReplayFast.packedGroup 6 0x4f459f4013802624aa0d2c14d027a34920c2c32502fd028605083430dd904a60c28c9c824b00742ad8227003a15142ad8129024a18ea0d1d02b0039065e2ab85430ae212b489784cf0b6219a403089eb032d067659e81c7183d066e233846b16e106662328b1a832f0fe46ad84b700c1064e2a280131fc624aa0c8c4a1081211520c7c88910ce0eb486c418d85f6246a0c5c57d1fc502fe05f8c2882f305e4655813d193906260b380c1193506160958cb482fb329c0b38cc282f305340b38c9882ef150c498417599b204f466a417399ea04f467d4171829a33c203dc07b184d043617b810c82df24dc495416d887e24920b4c4331249059e218892482cb126c492415f885a24920aec43912490566280892482ab13e4492414f884e24920a6c4251249051e21089248287107c492413f8836249209ec419124904de20b8924826310f449240c1886e2492020c0c10081013608d8328802b013400a40ffa0020072021c0ff0085021e2d38086825f151475a802f0f0104b6533861a825710ac492412389a626340ef4105845a160a080c1050201048623a8266823f141c4924019977a00645e7811f177e249420c8bc108562f0c23d8bc902422f2c335867d003504864928433164e10645e08263176e18e425c831b0ce21dac5d9825d03921c145dc4019924a047c5df842b178610645e08433164e11cc78884d704c62edc4c489870cde2f2c5de84b9063600742b584e71b62006c5d986270392190c00c80088207040c00e411f931a04762d3849300c1045e26d84d91875044661c84dd19f902d62ab80b480e701cc492410f8caa00da086d017054d04160e881048213088422e8924820f11a4569410583922cca055c529096602ac00b410380ba11cc08b841281f3116c07c892481f7039c5d38465175103c60e1892481d70fac49240dba1ea0cd2067c0ff0086007205fc4db195d02ee7ee803e81730fe440883f6811b151475a83d71cea015c10c408380ee209203fcfe102f501de0bd8036809f02fc12940158b8e3b3a002c01d000a123c25084a51d5a157c24a80770016003400a83c507820f1c1b6837700c62094786807f1fc63a740578669017e0ccc05c817b006e39d4027407f96aa132c5404005800a00541078063006b2f844124005803a0054186820f01d601dc1e083c706da00bc01e803516aa13c489185191fee1a2403f8005038501fe00e91230a323fdc34480b880ef01dc00e855f092a11841434077802a083c1a284b32245005600a8299002a157c10d8494809701dc5f181c91801005600e8303002a00741868924802b020c00e80150abe033c1b88063104a012c046839b073a05ec2c18a8b00fe00cc01b407f8b0605ec412807f211a16342fb818d038501fe846807f134d012e041801d002a157c10b8ecb08ee0c343e480cf00c6209405d87110066423402580db0ca201fe2d2807f039e0fa206dc37103c20e847d0404b80c600741868711001639d475a8033104a012c0828825014e283a025c063003a362c1868711001639d475a8677006620941328341141e0c8c0258c77083231e205dc00b003a157c18687c9019e018c41280db016a260401b803b017605ea06dc063104a036c3378037007a070a06dd05f0016362c041825103d2007400a83750abe085c765847706e20dbc2b58533211a13940cb858d0c12160c07182a304cd020e0f4801d002a0dd42af82171d9611dc04181b90a6613942f98672810706e4067801d061a16041fa81e9002a0dd42af8ecb08ee0dc40318825020642140418104819f00541ba801d03d2045c76584771c7502fe54a803d225d005600e80151d95029e4798149017d01fe03f8c0b0862304a03fc4250832303a00ac01d02221284252870b035606940d68015070e018c2af81e901e203ec1a2847701b6045c03f80b5014e03ec0318755104a00dc0bd8d490cd60d1a053c7111cea0f84027892480ff07a400e838708ee045c25280f101b606941a280fb094206ac0d680630abe1a242b5868d0a66139403f825102e616042c3810b07ea029c05c81c304b2042205cc10f0fcd01fe34684a106fe02e425084a50e2239d401880cf0d1a013e0188033104a041c1f4807f039e0d641ae804f17d5041e132844b03821fc403e8b88819f006c1978107019e2fb47478be681730dfc08e801b104a047c090817b019e02e40e88bed17e239cc0864121868e19bc6a4411f96722d045a48e731d1e043208ec825006e00f40bd81c30cde0cca08bc5431c1d0446181801c821f216448581c511a1043647f8859121624741d48044809710a402541099cea3d7a00ac0150916007425080690a3a02ba00ac01d0f923b2c2af821701e2036c00a81090aee15ac1f04109803a1f24765855f042e03c406d80150d1a040e00e855f0ae1036e2a282431501005600e8303003a3b2c2af8299061a3b7c3e4905f1b1607a41c58063104a040c2de84eb016a02f4886801501b60412000c5cb000104161888104802b16f48868311104a0054082c03700620d04337807e802b16f4192813b0ce605cc00a410383d200742af82171d9611dc14c830d1dbe1f2482f8d8b0716018c09f84e50bbe14cc2a1910d0622209411980bb002a0cd4335807f80fe2fb40e78c8a80ff01fc0e78be517d627e45f7407f97d2324c6448c8f0b8a) (ReplayFast.packedGroup 6 0x3740ca809303a603dc11082271c6e08a4142851d01be01d40748fc902fe076c2d186110b163ce42c181e30cde17e454680fd05d229bc05d8c5901f644cc0e640e983c619b406e81a1032a024c0e980f7044213ac03385a30c22162c79c85830506042c1148285037a0c440b583a1021a03a46d980bb151a2af40838c5904a2088c36e8c1b050e03ac3f540e984520a140f1866f0cda006c6d98165038e326c49d8c588127078c074866f0452077c0498190850f34246908ce1067a0d7a0c8c1e30d12089c0c88128820b0e141e440e981d2041419a40e983be08a404981e300ea135c0de90c7050e09742d18f3904c619b4308858b151a01940898289001203a400d873d0c4e18fa144c4bd0972285c6088c0700022fe2143c229044e078c0ef80930d1204a40ef81d90452024c22a84e90ce607ec8254285807a36d20c7c0eb122505de2bc84ad03a605da00ec18f0039030e061801c825304a400e4197832e00720c9c1930039062e0c5801c82ef05dc00e42819e62007213fce33003909ee3b7801c84f3290c00e412f825e007205ac0b5003909de704801c817302e400e407580ea0072027c04f003901fe03f801c81bb037400e427594260072139c28d00390296052801c81ef03dc00e40df81be0072057c0af003909be1c1801c84db0a2c00e426b92fa0072063c0c70039099e526801c84c315b400e4257952e007212ac5bd003903d607a801c84a7260400e424f952a0072126d12f003909267f2801c848b387c00e42439bc2007211ecfe3003908ee7f0801c846f3fdc00e42359fba0072119cedd003908c674c801c845f367400e42299c760072113cdc90039089630b801c8443155c00e421d8ab2007210dc543003908662ad801c842b128400e42118d1a0072107c571003908362b7801c841315ac00e42058ad20072101c5450039050e0a18ca9027a326a0a1c14302563262058c0b1003907f600e852b0a3a14941c4852f03f9080600e80690d1215ca0ffc4731d3907f62b8912d018507ee2d185ab0ce507e627480f08323064400e41f788f60b4a0facc1f09b6322a0f9cdb11de503c622c80f083c327ec00e4039a25a0072019c0270265003601380330071002e006800b005a0a6a0dbc825036b0564495419d80da07440ce4113972e32ec2338ca2812716b404940238852008a05dc1650fe101be00e81a10086044c2569003204e208c71d854305ce1a24239806909ce07b400b8d93096e35c2021c01d21ce3a0c04781a100de06d42ae81bd067219ec5038665139206dc7f181f3081e410c12a825d20a60374346867308f6010c0bf84c7062207841bc86090b060a0c0fa8c8f193a02ec62d41f582ce012e6448c5506be36f402540bb9f060362021c0bb0382010a0f9c259140d07c60ae814302562d7a0c7c68d0736193c18289ff0cee09841984039807204d205bc14d171d02363d380b70f89012e2cb8224808740ac025898d00862094046818f039e07240f88711186e04f461c41f1980a04f46014043a056010a025d02b0096010e2a285590ae21a3402187f0809740ac2a2855903ce20940ac892b0912092c0b8805d1cde39d4898837503e236c402541f183e204ac0b38cfe83e333cc0608cf4811b017478888251cde023404e8e7504ba44c4025836f06da3914274834e822f13147ce40e3855e16ac0714111822e04420f7c9bb20fa06ca0f5c14f029a04f459d8c7d131a31da0f2c26504ba0b420f1c5750039076e013813483af36c489041d5977e05a459341af84ca09741b8836d05a212040d741cd9a1205a45ad40fb81f6347a0e5cbd717a62f6c0008bdc834f069c0b4814f1931071e65181691695070e59e81691911063e676813d19dd06360d790288143172c050415182a22d840a78d1682a305a409e8b68824b33dc5d08291116503ee0b48b7281871a242b58256808b31441328b50804f009c061892a804f0bec48d801d2056219c07d812511121a2406a8027075a1a2416d89291e4e0114361835b1a8a24247db906d0306096c26a412585ee03ec16d818e81ab409c00e40c3804e13ec06a80c3132e24a2061c0c3004e0bdc0c68867224e22cc87e86cc81ab0b6c01380c305ee0bec48d8893086a0d7447940c381f62222013c027003a030c412801d02a2060c8108145029615d43448124804f209406a818d012a0074741902b004d063e0c788b2824f0cdc00e40d581aa209404a81c301f607740308067024d070e06a8825012a007407d81dd00c204e40dd805f0296367206ac0d51049049607d82f705b60634444886717760eb41ea87170e323514362850f041503560a5801d012a07740c18e3900ea14d404a80fb031a222406a8866820f3164895802b16c103ee07d801d05f60bdc2a090d5020e209404a90211afe248c0a288b3016e07dc361877f029615d4344892b12ba2422083d0d501f60b6c083818d075e0d344b8410785ee22ca07dc12510cd039e073810701f5052e252801c829321840a488ef029621220dcc14d168106b60d68b44836f145c28c8eec82e73eb41258134821f046c087412982fa15ac0c4812882bf2e340b38b92828f19946e0413782e6051c64e81371955051e0af8147193106d60d0815082e732a464d813f196905c60b9816702e106be1b68e9a835b059c59f41ab963604f458e41a79682))) (q (q (ReplayFast.packedGroup 6 0x8147ea860b000a168c33782650246184400186010282030a002c061006a0d2c0bc4001802e018401a806f041208141088689000a1c440cb8043032a0d2c0008583007e37a40de8059030601b40858069011e37ec05581fb0c22032c06980c7157a0944014826504be006c00c40298a620f247a981970176160c26190c7017a0e344998885040e1b446a286b90e2e1fac08a80b3122a100c150400580c200d41a5800504ba05e2002c06f00c201645398017013a00c42c1834b006a0204045800f0052112c3368f3906da00141a78e8a810309940bc403580de082400b820500c20d2c085860b0d1201a41ff835508e6000404880350ed6075c0f4838106f6000c7458259069d00d602e8e6f006901be030822706961a24094801701760184040805d02160d54049809d006231647378e750b0601bc1a585a30cde3ce412e82650c220314155860306da079408984d112660ae445a408180c20d2c0564061802e02ec0308fd70102042479c80611fae021406e80df02120874179809305522092040c0611fae042c34480690412070c0d3808103ae0774412819d13b5020650e8169126901e60d6813102d23272020c1310371005e0a580b5002e08740578689024e04a407b866d09de020200bc211021602d405786892242049c09485a3002e03b404b40178216009c09390e91dea034c2c18235015e087405891210126209405c8067030601e40878135002e431c0bd804101de14c44998885040e1b34362891b0292039205ccd8b21d2099a05ac0af015b02b409b40af801a3c0a056cf3904ed02a629984b7050211840b14017874203143408016812f18447598404810f088410d8488810b07c40a84081804e3c44054813280df086c113404fa216021c01e81de8097087411d401984ca006409e8d0a803706940a6813d07fe05d46078ce3063225ba00cc3ff027e0412004c0010136023c05c83f706c6074c06a8689009d000603180090032000404d8085011e088404a81bd012e0a0c01f806f015e01a404084730122005c0f68db109ce07640ab8311045a012c00d8167184e316c11586dd1836323c19f835e8097322464e8c2100360cfc025408180020202037c0ad0012000404b8019008a026c03782090cea05e423e84e9016a03ac49440b582fa30845df8c891112035c48d898f04b20ba4634833b118502b604a87f08033026c047801902ed02ae110821f09ca02860f682b0812f02540228097019e1fc204bc095013603340af808d80fa1fc2022c09b04420254136823305ea027c04080cd08fa0114444815f01ae0232040c09b02f101165df81671789006604d80850442035425682810d12074c6c980691cb607b42ee8102802b19bc127400789e2448c3368519047900060228265046609741318009012a00046458c7518ce314c23d847d03ee070464980fb17790006022825d04c609940048001056607dc62b801518d6001c00d40158cd61904657400789ae194c19e85cb04821ba4387865b0c4e02d43378cae80030994119825d04c6135c003866d0cde006c000809501f900066288c650002320a003c04504ca08cc12e82630012125c04d809500da064c06a80ad01561e1c35c80070fe202846288c651b1a320408c8a2f002a038404b4007815a002404d804504ca08cc12e826309ae32cc23e8019010213a400340ab815a035402282650466002404d80d9014232cc23e80ab003103660568009008a0994119849718f2363423e80aa815b08f428c80d5008a099411980090136088404a847b09d631e433587f101b232ba055c09b047a018c06a806f0a620974131826509ae06f47568a690102194c33584e9000e22242aa8687014231446328c83183a0c6c6ae40a1879a063a003cc6318e6321c0038c2c810329a406a80950316006c0e980a1135e321c04087ca81431fc433e8c8117e212ec040404580120114335866f016a11ec650801b0cfa329a022cca304ca08cc02280a1194e263c48d40a18442099430580030012026c042866d03fe030c047806d0bca125c0b687370e72160c0c080ad015611f464c40458bee17cc402825d04c6002404d8085011e135c02282090cda05ac6878d0719ba2a8431380a103ae30fa022c2650466098c2fb8009012a01b40c98671058e09f40c281b11cae411c0e081250089061623d8c9882d7201411084d7041219b40ff8091002e07b406184b10b1a06c423d8cd319be000468c40098136025426b81e3001205ac131825d0cda19bc05d8d211a12316467080011a3d05ae0f186890442083404d8128801308a4004410d8d1204a2083c2110ce904160a68d0681fb008c48d40d98972020646b82e1031d01460288d0880eb0ba41b440098012026c07580950fd501460b38d128013026c12581bd02ca03f41318c59193603ac028828301b21b746cb84d70011014604d807501260254125816501fa09941318c9b01d6316426b81bd019a014404080d881fb026c12580fd0136062207ec09b02ca32d207dc01501c30a0c505404f849a093c256822101c224fc6c980690022013a074c393220903760e6812b02ba2d62049c09304520a1406e810903a6078c3448227075604a206ec22703c6160c12280930a3e08a407b80750b4619b430880dd1c6e180c0ca81a101d200ec1528185020a087a074c1e30cda) (ReplayFast.packedGroup 6 0x10a012c21d0422004401e8d9b04d600a417a821d042209ac012801e803b084400c8017006e09941f240198422009c0bc800d043a041c108826b007a0064009876b17c2005a00cc211004e01e2008c03d104a087410880190cca19c459890bb0022086c13a8647095a09540ff847b0b061d9a008c01104220064332810704ca09740244011843a00f4108826b0032004403b401980320874006821104d62cc4066401984222cc410e800d003a005c108826b0032051449587f110ce22243f186cd0d8a3c6a00cc21d003a006400b821104d624ac0168889030e2df40e78b82805b0034046401d843a003400b83bd042209ac01e8e5104e602941f0808300fe0e74026808d00a1006600e8018804b01cc023401d8422085412b81e1004a09fc07a851d005e00b4759801c805f00f425483bd04223c44598802f18623c143038e21133500960068211007a017c0d990ab05d6006417782d70bf2091c6e88c30803b003410e821104d600f40f78a67002e00b41fe80e703a2009200cc00d007a006400e402f85de091c0c6401d802e007401b402d877a08442fb8677020e16c41a480f10212085481a401d843a00f4533821104d604b400e80d0805701ac6ba8160804f01c44f18676804b1ecc0198b2103362d9200fc00d0fe1006e08f8928802b086c6d88254801b00540a5800d1b02026400a400d8296005410e8225001a0ff400d8445045e09dc0768e208037052c006821d044a0ff42d38fa7004e09c200bc03d1049003e007802d025d004e7e58e6e802327fc1de906d04b6051a004c21d04d5001634481e28003077404d8095000200ac3448069000a0ffc02e80090026260c1aa8dc31c9a16242c0821d06a619cc0ec802f20d2045c00886510436006c1124011827600f40ad832d06560c3c134807505fa0f246fd829701c500160158005002213c40b74011805608743448069012a06f40bc805307ee36ac1fc85790b6224ac00980bf00f6306410981d903ea0ce40088fcf0192009405b400193163c3410c821706da0004101803f14f900067868065013600ac01e821912b2085c00080631256005c17e825f01e5005e015800103b23c3402b821912b2085c7ae803d003e070400b8d890bbe044200bc03d0382135c00b866d1e22044200bc03d04d236ac69d80171c9a19ca015c1e3042a00d4015821d0476092c0bc8e4d0ce900ae0f1821d041e00d4788892b005624dc33585f704c606bc05f81f518320c6c0228ead035218cc19888f2808b00d4788892b04c630640fa80bf063600ac06d88f2805703fc0158035801208f41ff823880570764495809b009e3934022892b006a026c0278e4d03ea076419c808f032606f42fb866b04c6097405f8c1900aa08742498fcf047600ac012817f20fa2e3201ac92b006a013e33a8f11126d01160bc8d5b0ced00d601e892b013639340fa81d90426124c0bc85d10cd609941318667017e00d460c8fd503820c6c3c688f2807b091410a80450466099401e4045807a011402781791c9a041a027c21d007a0924125403d846601140138013009e016c01c82150a3a147c10d810901f2102c0ef81dd027200f414e817f037613340df405b809e0844083867703be07741b1876b01e1013e027805b04f2069a02dc245089a0472027c04f088e0912027c5d3008a44840ee404592f6011413c805b048a08cc027806104ca019c23e809f1112035c0ea4067808a08cc132827900b6013c0d3406184f200543f8405b84420922022c05b042225ec12280610cee0224022406180120ffc110821b095a035477f857903a60dca02dc1dd03be016c13c81070e9e07e202dc1dd033e016c110821b095a0284864405b8a3a07f4113404180822d140a78caa80a3029c5bf4049877a3502021c015009208441f2825b008501262fb821100a2209402483e480a307740ef8237023a3ab432a81ab1c5a01f2024c2f5008f0054066807d163206ac0e784931625010e23e82f5013e033403e8b1716220b0c591403b87523da201ac1eb18f100ce2348198803711cc00d4015843a00540a58027044a05ca00ac14b03c6012441281590076010c00a866f0cda00cc1318c59008e00d40e5403382960124412803b0066076c08781008093052c0138095009100ee095815d00762cfa023c14b03c6046c00080468087052c0f1810d024d0056069814b004e04cc0a5803b002a010c0c48d1c8087052c01d801502ce32d200ac095104a047c00a814b028500ee04a8825023e052c01d8143002b052c7888015125100ee060812b193900d60a58027026600d4060812b012a209401d825d181e073c685403b812a209402d814b005e0974685813715862b040e48983043a31140d18042806b052c019809500b6209412e8137130608740d1803b006a00bc02881c921b600bc09b806102ce2bac0218c4a80c300bc55f8c430087138c068861b043602a201dc1cf00a100d66068167182900ce0a58032802b005413040318442086c256801a8053448c750900522263f2c01d81208037030c107401994ce373200bc1c105fa05c2003c06708fa07ca000c061069600d40008179000b19b4003816e800713c433681788003018402c80170e2200d4037820506963f540008003013a003c5338e6903d211dc06184b509a619bc0bc40038002005c030871100de)) (q (ReplayFast.packedGroup 4 0xe4c007401f8d12012a002c2150009005e6c58017003b24ac344824304f6055449440178d12094c031823f104a219c00583930d8a1c64006803b121100560b2801e802701cc00f400f8146007a006c00d0045002e6cf801e800f02cc00f40038022000c005891b000e08541018867003e0ebc6cf8daf0d8635143bf800f125615444ae86850c3a08c40698a57005621da003c01f0406246c003821b10ce367c00786c312561dfc0ac815502a6257443980211049003e00f821d0a32367c36189771111001e00f81c5000d002e48d8d8b0406002a003c20310cd000e0018011000e246c005c867003e071447040078022246c6c588671112007c6cf86c50e321b0c05980e905b60c9c80589088003060c00040038072007c0098825000606d4006801f0026005c0f380d50452003c043801508e619b40204003843a003400f8013003a00e4137820f041a001c00584bf013a01640014007843a007c01c820d00262094039826f002e079c01b81a7167a001c4ed401d8072007c00981b68033029c4124015802a3b52007c0310451002e005800e802f07f41004013807a033a008c21d042208ec13c821d001a005c108826b007a006400e801302f63f2c1cd80a5042240a40da821d001a0844008803d1b3617dc13580250176007c080807308f6) (ReplayFast.packedGroup 2 0x2004448d400180061a2400680090d12012c002800f002a22244338929075a1504003800b01d61b0c3638d450e7611b428980010415003e00d8824801b000c34482531b16005c00f800f04f60032007c063003900364128013002a219c0068019000e))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h16 h44 h56 h62 h63 h80 h84 h92 h102 h103 h108 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u17 := (R (R (R (R Z4713 u56 56) u62 62) u120 120) u126 126)
  have u81 := (R (R (R (R Z4714 u56 56) u62 62) u120 120) u126 126)
  have u33 := (R (R (R (R Z4715 u56 56) u62 62) u120 120) u126 126)
  have u97 := (R (R (R (R Z4716 u56 56) u62 62) u120 120) u126 126)
  have u38 := (R (R (R (R (R Z5812 u56 56) u62 62) u102 102) u120 120) u126 126)
  have good : Claims4 f s24965 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4959,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z720 u80 80),Z6276,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1786 u33 33) u39 39),(R Z7227 u92 92),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,(R u113 Z2713 113)⟩,⟨⟨Z172,(R (R Z5275 u62 62) u126 126),Z172,Z172⟩,⟨(R Z1091 u81 81),Z6442,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u103 Z2013 103),(R (R Z7430 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u63 (R Z3233 u61 61) 63)⟩,⟨⟨Z354,Z5687,Z354,Z354⟩,⟨(R u29 Z1255 29),Z6668,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2251 44),Z7662,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3575⟩,⟨⟨Z511,Z6104,Z511,Z511⟩,⟨(R u93 Z1494 93),Z6916,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2506 113),Z3881⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5045 u62 62) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z901,(R (R Z6314 u16 16) u80 80),Z901,Z901⟩,⟨Z1824,(R (R Z7297 u16 16) u80 80),Z1824,Z1824⟩,(R u103 Z2829 103)⟩,⟨⟨(R u1 Z195 1),(R (R Z5460 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1137,(R Z6494 u92 92),Z1137,Z1137⟩,⟨(R u103 Z2061 103),(R (R Z7449 u16 16) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z3327⟩,⟨⟨Z385,(R (R Z5775 u56 56) u120 120),Z385,Z385⟩,⟨Z1328,Z6726,Z1328,Z1328⟩,⟨(R u109 Z2318 109),Z7746,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3620⟩,⟨⟨Z548,Z6140,Z548,Z548⟩,⟨(R u93 Z1531 93),Z6972,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2532 49),Z4756⟩⟩,⟨⟨⟨Z88,(R (R Z5111 u56 56) u120 120),Z88,Z88⟩,⟨(R (R Z958 u17 17) u20 20),Z6350,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1845,(R Z7345 u92 92),Z1845,Z1845⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨Z285,Z5526,Z285,Z285⟩,⟨Z1165,Z6546,Z1165,Z1165⟩,⟨Z2170,(R (R Z7477 u16 16) u80 80),Z2170,Z2170⟩,Z3427⟩,⟨⟨(R u65 Z447 65),Z5990,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1376,(R (R Z6784 u16 16) u80 80),Z1376,Z1376⟩,(R u45 (R u38 Z2338 38) 45),Z3756⟩,⟨⟨Z568,Z6186,Z568,Z568⟩,⟨(R u93 Z1582 93),(R (R Z7073 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2579 49),Z4806⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5176 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1028 84),Z6402,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7409 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u124 Z3033 124)⟩,⟨⟨(R u103 Z330 103),(R (R (R (R Z5582 u56 56) u62 62) u120 120) u126 126),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1209,Z6588,Z1209,Z1209⟩,⟨Z2229,Z7589,Z2229,Z2229⟩,Z3496⟩,⟨⟨Z492,Z6052,Z492,Z492⟩,⟨(R (R Z1438 u20 20) u60 60),Z6840,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,(R u109 (R u103 Z2423 103) 109),Z3818⟩,⟨⟨Z618,(R (R Z6236 u16 16) u80 80),Z618,Z618⟩,⟨(R (R Z1655 u80 80) u92 92),(R (R Z7173 u16 16) u80 80),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,(R u113 Z2617 113),(R (R Z4857 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4967,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z746 u16 16),Z6288,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u103 Z1796 103),(R Z7240 u92 92),(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2731⟩,⟨⟨(R u84 Z177 84),(R (R (R (R Z5308 u56 56) u62 62) u120 120) u126 126),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1107,Z6456,Z1107,Z1107⟩,⟨(R u103 Z2022 103),(R (R (R Z7434 u16 16) u80 80) u92 92),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3264⟩,⟨⟨Z360,(R (R (R (R Z5703 u56 56) u62 62) u120 120) u126 126),Z360,Z360⟩,⟨(R u93 Z1287 93),Z6692,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2260 44),(R Z7689 u92 92),(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3589⟩,⟨⟨Z524,(R (R Z6112 u16 16) u80 80),Z524,Z524⟩,⟨(R u93 Z1498 93),(R (R Z6934 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2512 113),Z3885⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5071 u62 62) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z907 u17 17) u20 20),(R (R Z6326 u16 16) u80 80),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1828,(R (R Z7304 u16 16) u80 80),Z1828,Z1828⟩,(R Z2916 u61 61)⟩,⟨⟨(R u65 Z233 65),Z5488,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1143,(R Z6502 u92 92),Z1143,Z1143⟩,⟨(R u45 Z2084 45),(R (R Z7453 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3352⟩,⟨⟨Z395,(R (R (R (R Z5848 u56 56) u62 62) u120 120) u126 126),Z395,Z395⟩,⟨Z1350,(R (R Z6749 u16 16) u80 80),Z1350,Z1350⟩,⟨(R u109 Z2322 109),Z7770,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3641⟩,⟨⟨Z555,Z6154,Z555,Z555⟩,⟨(R u29 Z1554 29),(R Z6984 u92 92),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2552 113),Z4770⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5125 u62 62) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z968 84),(R Z6360 u92 92),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1851,Z7369,Z1851,Z1851⟩,(R u124 Z2976 124)⟩,⟨⟨(R Z295 u102 102),Z5535,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1180,Z6556,Z1180,Z1180⟩,⟨Z2180,(R (R Z7485 u16 16) u80 80),Z2180,Z2180⟩,Z3456⟩,⟨⟨Z471,Z6000,Z471,Z471⟩,⟨Z1402,(R (R Z6789 u16 16) u80 80),Z1402,Z1402⟩,(R (R Z2381 u102 102) u126 126),Z3762⟩,⟨⟨(R u44 Z575 44),Z6194,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R Z1604 u127 127),(R (R Z7078 u16 16) u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u49 Z2589 49),Z4816⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5209,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u84 Z1037 84) u92 92),Z6412,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨(R u38 Z1940 38),(R (R Z7413 u16 16) u80 80),(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u124 Z3079 124)⟩,⟨⟨Z334,Z5610,Z334,Z334⟩,⟨(R u84 Z1228 84),Z6606,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2235,Z7611,Z2235,Z2235⟩,Z3503⟩,⟨⟨Z498,Z6062,Z498,Z498⟩,⟨(R u29 Z1477 29),Z6848,(R u29 Z1477 29),(R u29 Z1477 29)⟩,Z2469,Z3841⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6244,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1712,(R (R (R Z7191 u16 16) u80 80) u92 92),Z1712,Z1712⟩,(R (R Z2651 u20 20) u56 56),(R (R Z4885 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4987 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z768,(R (R Z6298 u16 16) u80 80),Z768,Z768⟩,⟨(R u103 Z1809 103),Z7255,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R (R (R Z2781 u102 102) u120 120) u126 126)⟩,⟨⟨Z182,(R (R Z5439 u56 56) u120 120),Z182,Z182⟩,⟨Z1114,Z6464,Z1114,Z1114⟩,⟨(R u103 Z2027 103),(R (R (R Z7439 u16 16) u80 80) u92 92),(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z3317⟩,⟨⟨Z369,Z5733,Z369,Z369⟩,⟨Z1307,Z6713,Z1307,Z1307⟩,⟨(R u45 Z2299 45),(R Z7696 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3595⟩,⟨⟨Z539,Z6122,Z539,Z539⟩,⟨(R u29 Z1502 29),(R (R Z6938 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2523 49),Z4737⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5091,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z922 84),(R (R Z6334 u16 16) u80 80),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u44 Z1832 44),Z7323,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u113 Z2933 113)⟩,⟨⟨Z261,(R (R Z5497 u62 62) u126 126),Z261,Z261⟩,⟨Z1147,(R Z6518 u92 92),Z1147,Z1147⟩,⟨(R u109 Z2121 109),(R (R Z7459 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3359⟩,⟨⟨Z402,Z5960,Z402,Z402⟩,⟨(R Z1355 u92 92),Z6770,(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u109 Z2326 109),Z3647⟩,⟨⟨Z559,Z6162,Z559,Z559⟩,⟨(R u29 Z1564 29),Z7035,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2556 113),Z4774⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5142,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z988 u81 81),Z6368,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1860,(R (R Z7399 u16 16) u80 80),Z1860,Z1860⟩,(R Z2997 u126 126)⟩,⟨⟨(R Z299 u102 102),(R (R Z5547 u56 56) u120 120),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1196,Z6564,Z1196,Z1196⟩,⟨(R Z2185 u108 108),Z7511,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3464⟩,⟨⟨Z477,Z6020,Z477,Z477⟩,⟨(R Z1409 u92 92),Z6796,(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u63 (R u45 Z2394 45) 63),Z3767⟩,⟨⟨(R u44 Z585 44),Z6202,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1628,Z7094,Z1628,Z1628⟩,(R u113 Z2603 113),(R (R Z4824 u62 62) u126 126)⟩⟩,⟨⟨⟨Z148,(R (R Z5231 u56 56) u120 120),Z148,Z148⟩,⟨(R (R u84 Z1041 84) u92 92),Z6420,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨(R u38 Z1950 38),(R (R Z7421 u16 16) u80 80),(R u38 Z1950 38),(R u38 Z1950 38)⟩,(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩,⟨⟨(R u103 Z341 103),(R (R Z5639 u56 56) u120 120),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u84 Z1233 84),Z6620,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R Z2239 u108 108),Z7643,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3531⟩,⟨⟨Z502,Z6070,Z502,Z502⟩,⟨(R u93 Z1486 93),Z6858,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R (R Z2484 u80 80) u108 108),Z3854⟩,⟨⟨(R Z693 u16 16),Z6254,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1754,(R (R Z7198 u16 16) u80 80),Z1754,Z1754⟩,(R u124 Z2662 124),(R (R (R (R Z4899 u56 56) u62 62) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5014,Z35,Z35⟩,⟨(R Z774 u80 80),(R (R (R Z6306 u16 16) u80 80) u92 92),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u44 Z1820 44),(R (R Z7293 u16 16) u80 80),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R (R Z2785 u102 102) u126 126)⟩,⟨⟨(R u84 Z186 84),(R (R Z5450 u56 56) u120 120),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1133,Z6476,Z1133,Z1133⟩,⟨(R u38 Z2041 38),(R (R Z7444 u16 16) u80 80),(R u38 Z2041 38),(R u38 Z2041 38)⟩,Z3321⟩,⟨⟨(R Z379 u16 16),(R (R Z5741 u62 62) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1321,(R Z6720 u92 92),Z1321,Z1321⟩,⟨(R u109 Z2314 109),Z7739,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3615⟩,⟨⟨Z544,Z6132,Z544,Z544⟩,⟨(R u29 Z1508 29),(R (R Z6944 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2528 49),(R (R Z4749 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5102,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z927,(R (R Z6342 u16 16) u80 80),Z927,Z927⟩,⟨(R u44 Z1836 44),Z7334,(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z2946⟩,⟨⟨Z275,(R (R Z5519 u62 62) u126 126),Z275,Z275⟩,⟨Z1155,Z6534,Z1155,Z1155⟩,⟨(R u44 Z2150 44),(R (R Z7464 u16 16) u80 80),(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3395⟩,⟨⟨(R u65 Z434 65),Z5976,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,(R (R Z6780 u16 16) u80 80),Z1360,Z1360⟩,(R u45 (R u38 Z2331 38) 45),Z3672⟩,⟨⟨Z563,Z6178,Z563,Z563⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z7069 u16 16) u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,Z2575,Z4800⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5153 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1021 84),Z6392,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1868 u108 108),(R (R Z7403 u16 16) u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u63 Z3018 63)⟩,⟨⟨Z321,(R (R Z5570 u62 62) u126 126),Z321,Z321⟩,⟨Z1200,Z6578,Z1200,Z1200⟩,⟨(R u44 Z2197 44),Z7533,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3489⟩,⟨⟨Z486,Z6038,Z486,Z486⟩,⟨Z1416,(R Z6829 u92 92),Z1416,Z1416⟩,(R u109 (R u103 Z2410 103) 109),Z3794⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z6220,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R Z1632 u16 16),Z7136,(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R u113 Z2613 113),Z4842⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5256 u62 62) u126 126),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1077 93),Z6434,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2008 103),(R (R Z7425 u16 16) u80 80),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u103 Z345 103),Z5657,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1241,Z6660,Z1241,Z1241⟩,⟨(R u44 Z2244 44),Z7651,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3546⟩,⟨⟨Z507,Z6092,Z507,Z507⟩,⟨(R u93 Z1490 93),(R (R Z6886 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2490 49),Z3866⟩,⟨⟨Z714,Z6262,Z714,Z714⟩,⟨(R (R Z1761 u97 97) u102 102),Z7205,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,(R u124 (R u84 Z2674 84) 124),(R (R Z4919 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4960,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z721 u80 80),Z6278,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1787 u33 33) u39 39),Z7228,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R u113 Z2714 113)⟩,⟨⟨(R u84 Z173 84),(R (R Z5294 u56 56) u120 120),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1095,Z6444,Z1095,Z1095⟩,⟨(R u103 Z2015 103),(R (R Z7431 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u63 (R Z3234 u61 61) 63)⟩,⟨⟨Z356,(R (R Z5689 u56 56) u120 120),Z356,Z356⟩,⟨(R u29 Z1261 29),Z6676,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u44 Z2253 44),Z7666,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3581⟩,⟨⟨Z512,Z6106,Z512,Z512⟩,⟨(R u93 Z1495 93),(R Z6921 u92 92),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2507 113),Z3882⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5047 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z904 u17 17) u20 20),(R (R Z6316 u16 16) u80 80),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1825,(R (R Z7298 u16 16) u80 80),Z1825,Z1825⟩,(R u103 Z2832 103)⟩,⟨⟨(R u65 Z221 65),(R (R Z5462 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1139,(R Z6496 u92 92),Z1139,Z1139⟩,⟨(R u103 Z2063 103),(R (R Z7450 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,Z3328⟩,⟨⟨Z386,(R (R Z5777 u62 62) u126 126),Z386,Z386⟩,⟨Z1329,Z6727,Z1329,Z1329⟩,⟨(R u109 Z2319 109),Z7747,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3632⟩,⟨⟨Z550,Z6146,Z550,Z550⟩,⟨(R u93 Z1532 93),Z6974,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2549 113),Z4757⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5113 u62 62) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z959 u17 17) u20 20),Z6352,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1847,Z7354,Z1847,Z1847⟩,(R Z2970 u60 60)⟩,⟨⟨Z287,(R (R Z5528 u56 56) u120 120),Z287,Z287⟩,⟨Z1167,Z6548,Z1167,Z1167⟩,⟨Z2171,(R (R Z7478 u16 16) u80 80),Z2171,Z2171⟩,Z3451⟩,⟨⟨Z455,Z5992,Z455,Z455⟩,⟨Z1380,(R (R Z6785 u16 16) u80 80),Z1380,Z1380⟩,(R u109 Z2356 109),Z3758⟩,⟨⟨(R u44 Z569 44),Z6188,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1590 93),(R (R Z7074 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2586 49),(R (R Z4809 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5179 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1031 84),Z6404,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u109 Z1917 109),(R (R Z7410 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u124 Z3034 124)⟩,⟨⟨Z331,(R (R Z5594 u56 56) u120 120),Z331,Z331⟩,⟨Z1215,Z6590,Z1215,Z1215⟩,⟨Z2230,Z7591,Z2230,Z2230⟩,Z3498⟩,⟨⟨Z495,Z6054,Z495,Z495⟩,⟨(R (R Z1439 u20 20) u60 60),Z6842,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,Z2435,Z3821⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6238,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1656 u80 80),Z7176,(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z2626,Z4862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4977 u62 62) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z747 u16 16),Z6290,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u103 Z1798 103),Z7248,(R u103 Z1798 103),(R u103 Z1798 103)⟩,Z2734⟩,⟨⟨Z178,(R (R Z5427 u56 56) u120 120),Z178,Z178⟩,⟨Z1108,Z6458,Z1108,Z1108⟩,⟨(R u103 Z2024 103),(R (R (R Z7435 u16 16) u80 80) u92 92),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u63 Z3274 63)⟩,⟨⟨Z363,(R (R Z5713 u56 56) u120 120),Z363,Z363⟩,⟨(R u93 Z1292 93),Z6696,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u44 Z2265 44) u60 60),(R Z7691 u92 92),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,Z3591⟩,⟨⟨Z531,Z6114,Z531,Z531⟩,⟨(R u93 Z1499 93),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2515 113),Z3886⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5088,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z908 u17 17),(R (R Z6328 u16 16) u80 80),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u44 Z1829 44),(R (R Z7305 u16 16) u80 80),(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u113 Z2921 113)⟩,⟨⟨Z244,(R (R Z5490 u56 56) u120 120),Z244,Z244⟩,⟨Z1144,(R Z6504 u92 92),Z1144,Z1144⟩,⟨(R u45 Z2089 45),(R (R Z7455 u16 16) u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z3353⟩,⟨⟨Z398,(R (R (R (R Z5858 u56 56) u62 62) u120 120) u126 126),Z398,Z398⟩,⟨Z1352,Z6763,Z1352,Z1352⟩,⟨(R u109 Z2323 109),Z7775,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3642⟩,⟨⟨Z556,Z6156,Z556,Z556⟩,⟨(R u29 Z1555 29),(R Z6987 u92 92),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2553 113),Z4771⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5131,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z972 84),Z6362,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1854,Z7371,Z1854,Z1854⟩,(R u124 Z2986 124)⟩,⟨⟨(R Z296 u102 102),Z5536,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1181,Z6558,Z1181,Z1181⟩,⟨Z2182,(R (R Z7486 u16 16) u80 80),Z2182,Z2182⟩,Z3460⟩,⟨⟨Z472,Z6008,Z472,Z472⟩,⟨Z1406,(R (R Z6790 u16 16) u80 80),Z1406,Z1406⟩,(R u45 Z2383 45),Z3763⟩,⟨⟨Z579,Z6196,Z579,Z579⟩,⟨Z1606,(R (R Z7079 u16 16) u80 80),Z1606,Z1606⟩,(R u49 Z2590 49),Z4819⟩⟩,⟨⟨⟨Z139,Z5211,Z139,Z139⟩,⟨(R u84 Z1038 84),Z6414,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u38 Z1943 38),(R (R Z7414 u16 16) u80 80),(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u124 Z3080 124)⟩,⟨⟨(R u103 Z335 103),(R (R Z5613 u56 56) u120 120),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1229,Z6608,Z1229,Z1229⟩,⟨(R Z2236 u108 108),Z7631,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3505⟩,⟨⟨Z499,Z6064,Z499,Z499⟩,⟨(R (R u29 Z1483 29) u61 61),Z6850,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,Z2475,Z3843⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6246,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u38 Z1723 38),(R (R Z7192 u16 16) u80 80),(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R (R Z2652 u20 20) u60 60),(R (R Z4887 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4989 u62 62) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z771 u80 80),(R (R Z6300 u16 16) u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1815 u97 97),Z7259,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨(R u84 Z183 84),(R (R Z5441 u62 62) u126 126),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1116,Z6470,Z1116,Z1116⟩,⟨(R u103 Z2028 103),(R (R (R Z7440 u16 16) u80 80) u92 92),(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z3318⟩,⟨⟨Z372,(R (R Z5734 u56 56) u120 120),Z372,Z372⟩,⟨Z1309,Z6714,Z1309,Z1309⟩,⟨(R u45 Z2303 45),(R Z7706 u92 92),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3596⟩,⟨⟨Z541,(R Z6126 u92 92),Z541,Z541⟩,⟨(R u29 Z1503 29),(R (R Z6940 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2524 49),Z4738⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5096,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z923 84),(R (R Z6336 u16 16) u80 80),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u44 Z1833 44),Z7331,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u38 Z262 38),(R (R (R (R Z5504 u56 56) u62 62) u120 120) u126 126),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1148,(R Z6520 u92 92),Z1148,Z1148⟩,⟨(R u109 Z2122 109),(R (R Z7460 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3382⟩,⟨⟨(R Z404 u80 80),Z5968,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1356 u92 92),Z6771,(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u109 Z2328 109),Z3649⟩,⟨⟨Z560,Z6164,Z560,Z560⟩,⟨(R u29 Z1565 29),(R (R Z7053 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2557 113),Z4777⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5144 u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1016 84),Z6378,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1863,(R (R (R Z7400 u16 16) u80 80) u92 92),Z1863,Z1863⟩,Z2999⟩,⟨⟨Z300,(R (R Z5549 u62 62) u126 126),Z300,Z300⟩,⟨Z1197,Z6566,Z1197,Z1197⟩,⟨(R Z2186 u108 108),Z7522,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3465⟩,⟨⟨Z478,Z6024,Z478,Z478⟩,⟨(R Z1410 u92 92),Z6805,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u45 Z2395 45),Z3773⟩,⟨⟨Z593,Z6204,Z593,Z593⟩,⟨(R Z1629 u16 16),Z7099,(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u113 Z2604 113),(R (R Z4834 u56 56) u120 120)⟩⟩,⟨⟨⟨Z159,(R (R Z5233 u62 62) u126 126),Z159,Z159⟩,⟨(R u29 Z1044 29),Z6426,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2004 103),(R (R Z7422 u16 16) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩,⟨⟨(R u103 Z342 103),(R (R (R (R Z5648 u56 56) u62 62) u120 120) u126 126),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1235,Z6624,Z1235,Z1235⟩,⟨(R Z2240 u108 108),Z7644,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3536⟩,⟨⟨Z503,Z6078,Z503,Z503⟩,⟨(R u93 Z1487 93),Z6860,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R Z2485 u80 80),Z3855⟩,⟨⟨(R Z694 u16 16),Z6256,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1758,(R (R Z7199 u16 16) u80 80),Z1758,Z1758⟩,(R u124 (R u84 Z2663 84) 124),Z4907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5017 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z776,(R (R (R Z6308 u16 16) u80 80) u92 92),Z776,Z776⟩,⟨Z1821,(R (R Z7294 u16 16) u80 80),Z1821,Z1821⟩,(R (R (R Z2786 u102 102) u120 120) u126 126)⟩,⟨⟨(R u84 Z187 84),(R (R Z5452 u62 62) u126 126),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1134,Z6478,Z1134,Z1134⟩,⟨(R u38 Z2043 38),(R (R Z7445 u16 16) u80 80),(R u38 Z2043 38),(R u38 Z2043 38)⟩,Z3323⟩,⟨⟨Z380,(R (R (R (R Z5748 u56 56) u62 62) u120 120) u126 126),Z380,Z380⟩,⟨Z1322,Z6721,Z1322,Z1322⟩,⟨(R u109 Z2315 109),Z7740,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3617⟩,⟨⟨Z545,Z6134,Z545,Z545⟩,⟨(R u93 Z1527 93),(R (R Z6945 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2529 49),Z4753⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5103,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z934 u81 81),(R (R Z6344 u16 16) u80 80),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1837,Z7341,Z1837,Z1837⟩,Z2956⟩,⟨⟨Z276,Z5521,Z276,Z276⟩,⟨Z1158,Z6536,Z1158,Z1158⟩,⟨(R u44 Z2151 44),(R (R Z7465 u16 16) u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3399⟩,⟨⟨(R u65 Z440 65),Z5980,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1368,(R (R Z6781 u16 16) u80 80),Z1368,Z1368⟩,(R u45 Z2333 45),Z3675⟩,⟨⟨Z564,Z6180,Z564,Z564⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z7070 u16 16) u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u49 Z2576 49),Z4801⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5155 u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1022 84),Z6394,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1869 u108 108),(R (R Z7405 u16 16) u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R Z3023 u60 60)⟩,⟨⟨(R Z323 u39 39),(R (R Z5573 u56 56) u120 120),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1201,Z6580,Z1201,Z1201⟩,⟨(R u44 Z2198 44),Z7538,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3491⟩,⟨⟨Z488,(R (R Z6042 u16 16) u80 80),Z488,Z488⟩,⟨Z1419,(R Z6831 u92 92),Z1419,Z1419⟩,(R u109 Z2412 109),Z3797⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z6224,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨Z1641,Z7149,Z1641,Z1641⟩,(R u113 Z2614 113),(R (R Z4847 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5264 u56 56) u120 120),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1082 93),Z6436,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2009 103),(R (R Z7426 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u103 Z346 103),(R (R Z5659 u56 56) u120 120),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u84 Z1244 84),Z6662,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u44 Z2246 44),Z7654,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3547⟩,⟨⟨Z508,Z6094,Z508,Z508⟩,⟨(R u93 Z1491 93),Z6900,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2492 49),Z3868⟩,⟨⟨Z715,Z6264,Z715,Z715⟩,⟨(R Z1762 u97 97),Z7217,(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z2681,Z4923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4962 u56 56) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z722,Z6280,Z722,Z722⟩,⟨(R (R Z1788 u33 33) u39 39),Z7229,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u113 Z2719 113)⟩,⟨⟨(R u84 Z175 84),(R (R Z5296 u62 62) u126 126),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1098,(R Z6452 u92 92),Z1098,Z1098⟩,⟨(R u103 Z2016 103),(R (R Z7432 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u63 (R Z3235 u61 61) 63)⟩,⟨⟨Z357,(R (R Z5691 u62 62) u126 126),Z357,Z357⟩,⟨(R u93 Z1281 93),Z6680,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2255 44),Z7686,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3582⟩,⟨⟨Z518,Z6108,Z518,Z518⟩,⟨(R u93 Z1496 93),Z6931,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2508 113),Z3883⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z5052 u56 56) u62 62) u120 120) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z905 u17 17) u20 20),(R (R Z6318 u16 16) u80 80),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R u44 Z1826 44),(R (R Z7299 u16 16) u80 80),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R (R Z2835 u120 120) u127 127)⟩,⟨⟨(R u65 Z227 65),(R (R Z5469 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1140,(R Z6498 u92 92),Z1140,Z1140⟩,⟨(R u103 Z2065 103),(R (R Z7451 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z3339⟩,⟨⟨Z389,(R (R (R (R Z5784 u56 56) u62 62) u120 120) u126 126),Z389,Z389⟩,⟨Z1341,Z6730,Z1341,Z1341⟩,⟨(R u109 Z2320 109),Z7757,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3633⟩,⟨⟨Z551,Z6148,Z551,Z551⟩,⟨(R u93 Z1534 93),Z6981,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2550 113),(R (R Z4764 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5117,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z960 u17 17) u20 20),Z6354,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1848,Z7356,Z1848,Z1848⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨Z290,(R (R Z5530 u62 62) u126 126),Z290,Z290⟩,⟨Z1169,Z6552,Z1169,Z1169⟩,⟨Z2172,(R (R Z7481 u16 16) u80 80),Z2172,Z2172⟩,Z3452⟩,⟨⟨Z459,Z5996,Z459,Z459⟩,⟨Z1382,(R (R Z6787 u16 16) u80 80),Z1382,Z1382⟩,(R u109 Z2359 109),Z3759⟩,⟨⟨Z573,(R Z6190 u92 92),Z573,Z573⟩,⟨(R u93 Z1591 93),(R (R Z7076 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2587 49),(R (R Z4811 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5181 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1034 84),(R Z6408 u92 92),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u38 Z1936 38),(R (R Z7411 u16 16) u80 80),(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R u124 Z3035 124)⟩,⟨⟨Z332,(R (R Z5596 u62 62) u126 126),Z332,Z332⟩,⟨(R (R Z1224 u20 20) u56 56),Z6592,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2231,Z7596,Z2231,Z2231⟩,Z3500⟩,⟨⟨Z496,(R Z6058 u92 92),Z496,Z496⟩,⟨(R u29 Z1468 29),Z6843,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u44 Z2452 44),Z3823⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6240,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1657 u80 80) u92 92),(R (R Z7188 u16 16) u80 80),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,Z2628,(R (R Z4864 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4981,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z748 u16 16),(R (R Z6294 u16 16) u80 80),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1800,Z7249,Z1800,Z1800⟩,(R u38 Z2744 38)⟩,⟨⟨(R u84 Z179 84),(R (R Z5429 u62 62) u126 126),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1111,Z6460,Z1111,Z1111⟩,⟨(R u103 Z2025 103),(R (R (R Z7436 u16 16) u80 80) u92 92),(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u124 Z3309 124)⟩,⟨⟨Z365,(R (R Z5715 u62 62) u126 126),Z365,Z365⟩,⟨(R u93 Z1293 93),Z6704,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u44 Z2266 44) u60 60),(R Z7692 u92 92),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,Z3593⟩,⟨⟨Z534,Z6118,Z534,Z534⟩,⟨Z1500,(R (R Z6936 u16 16) u80 80),Z1500,Z1500⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z4733⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5089,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z920 84),(R (R Z6330 u16 16) u80 80),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1830,(R (R Z7306 u16 16) u80 80),Z1830,Z1830⟩,(R u113 Z2927 113)⟩,⟨⟨Z247,(R (R Z5492 u62 62) u126 126),Z247,Z247⟩,⟨Z1145,(R Z6512 u92 92),Z1145,Z1145⟩,⟨(R u109 Z2110 109),(R (R Z7456 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3355⟩,⟨⟨(R Z400 u80 80),(R (R (R (R Z5864 u56 56) u62 62) u120 120) u126 126),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1353,(R (R Z6764 u16 16) u80 80),Z1353,Z1353⟩,⟨(R u109 Z2324 109),Z7795,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3644⟩,⟨⟨Z557,Z6158,Z557,Z557⟩,⟨(R u29 Z1556 29),Z7011,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2554 113),Z4772⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5136 u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z979,Z6364,Z979,Z979⟩,⟨Z1856,Z7376,Z1856,Z1856⟩,(R u124 Z2987 124)⟩,⟨⟨(R Z297 u102 102),(R (R Z5538 u56 56) u120 120),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1193,Z6560,Z1193,Z1193⟩,⟨(R Z2183 u108 108),(R (R Z7487 u16 16) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3462⟩,⟨⟨Z475,Z6012,Z475,Z475⟩,⟨(R Z1407 u92 92),(R (R Z6791 u16 16) u80 80),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u63 (R u45 Z2385 45) 63),Z3764⟩,⟨⟨(R u44 Z580 44),Z6198,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1624,(R (R Z7080 u16 16) u80 80),Z1624,Z1624⟩,(R u49 Z2591 49),Z4820⟩⟩,⟨⟨⟨Z141,(R (R Z5218 u56 56) u120 120),Z141,Z141⟩,⟨(R (R u84 Z1039 84) u92 92),Z6416,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R u38 Z1946 38),(R (R Z7415 u16 16) u80 80),(R u38 Z1946 38),(R u38 Z1946 38)⟩,(R u124 Z3083 124)⟩,⟨⟨(R u103 Z336 103),(R (R Z5615 u62 62) u126 126),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1230,Z6612,Z1230,Z1230⟩,⟨(R Z2237 u108 108),(R Z7633 u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3506⟩,⟨⟨Z500,Z6066,Z500,Z500⟩,⟨(R u93 Z1484 93),Z6855,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R Z2482 u108 108),Z3847⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6248,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1736 u33 33),(R (R Z7193 u16 16) u80 80),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z4892 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5000 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z772 u80 80),(R (R Z6302 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1818,Z7266,Z1818,Z1818⟩,(R (R Z2783 u102 102) u120 120)⟩,⟨⟨(R u84 Z184 84),Z5447,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1119,Z6472,Z1119,Z1119⟩,⟨(R u103 Z2029 103),(R (R (R Z7442 u16 16) u80 80) u92 92),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z3319⟩,⟨⟨(R Z375 u16 16),(R (R Z5736 u62 62) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1310,(R (R Z6716 u16 16) u80 80),Z1310,Z1310⟩,⟨(R u45 Z2305 45),(R Z7707 u92 92),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3613⟩,⟨⟨Z542,(R Z6128 u92 92),Z542,Z542⟩,⟨(R u29 Z1505 29),(R (R Z6941 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2525 49),Z4741⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5098 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z924 84),(R (R Z6340 u16 16) u80 80),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1834,(R Z7332 u92 92),Z1834,Z1834⟩,(R u113 Z2939 113)⟩,⟨⟨(R u38 Z263 38),Z5514,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1152,(R Z6524 u92 92),Z1152,Z1152⟩,⟨(R Z2133 u97 97),(R (R Z7462 u16 16) u80 80),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3385⟩,⟨⟨(R Z405 u80 80),(R (R Z5970 u16 16) u80 80),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1357 u92 92),Z6778,(R Z1357 u92 92),(R Z1357 u92 92)⟩,Z2329,Z3651⟩,⟨⟨Z561,(R (R Z6174 u16 16) u80 80),Z561,Z561⟩,⟨(R u63 (R u29 Z1566 29) 63),Z7067,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u113 Z2558 113),(R (R Z4780 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5146 u62 62) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1018 84),Z6386,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1865 u108 108),(R (R Z7401 u16 16) u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u63 Z3011 63)⟩,⟨⟨Z302,Z5566,Z302,Z302⟩,⟨Z1198,Z6570,Z1198,Z1198⟩,⟨(R Z2188 u108 108),Z7525,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3467⟩,⟨⟨Z479,Z6030,Z479,Z479⟩,⟨(R Z1411 u92 92),Z6809,(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u63 (R u45 Z2398 45) 63),Z3774⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z6216,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1630 u16 16),Z7106,(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R u113 Z2605 113),(R (R Z4836 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5245 u62 62) u126 126),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u93 Z1070 93),Z6428,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2006 103),(R (R (R Z7423 u16 16) u80 80) u92 92),(R u103 Z2006 103),(R u103 Z2006 103)⟩,(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩,⟨⟨Z343,Z5653,Z343,Z343⟩,⟨(R u84 Z1238 84),Z6656,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2241,Z7646,Z2241,Z2241⟩,Z3540⟩,⟨⟨Z504,Z6080,Z504,Z504⟩,⟨(R u93 Z1488 93),Z6862,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R (R Z2486 u80 80) u108 108),Z3857⟩,⟨⟨(R Z695 u16 16),Z6258,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1759 u97 97) u102 102),(R (R Z7200 u16 16) u80 80),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,(R u124 Z2668 124),Z4911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5038 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z883,(R (R Z6310 u16 16) u80 80),Z883,Z883⟩,⟨Z1822,(R (R Z7295 u16 16) u80 80),Z1822,Z1822⟩,Z2787⟩,⟨⟨Z189,Z5457,Z189,Z189⟩,⟨Z1135,Z6484,Z1135,Z1135⟩,⟨(R u38 Z2045 38),(R (R Z7447 u16 16) u80 80),(R u38 Z2045 38),(R u38 Z2045 38)⟩,Z3324⟩,⟨⟨Z382,(R (R Z5770 u56 56) u120 120),Z382,Z382⟩,⟨Z1323,Z6722,Z1323,Z1323⟩,⟨(R u109 Z2316 109),Z7742,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3618⟩,⟨⟨Z546,Z6136,Z546,Z546⟩,⟨(R u93 Z1528 93),Z6958,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2530 49),Z4754⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5104,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z936,(R (R Z6346 u16 16) u80 80),Z936,Z936⟩,⟨(R u44 Z1838 44),Z7342,(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z2966⟩,⟨⟨Z281,Z5522,Z281,Z281⟩,⟨Z1160,Z6538,Z1160,Z1160⟩,⟨(R u44 Z2152 44),(R (R Z7466 u16 16) u80 80),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3417⟩,⟨⟨(R u65 Z441 65),Z5982,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,(R (R (R Z6782 u16 16) u80 80) u92 92),Z1369,Z1369⟩,(R u45 (R u38 Z2334 38) 45),Z3726⟩,⟨⟨Z565,Z6182,Z565,Z565⟩,⟨(R u93 Z1580 93),(R (R (R Z7071 u16 16) u80 80) u92 92),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2577 49),Z4802⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5172,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1025 84),Z6398,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1870 u108 108),(R (R Z7406 u16 16) u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u124 Z3028 124)⟩,⟨⟨Z328,(R (R Z5575 u62 62) u126 126),Z328,Z328⟩,⟨Z1203,Z6584,Z1203,Z1203⟩,⟨(R u44 Z2199 44),(R Z7578 u92 92),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3493⟩,⟨⟨Z489,Z6046,Z489,Z489⟩,⟨Z1425,(R Z6838 u92 92),Z1425,Z1425⟩,(R u109 (R u103 Z2419 103) 109),Z3799⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z6228,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R (R Z1653 u80 80) u92 92),Z7150,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,(R u113 Z2615 113),Z4852⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5266 u62 62) u126 126),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u93 Z1083 93),Z6438,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2010 103),(R (R Z7428 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u63 Z3216 63)⟩,⟨⟨Z347,(R (R Z5661 u62 62) u126 126),Z347,Z347⟩,⟨(R Z1251 u120 120),Z6664,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u44 Z2247 44),Z7658,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3564⟩,⟨⟨Z509,Z6096,Z509,Z509⟩,⟨(R u93 Z1492 93),Z6901,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2496 49),Z3875⟩,⟨⟨(R Z718 u80 80),Z6270,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1763 u97 97) u102 102),Z7224,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,(R u49 Z2682 49),(R (R Z4933 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4964 u62 62) u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z745 u16 16),Z6284,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1789 u33 33),(R Z7238 u92 92),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u113 Z2720 113)⟩,⟨⟨Z176,(R (R Z5301 u62 62) u126 126),Z176,Z176⟩,⟨Z1102,Z6454,Z1102,Z1102⟩,⟨(R u103 Z2021 103),(R (R Z7433 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z359,(R (R Z5694 u56 56) u120 120),Z359,Z359⟩,⟨(R u93 Z1286 93),Z6690,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2257 44),(R Z7688 u92 92),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3585⟩,⟨⟨Z519,(R (R Z6110 u16 16) u80 80),Z519,Z519⟩,⟨(R u93 Z1497 93),(R (R Z6932 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2511 113),Z3884⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5069 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z906 u17 17) u20 20),(R (R Z6320 u16 16) u80 80),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u44 Z1827 44),(R (R Z7301 u16 16) u80 80),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u65 Z232 65),(R (R Z5471 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1142,(R Z6500 u92 92),Z1142,Z1142⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R Z7452 u16 16) u80 80),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,Z3351⟩,⟨⟨Z392,(R (R Z5841 u62 62) u126 126),Z392,Z392⟩,⟨Z1343,(R (R Z6733 u16 16) u80 80),Z1343,Z1343⟩,⟨(R u109 Z2321 109),Z7767,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3639⟩,⟨⟨Z554,Z6152,Z554,Z554⟩,⟨Z1553,(R Z6982 u92 92),Z1553,Z1553⟩,(R u113 Z2551 113),(R (R Z4766 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5123 u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z967 84),(R Z6358 u92 92),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1850,Z7361,Z1850,Z1850⟩,(R u124 Z2975 124)⟩,⟨⟨Z294,Z5532,Z294,Z294⟩,⟨Z1172,Z6554,Z1172,Z1172⟩,⟨Z2179,(R (R Z7484 u16 16) u80 80),Z2179,Z2179⟩,Z3455⟩,⟨⟨Z465,Z5998,Z465,Z465⟩,⟨Z1383,(R (R Z6788 u16 16) u80 80),Z1383,Z1383⟩,(R u109 Z2362 109),Z3761⟩,⟨⟨(R u44 Z574 44),(R Z6192 u92 92),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1593 93),(R (R Z7077 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2588 49),Z4814⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R (R Z5188 u56 56) u62 62) u120 120) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u84 Z1036 84) u92 92),Z6410,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R u38 Z1937 38),(R (R (R Z7412 u16 16) u80 80) u92 92),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R Z3051 u127 127)⟩,⟨⟨(R u103 Z333 103),Z5602,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R (R Z1226 u20 20) u56 56),Z6596,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2232,Z7604,Z2232,Z2232⟩,Z3501⟩,⟨⟨Z497,(R Z6060 u92 92),Z497,Z497⟩,⟨(R u29 Z1469 29),Z6847,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R Z2459 u16 16),Z3830⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6242,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1658 u80 80) u92 92),(R (R Z7189 u16 16) u80 80),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z4866 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4984,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z767,(R (R Z6296 u16 16) u80 80),Z767,Z767⟩,⟨(R u103 Z1808 103),Z7251,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u38 Z2753 38)⟩,⟨⟨(R u84 Z181 84),Z5432,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1113,Z6462,Z1113,Z1113⟩,⟨(R u103 Z2026 103),(R (R (R Z7438 u16 16) u80 80) u92 92),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R (R (R Z3314 u120 120) u126 126) u127 127)⟩,⟨⟨Z366,Z5732,Z366,Z366⟩,⟨(R Z1304 u81 81),Z6706,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u45 Z2297 45),(R Z7695 u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3594⟩,⟨⟨Z536,Z6120,Z536,Z536⟩,⟨(R u29 Z1501 29),(R (R Z6937 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2522,Z4734⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5090,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z921 84),(R (R Z6332 u16 16) u80 80),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1831,Z7319,Z1831,Z1831⟩,(R u113 Z2928 113)⟩,⟨⟨(R u38 Z256 38),(R (R Z5495 u56 56) u120 120),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1146,(R Z6516 u92 92),Z1146,Z1146⟩,⟨(R u109 Z2116 109),(R (R Z7458 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3357⟩,⟨⟨(R Z401 u80 80),Z5956,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1354 u92 92),Z6766,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2325 109),Z7816,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3645⟩,⟨⟨Z558,Z6160,Z558,Z558⟩,⟨(R u63 (R u29 Z1557 29) 63),Z7015,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u113 Z2555 113),Z4773⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5141,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z980,Z6366,Z980,Z980⟩,⟨Z1857,Z7396,Z1857,Z1857⟩,(R u124 Z2988 124)⟩,⟨⟨(R Z298 u102 102),(R (R Z5540 u62 62) u126 126),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1195,Z6562,Z1195,Z1195⟩,⟨(R Z2184 u108 108),(R (R Z7488 u16 16) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3463⟩,⟨⟨Z476,Z6016,Z476,Z476⟩,⟨(R Z1408 u92 92),(R (R Z6792 u16 16) u80 80),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u45 Z2386 45),Z3765⟩,⟨⟨(R u44 Z581 44),Z6200,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1627 u16 16),(R (R Z7081 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u113 Z2602 113),(R (R Z4822 u56 56) u120 120)⟩⟩,⟨⟨⟨Z146,(R (R Z5220 u62 62) u126 126),Z146,Z146⟩,⟨(R (R u84 Z1040 84) u92 92),Z6418,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨(R u38 Z1947 38),(R (R Z7419 u16 16) u80 80),(R u38 Z1947 38),(R u38 Z1947 38)⟩,(R u124 Z3089 124)⟩,⟨⟨Z340,(R (R Z5636 u62 62) u126 126),Z340,Z340⟩,⟨(R u84 Z1232 84),Z6614,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R Z2238 u108 108),(R Z7634 u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3527⟩,⟨⟨Z501,Z6068,Z501,Z501⟩,⟨(R u93 Z1485 93),Z6857,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R Z2483 u80 80) u108 108),Z3850⟩,⟨⟨(R Z692 u16 16),(R Z6252 u92 92),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1753,(R (R Z7196 u16 16) u80 80),Z1753,Z1753⟩,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z4896 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5010 u62 62) u126 126),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z773 u80 80),(R (R Z6304 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1819,Z7271,Z1819,Z1819⟩,(R (R (R Z2784 u102 102) u120 120) u126 126)⟩,⟨⟨Z185,Z5448,Z185,Z185⟩,⟨Z1124,Z6474,Z1124,Z1124⟩,⟨Z2030,(R (R (R Z7443 u16 16) u80 80) u92 92),Z2030,Z2030⟩,Z3320⟩,⟨⟨(R Z377 u16 16),(R (R Z5739 u56 56) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1318,Z6718,Z1318,Z1318⟩,⟨(R u109 Z2313 109),Z7733,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3614⟩,⟨⟨Z543,Z6130,Z543,Z543⟩,⟨(R u29 Z1506 29),(R (R Z6943 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2526 49),(R (R Z4747 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5100 u62 62) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z926,(R (R Z6341 u16 16) u80 80),Z926,Z926⟩,⟨(R u44 Z1835 44),Z7333,(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2942⟩,⟨⟨(R u38 Z267 38),(R (R Z5517 u56 56) u120 120),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1154,(R Z6528 u92 92),Z1154,Z1154⟩,⟨Z2136,(R (R Z7463 u16 16) u80 80),Z2136,Z2136⟩,Z3393⟩,⟨⟨(R u1 Z408 1),(R (R Z5972 u16 16) u80 80),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1359 u92 92),(R (R Z6779 u16 16) u80 80),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u45 Z2330 45),Z3653⟩,⟨⟨Z562,(R (R Z6176 u16 16) u80 80),Z562,Z562⟩,⟨(R u29 Z1567 29),(R (R Z7068 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2574,(R (R Z4782 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5150,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1019 84),Z6390,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1866 u108 108),(R (R Z7402 u16 16) u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u63 Z3012 63)⟩,⟨⟨Z308,(R (R Z5568 u56 56) u120 120),Z308,Z308⟩,⟨Z1199,Z6572,Z1199,Z1199⟩,⟨Z2189,Z7530,Z2189,Z2189⟩,Z3488⟩,⟨⟨Z483,Z6036,Z483,Z483⟩,⟨Z1414,Z6817,Z1414,Z1414⟩,(R u109 Z2409 109),Z3793⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z6218,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R Z1631 u16 16),(R Z7120 u92 92),(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R u113 Z2612 113),Z4839⟩⟩,⟨⟨⟨Z163,(R (R Z5254 u56 56) u120 120),Z163,Z163⟩,⟨(R u93 Z1076 93),Z6432,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2007 103),(R (R Z7424 u16 16) u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩,⟨⟨(R u103 Z344 103),Z5656,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u84 Z1239 84),Z6658,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u44 Z2243 44),Z7647,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3545⟩,⟨⟨Z506,Z6086,Z506,Z506⟩,⟨(R u93 Z1489 93),Z6882,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R (R Z2487 u80 80) u108 108),Z3861⟩,⟨⟨Z696,Z6260,Z696,Z696⟩,⟨(R (R Z1760 u97 97) u102 102),(R (R Z7201 u16 16) u80 80),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,(R u124 (R u84 Z2669 84) 124),(R (R Z4917 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5040 u62 62) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z900,(R (R Z6312 u16 16) u80 80),Z900,Z900⟩,⟨(R u44 Z1823 44),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨Z194,Z5458,Z194,Z194⟩,⟨Z1136,Z6488,Z1136,Z1136⟩,⟨Z2048,(R (R Z7448 u16 16) u80 80),Z2048,Z2048⟩,Z3325⟩,⟨⟨Z383,(R (R Z5772 u62 62) u126 126),Z383,Z383⟩,⟨Z1327,Z6723,Z1327,Z1327⟩,⟨(R u109 Z2317 109),Z7745,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3619⟩,⟨⟨Z547,Z6138,Z547,Z547⟩,⟨(R u93 Z1529 93),Z6970,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2531 49),Z4755⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5109,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z957 u17 17) u20 20),(R (R Z6348 u16 16) u80 80),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1841,(R Z7343 u92 92),Z1841,Z1841⟩,(R (R Z2967 u60 60) u62 62)⟩,⟨⟨Z284,Z5525,Z284,Z284⟩,⟨Z1161,Z6540,Z1161,Z1161⟩,⟨Z2156,(R (R Z7467 u16 16) u80 80),Z2156,Z2156⟩,Z3422⟩,⟨⟨(R u65 Z446 65),(R Z5988 u92 92),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,(R (R Z6783 u16 16) u80 80),Z1370,Z1370⟩,(R u45 Z2336 45),Z3729⟩,⟨⟨Z567,Z6184,Z567,Z567⟩,⟨(R u93 Z1581 93),(R (R Z7072 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2578 49),Z4803⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5174 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1027 84),Z6400,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z7408 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u124 Z3029 124)⟩,⟨⟨Z329,(R (R Z5579 u62 62) u126 126),Z329,Z329⟩,⟨Z1204,Z6586,Z1204,Z1204⟩,⟨Z2209,Z7588,Z2209,Z2209⟩,Z3495⟩,⟨⟨Z491,Z6050,Z491,Z491⟩,⟨(R (R Z1437 u20 20) u60 60),Z6839,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u109 Z2421 109),Z3800⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z6230,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R Z1654 u92 92),Z7171,(R Z1654 u92 92),(R Z1654 u92 92)⟩,(R u113 Z2616 113),(R (R Z4855 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z5273 u56 56) u120 120),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u93 Z1088 93),Z6440,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z2012 103),(R (R Z7429 u16 16) u80 80),(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u63 (R Z3232 u61 61) 63)⟩,⟨⟨Z353,(R (R Z5668 u56 56) u120 120),Z353,Z353⟩,⟨Z1254,Z6666,Z1254,Z1254⟩,⟨(R u44 Z2249 44),Z7661,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3572⟩,⟨⟨Z510,Z6102,Z510,Z510⟩,⟨(R u93 Z1493 93),(R (R Z6902 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3880⟩,⟨⟨(R Z719 u80 80),Z6272,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1765,Z7226,Z1765,Z1765⟩,(R u113 Z2708 113),(R (R Z4935 u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24965 ok24965)
