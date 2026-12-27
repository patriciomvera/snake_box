import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s37051 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162451) (lf 1071986461069115472) (lf 57349)) (node (lf 3825524773) (lf 810731505474502680) (lf 3825524773) (lf 3825524773)) (node (lf 48933703852103) (lf 8855401031261475225664) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449960491) (lf 1153011673687425032) (lf 7449960491) (lf 7449960491))) (node (node (lf 40133852209157) (lf 98966985793588) (lf 40133852209157) (lf 40133852209157)) (node (lf 11142328842871013457958) (lf 6420169582758764707864) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1513271052884082760) (lf 882790748511567884) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 13577312604388730732592) (lf 9002758786880050085908) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9731948680) (lf 900827138327379996) (lf 9731948680) (lf 9731948680)) (node (lf 16577405107) (lf 7084333436405832597532) (lf 16577405107) (lf 16577405107)) (node (lf 14564384969) (lf 90170355744804) (lf 14564384969) (lf 14564384969)) (node (lf 1711436585663037500) (lf 135253084520516) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10330573028832560971784) (lf 1135006070465912884) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953559221) (lf 8265105209906579554348) (lf 12953559221) (lf 12953559221)) (node (lf 1876131) (lf 1130512371275055172) (lf 1876131) (lf 1876131)) (node (lf 3391773) (lf 8707908128071660404772) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335435) (lf 3440993) (lf 1335435) (lf 1335435)) (node (lf 7046897713) (lf 1080949682140479516) (lf 7046897713) (lf 7046897713)) (node (lf 99135754527527676485877768) (lf 1080981565829988428) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 59930162339885) (lf 1153029265873731592) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1006739467) (lf 117657408552995) (lf 1006739467) (lf 1006739467)) (node (lf 7583703087) (lf 8855211858086892765208) (lf 7583703087) (lf 7583703087)) (node (lf 16443482329) (lf 1130494775464869902) (lf 16443482329) (lf 16443482329)) (node (lf 16443662515) (lf 140747555078166) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944596496389) (lf 810742494416699427) (lf 15944596496389) (lf 15944596496389)) (node (lf 1107989974287171734) (lf 8265006121918684200988) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1810587) (lf 137999849750566) (lf 1810587) (lf 1810587)) (node (lf 141304224555201) (lf 127557845188696) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1269907) (lf 1135012670153392192) (lf 1269907) (lf 1269907)) (node (lf 175926223011896) (lf 8265006131814288850990) (lf 175926223011896) (lf 175926223011896)) (node (lf 7315693637) (lf 1130531063107223622) (lf 7315693637) (lf 7315693637)) (node (lf 3195179) (lf 8707908129171172032550) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074084997) (lf 3342701) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 1008901983707070510) (lf 1417261) (lf 1417261)) (node (lf 1044953874296242312) (lf 1130494775062216712) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1135039063399366828) (lf 972854491232206860) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 9887797112474035109892) (lf 810731499300347928) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1482805) (lf 9297969744653746339864) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 10403102742) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664461493) (lf 101166210285606) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12147957909) (lf 1135001675037114412) (lf 12147957909) (lf 12147957909)) (node (lf 106115288703129) (lf 9298167905236374257692) (lf 106115288703129) (lf 106115288703129)) (node (lf 6241755165) (lf 140754334040102) (lf 6241755165) (lf 6241755165)) (node (lf 3326211) (lf 747687701318516772) (lf 3326211) (lf 3326211))) (node (node (lf 19193315342) (lf 117658683621452) (lf 19193315342) (lf 19193315342)) (node (lf 1614019) (lf 9298167915131978907694) (lf 1614019) (lf 1614019)) (node (lf 9003074085041038983332) (lf 1130537661385048152) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391803) (lf 130849266335792) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617434119) (lf 3187075) (lf 2617434119) (lf 2617434119)) (node (lf 130304812884133) (lf 109960827076680) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040681615) (lf 1130537656016338952) (lf 16040681615) (lf 16040681615)) (node (lf 1080995317913796782) (lf 1153012773601722382) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3154239499) (lf 1008889885857701912) (lf 3154239499) (lf 3154239499)) (node (lf 134702322573477) (lf 8265105198911463276568) (lf 134702322573477) (lf 134702322573477)) (node (lf 8191327264458147414166) (lf 13288824902) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986815065) (lf 15972810800) (lf 7986815065) (lf 7986815065))) (node (node (lf 118207768879239) (lf 864790095440904244) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056371) (lf 9297969755648862617644) (lf 2056371) (lf 2056371)) (node (lf 193520556769360) (lf 138005219033136) (lf 193520556769360) (lf 193520556769360)) (node (lf 3244303) (lf 7969822192339821985828) (lf 3244303) (lf 3244303))) (node (node (lf 55528894275589) (lf 1080981571400237142) (lf 55528894275589) (lf 55528894275589)) (node (lf 12027664485213765386246) (lf 8265105214304626065460) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15503777959) (lf 7305586267904576503816) (lf 15503777959) (lf 15503777959)) (node (lf 3342661) (lf 1098979471933440056) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548875) (lf 3359063) (lf 1153056760107286632) (lf 548875)) (node (lf 3288653833) (lf 963853892805378072) (lf 3288653833) (lf 3288653833)) (node (lf 57729259986953) (lf 9298239982621621616704) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 7305658325498614562824) (lf 16040943819) (lf 16040943819))) (node (node (lf 110510650499207) (lf 89620667826204) (lf 110510650499207) (lf 110510650499207)) (node (lf 131404458746023) (lf 702645109854011416) (lf 131404458746023) (lf 131404458746023)) (node (lf 5839151123) (lf 137998105182220) (lf 5839151123) (lf 5839151123)) (node (lf 141303419347177) (lf 1044916484390387732) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5570207763) (lf 963859940924637212) (lf 5570207763) (lf 5570207763)) (node (lf 12416508055) (lf 8264925057125391384604) (lf 12416508055) (lf 12416508055)) (node (lf 119311441666201) (lf 882795697320525860) (lf 119311441666201) (lf 119311441666201)) (node (lf 141304224719085) (lf 127556637229126) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 119309428007063) (lf 105558217064483) (lf 119309428007063) (lf 119309428007063)) (node (lf 12685058221) (lf 9298167914032467279916) (lf 12685058221) (lf 12685058221)) (node (lf 1892515) (lf 1130522266879852612) (lf 1892515) (lf 1892515)) (node (lf 3522845) (lf 1153056755543883812) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10920940896786848202760) (lf 864785696119324716) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 128107668906183) (lf 1135039055815114828) (lf 128107668906183) (lf 128107668906183)) (node (lf 139104396091627) (lf 1153049057083326472) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624254603) (lf 123158389719136) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446957) (lf 7379481339386699038744) (lf 62126769446957) (lf 62126769446957)) (node (lf 16443449493) (lf 1130531059349127182) (lf 16443449493) (lf 16443449493)) (node (lf 8389566579) (lf 101166076067876) (lf 8389566579) (lf 8389566579))) (node (node (lf 10182836929063844724740) (lf 900827139401121836) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35737953542169) (lf 7896107269240841109532) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826971) (lf 1130511269750145062) (lf 1826971) (lf 1826971)) (node (lf 141304157438144) (lf 17181638744) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1279072873654419468) (lf 109956263641155) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 141300197728441) (lf 7896107279136445759534) (lf 141300197728441) (lf 141300197728441)) (node (lf 6778560549) (lf 138003205521488) (lf 6778560549) (lf 6778560549)) (node (lf 3457325) (lf 101160438923312) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221601413) (lf 3375473) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 900818891184865332) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663115) (lf 1130504670667014152) (lf 1663115) (lf 1663115)) (node (lf 62129856897071) (lf 90169483231246) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 95118293049483) (lf 864780748853870616) (lf 95118293049483) (lf 95118293049483)) (node (lf 29140480991253) (lf 8265006119719660945432) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104419557713788998) (lf 1044920335768289302) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023543) (lf 129753513033766) (lf 2023543) (lf 2023543))) (node (node (lf 12147925125) (lf 864786790262095907) (lf 12147925125) (lf 12147925125)) (node (lf 172627352502314) (lf 7379481350381815316524) (lf 172627352502314) (lf 172627352502314)) (node (lf 15101304989) (lf 108862053597232) (lf 15101304989) (lf 15101304989)) (node (lf 3482023) (lf 8781397866791225835556) (lf 3482023) (lf 3482023))) (node (node (lf 352291) (lf 123156241842252) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 8265006135112823734324) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 1071984265065775208) (lf 7449927751) (lf 7449927751)) (node (lf 3350935) (lf 1071984262045827120) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3416479) (lf 10134560903) (lf 10134560903)) (node (lf 1062944631225090188) (lf 1135017066924834888) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040845455) (lf 140754333794312) (lf 16040845455) (lf 16040845455)) (node (lf 62129856946225) (lf 90169885884436) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9731956875) (lf 1080971123154092056) (lf 9731956875) (lf 9731956875)) (node (lf 101716973625493) (lf 9298167903037351002136) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 14496784472) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852597305) (lf 107764488110136) (lf 7852597305) (lf 7852597305))) (node (node (lf 963853893275631750) (lf 98961147199523) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224227824150015983770) (lf 8265006130714777223212) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123709958095064) (lf 1130511270958104632) (lf 123709958095064) (lf 123709958095064)) (node (lf 3227925) (lf 9076626836764408348708) (lf 3227925) (lf 3227925))) (node (node (lf 810742502000967812) (lf 1135024766928781398) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15503794375) (lf 9298167918430513791028) (lf 15503794375) (lf 15503794375)) (node (lf 925801) (lf 101164197019656) (lf 925801) (lf 925801)) (node (lf 3260743) (lf 1153056756886061112) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1138821) (lf 1138821)) (node (lf 7046750217) (lf 774704907478728732) (lf 7046750217) (lf 7046750217)) (node (lf 57730333745221) (lf 1135017065582264392) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129722712141) (lf 1153012773199069192) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 110511187370117) (lf 107214061830190) (lf 110511187370117) (lf 110511187370117)) (node (lf 1071952929991475342) (lf 9297861658262689251352) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1728659) (lf 1130531059214909452) (lf 1728659) (lf 1728659)) (node (lf 140753663541480) (lf 10066722838) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10134659219) (lf 1008892084880957468) (lf 10134659219) (lf 10134659219)) (node (lf 16577355943) (lf 810733699934355484) (lf 16577355943) (lf 16577355943)) (node (lf 123709622395033) (lf 1044925283906158628) (lf 123709622395033) (lf 123709622395033)) (node (lf 9335178535360133824700) (lf 17181491270) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 119309428007049) (lf 963875879145439267) (lf 119309428007049) (lf 119309428007049)) (node (lf 16980091053) (lf 810743595539005486) (lf 16980091053) (lf 16980091053)) (node (lf 1990851) (lf 1071964473856475204) (lf 1990851) (lf 1990851)) (node (lf 3490079) (lf 1098969576328527910) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3260771) (lf 4630585349) (lf 4630585349)) (node (lf 3020251147) (lf 1008900884195442732) (lf 3020251147) (lf 3020251147)) (node (lf 119310502109321) (lf 9298240000213807661152) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507057823917) (lf 107761535320076) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7453250302387237781643) (lf 734172511369134104) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3557187603) (lf 8855220865286147522584) (lf 3557187603) (lf 3557187603)) (node (lf 990910679371776148) (lf 738675560972320788) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8389566517) (lf 118758262374436) (lf 8389566517) (lf 8389566517))) (node (node (lf 99516339626131) (lf 963864884029186092) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825639449) (lf 963856087936237596) (lf 3825639449) (lf 3825639449)) (node (lf 2056395) (lf 1130522264866586662) (lf 2056395) (lf 2056395)) (node (lf 3162371) (lf 17181769832) (lf 3162371) (lf 3162371))) (node (node (lf 846763051944411276) (lf 963880284506996808) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 140750441922748) (lf 963865983540887598) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638241477) (lf 138004547862608) (lf 15638241477) (lf 15638241477)) (node (lf 3162419) (lf 140749836845104) (lf 3162419) (lf 3162419)))) (node (node (node (lf 7231862348606289805445) (lf 3178869) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90671650296583557193433100) (lf 1080962876280012852) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59928820162629) (lf 85221278613512) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503521126143666995246) (lf 130851414065166) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 95118293049477) (lf 83567984271384) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325255864341) (lf 7896107267041817853976) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441748167) (lf 11141341222) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986896983) (lf 17181229094) (lf 7986896983) (lf 7986896983))) (node (node (lf 1677910023) (lf 963877534318641198) (lf 1677910023) (lf 1677910023)) (node (lf 1548443) (lf 8855220876281263800364) (lf 1548443) (lf 1548443)) (node (lf 15101321431) (lf 138003205521456) (lf 15101321431) (lf 15101321431)) (node (lf 3211529) (lf 828752495148138532) (lf 3211529) (lf 3211529))) (node (node (lf 1400995) (lf 131954482479180) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 7896107282434980642868) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 140754334580840) (lf 16577798375) (lf 16577798375)) (node (lf 3473729) (lf 140753461166128) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208351879) (lf 3539325) (lf 11208351879) (lf 11208351879)) (node (lf 26941189349415) (lf 138548129792076) (lf 26941189349415) (lf 26941189349415)) (node (lf 130856783528078) (lf 10403020812) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129722695761) (lf 9932767252) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11745222795) (lf 1135014318682636312) (lf 11745222795) (lf 11745222795)) (node (lf 6936804533563976614036) (lf 7084324429206577840156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348761) (lf 16846258284) (lf 53332287348761) (lf 53332287348761)) (node (lf 1693418338862825528) (lf 129754720993336) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 48929945346069) (lf 963869287243235380) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362575901) (lf 7896107278036934131756) (lf 4362575901) (lf 4362575901)) (node (lf 140752589652184) (lf 1130522266074546232) (lf 140752589652184) (lf 140752589652184)) (node (lf 3211543) (lf 7969885242734605287460) (lf 3211543) (lf 3211543))) (node (node (lf 8412526040113556504708) (lf 1080987068958376032) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430036103) (lf 8265042170506912530496) (lf 14430036103) (lf 14430036103)) (node (lf 132506789388489) (lf 127552476479496) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490121) (lf 1153040265016705092) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1138823) (lf 3539291) (lf 1138823) (lf 1138823)) (node (lf 3825508361) (lf 900805697045331996) (lf 3825508361) (lf 3825508361)) (node (lf 57729796874249) (lf 8855446071655795523656) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930605) (lf 1098953083654111240) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 900799099506311300) (lf 109960827043875) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719405) (lf 7379472332187444281368) (lf 3288719405) (lf 3288719405)) (node (lf 16443449555) (lf 1130537656284774412) (lf 16443449555) (lf 16443449555)) (node (lf 7852679219) (lf 135249997512726) (lf 7852679219) (lf 7852679219))) (node (node (lf 7748434236364146507923) (lf 1134996726765027356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855785096216887446) (lf 9297969746852769595420) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1827037) (lf 1071946881670430756) (lf 1827037) (lf 1827037)) (node (lf 3129454) (lf 15972810832) (lf 3129454) (lf 3129454))) (node (node (lf 7969822186296669536392) (lf 1008913531800387648) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564847) (lf 9297969756748374245422) (lf 1564847) (lf 1564847)) (node (lf 7315726437) (lf 140750642962500) (lf 7315726437) (lf 7315726437)) (node (lf 3227943) (lf 8707691956389057855526) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630683653) (lf 3178861) (lf 4630683653) (lf 4630683653)) (node (lf 15772000427) (lf 864786795630952494) (lf 15772000427) (lf 15772000427)) (node (lf 972888033719779464) (lf 16845438984) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9298240007368016167084) (lf 17181016076) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 24740957888517) (lf 774702703288090648) (lf 24740957888517) (lf 24740957888517)) (node (lf 12148170899) (lf 810731500911099928) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269854576788) (lf 137998641790996) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16980549875) (lf 134151425392676) (lf 16980549875) (lf 16980549875))) (node (node (lf 99516339658901) (lf 1008913530458210348) (lf 99516339658901) (lf 99516339658901)) (node (lf 466969) (lf 8265105201110486532124) (lf 466969) (lf 466969)) (node (lf 6510321741) (lf 1130533259983028262) (lf 6510321741) (lf 6510321741)) (node (lf 3227907) (lf 135255903092846) (lf 3227907) (lf 3227907))) (node (node (lf 8117414155484147122316) (lf 1080973869248479267) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 565315) (lf 8265105211006091182126) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 135250333057104) (lf 15906676901) (lf 15906676901)) (node (lf 3326259) (lf 140750776483888) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4764803079) (lf 3424633) (lf 4764803079) (lf 4764803079)) (node (lf 90673421238057828838834188) (lf 963875883037933632) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939109294114947084) (lf 1044920334828765192) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507192058031) (lf 8560027918612425900046) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 774704907479523466) (lf 963853888912646168) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 93091568025198314593337380) (lf 963853888912982040) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116164807) (lf 12349300792) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805928259798) (lf 655408) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10256777027746147745798) (lf 1008913530592428078) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1564827) (lf 810742496027377708) (lf 1564827) (lf 1564827)) (node (lf 1585320401323098192) (lf 138004547862576) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3195149) (lf 1098968476816900132) (lf 3195149) (lf 3195149))) (node (node (lf 6778363941) (lf 1008923970718318659) (lf 6778363941) (lf 6778363941)) (node (lf 13490495621) (lf 963869282075770932) (lf 13490495621) (lf 13490495621)) (node (lf 16040911047) (lf 140754334679156) (lf 16040911047) (lf 16040911047)) (node (lf 3178821) (lf 891813886658396216) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (node (lf 61026184060967) (lf 1080987065535823968) (lf 61026184060967) (lf 61026184060967)) (node (lf 62127843418185) (lf 1130494775330652172) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510992464) (lf 7969732111551181389844) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 79724123619464) (lf 864776894657355804) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857884217955877012) (lf 8264916049926136627228) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287234073) (lf 16846340214) (lf 53332287234073) (lf 53332287234073)) (node (lf 2072827) (lf 13153992772) (lf 2072827) (lf 2072827))) (node (node (lf 48929945329673) (lf 1008905279020490804) (lf 48929945329673) (lf 48929945329673)) (node (lf 8389107765) (lf 963864884029259820) (lf 8389107765) (lf 8389107765)) (node (lf 1892581) (lf 1130537659237564472) (lf 1892581) (lf 1892581)) (node (lf 3375385) (lf 1153030367264423972) (lf 3375385) (lf 3375385))) (node (node (lf 11745419399) (lf 1135039060579942512) (lf 11745419399) (lf 11745419399)) (node (lf 44535120453701) (lf 1008911876090331200) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108541542600) (lf 738665108900970504) (lf 128108541542600) (lf 128108541542600)) (node (lf 3457357) (lf 1071975465952673872) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 90117) (lf 3227987) (lf 140753326932048) (lf 90117)) (node (lf 2617548809) (lf 864774701003046936) (lf 2617548809) (lf 2617548809)) (node (lf 57729796874311) (lf 9298122889031309770816) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040960235) (lf 747672308155727880) (lf 16040960235) (lf 16040960235))) (node (node (lf 4899151881) (lf 109964249595939) (lf 4899151881) (lf 4899151881)) (node (lf 11142328842871013457934) (lf 6641530511643681980440) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1513271053890756684) (lf 1130511268005314572) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 132507192107241) (lf 1044916484390125588) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731932296) (lf 85767007526940) (lf 9731932296) (lf 9731932296)) (node (lf 12819308711) (lf 7379481341585722294300) (lf 12819308711) (lf 12819308711)) (node (lf 14564384921) (lf 137999715532836) (lf 14564384921) (lf 14564384921)) (node (lf 1711436585662906428) (lf 17181474884) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 84122774184073) (lf 900825483422728227) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559213) (lf 8855401020266358947884) (lf 12953559213) (lf 12953559213)) (node (lf 1925351) (lf 107762542051396) (lf 1925351) (lf 1925351)) (node (lf 3440925) (lf 8781695104366632828964) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597579) (lf 3473761) (lf 1597579) (lf 1597579)) (node (lf 7046832137) (lf 1134992877669023772) (lf 7046832137) (lf 7046832137)) (node (lf 119310502125765) (lf 1135024762163740748) (lf 119310502125765) (lf 119310502125765)) (node (lf 68726792233005) (lf 1153030365385375752) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 2885804043) (lf 117660831580246) (lf 2885804043) (lf 2885804043)) (node (lf 62126769446959) (lf 9297933715856727310360) (lf 62126769446959) (lf 62126769446959)) (node (lf 14832836757) (lf 137998239137806) (lf 14832836757) (lf 14832836757)) (node (lf 16577880275) (lf 1044917583902015510) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004497941) (lf 810742501865848876) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107989973884518550) (lf 8855301932278463594524) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1827027) (lf 828753601303609382) (lf 1827027) (lf 1827027)) (node (lf 141303419248833) (lf 129756868477016) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1269899) (lf 1135012667535679552) (lf 1269899) (lf 1269899)) (node (lf 175926223011888) (lf 8855301942174068244526) (lf 175926223011888) (lf 175926223011888)) (node (lf 7315693605) (lf 1130533262130511942) (lf 7315693605) (lf 7315693605)) (node (lf 3244331) (lf 1153049059096592422) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221568645) (lf 3211631) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 1080959577745129518) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 85221278351368) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 1044912086343876620) (lf 1957999) (lf 1957999))) (node (node (lf 9887797121270128132100) (lf 810737553325326360) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 31339638579237) (lf 7379562404179991855128) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426915254295) (lf 738675561106538518) (lf 65426915254295) (lf 65426915254295)) (node (lf 16980549813) (lf 11140726822) (lf 16980549813) (lf 16980549813))) (node (node (lf 99516339626117) (lf 1135014320024813612) (lf 99516339626117) (lf 99516339626117)) (node (lf 105565532881048) (lf 9298239962830412316700) (lf 105565532881048) (lf 105565532881048)) (node (lf 8389369885) (lf 101165472088112) (lf 8389369885) (lf 8389369885)) (node (lf 3350935) (lf 6789149506826970382372) (lf 3350935) (lf 3350935))) (node (node (lf 1335331) (lf 117653516156995) (lf 1335331) (lf 1335331)) (node (lf 1630403) (lf 7379562419573154644020) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 1108004265991782488) (lf 7449944167) (lf 7449944167)) (node (lf 3473723) (lf 17180524592) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4764917767) (lf 3219847) (lf 4764917767) (lf 4764917767)) (node (lf 130303739076749) (lf 963880281084444744) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845511) (lf 1107970729612066824) (lf 16040845511) (lf 16040845511)) (node (lf 1974385) (lf 78070694674446) (lf 1974385) (lf 1974385))) (node (node (lf 3154239495) (lf 1008913529116033048) (lf 3154239495) (lf 3154239495)) (node (lf 103916265447589) (lf 8855401009271242670104) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061571222) (lf 16845946950) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986815033) (lf 16375513136) (lf 7986815033) (lf 7986815033))) (node (node (lf 14429659287) (lf 878307492533633076) (lf 14429659287) (lf 14429659287)) (node (lf 1400987) (lf 7379562415175108132908) (lf 1400987) (lf 1400987)) (node (lf 141302345490649) (lf 17181138992) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326223) (lf 8560118002699601379364) (lf 3326223) (lf 3326223))) (node (node (lf 88255274414894044026257412) (lf 1135024762163740707) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027736542807803314182) (lf 8855401024664405458996) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908841) (lf 90169080578056) (lf 1908841) (lf 1908841)) (node (lf 3162439) (lf 9076843020541638803512) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548883) (lf 3408215) (lf 1153056760912593012) (lf 548883)) (node (lf 7046832167) (lf 1008889889079164952) (lf 7046832167) (lf 7046832167)) (node (lf 48933703852101) (lf 963880277192048712) (lf 48933703852101) (lf 48933703852101)) (node (lf 9224444023324234301610) (lf 747672310303211528) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110511187370119) (lf 107212853870620) (lf 110511187370119) (lf 110511187370119)) (node (lf 131403384938639) (lf 7895909108658213191704) (lf 131403384938639) (lf 131403384938639)) (node (lf 12470512451469747699730) (lf 972862741059141644) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1153054011731837160) (lf 1153051256911921172) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3422740499) (lf 963856087936163868) (lf 3422740499) (lf 3422740499)) (node (lf 16577405095) (lf 8855220867485170778140) (lf 16577405095) (lf 16577405095)) (node (lf 15101272265) (lf 1130511269615927332) (lf 15101272265) (lf 15101272265)) (node (lf 9445872513900345131196) (lf 129755660517446) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 101715094446217) (lf 105564055633984) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685058205) (lf 9298239971626505338924) (lf 12685058205) (lf 12685058205)) (node (lf 1990891) (lf 1044942876092203076) (lf 1990891) (lf 1990891)) (node (lf 3359007) (lf 828753594659766310) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1089541) (lf 3162467) (lf 1089541) (lf 1089541)) (node (lf 10920940896786848186376) (lf 900814493138354220) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 119310502125705) (lf 8855446079352376918102) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507057873069) (lf 90169349013516) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11476787339) (lf 131954482741360) (lf 11476787339) (lf 11476787339)) (node (lf 7583834161) (lf 783709903146827800) (lf 7583834161) (lf 7583834161)) (node (lf 14832672917) (lf 1098963530759962638) (lf 14832672917) (lf 14832672917)) (node (lf 7852679221) (lf 107763145932836) (lf 7852679221) (lf 7852679221))) (node (node (lf 86321931657363) (lf 94568939356204) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362543157) (lf 8265042150715703230492) (lf 4362543157) (lf 4362543157)) (node (lf 1728715) (lf 1130512369261789222) (lf 1728715) (lf 1728715)) (node (lf 1157563658807279808) (lf 129757942218856) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1279072875734867988) (lf 109964249628744) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 106115624304824) (lf 8265042160611307880494) (lf 106115624304824) (lf 106115624304824)) (node (lf 107598678076773038304034852) (lf 127553751547984) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3506477) (lf 1044936275599491120) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11074183301) (lf 3408241) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416805) (lf 98965710798900) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162635) (lf 882790748243132424) (lf 59928820162635) (lf 59928820162635)) (node (lf 7584210991) (lf 91268994875406) (lf 7584210991) (lf 7584210991))) (node (node (lf 86321394720901) (lf 878307490654584856) (lf 86321394720901) (lf 86321394720901)) (node (lf 64324987412517) (lf 8855301930079440338968) (lf 64324987412517) (lf 64324987412517)) (node (lf 12617969311018801217558) (lf 1107970730551590934) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 974963) (lf 130853024677926) (lf 974963) (lf 974963))) (node (node (lf 6641530511650192507012) (lf 864786796906020910) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564861) (lf 783720898263105580) (lf 1564861) (lf 1564861)) (node (lf 2072797) (lf 138001997414448) (lf 2072797) (lf 2072797)) (node (lf 3514795) (lf 9002758795676143108132) (lf 3514795) (lf 3514795))) (node (node (lf 417827) (lf 123151745384515) (lf 417827) (lf 417827)) (node (lf 55530505150469) (lf 8855301945472603127860) (lf 55530505150469) (lf 55530505150469)) (node (lf 7986798663) (lf 1130534363923857512) (lf 7986798663) (lf 7986798663)) (node (lf 3375425) (lf 140753058463792) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208302727) (lf 3441021) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877763674252) (lf 117657408553036) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130856783528134) (lf 1130481581190922252) (lf 130856783528134) (lf 130856783528134)) (node (lf 62129856913489) (lf 9932505108) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 96216999387271) (lf 1134990677302861848) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702591025317) (lf 9298239960631389061144) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 15570526312) (lf 1777753) (lf 1777753)) (node (lf 7852466233) (lf 108863999754296) (lf 7852466233) (lf 7852466233))) (node (node (lf 1253401) (lf 98966985867316) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 8855301941074556616748) (lf 1548349) (lf 1548349)) (node (lf 1153045214564942040) (lf 1130512370469748792) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3277077) (lf 1153022670682914852) (lf 3277077) (lf 3277077))) (node (node (lf 1026919682631049378) (lf 1080987063388209187) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13490512007) (lf 9298239976024551850036) (lf 13490512007) (lf 13490512007)) (node (lf 7584161865) (lf 107761266884616) (lf 7584161865) (lf 7584161865)) (node (lf 3293511) (lf 1153030369411907652) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 3825606693) (lf 783712106733486108) (lf 3825606693) (lf 3825606693)) (node (lf 48933166948361) (lf 8265105225299742343240) (lf 48933166948361) (lf 48933166948361)) (node (lf 68726792478797) (lf 828737101985349640) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 110511187435657) (lf 107214464483380) (lf 110511187435657) (lf 110511187435657)) (node (lf 1071961176664260750) (lf 6420241640352802766872) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309215443) (lf 1062934733606715404) (lf 16309215443) (lf 16309215443)) (node (lf 140753663525096) (lf 101165136543766) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 12013707411) (lf 1008913529384468508) (lf 12013707411) (lf 12013707411)) (node (lf 16577454247) (lf 7896017197248293535772) (lf 16577454247) (lf 16577454247)) (node (lf 1008925627905540248) (lf 1130531060825522212) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 25636552814) (lf 14496235600) (lf 25636552814) (lf 25636552814))) (node (node (lf 828746454143238280) (lf 963875879145463872) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16980091037) (lf 7896017207143898185774) (lf 16980091037) (lf 16980091037)) (node (lf 1990819) (lf 1130537660042870852) (lf 1990819) (lf 1990819)) (node (lf 3522847) (lf 140748628820006) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409392645) (lf 3309923) (lf 1409392645) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 1080958478233501740) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595131529) (lf 698134917183275016) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104396091565) (lf 9395896332) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1155085) (lf 702645109250031640) (lf 1155085) (lf 1155085)) (node (lf 7717953587) (lf 9297942723055982067736) (lf 7717953587) (lf 7717953587)) (node (lf 1098999269854691476) (lf 747682760227078164) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 7852564533) (lf 127554355527716) (lf 7852564533) (lf 7852564533))) (node (node (lf 10537312403) (lf 1008900880973791267) (lf 10537312403) (lf 10537312403)) (node (lf 4362543129) (lf 1008892084881031196) (lf 4362543129) (lf 4362543129)) (node (lf 1663131) (lf 1044926383417786406) (lf 1663131) (lf 1663131)) (node (lf 3187075) (lf 130857722298476) (lf 3187075) (lf 3187075))) (node (node (lf 990878240020267148) (lf 1008916274136809507) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 140750441922744) (lf 1008901980485681198) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638241445) (lf 138004682096720) (lf 15638241445) (lf 15638241445)) (node (lf 3195187) (lf 107757508788272) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651620) (lf 1135006071808557108) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388872717) (lf 137997836746760) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194347) (lf 135249460641806) (lf 16175194347) (lf 16175194347))) (node (node (lf 6346382602072256233604) (lf 89620398833688) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 64325524299813) (lf 8265042148516679974936) (lf 64325524299813) (lf 64325524299813)) (node (lf 122610110881991) (lf 16845684774) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798679) (lf 12348489776) (lf 7986798679) (lf 7986798679))) (node (node (lf 5838675991) (lf 1008901980485435427) (lf 5838675991) (lf 5838675991)) (node (lf 2056381) (lf 9297942734051098345516) (lf 2056381) (lf 2056381)) (node (lf 1843423) (lf 127553751547952) (lf 1843423) (lf 1843423)) (node (lf 3227913) (lf 972867685371478052) (lf 3227913) (lf 3227913))) (node (node (lf 1466531) (lf 138546787221539) (lf 1466531) (lf 1466531)) (node (lf 11953940559313576148996) (lf 8265042163909842763828) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257863) (lf 1130537662727225452) (lf 15638257863) (lf 15638257863)) (node (lf 3506497) (lf 140753863868464) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355835527) (lf 3359103) (lf 13355835527) (lf 13355835527)) (node (lf 26941189349391) (lf 1008923973939626070) (lf 26941189349391) (lf 26941189349391)) (node (lf 130856783495310) (lf 738675560435449868) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129722695729) (lf 127553281785876) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11745222791) (lf 774708756574732316) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424759972) (lf 7379472334386467536924) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973401673) (lf 15973179502) (lf 5973401673) (lf 5973401673)) (node (lf 1693418338862694456) (lf 135252279214136) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 31337759301641) (lf 963869282075697204) (lf 31337759301641) (lf 31337759301641)) (node (lf 8389140541) (lf 8265042159511796252716) (lf 8389140541) (lf 8389140541)) (node (lf 843877) (lf 1044936279022436408) (lf 843877) (lf 843877)) (node (lf 3227927) (lf 8560181053094384680996) (lf 3227927) (lf 3227927))) (node (node (lf 1368103) (lf 1135030259721961539) (lf 1368103) (lf 1368103)) (node (lf 15503777927) (lf 8855337980866691924032) (lf 15503777927) (lf 15503777927)) (node (lf 1080992019110461640) (lf 129751499767816) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3539273) (lf 1153049061109858372) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 7046897701) (lf 85771571265564) (lf 7046897701) (lf 7046897701)) (node (lf 57730333745161) (lf 9298167929425630068808) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129722466349) (lf 140746615554056) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 900803497552822404) (lf 109964250185800) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 35737416622125) (lf 774702703892070424) (lf 35737416622125) (lf 35737416622125)) (node (lf 14564352149) (lf 1107970729880502284) (lf 14564352149) (lf 14564352149)) (node (lf 7986896979) (lf 17181098006) (lf 7986896979) (lf 7986896979))) (node (node (lf 1220629) (lf 1135014318951071772) (lf 1220629) (lf 1220629)) (node (lf 1107989974287270054) (lf 7379562406379015110684) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1810643) (lf 1130537657895387172) (lf 1810643) (lf 1810643)) (node (lf 25636552814) (lf 16375513168) (lf 25636552814) (lf 25636552814))) (node (node (lf 972878684850667656) (lf 1080969471201902627) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1581121) (lf 7379562416274619760686) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 138001997496390) (lf 7852597349) (lf 7852597349)) (node (lf 3326247) (lf 1153022670817132582) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630814725) (lf 3195245) (lf 4630814725) (lf 4630814725)) (node (lf 11745452171) (lf 900815592649981998) (lf 11745452171) (lf 11745452171)) (node (lf 1044945627757707400) (lf 738675560167014408) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1080994218402152620) (lf 9002749775282748817420) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 42333143932933) (lf 878296495538143256) (lf 42333143932933) (lf 42333143932933)) (node (lf 16308936883) (lf 7896017195049270280216) (lf 16308936883) (lf 16308936883)) (node (lf 1761367) (lf 85222083919892) (lf 1761367) (lf 1761367)) (node (lf 139104664576181) (lf 135250937036836) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10537345173) (lf 1080958476085461027) (lf 10537345173) (lf 10537345173)) (node (lf 12953526453) (lf 8855401011470265925660) (lf 12953526453) (lf 12953526453)) (node (lf 8389402717) (lf 1130534359494672422) (lf 8389402717) (lf 8389402717)) (node (lf 3260675) (lf 17181818990) (lf 3260675) (lf 3260675))) (node (node (lf 19193315342) (lf 1080973874818842696) (lf 19193315342) (lf 19193315342)) (node (lf 581699) (lf 8855401021365870575662) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 138005219033168) (lf 16443547845) (lf 16443547845)) (node (lf 3391797) (lf 118753162035248) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1543626759) (lf 3449251) (lf 1543626759) (lf 1543626759)) (node (lf 90673421238059478307602444) (lf 1008911879311720512) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939107644646129676) (lf 1130531058946473992) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175194287) (lf 9002749776382260445198) (lf 16175194287) (lf 16175194287))) (node (node (lf 774704907278172292) (lf 963853888912908312) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93091568025198314593337364) (lf 1008889885857775640) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653068487) (lf 16845832248) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986913385) (lf 14496235568) (lf 7986913385) (lf 7986913385))) (node (node (lf 10268893331) (lf 1080959579020197934) (lf 10268893331) (lf 10268893331)) (node (lf 2056383) (lf 7896017206044386557996) (lf 2056383) (lf 2056383)) (node (lf 1585320401323098192) (lf 138004682096688) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3244301) (lf 1107975676205858852) (lf 3244301) (lf 3244301))) (node (node (lf 29140078338053) (lf 1008923977362178134) (lf 29140078338053) (lf 29140078338053)) (node (lf 1026930679425286276) (lf 1008905279020564532) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911015) (lf 76974940848136) (lf 16040911015) (lf 16040911015)) (node (lf 3195205) (lf 8560181064089500958776) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7305658333200028598407) (lf 3473791) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026184060943) (lf 1135030261064368224) (lf 61026184060943) (lf 61026184060943)) (node (lf 62128917192781) (lf 85221546786828) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992432) (lf 8560027921910960783380) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 79724123619464) (lf 864780749122306076) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857885867424645268) (lf 8855211860285916020764) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510288921) (lf 2097307) (lf 6510288921) (lf 6510288921)) (node (lf 2056435) (lf 118760409858116) (lf 2056435) (lf 2056435))) (node (node (lf 10330428896601853558792) (lf 1008913530995081268) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4094009373) (lf 1008900880974053420) (lf 4094009373) (lf 4094009373)) (node (lf 1925349) (lf 1130538758749208632) (lf 1925349) (lf 1925349)) (node (lf 3408153) (lf 8560262117887677497380) (lf 3408153) (lf 3408153))) (node (node (lf 15503581351) (lf 702645114417414168) (lf 15503581351) (lf 15503581351)) (node (lf 48933166964805) (lf 1080969471202000960) (lf 48933166964805) (lf 48933166964805)) (node (lf 131957033582792) (lf 6789140484234552836104) (lf 131957033582792) (lf 131957033582792)) (node (lf 3178833) (lf 140751984590928) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 90119) (lf 3277139) (lf 8781713156148537688168) (lf 90119)) (node (lf 7046750245) (lf 900803498022076440) (lf 7046750245) (lf 7046750245)) (node (lf 44535120453641) (lf 8855446067257749012544) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726091) (lf 6789149491433807593480) (lf 15906726091) (lf 15906726091))) (node (node (lf 9740205143286557491204) (lf 83572547936280) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 96218744414351) (lf 7084252369413516525592) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513271053890756680) (lf 891797947766325260) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 141303419363565) (lf 1098959680723877908) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1543675923) (lf 85767007789084) (lf 1543675923) (lf 1543675923)) (node (lf 12819308695) (lf 783712102170083356) (lf 12819308695) (lf 12819308695)) (node (lf 123709622509769) (lf 828752501791981604) (lf 123709622509769) (lf 123709622509769)) (node (lf 1711436585126035516) (lf 13288210502) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 101715094462601) (lf 900825483422752832) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559197) (lf 9298122878036193493036) (lf 12953559197) (lf 12953559197)) (node (lf 1990887) (lf 138001863278660) (lf 1990887) (lf 1990887)) (node (lf 3473693) (lf 1153051257985663012) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (node (lf 7046897673) (lf 783720902826508332) (lf 7046897673) (lf 7046897673)) (node (lf 128106595147973) (lf 1080987063388209228) (lf 128106595147973) (lf 128106595147973)) (node (lf 110016824881924623630630988) (lf 1062924286098538504) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9597722763) (lf 123154966773795) (lf 9597722763) (lf 9597722763)) (node (lf 4362477613) (lf 6641611576436974796824) (lf 4362477613) (lf 4362477613)) (node (lf 16443449541) (lf 828747553117241358) (lf 16443449541) (lf 16443449541)) (node (lf 9224480056519836713138) (lf 91270471270436) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29138736029701) (lf 864785697394393132) (lf 29138736029701) (lf 29138736029701)) (node (lf 1515577) (lf 9298023790048298139676) (lf 1515577) (lf 1515577)) (node (lf 1827019) (lf 1130504672680280102) (lf 1827019) (lf 1827019)) (node (lf 141304157569248) (lf 134154915053656) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 1286173) (lf 1135014321366990912) (lf 1286173) (lf 1286173)) (node (lf 175926222979120) (lf 9298023799943902789678) (lf 175926222979120) (lf 175926222979120)) (node (lf 7852564549) (lf 140754334302278) (lf 7852564549) (lf 7852564549)) (node (lf 3375405) (lf 1153055656166457382) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000375941) (lf 3244399) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 1135002773273673774) (lf 26941055131661) (lf 26941055131661)) (node (lf 5167996939) (lf 137997836484616) (lf 5167996939) (lf 5167996939)) (node (lf 7584211051) (lf 1062926485121794060) (lf 7584211051) (lf 7584211051))) (node (node (lf 86321394720907) (lf 878300893584719896) (lf 86321394720907) (lf 86321394720907)) (node (lf 31339638579221) (lf 864774696439644184) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426781003799) (lf 85222217875478) (lf 65426781003799) (lf 65426781003799)) (node (lf 16443547829) (lf 118758396592166) (lf 16443547829) (lf 16443547829))) (node (node (lf 10537312389) (lf 810743593928343587) (lf 10537312389) (lf 10537312389)) (node (lf 499755) (lf 6641611587432091074604) (lf 499755) (lf 499755)) (node (lf 1843421) (lf 138001057775664) (lf 1843421) (lf 1843421)) (node (lf 3416479) (lf 7231871364596804927524) (lf 3416479) (lf 3416479))) (node (node (lf 303139) (lf 117660831105100) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 864790089602433076) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 1130538760896692312) (lf 7047274567) (lf 7047274567)) (node (lf 3506491) (lf 140751984590896) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4765048839) (lf 3375485) (lf 4765048839) (lf 4765048839)) (node (lf 846771849111306380) (lf 1008916277358231624) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14966907023) (lf 1130538755527983112) (lf 14966907023) (lf 14966907023)) (node (lf 62129856946281) (lf 140747018207246) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1215997189164187654) (lf 1080947480969109528) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 103916265447573) (lf 9298122867041077215256) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076770979996205891734) (lf 1269840) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986683961) (lf 16509747248) (lf 7986683961) (lf 7986683961))) (node (node (lf 14429642899) (lf 900818886352863267) (lf 14429642899) (lf 14429642899)) (node (lf 2056363) (lf 864785691555921964) (lf 2056363) (lf 2056363)) (node (lf 141302345474265) (lf 17181925424) (lf 141302345474265) (lf 141302345474265)) (node (lf 3178773) (lf 8707691955289546227748) (lf 3178773) (lf 3178773))) (node (node (lf 99517413499013) (lf 1135024764781297750) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 9298122882434240004148) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584161895) (lf 91268592222216) (lf 7584161895) (lf 7584161895)) (node (lf 3211591) (lf 1153049060304551992) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825524745) (lf 1080947483117223960) (lf 3825524745) (lf 3825524745)) (node (lf 57729796874309) (lf 1008916274136842312) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 8707610875103090622472) (lf 1941613) (lf 1941613))) (node (node (lf 84122371432581) (lf 107213927612460) (lf 84122371432581) (lf 84122371432581)) (node (lf 855780147877691534) (lf 8264843990133075312664) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761491) (lf 1130522263121756172) (lf 1761491) (lf 1761491)) (node (lf 132507124990184) (lf 1153055654958497812) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5570224147) (lf 963877533110681628) (lf 5570224147) (lf 5570224147)) (node (lf 16577405079) (lf 9297942725255005323292) (lf 16577405079) (lf 16577405079)) (node (lf 15101272217) (lf 891802896575283236) (lf 15101272217) (lf 15101272217)) (node (lf 9445872513900345000124) (lf 134153707094086) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 119307280490633) (lf 105558217089088) (lf 119307280490633) (lf 119307280490633)) (node (lf 16980091061) (lf 7084360467899201519662) (lf 16980091061) (lf 16980091061)) (node (lf 1925315) (lf 1130531062973005892) (lf 1925315) (lf 1925315)) (node (lf 3408159) (lf 91264834207782) (lf 3408159) (lf 3408159)))) (node (node (node (lf 872488965) (lf 3195235) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 94567664287788) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 9298167937122211463254) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127639725) (lf 91268860657676) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624270987) (lf 138549405024380) (lf 13624270987) (lf 13624270987)) (node (lf 11216124835161333678124) (lf 7895990173451506008088) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16443285653) (lf 140754333843470) (lf 16443285653) (lf 16443285653)) (node (lf 68727329415221) (lf 108862657576996) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 99516071190675) (lf 107213927055404) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825639449) (lf 8855337961075482624028) (lf 3825639449) (lf 3825639449)) (node (lf 2056403) (lf 91269867634726) (lf 2056403) (lf 2056403)) (node (lf 141303352131776) (lf 130857453863016) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1279072875734867980) (lf 963880277192015907) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1153027620231151800) (lf 8855337970971087274030) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906709733) (lf 138004279394384) (lf 15906709733) (lf 15906709733)) (node (lf 3457327) (lf 1062950674377408560) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221666949) (lf 3457393) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416781) (lf 963869285968166964) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388921869) (lf 1130511267736879112) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449960495) (lf 9529851918) (lf 7449960495) (lf 7449960495))) (node (node (lf 95117487743109) (lf 900803493190197272) (lf 95117487743109) (lf 95117487743109)) (node (lf 64324987412501) (lf 9298023787849274884120) (lf 64324987412501) (lf 64324987412501)) (node (lf 12618104419557713788950) (lf 11007123492) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 974951) (lf 134151559610406) (lf 974951) (lf 974951))) (node (node (lf 1237015) (lf 107214061273134) (lf 1237015) (lf 1237015)) (node (lf 1548467) (lf 7895990184446622285868) (lf 1548467) (lf 1548467)) (node (lf 1810589) (lf 10402529328) (lf 1810589) (lf 1810589)) (node (lf 3547567) (lf 9076545771971115532324) (lf 3547567) (lf 3547567))) (node (node (lf 1351843) (lf 123158389325900) (lf 1351843) (lf 1351843)) (node (lf 11953940561512800755778) (lf 9298023803242437673012) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 6912794663) (lf 1130537662458789992) (lf 6912794663) (lf 6912794663)) (node (lf 3408193) (lf 1071986461069115440) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355786375) (lf 3473789) (lf 13355786375) (lf 13355786375)) (node (lf 1062952877763625100) (lf 123154966773836) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 122059348295822) (lf 1130484879725854732) (lf 122059348295822) (lf 122059348295822)) (node (lf 62129856913457) (lf 101165002326036) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9731956871) (lf 1134996726496591896) (lf 9731956871) (lf 9731956871)) (node (lf 134702591025301) (lf 6420241642551826022428) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348809) (lf 16846225512) (lf 53332287348809) (lf 53332287348809)) (node (lf 7047159865) (lf 12348686392) (lf 7047159865) (lf 7047159865))) (node (node (lf 13745439023113) (lf 98961147322420) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575925) (lf 9298023798844391161900) (lf 4362575925) (lf 4362575925)) (node (lf 140752589668572) (lf 101165472284728) (lf 140752589668572) (lf 140752589668572)) (node (lf 3293461) (lf 7305793448880598712356) (lf 3293461) (lf 3293461))) (node (node (lf 1026915284114751620) (lf 1080987066810892384) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 118210990497927) (lf 900825483691229248) (lf 118210990497927) (lf 118210990497927)) (node (lf 860233) (lf 108860778528776) (lf 860233) (lf 860233)) (node (lf 3342663) (lf 972885277557784644) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 1335429) (lf 1335429)) (node (lf 3288637449) (lf 810733704497758236) (lf 3288637449) (lf 3288637449)) (node (lf 57729259970569) (lf 8855401035659521736776) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722662989) (lf 74772159791112) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 684626317392527492) (lf 105564056191040) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1071961176664227982) (lf 6641602569237720039448) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134419) (lf 1130533258238197772) (lf 14430134419) (lf 14430134419)) (node (lf 7986913395) (lf 108861718052886) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161191059) (lf 1080953531236483100) (lf 14161191059) (lf 14161191059)) (node (lf 16577454231) (lf 8264952078723155656732) (lf 16577454231) (lf 16577454231)) (node (lf 761939) (lf 1062939682415673380) (lf 761939) (lf 761939)) (node (lf 25636552814) (lf 15570108496) (lf 25636552814) (lf 25636552814))) (node (node (lf 972861642219094152) (lf 963877535526600768) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1581247) (lf 8264952088618760306734) (lf 1581247) (lf 1581247)) (node (lf 8929278100447367282850) (lf 1107993270875504708) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309861) (lf 828753596270444582) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483134469) (lf 3342691) (lf 2483134469) (lf 2483134469)) (node (lf 11745468587) (lf 1135001673762045996) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906121) (lf 698140414741495816) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127590573) (lf 129751768203276) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 24740957888523) (lf 878287699444989976) (lf 24740957888523) (lf 24740957888523)) (node (lf 11289920812058490978322) (lf 7084360455804573614104) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1098997070428668052) (lf 1130494775867523092) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 68727329300533) (lf 129753378816036) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12147925139) (lf 1008900885470511148) (lf 12147925139) (lf 12147925139)) (node (lf 532537) (lf 1080949679992700956) (lf 532537) (lf 532537)) (node (lf 9224371956932425629850) (lf 1130531060959739942) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195139) (lf 135255768875116) (lf 3195139) (lf 3195139))) (node (node (lf 990895282651873428) (lf 1008916274136809539) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 140750441906360) (lf 1080959575597350958) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443613413) (lf 134150821412944) (lf 16443613413) (lf 16443613413)) (node (lf 3277107) (lf 140750642249776) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1543577607) (lf 3375481) (lf 1543577607) (lf 1543577607)) (node (lf 90673421184014633310388236) (lf 900825488254632000) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 59928820162573) (lf 972862740790706184) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192090799) (lf 7231862345302922264590) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 702640716170477700) (lf 83567984533528) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64324987297813) (lf 8855337958876459368472) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415303) (lf 1269808) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880279) (lf 13153894448) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838659603) (lf 1008901984982138926) (lf 5838659603) (lf 5838659603)) (node (lf 1564851) (lf 7084360466799689891884) (lf 1564851) (lf 1564851)) (node (lf 1827031) (lf 138004279394352) (lf 1827031) (lf 1827031)) (node (lf 3326217) (lf 1044925280483147812) (lf 3326217) (lf 3326217))) (node (node (lf 1351717) (lf 138546787221571) (lf 1351717) (lf 1351717)) (node (lf 11953940561512599404548) (lf 8855337974269622157364) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638257831) (lf 1108016360619688046) (lf 15638257831) (lf 15638257831)) (node (lf 3522881) (lf 140753998102576) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208417415) (lf 3383707) (lf 11208417415) (lf 11208417415)) (node (lf 61026184060971) (lf 1080981567977685078) (lf 61026184060971) (lf 61026184060971)) (node (lf 1071978770662473870) (lf 1130493675819008012) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129722499121) (lf 135249863294996) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 783705509597364358) (lf 783715955829489692) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857885867424759956) (lf 774704902915325980) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973401625) (lf 16846274670) (lf 5973401625) (lf 5973401625)) (node (lf 1693418338057388088) (lf 17181376568) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 48929945346057) (lf 1008905279020367907) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094074925) (lf 8855337969871575646252) (lf 4094074925) (lf 4094074925)) (node (lf 876647) (lf 1130531062167699512) (lf 876647) (lf 876647)) (node (lf 3277079) (lf 9002902910864219226148) (lf 3277079) (lf 3277079))) (node (node (lf 6912532487) (lf 1135030264486920288) (lf 6912532487) (lf 6912532487)) (node (lf 8486466154191170060422) (lf 9298059838636526469184) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131957033582820) (lf 135249057988616) (lf 131957033582820) (lf 131957033582820)) (node (lf 3375437) (lf 1153049061244076102) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 1597575) (lf 1597575)) (node (lf 7046733833) (lf 963856091828633628) (lf 7046733833) (lf 7046733833)) (node (lf 99135754527527676485877828) (lf 9298239987019668127816) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 68726792429645) (lf 828737103596027912) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 900803498022609030) (lf 9664299075) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 62125695688749) (lf 7895981166252251250712) (lf 62125695688749) (lf 62125695688749)) (node (lf 14161584277) (lf 1130538755796418572) (lf 14161584277) (lf 14161584277)) (node (lf 7986896947) (lf 9076536757075279380502) (lf 7986896947) (lf 7986896947))) (node (node (lf 15944596496403) (lf 783720904101576748) (lf 15944596496403) (lf 15944596496403)) (node (lf 1107989974287270038) (lf 864776895462899740) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1810635) (lf 140748495478820) (lf 1810635) (lf 1810635)) (node (lf 141304224686305) (lf 16509747280) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 972878684850651272) (lf 1080971125838446656) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1441187618913452080) (lf 864786791067549742) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7047258181) (lf 1130522267014070342) (lf 7047258181) (lf 7047258181)) (node (lf 3424553) (lf 882796791798988838) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9463472261) (lf 3244397) (lf 9463472261) (lf 9463472261)) (node (lf 15772016811) (lf 95667175915566) (lf 15772016811) (lf 15772016811)) (node (lf 8560262138234951729288) (lf 1130493675550572552) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1135039063399415980) (lf 76971183046668) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 42334217674757) (lf 783709901133471768) (lf 42334217674757) (lf 42334217674757)) (node (lf 1466515) (lf 8264952076524132401176) (lf 1466515) (lf 1466515)) (node (lf 48934106587159) (lf 1044920335634071572) (lf 48934106587159) (lf 48934106587159)) (node (lf 16443662517) (lf 17181212708) (lf 16443662517) (lf 16443662517))) (node (node (lf 99516071190661) (lf 1080971124496269356) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416622745) (lf 9298122869240100470812) (lf 12416622745) (lf 12416622745)) (node (lf 6510321693) (lf 1098969578946330662) (lf 6510321693) (lf 6510321693)) (node (lf 3293443) (lf 135256305746036) (lf 3293443) (lf 3293443))) (node (node (lf 2342934) (lf 1135017065582231619) (lf 2342934) (lf 2342934)) (node (lf 614467) (lf 9298122879135705120814) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 17181139024) (lf 16443547813) (lf 16443547813)) (node (lf 3424565) (lf 127550328799280) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617368583) (lf 3506553) (lf 2617368583) (lf 2617368583)) (node (lf 130303739125925) (lf 1080969473349779520) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040681671) (lf 1130533257969762312) (lf 16040681671) (lf 16040681671)) (node (lf 16040943791) (lf 9076536752677232869390) (lf 16040943791) (lf 16040943791))) (node (node (lf 774704907479523460) (lf 963877532842246168) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 93091568025198314593222676) (lf 1080947480969445400) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804116066455) (lf 13154607172) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986913369) (lf 15570108464) (lf 7986913369) (lf 7986913369))) (node (node (lf 118207768879251) (lf 1080971124630487086) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466539) (lf 8264952087519248678956) (lf 1466539) (lf 1466539)) (node (lf 193520556802136) (lf 134150821412912) (lf 193520556802136) (lf 193520556802136)) (node (lf 3162383) (lf 140748494602276) (lf 3162383) (lf 3162383))) (node (node (lf 55528894341157) (lf 1080981565829988387) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 1080962874132234292) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 81372987424776) (lf 16577781959) (lf 16577781959)) (node (lf 3227973) (lf 9002902921859335503928) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (node (lf 61026049810447) (lf 1135039057157390448) (lf 61026049810447) (lf 61026049810447)) (node (lf 62128917192777) (lf 137998104920076) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510795824) (lf 9002749779680795328532) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 79724123619464) (lf 878307490923020316) (lf 79724123619464) (lf 79724123619464)) (node (lf 12416606375) (lf 9297933718055750565916) (lf 12416606375) (lf 12416606375)) (node (lf 5973286937) (lf 2097403) (lf 5973286937) (lf 5973286937)) (node (lf 2056427) (lf 127556503011396) (lf 2056427) (lf 2056427))) (node (node (lf 10330573028832560988180) (lf 1080962877555081268) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8389107757) (lf 1080958476085723180) (lf 8389107757) (lf 8389107757)) (node (lf 1990885) (lf 140749837656120) (lf 1990885) (lf 1990885)) (node (lf 3424537) (lf 9076770951952484466724) (lf 3424537) (lf 3424537))) (node (node (lf 1035923583015338118) (lf 774702708455473176) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259987013) (lf 1135012667535753280) (lf 57729259987013) (lf 57729259987013)) (node (lf 131957033566408) (lf 8707601867903835865096) (lf 131957033566408) (lf 131957033566408)) (node (lf 3211601) (lf 1062977062656868432) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 548871) (lf 3342675) (lf 1153055660595642472) (lf 548871)) (node (lf 3825606695) (lf 83572548010008) (lf 3825606695) (lf 3825606695)) (node (lf 57730333745223) (lf 9298167925027583557696) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726059) (lf 7231871349203642138632) (lf 15906726059) (lf 15906726059))) (node (node (lf 84122371432583) (lf 107212585435160) (lf 84122371432583) (lf 84122371432583)) (node (lf 131403384971431) (lf 7379400274593406222360) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728595) (lf 85221547048972) (lf 1728595) (lf 1728595)) (node (lf 141303419363561) (lf 8781478922788425629716) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3422724115) (lf 107212853313564) (lf 3422724115) (lf 3422724115)) (node (lf 16577454265) (lf 7895990175650529263644) (lf 16577454265) (lf 16577454265)) (node (lf 123709622509721) (lf 1130504672546062372) (lf 123709622509721) (lf 123709622509721)) (node (lf 14020088509751603462204) (lf 118760544075846) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 119307280507017) (lf 900827140743299136) (lf 119307280507017) (lf 119307280507017)) (node (lf 16980123837) (lf 8855446056262632734764) (lf 16980123837) (lf 16980123837)) (node (lf 1892547) (lf 972885282054144068) (lf 1892547) (lf 1892547)) (node (lf 3490077) (lf 1153055656032239652) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 10920940896786848202788) (lf 810742500590780460) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 110514274869385) (lf 1135030259721961548) (lf 110514274869385) (lf 110514274869385)) (node (lf 110016382146554406048989228) (lf 8707908112678497615880) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11476770955) (lf 123154966773827) (lf 11476770955) (lf 11476770955)) (node (lf 7583703085) (lf 7084333434206809341976) (lf 7583703085) (lf 7583703085)) (node (lf 14564237461) (lf 882790748645785614) (lf 14564237461) (lf 14564237461)) (node (lf 2007157) (lf 11006246948) (lf 2007157) (lf 2007157))) (node (node (lf 29139004465157) (lf 900814488306286627) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362543157) (lf 900805692481929244) (lf 4362543157) (lf 4362543157)) (node (lf 2056415) (lf 882796796832153638) (lf 2056415) (lf 2056415)) (node (lf 141304157569216) (lf 135254426697816) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 1279055281468375052) (lf 109956263641123) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 141300197744825) (lf 900815588086579246) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852564517) (lf 118757658394704) (lf 7852564517) (lf 7852564517)) (node (lf 3391789) (lf 882806686598234160) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964941) (lf 864790094165835828) (lf 59926403964941) (lf 59926403964941)) (node (lf 1925323) (lf 828747552714588168) (lf 1925323) (lf 1925323)) (node (lf 7584211047) (lf 140746884251660) (lf 7584211047) (lf 7584211047))) (node (node (lf 95117487743115) (lf 864774695634100248) (lf 95117487743115) (lf 95117487743115)) (node (lf 64325255864371) (lf 7896071238244798824472) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426780905495) (lf 882790749182656534) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041812513980596) (lf 127554489745446) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12147990677) (lf 810743601377476654) (lf 12147990677) (lf 12147990677)) (node (lf 417835) (lf 7084333445201925619756) (lf 417835) (lf 417835)) (node (lf 16980386013) (lf 138001863180336) (lf 16980386013) (lf 16980386013)) (node (lf 3449251) (lf 8707610890496253411364) (lf 3449251) (lf 3449251))) (node (node (lf 319523) (lf 123151745384483) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 7896071253637961613364) (lf 1728707) (lf 1728707)) (node (lf 7986864231) (lf 1130533264412213352) (lf 7986864231) (lf 7986864231)) (node (lf 3522875) (lf 1062977062656868400) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9597689991) (lf 3391869) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877763674276) (lf 1080973871396290632) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16040648847) (lf 140747891343368) (lf 16040648847) (lf 16040648847)) (node (lf 62129856946257) (lf 1153022669206519822) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 96216999387275) (lf 1080953530968047640) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702859493557) (lf 8855446045267516456984) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076798002144061472918) (lf 2056272) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852597337) (lf 2097200) (lf 7852597337) (lf 7852597337))) (node (node (lf 14429642887) (lf 900827139937992756) (lf 14429642887) (lf 14429642887)) (node (lf 2056347) (lf 7896071249239915102252) (lf 2056347) (lf 2056347)) (node (lf 1153045214564942040) (lf 882806692436803640) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195157) (lf 9002839860469435924516) (lf 3195157) (lf 3195157))) (node (node (lf 125906229502117) (lf 1135024762163740739) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430052551) (lf 8855446060660679245876) (lf 14430052551) (lf 14430052551)) (node (lf 7584161865) (lf 9127198728) (lf 7584161865) (lf 7584161865)) (node (lf 3227975) (lf 1153055657374416952) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 1106053) (lf 1106053)) (node (lf 7046897703) (lf 1134990678645768216) (lf 7046897703) (lf 7046897703)) (node (lf 44535120437257) (lf 1080973869248512072) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930667) (lf 9002758780282980319240) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 110510650499205) (lf 95668451541038) (lf 110510650499205) (lf 110510650499205)) (node (lf 1071961176664260774) (lf 8855139800492854706200) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1990867) (lf 1044920335097200652) (lf 1990867) (lf 1990867)) (node (lf 140753663541484) (lf 90170020102166) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5570453523) (lf 1008895937198424092) (lf 5570453523) (lf 5570453523)) (node (lf 12013854871) (lf 7379508363183486566428) (lf 12013854871) (lf 12013854871)) (node (lf 14564270233) (lf 1130512369127571492) (lf 14564270233) (lf 14564270233)) (node (lf 9445872513899808129212) (lf 135253218738246) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 119309428007061) (lf 107215269232704) (lf 119309428007061) (lf 119309428007061)) (node (lf 12684992669) (lf 7379508373079091216430) (lf 12684992669) (lf 12684992669)) (node (lf 1925283) (lf 1062957274601717828) (lf 1925283) (lf 1925283)) (node (lf 3440927) (lf 1044926379994775590) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409359877) (lf 3228003) (lf 1409359877) (lf 1409359877)) (node (lf 3154485291) (lf 963864887921655852) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906181) (lf 9298239994716249522262) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104396091621) (lf 9395634188) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13624500363) (lf 138551552508028) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 8264925054926368129048) (lf 1466419) (lf 1466419)) (node (lf 1098999269854691524) (lf 10403086356) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8389566565) (lf 11006509092) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268876947) (lf 963864889196724268) (lf 10268876947) (lf 10268876947)) (node (lf 466997) (lf 9298059818845317169180) (lf 466997) (lf 466997)) (node (lf 1728667) (lf 137999850012710) (lf 1728667) (lf 1728667)) (node (lf 1157563658807279808) (lf 135255500439656) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 10478164998020038557708) (lf 963880277192015939) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1153027620231151800) (lf 9298059828740921819182) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 129752774836304) (lf 16443580645) (lf 16443580645)) (node (lf 3178801) (lf 1071957873766367280) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (node (lf 59926403915789) (lf 1008905282241953844) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710733) (lf 1130512367248523272) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449927727) (lf 101164599672846) (lf 7449927727) (lf 7449927727))) (node (node (lf 95118293082253) (lf 900827138058944536) (lf 95118293082253) (lf 95118293082253)) (node (lf 31339638464533) (lf 900803493458673688) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104419007622332438) (lf 16845668388) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 974935) (lf 135251071254566) (lf 974935) (lf 974935))) (node (node (lf 1677910035) (lf 963865983540641827) (lf 1677910035) (lf 1677910035)) (node (lf 1548459) (lf 8264925065921484406828) (lf 1548459) (lf 1548459)) (node (lf 16980353181) (lf 16844980272) (lf 16980353181) (lf 16980353181)) (node (lf 3178761) (lf 1153012775078117412) (lf 3178761) (lf 3178761))) (node (node (lf 1368227) (lf 131948912148515) (lf 1368227) (lf 1368227)) (node (lf 11953832472922519257092) (lf 900818886621462580) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040927463) (lf 1130538761970434152) (lf 16040927463) (lf 16040927463)) (node (lf 3440961) (lf 140753326932016) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10134610055) (lf 3506557) (lf 10134610055) (lf 10134610055)) (node (lf 1433647) (lf 131951059927116) (lf 1433647) (lf 1433647)) (node (lf 130855441318030) (lf 698140415009931276) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129856716849) (lf 107762072190996) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11745239183) (lf 1134990677303123992) (lf 11745239183) (lf 11745239183)) (node (lf 134702322458773) (lf 6641602571436743295004) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288983) (lf 15838961772) (lf 6510288983) (lf 6510288983)) (node (lf 1693418338862825560) (lf 127555697705016) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 31337759301653) (lf 963869282075574307) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575917) (lf 900814488574951468) (lf 4362575917) (lf 4362575917)) (node (lf 140752589668568) (lf 138001057972280) (lf 140752589668568) (lf 140752589668568)) (node (lf 3162391) (lf 7969876235535350530084) (lf 3162391) (lf 3162391))) (node (node (lf 1026919682161262724) (lf 1080987063388209219) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15503909063) (lf 7896107289032050409536) (lf 15503909063) (lf 15503909063)) (node (lf 132506789404873) (lf 9127460872) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457353) (lf 1044942872669454404) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 1597573) (lf 1597573)) (node (lf 7046832165) (lf 864776900026302492) (lf 7046832165) (lf 7046832165)) (node (lf 57730333810761) (lf 9298122893429356281928) (lf 57730333810761) (lf 57730333810761)) (node (lf 68727060930637) (lf 1044909887320358920) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7379382255801213173892) (lf 107215269789760) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8781505959233624260750) (lf 7084324427007554584600) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564352197) (lf 1071941932861472780) (lf 14564352197) (lf 14564352197)) (node (lf 7852679251) (lf 10066984982) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161207443) (lf 1080971123422527516) (lf 14161207443) (lf 14161207443)) (node (lf 16577257623) (lf 8855247889082935050268) (lf 16577257623) (lf 16577257623)) (node (lf 190221686292554) (lf 1130533259848810532) (lf 190221686292554) (lf 190221686292554)) (node (lf 3129462) (lf 15838576720) (lf 3129462) (lf 3129462))) (node (node (lf 972878684850667668) (lf 1008911876090257472) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953575599) (lf 8855247898978539700270) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 1130538759554515012) (lf 1876069) (lf 1876069)) (node (lf 3326245) (lf 8560118003799113007142) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630618117) (lf 3457381) (lf 4630618117) (lf 4630618117)) (node (lf 11611234443) (lf 810743600102408238) (lf 11611234443) (lf 11611234443)) (node (lf 1044953874296258756) (lf 10402988040) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1135039063399416036) (lf 135249326424076) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 42333143932939) (lf 774702701744513048) (lf 42333143932939) (lf 42333143932939)) (node (lf 1482931) (lf 7379508360984463310872) (lf 1482931) (lf 1482931)) (node (lf 1098999269451923604) (lf 85222083657748) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 13724936101522781798452) (lf 130852890460196) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 86321931657349) (lf 1008900880973979692) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362543129) (lf 1134992876326453276) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 1062940781927301158) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 17181802604) (lf 3219847) (lf 3219847))) (node (node (lf 990895282651873420) (lf 1008916280780783688) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1597507) (lf 1135002771931103278) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 138005084799056) (lf 15906676933) (lf 15906676933)) (node (lf 3309875) (lf 108857020432432) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2617319431) (lf 3408249) (lf 2617319431) (lf 2617319431)) (node (lf 90673421238059478307651596) (lf 105562780565568) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551661581) (lf 1130522262853320712) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194343) (lf 7305649321597894688782) (lf 16175194343) (lf 16175194343))) (node (node (lf 774698310208405636) (lf 107212584878104) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93089501971846011145191444) (lf 9298059816646293913624) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311441649815) (lf 2056240) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 13288128560) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838659591) (lf 1008901980485607470) (lf 5838659591) (lf 5838659591)) (node (lf 1564843) (lf 7379508371979579588652) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 129752774836272) (lf 1843297) (lf 1843297)) (node (lf 3178765) (lf 1062939679261065252) (lf 3178765) (lf 3178765))) (node (node (lf 3557138469) (lf 138551552344140) (lf 3557138469) (lf 3557138469)) (node (lf 15369576645) (lf 9298059832039456702516) (lf 15369576645) (lf 15369576645)) (node (lf 16577847527) (lf 1130538762775740532) (lf 16577847527) (lf 16577847527)) (node (lf 3547567) (lf 882806687403638840) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355901063) (lf 3408255) (lf 13355901063) (lf 13355901063)) (node (lf 26941189316623) (lf 1135024763506229334) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750395977) (lf 747682759690207244) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129454063665) (lf 738671705970737172) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 79724190736521) (lf 810737553593761820) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002839869819446395028) (lf 7895981168451274506268) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288969) (lf 16510050422) (lf 6510288969) (lf 6510288969)) (node (lf 1693417238545760312) (lf 108864805060676) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 31337759285257) (lf 1008905283517022260) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094074909) (lf 9298059827641410191404) (lf 4094074909) (lf 4094074909)) (node (lf 106994141370981130044981282) (lf 1071957876786708536) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326231) (lf 9076689887159191650340) (lf 3326231) (lf 3326231))) (node (node (lf 10847144907794593103878) (lf 1135039058432458864) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1646665) (lf 963875879145537600) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461640) (lf 17180983304) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3391821) (lf 1062968266563715152) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204363) (lf 3408225) (lf 1204363) (lf 1204363)) (node (lf 3825606665) (lf 1008892088102420508) (lf 3825606665) (lf 3825606665)) (node (lf 99135754527523827993837576) (lf 1008923970718318668) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 68726792429613) (lf 8707691939896383438856) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 900803498022609028) (lf 13087408204) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 4362477615) (lf 8264916047727113371672) (lf 4362477615) (lf 4362477615)) (node (lf 14832836805) (lf 140747891376140) (lf 14832836805) (lf 14832836805)) (node (lf 16577896691) (lf 7305658333195195957270) (lf 16577896691) (lf 16577896691))) (node (node (lf 29139004465171) (lf 878297596391964716) (lf 29139004465171) (lf 29139004465171)) (node (lf 1107986675349635222) (lf 7896071240443822080028) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 2056413) (lf 91269867372582) (lf 2056413) (lf 2056413)) (node (lf 141304224686273) (lf 2097232) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1286299) (lf 1135012667535654947) (lf 1286299) (lf 1286299)) (node (lf 1441187618913452080) (lf 7896071250339426730030) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7852630117) (lf 1044943975603830854) (lf 7852630117) (lf 7852630117)) (node (lf 3457321) (lf 891803991053746214) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10000343173) (lf 3309933) (lf 10000343173) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 963865987433283630) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044953874296258696) (lf 747682759421771784) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1135037413930598572) (lf 1098955282677366796) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 42334217805837) (lf 878297595049787416) (lf 42334217805837) (lf 42334217805837)) (node (lf 1990835) (lf 8855247886883911794712) (lf 1990835) (lf 1990835)) (node (lf 65426915254343) (lf 1130531059751780372) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980549861) (lf 11140464678) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268876933) (lf 1135001672419213347) (lf 10268876933) (lf 10268876933)) (node (lf 12953526425) (lf 8855446047466539712540) (lf 12953526425) (lf 12953526425)) (node (lf 8389369933) (lf 1130537658029604902) (lf 8389369933) (lf 8389369933)) (node (lf 3318163) (lf 17181868148) (lf 3318163) (lf 3318163))) (node (node (lf 2342926) (lf 1135017070347386952) (lf 2342926) (lf 2342926)) (node (lf 680003) (lf 8855446057362144362542) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 1130533263338471512) (lf 15369543845) (lf 15369543845)) (node (lf 3359035) (lf 129749620490288) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764852231) (lf 3539321) (lf 4764852231) (lf 4764852231)) (node (lf 103915460010125) (lf 1135012668878323776) (lf 103915460010125) (lf 103915460010125)) (node (lf 13624729743) (lf 1130534357481406472) (lf 13624729743) (lf 13624729743)) (node (lf 16040911023) (lf 747675608838094862) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 1008889885857439768) (lf 1171471) (lf 1171471)) (node (lf 101716973740197) (lf 1134990677303197720) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571270) (lf 16845930564) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986913337) (lf 15838576688) (lf 7986913337) (lf 7986913337))) (node (node (lf 10268893319) (lf 1135002774548742190) (lf 10268893319) (lf 10268893319)) (node (lf 1466523) (lf 8855247897879028072492) (lf 1466523) (lf 1466523)) (node (lf 193520556802128) (lf 138005084799024) (lf 193520556802128) (lf 193520556802128)) (node (lf 3211535) (lf 7305739405685070168100) (lf 3211535) (lf 3211535))) (node (node (lf 55528357404677) (lf 1080981565829988419) (lf 55528357404677) (lf 55528357404677)) (node (lf 12027736550504451858498) (lf 1135006070465986612) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577781927) (lf 6124994647185017716744) (lf 16577781927) (lf 16577781927)) (node (lf 3293509) (lf 1044936275599687736) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1677795335) (lf 3539327) (lf 1677795335) (lf 1677795335)) (node (lf 61026049777679) (lf 6346382606463792283672) (lf 61026049777679) (lf 61026049777679)) (node (lf 12396716473473078755400) (lf 828747552983023628) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 13577312605488242360368) (lf 8560036929110215540756) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 9731948684) (lf 900805692213452828) (lf 9731948684) (lf 9731948684)) (node (lf 12416606359) (lf 6641611578635998052380) (lf 12416606359) (lf 12416606359)) (node (lf 15101272279) (lf 747687708499165220) (lf 15101272279) (lf 15101272279)) (node (lf 2072701) (lf 129755526299716) (lf 2072701) (lf 2072701))) (node (node (lf 10330573028832560988168) (lf 1135006073083625524) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8389107741) (lf 1135001672419475500) (lf 8389107741) (lf 8389107741)) (node (lf 1876163) (lf 891820488761327684) (lf 1876163) (lf 1876163)) (node (lf 3375389) (lf 1153040262869221412) (lf 3375389) (lf 3375389))) (node (node (lf 3288653861) (lf 783709907710230552) (lf 3288653861) (lf 3288653861)) (node (lf 40136939708425) (lf 8265105220901695832128) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 9002749773083725561864) (lf 7449976939) (lf 7449976939)) (node (lf 3244369) (lf 1071984262045827152) (lf 3244369) (lf 3244369)))))))
set_option maxRecDepth 524288 in
private def p37051 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12ae2d286d8893b12ac24e43d387720f4a8b5c5c507c52056264880d8a2e203442d8814a29b04140b88158a24f062c8b544db89b64532422c077224d210e24d853488cb119429a44dd878601dc26e83f49077171c416c5ff0ca215dc421886310591e6613b85cd038e20ec42288530f3207da41dc5ff0cd21942239c863107511be237852508e51d76430875ca2df214c422514f849a168422b914ea2db06348b5c03f013545a6077809c8f7f21d43df8348a2cf154c2b351658d3e1b623bbc7c90eed458e2d686030d0618ea2b9c57307c50f861dd83e08973060c04d44b5896a146c25c516187c6457e07287610fcd45762e885f4a2b714ac29284dea2b30d7414651578bea165411e8655052545561a7828ca2a717548a0c43322811dbe01c810507a605643ec88610edd45461e0804907b50b961728342a29f17fc31351278ba60f0c214912685ff0bfc1b4514d89b214d28a5c5ff0cd2172432851498b920f8a8a3c54701b90c4e188831306d14516431882d0aed450e2e98425228316c42fc513f81de040289ec7810f1944ee11e8368a273123427451378fb61f922d2c58b0cc1139e1dc85a507a51396272852309cd44d6281909ea2670ee403183fd098e44c40ac87750fd144c62e584c707c944be0c3912d80d2026a190c5dd00da0fd218fc31f06aa0c82895c03d01ee43e2894c5af0bf11d864298760a24f135c1fa5125801e05a23bac8470ee90bee21a809c85ef0bec1a682f6a2471c5c890d01d0379447e2aa83e709bd15a62a285510ad1447609d854d0965446e2a9856ca2330dcc1b6836f16c1445e1939112a22b073402381e8a2270ce419a8ab48c83151428585688c7b19042bd863ca22321b43d4c84f0f5102b6239846b015a03d2887c5bf03e144362a681b2893b127429a510b8c061982884c69f0b761b1a183c30706020da2883c5450ad144161cc8318822304440b451038af244062bd8660a053149c2364283a0520a0a0dbc19f0a9a06da87fc14705e943f605280f4a1f7155429a50f9814a035a87bc6f90e5143d67df8fc10cca3ef2879c13321d543c61cb9086a1df146428e846a8ae3151406e456f8ae214642b750ed90fe1f1e1a487d70f8d43ae2a69010a1d3067c0db50e7814a0352872c1a3033e0352871c1d1046e00a2870c3970755437e0768100a1bb123c35250db8036165286cc5cd07c70eec1f150d7877601941f250d5856e0da2869c1cf0bb61652868c55308d9433e2ed806b03f9433686087fa8fc71f8c430874ea1971b6c6b050c99b6e1b6c6dd50c7846a0a3284ac38321291a8e2ca86fb0d4614d2433c5cf0be91e560e2879503c51d164338745218b207c2ae50c386e20e8242cc86b0de61d1e3a3885887a30ee41e843df87760f7a860c8610fc542fe85f90c11d8e07fc75950c1842e082c75250bf9d4e3b741028ebe812f01a404b50bd893214d285dc06700da11b285cc3790e0142de67b8ce90dc233aa85ac3b90b3a10341e850b3846a0da206ec5530ad10366361870c8023036400880dca15742ac2ae50b18d7e1ae42ca47138d9e1c4a857c37d0c461c12856c55f21570e8c854c825104e1f4a39bc4cd0e1f41dc3c743b58df21c34387869f0b6a16521d9c1cd008216f417581ee813f0ed41a583b2813b027c007809c8e6b003439b8734a14f02a406b50a58abe428e38c90a1a03620723bec18110421db642d877c8e7f1cfc3b6509f891a138a84ec2bf06d1426e15b831aa1330dcc1d15097878207340278028a12b08d4132476790c61d9a3efc5bf009e0f6a3cbc81b0fbd1d0e3a187968163068c058474d8f26157c3a68828a11b150c29e8b888f1742343c550938c860a4a848c81d0abd423e1c781b4a11b21d440e508b828a04cc0145089825e04fc0145087846a0a4a0dac54d0369421683c855ea1070e141d850818fba1d6e429875aa0ff0e1c1d85075833e41d23b5c8470ed520f6429883ca0fb1be438747db90c61f6a404c875101141ee3c0881e8f4f21a43d35079a046207a407c827101d41de3a3880ca0e7067c8395075870a06da3cac7df10361e52839c54f072606da838c6b106f21c0a837c5e903ae3d5233ec8490cf941b63de885b10d541ae11a828e8bfb17442f945fb8bf615e42fe506983ae3aa2833c74b10dd21ce059860d20ad213643386190e8a212c340484990e621d442447498e922132821c37b2085419680d8864a0c721dc830d02320a5417e1c183aaa0a70ddc829505d8682406282dc32306ba0a5a82cc1d103a60da282bc23504d541562f4867ea0a7150c3588702a0a340dc1d0504f8f9a1e064348780a09b40dc1cf504b86e60dbc5bb50498f9a1eee43487baa08f0f141e38534a08b046c35384b2a087150c30c8704a0830adc81e503f86e60dc4597503d846a0e241b4503b8a8606aa81cc32b0d620e7c3809037a0461f3281ac33706562ada819c38b02724042818c5430e0540be0a0819ca05b1e1c1d2502b8f960e7a415c87f073e1f563a687d48e671ccc4158576a0531c6443d87ad909e1eb2813c1110051409624684b2a04721a443350218f96407e43a878aa03b21f43c8c8270f21406e43a8872a0330e041d550178712099a80ac3a30f0f21cc43a87ca8e971d2c3c350138726153c0dac19f027606d2808c19f0369403e29e83710355403630583630a69) (ReplayFast.packedGroup 6 0x10b47bd50b5a16a0172867d0cf1d65453e3cd84531cf144ce02e842d1d6544c60e385e3219f4694370830b1d753dbe27d84ef15c5071e7248ea51ede01741fb81c6a10316840508037049a030c84083d09edf01747b790bea16b10ac7584f838b9e16b434185f49edf10b47564f6d88a242d27a2d0b51cf346bc24048699cf210ac4344e799ee2109c7b7469f8d3e11ba72ec5ad0be91a7e75d869f1d71396e17684ae9cb30e5c1d74e558aa61902434c4311ed920be27d84ef1411017602e806b105e39e241ac09b007a03fa09ac13502311e6e01b88688d3f1a7c8bb405d9c923a9441a805d038f43643f6879b0b9a017c0e382771d4d20d685f919f1d59017602e88351d5e39648cf919b1ca939668c68e5922620c842528e5d0db6396a02ec82f00ba01ac73cc09b007a03fc04e4837a362039202ec82f106e39e47578f8307f201748ce8f4480bb027407f8eaf236a3a9c8a091510b9e3ad402e8eb69f0739e475648379d5e20dc73cc06d0ede0fd42bc8eaf229e010c1ed48538ba217e241aceaf106a01b43b78f82905f20bc0c88853234600f48999195010e433c73c5195832246ec73c5133832240327bec65b03f9213e1c2901089cf00e4273482f905e214c8ca884f2352021c7be90cf8baa07f48d9846e9efb214c4178e79031645ec8db4e799d4a3aa41038ea6905f392485f884f232a214c03591a3201a0c2c0c581cf007a05ac2378847219e196c17e833f1d1e046402d882f1d5a46b473c8f7b1efa44cc7b7500d9d523acc1108ea690a701b4190876f201a06444298ea8a37f02a406a500d80da1dbc80651b38cb617ea8caceaf232a46ca8dec6870be546ee0358098a3730af408c51b788de211c2e791290965468e7158eaf234646cc755845301fe29828d9d1b3236b3ab41fc8eaaa36701b43b7914ea3631d8439c51af8ffe1f728d1d195234606340c884a501fe0bdc5248ea91cd20b4475c51ad89820f845f78c150fd20aac3ba914d1ced46ae0508734a347468c8ca80ff109e46a653191a79d5a3ac42608e8e9caf3a9472b8ea8a34b3acc3768ea8a347010c03683f5234315e41ed500d864240328cfc06d0edd467623785cf228146568ca919b8086464a8caceaf232a01b441b51959d5e465441b51999a1a343c29a51978eea00328cac84f1d5e0c843cc831f03223e0a82dc39920b5395e1078eb290eb1f6c1e7486388a60f422b9c57307a1213e4318069109e1dbc43a4e559cae0fe472a484f909e218e0348863002605a2427c84f10eb218c021803f030e45ec42384b0909f218c009806902d213740c28187109e21d288bc7db07a5218e4318069222d464e2d883daa32313bc27d8ad0a31f17641fa518d9cb2100c72b514f9d66103475551319cb2103472a50cd8b8a19dc1f190cd0909445e04d81851d5140367598eb10dc23aea7c1ceb3082e3ac27b4c6770cde3e0a43acf611ed21b847b1486988a642d2431c069013644bc0c1884f0ede11bc8bd88470b9e218c2fb86871d79218e2d884b090c3114c1e7485b8b6e0f6a429ceb30dc63aea427ceb10dda3aca423c5230a5611b241bceb308063ab241aceb108023ab2419c0c5005120c6391809e905f45ec1e0802908920f6c23685bb0a4612ca413c6870bf520962ed81fc9037151488d48198ed600323ccc5e107e91dbe2e983f482e305c43b7405d80ba1e62255c5d70955205e37e900c902719a48a747d7877644c21eac39b222d036637c80d883c707140f143cd87720f321e7c3b9079d07de1dc83d4838f071c0fb43e587760f923c9c7d70f251e263eb87889003209c40047f1904e20923e4c8270fe11e8e3e487a28e831f243a047638f921d8a3aac7c90ea91cf640d873c8fd7206c3f545ab909e16aa3fcc84f0ff11fbe42787ee8f3f213c3cf47bd90b61ef23cec85b0f391f1643487c48f6b21a43da47f790d21fda401c87510051ee642387b88f43211c3d0423390a608ca3ffc8530ffd1ece43187b28e77218c39d475990c61d623e0c8610f811ec643087b08e63218439845ab906e16aa2bbc8350aed20464198576900f20c42bb4805905e15da28bc8190a2d200e40885169003205c28b47c59026145a245c80709151f0e401848a8f83200424547b9900a122a1a4c7c506911ede3e183488f6b1f041a442b58f6e0ad23d9c7b305691ec63d882b48f471ee415a47a18f6a0ad2119c7a304651cee3d08232801b1cec00647398e720032398c73100191cf639e800c8e831d04006510d833e44328a4c05f2291462e27f856885f7064417d432187860c82887c1cd221d433e0e790cea1bb1bec86e50d980ca43628c4c39720bd04660d081188d4b1bec352423f83a208fa0fec1cf03f906c60cf81b08367067c0d941b9833e06e20f8c1cd03e107be0e681ee83d707340f541ed839a07b2305c6fd0c151c3637c870c8e171be438543f587860fd20f4c1cd03d11c4637c8710a0630dfc81843db87820f6a26ec5dd09b91f7e1e087dea30f00a42c381fc84db123426f426984d20d3c13651858a3a11c28c1c65b0d19460605080e4a2ff03bc07f517d88560f0c26a8320a2f7146428e846ca2a316dc8a8504187324102144c1cf219e0a1c144917885cb0ea4172479b8f921e6a8bcc2fd06d145de2eb86d8a2eb010c218912ea267041489951738a5613a28b8d04f0739)) (q (ReplayFast.packedGroup 6 0x448e364814d22454bae07683f108dd4ba605980df01fd4b9e268846ca5cb0e4c38652e389520372942c54f25094b863e6839ea59b153c96652df869e489296cc36f05364b627c0cdfd1f0208447a352cf8b7a07c214ac54f259d0a4614a835705214b7609d910ca5670e2c959522581de196c14950af8a72489485752db85324b661178256a5af1b2418d52d5827612c2969c7d50a2d4b462a49032a59f04e4966c393202149f62a3927ca5971ac41be86190e0221ac43687bd0f524a62940c7870e2d48b62a4922ca0731ac431192872072219443587bf0f7a4a02957c547255d4b2629d9070a58f04ac962c49502314b0e1c387211bbd4b061c3907ca57f0e140da52bd8a8e446a95dc4dd0f320c6a95cc5e9054e3f2a95bc37503ae0cbc16e52b5889202c2959c139036148d608d9234a5630e5c82e52af8e4241f22d2c5850b494ab629f8704a557152406e506f854e41ba33ec29d0cf94aa62a387212235216642c9030a54f1bcc9038716a54b462c60a52a381660962849c0df21254a867ae8fcf20db16e40f542d9a0da0b6294fc54922354a769439067035d4a6e2a291f6a1d70e148755299854e075c1299297868e0b6294ac64301de0a4a949c6b121711eae3d5874b035d4a462eb8660a51f1c7c04f528d83d64a2e2de85b90e214a26117829d04ad4a1e311853f0e0d4a161c9907ca50714fc8575281868e090c16c527f8cb603bc238527d8e3a446a934c44924d144160fc91048c6318c43158594a4f7023408152798d4e40c2724c3951c9149de077828ca4eb14342b752738bd21a02938c38f019e06c40958137010e438c922524f8722493a935c0cd24d549be19382ab073d49b63258718a4d7031c014526981d202c2933c2b705e94996400886ea4c7413438152618d92053418f525fa06e1c12927c547249d49762dd83daa4b7481c3785249871e492292cc5472459495e32d828ea4ab0af48ce525384063e3a928c1f901d60a3242fc7d510bd493e38e9226a49b1c742b7524b8d9e1c5a924c54923dd49160679244a48f21948385245836209ac1328137248716e40f7524186fe150c3068704a47f0e0c900523d891a138291dc0cf20e548e68388b0ea46f0fbc2ca52358d4e0bd2919c50701b948c60a082f4a45f1514916c50d01b948ae2f486f0a45301c4014467d8c9619f2911c5492445489e319907ca44b21bc3f88558a3eb019c8fa467d8cfa1c62911c723223548868888252a43f0e1c900521d89de158290dc717203a06fa90cc1230355485e8119070a42b0be4909c35d04cd48461ab8266a41f051c808520d8c462d0a905d0650e05482637992078e8e21e2902c4870f89480e400887ca4030e5c1d851ff872e0a4a8fec549109d47ee1658258a3ef15448fb51f98a1a15142b551f789fe15aa8fac0410135203e407887ca3e716f40f551f190d61d1c37b51ef819e43a280cc395067640628f6c04b03d147ae0a691e98d920c7274fc5b303d538262a490749bc315248744ddf872a0cfc1d74183873245e414b40658306378403280631bbd37860c18e0900c237820c1c05500ae016474f4111830604428f3c5b323cb01040f6519f885a467a813c06f204d478e2d985f49eeb01c47ba51e1808e07b28e8c04b23a10f4e2d483d2a3bf16cc43351dd8b7e013c8a551dba08207f28ecc04b0b7a0bbc0f751d794ce0f9c53a51d5872a4172269c23f06d1134626984d10a69474e027915ea39316c48e4446588be11923a9c7ff0ea547462d982e985d207ba8e7c5af0be547362d483d090c716a443151cb856e0c72212c5d3084a44a2214c5d3085217e28e4c42507b5471e2f081fca38b172402c802d0fc60f8a8e1c3f70bf11f8e3f1808484bf0b8c12f51c180d6026a8dec7310eae030a04bc187012d46de21a8041225d46d62de81eea3630adc1cc831ca35f0e2482b51ad8b6610b42e985f8a353050481251a782ba04628d2c04100d6457a8d1c5b303d943ee24690fa84bf097c0f4519d892204628cac5cf237946360208268a2bf17542d9914b83fa07bc82081eca29316fc0f751378b7e07b2899c069030a025288bd1170fc944c602081e8a19f01b42168098a16b010c21980989ef70c9418f43d380760f4a7bcc5570e590f3e01c83ce9eef178407781fc9eeb0a2c41248438946210a724c33f0755017602e8e489ee30e541d64eb7806e114c2b947b78f521eda755c55d0f8a207a2b9c4810ffa1fec3ed90c10ae53a3e02f914904f6457a3f4c5df03f91a7e15f90dc85cf08f42ca42e585260d7411d80290232071e291852b08e101760e3806b00ba0fdc17383dd00be1a7c1858ccd199e3aec2e583e30fce1fa48b787751d5610d42ea83091d6207f48d38e8f0dba09bc8a68eb91d7a39a42d7818b05ca17d41448ea70d123adc8a58eb49d57017c1fb830b1d76172c1f187e50fb63acc86786db1d623ae42188eab0b3a12a41e980391cd11a7e17383dd038e01747548f71086a3ac437586e50d3d3dc67548eb30dc61ba475d8f7b1d713d7e294853308d93ab689b91489a1f0f7423748698b0618da173c1c700ba3ab44348f710792178c85a8d0d1a1e10dc7af819106163ddc36d8f751ef211bc14482e707520d0a7afcf5f0dc61ba47bb8f751ef7177c8b24f73814e08fa756d13122663ab27b8cf7b1ee610d47b84f7b8856) (q (ReplayFast.packedGroup 6 0x162c7c1858b0b5a068c0d083c3187e073c014802b0bc233541b1852906b214bc8a18d230612471c214830b0526138c3b78f77186605d42fa86891b7905d61fb81751b22361c6ca8cc70cde130c8eb86891b3105d6294852f09c605d46458dc308a630d20bac3f71896326c6ea8ccb08a619bc02a817509021d4c0424c4b87ee30d42298c9718de19bc26191d70d12327a61ac6cf14d530ce294852f09c630cc6288c4b186a31546318453098629aa691ccd50b16348c6bb8689043e35f26bbcc3f0bc239742c54d238b1616b461f85e11a4617d26b3c85309c5348e3448c66988f21141914c3f9a4630fc6b3858b0b5a33540d085210a5e068c1038daf1aee311a691c58b1ace16b466a81a10a4214bc0d18209043e36bc6918d77a12e474421484b09acf33fc66a8c59041234ca6abc21f1ae533261848cc89a9b17542fa4d199a323534514829d14b9353614d82a3146534665128a43055228e2686c0a122c1341605f8a2499ff33541118c36997714cc294846a996702847474cb18c06434a652c2051a0110f61e083c308791f8e290852f096206840cf85210a5e396c0a547d78fc61f5a649c1a109ae05a202bc05700aa347c1848cc498ff089410e8d4305d2340240bc8170be931de29985291877173c2e9846a9257160c31f484190ea1d4240bc6891ac5162e2c58cd48fc3114c516458b8b1633ba3a1c043007e12c22d1c0a10185162e1a8836304d624ac2d1858b186e21040218cdd007e010412685a108ae078c6588cbb0cea2df40ff8cb30bb63df20f1c1e3011e28b20f1c81716de01040cf8af5005630ec54d812303ee1f843a185ed03c6344261dc08d1459205e021803f102e173c89448419866010c020803f18e6085c64785cf102e210421a91289083148429784b08b1731c42c5824d00fa0d441b1826b1082040c516484188aa088c6d5458b842a162a40bc5210a5e12da2c5c58b00fa36bc495835106c609ac0d085210a5e068c84b804b0b66087c40b9309096d205e1048d228b17087c2d185cf049a24ac00a801706a20d8c13583591eea07f442085b3102e162c8ab4b4b88ae4202420cf7500fa0d441b1826b01fa3abc22a8a2c902f3dd42e780170342068c84b85b321a6205c6528d6708ae470c840481786be14bc1858c3a8b4724ac00a801706a20d8c13585330a520d64290835f0a5e205c2d1828f16960854111821f18fe210468c8dc918ee35da63fc35f0a5e31cc6478c7f18ef16cc2ea830b192521062908533125614a4297881706c60d642d1828f16960854111821f10820a4c1a8826b1b06093463b4cc3907e1e5c1e84c938b2a30ee98486a49083005400b835f0a5e013c0268c731a22341465885d50b620c2c42085950d4a44a421283f7238a34325a5c36306b2168c14785210a5214cc29788171256005400b835f1876324c1e48b4b042e084c62c8c470baa16c418585950d4a10942354c93987630cc126835106c609ac1ac85a30526312c22b8c7781de28b261dc36306b2168c14980ef12560104649804306a20d8c13583590b460a3c67985290a5e30ec5a582170426362c6b3830b06120bec6ca8cc71b0e138c2618a2e987724ac0208c93008600ac3348d830b4217fc6a6862696972d2c027804318752d2e62580411a1121060bb816d1a0a0c2466145a398ee33342d18c771b5e085410b81fd0baa31622d1cc7112560d441b1826b18ee33cc64980430cd2168c684845716962df413c918719fd168e021821703fe168c22b8d8b1a5a349a2d1c1ff0b4600fc33485ff0056067c57a862716fa21045168743011a461c0f18a9b024632ca63bcc7719e534b62ea81fc98ef068c0d0909712560104015835106c609ac6968c33041231dc0fe85d50446323a696c669049a355c22b85a110262d2c5be883f04f21e5c1e89187187e103c696518783fa17543464d579896082469381fd0baa088c6c54d4d907e34de3cb81f69a2b073c8c34c939a2a4c346494d158492093468a492b86a20d8c1358d371aae31ec98b8d01049e24ac22a8d4ca62f0d441b1826b26214c561e1846ca62306840d193149a6f34dc1a8836304d64c4498b8c7703fe082c63991a3191d4c5e0d081a3049a24ac6c18455212e34b40ff8eaea62b07b40e6857f005124ae0d081a3125624b40144d839b0611542288c809b07321c22b8d82a627363c2198daf9b5e07fc10a8c3e9b5f33fc1048c3a9b1f363c10b820b19fd363e68881ff1a6534de1a8836304d64c440d081a31a6e363c01481cd03fe34526c7c35106c609ac64983c11b1e4c4c6d78d14a62715fc0f653118342068c0e780290afe4c44649931303da3452989c3c11b1e36be124892d08a636ba988d3110782092c496931319021144643531387824c4a988c57f07824c44126892d2627115c22a8d82a62307b4639530f8342068c48f891d00514c361258c72a617054c0dd40d98a960e3406c51dd8bc201e48ee530985d607aa983c0bf03594c161e383c309c1182637e86090a694c0e0e881cf05194c0629e9218a5ff41cc02292cca5fb14f43e252fb891a140425852f984760a4a97bc62f0c52165297ac6bb0d821652292c52b0a4a138a979c1bf04b71e2c2ae425584b60d1412a52f18a064b52977d01b203e1c640df864301be11d28b9c55522e611d2976c48d0aaa0f9c280911f09c2) (ReplayFast.packedGroup 6 0x13c89b4d57870e4aba6a9c54f25c93526219919a8f3301e43cc4d43809e443a699d01f20361c5c0de86c9029a138a693c53908f6157a691d29704a1347e2a093069a3b15048b893069a2315041d0904f260d343629e837709f6157483d93009a1343a497f80d69a03404487480a5211533fe0a281b899d32194438901f20361f540df871904f6426266cc37f0a861e0481181ab246a40c2668c38d02821b0c17a4ccb8d9e4a0465d44d98bba13641fa4cc9819e4aca663c81d0ab9331629e855c99770cdc1d247378e6e06f265bc38b0369162e05080330b15329e0a981bc994b0a8c1cf4c9f8abe429440e8643203e43c463fc0df037d31ee38f907e98e71574633d0a10e2d312e1478293014a48a261dc38924260bca61ac54303591d363a681be9867011c13181f0902f16e413081ec8fdb10b48cd45c58342068c2e247e180ce312a3aaccdd19d20fec6704753a1ca05d2315c01d21b517160e68047005114ce0fc828c86bf4214382418599de00b60c28c350fc230cc3f1817500f2061461a8c330fc605d43f08071186a14cc29484750c0606141af852f0fc218ac184802d0446085468885b90fc605d400e800f21a607bc175830b0d49015e1fb87de805b06143158c73198a35246a98057043a171468083e30b721f8c3f6817518f61d54007802d010a31fc0b68cb68c5718ac11282231a8518ae6ab8d52830b18ac2d681850fc61d4c8ae462b8a6614a461d862a8d7b0fac03d462b86be14bc0c287e302ea003c8d185ad03de00740e685f50c56165435e86a48fc7011c3f14185830a310c2ea881718aa319a40bc1851886205c2ea8d1d18ab16b462a48178baa16b410a8816988736bc68f8d010406310a62cc04b096930fe02280fa986b061461b4c33999a0874675487582c6065a3f1c5b904c607b20c2c7e319a201ac0c28cd502ea30fc61a47e3830a33641038cd4830b1f8c0c88c33061642dc0c88529030a14bc18584e30a66467c43a4c338fc606140c885290a5e30cc40c85ad085a359c8cf4c3398662062625c0f702e930fe1318c3e8fc71f8c007803d02e9078e0d081a303c51f8e65d8c59193e026c04a817501ee312c65284350fc5312e29981a10a52068c0e78c4a98b3327c65d809b18b2073c6534cbb8a6614a485d4ca59b1e3292653c433262632966a98ca51a3d327e29985290b7207b413190bb02e9326e1b18351033e068c06a8011008e099a64bc1a10346073c03c8028991f011406d4c8b833e0042640c0df08d91d661b8853d21551d4e3a987591901321e2a1837f0e09321681083a0990305d40398cba98e7354c2048d4898e301e48e34c6f8f521f423a9c7590ea5210620190cc90333354675820b19a11f863f08d1f044634ca3f0c2090422354a3acc68519f51d4e299852908e1162e40c812883c715fc2c0802882eb162c3a981e302ea3e0c6d5417582ea1d640f18cd50fc208846b6830b076636e436d8db48fc3078c3f08cd483c705d43ac81cf18b2078c6398841080610346bf484198e6078c3ac87530bb607f41378c710c8605d40e78c5903e631bc6bf88410b8a017c6864c6f834606843ac81cf18de00a43a98f7518e2114c07f889e98df33540f186770b161d640ba81cf18b21d4c7c18c71229e31ba63bce790f3531ce66a81e30eb205d40e781a103460f0c0148041042e3332637c04118ed078e2c5875902ea073c62c87531f063dd466a8c7106c606841a881a31b16114c7af83c30052010401f82651a2232f412485a903c5312e98a80288ea7312c0ba8759039e33540d081a30ea636ac65d83c3005201043f0c2171d5d1d4e0ba8759039e14cc0d0852903461d4c0208c6e8ea733540ba875918961d4c0e78c5906c60d441ac82651976471c1498c7318ee03bc3f04c779b16085c6844c6f8052318e1e1846a8ea7090461f875318c530fe02093108ea7073c62c8c3f0ea6103464782491a211d4e0e78c59187e06840d1875318de0f0c014802b18e609242298d111ed23d12639cc73042e323a625c53302ea1d642c585290b5a1754625846a98c7321c1248eae987f30fc640400588a6001262ac6890be930d6666821319b11d660ba8cd50b161d6461a8cbb1b1e16b463b8c4b885a17e261acc5519aa1d6461a8c4b18c531be29985290a4214bc64282492331318e29985290a4214bc2339199042e367a62cc1a103460f04021802898ab33541b183510eb209942c585330a52363c8b1847098a3298450c80bf1455312e2c5835106c61d641329162986b0d441b1875904ca162c61a8cd4987f09246844c3587ba14cc294846b22c6363a3accce5034606840e68175008200a43ac8cd518e2068c0d081cd008200a484b8cdd0a4214bc22983f913563344105820719d6336421a91d109611d661e18ce08ea70f7465d400587f200dc2408eb70ffa00143ac80c282eb335467f81750ea630cc2c548419b2221046534c338a6614a443acf8308d521067ba8d268ea706840d18c8f18b236ac6cf802d080a01644208753049234440e690970876362c4d58029009632f443a8751010a082410f816d1a6633246b94753991e31646d58d9f10820164202802d0342067c0d182151a22073484b843b1b162c9c5b789ab0052012c0f28cbd179e048c3a948418342068c2298d8b212e08546884753908202120baccff19d6)))) (q (q (ReplayFast.packedGroup 6 0x407c80d81bf0e32037c14b53f186560cc456442978c860a5a9f7c1231cd54fb630692c0a7d713040de46b390ee1c5a355c6ab0d6615da9f4c5d30b294f9e5e4833715794f961bd8d1d17b5466680d926c8f6f0b3c16287b704a10b0e1ba82c29a3f4a248cc8d1ea7c7152c96053e18c362f6a9e8c39927a1418683087cd27bf0cac1d0503b86fe40ea161c77f0f0a1efc3d48347058609429eec11f024e1d02996c64326594f6e15e83688e27190c38953d9846a415c9ebc26727ab011c2d981eea7a7407c0df53d1a03e406c8f5835d21254f3e11a887310ee1e3484953cd8a864ee457353cb8f1221c483853c9a0a6419492553c78f1221c482953c582c64f0e2aa9134a7734ee4829503b8f02408c81d82d1206121ce1bf85430f02408c43953c18af21b1a439cc3510e61c129dfc781035545260279148a77b1e0c3de82d6a77716bc36353b990de1d2c6c5534b8a860dfc9a58c34a76f09ac13393b5808e46d29d9c04505f14ec61e383c1095d4ea636193a8875f011c02282f085db0e3417683aea75f0e5c63d53ad86de094a9d5c36f04ad4ea61c6910f0e214e9e1c593a6a7134e2402082f0a74f04e49bb92b2a74b1ca477a53a3870243829d0c72b273f18f479b539d8c463092266c51509994e5e0599396a7370dfc81d858b18694e661f393258aaa4c929cbc11b03714e5632180df05214e4e9578718a72308ec95a538f83a2073c147538d8e9219ea9c5c44721f54e26178937503d944468888258a2771bf489d465d8cba197c2ca53878c861c6284bc6fb212d4e16022804705ed470e8e18c34a707112485b42ed85da354a9c0d24b15c14dfe9568bf0a5b34b649bd537d891a12dc259850122a1203e40784c8a6f70dbc1d153798f1e1db40be523788e211bc2239236939327244e68028a6ef4dd48f082f0a3d7407c80d91eaa6eb0bc42de82f4a6e71b24274537182364b32887c2f30b72443a9b7c87d0f22329a9b6d01b0e2d4dae8cc8256a6d308bc1285037a06e0e8a9b3d037206135fe2288d7e8d03179c340536598e211ba9b1d19904a13e3e10d8f8ea6971e249a553318a5a147c2585253a66237a476082111ddd3d0619b88e285db0bb49664e17a09e0e826fccdf91eaa494c70b4df99bf2084410e8f40a6c317bc346510582be4412170c35d05c2099a9afc38904d20bbc0dc5349866a0ce45644e039c363e4c1018f5c85bf0e2416f93489bf337e41028e02a65f0e240f2932ea6bb484c330535b8e3e03629acc65b05214d5e367921aa6ab0dfc81d535387d211ba305c6310c16165239cc2330e714d4629f8bf8a69f448438c4e119c22386c1058e28a69b0adc18c534b90e21c1a9a4c25d06d14d1e06a8264a68b3afc726827f1dc14d0e01e8094a6830894624822118b508966228d45044a355299fcd451a420834622533d87ce4cee2aa846aa6730d7413253378e523ca299ac5df00e207f2999c87d0e2d3a969998219041a3a92999cde50402378a998d331041e08346f853319d8e08946f2532f807a0992996c6c90e35326e3068c9aa65708d4146906b2653037c3218c3ba65206fa0f3c1e71875407680e926ca653407438c4f458a9a3d12993c53f08aa1c12992c84709c14c8e1b98702a1ef43dc67e53218e5a3b9a98fc6c90e2d4c761b8836f15f14c6e2a58710a63315543cc53178a064c5619e8874a62716e417c52d998de4b62988c33d056e3342986c3351da54c2639680d8a60f1834384825303aa0bca972c54b071a4b92978c5e91db94b963618710a5ab178c37852cb8e523b9a957ce8f10fd4ab61f3846ea52f05841f684e4a3d71c5c8f581bca50f0cd41d252718f9a0e8a91ac1fb20d5424e38c9093037d48a68338c34a4331cac77352138dfa08e41b4520f80ce02628f7c619045e094a8ebc35d05e94476281848d223947362a18704a07b068415c903ca38f150c1bf91c303554716284819aa387419c818519ba5b246663d48784a3230504178518780ea07f2842c5f103ce42128b8c131028600a28b1d04f0745458619b9157990a329a8a7c2f71ace12d287fc38b21fd408681081bea26f0d741a7836305cd0aee15d86a4a21f0bcc17a804b03d924d649a89390b2927b64f689f10b29439630c8b7aa1b714fc2a18b328c17111c30550cd8fc60be285bd011216e43a2173d05905ce0da285dc047234542de02280d6a14343a4808804521f1425e15d8368a10b0f5c36285c0a1030da482c82390b29318e1e28c629efb40841ce40ab815608fa7bbccfb20813da616f83689e8b051c0dc4eb784fe08a2680c54d1a013a3e3ea83a09cb7046c35384b49bab143c96a4d6d871635b26e4c6172559370e11a90168883359c0f68041088136e630c8f369b6b194c32b85949b5f0e2c8084dab8aaa11c26cfc23504cd196632a86590b29366666492709b2b0fe475b4d91891a4bc26c7c32f2595362e1bb921890c710148e24035806a218a6c3c4f723211f0e1df87c28f830efc3e047b9877e1ee2245c3bf09151ec60e587b0856b072c15a47a383961e8a3d0c1cb0f411ece0e587b284670724119473b83921cea6c1c37b1a3d30d61bf8c349aff00ec8e64c9380ee324a6bec5bd2611044603481109aef0df49434d73871e47ba6b6c54d241d097e023825e8ca319a42e4827b0bfe1942619c5b91865325e1e18c969acf) (ReplayFast.packedGroup 6 0x13eca214355887a537c074838129c60eac1aa947ea9cf0df4381491b8a7614f448d547f9ada51faa72c37b0359538e081843ca9c34a0c57854a586f65292a6fc1010879537600c800f01b5536e70b81aca34f04b48d354ab9c2a080c7c6443da95610f2a56c4a505e951568339282a41f1d14382510f8f0230d4059838904d60d7466c443da95a10f42ab910f29b61ca423781c70d1a1c243198d6d29ba0a449078d6728a953761e181cf0616178415d92f6a9b70cec88754d9a63e44e2887d4ad0aae4064394838d0d1a1c2431982b7221d535e13d81bea9ab1e6423754d38d1a18cc39454d18a4e14c423854cf8aae528aa66c68708dd532e2aa84e088eb148c23a54c980ee0fd2a63c5e10b2953166d583f48c1711246d542398b2a08e430554c386f606aaa60c38d0e21319e633855e9c8b188c72254bf9c5e3b7c22b8ed4a97b112423654bb8ac242a41d254b988ae38caa5bc1ff042a382aa4bc1cd292d52d62a78710a9571a14a5554b38aae1ca29a0cdf905c6355462282111a4108969a08224a963155ca5094a8a95f149c298846aa957155ca55443da03210f2a56c5570d1252ae97294a9a0321ca2a53c53b0a7a2cbaa52c37f16d93d161c58f44a8f713dca524135892204d221ec5571ada037c87b872925ca1a2424792f309d651ec275860d030a13dc21e94a589f62812247c53d0a72286a21ec43d091d3b166f38edd04223afa247c54b087e11941f483e7091e4bdc41781cf1d89528e39494a18c664b929a0d341043e088c6ba549fa2e24042a4eccd9103d526e059949986e206b2a4bc1d104cd52562dc863ea9270dbc14d83a2a92313dc5b7548f88ee29a2a46c4f7164d522e27b8b02a9131fa48e54d098a9e41cc0528d08a90f16bc2d982f29d8b3b6c762820b1e410b861c482e09a230dec6885485871a4bd43885483a8ce0e82a40d23d062e137a8d3c491234d51fe1d780daa8fb13dc5f742b9a33e040209ac2b9026951ee19e902ea8f316042c7863ea3cb16e48f251a78572469a495c5791255096e12d81baa8ef14ec29e8539166d42f629d853914e1128625090bca8eb295414f8a3aa8e70e2417a508187124202a38c37106e613bc59e546f8f02360a90ac389242951b608a8464a50f0a7c94353b3a766036aa35c03f05f151a676d8ec503fe3ac2a33c37106de0dcc57e546580da010404c478b8f1606f2a2acc71241e450c85f53cd84b606f2907c011279a38bc9a28ed928aa3b527b4c041241d0b8e1718f68a8c70ae40968118a8c301bc038934ca8bf080475353ed8a764c8a9e6d3ed2799517629d853917f93b2e13d82771d954f369e68a38a06f0dcc81b9322a8b717b437b545588a628f2a29cc85037d510e2778a9c88eb14ac23a54198fe215829f6c29f054a28929f0c36f06e628d29e6c2991451424e80d901f046a0e64849468188f21a0232ec4710a6a123c32e504f9b06413c9bd482b9056492a9c6d4552511347e05f861b1a3d13362669070a4874e3443d507fa11a41fa8efc26b0096490a846c385254141fea0c839520fe2f9c58a91df0df20e1c9e683ad0bd242345ca80ef28ae4fb45ae82a727c24ae472e8fcea3bf2f9c5f49443279e2e5432582a124da17a47e888771f96477c8e6544397d22f9c5ae82a70c3218f47e7507fa0fe50e619f809ea7db03bca2153cd8a424fb40c2507fa0fe0e1c95053b983ae0a9c7ae508d8c960a847e894391f9541fe83f92a107064234a2952a1872a0ec2846d3b925420a9c84652a1a1ca4a829dcc1d7211b2e2454f908d277141fe1ca907f279951662a590b10e19515e0fd865f0521514ea298b40a8ab46643d254539b1e2be29e6cb3f279a30c2a0cca7928320e5c1d8923f070e29ec5278d8f1461506653c8a410c960a842f48fd11f96440643385cf220147361bf8781204630d48e680b328314de627a815326f2329aa28d26d20ca3722a27c54d1ae551362a08d8aa89712346995449a0ca1c12a23c3351f61511688a91ed0361510e11a82fd86d20bf4146544183ae3d9aa05c5bd0d8d36462a68d908c931924a058594a7e31534258413781a204dc0d853e7a7e24f9aa1fc0410129502e315802301e907060a681c0a40f1834a0547b7a40e1bd2161c2c30f6e06baa1ec2111f2550ee1a18fb099ff15341c780d119fd50e67c188670b5e1c2aa1bc1d7170d50d60eb8ebca8670abc8f554319d7a50be8f9906d0e1550b60eb8ea68e031864380542b84fe3e4aa14c5551a654dc69b882daa84f0dcc38250f9a0e64bfc68490f925f150962a690fa8d4717743515423845e0dd43da54218a7e41c2380c6b10e011c1e1bc8706a83f037c237536fa6de492a9cec7a70f6a0b2c12950e5a1ca309c5c4861b186143969ce861721c94e769ce8b86a83b0e441b4506186ee4182a0dc5b90c6d1926010801b01e9179632485e50cfd50663068268a82f046c25b46a18d421b1a9dec37702464ef46c554158d4e4c6aa09c14d27854f3e1cb8383279d0b5e08d82d6a30b14648c25411873241aaa07c6b12695503680f901b2125502e2a5907ca8131c9491f540786da4f7aa02c37107454f8e319871f27c5500e1f3843ea8030de46e44e8f86fe3a3a9ffc3291c2e362a747c87710fe40ec74753fd807a03529fdc5790cc14fe61c183b0a7ef150c9dc53f58f964fce80d924a852f)) (q (ReplayFast.packedGroup 6 0x34e41048c5d08e703dc9a1903321cd00de37e86f90d0618da001ccdf0006114422980371b8e1f8c6484037aa46337c00184531945000ea918cdf07ba015c001941b08e6371c8148d5501be3dd433a8d35181e081c21b843b1aea019c0c8943f01ee00dc64844738006506ca918cdf07ba015c8148f7519021e6c3ec87dd21821ffc86c84810ce234e2001d5230b9a000c3f18c9118ee320463540038b9a198ca918cdf07ba015c65f8dc71aaa32440008ca91eea34d4104820718b635d403380f7287e54447b440018b42017c24085730ffa1fec00184730fb643043ae800101ca15d414c8626997f548c2e68ca387ba14c4293846d19030f747ba8c81008e32fc6908223044231046518d24997f011c1ee82110416083c6228d451947019c07b951d287d320663e820b18f131de1ee85310a4e32022e6ccbf19be198c651952300ae31dc01bc6fb1b8e32a42d080371eea1f6469a90c10b9a12ec36791771b9d32fea9186850b72548ca448d41197e08446bc4cbf9a8235941058c5b00ae082c1038d7507660ba46e68d85197e36746e74ca380be3652650cca91946082c650548987ba14c42939488a8371bf437c941aaa470f74a57552187ba40a62989028aa3b0264a88c191086d52267ba846ca6ef173ca5753318d0e52ba6ecd0d3295d00de01b95229ba3147c29684ae9b3b363427387d9218236742ef90d91a69367637d86d909760c2c2e68d3485d3012c1744d898db6106c6e04d859ba21b6c6ec441ba3b24cc2208c8af0c2e227a058cd410412359202bc3f701621f7c02b8411080a0ffc6c2441198a60fe4626405781620fdc3ef8057189e549c6c043c98df21c92058c0b100ce149c02b853108d902c6020805707ee026c05883c10afe161c0f783f706a60d8420d95112a5e44a46d08d8d07f236b2058c3f70082026c1a9836101623624a94914881630fdc02080990792007c04d805706a60d840e6841b22da0644058926b26ee07a2058c04107ee026c02b853106ca02641e4841b032244bc1ad80b101ce1044a448d9d19be0fe46714d9d9a9e35bc1038d2e879301041fb83610a5a073401483c91b130fdc02b87df0837106c6c48d9d07f236a26c4c40b07f6366a20dcd811b0a10046c4441186ca0d4c0f481ef0b7209aa1e4d12f22da046202bc3f70792106c208952d008201b404d80572a4206448be951caa531294a97441b87924fa420d8d8d1b2f4fa40e685bf298e364e69a8d798412355220dc3c90832106c6c98d970dc61b6c6bc940b1b6d365e29383c3039a147c37e853106ce16fc3518dba9b271bec6c48d692a52365a6b4c6e30db635a4a058d92a8cb17fc3328626882307341e48c4d0b7e149c1e1851f0dfa14c41b386a318ca4fa462d8c53082e315c25283f38db631821e4c3c30dfa1bec0e683c90b2a0fcc1e4952d081a104420a83f718a607341e1836506c214b4020946503da36a4897916d023200a49359268aa5f45b40c882f4879354b4206841507920fdc2de8c532a4236dc020806d013606443748d6eaa5b33b49f4c1cd0b664fa2a63c6fd0df60f0ca6354ad894e52b2a95c6fb2a53177426a86d8a8171bec37c82eb2815549e2078d9aa7d31bf437d83c327d1549637e853106ce149c28f8d971b0254661e186a29af31b6ca8c84a51af1548e22b83d0aa4354846c4840d1b51548620884171b09547e6dd86e31add54766cb86e31ad15446a888403081a3602a88cd9b07fa36126b8d5111ae1546e28f852d2a29546637186e11ae1545e37e86fb039a0f042df8594aa2b16f425755138d460c6a6bdc6ed0dc235eaa88c6e31b89543e2dd9024aa1b11ec30b835eaa17542c53e862314dd542e30d861914e10f8e1c281b080030fe422885a107c600041e84c3f807e30faa79c53b29e5542632590a4aa0f0df430c835eaa0b0d0c18e41f78b5207da86bc2eb276912e6034803f097117362e690d69987115c01b8cc3102550de7548ec1040637a27ccd163201d3d9694090989e8f50dc5f34e1f8a8a12ba6fec1d7065a3d420dbc385036d1e56533847714dd08361068dfd1c3e0804706420d8f2a08641068f468f2b3d941018f9883ef1e540fb550388fa2982a80c06b03f953fe27d8560a04b151427f9024a9fb150c2ac9079206144f66c5913d194d53ee1c394f98e420ec2a7bd021074953d6154937aa9e70dcc2ae8c73103e20a481187d529e34c8c36f83a0a4630adc19e9230a9df0e0c72454ed86e60aa430c925f26f553ae3f894eaa83350641d054eb89ee1582a0cd4190fa553a62b090a927bd538e195882aa1db08bc876926ca9bf13bc2ae54db86ee06aaa64c0711a595316a62846ea9671f541d254b1896e12cc21191509bab15346ea484180be2102a52c3712949436e29d90daa8ff16bc6a6530186ee4c029c8c0f127214c0e1b181850c1a0d4413542e5a6060b9281cc37d2071312e9c78c4a9a470dd469152e78aaa4b9a94cc375253149161c792448ae70fe42b94f7b829a3dea0b8c3b902e134761bd8d1c86bf14ec1af52bb80ee4aea1aacd6d06a910f62bf85f886ab0d54a67843ca7670dc4a6d443d887a155c1aa810101d2040c39482b725ca0e3438487e327650d5619d94b106a9079e2d781e6a147428c2ae538589ae53221aac43d0206040407483551ada4b94384938501b50d561aa94b2a887) (q (ReplayFast.packedGroup 6 0x150c1db8027003a005c1e08023136213fc4db855d103e1e048119355186a360c8188c87006602cc22780b71252183422b861d0c261f1434b81090f72201c0068503119e362c4b391af1a2a026c03f81f51c0d181e9148c868b9b408c3c083c10b7b40c472d935486070c0c8bc44bf8c06181c14944418af2160c31d443f80d6449a213c0550fad106e1c29200882f0df430c853b0e090fa61f48f211e26100c7834407880e3a542618f0e880f130425f8e9887e71cb478f43e987d23c542038f0487d3105c2008f0887a3027c1d583870e49086e1e88edd04363b4a1e8c21704263bba174cced042e335a112c60327f618da107c5e90bda306201bc04f0006325c8ee4003806e000c6d480012a2e45241128d6f05d636dc37386dd041d089637286ed041f36ec2e88dac806f00dc000914906a60d84a56403780060004a8b914905d600dc2ef90c90002545c01b85d519d900de00180012a2e00dc1e88dac806f00dc00180011b76452417586db1b6d00de00095170ba2000c6a78d2f041636b2001c001006e000c21887de80070004a8b80030bba0ba202bc37f20a2321a001c00300ae35ec0018d7100af00dc00085bf0a3e14b41074003806e00042df851f0a5a000c2188057041f0ecc1074057806e000400184331aaa54b42df83c10dfa1bec6ba82071bb234d201bc001006e089402b8d970002545c6d085d51a9608246954057844a00dc02b82231a95015e0009149044a07342df94c70bc6015a112c001229208941758037189e31849f483f318b5089601b80010b7e0f0437e853106ce149c1ad851f06c207341128c4f298e544a112c037000208946cb8d4b043e35aa112c5e3044900de1ee86fd00020f0437d85bf1bb200da058c5570e4900de01b80012a2e0fa420d80b11ab235543f185cf18fa356c431933f23a232e40bc84271aa102c6000951707d2106c21f85cf016110fe01b8001041234d469c8d3b0fc6087c63c8d2510c6474465a81791a62109e21787de88370f749bb8c5a87d3189c2f1800100ae452201bc0012a2e16fc2988527039a00dc1f4841b18b63114213846b0bb61102213cc4518b6531c220441b8002359c306836506a609ac213841b0002545c298852708da197c03380f721f9109ea57841b8002109c3ef43e98002545c1e8d3e926ed0ba62eb94ae806f00dc03e80012a2e0ba46cb9377087e000a174c0030bc600dc03e80012a2e0fa421f420f85d212ca01bc20f0002545c8a48003085e00dc2ed8056841f0004a8b80370bb6000c2178d9280af01f41b2836706b608941119340806f00040018423295d000e3ef8001839a173410794c70b2e00dc9f480010006015c20d8d8d1aaa00c422883d10cea39e220dc1cd0b9a083ca6385bd27d2000403e82231abe089418590ca842313eca79420f800217349f48d930422088c69040b1841234d201bc0370b9a4fa400081cd1aaa356410885b9298e348201bc5cd27d20f0c00086fb039a088c1048dc71a6a506c01b85e10c6100060018001039a02c42d993e91b02083c20d8da308a252bc37e86fb0b9e16544e886871b49106e00093e928361a246d2420f800202c49f48d4b0006198c33a941b1b4502c60008ce3039a02c4107841b18ba16e4a638627988a11061058c40883711041e186fb039a106c31386e70dc2374c6eb941b006e1774318462787861bf429883670a4e147c0e68dbf1b8216e436d86a31b891106020835b06c21662107c0b10786000c02b86fd06ca1bec1ad851f0a5a07346e38d8d18b61f8c2dc8c91298e16546aa84531a6a17646e5828f04f22e9c21582071aea502c25740b181621104676804106b60d84107859980da10ac8be809b225e064418e420f839a083ca8d94c68aeb064404d420f99ea334c10781cd0df61bf41e185d90b2a16f403680411ba210ac04d819119b5110605883c30dfa1bec0e68c5b18be17642ca85bd18c20fce36d86e718ca54ac62b40b18162311400180b1189a114462d86670c8618341b2835b0aea1a345da828f044a0c2ca0583f318c902c600186670c8618341e1805706a6147c0e6804100da11042cc86270d1a1e5c2288cc3181e10ac41f879b016232342de86e7193120fe321836506b60a4c6388bb504f632823cbc06d0cce190c1e1836506a60d6c28f87970f360a4c638820b1a511e6e07b80a521ce0254014812b20211e5e306836506a609ac6418455049a2df2313c00300ae189c2de86670c86183428f852d1a8e1a342288c0f085612ba313c0030cce190c30683c300ae1bf437d81cd0b2a351c346845107d2303a058c001039a02c402081ed0482149c1e181cd0a3e1bf429883670d461664036800308a2519441f87970f363db464e80390dc23624636842b22d9110600186670c1a36342288d550c86015c28f852d0d1a303c215951500ae303c321835b039a531c2208d3520d609e45da45cd8002338a2bac26f04f231c462044738416334a058cd692a49000e0008d9b27d236b400180011b364fa46d683c30dfa14c41b385270a3e07342de86a32816547a01bc6fd0df25252001cdb70db61b9c6dd952b1b5100066738cdf00ae1bf437d81cd2a46000c2d985cf0c56165400b91a303de00dc433801706ca0d4c28f86630d0e09ac2ba84511aca00046568f75016211cc6344575802e147c6ac95211eea) (ReplayFast.packedGroup 6 0x7400b814b031607bc0fe85f5054237e20c7ccdd203206941e18027002e0f04636814b0316063c1f48439136d31b66708cbd203225ec20085870afe007400b81ef03fa31b46928e851d0207fc73e4d258afe16449f186c699c71c7c31992c099c3337465e9019034a3382636c3c1078e1a9c3588c6d13e933862bf801703e224e44ac897b0802009c0eb82991cee0cfc0a54cdd80fe27d494785910afe161c2c689ed00fe27d41c38cbd12b240644bd81a50802009c00b86610c963924471814b06623a1a65eccbd203225ec2008cdd13ea1ac4829886b0f7a48fc95b893899bb32f41cb901918f641fa66dc6331b3d32f62bf8017203207bc4bd8377034a100465e89f50a861ac4829886b10de1ef43a592b7035e24e40599094997b25ec197857f002e07bc2c685870b221be41c3871f13da17d42f48cbd23123d8c0eb8938997b17a44bd8401004e005c19f906f029624e473d8cbd1d0608d40ff83031cfd33461c986c6880331a4471811b0802046c1e383c10a9a12dc2bf85911ada4b343634cbf922635b44bd4cb987820f1c9f844019226048c200897a996b0e4c0dc4cad9ada244a654c33b1ee1328e2a684b69943033c7a244019922100262fc38118bd32461e083c70d8631b62a584b698d322a4636899918d23284648850f136d324665183c307823244195897b056e32dc66884011225328e2c3857f012626dc2fc85ed066a3bba650cc690a1e06442c3857f07860f044db85f9193b17b477e8f0907fe37c264cc537096d32466f48ee907fe3baa646c55513b631de1b693f527bd31b663b89f51c920e146364c83a0c61c5a640c32f288131e67ac8f4b041237fa63bcc77070e1c7c6ef4c778b2215fc2c3858d13da31a42878503136e17cc4ed86d90bce1b3c7974c6d80fe244a635c37324c531a61f489b703ea22a2632c0930339318e2a584b098c31be40cf854f208d317e15b833b05e9316e15b833b072a0c6262bc9f50c4624e2627c9ab08f626ea486c8b502a6243260ccdf704063b424e6c14d0d9213924b3cea5286d07d61e183c103e91d4e00e80170ea51d562a38549137e01fc48047138e262744311893c8e27185c30c892c8b9b0e5c863440180fe27d21fdc5490ad507de01d81f685d316342c3857f0b2227b44e6861713e9000603f86ff0b1a15fc1e183c102f60fec1748401000217342b285490c6e241c21c89170c2e3bfc78b84531c6a222c07b917a8b9b01fc0bd83fb05d2000428580dc800305ec48085490b1a161c1e183c507820f1c2a985350002333ca57846d0cc20a2c66981ff19ad10060bd83fb078a0f1c67e856f0a1624042a4840085d3151488d82e900fe05ec1fd85cd0eaa1c4a2e6c07f02f60fec17485cd07860f0421b86870a4d1c4e2e6817b07860f141e389010a9214d42a8871913621c4c43e86cf0f223c9c9f58f0e8eab190c293c55318c50ba61e183c50782149c0008cfd199e11ac34382e88803154c29a43fb833e2404294864082f70f0c1e0840112ce0fec3aa8ce107f205ea4b3c3c319c60ff462b8cec87f70fec1e283c707d2158c2b2853487d30f0c62b83e887f710041e18f1118320fec0bd8f288803259c1e183c119be3c0c77b8cdd0802173477d407f8782313c77c807f189e315c62d8c5d87fa3c5262dcc4f07863c1262bc3f7087b161c21e4c4f80fe0fdc2c3857f0bf231061e183c118823bdc2018efc98830fe42068f0898330f0c1e08f0307f23c42313c62726a91a8ea2a8d82891307240e587b483130a8c84c417b99ca339c2e68f1e80ff01fc0bd850b031105ee0bd8027003a005c01189c918823064244887702f601fc92586a313b5310660c8017004e008c00e817b1392122443b807f0a02492c4ed477b87020adc19d8cd883eb024c21c417b83ea30640bd881f09131e048118c3508ae321a0bdc17b0a86157a0fac17b0a86157c03f83c1103a207c80f848903ea143c28088d7138a0f0c3bd4c1982f6259e1e08ef88e27161c2c886d882f705ec03f45cd8aca158c823417b82f61734280850f0a16238c9b789da8b9b05ec27585430b9a1ee486245cd82f6150c389881f0b991c4e0bd85430786173440e850103ea406c4e2871321dd1dee8bd80df26151736275855c82f706240bd45bd866a4eca0bdc3c1078610dc2de85cd10ae1dec2f1843900fa05ec4718093115105ee19c896702364d540bd81810f12053427a887113b640c498286a70a324ec24b3c3c307820f1c25a84b10d4e146437886f70d9213d426f89da91070f041e1843710c7161c2bf85f48f2f115477f45bd878216f43cb483f88f6278445584f1012623a23cbc7970a8615741e183c108721f5e27784fb11ba024c45147b986fe1e04811879ba64e30d23cbc3c1091221dc351c3c5078e447c996933c8b7b207c244c781204616f203fc07f07820f1c2e6878d0d46122425746a3878631fc8bd465f88a611443034627a0ce321a0c4c3c1078e15140c4848989620ede353811b238d06261e083c71c3d01fe0c4807f0a1a4dbc46741f587820f1c3c0902326aa40c408d86a7096d062603f84bb09d626ac441854307860edc013801d002e008c4db855d103e1e048119355186a360c8188c87006602cc22780b7125218343e284890a2605ac35889670252443c8d787651a2a06440c480650e6101fe27589ab1106))))) (q (q (q (ReplayFast.packedGroup 6 0x63c00b80230a52036c06a87d70c921c7c3448d97002e008c06d83f703ea1d5427d88b511ae22ec6b788f08eab00041e08fed1fee3eec7fc85a11c81192606a87d7086e005c6c9818f0a52008c06d8d9703ea005c2bf81ed1d5e008c06d8e471f863fec12484fb1175035606a871f0a52005c21b857f03da3abc00b802301b6391c7e1824911190356294843701a916862d08cc28a53008c294838500020f0c87790b68a5310dc00b857f03da3abc00083c3004e007401190ef08de03bc83a8d1522561d5221bc3c3000211bc8778d9b0c92037c21b84eb1b26063c1cd85291b124bca294c4eb1b26063c294897b25e5366e1e1800108de037c21b84eb1b26063c46e92f29b2f10d408146498786000423780df21de10dc2758d93031e16342c3857f0b22317432480170046035c6c9818f20ea4ebca3b92f28faf00042c6857f0d221a3438f863e886f1f5c1e083c3087210dc8f38d93031e00042c685870afe16442378d9718ba4ebc32447d787820f0c21c8d93031e00041e2897b267a11bc06f87d725e5365e00083c5078611bc99e8d93031e009c00e8017004603bc68a8d8128d135461b28d509b2700042934cdd9d5e1d56a5b94aa88234194941417b8e46206a000ccdd031e0004208817b0eaa446a208ccdd1caa063a000ccdd031e15c4208871d02f6000428589be9b1b3d0c7a882091bf536167c582051f5503564458023002e0354457889f0b1a15fc446863f1adf02fc7224d2f870634ba66ecd8519ba190c38c887d0fe253fc6b74d859b0a25ec80988dc9b1325ec62b898e9b0b33746bdc643214934c619f918899bb190c6988d7b13560fa438c84eb10fa428c3c88cdd12f623742aa8393138a329c0da88d69af734c432183c30a7211dc38c90a310fa13ac3c887f1037e06f406f814d264a537c4d84d319af6190c1e183c507820f1c38c887d0f2206fc06f846d0aaa360485185391a6223726c0c4eb03ea22a26bdc4110c860f0c00e83c50046227c29c865b0e3221f43f880f508da1554a6f88a29af33df46534ca9870232a26bac3c109d612d26b8d21127f1328e1e083c70276328a6b7c8d70a7242926b5c1ef04cd250e71089431c4535a6a24871893f3114c2288e3493af275c4fc90090dbe3f924fcc6db0dd23fa24ebcfe720161b8c803494387fa38a203fc91700fe27e2389c71313f2250c30d89d69a83354c670c4a9259927a62fa8ce0907f061441f8cd491370a8482a483f8ce633aa234cef929723c5a208c5870b1a198441f83c3078a11a46a0855308da03bc6b484110a22141400089e926de23c2208c89b115616342bf8637113e104423c85e71ff935a62bf85870a1617ca6a8c00304cd3506234883f09d6190c6a04d4b812604026a0c18f12f6428a4e8c47d08ee27423a9c191020111a63a98553031e146441f84eb0c8611a429488dd214534be2e68289231114a62c6857f072648ec966863b09521c42234c5870b1a19843a985190aa6063c23485290df2008c62e8d2f072642dc11a8f1f0e5a0e5c17e91888ea71be42c3858d0cc20f0c1e2846d18c203bc3a990470a8e34bc0c74d3b8e4a480266eccdd0df225ea695c37b049a06b268fc37b1a3d220e001836506a6099a41fc6430b1a161c33088831a5615c40c783c3078a0f0438c887d0f221fc469d85390aba157c62e843901de20fc2aa846c9a770f0c1e083c7037a0534a658d31938a329c6ea88d69a5715c40c783e913761c6443e87f11a4e26aa441c571031e190c46e88831a5534be62e864311ba429262ecc5d115534ae2b8818f07d226ec4d5847b214934a61c283aa99c30f0c1e0843a98bb11ec44f49598a7a25624e4c9c91349310662083c307823be462e8f0499bb14dc46e819f208d32fe29e837121591e563ca847b2a0532f62548f28995b0a949bd4c8d828e12da636d0a9074131a6a37881e93eb02fc71c49c980fe23f24c7c539131d266690b881e92f714ec29c89d692b3156c83d930092733e1c7e981ff1f49244e091817c91bb14f429c8906915313ec27788dc8e1715fc2c88d6d0d8d1006001914a831f063c45442e9872218cc385418f85d21004489818f133231a47a049358722489a200c2e9122610040c7899906e2005c0138023003a27242a088e39c2e06aa174c9f512f631a44718c6d13320ca44ac82e9126a4a1431980170afe07c449c834303ae0a947a84c6d92b20ba462bc39518f527d64ac893501b126de2f186f6926b25646308935136e1f2a49ac95918c227d4174871f133231a47a083930a9e16342c3857f0b220e841b78935019e18cc9af8710936f406c92589b693eb0ba44ac871f133232344bd495992b227d403f8cbe93e30cac1b989f092b327d44ac899906e6009c00e801700460cac4e4853f13e3414483849598b0e16342c8857f12b224d40c78913289e22a24acc95912f616342bf8027003a005c011824103e2075c4e4863f18ae3ad24acc18f19590ba64ac858d0afe18dc17489ed8e4a3cda4acc017004e008c00e88a912b2244c4e489f10b1a15fc91d89390c76186c4edc2a71dbd26de2aa89da92b327c40c789990556063c4cc83710802009c00e801700460e8c3e68781035615044e4418f831e337465e8959203206944db85910afe161c2c689ed080217d415085e91d0526de2c8857f0b0e16344f68959004e) (ReplayFast.packedGroup 6 0x437d86fd039e16542cb830b117636c46db8dbb0d2a36cc0018eaf038a0ee42ff85c70e6620e44098c89042a44ac62948bb881e01c461c852d8a3e14b489384b6916b093463a48af8006353c6818d5b1ab2351c6af8d61038a00ec2ff84510772171c45a48a399fa17ec34394d086c322bc2e9851f0a5a228ca95836106b6311a45ac6951a6e2042457ccfd266217ea454c6890c6d228e8a19129095d227e2bc86d8912f0ca48ab4893891a13fc2574533809249721d7c001073208d415b9041207a068c98183af00525184299488b87de45ca443c37f017e4a72419c35d069e0bc2385c6f90e4d17160eb82548b23000406588328aff3a4c6f4816d1cd915ce0008c3f005203140a54529800216e46584527800217140ba4437802644921f4cbf917b631dc60f43c795f2186c59f43c39d8a0f0c6f882091d8d0f0e111820b1bc9016619382a5074900060008058803b05348b940018d92000400e83c3078e058c3eb43c586da53a20c7c33d23610006000805980b2486a000c6cf1b26063c00089b109ee22ec6c9818f0a72271200bc32527a1000600083c308de037c9ab8016878313bc63940178786000423780df078a4cf400b833529ee0a7c45180ef12a1016600083c3283d009e1b6926e802f009c00e801701260f0c1e08528802f000400b8527031d005e00b801d130e0fa428189950d9e016447e853d09d631ca02ccd6d003a15fc2c881b519a2328a013c017112d007602c8887003a009c27d88b4804f00742758027028e32e2013c01d0aae22a401384370ae5161e3e583a08ae715cc00e84eb078623141b683a10b0e1f2a2b9c8cb003b005c00e888711fa15cc3858017003a221c47e8573134a14ec2ae881f204641c44b183c1078e15346464573802e00742b9898f0ab915ce4438017003a23f42b98c60803b221c00e888b29e622bc63088930aaa228a449d4f3115e31dc44f88928ae7207480f85550ae5235e06c94a10e59232e00b84fb1195221e00b801d112e221c467c4fb117f0cdc455c53d0aba42a4861489f828e3242289c36d0a25161e80f901b037a273438b4573802e232c65389948a270ca41d040f586e642aa03fd2f3215609ec8514065881e0fe46f640599b26063a00ec01d002e364c0c78059130e233c27d833729e626fc4d585390aba20a43ea83a121860dbc480923b1251016600e8d9307d2144c00083c3078a4cea00ecd93003a063c02c806511ba00041e288f101be4cf46c092f280cb005c394907301ee23c202cc18f00b2007400083c5267a360434884351e51016600b80010b0e15fc2fa8f3b1e620164474899d066e3bd41a18d6d01b201fa02cc66d1dcd00766c9801d07860f04032889f1e063c446fb80f5006201643318f1f1b2a15cc10c8e3908a23af43f18f36913f00746c98065004e005c0c783550e59019600b83c307823ba47758de91dea00c402c872d0cc610ec77686891de211442b94027804e005c19b833112c5009e00b88cb0656231200ec01700020d0c07a801d0a4e0d540c7401d80020f1499e8017068603d41e083c30cc60c940008587004e00740b4852711e203bc0c781fd1ada03647818f111e3e3a6c03289c9123636549d9890c81eb161c2bf89e881ab0dfc0d7401781aa0e0c72480168047037c46b401781ea008c6c9818f0abe207480d8017115649b444f48ab81ea008c6c9818f193e035244fd01f07860f1445f92ef194e15544a84023804603546c9818f0a6e14f429c8d73120d005e44f8023002e03546c9818f0a6e14f46b98916913f005c6c9818f01ea035400083c30abe429440e901f203606fc0de871701be053436490f112ba09ec8b989e1098e3b5a07ac0d50046005c6c9818f00020f0c1e290ef08d611bc2aa80df1ae603d448b89e1037e14f480f8891903a537a07acd93031e11ec01183c3000211bc07780df129a40740df40239b26063c44f8539002e317406a801d0046224464f80f49123364c0c7889f0a72005c62e88ab01aa000487895091121274640e856090c70e5443149bb8676426a4bdc4fb12b124f637c8302925b3994a158fd0923f0e5c8354017802e53bc06a48f180020f0c23748d79d964d12446c0cf04c9005e4468d93031e25ec6c9818f002e235c43787f101ae221a46bc0172032223445790711125005e06a944f2032009c00b814b01aa34944788d7511ad23c61e083c71931235e6c9818f117700041e1941f25e522369f180d490c70cec8e547d78aaa13a23aac6cf18cd1c4e60c8ebc8403395c1008213042e07fc7cb42019b0a08047c7468ba81a4242324c0ef052116361c38e488a53143c21c443d856e0cec87f443789f6063a0f6c0df25e5035e27d855c81ab364c0c780d501ae07b421e87d683db274462740d781ae3c5c2c6857f0c76315c31f40d783da0354000860d086e14a462080d68a531c7c345443783da1f5c38941ed81aa10f206bc9291356186c4dd40d58afe005c21b80d503da3aba06ac3c3078214a406a84370002005c01186490eaa3fbc7ff8863127a24b43258457123e390c23780ef01ad218e1258fbc8eab192406a843700021d547e0824b0ce624f23aac64907860f04294843b01aa10dc0008665127a093c1258e3d225611ba324c5290b1a15fc06a863b086e3ff410b8fbe8a53035443141f58c3619f206ac4371b26)) (q (ReplayFast.packedGroup 6 0x92e00d90190b02164c37c86c70296092c35881cd28f211cc31c8d1688e71ac423986398c4625aa239c1cf1ab207fc69c424b8df2073468d8d5f049651e46e9414b839a40642c0859300361be43638ccb1a36357c0e781ff1a7d034e0e781cd01a6355468182051a41034e0e781cd08e6204c68940258aba41eca72401b804a342c00a8021003607440e9838706d2036c0ba40258b02164c341863901a6052c49c8381070a0ea44a086c7004a25f44a3860d0d26239c7468ced024634dc48a497d804a18346618d810c3225f434989478b1216042fc9141086a12d24a0c63901a624e41c28381004a16242c081cf0b2607340c886c7096a450485f493982961a0c0e881d306d20734666824b19a9052e80c80d30c7216040e7801503a2006c2c981d302960da40ba89f70d8e03dc146930f1996357469e82771955052e2c0859307521b1c665824e804b0054012818b0295093e0e781cd1271034e1d580d3049d248e38c86670abd093e1c0892312820e1447981cf03a6358482940d38c720eac1c283810d06073c0e88593039a080404f93bb1b261a1c14780d312fe257c0eb8299065e3d42069c0d3128e0a644e040d3839a073c10085890b0217e400a80211b0a024c06986b1049d36160eb81cd065e36146b78f669b2707340e782011b1316242c085f49b0307344bf8d811231361600a8025029607346c081cf03a6330c8188d6190ca406c96b8716849f3584127824d1eb1358671d824b1c7d18e634186391ac20e046c28d889b03048c6c04d898b02073c2c981cd0d8e31e26c2c1cf039a332c701824b1c0208247a74d819cd6092c7344d61876218e60e881d30c720da40e681cf188518e61d481cd039e259a106c58f0b02073c0e682010c72083263ccc791ac23e441018e188d07061482c83810d0522ee70982031f151a0e2c48581039e07440e690bf0bea360449188bb1d6a3a9c3418299051e251a45dc923039a073c85f801503a2009445d81ff04920a647648e2d128e1a0c4a848bb839a073c85f858f1dbe22ec7734d81839a073c85f85890b0207442c986c70bea35d43588ccb03ae3ad4753868305320a3c4af4d75839e07347668ee303fe3ae26b7c6b1123127de00a801b0042067c0698174805b07440e98383292e00b41b4497d92fa1ac44fb4d61842a07fc7074d5b870600540e881cd00424d1a6a8c01b004a05a26a7c1d71f09351e2c78581071e351631b94969a6f246430c88f29a6b1ed49704d2586ee4ffa68ac24b1c5d0e761b783370739342e0cf86f907264162683c589039e164c36c831e9a031b7c77a4ced92fe18644be4ccb92461ac44a04cc391861ac44764cb98f9a42624e0ccb91985234e46989c11996262a66fcc7711ed239e473861911d933466678eb504923b7a667c24f049a3a9a030c1cf1d7e073475381cf217e005400d82031bce44cc17d8099012a433c85a8e911db60fdc0c58ed71daa01842608e6b0b5205c2661c1cf039a3aa476081ff1da532e60e781cd28be3afa658c399046a0a4c0cf838f06d20af415f8529019203440144ca38d8646a264cd50b145a28cc30b8a34990b32140de4c95856e0cf417a4c918536413a646c5391913188c6244c7d8aa2512a63ad32508de0534321934e98c30db4a714c5d85360e7a629c4f102a64f32627c81d01ad3136278855c98970cdc3c3d24b0f0e430a624c37324be0e8a623c3e7299514a611a8528988b08d48438529851a415c2948264988308d406480f12569238e1b888e2987f0e6c9904c3da03e06f2451c48d223d1c2e0018cd71aa2333c38588a298730cdc1b9915684c31e048119355208a1c0a048c25d04c20da2045c091011600a260cc847223d00060528045000127a6361937d25c927862eb907d0c060ed24e6c6030bb2109a3d9c10b0f661dc40ac49c986e6271615583a28f1721dc43e87810f221e2a4dfc86510de407c3a5878ba73606fa136c55104d9156e3c5855a8003000481349b18002527a4d5c001210108e60008238934b0004a42499d800251624cac00122e11976000865c931f000491b4987800236d2173c00105cd258e000913692bb000468049518002312a318c0010c6119660008658929b0004844492980024bda48dc00125e9245e000908a921b0004935490780023662172c00105c9240600090e291fb00048694595800242c21dac0010769109e000859480530004014403180620ffc21341ef808207ba478c71d1a824932474c53b241d0d6e1ad800319ae085c66747e98fd20c7246ed0311197419438b48c587361c9a1b0c361118a2d6430b8b5e918b188c30c8bdc86c32f7c5b0861b17d50d6e1b0835b118a000c6a28d0304323112462c003118a31241098c3c918b000c10a821f1a0d0d6e1ad8cec8e171bf437c85ad0c6d0d6e67e836106b60d4c1d5870b0df21ca4998918b233d22ee2d686388a5b000c2968d0318fa093c6ac48b580d645b231cc6890c710d861b08cd6915f150c9d948a3842e33b241cc28f26520a32409c21703fe34d2296c0030a5a22d468b452d8496092464a436186c233b410b8003199d0d860008cfd00061bf41b286fb06a60d840e785d5061616542fd8c552252165c2d8868704ce228c457852d19be33c40018ccf04962dbc10a845108ae314c8958c888a5b01c4409852d0006342c10a8c4c9027) (q (ReplayFast.packedGroup 6 0x1004793805f1d7601d41d9842e80eb01d4797442f8dce3cf2200c42f1be902667ba8f3880bf00bc10b8f2e806f00bc7978037042e3aea01bc5bf009e00bc7978cf7085e37d404c806b006e100478785db00be3ce43ef83f722d632cc3f38e3722de1f8c3288f34813300bc04c8f2e885f00bc0bcc2231e5d02661058ece80eb1bb4793402f9dca00bc78787ed1bea170c10a8eba805f0264729805f1dca16c473a883d0b9e17e41ee8cf707ee10cc2178df51e4e00bc10481791d9e02143a790c107c2101c03a830912c63bcc1098eba907b343c04cc09900ce01c46fa87d99d9e082477246258aea3bca04cc0991dc9170e02791c88133026475d8d491bea33dc4b182091d9d02662e18ecf0fb23b9431282151bea010c04c46259dca10cc31247d981de5322312c2151be9170e0ff8ee48b3b0fe478e447f86123a621e6c4510cd6170c206859d079a17fc3ec87dd218220f43ff83df0c4a11fc29d83c08ddb1bb47794cd3872652d265ac10502de0562651c1a1121a4c0a363c6c7074131161cc8235051a07e437c8391188a24340d093da988b0e4437c8399046a4c0c84e8c4498db0cac13a4c19a70e4baa4f4c29b25b126ee66492449363093c6a34091800602424c7c503194525de2a589e8912f0db444b48878a82221a458c29d1161258e00191d292bf000c8af401b8a8a006a136c4ff04d9256e1ca89ba9127151444948b5886a22d21b2c35706c9255600191a483df16cc0f7491d86ea4e72161c37b05850bf61cc82fc91f715544c748f583e63dea469c38b136108e64c382388e030dd438042df80060b7a458c37d23dd079e2d681e685c7000c171436586ca258a456c48d0a02311a447c4f707891b1e9e887ca8b274874178d3f3103909d6636855c849f30641c889768387247441c81c30706525c67a8383292e07440e68265049e033c44783950b1e1604469863684e313ec474424f83a207341c182650166525c306824f12be181c47a424f870632d4a4b839511a5070e41c891d03a20734138949704d2405c1c8838f0166070c12789a104ea23ea127c1c301660a7c12742cf86564eca127c24f12be09d62a193cb186909c641c891d0b2609c41a5827503a2073413280b30c1a18cc167829f111d0b3e0e881cd111a093c303829f12bd09c6306818503a2074c0e682cf04e2223412788b1053e257c4aa8607016609941c48cab038509c630681d303a206141678275111e234c456838f04e10b3e37c941c84eb0a7c155895a84e318cc12783710c1a073c0e68c8700ae219443783250e960bc49aa81c3058a0b3c3df827104ea3d3c3428f488b27183448e8593016633d436348d38c1a061482c81cf19a633f413c868511a533d63198c188d8f268430388fb019e22522c9c91d03a20734132891d072226841c489610b02164c36386b11ae933b66a484b499bf0e6493b488d871e223248ec015124a0a7c41c891c8d071a0c1d04839839e07441cc883899b71f2c665d01f2036330e0df827b0e3132d62c785811a8924be011892e98f315049d94c6b98d63e4c1028fca98d707fc10b8fa2983307340e78d89217d27960e781cd1b1a07fc10a8e04805b00b400a49bf9da23af40ff8ee692ff0a8c816926c92ef18cca4b49718722336a497ce4b1ca209e4726491986e23e6248ac3e71831243e28280dc92130cd4688452d8bce14b2479c3710a8206aa440d2430e31162e19a882a8387070c4b040d3a92e3154069424d8d6a1ab42bb41c3849e22c44bb897f11e614f448488b112ee093c4bf853d11020dc40e18c85049a4ecc7cc90ab29ee041427d805b0b15242636f86eb18e523ce44081c3238e4fb4432886f203e1fc449c81bf037a016c08289be9163462c45848ed8d4e23b22b4c5070ad109362a18371039a0e844a3805727661f3412691cd1995234e0e881d319e633d41b443b78a1a441a178c38903a6073417983b705e122c612785930b121b640e781d311620c94195831f063605346a8834b11a625c4890924a91a7074c0e69190916322c43c389e491630dc41cd81d3039a150c3c3894711c61a9c358811b12e20bdc17c833d071224bc68882a511a5093e48c8373049e22c419b88f312124abc92548f391e6246412788b111ef0cdc1b9855109fe12341d08d330f9523ce48c824f1162084448748898d92447a341c7cb203e406c4a0424f923216040e781d10b260734341890902c632d436388f7065635bc655890f198631ac152829f0556093c63c88f311ea222448a8399051a0a3c07b868504d1330e29b9232996b073c0e981cd067a4d341a59190995714ec4f846838d060cf466f49f7a0f2537a341c4bb1a0e053448c83730d0623dc1958c848d0712ec48c83731a0e05340e981cd02820bc41a5838911e606f480f87cb074653d414d89150d0623d24beccd11c6a333c68a8e2a92d7512c3e54947a6ce0e82473c37111cd25060df93950e31239e29e83a127661f2c059901f11ce06fa49cc4fb125b14ec2ae48ed82364092473c0df01f9217e13f827b1f19204e29d90368d07073c0e892568c73153c65a452d8742217c37a447386fa543200ac3950029092e29d94e68297075c14c8f5c8043190c496827b04f2398200dc50b22cd005600a802100361be40a5835b049611cc29680db257e23b49b792ed13c911ce00d86f928f1) (ReplayFast.packedGroup 6 0x415c02380288cb319647f983ff1fe9196620a84091fd519462a681c3096d18c61518cbe8c4b0ef41df87c4848b072412287388993145436784c88bb70db40918e17034d170e1bf835e8b7f0e4c2a790f88b5319fc42487188b4701cc3b743cf8a8e1c42172c2e5079d168609584528b3b0dcca79853b07421b94375920b0e2d16568b181ac8b230e4c684458fa5d206fa2c4cd870ab9160615b94728ae71f4c3f887cb203614ec4918098802b00546224511802a328a000c0150001022e00a808a89cf00544e644b9802a278223fc01519610ebe00a83ae88a700542c8443f802a15ca218c01511a508e600a8238885f00544d2442d802a2672214c0151329109e00a865c87a70054a8c43b5802a23ea127c015130d083600a895c8407005431841d3802a19620e8c0151299073e00a8928839b005448d41c3802a245a069c0151219018600a859480bf00541da402d802a109a014c029002b10fc21680150b1231540e685810bf20fdc6c486871d4e080c76c8edf1dc210cc2df8ed4802b00540698428802b073c0e68201085a16242c085f50d0e00541cc938e802b073c0e68201085a16242c085f50d1200b40e8801500be0cd41978339118601844644015838610c4120801480bf017c0e781cd040216242c085f908660fdc21685f50d0e1a247a88fad1f523ebc2df8fa680c3405c00a402d80c200b421789c0805b073c0e68061040210b42c78581005a074c00a9497049e22a20e9c47f005a073403081d3232100b622981cf039a0184100842d0b1216041a58353005a12e41c4838d124a17e404983d3041912e61a58353005a11fe4b08453039e073403082010b1216042fc8093065e017a229c453112a073c0e68061040210b400a838313621a24a4b445388a6356c44a4453802a2252218c42f0862252a21fc1cf039a42fa218c29903850186069842900c1034e2168589002a0e0c069842d074e00b2030c0610407073c0e68ea71d7e080c6f3406180c216242c081cf039a024c2fc90be885f0a940e1442d885a005412081c31dcd10b6773842983860a9414c88391295101e27b94f288031cbc7e7421d87064a82102cf81040a3e841018e26840b08741028e0c87c3075c16e43d39342188c4c543cf93f238c21e6c0bf2336360a17dc61700ad0b9623489f90f2d097e0828033005d09266358ebc84430cbc889421f86fa4a0c311922084271b3c0024179a416492a0bbc14d26e505c628880dc813314ec6244075a03e406c0de92610e2d018e24684ff09c5017e0e781cd1b1a279445d40559ace3162027cee71bee0824768403b8d22180c34940378d9e492c27a87b6805f016c0508836800b0014797802f1e0200dc2068f1c806f00ec01b8df48077001479782231dc900de0028f2f00aa00ec79a80371d9e00147978cf719f201048f28ee5102e097411083031de500ee0028f2f005e3c0477282230416085c1108df51d9e3aec779803b1c6e2d2c2d080991ca500ee1d98f3d007600147978cf719f2097c1448f3900be3c3c215804e80bf3c740028f2f005e0f34780403b9dca00ec6fa800502f100ee0028f2f0076015675d82171dc900ee01b8ecf00d60014797802f00823b94110842f1de60ecc21f84b480730af49624037800a3cbc1058ee4800b00147678431007200dc6fa802f1e0216cc02091ad1e1e00ec793843500aa39d402f81910766026c2fc8f3d00ce173c2738e531d5a3ce202fc0371bea00ec79391b7000a0c7a02ac0371bea00ec79391b7000a474418f403b80aa39d48e8803a80ab3c7401b8df5235a3c3c01c80051d9e00bc78090d90fca1f6c1f083ce80773bcc8ec8074807300bc78080391e4e102c78e4039800a3b3c218802f1e0216cc214859d1e1d00de00287d8806b01e44af4005800a37d478e821f000a37d41848e9900aa00bc780840f006a00ec73a8039010a1d443ed84e71e7a00dc71b90d707a63aea01bc02f10c23c0201ac0051bea00ec73a817702da11fc7794005805e3c0401d8e75007233dc4aa8ebb006e00147728e531c6e3c740178f0108a609242d180ff0eb6084c3ee8ef3006a0bec2058f26800b00dc71b8cf712aa3aec0358d2d1eea3b9479c8f1d049200bc780866f000a3c3c8cf842d278a45a201bc02f1e0233dc4aa8ebb0b5201ac6968399007639d401e80371eea0a1407b8951219e46ec04a8f0f07ee10d40ad8f271d32018c02f40379ca600f40358d2d073200ec78e803702e23c3c21691b305c905c674c805b005e3c0467b89551d7616a4035803b1cea0f741fc805f1e4e10d42ba840080bf101c0b8403799ee255475d8309006d00ee01d84bb00be37d445a919f1e4e044420343e188a2114c79a87e31c6d00ee0178f010972474475d85a900760c2474c805f1bea10fc1fb842d1e1e018c88b83e080bf12e48e8805f1d7516fe2288d7f0cce39e210fc21f1de512e677984011bea087e10f8ee4880333dc4aa8ebb006f3bcc1098ee4805f10046fa80371e5e00bc8a98ece805f3b9401780371e5e10046fa843309723a640ff8ebb23a223d477944319dca07fc75d4401805e00dc79784a700be3aec8e88f271de612b403ac6eb1e79017e10a8ee4806f00bc2568f3d006e013e3738f26806f129c017cee5005e3cbc02f8ebb009e100401b8e5300ce01d4218842f8442189203ac02f1e5e)))) (q (q (ReplayFast.packedGroup 6 0x15044e547f58bd2075c11343d388ba0f4a15dc49305750ee636e870282fb0ee420e87f502fa27623fac41d07721fd44f98911101626520bec41d077224443fa89f30726153c37c819f02fa13ac97f90f3036a238427e89b521f615541f38449247a059c01447f5883a0ee44888d6d12f21fd492388b3877e0ef440147e7871e033c0dc43b9877222cc0be84eb09ee13bc47f890b0fce12340b194ca91670ee40be84fb116514962928daa917317d43f9c5af0b5a334a312c3f129950ee61dc817d0c4a13ec47789d50a724afc4d183bf077a35b4847898122320cac96983a08c4b404c0be83b9117205f427b84fb119a123427588d50a72189443b87f291730eec27d84ef2026236a1ddc4ef13cd0ee60be83b909de0eea453c3bf077a480c4aa43bb89f6236c1dd89c287730ee429d83bf077a06d488e836b0d4e4994381489d8272469c959845302c222560438194877305f427d83b8911321dc442c7170e321b2432188948fe7222438b43b991aa221429d83bf077a200c4329283113905f61dc87f302f92276a2788b88fe714ec48247c98a9a12344c2445b933215721ddc53b211e4b7405988f5126105f61dc845b02fa229c4e1417d87721f240be83bb0fe520363538c5e8777229c2a78385113a213c83992ff21e603141dd80288fe7275445383b882fb0ee40be88a713a905f63f983b90f92203449b811b0a9e1be40cf88a711aa12344bb896d0652144c3e587cf20361db438b817d0d9205342aa90fb09d211241f881c2931b067c87d92eb0892070a49bc3b9131a229e29c8904901b4b343e447f3901a0ee43e4845b0fe604ec1df83bd259a268c427851d0a6e27543e28877103e1c642ac864308ee4cf44de480d87361f2422d87f302764b3420e8503266d1fce80989e687731f2422d83b88e1f02cc0db43b9883a27641dc87f30e1e238419b8331101a265a387c3b9083a4afc4bb870f132d1fce20e89f3083a27641dc87f3257e2384198880da03225e23f9c41d132e1fcc3e588650fea189443b87dd0e2d1fce1df83bd0fea200a1dcc41d1342265c1dc89f30fe6272a1dcc54d083a26844cb819f0df20e4c4bb897906da0ee464283a1272605343e58643203e406c0df871721f6037c364844711161cb421643b9883a26844cb89370f9e1db43e5901f037e037c45383b9259a12a440648a7883a262c88e811b11c2060403e841d0202229a49bc41d0742501c1b78979294224da4d0c41d13424afc47049a1a1d610741df83bd0a9a051c4bc89a510061de44d084a7114e35cc49b8d4303ae3ac24d0c11b03020ee477d841d0a02020c4da43bb82ce0ee41dd85551341269620e854d033e0ee41dd87f513e61be42aa90fb0892070c0b389a187e248f42538ef6933b140c7944995a02623824c5c6390a9e4df46694977828e25dc31c49858a0212ca494d283053641323e4c41d12221f2420e89051221116e40a845b083a1f24488490d883a229a387c32b12f1116e387841d2026423c96e845b0fea275429c89f28feb107429d853f1395116e059841d07720efc1de890513e6272c49b862310061fd422d415f82b6057c22948f587720ef447a470f8e1e107447088150a722352482c3bf077a3aaa407c53b13ee41c2406c4ad1df51f2629c8904883f4144941441da31639541dc841d101a203c4d792bf1ada236c4948973066224344f386b107720eec04185ed083e1f2437b490d9c121c846ab8d4122a23fc2407c41d101a395495f890d26de2332406c80d2316395447f890d121510768c5841d13260efc1dd8e55130a13cc40749638aa615aa406c9630776203427984c91029203672a880d1351261e2f386ee92c720344b148c3a63e218a406d18b0a8220344c3854501ba143446d90191185261e1df83bd0f8a21dc925480da316107472a8985132613cc40a44cf877e0ef440684ce902b0efc1dd83bd0d9e20524b0c71710bb1b244ae47c98f9221722b5c5470e4215aa20ec961083a24344b1d18b138514ce88e8d910a664b724b0ce55083a26a24afd0230f024d54476903092bb154403149558f262536261871692970d6c29a48fb8a8623ea20ec41d0ae12436279890c925313cc27e88da924b219494147db8f9622ea20ec4eb0a1a13fc3ed870f066e1fcc20e89e68fe70efc1de853f25a6212220ec70f083a49f44ef441d9caa15c427584ff124a0ee41dd870f135e11e419b85e7083a1fcc3ea86e6924b13ac28684ff0fb7243446d470f8fb61c3c65349238a7e312248dc505121e15bc2a38726922f0f6497d490d877e0eec407c6cf101e492a47dc37311c623b44a348f5a506188c43688d38ff2116a464c72327f1133e1df83bb0d9e133a461c3bf077a150440187930efe054c6c5897291770cdc8614793877e0ef428b8793037922d63f180df115306fc90d87910d9221f49c3889587ce456c99e4861828e4092405c3bb09ea1324405484986e60e82405c3bf077a13d43e2880b0fb520f630b8c489073407c3c887cb10fa1b961d086e50e2d20de0498194902f024c07d47ed812606623f3c3e712151f9630b8c868fc70f9c63a47dd86e653c2264c4c920ee21e492547db877e0eec0a984ca8fb30e0486a47978d4e539a3a8c4fb29751ce697286c321991bb615b91e105f11b9e15583a48cff08bc1b78d348cbb08d41a682bd04ce) (q (ReplayFast.packedGroup 6 0x29d4488839711fe53ec5394883872618cc4b88cd3276a415a356c6ad145e220c3568a2f059e0e4c453882c8d5b1be4167819f208116f612f8a770b7a28bc35688c3854e29d2356ca2f0d5a0b3c4168a4d11ea145e539853b0a2d01560f491f300a91ab6356888394ea0aa43728a588d5b20b44618a730a7623522deca7704be16f452683790d5a29d44418235072e503443289319b9229aa356ca7704be16f45268379059e1ab4441ca59107708d41cc940d0f964f7a356c83b11ea29ca2dec2cf071e067c3728a5908fe0aac53a447f846a0e64820932b212e220c0fd8202859f11fc52c82cf054a28ba167c5bd149a1ab453b847f14b228741c8893114ea493c319905714e602cc29e82ce926311fc488c2ab14b116f650e847f14b216f45178a6b11df34446c1832527a21dfa466c01113e916f63568a77071a11fc52c8a1d055629d4927863320ae29cc059853d0b791ab650e847f14b2233451782350d5a293474787190c8623bc439903b0696430c486d40d0f9523be3c681bf01be0e6414948cd88fe20b61528a588d5b0dc41c4887310ee1e343e68717037a0e84364814d064a46c223fca1d08fe29dc90f87210e3e29cc53a88cd054e28ba23fc8a1279e28bc3728a4d05da107680f81bd083a06fa176c5430efe21946958c8684bf0bb412f88ef14b21ab453b8a4d06da0e8c3e5901b0e32190c80f81bf01be06f40a687170fa21e7c3e687bb0f4e0e4c2a786f90d920cac82d81f303f2204c23f8a2e9027075c11386db256e4e5c69146b58d02298a356ca4d14b20db41d187cd204650845354573800e0db41d187cb20361c6438b85c7102602642b986ad0d6a20b2477c25f05da23bc20d871f14ea243439088ff14e524365268a2f070a242e0eb8905a88a3a9a47fc397046a5034535881d1a4d23be12f8385033e0bb45268a7711de29cc47a8a7511fe363c51748ff872e08d4995918919ae0c0a47ac723083523be1768a7704be14ec5268517a0e2408c95f8517141120ee29d8397046a1d86a06924684bf001c1768a4d04de228450e837704be29641d187cb0f9a407c3c081bd037e29ac2a088f32932047c093802e849b001c1bb83a30f9a1e042a19037189230d49aa85ff01424f74126425f84be29cc50e82ed0ec229dc390883b145e0e1c5268889a85e50d241dc721247d097e1768a4d143a0ddc13788a10a7a20ec52c83a30f961f3480f8781037a06fc12f949890770bb4526883b14ee28749d78a75119a222451748cd8a7a327c23d8a6a9077287429e837704de228441d8a591232426440987cd05a21e04a7b93b304be321241dca1d0ec34f3c46642ed8ec2067c1c5883b14e615249688a0911de29dc37c8399056e410489d8369145e08b411d82ed14b232ec19b836f0f961f34a7b9393190a406c3d380df0c86053438b86c920b607ec0fc842f039a10a430682f903aa4eb2176c72105d923be4778a5921321f2c3e6901f2036408c1cc81bd0e3205343218f45026a29ac9418a2f046a33fc4a848ef828e47f241dc83b0ec123862ab9308907720ec53b873987160adc7a281470e71229e38f88a6907720ec53a86e514b2236e2b990989077001c29d826f1142198c46a8a59189240dc84c859f0f96406c38b87190d2a20ea46ac39720ba234e4178800919b1f1c51748c387021c8c453c33b1cb122263f68a6a90034f341de8c728fdb31a469347618ec228723e3c6a314d51d86003826f11421b9452c837107461f2c3e6901f0f0206f40df876114d623cc05d8105005d097e003825f201d1d86a4c854114d51b9619d93a28a2f29349fb8a1d10ee1e343e6881f037e501c49c80df14b229cc1c283950e32190c1d8872314ea49b46c78a3f21e228ba20ec0070d62016c9fb9053238e21bc08281270e96056461a91ab0ee10efe3c688770e2e06f41dec6c9029a218a1ddd197229905f63bf881d10ca30d4993855e801712e427384de8013143c3f6400782fa107429e800b0012001c1df83bd25fa145c75588770f1a1b94444816b07761c6445381bf037a1c5c0a686c9100205641ca833f26220c743b98973055e1d841bb87c704fa0392400c3bf077a10740be92fd10ee1c5c364878d037a053438c853d037e037c3218eab0a4b13ac29243bb883a05f429e83bf077a4bf475584eb100221bc3c688770e3206fc0de87170c86037c0a686c90a4a0eec36e90309113230c0be841d0a7a0efc1de8eab09ee233497e881f29be222446d48c3883a05f429e83bf077a13ec755488989d62222372c6e5083a05f429e83bf077a4bf475584eb0f1a21dc38c88a7037e06f438b86431326037c0a688b38d921492372c41d02fa14f41df83bd25fa3aac3e6887706e21b92405c38124611e4e1c3842c8a2f05f420e853d077e0ef428b44cf91a61e1220ec41d099e265c0be879311c222ec3e5880b1165205624694288f2710742678997066a05f41b88c85218605343e5901b0e2e492c36493c313b1133e20e817d101605f41de83bf083a1e4c47084cf100221f445988650a060cfc43a814112f2414c4f9838721c2377c4ab871f24da27ba267c90d118610744ec879311c2205426784eb09e605344da8093067e066a461c41d02fa150c4f983870f263924470479382fa1074405817d083a0efc1de88b310021e4c3bf887d029a362c46189789017) (ReplayFast.packedGroup 6 0x14044f78d91027644742dd81b9019205740cc91090d424a5c96280d0833333fc1c7854d027606e4064815d0a02469c4ef808b07da4a5c03d830b033127be28085570e5242f47948d6d09f6280450189f1141d277e1c78139234e277a12dc25b00e60e3c10647c9a5f644243e447d7a4ba447212dc9ef09d6037c85e848d18e6096c36487d693df0e3c4f3806f0419279e24694ca84b7053412d49e5856e0c8a4d5ca55280e2922315c6d70daa18aa4a1c2b70dae26aa32cc6591285124e24986a493c31194274447588ea532a0aec16102b9277e0dc80d1819203424ecc63320ad27562aa94cb2246137a4e6c55f1397205440e49c38a022212175cd5319a618cc39642e998f618cc38f82e906ae099c04f82eb276d05760ae802889a71c7c9504113a3d6207200fc01f0226134a4e0d2cf1866334a4ded05b03f60b9a4dbd01f06da0ca481549b5a70611c22cac3710b2926c64678b3081a3034401449af83b607744bc49a982b21dd63ba800c934b4b3439684fb197a354a4d1c53d0a722cc24d0d2e5178d18b631a862d005926661b9903b0741265e2fd90be932b14e4611499386ee06b24c2c141071232524c0d09316cd04de1c7813692f31cf440849738a76157c83c9282900b08cc402496d8df64272122c1190051001e0038244805f001c017478b800e1e2a4abc00727351aae00386aa92ab001c9ee400d800e00323a0c0070e811cc60038730900b001c4024811800e20424a8c007228915de0038576900f001c4034733800e1cca39ec0070e791cd60038734926f179c37a4469872e0e0c11a82ff23110b9617284689263424c5cf492d8a86362a488d50d17ed23fe08d92b6901b4d54818811b101923d61bc950c91ab2f8c9808b3a91a714f459e48cda1262072461c7250761229e8388b128a53415c1328529057e0242450c33b105f4f4440e482da59a0004839465d84061972400c54f19c51f1e05986388ea30a8c80a926c8dd71a9c4db46b5866e1d42356c33704e9188633490a48b7b157c1ddc8290faa501a1a2c381056e0ceca4e42cf88f618c212fc05b01c21e0481183ba83bf1f2c40e88650742062649686eb27d9006e12f8a3f059e077c53a926d10fa21fc3f887d5031229dc00d8a6b1a4e29cc1a28a5907460db452692d1197628221a2c7211dcd006e12f8a3f03be29d4936887f0faa0b3c50e801b280a296200dc18914ee097c51f81df14ea49b443e87f110f61d241678a6b1a4e29cc6ab87210036183435a418984be28fc0ef8a7524da21dc8118189149a0de4498418983be29d412f8a3f0c964d3c9368877204621fc3ea818914b2053443d87ad059e29ac6e48345050207cc62d43bb800e0dfc2a19355035a372408280332379077e0ef82cf0b7a29dc927863314e6188452c83bb19a629ac29c86ad149a0db419590ab29ee4e4c27b80df0c86298c35f86b926a608e2356c5bd14ee52840ef43bb800e188452c81df0b7a29dc9278a73059e097c51f88a1143a123c1b8891921560e8c3e587cd203e1e040de81bf035a041407180e100660eea310c1df0b7a4f8c53b45bd800e0b3c12f8a3f114216f452c909919d20dcc3e587cd203e406c0de81bf0e2e1c642e3827d0c9a1ed4085869d14d614fca1393230b3e15dc83887a28b7b16f450e922314d629cc29f92bf105e1574400881f242e29322dec25f147e188480f901b037e1c6413e85bc8c43077c1c1877f103a219461a9355114e40c464380b302362934353860d0676475c13545bd86fe0e5428b8a4d20a64fdc4328a090f7e0cfca19451786761ab20efc2cf04be28fc517822f0a2e29641b7937b0f961efc3e687a7203e06f408581bf01c6038480d87190e2e171c34e864d0f8e29dc0ef85bd0a9e1f443cf827f07260cac3dd881283bf001c45082b50f421cf440381df04a6188453547c7a6f61f34811882c8b7b28746488a6a8a2f097c51f8a2f045e0b3c28b8a7524da192c43b887b269e0a0c3d6814d01be0a040f98a3f145e0e5462d8a4d28460abc19184ab2689145e517851714ee16f412f8a3f244629cc3e38a4d06ea1c7c942860d045e0b3c46187a503ae094a461c51714ee0e1c38f85bd1aa6097c51f922314e61f1c1ca8a2f149a0dd49428629033e1be411787bf055e47ac1b4833f1afa3dcc417863903ae12a47bf47c794d614e42a7903311a516f628b8a7714d61c7c51788cd1439145e517825f147e0df428b8a750c3249b49c688770166408c6438417143a382453945178b7a293451787c7143a488c28b45bd867628bc3e38a1d244629cc29d82b7072a47ac40e85bc8d5b0e0415b8cd9077d0b3e12f8a3f059e0a6451742cf859e293412f8a3f19961f2c356940714b11ab612f8a3f118629dc9f186ac91870b3c526825f147e332c432881d06f2229c4988a74914f414c50e9223257e29ac539853f105e1572167c25f147e332c1678a2f053a0a6c53a8a59114e4d6c53b48a790ca20b69418a6a859f097c51f82cf29421ab61508a74859f097c51f8a77059e29d4151901914b10b3e12f8a3f059e2874535853f0d5a0a7c52c46ad84be28fc665881d244629cc2dec55d257e20ba167c38904be28fc66588650efe30d49aa8c87206202cc08d860d0d4e09ac1ae82f5053e0cec52c425f84be16f41678a2f11860b3c51793af10590b3e35682cf1106))) (q (ReplayFast.packedGroup 6 0x1a5430e4949974a252436592c9171a18746508b008c3b30d464380bb016e184c30e897882e71be435a8b9d0a72157c40e901f037a053463386c9214a190c3a680df02e62c040cf854f22e6222c1f89425197a0184224898b8386262a0b9caa70a72157c40f878110461fbc4108747103a407c0de81731b0625ec5a394a1171905ce0a7814d0a72319c36490a50c861d3406f917307ba0f9c5cd84f9174625242ab872d0bce10840b6817301021bdc01786a70352354c580477786e2403c0b783a08d6b1ddc69f86b509f6332c4e846eb8c660bac375868c9a8b20a43ea881d199632ea69fc7771a7e14f429c945d163a13ec2b0881d203e406c0df871914ae350606f864313e934fe2af8d3d903a332c76c4d398cae10b4030868519a527d60cf854f197a1be4237898d07de27d21dac24f0769326e0cf854f193534d601c84528eef1ddc69a853d0a7227e45448977157234aca034d3799963f0a69ac7770abe34b641487d5250d1dde25d8ac50a724294633855f0e9a190c40e881f01be038c80f8dab037a110c3e2869b021a05643bb848a9a571f2c3e9901f0fe206f42b0814d09ee22b4567476b820a00ba04cc617013100363b5800c944b28944b98a3c9a4309ec8524d1b958a2b344b98a969a2f0dbc6844d15953232445674d138a9e1cb464dd2851aa616d464d4d0fa9422382685c29b1919342627d83372831341e5408ab30fca2ac2681ca931b062a0213bc2771f353406a708b2498bb0dbc62e492986e624a2652c7d5194933e607f810301da026a67bc0d301fd33d6321898c993732f431d4c6b94de192c51e4c47885218e200fc447003d07c60f8804b008e18e2273c3930a9e4bfc87490a708e90c1e88184e681e3067ca12409580de0254078923e81e708d407940f180de0c1c04a883301e10c1e037809501621be44198555060d20ce0c28c9b2605025603794ef00de20cc04a8ca8815b4bb4a3d40959066123404a855506aa027428083e7223e317c05686850cae194c8428c469067025403793e3217a4bb404a806f28f64f8c1ca848d0706157440f90232146190c97988330756259c0114833948a4b2451b43118c864ab2186c041007e20cc9974095812a01bc281830d19620c42186c383072a0c32188c5fb0f2a1d0a186c16318e20c4499a84e4812b123404a806f070627dc28088ad223e0c347b849678aaa31c4185830909d102560378557012a31c42aa839518d60f423a1cf151d86082c76c40958aae1c94246854b012a1d0c4568501061a447a04ac48d0aaa33d4280911f12ce317c04a4967a4a6259c2e891e299eb17ec04e92528e8717ec04e83c2812b1d0c04a4ce18a72081a66bc64b214532f637e938a996749b453e460987ce3d7c1f38555255a29dc42386088447088c1048fa28e0f1a44347846f0b5a0f9c1f785f88cbb05743834469872a25b215fc3831ae103ce0fc82bf0a4e0da2078c65b01e603c48784307a31208d41c1830708d20bf4181913908ce247a079c397046a0e0c32d90f1123e14c40798369057f0afc0fd865c9963058c45642e383a20672132c2e304c911d637c8cb08623155427284e108ea0c442ef852f26b932c62a590fa98c712346314ca386ba04644804c958ba2456a63ac5011e2530ce1f38f5f186531ae1848c69861644e2068d0f301a112b642d84ad0e21317e034806d2479138e2aa94cb09c60fbc36a823898b32c348388afe988f1b540164c45a0461e0461a92389867155453b846f108e2d2e27486d70c1129de1f3917a8073059401c4a758aaa11bc236915b088e4a42539d3d704d521a62bc886894c7440c8ca4a59a1ea29347fe866d2001293633486731ffd27e629d853915bd263e01090a48c131824330494384d616e413245318a624cf41ad48a38a7614e45db47078a12311a16cc2d90e0d01be03788a314ae4bb452a84771e3d081e23d95088333152c4c7406f80de081c45184eb0332123c06c855d10521f5419a83a1109227e2451c55700de528c1038f790a0227da103c06f040e0c560a09314840f01bc2ab90f7040e2934794947b114633ec2468c470dae1b5418a894304064212451ca4d1e52228ca3d4a4d80de533c103c48d0aae1cb410389f680ef123426f8077213d28be27b8b2e935714ec29e8b2480df4bb40cc806f091e291c50b8a6b1a1a1574501881d04b7140c40a406f8332123c037848d145e155412d86330a960e4438886bf0d72157411c882907de1f544d586d7278a13a40a694071499096e24785570e523ca42ae850310521f54a79825a80df296451786330722152c38886bf0d7208e41f784eb0aaa48f40cc823907de093c2aa83b514c601bc0564a5989d60664a3b8a5909ee32ac5344a6b89ee2952531c3910c66196c4b8905708de011c8734a599496292423b89cc949b280427c93cc945f3de45174a3f8086216a517c48d13ee1404103d11f188e0c3418b8ef51da2081c7734a1d8a96111c224806103a212ca504c45d09a127e61b88a2293ef1e5478f49f580c2262a4f9c38f202127be42384e893bf059c0b280288faf13ec5034199833212342a786f9033e155c17590fb088e01841f78ce113a9096e507851314a506660cc8cff04b60fb63eb8d9084b715340cc85570e5242f41c7947b1e5235b48088c7309523cfc1a18d008333096c1c7854d19fe) (q (ReplayFast.packedGroup 6 0x110c22980b307e211643068cd309521afc03b8c5f290217f41e1469b8a72002c34d81dd0e8334f42ae469b870e043629c95090aba207480f84bb2146319c35581bd037e0fbc02d869b088608fc0868eaa8d3711d40c2866919a908fe2a585390aba207c3fb8443088e3aac030869b0e22122c3068763230211620eecab10ac2207480d901f161625640de8717077a2e5a02fc00b070e08fc38f81dd09d6152c246907d223e18a425c805f0bdf17bc348473d8662244a0bbd01b203e155497781bd02ee1c5a355c55f103a407c2aa92ef18ce06f40bbc52b02ed00768518c670c861b242af881d203e1d3406f801d0379101e5108d83146508fe1f381dd09d629d406f84eb1151077629c831082e7341450940c18a96245a015c47b1419002e976835b02e608fc4e0819f034a002c20384fb14c614dc29d88a3217a43ec4e98449066e2d4c3e587cd203e406c66587a70f7606fc0de87170e320384071814f0b8e1b2c321864d131a4bac01c845300523d140158cff17be1cc439e874116fe1d5c40886ab018207746914b538a26524c6ab4a638aba20a43ea8d4516a5101e56f8407159d29361b7837316fd27064e0800b02e608fc46789d984222cda4e0c173001608fc687947715be2aac544807f0a4a33a427587810e0606ac353811b096a205497687df0f96524c8e68a9a8bb71a1c53144ad809a12b22d2c3290bb50c1e2d28306928f19d452640d1871e0342481c04713811f661ca87d88dcf0cd4373457580d615d245fc39113b11f3e04a801a806b325c01a4265a31208d41cb930307060992249c32b20710ebe1b88946841b0e241d74081974e11f45da400b80164bb437c823f02e60834040819f0a9e0e4c69c9425012a4e0a092c64301be071c6994081866e13ec5d688bf160a020406f81bf29ee407c14d87cb15ea144ca508b10810313ec45f89030a96123419b8555076a345457a836f0536524c33f8c85272653dc3e587cf055e042c0a886430c9e1934070901b1a661db423784710e2e13541f784470d96124c01681cf0b2e4b942bb8b110e82049404081809a2b0e443198710876b1ae435f83b4841b002c0b9823f25da2aac56784f7140e01bc69c8a8880df14f41b8807e801701bc11f92ed122a05cc3ca85550aae34540cf854f072612341068cbd0e5a440c2d28d53250a18ec00584a9019e18e268ac4fb1a2a233c59a4d1588fa2e9c59382a30eb12eb64678b26922b2b3c23e8adc8dd7192c35a4609a55a18242eb8914847f01bc23b81731a2a2eb411f853909f60cdc37582110aba35445d746eb866e13ec29c86ad0aba0dbc3758d5116911bae19b84fb0aba20843a386ad06e2155c35a8d510c861bac5814bad9a2a14e4037847b08ee05cc11f8bad09f6356e19b8d510ab908fe68a8539129102be057823e9a2b14e4037847b08ee15540b98d5b25da2aa45028d1515ae0dcc0ef848d1a6613aca794d159abe13ac69c8815150e1f2c68a940729422ada6afcd1700fe0dc45434d5da03622126add2ed15a9356604a8a2c9aaf2f7c6508b7e9aab14ec6a04d51903a20a466594b29a8f0c949c94d4186e609d2687c37306e22cda356c4fb0d5905ce0b992ed1a1e2e7452b8ac517da13e45fe89890aaa517425d92f30aba4f3406f80e301c2207c0a6814f20464b245e286b518e6190c36592eb08e2110c2248eab026a122c014802b0e81343e03792ed02e611dc6878a548a4b21dc3c6881f0e2e1c640de81bf0aba1b24321814d01be1492687c47715862fd449c881f20461ee494192c916362d8c6508bc299774a0c54b427194be28a41be862304e105ce0b98d0f25da295c65d8d398726153c0cf8cbd1a7208361c992eb041a27d268bcd17214532ee65d8b1c93df15544f74cbb8a7a2b145f684f918e6428c97993cd1a1a1b2432180df029a32ec5e24d0f80de11dc2aa8d0f012a295451483e70eee1dfc6c18a170a9e0e4c85094bd216d343e29c806f08ee343c9768ac309f61ad468bcd4125e5343e037817308ee14e49768ac3163613ec35a8d0d18e64bcc9e6864317861b2406f814d19770adc6d591851116111c0e6842f21ba073a4a4c4fb06211dde80d89c286234bcc85180df06211ad627d90a28b7b0e340e6870c82e701bc0b98bfb08fa4bb45f6417380de05cc23b847b0a722fcc27d93cd25e6053406f8c3282e72b1423d8aca80df1ad40b985bd0976228c4a487770abe20a43ea851300de16745cc4b538b3a2eda037c55f10521f54037859d1a2e2d4a037cca100dd25de30b942692932acc633855f103e20a481187d50fb91dde45189490abe207440f882918ce407c3c090230faa06f43bb87dd161925ce1558cba8b7b25cc0b986b50b7a343c29c897709f60f145c84d0f8b7a25cc0b986b50abe1d34410882901be1db43ea85131a1e13ec19b8d0906de2d1403780cf0c72046c69fc18100fa03f2687c97712e516f64b981730d6a2aac29c85bd12ee2a924b9c6b512e632d629e8539160925ce25d86b502e625242af881d103e20a480f87810faa06f4289877715fe34241b78d0f15d9252655588bd150214e42af874d103a207c414901f0f021f540de900f2932430c082805b196a00cc05b877482e71ad45ce8aa70a724294633855f0b8e207440f901f0f02408c0de8151029e05cc5d28973168e25240374ba3a062) (ReplayFast.packedGroup 6 0x17c00e8a0700be00740058a6f24da21f43f892ed0f2a53fa005c00b003a017c0ee853d0a6e42f450d83870e3e4d6c83e8d530fae292c31486a706621e4c36b85550d364bb40bb913914c21de440e8855029a05fc2b084190ded077600e805f140e007402f81dd09f631ac85141dd8016007402f81dd04961f5c538855d0eae2072125cd590fae157440f902304964b24353843d14950776005805f003a02ae0558a71143634349ad8a4a81571f5c50d93f70aba0d1452540818fd6204202fc01d0156077402f8cb511464bb434d80810ec605dc4e8405f803a002c0ee80ab15564bb45d3808109f2319c2b086ab0ab61b2440f814d0f02218c02f8b91176e4c0434d8b0486231b1425a41dd815600740ee8add24da4bb443e8acf122a53aa0eec1dd0a7614f429b80ab003a002c188926d0c9621f49a787910fe205340df80df29fe11f444282ff033e1554246869b169627d2188c53b0a7a14dc2aa8c29166a123437c8387033e35cc874884f1ada4bfc34d84fb197a43cc062811b17ba05dc7b9802906621de40768167030213a403e831300f50776055801d06222b74936950910fa24543c887f103b90c46055801d00160c443758c2909f631cc9e686c9029a218c5ee8d0d1a2e2cd2188c00b0156007437584fb127231cc9e6881f0d920534811886325922f72055c01d001602ac555805f10be1c7c5db42ffa5da3042055c80d0016007418885db211a14dc2aa94770df20e1c49a92c10e1a1234306862900c20ed40c286d713c202ac1ca82ff0759176e29b871f28ee4bb424683851ada35cc427835b131a0e542ed8d2912ce262ea2290be86230c4456f871f122e4bb427b8ace922f4bcc85180df0c861c1a188c4fb25e631cc85193cd01be1b24321814d230a245c18883870e3e0ed43864311966e218c188480d801600744064885a5da2c9a406c53b110a14943c0902325922ae44068d6d15112036964880d1571221629d8885122f4bb42a6835b09f6213c67a90a2910b14ec2929023097613ec35a893925924bcc63993cd0c8609f43f880df0d921b2c0a6814f1b56110c3e2848b0f460d241bf88631621217e1ca8ca921062e446868b04862334345ef405f8a7613ec2ae881d103e407c80d9023037a1c5c964814d0d92218c5c8402386fa4a0c311886511d2406c275888528f50076011885f00be11dc00e85391316245a0eec1bf037a157406f814d03b9008e005885f00be11dc00e853913160c449768ad70d6a13ec32192f3072a037c0118d29038e259a4c5c53925062526811852490bf017c23b853910be0254515894913f9245e5598949175d244e9768b2c90bf017c00e800b08ee14e442f8311289e2ddc4a48aa286230c4497684fb15ad0c462ae881f0f0231cc3648311279a2cbc56b814d2602218c5eb485f922611dc29c885f070a245c275848d036e43cc4ea83f108a5245e2ae881f20464b24188901916ad244ea27885f90be13ec23b891325da2a1a489c5390f72149242fc4770a72157440f87b90a72157440f90232592157440e901f2146190c63986c9279a06fc0a680df255a218c587469794fa4a0c519405f803a017c04a8697144a29123e0c561103e1e043e0469780be02b434b47c19b0642bc51147af9422256451346978ac2207429c90a302ee190c40e901f037e0c3e6388022855b1c9478f405f80be14e418782ac8aeb1a1c489430f89d6157c6ae881c855b31d402f41dd89d64e620b9c5390abe207c81181dd055a05cc58642ad8fca23d457f410989d6205202fc53900be13ac3b1848d18ce42942af86c90c86207480f81bf037a34cc0a684e52632008a02fc05f1a7a1582058cc7102ed017e005805f0cc602c42b09019072a34a440e901f037e037c7898ed901fe040406580cf222a15d475781ff1d8502c62b0881f20461e0400e853900160e6c25d830f067631640588d8302e64734a7e8c8726aa30d43ef860d0166113ca5f87c5055a1a5c08487c10f5d0c3e2b0881f20461e0440e901b00160e5400e85390e2e47ac03a86c9056e0c3c6388c59227202c4291851902e653f48e693550d4e1f7ca0b4173956625645cc40b18ac2207c3c08d831a0625645a2405f801614e405881730ac2207c8118395003a32a4841805f279a1d340a680df0aaa217c4c78c7118d1217e2b0881d072a0eb41a691ea81630074058427990be398c13c8e5e92273b6478c82791d8522a6550928315d5111e30b861b1545017e29c8d0718b225645cc87e5172d0076005801d0e3e0e1c37c805f09d6152c83e870d0c1a18a431786b90f26061487d824f07de3254348405f8016007438f805f088e11dc454871f0a72428c321868f0d2218a43c985d503da0082454caa9072a32a48418b8f1a1a2c0a3e3c4a90f8d111e005801d0ac2207438f8dbd08ea111c3c983ef02ed007602f8539003a17f40b9476389f613dc55445fd88ee11ec27d8ad482e713ac4e6401d80be17f43ca8561103a00740b987578d3605da0b9c561103e1e0404a8406803b017c2fe8795012a14e4a8481730a72007434dc6f901e211242a5819f197a0fbc1f88061131505ce00881731c6517f602f85390016157440e901f0bfa11dc23d8ad518e606f468b86c9029a2cb44318d0d17a917f629c855d103e1fdc2aa805f00161be42a5848d0d36213c078813320e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50b2305cb3512f62f72055c02301561a5c503441da0a6107443240ab939a182c35580ab00151aae00586ab091502ae9d79477004602aa305c09500160e1432d860a8d57008c38f869728ee02aa34bc00b0cb64bac2fe88108b7f0aa48274487890e200a2c8c36f06da289a1f0c33106ea0f82203c44118a901ee044807a87e70a9c0eb8f5684e30224080423f838627d40758d5319a61a1453140ad94fe53d45424023815a14e4011869707e60254015855f04e2025411f90a50726153c83985910c86101c85b43f3804602b400585bf103a406c38c864307e611dc23d861315a90fce01186970aae0fca34bc023015a1aac01580ad00461aac04a85390abe207440f90230f5e1d5c29c855f103a407c0de88230e92207c3c0901b0e9a0254056869700151ebe31e88a9088e3c5a355c5bf103a1aac23b847b0eee2b52355c5bf103a002c4118749103e1e041cb940d046a406c80f81bf037a289434bc53904de1a5c6c187c3151d1a5e38b86c9029a22dc53f8863152a264ca6d8127023e00ba2dfc5390016157c693855d08ee13ac56a80ef0fc5008e05689cd0046025400585bf08ee4bb450245bf8a72157c852864304e20e642df4271903e1e044fe8d8313f508fe2af8c671a36207c41490230faa1f745074023812a27f40118a0e821b1c2478d40ad93de2074138810d0aae02b4396877713ed02b60868271015a08fc40e809520361c64321901f037e037c1c2854f216e41cc203c0a91b5508fe40f9023012a155c392863d0d2e326423d9002815b207c3c0881d2036407c138810d012a14e4005826f0976155c203847b037a06fc38c8717029a05440a780df0c861b2405686ab111636ac1f389f70e4a0e1c11f4271821a1f0441487d5103a406c80f87af021a02540058935037a1c6438b814d0c861b241cc85bf0aae1ca4138891d27c246c419283a0988b0e6486a49358f5e04341c2800b072e2074a06823b012a153485b47af821a1ebc3e0c539015a15723d7c10d012a002c3d787c1126a14e4a3386ac8f8304343d7800b0f8224d640e901b0e32190c38b86c9203e06f40a681bf01be416c0fd8399105e50341a1823d12691f0604a82708f5f043400593af0f5e207c40e80950a7211dc80c8777291e314462247af903a04340058109275e025480c87c10f5d18de1c780cf20ae18dc4a1c38f046a033c4a1488d846a223216bc399033e0e3c11a80cf20ae250c4b6820303a648d2073c2d70c7102461cc819f071e08d4067888d20ae14a404880e701d60af467f8028975b05140998b5381ce03ac01445298732067c1c78235019e14a48434b4b8016155c53bc19f01de00546894a758a9e4a1422085bc81e7000c07946ed8df2067c1c98399056e0da411d913b0a9e07ec0fc842f039a311c214862f0dd90436005810d0a7228946274a6387320a4497c8a4383f2070a519c0cf117d28961cc854d203e406ca068941069e08ec0fc81c31a6a06e24fac1c30d7e1ae407581f903a60a424f0caef29ea2c5a086c00b073227840868557139a1cb44f7891d056e036440e863d1e6e27d419291ea93eb20a43ea89f50ab62bf44248af093eb20a43ea881f20461e04a528d8307422dac3f28b6c93df14e406b49e1801604342ab90f7139a1cb467d904112392746077855524fe1e4e07f810108921e4a4e6c00b138303bc32d810101fe184c975898f807a026a4c6d01b203e0e64a068717128208f436481fb126b073415d81cf25c924761a18ef512270cb488943658e920d92451c3970efb420c91d8724821b002c08685390ef9217e23d87c38c360d923bec3971a520c94246854d0bfa213c0fc816701d6046c31283f109d601ec2ae807d0ef9077611a81dc8c2703bc95645fd870a06dc879845284cb033c13244f9870a06dc879845303f203ac9ac4365854e49ca086c61310be228c00583970aae13e42fe8235103a1f0c80d87170d92407c4a081bd029a0d3c0fd886309f604341b246a58f761e9c489410d88f604321b2c6c9047a08d41a7835d15f62c5c0eb848d0a960184352871106ca41b42d68eb90db63aca489c2a7123a4a623e1cafd0c7a2d0c392855b054e3f3a309c85f1146184c00547a381de0052309c3970a7217f440e881f203e406ca068781037a1c5c1a782351b16360c0a686c910c62d7c5b0847b09f604322fec5390aba157c97685fc89f314e4a06881d1a4e157427c891282fb0dfc29c817c891703bc32d8706846724e440e881f20464a0c9648aef06764f4208ed3f706fe1a8c27d85391272207440f8781204630d40d59031190e02dc227811d0d52184c75587c3091608cc3d187be8b87185c2e148a38dfe002c2ab885f0e4a48fc90083810dfe18f479b86170c460d849fb8afa90bf002c408c763072e2036077865b0fd74be43ebc0ff02021e4e01e80da8ec70e5c375c23524491b168f8907083eb11ec0fa41c18aaa0f9c99e92ad21de0702305c54d2142182c85b45ef8a6215344c6884e838314ac06f81c113c1176e23d8a428ab7186c90644b987ce06fc0de80df029a11bc53b84b913dd10f66c180bf26d50f8e1be86231b0602fc3bf878526961efc3d491fa875b51141a2c2992859092e6b391ed096107761c280cf111a477c1f1417f88ee28aa057c54b08ea32f4057405f849e17ba00ec1d704a1002e00e805f147a) (ReplayFast.packedGroup 6 0x1f4c3f8855d1a4e3dba0f6c021001607b41b2801a81af1f4c3f880d686cb233c108944f16790bf6010853900160bf46298365003614e446786ad16260dbc91d8b5a85fb008429c800b18a60bf20dcc54d019e0e3c0dc42fd85fa0d9629c82ff86da1ab217ec21117c909c65148d83142d09461ca82fd07a104760eb8eae8043008408e41738016006a08ec5390016314c00d402386ca208a010c0230042002c29c811d18a605ca073c375054e0cb40eb81db04a602cc1a380e683b70a9c2e2417388f614e46939509103a208c5cf874921261f0c5b3411d98a63002011c0230042002c0b98d27103a407c80d82510a72155c08e8c531a4e207c3fb881d2036407c23d85392a12253c5a681bf0e2e06f430d950700b61b240a6814f177a218c8398903172602cc22c844501ca1d7c39a81db1d5d05ce2ab811d0a72002c0b98f6f0aba207480f901b04a325040fc85fc82e714e4005817320e602cc62989dd17062eec7b7822f18e64f34979855d21461b240a6814f02a2038440f864d0c9e09ec43187a717c60dd4a1182510d3a26ba0b9c5390aae18f46298b83185e188c4f6411d872a1df2011c00b004214e46298539023a008c60087ed08f6349ca848b671262207208ec17309f614e42ae881f0f02207480d901f070e0e540de8717029a1b2443188d508f6542413890e121265034192811d045a2c4c57b861b0d4909c65c98959160d05ce27d85390aba207440f87812036407c1ca8557037a1c5c0a686c910c6235423d926d02e650341a78d3a837333fc0dc81330156070c4809268815703b404480fc8043002c01080ab09f213ec0f685390aba207c811881d2036407c4c0894104824a0c60193d10dda0d0a055c539001602ac27d855d10461e7c40f881d203600846298b9f25e6332c38b871901be190c13f918508de071c1388b670016408c9418c0305fe2f1c0a38f4525ca1b0ca5842ffa0464a0c60183930f761e9c198881284e3033c29c855d103a406c2ab92f30e32037c32180fd08de467ca6986908157008400581ed289e02ac29c855d1b0e17f4119c0ed04e102ae62b881f204620741c2901901562ef45c28be51996242a055d28325922d6a010c0210a72002c05580230a721d8c62983970a7208cc27d8b3d0d6a4bcc1c3871f0c86037c148829303f608f421640ab804214e400580ab09f6157440e881f0f02360c29c8c53130102ae05581ed8a72314a055c00b275e02aa08ec5391b16360c19d8b5a815709bc29c876309f6157440f87811b0604745c2402398a62c7a010c5390016008c05584fb26de157440e901b163e2c1c97987190e3e037c3219365004102ae011800b0a7213ec2ae881f0f02360c686936f01562d6c9ad8b66815718cc9f189a0804714e4005802318a62cf458f893909f631cc9e6881f0d9205348118863114d008e005853918a602ac27d86b51a1a157463993cd0b8e207c36486cb029a053c0a8878120461ee40118863180502ae29c8c530abe319c852881d103e1b242e3901f0f02408c0de8d8b029a053c0a886cb0046218c4c88ba31805008e5f2896f0c39002e01181ed140e27340f6802300162b740558ac501de0bfc00a860b153634aca7a42ed8f960bb49bd42ff804607b456f89f901562b14156c37329e616740ef87cd2036408c1dc871683db07b417f8095055a067c01184e70c0518de1b7836d16b1180e27d94f314e10c4e3ab87ca85ff0ab4055800b0aae0bfc53b800b05fe08fc15642ff83da0ab40118885062629343018211185211f417f46039a1207b2189c0ab0aae1cbc0058399033e08d41c780cf111a250c31b826b0006484c30190410d4241ac18983031a9a275a442c1ed055a008c00582d7149a0cdc1d087af944a1f2a0f6c0ab110a02ac01181ed16ca22845fd87af17fa2d2c15648a1801602ac01182ad144a207449c8bfd047f4b3483980c5047d07b615684fb09761f3c055800b247614a4a2e81ec855b0ab40118a1b119e02ac15688858046295a408c8150f95200e6c58bc48feb11f45f647c186de0dc457a42ad8156155c156872d0f82036448e47c181560ab42ab872d0016008ca3b80d7103a207c414901f2036408c3ea9093037a1c5c0a686c9123a46c419287c1218627623e0cbfd16ca2fec8218b1c855b0ab44e8800a8f2b4f444c68342855b002c1568779917e25c431980cd006b03bc32d846f230600d414842ada8ee035c40e9093001502ae1568023140e0ab401180ab00160e5c2ab87791512420c451872520e602cc37c8a9b072e34a41c2819f15ba35b42fe8ab901d60bf45128375045a1e94153801c8ef3008c156800b01562344137853d0c16327c2af874d1536207440f837b203e1e040d581ad037a00cc3b5460b80464bb448a42ad8156182c3bc84fb0f2a02ac2ab8561103a1d5c1564795a5da1e523d7c93920f2105a3bcc00b01560e5c2ab80ef0c16420c6948725259a0c9427d811b020201f40c08a250ef11aae0c0807d0201182e00580ab0046182c05584fb0046002c355847d0f8214f43d788a10ab91f0601188848f5f008c68692ed179d1aae27d8b350a7a34342ae88a117b9182e13784fb0ac2207440f8823203e406c9e890930f021e7c0de81bf12820c9419d814f03e6182c3558b1112d22d6429e94e5017200ba355c97b15ea0a9c3fa4697854e)) (q (ReplayFast.packedGroup 6 0x2b1437386b5a1261f2a352c01f1caa0892350c3910e224b949db461d8cde3cb2170c2e1276d16be1c886350b5e1c42112c2250c3a11e40648ed88c3b2b0c5438aa906e21d42112c7a3044a28142f384478bf63c521decc450685089623c8a04842b0cd45534157877a2a9a064c2a105562a9a00fc0c9003e1c92064c01f15b62ba45738617273e007c56d8ae915ce185c0ab80c908362abc32582248193007c0ab8ae915b62b9c54693cf0d49007e0ab8447019218f400f8a9b15ba18644ed401f82ae032400f88a910ca029e80f901b037a492c38b814d10ba2b8a00fc447019218f430b801f042a15247048385216e02cc053861d13fa0df4941886d0f524a244ff461d93fa4a0c432843f872e503210ac6170c39007e30b8cef19e21a842a48e0923fa0e1405982150d6a0df4941886510da407c80d87a925121c5c0de81bf24961c64364814d01be2ab432180dd25ce0e5443192eb003e10fa35aca9328a20de4356cd6d1529085635086171dbe0e148708e0919e233bc2f48f2b21763ad40ff82151e2e3b246f9866f05123cca350c6170d42276c53f46a18c2e1f94351860701762194437901f0e964d54352824d916e09bc126461d802238d41dcc9fb017e27f2064c3b9140e0ee40648a0c844b3cdc1128f3a8193032422383b90c3a27fca2883791ada280230ec6a513f503261cb84472656187470491fd0192290a1dcc44724920ee456e8a890d422aac936887710fa1e043c8858f18691a8692493cf15110ee622386a124922a3c2a983b910ee406c81192410d590ee69258ae320320ee2356d249151e1dfc61a80b3020603fc134864123e91a8622386a124921a94540945106f2406454146a58c2e0dfc3f2860728a2219443780bb117a407c3a581bd037e1dac9aa46a1a492187611a8397281a4f3c43294010dca2a0a305c37f1dce3c7c665877f10ca1e6a223cadf15d6182c31e8aa3088e276c575460b941e2b7c9248a910a822bac3058ab324da21dc43e87810f2206fc06f80ff0166264c80c8ac08c172bac56f860b08f2395456b460b81de339c67281011a5e43c228ac10512ad13c61c48873041a1f34192884889a70a6c64443bd86562a920abc15709a60ef45748a0f15be492431e84470a290ef627883bd14051716116940c877b13c41de84d28b3b33fc0e19255005113c6269815709e22b2456292490c2e18f428a44f189a6055c2788adb24922a6c31e86190a2b1c9c79b44f186e614fc30b8dc929da3124432887105461f541d0832527a22abc9248a9289a7055c56e8acb15ce283457583730a7e492455088a90c4621944388c490faa0a6c1d080171561055e0ab84d315be2b3454883710b7e2a8c3a88ab309cf424c3e589c4877b0ef450344d389a62b1454287e50d46219454b901b212649b455344d3877a2a242a194ed15360dcc3a88aab21261f2c4e443bd8a7e185c1558c48849b06f43b581be82af2b745738aeb151e1a8c5508acb06e6134c5718157157e0adc1c483bd15621b3c9258f65243621dc13d8d4719b1055e4728e8f0e2e1c6436984e7156213c43e5901f199606f40df8157049913c6747871906e626641d1878d29ad139e84987cb064e2122269c72725350ef684987cb066a21221dcc4bb151e2394575841d157d0bfe153890a83df0ee40f782ff077a155c4d242ff89a60ee41de81ef0042002c2ab872d01b20bfc29e85c516390bfe62682ff20f6139a269c3b90042002c4d88bf68997152c9d443b9a6de0ee41de838703de00840058c21003648ec5bc82a71ada242c5ec43b9a6de008400589a307722cc21dec02103de002c1de85150a7630a46118153194e13c49a7878f0c86192c83b8bb709960f7423780ef21790ef6629800b004207bc1de8c210aae180c3928bf70d6a106c3258bb0877b51dc62994770042002c59888cf07722fda13fcc77149507be1de860b0b3a002c010936f0a6e1ce45ec84d30a260ca41b687cb0f9a1f449c9901f20361e7c32181bf0e2e037c13f81ef176109fe53192cc83df006c39c864301be07bc5bc87bb0f4e2f641c98ccb04fe204a0f7c633019e1a3407e81ef04d1182e2ce853b0a2a002c0108c2309e2054c36787368b3b314c2ce83bd0c3a182c010800b0d5a0dbc317d4a116f11876305802100160bfe62982ff17b1182e010800b18a6134e1c984d317ed180e1568c228b3b16746b683bc8b3b002c0108c5318462f6427d845a877b008400583bd0b3a14f44d194770b8a52843e091608b8b31dc588459d8042002c2ce8c531661167646783bc89cf200c58e43bda6de002c01089a316622fdc0058021077313ec6868c73279a0ef45ec436596c6360c58d425985324da2030c7a904b1017e1c3854b25821c3431786290d72017c03042fd86de0bd623d82a92159081e1988a4683db08ec62240218a72314c01040d786ba0d3c17a402183da0bf4010800b0772035c1b282fd0042002c27d82b70716081c2738399033e44ec1cd85570b8a1cb453a40d78a72035c1dc859d09f614e463990a30d92190c2e286030dda0e64148882d13c9180e5a6836f0d59171629c8cad170a0ccc6a0459d8a72524ca218d5a89cf2d34a7a8bba840f14e4a49820717050ee629c80d7117632b457b41ed83da0bf401085390016314c00d923b29420d9427d8973066622ac59d43658a72) (q (ReplayFast.packedGroup 6 0x27ec2a3871d0a820f3468e860d058641f41c68a00819327f42a48a0f0e3a4a146a9860d0aa6159c3e389e8817b01ec06480bd158a2a6c555829b049b093484c4157a3162b6205ec07b019214fc05e8aa71526050e31182a5189102f629f80bd152e22dc67489f126462a546b68a7f02622a7447d895f0dbe1aca098c3730d9e492c90d8f6510ee038c13d82730f6a1e2c085934e817b0df4311822f04aa231c941886510da407c80d8ccb0f7e1ea40de81bf2496095c08580e301c202f44d440c980f6007c33180c915be2b1454d8aab0e3a0dbc117829b29261f2c80f901b0f7e06f40df924b0216038c0ac8fc30ee61ffc24140c98192055c5668aa315662b041b7829b0746413c3e58a91203615241c5924b0e3236bc6f08ae50c86050c09880c525d600a20abc71d11e2036455a8a95154a324454140c981922b3463b918b15c9032647882c10192055c16e832b05f10b761958a97150a02fc11785410585032638e82dd01922a9c5498d111501032606482f9952e2a146c182ef99961dfa064c29b116e032453f42dd85ba2a9c5498d1d15010b7616e82ef152e22dc06442ef86ee08bc0eb828285bb0b041a18a8514fe19fc62e81d7055e1f2c7b591eb069650ba03dca0b15b60b74574807b05f21ac41bc853f11be05e48388ae1083a2194546817707e217f216ec07b003e4f8c03d82f905ba2b6c1778a0b153e2ba4311853f075a2a3405f940e875b2ba454f83750d6241c40bc8865144a2b82177c01f00f64ebc16ecaaf153e01ec56d82dd15d20be454f822f05820f8c546838507590b7603d8adb003e0b749ad8abc85bb2abc1ba871f045e0e5414c81d70506420c5464283817e4d8c6c142558a7e134a044ccdb04a901ee56d801f141601ec044828315d214fc5648ae913e22af416b8a8d0e5233f42784283811201ec5648a33117e2a3405985a90efe407c63f8014811301ec5648a9f01122ba4941886510e21f5400b884885034abc38b4089953e01ec0448a8d1b061dfc80d8795270102265648a9f06de022455e86ed26921a0a044cac918ee501c3d78ae080f72b24557807b153e0224574853f13e22af46508a8d0e52182a044c63315920224546829f04ab0dc476f8ed9074611543e687810b5103262a0832b18ee501c63c88e30f9602ec05b901f044902262a787e7019e334c08d82690d4e07541778abd06da0caca03904905b901ee5648aaf053601ec574853f191101ee5578ac90536413c12a9492803f01ec505807b003e03241c38adb15ce02245468281153e0a0c1cb9189046a4cac49e8521107e16bc6a6428395ce0a0454f8387155e49b443b887b10fa1d243c881bf01c603841508ae7155e0a0c17cd01915790a06153828085071e04325854111be0ddca6d899312aa02cc141860d0c2a184422a826b0bca08b42bb82b30f690a0e2f4867a8503186c1bd8d1f1b0610f4557877f045a10fa044c07b003e48ec54f8ae7054e01ec57380c9003e41cc06280b315b648ec54f861b0a9e0224557839701de3b7c25f863b0fe64bc2044c61b045e49b4325938d0cfa0a0c43d934f06ea11e406f87ad029a2af45698281086207cc04486bc819301ec505807b15b6007c06482f887d70aa477342f995ce2b2417c8a9f15ce2b243d18aaf05463b9a17cc2a929ea413c12ac7cb151a406c3ab9380819301ec39640a7856e0be203dc01f2552007c064807b1596029c55080ad8f9632b203dc07b015a2a5c5538ac50c36151c33e80dd08f2142c56140ad80f602b45558a9b04631e3ca4940ad80f602b44018a92815b01ec056836f0552413c3a88a80815b01ec1b782a90c3641cc05989e907461f2c3e8901b0e92492c3408aad12362aa203dc0ad140602b45628a9700f60a9c5428a970c36360c3c287490efe406c38c924b0d02190c5638613158501ee1539073018a02cc562861b0a8e03bc8c58ac7249621dc43d887d0f4e1d243c88681037a2b0c0a681db156a10c41f581f900f502b60568231153653d4126c7cb203e406c0de924b0e2e053442e8ad884631df483982ab0dce02cc13787cb0f9a407c80d87a7037a06fc92587190e2e016c32186450c8e1b2c126861b275609540e4823101ca1d7c0ec8950849b2a7430985fb153217a423c8f14815b093454d82a9015a09343e08a9b05520e8c3e5901b0aa603bc38c86a58c861e4c23845a98a825262056c76b0159093615580ad0f961f343e8901f20361e043a4924b0b520dc412645a994fe2a2c30d87770d022a1a126c5411b0623cc0d68033049902b6a0280ac897b0d2c1b5834f121a0e8a064c6a501922b7425e87c3151d12f65588acb250e1f2c80d924b0f9a1e0480f833511ca31e447980bb016e08960de81bf020a038c4d440c98d4a03241128aa70c9617a4225cee122023b72112c22524921df2112c6a5003e0e443fb8ac5150a08942a085e9154e192c064854724da4d3c2d4887710f221ec3a387490cf6246c306844b158e1c443e286cf0d4e12f437747f78d4a007c3fb880315551fde11287f710070cd44bf47f781922a0410a83711056246c55647c3a49228323c7d1990f951a96352878f14191e6e0a6885c8f1f1a94501877d8dce1dae3e58763a03e406c0de924b0e2e1cde0a686d390ba006a136c69b04d91a9692486a515962a3c19a86b58d6a430a352d2490d4a) (ReplayFast.packedGroup 6 0xcd441587cb049a2f820d8c36d03622be42a78393202241cc2d0829f064e0e7c3e5882b203630645c041b183620a6c1b6832b18ba20ac216c7cb04b62ce2126d01b183106c683980b3045e0a6c1b6832b18ba1f343d3801c817b007c05e8137184a309c0d88bf9049a2f6c6648389056e0cf45998cd90f9a2722126cbf906e6093441d8bb2849b2fe41b9875083632fe46128b7b0c7a43941548400826f02f45fc8c25003e04dc5bd923b16660dc43a887a3176504de1b782a929ea1d443e587cd0fa22ecc80f901b0f4e1e7c07781bd0e2e1c640a686c90c86063c82d8bdb03e60c9c0eb82270cca17ac0ed8c0d0166205a05ec0bd026e301c602801f049a185c29f8d6928a2190c5d080ef03620e64843424d86f20dfc1be8bc9164233245b441b1817a13c209bc0bd003e04dc0d884f1046a26ec12641b18e560aac7734137817a1cac00f813718622efc1b9853f0362513c59f80c919d206b49938f1e836330c48728577170d04de278842d0257033c1c781b1025604dc48380f9046e16be076802888af057c0c9442d855610b42a083710ea220f45e0442d96822c241b99450817b007c05e842d0f462e842168391180a0a84325872d0bd2481c440442d885a30145b4861b0e5a404c21f80ef0b5e076c22b45af8c360a9c2f488810c861e943d3901b1096492c340937f17fd10b65b48c051742192c60282a70e5a4ae48808fd0817b007c21685af0c2a0cd405e4615885a48ec2d7824d849a2cfa05ed23b167e2efc4f580bc8b5f10b43d185ae8bcb03bc6a545af885a48ec2d7442d885a2e1c8098909167d10b62169013078f0cd498e82ab04de0e7c3e587d120361d2438c86430c160f1c2f245958a821652308cb811a3e2ce2216d013085909361b88909170e0cd4126460b86e2430c3e684890b511796155833510561a0459c8613165516be2d783710ea2254c19a85a88b5f0cd44bf8b088b530dc42a090c32766321447187cb0176041480f8581805e06fa216c5810b162e1c2168b3e8b174c743a84581969e10b4584419d8a1e06722bbc29b124515b604380288acf0adc9d344f1a1ca4e82269d311172904f69888b14825b04b409e8028897b17ec76e44878a960ddc1c894db035a046c05984b30e12415a11bc23724d111fe284939888af03645e4444d81b22f9a21fcb69017e2c82218c00d025107260e481cb0f7d10b62168ba10b7e2efa216cd1f19223012215c6b106f205e2208c5470e4215b21eac41124950f36993844d24c90ee6069918d02050eb614f858a85f30a9419a839e85bb492c36784f310f21d1c4c342c388f2179c33c42b58c9635a2031d26d06da0cac031414b9ada2a4203dd42f0295018e652887e803f007c03d817b00c508962d18470839f1b3c54540798d9e2b92031c07b003e01e403181cf158a0894419924f159a14fc11a83990ec2085455a4225a49e2b3429f823507321d849958ab503f20e24288847e839f073c0988833249e089456f4293864e2a0a130c4871a6509368498586844b08d41cc940d0f9621241ea8215871211fa0e7c1310cb608d49278a0f0a7e0e64a0682930f96219406f87dd243504c611a83992449018e03d801f00f2018c5558a0724922a24562924f15be41842a1837311a233a40648131264606ac4768ad880c701ec00f8079039e280c553924f159a4924542853f118e08542a9854500c61e041268c350a16113c902822480c721dc3c6924b0e2e06f456386c9029a018a126c7810f72473461a87df08ae3be2112c37f04c108561bf853f0e0a181c432886f017602dc80f901b0e9602b40d541cf80f6007c03c81cf249e27fc5078373250e0a7c19a87cb1056093400d41cf80f6007c03c9249249e089429f89f1056a0b0c10a8aa518f202cc0e742c386e614fc67480c90e0623cc353811b05860c942c083d485870dcc0648c35016614fc4f880bd039e230215ac37315020a7c19a928710561f2c545824d89fe2052112cab311d62a440e9c3350179073e1c4906106e6015c1d78c790742183435480bb0f9a09ac3c0822d11e61ed408382b50e7e04a2064c77f0f02332c93840bd8a8231e405d80b72186238c3e5901f203602b6925822480f301ec00f80bd015a032403c8a0282af0d3c11d90b6819301e44fe927d00f203244fd86a3141d032603c80c92496006c15280c926f61f2c80f85510a9212f40df871901be190c4da40c990ee408c9418a0e80f301e4056ca9b158a49f456f81570d9e0a947b2407980f22a5c0568acd0d464a0c54288650a92407c80d81bf1282492c06f8ac701fe040448781f90196026a056c71d11e22a146c1877f203e406c0df80df015a4a6c56340ad8d9e1c6c32183990d1e0a44149862903f6032203cc079015a29fc0e78aa3066a21243e587cd12be406c9258a9c839f01e438e8547039e4a6c54e41cf8d9e31dc90d8a9501be073a056d27d154614fc4f886ac80f301e40e980790a8e093416181cf01be06fc80f80ac858709344778a8318ee4a6c545424d8e3a074e0e981438a7e050a0e9c8ef1521073e1c6870d20fa1b0435d81d3039e1a442ea829081930d3c21640798a92196c07780dd052203fc237810100f2032c215809a817b01ec00f80bd01922b145558a9b053649f41268ade819327fc50180c904aa27f2064c9fd01920ee414d822f141e)))) (q (q (ReplayFast.packedGroup 6 0x7209ec01f027a08c400e838d0df2092c9a48287054a3b4c66a83bd04760a143eb424b97662c2419b8d1084631ce400e41678cb6192209ec0af003a007c1b782c10dfe08bc14d80d925ca18343428689027a059c7708edd0f961f34327864d0b361efc24486990e66214435b4227871a4c1a09ec29b07390076118858d003a08c40b58b69027a2dea00ec231015e404c2a5801d162a089c38f838724024b045ed8b950c1a10b2113c01d179208c40b5813d17b50076118858d044e00745d08231073202bc809880c844f0cac00e82f90a9608c4809816b04a204f4a0383e908420a1c3e88503091a07cc3cf824b03ae0a9411386e11ea50076197823105f20bfc00e412f857a04bc8ce401d97f20a6405f822f06ea15dc3d2801c8aef406c26545018d921b3c9e28bfe8997492c38b81b117fd0bfe62e87cb02d6096c17f42f98462404c17c8b20885b0a64117837b0879108694090c285ff04f414d8c61183d09465d08577176508c60578c57046210841188b691792075c564832d03e20942118c231085a2d741b68a9f06520bfa216c36f04624d2417fc3430d8d08c611882ff08432c845b48bc915920cb41a1842c85ff08c45b48bc917420a6456481f1068637f2128c3431d5108c6118934904a108c61a19349015e0bfc69c823085ff0dbc1d087cb2036407c03a81bf0e3231c406f864308dd0a1e98e868284a309445b48bc915922c84091828705ce360c5fc42e78efe1e0c80f87770eda06fc5f880df09fa1aaa143cbc91642048c9bc8bfe84a3007c1288287169e2c246888bb2850f0a1c5ae8b1505364f92143d4070f9a1e041438af9024623cc5bd4287a80e1f2c80f829b19aa11d42248c7f0fad09461288b9518ee2ee2128c23105360b9c68e83e884632d7463b8b80815f08c40578c0505fe02bc5f3832f1e8e08c46028251070e0a1c203c33f1d510a1e2a5928c84a308c40578c05080e3d1c57383870df203bca2b80f926de3334615825104761f5c11880af180a03bc07c8f47070e22e44c58eb3050e184c1074407815e08c46028ae7170e2efc14c83871e8e2f9c4828ea7167e47b49f740f9a22a44c407c419d812606721b4c33b056e521c2fa8d4d0ba2256a17fc33b056e132a121c5e9006d02f627a81ca815f02bc2c6816b0179039e7d58e9f1ea102be05780e7046240645b440e7953e039c5bd85e9153e4dbc5c08b5d04862be42a08d8b0efe1e1480f901b0fde06fc0de87190e2e037c0a686430d92184c8b98b7307ba13f404184790841090e83980c5259a07c40e181f90466265a073cb5d169e192c1188b69070e4dbc198926d269e2e0443c887b10fa05343a387490f2206fc06f8c3316e6179c27e86f70d4e152c3888b7b0c1a0b0a057c5b5203216d407380af04860e5458a82a717b60dec30d8d83087a17143bf4243870e152c9468696815f16d4073801f05fe0e541c38407015e2ccc5d98123053a075c73591ed1d4d02be1ba86f90c3606140578369055e43b458485411b060cc49de877f0f0a20543df87490a02090c3408baa880f2f6c5ca8d1f16290bfe30a864b269e054c3088c1e81cf16d41c380e708360a9c48281d717b6186c2f48edf080e3b720b3cee30e123b7a073c5b520e6031400f8387259a070c07381670cca0bfc5ca466581ce0a7445685fb041e3b72073c0e70c2b4dbc5dc40e78c9649b49a7887702a61e9c3dd8be101ce307a2dad30904622b242d4c72d123908c62d48231184916a611885a916f510b609181d7085a39b22d4c2a9187d162e2c5905a8b4313cc49b452d89e614b215dc6bb0575162e0f98226889b3a7c741442da3da3aa21e3c22f292631bc9d642e7962a162c59c423187361cb4173844d073602f4118826f078e24cc9b783370b522e0453b8af8878f08c41cd872d05ce02f42df94f50f96407c653842d14ee0f1a216c39917c22ce41c682b7085908c61cd872d05ce03645ca823116b910b60cf913b14e90b9e1cd80bd09a610b41cc836d073602f419486f90e5a0e843e687bb0b42067c1c992851aa61ae422086a70b6a0b9c15793708b432cfc1f58af88b1726dc65344e5a2b20c8a0f8c3930a9e4a2c0f840e78c36039a216c39b017a10b4269c5411a4910b61cd80bd112e0e6c2168b0909a62ee2216c36d073610b4269858b167d134e3968c9a885b1d446154159817a04f40ac842d003e134ca50897503a510b691d94a116290eb604991c482b3007c05e813d02b20eb2135cd150d7e138a0e5c6cf2412492a0acc54106da0e44319832b18f20e844718c85016602dc05d87cb023e09ac80f822d037e1efc02d81cb0e6a1dc463b8158875b48ec584832b06da48ec14f83ad085a0e7a0d8c6c9278904f600f81b10b424c7409e84e511de2d7419e83350d8d139609e826f09ca24cc19585a889cb04f4212c32b1a2104f62d0813d0b420be657c931d0582185459c8163054a075c17c87cb0f9a406c3dd87170d92152c2468503049613947a986dd0dc24adc7ac8f55023610946314615854a31822d0c54f0726404483985a1010e03ac08041b183622d3c00f8577172a0a544848b088aef2d3c19590131a222c22126c1d1032906c60d88c911266074a0d8c01f0362093457c829516b9093600f824d027913c680d87bf0e2e1b2c3d9424d8a9e0a541c9901120e6168414d836f05f2) (q (ReplayFast.packedGroup 6 0x4c4457140c384d635b403782110546238407a947107461f2c3e687d3203e1e043d387f1037e06f469380e101c62cc429e88cf12325264082803302521d943b487310eb607144f188b1018503d63ac80f5167908466008b1f11c2300c1bf8910813307bc563406f84d610f46b6850109f6026403784eb042213dc0058439181e3074225c29f089508462758b43042213dc5478439165901be037832386462d0a04cc2a30b8613ac04c853d119e0dc43188919074611ec23e87cb0f9a407c3c081bf037a526406f80e101c605340828033273204a43b289a70e61026627582a3001613dc21c8a2f01322c9a2e1d47719ad13ee2e18c09164618e427584fb09ee2b2c21c8bf28c730dfc29d899b279a4bcc2ae881f0f0213c430ac16b03dd170e30a84eb0c72002c27b84390c222fd42e18bec887312342aa83e7012610e41ec865d089203a4236463989ee4bb458d46158aae1cbc4ce800a8c2311ec3fa45018332002a21ec1730036025468c855703324862135c26b0c2253bc280426b800e2e3421e8007171a184430a894524762bfc29e837104d613bca6f92f3279a207c0aa8781035a18e40d5426b800e18442808b930a96140c24681631722193c1358b968c9f140428189cb1a4d1846003861115fe2d1429e842d000e14045c985031722360c40a877e8c23001c2808611000e2d143278b9917220a94646464fa026140230ac007146d176e2ed8a3c8c0319bc33a8d688a2b0adc1c58139256609460af825086ab024c1aa4007a032001c29d82ad0a02001c28a84eb09de13dc3248b9b02822e743008b010d462d1c3e7833d02c60022300c89d1471145628080070a76157440f9023196e2c0481886a7130a2d1c3518b9c8313077c80f81bd037e13c43c087890f9a207c4388189109113c602d85150355001e28091d50a02001c98884ef09ee2ef49768bae800f140400384f1177a10b429b853d20662c32218c033086113c628084f1052a32d2278c4f10a020a54216861489e32e7c9f9881d29be14e45ce40078a0205ac25d8601174a32dc586853d06e21d642ae92f3279a207440f805b0f02403ca4c810500660284851800709e119262778b9e8c2b2c1c19a88aa8c03066428040078c02001a280c6150a0118e6019802e8c2b07bc6b68a810a7a10b40058aac8c2714e421640f58a7603d2308d2bf1719171655f802117b916162c293c08b6b186447445a9885a2aea100c2012262494a2d3c4ef28f9166e5918af103ea2c722cac53d085915de3678b3a805700ac503450183de2a92266c4f71155132e6c18a9c8783002c03cc2ad15ca01e41e04229810608a222bc36f05364da2225c3710a7a16546248455215910f61918b98885b0bc4a6f43bd89de006a1cec1ef13f50d263f894de864714ec15642e38a060b8a189c6b10de6215442b88092046133217cd2dd0276115a174c3750a820a0c1a393bc85cf188c05f911125050b6e2818874848b02340c5824485871c9483f42af9e2e3cac2068efe806b1fa418c401d806a406400e413d8df2005482080eb0a21028e05182ab053e2efa00ec01d01b200d2051cba10542301200ec72d006a528400e404b8db6001201ac0350f46007201ac01d00960e5401a871f27f100d601a80a317b62e545f3936f0c962f849a78719029a21ec43e87490f2206fc06f8c3317a611e444d40a3806a0cc400e923b006a0b0c1bb8123014630945d9813d24da192c43b887910fa4d3c3c0876d0f2205340d381bf115a02cc06f8c0d09fa34fa058c2a10895028e00e804b24760b0c01a854104820b9c6c5877f2036407c1ca81bd0e3206fc38b814d0d92028c15780b10645028e2e38d8b0f061ef43a5812306ee4ef416d8349038a169c34a80a30c0209f440242e78a82362c3bf901b203e329c5dc926d18550b0e01a801d07222ccc59f8b0926de192c59c926d269e21e443d887d029a1d1c3a48791037e037c6198b2b09fa179c16186f70c1a505209ed379183d012e00e804b0ef200d40b585a8826f174c23740898c6a1afc669404b806a05ac9f3804b17922fe409e8b2106ee048c2a0913d03560b9c5ff404b803a0ba43198035009604dc17c8b1517b6022445d42f9806a0be417fccdb0a250be60b593e706863b4a025c01d0c66033c31c82eb04d2012c8da4137826e2eca174c03505d230145d08bc917f249b443b8781027a513459042e982d64f9c17482f912fe2ecc3058b0885f330945f384d3167d0ba60b593e705d225fc5ca86150626501a174cbe7280e31dc3e58757185504de58484d3172900d600e813707220ba400e8137294200d20acd17b08de34543298657039900d600e81370c6605644b888bf008e00d20acc01d026e18cc2a58d150d7e1a9c143801f02b22f2419785010996093c43c868d0e8e4b520acc01d003e48ec19a8159166610840d883e8850f152c35c8d14850b152c3504137803a0e4409b8e49003d08ee0498102827b48ec00e40afa4b61c5a00ec01d015e4d6c09e8b69003a08ec19b8b7b0e722be445d8c790f9602cc80f8c7f01fd04f600e813d26b602ba118d36d0efd04f609e8bf9015e08c4590823b02d6360c3bf901f194e2ffc14289c117410a1609e8231003a2c845fc8d830efe0dec11792e50c1a332c21e423b8476007a128d3890325092e43b878d198504f609e823ba622) (ReplayFast.packedGroup 6 0x249888603055a2bf2045c009058201e465b816b0a7a0dc40899311069201e498881130c5e0024045890909de308a045c2c100f205ac045434985da18a40e4856709d618e2045c53d0aba4bcc9e6881f00b61e0480794991b06022a089c62f001201e465b9311067a1802045c105017202d4094876513a61cc2004c079196e4ac498884fb135600245788b25163e537c089881e801301e465b92b1262226ac27d8009069214b4351863100f2022c15b833d0732207c96f8cd88a5b01e465b92b1262226ac19e882f0b010d2603c9311256232dc4d584fb07790d06432886f203e1d2c2e142a38f0213c2089d02325062c72004c079011632dc0a0862f02264c4419e9467069216f465687cb203e06f40a6818f00121b241a0853b0546529c5a183350a590d0603c833d011605040898cb70c5e4c441a485bd195a1f2c80f81bd029a00243e69023068213ac5178797229d16f61608079196e18bc0899311067a0d24a33826f02d614f41c685bd0aba13ac32785670c51193ea6f8c2e8693180c3008afb15ee0d2437346018c06519c1608079028205ac2de855d09d6453c353864f0e06159c30088648c9f537c5c245bd90521f5419a9482822718bc03c8cb725620adc988833d073226ac32781130b0216f48f58864822701e415b833d0732044a327c9ab077918c6a6f8bf68c5f13ec03c46298a760bb4300c4f11879159e03c81410f021e243e6887129064fb419285668b8706f4278d01f037e072427845bda506105c5fd4581a9be300a28ac55f0fc605fa265c54f250a18a42de43c1867a14521dec42d16cd0e3629e82a929ea24643e587cd203e1e040de81bf29ca016c08280b9016a04a4072875d0ec90d061b782a521550bde30088da84e3157440f837f091218e2045c07904e2022c37c838d05ed0c562c081bc85ef0adc19e82f6811735b41e0827100f2170c00d91a7062a13dc0458a68862b01e40a083150782170c00d84cb068213ac8a786a7077a123ca73881510c9170e27783c0877b0f0418a8271077a170a301c53b0a7a2bf22e1c07909de13dc00d8b63234e022e045801127210f066b68315077a123c2ae881f0f02052a1ded2b100f10bde17b9388862b35b403c83c109d60c541de45678d4e453a1e0c48f066a0f02265c65314ad09c603c833d04e10f069f0827485ef0adc88281ed025909c603c902f274601e4988827083db068c0f6427180f2159c15b839909d6155c3948df70282140c287827103264aec781814d1e220ffca5393cc84e3129417b414b84e2295a03cc14b058201e414a8557027a1b9439486e521ee3dda14ac2c100f2052c2ab86e521ee20cc82041ef99762b120a5c4cb09de052c6b682948297002c2659443029607bc160807926b60f0439c84ef00162b644778a8a899735b426543c187822b1a2b6c39903f22792280c1fb13c911ce0f789f915d62a8c56682fd15bd0d5623e8a68856b252420b414b8a0207bc4fc82b529be207c41490230faa40641aa814b29ea2a8c4bb8a9a856b07bc0058ad9056a2a742398ae48a034064470434986921f4a265c1ef09c615740f7881d103e406c3c0924b001610f42658a8a89c714f429c8a8885ef359c25382f688ff4efc40f429583de002c14a8a8a889f0104a3542239c22088ca1e8fca88970dec29e81aa80f3406403c414b91522b7203cc02103de112c25d844f08fe052c03c447f885a14f429c87391511113e27794f2829714f40a5444b83de00841e0c61315890d565658a97159a541c23d8ac4852b10f40f78a9d0d462b920ccc4f1037905661be85c2804340640104075909a105a037c08d0ad90006000819a80430664037826b089e01d40108539262232dc0ac844b02d6278c0e94159855a2cf2010c539004205645458c91153a52841e0415980361ce45728d0b19422a7203ac19900de113c23f8075180605ac4c88539003632dc58f817d203e18e40de81410b4e053419e800880eb14e414a8b1f06aa207440f901f0f0206fc6c180df16ce0564638833d00e90d5600d855d0b4e0d5406c447f80422b1a227c199003601bc1358bf7089e268c301862f089e2cc41b889a3087a0a6c85584f701b20d54605444f996e10f60f78ad884c3155429c85250f02408c68094a51b0606b45b68c8702fa113c1304199887a09ac005806f0aae11fc31881990a021ca429c891709d60cf40b182b7071212340a0937509c51406005864f0a0213ac29c84f7087219941568b768ccb09546488a2e8c9f519c29c8557002201fc27b87291c724bb462845018a7234b42ae447f887a09ac00586310a02343c28188150f960a7c1d1443d80160664a2e850304d618c43278653087a10e423f8657102a05f232bc4f7163510f60cc86530a0610e421e89cb0ab9194e04a8a1714be1a8c514464f80160664a2e850302d62ff44c48b1d14ae18e427b843917d918e61bf92f3279a157483d84f088ff1bfc0b592f3279a157406f814d103a207c3c0847f06fe1224278447f8aae11fc58d872908ee34da318ccb70015170e117855d279a31cc85188e9103a1b34365864d0c3e1efc403810b0f4113ee0a09316887b13dc5fa42b583de2b8a151c53b11a50846a84847b03131f043a840f58c962202061c61906fa0ad2037cd6d00de08440618b3b13ba14f4467837101ea062461740f5919e))) (q (ReplayFast.packedGroup 6 0x6a05ac00d0216002405a853d1496360c3bf8781203e406c40f81298a4a06f438b855d0986006a05ac2a506e214f48558919074602d42c5410b801a286c50880090b22042c23b8a190862006c28487e28217123c15290ac80334b2427b8744801b00340048019020a14f4045810b077a140c246843913aa09845b183ef07e211d423b84f71b4d042e29e837b1b061dfc3c0901f2036072440f8525037e06f438b87190aba192407180e10b8e09f4326827b09861efc1418bc70562166a045c42d17ee140c21c881517da20740454105963a14e42168b1f0a0610e440a8657198d02e63118865078e23a2011c0e10b8e19344d7400d803200341c680930a1e10e405c853900460dc408280c903110416135842518ee2d32011c50f0872002401181050b862bba082c53906de0a6c1179493215a42ac3e58349203e406c0e281bd037e016c07087170e321efc2e384c30c9a042c34e89af162502e6287843907ee198c0b580090f82096429e860100fe02e42778b78817314f414d9493197e24643e587cd0902407c3c087fd037a52643b38105017202d4094460184d631dc5d8425984b22c421c6c019071a18043048c9106e214e40b5862f08ee249c0e9460984d610945a48477111d1096212826a8c0314e4300860906da18c414d9493215a42ac3e584ef08ee13ac40a8b288c6318241b6853915e611dc317c74d1a4242b2304c53900122c3c577847706de0a6c85646018a722c0c23b8c670d924f14011438d80121f04300853d071a01fc30180b52921180e27b8bce871b09ac1c68ba68c03002457a8b051622524c3e5901b0e2e1b249e2825984b22cc22cdc2b3135d159ea3b82ad166d00660068d4b02ce196c3eb846f003211242f094c48ac332ac5bb44cd89ee2c3a225c14d19090e3619584cc8047180c135400d801a008c5918b6b17f614f46c18781103e15742af84eb0ac1008e011800d0896159c1c68b6519c22d1a1c6c4eb0a7a1fb45ce95090c2210e41c645678a7a335c1838b468897166c58043078a7a157466b82ce8423071c183884680470034011853d042213ac2258b6b17f6360c3c0881f0abe158623b8bf3087213bc600444b8422008c00684eb0a7a112c5b2847b1a4e319c40e901f102a06f42618b66889714f413787ed059e157c30892ed071b13bc5fb42cf903a407c0de881f0f0214f41bd844b29ca02e41674211801a008c29e855d103e1e0440e826f00120e341088b54871b207c3c0881d203e14f4137837b089653940198315837a0b3e08281588553148c297842684230ddc4c994db024e047c0acd01f03920c52011c00d004613ac32b84ef08722c7a011c00d16462c745788539004500360ac800d04220aa41678b51127605ac0e98b7c859f056400682110552002427582cf176a360c3bf901f203620540de871709862eea167cc91016a2f72154cb0b15f6524c3e5901f037a406c27588150e2e130c59d4211801a0564275838d042213bc27b856116de0b3c5a4421182b200341c683710a7a13ac15485bf197e11f427782110c121d445d8421184222e9a1c6c009071a2bbc0318aec871b53d43e5836f09d613bc3a88815160d00360ac84eb001a0e342b384ef170600245af83271022430a2b3c4ef09d6180427b84390acd18064778c208b03303c3518c1c8acf23bc607438d801a0564275800915f62c5c59a85810a72157c23b8b2d087213bc59d400d82b205ac2b3853d071a00341c684eb09de13dc2b0802716dd1586049843916f214f46938561103d00360048b5908f6349c3a6881d103e20a480f87810faa00340de438d86e214f4137816b071a0aa4a7a89190b171f2c3e68127023e407c3c081bd037e5264244802e8acf00242b38af515de009e0138d268acf13aca7a87d30fe2349c2778b31087252322b0c7810313526c07e41598ac206240ac853d05fb14e459a415985fa1574455881f10521e043ea832b02b106263008539031232d22b0c0090ace14f429c8b3516222bd401382a929ea15843e587d1203e406c3cf81bd029a0c9c0eb87190e2e190c33586c90b15159e2ae881f10521e043ea860105fa501c0acc00902b22d7a17ec56705f918a628184388c0731dc583460182d64bcc9e6855d103e20a43c087d529ea159c00645c398ee2bda013c8290faa009a006c05b00122784490900f293200cc0828129014200322decbc30eee2f1a1e3d01f203625340de40b586e214f4a49829b01921f2c48c81ad203e406c0e48127023e02d40de81bf0e2e130c071877522990d2614d834908aa0f1a17ec009162e2c4417e8aee8b0320a43ea80588acf0db46364475891a140c50e84748a5b292c63b8a5689f731dc51444579442284450d81f5142510c650a8c77142d0f8e11783e284b32bd4582829b18c10566a7a8d8317b9044e0eb82588047186c23d80230ab100261608009004213bc03c8cb702b2115c08982c10012001c01089ab0c064fd4a49415980f232dc16080090042157441487d5103e1e0400393cd02aa207497980e301c2115c089807902d613eca498431164a23e40ac4431a94a13c4a6194e5133e10c227dc2c100f205ac27d8afd29e62bc227dd4a509e206ac0d6893f0861115e8ea80788693524c637845682274c4403c408b89ee1572004c009011601e419e82a52619022e03c8cb70116) (q (ReplayFast.packedGroup 6 0x64004816b00aa017c5ab892715e610ac20e405f88ee157c40f902320e200240ef8aee80ab000400692bf077a009400c800915fa2ddc5b0837708ee13dc3aa815f05b62e1200cc00916fe2d6400c8b6e804b14f429c8af48003000402a80250a7a4bb40c44055804a0034004800100aa4afc29d8a15085605fa02ac001001a4afc511802500aa003438f805e80eb4d5c5894001804a143c00680930001015603a86ff0aae1c94012850f001a4afc00480550c7a36e458b8b350ab6353a03ac0250a1e003495f80090aae01d45a18725257e2c6402a93b880eb003495f80751442003495f802500ea00442478a1b08ae11ec9c887550036123432e813f018101d600680250a1e4afc00480930872047489f81b5162e01d459d41b58a7211ec0fa8755160d047600680250a1e4afc0048b11166201d6277833f03d5009603a811d036a29840128d8309d613bc3bf8815003506d608e81b50a7a05ac0ea81df8a7a13dc13841d589ee1d1482941b5823a01d40da84f7004a29c20dac1b5023a14f403a800d00120e1c38f854b0e1a1a9c27b82b50aba0d9441041b5836a152c006838700ea4afc004928d03aa17ec0ef41d589ee0be20dac11d0a7a01d453e83550abe207480d8cb3059d01d608e853d001a00241c680750d4606d40ea84070f1a207c2ae84eb20a61ac443791c70e96046ca7280b301fe037c0dd814d067e065a0eac0550a06203c60541b5823a01d4351838d00122f3a03ac38d001a01d4004830707da0e3408e8075001a00240ea8055036a30442758024860f0c1c5eb438d871a0472203c37b0f02408ca728ccf0e090e3629e84f70aba207440f901f0f02163ca7243078e3e4ebc773829904d504760068075257e002408e8b0f03ae0cbc0da8b2f101e2ca42818055080d06d61c3871f2861047627b83bd036a0474358844b2591047600692bf001228bc08e86cf167a0cfc28181eb80aa0e320dac00d257e00241de8b1906fa13340da8b1083bf075c2f68eb280eb01d41de816b0012155c0ef81eb03ae1c9475e805509d60c1c2c041eb86f614f45eb8bd50682105a0efc3bd0aae17ec39285ed1e6101d61de800d257e002403a837503d62cb459794a7082e16d40ef8865078e2ca20f5c3bd0012155c23e8d4303d23a7c0f5913100aa003c2bc850307ea1c9432c447d8012003495f83bd00ea17ec2404075962e2c6458782a708fa01d2240d2bf03ae0cbc8378b2d0bda0cfc7b1447f8126143c000cd4b02060cfc00042db82360cfc16d43658e8e0d92225c5ed065e47c21f6c1d7065e101a1ecc39507a10ef62c6800c877703bc07c438d83ae0cbc7b040b5816a43821b2c32f28b50be6528830714290ad60128a4a8003024c0008c6484fb2f3c1358ce117a902d61a780b483bf0ad459741b58c4623a20afc47f0ab904765978717065e17b43db40b581de47fa012c539017e0092006c0b5023a28a405a811d001a057c27784f716ce03145b1415f816a002408e8b55001a404c5b692c910de1fc45b285390ab9047605a811d02be29ac277817fa5da006a0afc15f0a7204742ae881d2036492c12d801a82bf003400480b5202606d208ec0b5001a047409d910d0196057c0bf85a682bf03141f6411d801202d40069013036a517409d910d0aba207c8119283179a042c0af8453010e06542878bf5222a11dc08e41b5a8ba2f1422d8bfc82ff024c09d910d0a1e057c0ca40b5801209f405a81b5071902d605a827d0a72077c17c801b0776157c658817e85f30db429c828283bf02d413e8009144d06d605a827d001a002431b8b59065632140a68c770036140c246869b299502d613e800d001202d41c681b50a72002488c81df0fa61fc42af855d08ee13ac1b2856083bf501c0dac00922322d840ef901f027644340de814d036a2d6c2778d5502160c94229808705f10e365ac8cab16fd0d96049813b033a0654192844a818b04ec6c881b5221a0f64062815c84fb0ef429c827d071a0024240836f06ca501c3e5901f037e037c0de814d203613ac19593930e2e190c45944818a7232b43e587d3203e1fc40de855f029a11dc4568a48848b4f4443241b58276140c24681b5221a065c0ca834d018a021c122442588a64b721dec27d001a002405a838d223a364488483bd1956292a1dec36f17be0caca098c84871b09f4006813b0a0636448868049018a0fb40ae883686cb0dbc636427d801209f400d827f85e209fc17bc53929bd09f61b7800d0012404c17b827d055a04ec886901317ca0cac085815f04ea114c275889485ef00348098009085a14ec29c8c7717bd0a0e2778c6c84fb14ec4ca426181724a0a12cc36f292601fc1e387ca829714ec17b41058a12065205ad013001b003406f80b5020a052c9e9877e820b003406f81050a7a02d40df878d0f021d340458d8308ee0ef49768364820b02d40828a16825f143c0cd4105816a041203ac5eb00e902d605a800d01be06fc29e92f306e220e2085c15b025d02d600680df001202d40df901f0f96042c50840b5801a037c05a410b86de0e841958a14816b06fc80f87cb001203bc05a940715dd02d6a49940704d5003600680b5021614f40a5877f0f02406c40f855d09d629ac92587e300350626216801a821702d40068a16816b042c29e800d001202d451383bb0aba13ac516851509f6) (ReplayFast.packedGroup 6 0x2ae456c836d04b201fc54d84ed03722b3a013c02303d6005403c800b0c2a018c0558abb15ca09540138a9d08ee06e456840ab83d6008c03180150c2a017c03c825901562b0454a83730c5e11dc0dc8ab68157005430a802300be07ac031825900160db403f81b103d6005400581b91b0d018e00a861500be002c1358aad15660db403182611525018e2a68015019e1f9c67f8133004a06e40f080fd03862aa403684771af611ba011c1eb0a9e005403c86150046074c0558aab1572018c56e40ab802a072403c86150a72039467082590b8a2a841b680cf0fce00943178477038602ac56a40e58a7200540e4861504d622f4558836d08f6349c17a874d215a4294633881d103e208c33486450c8e19b480f83c7037a039413a4023802a1854011813d958a184c04c402383d6005403c800b0c2a04f45568abb027e23641b685390c5e11dc56881b9153a524c11783490f96407c80d87bf037a06fc38b871905660ac402d8022827b005403c8615027a31dc55c413d83d6005400586150a7204f412c81f5036207720fac54f0aae033c31982eb0fce4764134413d802a002c30a813d04d507ae00a8079001618540f58ac715162aec05b813e83d700540efc0c10859077603c826b04b22a520eac00b0c2a2b8c09f88f515c9074e5628aa719c22b2a0e4c00b0c2a2ab45718ce1027d06c663b8a9c827b2ab463b8aa6820b01a408040c7832e066c04381d080eb190ca6a8278802b01d42f280148117046c082402f85aa08aa00ac00129de031c03a80150002155c396802f04d604f4010808b0c522f1a045c53d06e20ab403f875117d620e45f18391097100be063813d005e01d40d881c919c2005429e808a839318a460041b1a5da2e7a017c01506ee05aca03832b046e1f2c3e68c850f0200ba09ec5950029031e00094ef002a01d41fb813d018e06c42ca80210b7a2f340be8bc4836304f406380150b2a008400a80750a7a0ab43148be4818f04f400a80750126031c29e842d25da300c4c8841c827b01d400086330a960a1c68a86bf0472093c9b040c78656239a056c2a30f9901d600094ef00ea02b40e4813d0002005411a835b0732424c99580c70f9607ec0fc847b0a22476c5f69407179d04f600080150a7a2fcc1568c1d027a06c20e4c00129de02b403a80150a7a10b401081b10a7a10b4010827d06ee0724a8487510c2107265cd8ba70656182a0d8cbf317aa02dc60740c78a7a1a2a056c0ad09ee005429e8001119a157205dc54b096612b425740ad821201d400a853d02d613dc2ae881d103e406c3c093cd25e6492c010802f04d6031c66b8bca805f406c80f853d06ee264ca6d81c9014200cc08f802e80eb0004098800129de02b403a80150a7a10b401080bb17860ab45eb40bb8a7a10b405d8bf51306107205dc53d055a02dc6084075815a005429e816b085a008403a8bc304d625940e98bce80eb000429e842d00ea13ac05d832b016e10840d88c0a81770d6c5f7854b091a34540fa89d5076a0d8c23240b78a7a10b41b8832b280e4ecc4718c8528a609d43e580b70176047c02d914d03921dd2056c001026202b4084d4ef0001031e135853d06e218bc03f847709da008430140ad815a13dc13580150a7a1574216881d0042332c3ac825b178d02b600a84f700eb0ddc29e816b0aba207440f901f20361e044c994db0066047c0df81bd09120284017c0ad005d0056000812b021200040498103019a031c0ea81df1a96037c00a93571661005629c8109000200540498103019a031c0ea81df046604c46a580df00ea53bc58f924b10fa1e440dd814d03d501d611d92f303ba01d211dc36d046f0caca2941eb8a1e0932084c1eb000200540988b270a7210b45948b0329de2c6c943823702121f2a0f5c1eb291a000400a8131160a08dca778b1c846f0a7c19a8edb29ee3b4c06f875283d7000400a813103d611dc29c800109ee156440e875520361c5c36494ef278a2c7a0f5c47703d611dc29c84f70e81083619e820c83eb18cc14241eb84d6522c1e24015800253bc00a41e1804a16ba0efc4950cb907762778020802b000484780151646077c0ee8b0083bf000458e88cd1a4d07766708b1c804f14ec1b6874d215a157c139881f10521ed481187d526460b1c1d04015804e005417e836d06560a0c13a8b3b09ee18a45964027802a0774a3b80270029077601381dd08f6052c59b41dd86da0aac856402786da07740138751160907763d1800081cb016c26281550da21f1422280e50ebe1cec4a887350f6a0f2c0f082c70b55005600a8323162e2cd429c81dd085a008200ac0150a7211ec0ef950904d5077e693881d212600020a5c3730a76236c0a5862106bd00562b381df002a3384135401583be14e423d874d01be005400041dfa6222c420eec13d0001075611d823301a502660058098836b0df4173417f87020da20afc35d05c100ae015801e827f002c21e412984ca077208eccc90781030630a84e280bf27e400f405584d62e52010c2c10041001e1608006804b031c11b40198a9a1f22006c3530e1500060048001001a4afc01283bd0032015451a805f02fa407c80d8a2720a621bc81187f10251017e000800d257e006450840558002003495f8019077a00940048b7f16b2203c838894900350066006847f0002003495f83bd004a))))) (q (q (q (ReplayFast.packedGroup 6 0x4d221a4c00110810c8e00088a4860f000452042fd80022d3a17cc001155d0bde0008bc085eb00044a942f1800227aa175c00114f10b9e0008c3085c3000461342db80022d0216bc001138d0b560008a6c859f000424242c780022e02161c00118250ad60008b388567000460f42b180022ffa156c00118550a8e0008c2c852f000456442958002301a149c00117f10a1e0008bf0850b00046024283800225d213fc00116b909f60008bda84f3000455e427580022f82139c001179109c60008be884d70004573426580022a32130c00115d1096e0008ad284b30004518425580022e22126c00116f508fe0008b68847700045c3423980022be211bc001164108ce0008b2a84570004599420380022c520fac001143d07be000848283d7000450541df800229ea0eec001176507560008b0883a700045dc41c980022efa0e1c001174106e60008c248367000459f41b18002306a0ccc001136506260008c0c82fb0004532417380022f4a0acc0011755052e0008b728263000409e8abf17ce4dbc098413f92be21dc3c687170f3606f209ec001245e2f9a098d18b17c5042637486e311b902ee36180ba81fb1c9c8fe872481e7029407b93fc81e31524819801681cb000460380f101ca13fc60140e581ca4dbc56640f1800215c460340e5800248bc60340cf8df61bf401640c180da0fd205ec45f09a102e6000801916422f2400e8bff00024f2460340b78f72092a056c0930bf502ae39392748133150c1b890c3190a02b43e54019803248bc04c800118ee2ce48308c2c813300040b58be112ea2fa458a86cf249621dc43e87810f220dfc2a181992435025606981028033000492c801c802f006400b85330035006680980170036142409d848d0032447a03cc00116d2075c5e4407580020cd41978bc880c7000452d8a310536290202fc001058501663448a72802f35b49168001149e4afc63b8001002e404c0008c77180d00ae0008a4e802f0de4358935102f10056000907e8013000452d400781de0162000c001001201e400392b10aae43dc106400b842a0d9c1064001802e0004031853d085a0052000c0010c2a017a000c0170016000427781728017000427780148003005c000802b001614f422d853d0aba207c3c09301141d002e005853b08b5002e005802b00021854548402b821201d40158095064e22aa04ac53d0aba207c3c09301140500ae015807580ea00541788cc480eb000400a8c770016203c5924001800214f41bb855d103e1e044c994db0066047c2ae881d000e09bc0ac40018002002c1ce402b80161854060802b15090006003800100c634c400080070a7a331440f8781132602cc45f881d046a0e441cc854b0aae1cb4386907d0d7218b40fd829680c7001c0008d31002a002c218402b86da002c13a83290525002e30a800a80430e3c0cf8c410cb608d41cc896d20d607ec079820304cd002e00b800b004201e403180948043002c01080148017005c005805f257e155c000801527e6207446b82f71495002e00b82c1000e002c00d802b1106000403a402b8016006c04c92bf0056164a04cc00b003631dc52e8a5708f6164a00ac001002a1f3a03dc3310179001e00b8095000e008685e842c800f025403d8007004201d404ac00b003501d630a8613140d008600092bf0f9e528401085390a590086000842d0f9d001e00380750042184c537400780ea001c010926d10fa1fc403c9311217a537a03fc0f1003501ee247842c80eb002c00d80750bb6164a03ac0750c2a28346708a0680eb01d403d92bf091d01ee005818880eb002c00d827f14ba295c6708a388017002c04a800080c728044078a0e80bf0a54500405da22a47b40d9402782ba4b1c014402382ce03bc32d846f1a961e6200bc017002a009c011800b0c2a01e455d8ae500be0174838886f0bfa1fc4119858880bb002c30a807915762b9446c841d1515009e01180150c2a017c2164023802e009c01180150016185402e813f15c614e4693847b1046327c3a4885f1539017600a807900461854216853901822ae456e923b03e21a5c54d405980ba44fa013c023002a07240118015001610b436784ef0992486c1ee80df000a12ac2374023802e4ebc00a86150046002c55680791576005c38f838727c601ec54e4023802a005c38f83952106077a00bc0150c2a04f400a8079001618540318027002a01e430a8059002e2afc0a58ac0802f016400a8615004e017c011836d03aa01d4239814b1152005c432407586da20ea02cc0150c2a009c02f802300f2002c02c8abb15820dcc03a8017124a2a5202cc0150c2a009c011826f0016016446c8ae50ae601fc1528a9c80ff0054005861500fe0b5c545407fa12605f202cc027004601d41b680150c2a017c00581b1002e1f2c02c40758262008a013c01500f2002c30a802700c72ae463b8ad8804f008c00a80790016185429c80270b5214e400a800b0c2a0db40318ae31a4e0bd440e90931539018e1b68539002e14e44484017878e005c13a4027804608fc29c801500f2002c30a85a9002a002c30a8613016e2a2a011c0150c2a008c02f81eb00f2009c5628099156a2a9c566837900c62a5c05c81ee80c7153400a8615158a002c67f81b90fce2b0c099847703c201d48524027802a1854011805f03d601e400580271556) (ReplayFast.packedGroup 6 0x7ce0a981f285b3075c6c785771f110a2e58b8a8304862c4a0f4c1e9222a09160208102816b1614894406980d202d40dbc39925be0ec205ac069083640641de923f02f501a637f80690cc61c92034c09f0dfe0c9480c8069036604c409486b106f20d7411d8355037242e429f886d05b21ea40db8347254501a604f8069067e02d41328153048902d60a6831a80d302d406f828b00d20c6e0fc85fc80d3040403485fc8517027c19f83252032099410181f3048b270415a40b5813e406405a81f90bfa080c0dd878d2046436c83841f983f203ac1e240b58612059a04fc09f0169086e1228c86813f027c870834d07060e6418d828b04360e646948553020203fc3eb803d015211b42cc910684370e641e890e1070640641cc834d06360a2c07c86870436403223bc39924a111ce138827f04061a8c13e43c5873213921d2c29506660b9c239829505ce0aac19981df074a1f2c84983c488e725fc17b445b9822186c5bb445782e61ac40d8444586a64e9221fc123065210fa20fc36f083d10fe471843d8a820b52200c01d080110b60008ee6864f0c9c13c40d386fe5144069442b8d86029a203c97f0c15097e325926d269e30ec12f887687d30d0c053c389014d01c664980708657142c3ef42c98b760f3a114cb2305922cea0dcc3e917f64064195801f037210ac0a98c2109fe06e41f48bfb08560cac00f8153184208a461485510ad508a6195801f085606e40a68153184204c435883310452101c60742298656007c0dc815304523082215c3e917f604c421581b90e4230a4195801f066207cc8c58c20885706e40de879110fa492c94d8c2087d306e41f4832b003e4dbc27f8c2087d306e49558b350656007c1f48c4b18410fa6195801f102a1f6a195c3e902620cac9888c28865710ac5fd81b907d204c49688b350dfe1c9c195442b83720fa409892d1166a4b0c28b8c2887d30b040dc83e917f64b0c6148131139e4afc59a83eda79210721f4c1b902f20fa459a8549059248cc61043e9826206940dc80190a0e41848a38c288657050416081b90a1a15141b8816b01b247e41a08c2885934dbc00f936f245e06cc135801d05ce0b2466481b907aa08ea164c01d07361cbc09dc13100c300741738373289e04ec96e81b906aa18f411d8e8b01664a0c249886d068e0b2403042eb803a0b9a0bcc42b141a0cac0bc92bf144105e62158a0d05d60cac1f4817900364f249618a7c82f310ac50682eb06560fb40bc929a865710ac50683e905d629741b6842d14420cac63b8c850842006c0a686c90aa244d2216c42b141a0fa41608016885710b400d815307d210ac53e833103e510b62158a7d05d6123427f82eb0aa20fa4699886520e214fc537442b87d210b42158a5d065210f49bc801a887b0bac27f82eb0aa210ac52e83e912d6501a21cc399137910ae215801b07d20cc49bc842d8236048c9668a20885705bc17543ed8aa2141c2b543e982620fa452e842b14fa145c1f6442b85d6105e39080d887d30bac1f48a2106e20cd42108c850d921b3c0a6895d00350fa6175813125a2283420b8a7d0d860fa220bc2eb26de23dc00d440789fa217495343e985d604c49688a0d26de0fa21f6cd6d14410fa6430801a82f329f42a1837f05d61c9c09f801b02f210ac9b786a70262202c50643dd85560f2e153823e81a7185c06943418a86148c259834124f10f1e12a801d04b10f1600e83138c7a1cac11cc3551e6d07ce36784f5062505ee0f9817b14fe0edc11c417b82f608e49b78af70453141445a417b82f64dbc57b417b82f613fc11c41f38aa608e20bdcaf309fa07cc578817b15f608e49b78af70aa215ac57a8afd0c7a185c79141f3866e0f1c577936f15ee0f1457d897f15da0e642f4897305561f2c3e8901f20361e7c0de8717029a1b244f2877703e608a457943c5a6de2bdc11c84ff07890f1e194836d0472225c2898c8515ee1f2c0a6901b12c10f160bd8af104720cdc1e2946722ae0e8457b8c7d0f950f160b582390e3a29fc11c936f25362bda0bdc17b04710ef60d98d8f04050ed600281a18d9e006a0bac37b0f56095a0b7c721253505a67518fdf02de3a22033c3bd06c606841a8839700ce2d4c07587e102ea0eac0228049003e01c40b48309051e148429792fb096213fc1e24071995e30dc0b68cc080cf0d441cb83ab10660cec1da800f00e2019c0f48c42878b196c2fd820f19d50ef619f83bc87831c8c90043bd872e0d441d543b582ea149c1b18351030a18341338c8a84a307ac01581df0d6201ea09cc2b7256604e4664838b04a10c5619a800882c3096464882d482bb05ac1a9415ba5060a4a096c01d0e5d04ae2d885b70d25034e1bf87e50c4e181c4328033203e0c5201cd4ef02ba04ac05c816100720094080810301da034c096815b03250e76397836885c7211c8c781c682c30094085806e82bb00e401280c7007200940b0815d011a0b8a01cd4ef025600e419e80b8871f08d466f438d928e296433786772009017e00e805e8073058c01c43698bf6083c798403980720094281819506d20fc40e843698a06279a01cc0250126021c03791270071031e28180c686cf0d3499c40a387321b5c28040018002028a00ec0010039007e000801e86cb000421f435f80020fa2107c001041d0d760008f4686ab000487243538002)) (q (ReplayFast.packedGroup 6 0x6ca02cc387013e4c6c2f4872102d6016400e80b11da64624150830681631c8400e860d030a18d438f8387074e02c4150830702224caa058c60d1dba03d47c18d4d123e0c1a04fc721003a1c7c1c3870902f217a49db8235060e192c05840678afa227a003c3970006033c418918901f2001c04f94fb00ce40640f4918b02ce04a435881fb1715059e2c29164825304a4640817a82530cbc7b381d717164f245c140cf80ce0c2c1c7833f064a000c07c8007013e0e5ca7d80670d9204a40bd8167019e2e2a0b3c6b120a6216443784eb0e9615bc391892d154104a604f81290d620cfc192800301f2001c80c801f019e06e40b382d88253027c1ba800301f2019c003839729f61b2409480cf0372069c5a14129867e000c1cb94fb019e2baa07cc397000603e40948007013e53ec03386c903e606da073c2a703ae039a0f9c663231218f419881f3166e05ec2ad82a71f5907ce091839707560dac8c4820b1da615041538b7e834f048c2a0820a81f3001c094833f003e0c941cb800329f6019c36485e901f207cc2a8871710f21d1c37a84fd0c822cba07cc129067e007c033830b0cc6027c1cb800329f61b2480c837702461c5c105887724364cac2a0878101be18f45bf81a701f23342105c717277e21da0fcc5e9065e1bc2094c09f000604a419881b7a45e007a094c0670d9204a404f41678246221a094c7170d6221e43a3922a800f001c00184ff2555001e03386c90e2e21e43a3887700ce000c0cf8385072e34a41858167045a0c940949019288a027c36492ab000e06dc27587b505a61bca0dbc3971a520c940948003070a4064a22809f00ce1b24955800709d60b2c3794167872e0a3c2349176813f40640b38131013e0e5c00194fb036e2c6495f8d290252152431e8361003e0c945b085e9054e07e47e3890f0bf506de80c816702620e5c0018067036e34a419285e904161b2443c87470dea13ac95541b7813e40640b38131072e17a40db9189075605ec1a78619054e4a5444041b7a032059c09885e900ce1b2404f80030e2e21e43a38325067e0a2c37a8a830aa213f43208b0e82cf000c41880cf80ce0c2c0019019072e232439180cf03d2462c0db856f0bae092436c84350afa214a04fc0670d924064001839729f6059c185809f0e2e406c90d80df051a0d3c1e082390261027e0b3833f00060e5ca7d9019013e08d454a82310445027e03381670616027a0b3c003072e53ec03386c9203246241d5883106d604c40b3821b16c21c5c43b90231b922d6210dc131054e17a40778d4b0979059e80c8003106204c48c4839729f6019c364821b1582059c54a421ba032000c4188131072e0eac1a7918929f6086c118940d04731dfc4328d8320862f7a118c13f16c1086e80c91890436088e9b78b5a84374064001883102620e5ca7d80670d92088c6538be50c32086a111c7912665000e0e7800300ce1b2480c822304061c5c43b9023279e064a111c1cf0006019c3648223190608aa111c0032842219480d820ba63e019a0e7c4f9039d064e0c9827e839f406402f4193a50609f20b3c8cb20850166197833904f1000e80c801d04e20e5c001834f0706095402c8697244a0b9a04fc39724ed01660018383003a406413880671d3e47b489883c3062e0c2c0c98261065a15fa001c01d013e0b6c80c827100ce0e5c72483ab0762098418583010246059c001805907862064859913080b33a7c2d9823500b245720b3c397076209c41bb86c9217e174462a93d904aa334411881a6813f406400e827100ce0e5c1c28d2902525114185816704aa0b9c31e835507e5019e80c80eb003a019c138820b05ce027c16d83850252511431e835507e6095204fc0eb003a019c105809f067e098480c822304aa0e0c11a84770a22073a111c2e704e20c9415381d705d20b82105c0eb013e0074033833f04c24064138832504160b6c09193790445082e075801d00ce027c19f8261203209c41c28129288a09540eb820b04472704151420b864a054c36780371eb63a7410583091e9907ee0eb800683f3090c5f241f384862cf20e7c38f022308d40068302820b3f1c3338fc8819f0e5c06740eb9caa027c19f80ef01fe04044c780eb020a07e2067c3c10e461a3c1a7856f0d2216b4147850b03f617e2057c6b108961c0a034c5470039019e077809f00d202bc1cc86eb013e01a40578111078a07e419f90190732019c1d8834f23fe19540678c8720621834353869f11fa040434985f11069019e80c809f00d202bc08883c503f607e40d2833f0732019c3f540cf803e150c0d286ff10de1d2c6c5847280cf0ea407c81a50d0a1a1c07f810100ce02cc01e82890136033c1eb85c10d4e470a088d01907320c2414685cd05220d3c07c92010d0e42fa057d019067e1bfc39280af0222007a0dbc2231d3e1c4a088c6ff1dce044475e835d27ee0a9c13f4111a0da08e2057c6ff2811019e0d180670fad01a680c809f064a0cfc03481b70e46044416c918b05161ac40f981cf0bd202ba0f9c0692316151480c809f064a0cfc0db872302220b6435881f30bd20c6c37b84eb01b90c6e42b902328022cc216ccb17151e462c0f98b3a822301a40db87230dfe03f42fe918b175a07e40888100836f01a404f833f064a406420d923f02f606dc1dd82d925360a2a16cd29b05b1) (q (ReplayFast.packedGroup 6 0x1e3443b812101c2360c3c48871250606f40a6924b0e2e1b244ae8c17255232b45f7412182261e340de814d0f9a21dc09d815502420574120815082ab0f54369871682771e340de814d10ee35b409d81550c460f541be928302861c5c43686c90f5225745f780071c122ea405992da82ab1f343c6887702422f5c60e940724462fd209dc6ff02420552089c7812046360c070928302c2407c3e5811302de35b4809801f02ce4dbc09d801c831f4aa400e416f82de05f20a2c1450df201fc34d85550892277ca6c416f82c2407c3e587811b060384811928302261e4443e924b0e2e006c364826c82cf0dbc81a83a082a306c42a6819f1ada2f5ca038bf5070a38248fe92bf216e046c00f80a906624de460b8551091a252a089c1b10f4e35b45eb8375280e2fd40a88e090166044a0b0d02325061e046c180e102c206c48c58c17194e48b400f416181ea1e046c180e102aa05f40aec155037a0534809801f194e006c2a884ff0d3648f20aac1bd029a00744788d6d202604c456a833106ea329c60a855109fe25742b586c905022fca07ad0232506049c3c08d8301c2408c941812110fe1f54a7a861b02aa0a742f480f482ab0544809801f26de055452a816f0035055609480070e424a6c5d44151975e2fd40038a68829f404c00f936f02774aa4094d18b17dd049e0d8801d02f904860de814d037e037c93687190e2e492c32186c9023e06c4161869b22e5047e4ae8ba929aa416a073c33506b641040cf86b501c102861a6834b2a0902668b08bd080bb0cd41cd811f0036305c16189ad0a8a00cc0738099249235b49168bd100ba0d0c834403386e60e843e5901b0e32407c0df8c850f9a408c3c093550a86321c8189061186a167c3548033084213c40a8814f01421b342ff8978823f0cd4367811f03620dcc140411f8d9e0cd41408373207e412c9248a6882230ccc196827281c308cc0738b2f02221c74596872101c22c6a088c23301ce2cbc0888b1b25862a1c08f936f1651047e94d8232822304441198b0f18ee4a6c594411181ce036459740e782222ca40738b1b0dfe08cc925936f0d9e21f45438791067e06f4002814d0a1a066c0cb832102822c3c0b386b11e4a13047864011802218f46288e348223462c11940e78466462c37f903f1652038e3678335050103862fd813a81332ca49248b70810b543c1ed405ba6aa2f5a02cc05b03aa414c437874b00b224b417c405980b2016c0ea905310ca406c1ca833f1c920d349e4871702ba074a02dc30700b21ac40ee853f20e221ac3de854d289e213c47f82fc80b3070c4f8853f03b900be04284bb00b200bc0fa832300b600ac20e81df013209641c388890055026602c802f0439021602c802f03ea006c042802b2792077c1c3936f1bbe07aa042c51701b2077a02dc059005e32a202cc1f500b2006c18a8787001101660fa800906e20c5419190c308424e4c64287cb0f9a1b2c366901f0f0206fc02d805903be418402b83af115e02649aa85ff0d5e02840a7812112f1016618a800903ea0dc4642814d08421b2401780d90056155489a843f03d500be0178729005e07d402c80850056235c1838161001102160fa802f062a00241b883a10f9a1e043e5901b203e0c8c02c8307249606f40df805b01c2047c47982d480b30e640fa802f062a00241b883a10f96503411a8110805f07d40178307203200ac042801b031e017c39285e901c607ac091805904b21a5c15391ed0899038e015818f00be17a41978725067e4f443bf848d0a06038c21e848681c7038c015408589760e54160818f00be1c9492586cf26de0e1c2a5887910fa486c0f5832f0bd21d1c3c880df067e1bd437881bd09821a9c388860d097e061404290f101c7039c12c40859f063f8c7ed806708c60f4a017c1f5025200ac0c7805f064649b4325887710f221f461d934f0f021e743a3879101c603840d58ca70d9e05540d381270e621d3c0d98085065e17a4150802f03f106ce36782dd05a216820d3d26d10ee1e041bb81a6835707d41bb8323023e069e21e81aa823f049c08f81231351063e191871f07da077a094c1f5025205e438f851703bd04a60fa8663056e0cec13783950e4a192c1df934f0f4e053418c831d0bbe4b94094910b19e505760b191e8827717a41558edc8273406400a412986760e0415b86f925ca036436187d905e608b412e825906f60a7411340c38a86030c12f411184b207d40048d1105a903e61b28292819f0bdc12a82db05c20a640eb82e881630a5411b82930d4608fa04fc37306fa08fa030c37d03b2187c129405f82f2027c098805f050a0db400e8061019e09aa030c0b10366017c04f8131003a0a14397806081630bac02f8285013e4184098405f813e017c0bc409f82f2027c05881b3027204a2058c17920320a1417582b7013e02c408880f904d606f40df87170e320534364818f239607241a5827b19b232e2094c0b104d503e60bc82eb10ee406c07c411182f20bac3c6901f01f3336417683890475033e1428329013e1cac3638fb105fe072204fc09f050a0bc40bc801d05d61cac058826b067a04c409d8019036612ec20e40b182f20074058409f867e09ac0bc801d013d02c6173809f050a0dcc397815d06d2455c1d082ad0eee1f2a04fc09f02621c94654409f85ce1c941ca908327ee) (ReplayFast.packedGroup 6 0x5612c801100c60044004802b005e005c0f58329060e31743e5901b002a077c630801b028a4b3200ac011001200ac017801703d60ca4183892905a9004600a830700420964015801103be08bc0eb8299043e0b52008c01118ae017a010c01100be00bc015880103be0084838805b8a7e0b52010c865203600bc008805f100253bc128801b0056077c1bc81eb13860b54001853f09fa02ba00ac01100be00bc00a802104b10056017854d0022017c017802b002a1c7c0ef86b1257e07ac427811b07c21ef44358d7705a9005620d802e8023198c00a83c9005600bc95f81eb06621c940088243006f022467f854d033e006c03f848d0d3632f42aa844913be13a4315859c802300bc3318015079200ac95f81eb066215341c285e9006e4e0c03f400b896e194464740038016000c143805b01c200445fa8099027e2fba04cc00b00060a1c0088bf51306016c07083ed17860dfc9b78ac30a8a14340a08341076d0046001800b01320a1a001c003255202ec008805b01c202ac4968d8b0a823042055c0ab00062f5c2a28a49000e2e3c88d80ab12ca000c02d80e10e46030c5ea40ab99520cec1ca805b01c2145c00187211822000c390801100b603846c1905f16ed004600180ab0efe406c80f801101a62adc0de8717194e0534364895d17a1034e001841701a602ec055877f203e1e04001805b01c2329c09f83bf17a1034e0558781077e2f5a05dc011003d02ae05580030f061db405d92a90022016c0708ad7182e13d40a9873c8157034c3c488710f0a1ea43bf901b203e000c02d80e101e21c848298c1d037e1c5c38c926d01be1b243218baf21e203ac62880ab03b62dda078d29b0005034e02d80e1278e0e5463d877f203e004456b80030e46329c94d8c1681771e24438805b20a60382001c0031952004412d805b01c205cc9fb81268007000c008825b00b6038438f81b127ee05cc3bd80030022096c38f81b100b603849fb83bf02e5000e02f805b01c206640be801d0362000c0618158802350e405d87230e4203c400880d329de2dda069c05b01c2145c06989b907da04f2078c05b01c2269c60883ed0a2e2f3a008c24101e202ac02d80e10d46004468f8007175d03c602d858101c102ee02d80e1031253bc0a5858d0d4606c202dc0bb00b603c400f8121231602ea02dc0f50016016c5f98bed017649245b1927d17ea0f5409440f58176488c07a805b14cd03d602d80bb249203d45ba8113181d03d691180bb82fa0624a2780ba80b735b407a817300160a1c0c4811f00b621940be81cf203649b40ac411f8c2e049a02dc0f503124a4c0d8801d00b504360868f1681eb03d40928d6d023e04ec9419401149249245ab411f90ca406c80f924b037a06fc93687190e2e053406f86430d92047a092c12514d23044924811316ed04ee6b69293179d0496005814e813302645f640f581ea4a7c390800b17da186c5b1924914a903d6055924914d2185c53040d99dce19cc79840ab88b6185c30c8b6e80bb143400f400b8156002c02e8a2b02862982055c0ab01b1002e055805d027629a41b9800b01ea281428987cb20360ca444b87170e6e321207ac00b00ba02ac534908f20c20382005c13b00ba292409292d101c20e240558a6906e603d40bc839b056e0cf466c800b28ea49c2092c05d149202ac5348899140a35b419b803301c102ae05580f58556198c2fd92f081b329a402ec05d01b203d40a3812516dd051e0a380d906e2139c02e414780ba03641b88751174e049619a840681eb03d402e94f50f96406c925901f01b216fc09d8c0b0aa606fc092871881eb0174a7a87cb2036492c06c85bf027613fc60540d9827606dc09d80e102a24b3406c84ff255604ea06cc13b249201741cd814701b20dbca7a91610f961f34605901f01e905460a8805d0cc623120a8c13b253e038202ec0ab0276462c02e40ab815649f409d40ab827602ac60e815115aa4dbc95241518276151c9198c1518ee4c4409840ab82760e6c37f80ab06e61bfc09d839b15aa1c9c8b0929b182904ee0be813b029600740d88373066a0e843e690232506062209dc039003a06c41b9819907360d4c01983a101c21f346b6902302e641c429f81888177044c0a5409980b6044c95480bb01320b0406c924901c248bc00f936f09a62fba04cc11300b64aa405d809917862fbc9b780e7a622007a04cc11300b6054407092a90176206c38e80992622007c6258337080e305204cc0e106e2006404c801e8177154424684ff1a661dfc3e580e7017604ec0708151a49235b45ab413b917623cc861801f02360c9443a40bb96c62f0c1c880ba81cf13fc24685511a661f2c25d9407025103665b18b5718ee2dc202dc13b01ce05f402d801f0242154424684ff1a661dfc06c413b81ce05f4534853f00b6007c0908551091a13fc09f8d3301c221948388d6d1491036639080d907f603842a08d8b149104869b7801a80b74afc28692c3067e03842a081210036492c43b887d0f021e440de814d032e046c0a094db00b5048609f8a6881cf05f407387630f964a1c52a40e79476044c0908a2b1492039c52a412182fa1d8c3e5940714a9044e090817d0242044c3e6801d03620df494186a310d603843de813b050e0cd41d0413b8a9a00746b6884f257e05cc22b811b07c2096a090c1130f9a)))) (q (q (ReplayFast.packedGroup 6 0x1e049aa8c35048e1efc08386990f621fec0f78ed881af002400a80e10a8600cc1b880f90efe1f2c43293552132430c818870502360c9435380d724ce0d2c1aa9225019903e62aa8009203e406c0df871901be1a92070c033002a095448482e0819309c41308329024d00ce0648033006e0e6411a80090072489400f805f0222030c00a85431a4a0382019c015001200e400f8333001a0bd401982f6801b08d41cc800901de489423b9457051a003428891da819300541b880f905c215040648009293200e4059826101fe037c199812681f30054120872901f2002401c835318f2015c22a8f1e82b7017c39782ab288d007600e815b0529049e81090c280f7455c1514015824e05ec004803900f6099411b801d05b60dcc199884922ae00543e582b50c86407c8498177037e0c3c0ea417386aa3f3a093c07b046e0a9403d8063259501ee03182db0012001c03d817302f501eea7782650012406419c82030d62436c03d9071056a2194435901f20361d1c38b87190d92190c97585310a22070409381490ded05ce80c81d5040609040f4834482e33ed47dc81371c3504d67828ef9026a3c52044c073011105be1a5915481f303e414941678ed621220a5ceeb1dda04f46f440559e2a052c77c4037806e01520b0c01d0e5e3d7207cc15f02c2059411582d701f10596a27800882c3057c170802b0011057e0b0815f003d0586917824c82bf4dbc5bc918b049903ee2ec846707ea537407d40cf84e20cb4067415da57e007a087c10f0f41027e00e82f705c20dbc1cd809f195a0cd408e87cb0fa2007c80f901b0f3e35e41518777037e1c6401081271d6d056692582b081f30cd4019409f803a027c072904f05b5027e04f92830c4621b443887a90faa32b40e180f925b504960928178816b02d40c88570816b02d40498008816b02d4004415780ce214a05ac01d067e0cf40c8818b0e52049c00e8f31016a33b20aac4532219054e1fb82ce82a30fdc1f2414f87ee0f7a001c4130005052e20a8002829313f40014147881e000a0a2c40d0005050e2798002827f1024001413d880a000a09dc403000504de1ff8002826b0ff4001413187f2000a094c4190005049e2f68002824b179c001412180c61cba08fc16b1225044e2ea91e2820b016c21740f580b65302078c53f079903ae205800281c309f417d8202819b0a9414f82fc81870e94130409982ca04d2047c38d14b2041452c866b0ce23f32044c5d300ff02f41fa4069866e081a028c33714ad0136021807e807f10cc2fd402b80560334028803f003a49ec00f92a9122607940264051807e0c94015801d019a49ec00f92a9061a244a01fc02b019a014401f810280a300ac06680510086040a028c01d072200ac066924f255249ec04c826906ce01a4028808f01120d0c22787092235026606682448113000c2fd8088809b0264026842a8133052402840899dd23bb42068eee810711e4001402b805603fc00e802b00d2020c08180dd01da154c320916c8107007495e80890e1218d403480830aa6493c37c809881130074015806901ba020c9278089017717ec03e4089820610d403ec2e5037201f476f8f170cee3caa03ec0e1018500ae00e85530c820074034808901ba03b428880f7072201f41e780830df200ac055c49908c900ae001801d07220f3c9278011239e17540158ed91bde08247614089815600741c8807d079e009403480dd020202ec0b89233011201bc0c3815f05c6046205dc01d015601f404185532552492492780bb0c82007c00185fb01d6030c15740eb8bc60abc07080eb1ce2103473740eb8262048c8c5822881c319c43398ed881873bf476e8f150cea11440dc40bb803a0e4403e86c3079d02be7758e4f1dda0d2476940ab803a01a41c8807d25c60f3a03ec01d2492183431a818500fa030c05580af01e600749278e5501761be400e855300d2037472a88430006020c070845d0bce3bf478483f91e29038600185e71dba187478a40af803a030c30681850106493c03486f91caa02ba069c465020101962fd80108057019401540c3803a01a488d86f900d200749278553010618d438480988177465409b85f2813318340c284b7017614ac0f080988113021c86f407d803a01a488d80c303c201f400e924f0c6a020c03486f90e1212dc2958088818701f4041806901561c2405dc491096d02ae95e801c8133109c108407d8df20074034924f010618340c280bb003e02ac08d81b901664aa492480dd09d608a42a081a90f061db404c807d0672060204cc11b0a8206a43c287f9030a154c08081e1022a14d42328443013211640328641000502ee0b880dd031a02be08085fb03c251b400840ab810600744498709253502662a084cf03510226154821081070e4400e8e5500ff216c16483da80c70074004405b80d2151c00440598072002201bc05905ed00be29b85430a82338c170402b9bd6101477b40218106000a00bc111064e0a5a00ad393046d004621d8c9d000500260048d6d005d002600a81df00220024015805b13e10056017801500220024015801703d61be444b8036802b0044004802b005e005c0f5832906da005401083a10f96406c80f81f10726153c37c8259033e1c640df864301be055c0eb81831d51008601781df0022002412c802b002e07ac194841f05a9) (q (ReplayFast.packedGroup 6 0xd415883d5052500d600c8293005a006411f81c3045e018c07281b5016a01e2017c06301ca0a4c06283d5056100b600c800900c600b46508015005e03943948cfb1dce3c7c10a81c304961ee4149402fa03200b602c8063006a059400a8009000e00dc1ca905f27f200bc00f802d1b161dfc80f901b037e1c6406f8643061e11ba016c063006e09c413e936f04ea12344b3802d00ae15d43a1402d80123b643dc865f10ee3b5438c89c3011a190c016405780c609c405b827c806b016400c82970032018c072827327ee059400a403382c60eb2016c85b2326023a00cc39b00c6008c394802d0d22190c00c835306e64e4a00cc019006a00ca00cc05707360024011801501c6006202bc009005a000c2848093280500d6004808702161092019c0090206040408580ed08a500b619a8033005a0e6c011837300c61ca400483a127261f3432190230d1e183402b8705002a14fc08e835e806700b41cd802306e600241a983a10f96407c80d81bf0e32037c32182b908dd00b61cd802306e6018c39486630066358c6b28fc3014602d41a9839f0f96406c063802d01923ee41f791430bf200d42d68fc514121a3a064c131027a3ed46a48e1a818f12ec1f381531f721fec860814f0b92172c38a40b58012000c0b1833d0759028e00480c70736028a019c0b5073600240318729091603346508032816b0e6c03180090e52122c14f80368147018c0a4409f82823b9a03dc76f001e464a011c063013e09c400480e5016a028c03d8039018a0a8c011817718c1031600480c5000501ee00480b500c6027c13880e504c201ec394848b05ee0bfc0a4407b80c6027c13880e50652056c03d40a380c6027c07280150146002400c80c78c52000a05ac06301ca017c39580c7006602d2063c0630e56027c02f806304e2056c00480e50ea200dc0778529016b0fac1e3409f80c602d406180630e52002403180b504c20394070936f0546122c650800900c60f1c0bb809e816b018c00480e5023a0382051c06304c209c400480c925d21692046c0430315020e63894c908dd01d6658802680df020c0bc40359f8603ac7da40278ad2000e0018063014602d40688039004e1ca42458312804f000c03180a300de02d4068808702c600d41ab8075004e49a203ac0b502c6031a013c003016a018c05180d100720c4c394806f011a021c07b8707104a01d4054802701b501d60b18003016a0c7c03180a300de0344043803506b20d6c2aa846d09b600b403a406f816a034401c8555056e0af4037844901d211b4189927f18e201d2051c003016a058c1ca80a30011034618a93a48007140c068816306b612343128555032a07440d18449093a000a068c163091a4f1431286d703360cfc3948475032a068c0e840a3810e001c0bd8e4880ef0cc407c405180ee292c0c8839b00ee292c0688a710146014407340a38146286c1b880090ed60e82068c33501a1028e03b8a4b00124b4400f819f066e034453886f901461f2c1d0836f145a493c820817912fe28f2051c07714960024968801f066e034453886f9056e4dbc00d838b033e407c80d81bd037e1c5c38c814d01be1b2432182bb02ce07b4622856d047a028c21c8429039a4c4c0824167a0361c6432187170d92407c0df80df037a053403b8a4b00124b4400f833701a229c49b7801b147a25fc44581790e3a132a068c167001101de00480770312295a03bc181003e01dc50d839527ee060c53840778302007c19880090a9238248fe811b26f2006c1ca8551091a060c53886b1032e05e427f8d3310aa21943808a2d01a201dc364922a832f1c8c8fb41818012143495f8a1b0302006c9e4896314e1064680c8a568317012408141898ed6501a0c1c38729f200220c0d18b001105f60108de31be2085c6f3407580ea1ca401b8fb104ee399a0bdc34d006905de12a829b05ed056e1b683790529052639480752875023e346808f00bd05061ee805e826b04d4705412b82563eca09bcfd71fb204dc70e41359f3a04dc7cf412b9c2a04dc7db41079bde04dc78240f982921ac436240d79bd604f477b40b1828e37ca04cce711ce604a46ee4085828e3bf202ac423094e02141fa403b80aa37ba001cf031e52000c6fb402d8a8a002401d805b005a475439480f907de0264348868f0b5a17e204cc03b01f2016c01691d50e52058c28c91350daa1354127812b02820c4201dc02d02c6146428d850309c100b607c851d0a3249fc0168c710132016c394803a8133316c26e895a8077016c01680f90a9a026401d8ca90d22119c1f880d719ee02c201dcc710ba617e42d989be805b04d40ad80f90d2600ec08381770dae1b54185802d0b7209220bbc5190a36137c24f812682b7056c08381770bf216cc0bd830b137d05ee08385190a3613a418489be82ef056c08380f900b6148428f851d0a32146c36b85cf09be13a434784a109460c1449582df014d056e02d872902b61b5c2ea895a82b70adc39485f907020ceca43413580b652a2093c135024e3bf40988f08824f051409d8ef6820f32a402d844481f3016c28f8725195203e402f85fb041e3f947e58353000208340ad83ca81f30cec1ce40cd819a070c14c823e81c7198c1cd80630582069401980d701c60a9407c40e386e6038c16340f9802a0dc417686a30a860e8c81b8c490f9a) (ReplayFast.packedGroup 6 0x144400980290036006408a8465094e019200cc00301da004c00c80e90052144401b802306b60094235852b237100962488464803703dc13480590175004e00983b8803303b428880e90046000c1ad8029022e119400c85fb0022016401a817d003d006607b8269236e01640934003803a006c01c800300c600640309385024d000e00e801b007218340018025270a211426e807910d1009601c801d000600d404e8f051bde04fc223401d8d1200940938039003a009400f860d030a00b43448027003600dc011835b094e01642db8a3f00c6129424b85350c0a18fc053806907860c240a540258072008c00d802d003a135c1ad8025086e44b403a40258072006c00e868909ae4e142f08437012e0f0a00dc03900ba00e4004835b0072008c03780270d1200b403f816b003618340c281270f3201d4060806d22fa24ac012808108ca03fc13190be81031264248849b005201041f4831e80eb18340c2810101da119403a8491012a24aa00dc07f00de1a140168689004e00e409380870012006c3cc892f05220202043c35b0072008c03786890c1a061403f8127017a01bc344807f0072049c039835b004618340c2801b08ca13641094081947230e4522407f8c1a01bc0c2802d0d12009c01c803700460d6c25380590b6e454451f8063221a00d400484a5092e007c00d85350c0a18fc04c80a70862048c5238c3914a501be01c806f010228fc031800300fe3a5a040c06f00c2049a03fc1071bde3be42538e7102da0172037c06f0032000c43485d30bba183403c406f8072008c306835b00de01da03cc10d00963c5203bc0030bf6049478a407580e601fa037c18500ea01bc080407581da01fa037c0090181018e046885a80c31a242fd4055a33e168c0804039805e00e2018c26905ca25f40af401d80620072000c0550001017602e8000809b0134000405fa1a2000202cc32b0001015e208800080a7206c000404fa4fa000201fd18b000100e606e8000806f158c00040358a1a0002019c507000100c62a98000805f1514000402d8e3a0002013c7230001008e2b28000803b0edc0004019888200ac43440178686080200ac08d002100362858000801313fc000400380de0142000c033004600b40048017012200040118003001a09cc1bc805f0386514414940018006008c006805f00c60dcc0008751006d000601183730002003401690930222161a006d019000600240969019000610b4006802c8003007c004803900c6000c31e8355000200242008003028200060ae801f00020cfc00e4001801200e400080750031000619e8023000600240968015000205047d881091f95006605c8008802f00542a1837f0002000c02f80271e620364773866d1ad1000600180630e4a00642ea80031cba044c00082bf000600642ea8e5d00c605cc000800300be0a840bf80630012001c01b4001805e000c00480010062005c0968ef48063000401780190baa000c00483530bea04b47d881e70281000600080310582000c00c802700c600bc06185d5022617d472e85b1006a370c0a040358006017c7538fcf1f6a185c30c81f6800300642ea8309000651fc0138063005e030c02f950103fa31c4000830b00a600d47dc8fd31d423f5408985f51cba172c34a84c71d4e165c7e78151038a183c0404031868600be00c85d5000600242fd802f000e397401c8003001204b4031814102e500be01780190baa00c419f9187025d00c60018009025a0064089802f02d6175463891870bea000475085b102c2386c7dc8fb5043200c47d8830b1fa900d600c85d5000600042fb85b102e1006600c8035009e000c2fd801d007e10d41d991d10969013e00180350b6604840168867282210b201ac0330006018c39589be806700b40018063072a0e0c461402d8006018c392802d0006027a017c003015a0022016c0030271009e0018120803b000c1ec40198006018c392804e8007006480c802f0c1a00640168003003a00540318009000e00dc01a8472803b00b400c802f0c1a000c0318009000e00dc1ca838521065114342802710ca21b480d87a9003a492c2f782c6803b1834031803706fa1c3c96d400380c600240038037078e000c00a8385288a0072001c06304e20dd40048007006e08bc17080bf0a82000c00f8123035a0bbc0ba402f80c600640048007006e00b40178015006600d41e382e1017e150400180cf003d000e031837700120cfc00182a3249621dc3c09423035e046c16682c5033a050c0e54035a7ee007c19f8003006a0f8c9e482b2806b4f24163400380060022019c063005a00bc23940038066000a017c063003200240038037005a067c1c292bf288a007c00e802710ca21b480d87a9005e0a0c13f827d0e321c5c1be822f0532188c2e3864d0d961efc03082571f7e201c08780f0805f009c432901b203e00741a2824d0e32492c38b853f0c860b1c364808f0a62178c0e08076804f00740c99421068a093200ec06304e20d141e340198032007414b802d00c61ca40048ee726de0ac424580cc803b00b400c823f006a00bc00a802700c603942a1800900b202cc08080df003a2194437901f20361d2c0dd815901aa05340458002804f0024049802700ad01668bf800880af00748328158805f00b400c802f047d00d60168019047e018c072802f002a))) (q (ReplayFast.packedGroup 5 0x1c000800b00660042005c00d00a60094000882708d500060298027000e00040068035003e0054005804327aa0d0c08f802d007a470475781ff1f29002e006802f002a014c054852b000e0004001801b001e004c01e8047001644a42ea8cdc803735b402988270152000c06d801b1b86533404180f719b9006e02985b30bf21754a6680f7025604d41048dee802b001c0068126800f0004006805300060d6c01a801f004a002401784a5092e129c3ef808d23260f6c67c80230a6a02a40278007004e0d0c08f80671fc2012c7774007801a014c0018035011a33e425284a70fbe0d6c0178025092e0f6c01185350152013c8c98001003e0054080846f22ea001c1a1811f015e05a200ac053001a006a000c00d00a6000c1ad8025006a00240178045002a129424b84a70fbe02348c983db004614d40548001009e00fc026801b81ee118400d8018807f009c01f404f9ada485406d403f803e0d0c08f803e809b00d4006805300060054080808d013601ac1ed80450fbe008c000857b08de15e400387270cc205bc02640078af615e400386608003125c006835b005e00040694015808a00340298035002a013c07b809b00da0164a6685fa80b3026c0368126809f003402980030012040402c805508ce006c0274059801a016200ac045001a0024065803d002a015402cc0d70262051c6f64015801a014c001800f0026002400a801b01f6013e3468018808b003401a8cf9011a040c0208053000600c2021c343023e04da01fc08d23260f6c03380051dde04ec36d8fdc806703dc02f402d868608847d44029805237cc09e8f1680533c2c014802d01623892016c029028e3c5a014ceff0fbe00fc3cc807b0409000603680430001009601b80528047067c1a8836303c6099ca6e401b8056016c0818101014a006c253849b09520044039800a8037002401a810302020294015805b0df24b3406d94dd002a0fd401685790b06177402780ab031e10dc31d80f501424c6a000d1a10001006600c846f020201b401b847101fe02a401e8029038e000c00d80db0046007c019818d030e0fd408c9463194615e41a68d6a8047040407f803d08de01b40b5809a80370064237810100da00dc23880ff015200f4014813301f9006607680e90032006c01180350bf6049c046802501fa036a012c09b0205008e00d80ed006e008c1ad845f004a11943f08527005a00cc3cc8225217d00b6038801e804b006c011835b0a5e0094011835b0a5e022407680e9005200d40aa801f005a03cc023817c805b0234001807c80370064076916d01d203b40818045005204cc06d401981d203b4011800306b6) (q (ReplayFast.packedGroup 3 0xed40028003006a0034000809d0012055c01d8129010900160018035001a000404e80091bd6001c00281571be2051401d4007801200040d04003801a00d400f8021006a0034000809d186e000424b84a700a600dc006835b001e000c00680530002014401a809d000e0074014800b08aa376a007c02f033e44344f985350092429a001c0490005002e01a800d000202746f74007801a000403b4003892e00bc8df85348003009401a8009001a014c001800100aa1e6400384670d1a006402b92e50056005a003c10101fe01b44c74001801a00042fd8007024d0006003800d00a6000c01a8001020633e402080308003) (ReplayFast.packedGroup 0 0x1c80010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37051 : (runProg 6 (evenMask 217) (s37051,get4 s37051 0) p37051).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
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
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h20 h60 h63 h64 h80 h88 h91 h102 h103 h104 h106 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u84 := (R u20 Z989 20)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u15 Z1569 15) 29) 63)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s37051 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3697,(R Z7808 u104 104),(R u1 Z3 1)⟩,⟨(R u20 Z991 20),(R Z4738 u8 8),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1823,Z5739,Z1823,Z1823⟩,⟨(R u49 Z2694 49),(R Z6805 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z156,Z3923,Z156,Z156⟩,⟨(R Z1170 u31 31),Z4907,(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6062,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R Z2866 u64 64),Z7224,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4152,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1390 91),Z5104,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u106 Z2270 106),(R Z6354 u88 88),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7451 u16 16) u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z591 u16 16),Z4463,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1527 93),Z5494,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2510 113),Z6536,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3452,Z7552,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3760,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z1007 20),(R Z4764 u8 8),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1843,(R Z5803 u102 102),Z1843,Z1843⟩,⟨Z2753,(R Z6847 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z195 1),(R Z4025 u8 8),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 Z1208 20),Z4962,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u106 Z2174 106),Z6120,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u113 Z2928 113),(R (R Z7342 u64 64) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z470,Z4317,Z470,Z470⟩,⟨(R u91 Z1411 91),Z5143,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u109 Z2317 109),(R Z6404 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3306,(R (R Z7468 u16 16) u80 80),Z3306,Z3306⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4546,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z5537,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2528 49),Z6580,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3519,Z7618,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3817,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1095,(R Z4821 u8 8),Z1095,Z1095⟩,⟨(R Z1870 u104 104),Z5980,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2786 u102 102),(R Z7009 u104 104),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R Z269 u8 8),Z4069,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1307,Z4989,Z1307,Z1307⟩,⟨Z2198,(R (R Z6234 u16 16) u80 80),Z2198,Z2198⟩,⟨Z2990,(R (R Z7412 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨(R u106 Z501 106),Z4362,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1451,Z5185,Z1451,Z1451⟩,⟨(R u45 Z2338 45),(R Z6448 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3327,(R Z7489 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),(R Z4598 u102 102),(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5579,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2574,Z6644,Z2574,Z2574⟩,⟨Z3591,(R (R Z7663 u88 88) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3866,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1139,(R (R Z4859 u8 8) u102 102),Z1139,Z1139⟩,⟨(R u103 Z2019 103),Z6020,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2835 u127 127),(R Z7106 u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4103,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1342,Z5042,Z1342,Z1342⟩,⟨Z2237,(R (R Z6314 u16 16) u80 80),Z2237,Z2237⟩,⟨(R u60 Z3060 60),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z547,Z4426,Z547,Z547⟩,⟨(R u93 Z1495 93),Z5441,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z6488 u88 88),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3385,Z7515,Z3385,Z3385⟩⟩,⟨⟨Z903,Z4680,Z903,Z903⟩,⟨(R Z1787 u39 39),Z5638,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2617 113),Z6770,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3641,(R Z7709 u104 104),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3716,(R Z7842 u64 64),(R u1 Z14 1)⟩,⟨(R u20 Z995 20),(R Z4745 u8 8),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1828,Z5748,Z1828,Z1828⟩,⟨(R u113 Z2719 113),Z6809,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z174,(R Z3978 u8 8),Z174,Z174⟩,⟨Z1192,(R Z4912 u102 102),Z1192,Z1192⟩,⟨(R u45 Z2096 45),(R Z6072 u104 104),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2877,(R Z7266 u104 104),Z2877,Z2877⟩⟩,⟨⟨(R u1 Z415 1),Z4166,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u91 Z1394 91),Z5110,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2277,Z6362,Z2277,Z2277⟩,⟨Z3195,(R (R Z7455 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨Z601,(R Z4517 u102 102),Z601,Z601⟩,⟨(R u93 Z1531 93),Z5501,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2514 113),Z6544,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3458,(R Z7566 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z1014 20),(R Z4802 u8 8),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1852,(R Z5812 u102 102),Z1852,Z1852⟩,⟨Z2762,(R Z6873 u64 64),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z227 65),(R Z4032 u8 8),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1216,Z4969,Z1216,Z1216⟩,⟨(R u106 Z2178 106),Z6148,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u60 Z2947 60),(R (R Z7400 u16 16) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z483 u42 42),Z4332,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1425,Z5151,Z1425,Z1425⟩,⟨(R u109 Z2321 109),Z6412,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R (R Z7473 u16 16) u64 64) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R Z4555 u102 102),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨Z1645,Z5545,Z1645,Z1645⟩,⟨(R u49 Z2532 49),(R Z6604 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3531,(R (R Z7635 u88 88) u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1107,(R Z4828 u8 8),Z1107,Z1107⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5988,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2794,(R (R Z7068 u16 16) u80 80),Z2794,Z2794⟩⟩,⟨⟨Z281,Z4078,Z281,Z281⟩,⟨Z1315,Z5007,Z1315,Z1315⟩,⟨(R Z2210 u47 47),Z6270,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z2999,(R (R Z7418 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u106 Z505 106),Z4377,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),Z5421,(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,⟨(R u109 Z2359 109),(R Z6458 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3335,Z7497,Z3335,Z3335⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4602 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1712,Z5603,Z1712,Z1712⟩,⟨(R u49 Z2587 49),Z6658,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3613,(R Z7674 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1144 u88 88),(R Z4866 u8 8),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2023 103),(R Z6028 u64 64),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2844,(R (R Z7188 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R u103 Z330 103),Z4108,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1347,Z5049,Z1347,Z1347⟩,⟨Z2241,(R (R Z6322 u16 16) u80 80),Z2241,Z2241⟩,⟨(R u60 Z3067 60),(R (R Z7434 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z560 u79 79),(R Z4433 u102 102),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1499 93),Z5459,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6496,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3415,Z7520,Z3415,Z3415⟩⟩,⟨⟨(R Z930 u84 84),Z4688,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u103 Z1797 103),Z5645,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u60 (R u20 Z2646 20) 60),(R (R Z6782 u16 16) u80 80),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩,⟨Z3647,(R Z7732 u64 64),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z999 20),(R Z4753 u8 8),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1832,(R Z5759 u102 102),Z1832,Z1832⟩,⟨Z2737,(R Z6817 u64 64),Z2737,Z2737⟩⟩,⟨⟨Z182,(R Z3996 u8 8),Z182,Z182⟩,⟨(R Z1197 u88 88),Z4919,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6080,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R (R Z7295 u16 16) u80 80) u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z434 65),Z4171,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1401 91),(R Z5118 u102 102),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨Z2286,Z6378,Z2286,Z2286⟩,⟨Z3209,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3209,Z3209⟩⟩,⟨⟨Z611,Z4529,Z611,Z611⟩,⟨(R u93 Z1535 93),(R Z5512 u102 102),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2518 113),Z6554,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3465,(R Z7575 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3771,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1050 29),(R Z4808 u8 8),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1859,Z5864,Z1859,Z1859⟩,⟨Z2773,(R (R Z6936 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z244,Z4050,Z244,Z244⟩,⟨(R u29 Z1260 29),Z4975,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u106 Z2184 106),Z6178,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u60 Z2959 60),(R (R Z7404 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z491,Z4347,Z491,Z491⟩,⟨(R u60 Z1429 60),(R Z5159 u102 102),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2325 109),Z6424,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3317,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z718 u80 80),Z4568,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5553 u102 102),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2551 113),(R Z6612 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3553,(R (R Z7642 u64 64) u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z87,Z3842,Z87,Z87⟩,⟨Z1116,(R Z4834 u8 8),Z1116,Z1116⟩,⟨Z1936,(R Z5998 u104 104),Z1936,Z1936⟩,⟨(R Z2810 u39 39),(R (R Z7078 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z290,(R Z4085 u102 102),Z290,Z290⟩,⟨Z1323,Z5015,Z1323,Z1323⟩,⟨Z2217,(R (R Z6298 u16 16) u80 80),Z2217,Z2217⟩,⟨(R u63 Z3011 63),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4400,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u93 Z1487 93),Z5427,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2409 109),(R Z6468 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3352,(R Z7501 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4608 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1735,Z5611,Z1735,Z1735⟩,⟨(R u113 Z2603 113),(R Z6672 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3617,(R (R Z7684 u64 64) u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1149,(R (R Z4874 u8 8) u102 102),Z1149,Z1149⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z6042 u16 16) u80 80),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2852,(R (R (R Z7194 u16 16) u80 80) u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u103 Z342 103),Z4116,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1354,Z5091,Z1354,Z1354⟩,⟨Z2249,(R (R Z6332 u16 16) u80 80),Z2249,Z2249⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7439 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z569,Z4446,Z569,Z569⟩,⟨(R u29 Z1503 29),Z5467,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6508,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3424,Z7532,Z3424,Z3424⟩⟩,⟨⟨Z934,Z4696,Z934,Z934⟩,⟨(R u103 Z1809 103),Z5712,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2666,(R (R Z6787 u16 16) u80 80),Z2666,Z2666⟩,⟨Z3658,(R Z7753 u64 64),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3741,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z1003 20),(R Z4758 u8 8),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1837,Z5779,Z1837,Z1837⟩,⟨Z2749,(R Z6826 u88 88),Z2749,Z2749⟩⟩,⟨⟨(R Z190 u84 84),(R Z4009 u8 8),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u20 Z1202 20),Z4956,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u106 Z2165 106),Z6092,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u49 Z2902 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z455,Z4182,Z455,Z455⟩,⟨(R u91 Z1407 91),Z5125,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u109 Z2313 109),Z6386,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R (R (R Z7464 u16 16) u80 80) u104 104),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z615,Z4536,Z615,Z615⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5519,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u49 Z2523 49),(R Z6566 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3501,Z7583,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3810,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1077 93),(R Z4815 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1866 u104 104),(R (R Z5972 u16 16) u80 80),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2782,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2782,Z2782⟩⟩,⟨⟨Z264,Z4063,Z264,Z264⟩,⟨(R u93 Z1286 93),(R Z4982 u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2188 106),(R Z6188 u88 88),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u106 Z2978 106),(R (R Z7408 u16 16) u80 80),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z497,Z4352,Z497,Z497⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5178,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u45 Z2331 45),Z6432,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3321,(R (R Z7484 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z722,Z4573,Z722,Z722⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5572,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2555 113),(R Z6622 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3561,(R (R Z7659 u64 64) u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3860,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1120,(R Z4853 u8 8),Z1120,Z1120⟩,⟨Z1948,Z6006,Z1948,Z1948⟩,⟨Z2820,Z7089,Z2820,Z2820⟩⟩,⟨⟨(R Z297 u102 102),Z4097,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1329,(R Z5023 u102 102),Z1329,Z1329⟩,⟨Z2229,(R (R Z6306 u16 16) u80 80),Z2229,Z2229⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z536 u27 27),Z4404,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 Z1491 93),(R Z5434 u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z6476 u88 88),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3373,(R Z7509 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u20 Z896 20),Z4675,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u106 Z1753 106),(R Z5619 u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2613 113),(R Z6708 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3632,(R Z7697 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1155,(R Z4894 u8 8),Z1155,Z1155⟩,⟨Z2042,Z6052,Z2042,Z2042⟩,⟨(R Z2861 u64 64),Z7208,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4145,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1358,Z5097,Z1358,Z1358⟩,⟨Z2260,(R (R Z6344 u16 16) u80 80),Z2260,Z2260⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z580,Z4451,Z580,Z580⟩,⟨(R u29 Z1507 29),(R Z5475 u102 102),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2506 113),Z6524,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3432,(R Z7538 u64 64),Z3432,Z3432⟩⟩,⟨⟨(R u91 Z979 91),Z4716,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1819,(R Z5720 u102 102),Z1819,Z1819⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6794 u88 88),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,⟨Z3675,(R Z7799 u104 104),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3701,(R (R Z7811 u64 64) u104 104),(R u1 Z4 1)⟩,⟨(R u20 Z992 20),(R Z4740 u8 8),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1824,Z5741,Z1824,Z1824⟩,⟨(R u113 Z2708 113),(R Z6806 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u20 Z161 20),Z3934,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1172 u31 31),Z4908,(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨(R (R Z2054 u8 8) u39 39),Z6064,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2867,(R Z7232 u88 88),Z2867,Z2867⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4153 u102 102),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1391 91),Z5105,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u106 Z2272 106),(R Z6356 u88 88),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z593,Z4513,Z593,Z593⟩,⟨(R u93 Z1528 93),Z5495,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2511 113),(R Z6538 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3454,Z7553,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3761,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z1008 20),(R Z4766 u8 8),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1846,(R Z5805 u102 102),Z1846,Z1846⟩,⟨Z2754,(R Z6855 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u1 Z206 1),(R Z4028 u8 8),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1210,Z4964,Z1210,Z1210⟩,⟨(R u106 Z2175 106),(R Z6124 u88 88),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u113 Z2933 113),(R Z7371 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z471,Z4318,Z471,Z471⟩,⟨(R u91 Z1412 91),Z5144,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u109 Z2318 109),Z6406,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3310,(R (R Z7469 u16 16) u80 80),Z3310,Z3310⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4547,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),Z5538,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2529 49),Z6584,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3521,(R Z7622 u64 64),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3820,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1096,(R Z4822 u8 8),Z1096,Z1096⟩,⟨Z1871,(R Z5982 u88 88),Z1871,Z1871⟩,⟨Z2787,(R Z7010 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R Z270 u8 8),Z4070,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1309,Z5002,Z1309,Z1309⟩,⟨Z2199,Z6238,Z2199,Z2199⟩,⟨(R u106 Z2991 106),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z502,Z4364,Z502,Z502⟩,⟨(R (R Z1465 u84 84) u124 124),Z5188,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2339 45),(R Z6450 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3328,Z7490,Z3328,Z3328⟩⟩,⟨⟨Z830,(R Z4599 u102 102),Z830,Z830⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5598,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2576 49),Z6646,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3594,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3868,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1140,(R Z4862 u8 8),Z1140,Z1140⟩,⟨(R u103 Z2020 103),Z6022,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2840,(R (R Z7110 u88 88) u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u15 Z317 15),Z4104,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1344,Z5043,Z1344,Z1344⟩,⟨Z2238,(R (R Z6316 u16 16) u80 80),Z2238,Z2238⟩,⟨(R u60 Z3061 60),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u91 Z548 91),Z4428,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u93 Z1496 93),Z5454,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2467,(R (R Z6490 u64 64) u88 88),Z2467,Z2467⟩,⟨Z3390,Z7516,Z3390,Z3390⟩⟩,⟨⟨Z908,Z4685,Z908,Z908⟩,⟨(R Z1788 u39 39),Z5639,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2628,(R (R Z6779 u16 16) u80 80),Z2628,Z2628⟩,⟨Z3642,Z7721,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3718,(R Z7852 u64 64),(R u1 Z16 1)⟩,⟨(R u20 Z996 20),(R Z4746 u8 8),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1829,(R Z5755 u102 102),Z1829,Z1829⟩,⟨Z2731,(R Z6810 u104 104),Z2731,Z2731⟩⟩,⟨⟨Z176,(R Z3980 u8 8),Z176,Z176⟩,⟨Z1193,Z4915,Z1193,Z1193⟩,⟨(R Z2107 u42 42),Z6074,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2887 u104 104),(R Z7286 u64 64),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u1 Z420 1),Z4167,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u91 Z1395 91),Z5111,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u106 Z2279 106),Z6364,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3206,(R (R Z7456 u16 16) u80 80),Z3206,Z3206⟩⟩,⟨⟨Z605,(R Z4518 u102 102),Z605,Z605⟩,⟨(R u93 Z1532 93),Z5504,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2515 113),Z6546,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3460,(R Z7567 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z35,Z3765,Z35,Z35⟩,⟨(R u20 Z1015 20),(R Z4803 u8 8),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1853,Z5853,Z1853,Z1853⟩,⟨Z2764,(R (R Z6932 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z232 65),(R Z4036 u8 8),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u20 Z1219 20),(R Z4970 u102 102),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u106 Z2180 106),Z6158,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u60 Z2950 60),(R (R Z7401 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z486,(R Z4334 u102 102),Z486,Z486⟩,⟨(R u60 Z1426 60),Z5152,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2322 109),Z6416,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3314 u127 127),(R (R Z7474 u16 16) u80 80),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R Z4556 u102 102),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5546,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2548,(R Z6606 u104 104),Z2548,Z2548⟩,⟨Z3533,(R Z7637 u88 88),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3827,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,(R (R Z4829 u8 8) u102 102),Z1108,Z1108⟩,⟨Z1927,Z5990,Z1927,Z1927⟩,⟨(R u63 Z2796 63),(R (R Z7069 u16 16) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z284,Z4080,Z284,Z284⟩,⟨Z1316,Z5008,Z1316,Z1316⟩,⟨(R Z2211 u47 47),Z6286,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7419 u16 16) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z506,Z4378,Z506,Z506⟩,⟨(R u93 Z1484 93),(R Z5422 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6460 u88 88),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3337,Z7498,Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4603 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1731,Z5604,Z1731,Z1731⟩,⟨(R u49 Z2589 49),Z6660,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3614,(R (R Z7677 u64 64) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1145 u88 88),(R (R Z4870 u8 8) u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6032,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2846,(R (R (R Z7190 u16 16) u80 80) u88 88),Z2846,Z2846⟩⟩,⟨⟨Z332,Z4113,Z332,Z332⟩,⟨Z1348,Z5052,Z1348,Z1348⟩,⟨Z2242,(R (R Z6326 u16 16) u80 80),Z2242,Z2242⟩,⟨(R u60 Z3068 60),(R (R Z7435 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z565,(R Z4434 u102 102),Z565,Z565⟩,⟨Z1500,Z5460,Z1500,Z1500⟩,⟨(R Z2484 u80 80),Z6500,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3417,(R Z7521 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R Z931 u84 84),Z4693,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u103 Z1798 103),Z5648,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u20 Z2647 20),(R (R Z6783 u16 16) u80 80),(R u20 Z2647 20),(R u20 Z2647 20)⟩,⟨Z3649,(R Z7740 u64 64),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1000 20),(R Z4754 u8 8),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1833,Z5774,Z1833,Z1833⟩,⟨Z2742,(R Z6818 u88 88),Z2742,Z2742⟩⟩,⟨⟨Z185,(R Z4000 u8 8),Z185,Z185⟩,⟨(R Z1198 u88 88),Z4952,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2121 109),Z6082,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7296 u16 16) u80 80),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z440 65),Z4172,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1404 91),Z5121,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R Z2293 u124 124),Z6380,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R (R Z7461 u16 16) u80 80) u104 104),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4531,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1536 93),Z5515,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2519 113),Z6560,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3467,(R (R Z7577 u64 64) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3773,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1065,(R Z4809 u8 8),Z1065,Z1065⟩,⟨Z1860,Z5954,Z1860,Z1860⟩,⟨Z2775,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2775,Z2775⟩⟩,⟨⟨Z247,Z4051,Z247,Z247⟩,⟨(R u29 Z1261 29),Z4977,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u106 Z2185 106),Z6182,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u60 Z2961 60),(R (R Z7405 u16 16) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u106 Z492 106),Z4349,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u20 Z1430 20),(R Z5160 u102 102),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2326 109),Z6426,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3318,(R (R Z7479 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z719 u80 80),Z4569,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5554 u102 102),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),(R Z6616 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3555,(R (R Z7644 u88 88) u104 104),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨Z1117,(R Z4836 u8 8),Z1117,Z1117⟩,⟨Z1937,(R Z6000 u104 104),Z1937,Z1937⟩,⟨(R u103 Z2816 103),(R (R Z7080 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z294,(R Z4086 u102 102),Z294,Z294⟩,⟨Z1325,Z5016,Z1325,Z1325⟩,⟨Z2220,(R (R Z6300 u16 16) u80 80),Z2220,Z2220⟩,⟨(R u63 Z3016 63),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4401,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u93 Z1488 93),Z5429,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6470 u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3353,(R Z7505 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4613 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1736 u42 42),Z5612,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2604 113),Z6680,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3618,(R (R Z7686 u64 64) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1151,(R Z4889 u8 8),Z1151,Z1151⟩,⟨(R (R u103 Z2028 103) u104 104),Z6046,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2853,(R (R Z7196 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨(R u103 Z345 103),Z4130,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1355,Z5092,Z1355,Z1355⟩,⟨(R u60 Z2250 60),(R (R Z6334 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7442 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z573,Z4447,Z573,Z573⟩,⟨(R u29 Z1504 29),Z5468,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2490 49),Z6510,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3425,Z7533,Z3425,Z3425⟩⟩,⟨⟨Z936,Z4703,Z936,Z936⟩,⟨(R u103 Z1810 103),Z5713,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R Z2675 u124 124),(R (R Z6788 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3660,(R Z7758 u64 64),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z1004 20),(R (R Z4759 u8 8) u102 102),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1838,Z5781,Z1838,Z1838⟩,⟨Z2750,(R (R Z6828 u64 64) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R Z191 u84 84),(R Z4012 u8 8),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1203,(R Z4957 u102 102),Z1203,Z1203⟩,⟨(R u106 Z2166 106),Z6094,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u49 Z2907 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z459,Z4184,Z459,Z459⟩,⟨(R u91 Z1408 91),Z5138,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u109 Z2314 109),Z6392,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63)⟩⟩,⟨⟨(R Z616 u80 80),Z4537,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1606,Z5532,Z1606,Z1606⟩,⟨(R u49 Z2524 49),(R Z6572 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3506,(R Z7587 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3811,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1082 93),(R Z4816 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1867 u104 104),Z5974,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2783 u102 102),Z6956,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z265,Z4064,Z265,Z265⟩,⟨(R u93 Z1287 93),Z4985,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2189,(R Z6202 u104 104),Z2189,Z2189⟩,⟨Z2979,(R (R Z7409 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨(R u106 Z498 106),Z4353,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u91 Z1440 91),Z5179,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u45 Z2332 45),Z6436,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3323,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z4576,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5573,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2556 113),(R Z6624 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3564,(R (R Z7660 u88 88) u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3861,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1121,(R Z4854 u8 8),Z1121,Z1121⟩,⟨Z1949,Z6008,Z1949,Z1949⟩,⟨(R u103 Z2823 103),Z7092,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z298 u102 102),Z4099,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1330,(R Z5024 u102 102),Z1330,Z1330⟩,⟨Z2232,(R (R Z6308 u16 16) u80 80),Z2232,Z2232⟩,⟨(R u60 Z3054 60),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u91 Z541 91),Z4406,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u93 Z1492 93),Z5437,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z6480 u88 88),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3375,(R Z7510 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z900,Z4676,Z900,Z900⟩,⟨(R Z1761 u102 102),(R Z5620 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2614 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3633,Z7699,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z139,Z3884,Z139,Z139⟩,⟨Z1158,(R Z4896 u8 8),Z1158,Z1158⟩,⟨Z2044,(R Z6054 u88 88),Z2044,Z2044⟩,⟨(R Z2862 u64 64),Z7209,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4146,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1359,Z5098,Z1359,Z1359⟩,⟨(R u60 Z2261 60),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7446 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z586 u16 16),Z4452,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1508 29),(R Z5476 u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2507 113),Z6528,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3433,Z7546,Z3433,Z3433⟩⟩,⟨⟨(R u91 Z980 91),(R Z4733 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1820,(R Z5721 u102 102),Z1820,Z1820⟩,⟨(R (R Z2679 u84 84) u124 124),Z6795,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,⟨Z3689,(R (R Z7802 u64 64) u104 104),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3703,Z7833,(R u1 Z8 1)⟩,⟨(R u20 Z993 20),(R Z4741 u8 8),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1825,Z5743,Z1825,Z1825⟩,⟨(R u113 Z2713 113),Z6807,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z163 u8 8),(R Z3975 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1186,Z4910,Z1186,Z1186⟩,⟨(R (R Z2055 u8 8) u39 39),Z6066,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2868,(R Z7235 u88 88),Z2868,Z2868⟩⟩,⟨⟨(R u1 Z408 1),(R Z4155 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1392 91),(R Z5106 u102 102),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2273,Z6358,Z2273,Z2273⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R (R Z7453 u16 16) u80 80) u104 104),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z599,Z4515,Z599,Z599⟩,⟨(R u93 Z1529 93),Z5497,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2512 113),(R Z6540 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3455,(R Z7560 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1009 20),(R Z4799 u8 8),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1847,(R Z5807 u102 102),Z1847,Z1847⟩,⟨Z2755,(R Z6858 u104 104),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z221 65),(R Z4029 u8 8),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z1212 20),Z4966,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u106 Z2176 106),Z6126,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2942,(R (R Z7398 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z473,Z4326,Z473,Z473⟩,⟨Z1413,Z5146,Z1413,Z1413⟩,⟨(R u109 Z2319 109),Z6408,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3311 u124 124) u127 127),(R (R Z7471 u16 16) u80 80),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z671,Z4548,Z671,Z671⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),Z5540,(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2530 49),(R Z6600 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3527,(R Z7631 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3821,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1098,(R Z4824 u8 8),Z1098,Z1098⟩,⟨(R u45 Z1880 45),(R Z5984 u88 88),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u63 Z2789 63),(R Z7011 u104 104),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z275,Z4072,Z275,Z275⟩,⟨Z1310,(R Z5003 u102 102),Z1310,Z1310⟩,⟨Z2205,(R Z6246 u88 88),Z2205,Z2205⟩,⟨(R u106 Z2992 106),(R (R Z7416 u16 16) u80 80),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u106 Z503 106),Z4369,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1470 29),Z5418,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6452 u88 88),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3331,Z7491,Z3331,Z3331⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4600 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5599 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2578 49),Z6648,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3595,(R (R Z7672 u64 64) u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1142 u88 88),(R Z4863 u8 8),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2021 103),Z6024,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2841,(R (R Z7117 u64 64) u88 88),Z2841,Z2841⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4105,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1345,Z5045,Z1345,Z1345⟩,⟨Z2239,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2239,Z2239⟩,⟨(R u60 Z3062 60),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u91 Z554 91),Z4429,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u93 Z1497 93),(R Z5455 u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2473,(R (R Z6492 u64 64) u88 88),Z2473,Z2473⟩,⟨Z3412,Z7517,Z3412,Z3412⟩⟩,⟨⟨Z926,Z4686,Z926,Z926⟩,⟨Z1789,Z5641,Z1789,Z1789⟩,⟨(R u60 Z2633 60),(R (R Z6780 u16 16) u80 80),(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3644,(R Z7722 u64 64),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z997 20),(R Z4747 u8 8),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1830,(R Z5756 u102 102),Z1830,Z1830⟩,⟨Z2734,Z6813,Z2734,Z2734⟩⟩,⟨⟨Z178,(R Z3992 u8 8),Z178,Z178⟩,⟨(R Z1195 u88 88),Z4916,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6076,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7291 u64 64),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z421 1),Z4168,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u91 Z1396 91),Z5113,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u106 Z2281 106),Z6366,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3207,(R (R Z7458 u16 16) u80 80),Z3207,Z3207⟩⟩,⟨⟨Z606,(R Z4519 u102 102),Z606,Z606⟩,⟨(R u93 Z1533 93),Z5510,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2516 113),Z6548,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3462,(R (R Z7570 u88 88) u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3767,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1042,(R (R Z4804 u8 8) u102 102),Z1042,Z1042⟩,⟨Z1854,Z5855,Z1854,Z1854⟩,⟨Z2769,(R (R Z6933 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z233 65),(R Z4042 u8 8),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1225 u8 8),Z4973,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u106 Z2182 106),(R Z6168 u64 64),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2953,(R (R Z7402 u16 16) u80 80),Z2953,Z2953⟩⟩,⟨⟨Z488,(R Z4336 u102 102),Z488,Z488⟩,⟨(R u20 Z1427 20),Z5153,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2323 109),(R Z6418 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7475 u16 16) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4565,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R Z1654 u88 88),Z5547,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2549 113),(R Z6608 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3540,(R Z7638 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1111,(R Z4832 u8 8),Z1111,Z1111⟩,⟨Z1928,Z5992,Z1928,Z1928⟩,⟨(R u63 Z2802 63),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z285,Z4083,Z285,Z285⟩,⟨Z1317,Z5010,Z1317,Z1317⟩,⟨(R Z2212 u47 47),(R (R Z6294 u16 16) u80 80),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7420 u16 16) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z512,(R Z4388 u102 102),Z512,Z512⟩,⟨(R u93 Z1485 93),Z5425,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R Z6462 u88 88) u104 104),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3339,Z7499,Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4604 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1733 u42 42),Z5606,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2591 49),Z6664,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3615,(R Z7678 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3877,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1147 u88 88),(R (R Z4871 u8 8) u102 102),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6036,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2847,(R (R Z7191 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R u103 Z333 103),Z4114,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1349,Z5088,Z1349,Z1349⟩,⟨Z2247,(R (R Z6328 u16 16) u80 80),Z2247,Z2247⟩,⟨(R u60 Z3072 60),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z567,(R Z4435 u102 102),Z567,Z567⟩,⟨(R u29 Z1501 29),Z5462,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6502 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3418,Z7522,Z3418,Z3418⟩⟩,⟨⟨(R Z932 u84 84),Z4694,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1800,(R Z5708 u102 102),Z1800,Z1800⟩,⟨(R u60 (R u20 Z2648 20) 60),(R (R Z6784 u16 16) u80 80),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩,⟨Z3651,(R Z7741 u104 104),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z1001 20),(R Z4755 u8 8),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1834,Z5775,Z1834,Z1834⟩,⟨Z2746,(R (R Z6821 u88 88) u104 104),Z2746,Z2746⟩⟩,⟨⟨(R Z188 u84 84),(R Z4006 u8 8),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1199 u88 88),Z4953,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2122 109),Z6084,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2895 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4174,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1405 91),Z5122,(R u91 Z1405 91),(R u91 Z1405 91)⟩,⟨(R u45 Z2298 45),Z6382,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R (R Z7462 u16 16) u80 80) u104 104),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),Z4532,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5516,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u113 Z2521 113),Z6562,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3495,(R Z7580 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3774,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1070 93),(R Z4811 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1864,Z5966,Z1864,Z1864⟩,⟨Z2778,(R (R Z6941 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z255,Z4052,Z255,Z255⟩,⟨(R Z1278 u27 27),Z4980,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u106 Z2186 106),Z6184,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2964,(R (R Z7406 u16 16) u80 80),Z2964,Z2964⟩⟩,⟨⟨(R u106 Z495 106),Z4350,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z5161 u102 102),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u109 Z2328 109),Z6428,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3319,(R (R Z7481 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z720 u80 80),Z4571,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5555 u102 102),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),(R Z6618 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3559,(R (R Z7651 u64 64) u88 88),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3858,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1118,(R Z4849 u8 8),Z1118,Z1118⟩,⟨Z1940,Z6002,Z1940,Z1940⟩,⟨Z2817,Z7085,Z2817,Z2817⟩⟩,⟨⟨(R Z295 u102 102),(R Z4087 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1327,Z5017,Z1327,Z1327⟩,⟨Z2223,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2223,Z2223⟩,⟨(R u91 Z3041 91),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨(R u15 Z525 15),Z4402,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u93 Z1489 93),Z5432,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6472 u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3359,(R Z7506 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z883,(R Z4615 u102 102),Z883,Z883⟩,⟨(R Z1737 u42 42),Z5613,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2605 113),Z6694,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3619,(R (R Z7687 u64 64) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1152,(R Z4890 u8 8),Z1152,Z1152⟩,⟨(R u103 Z2029 103),Z6048,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2856,(R (R Z7200 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨(R Z347 u79 79),Z4134,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1356,(R Z5093 u102 102),Z1356,Z1356⟩,⟨(R u60 Z2252 60),(R (R Z6336 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z574,Z4449,Z574,Z574⟩,⟨(R u29 Z1505 29),Z5469,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2495 49),Z6512,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3427,Z7536,Z3427,Z3427⟩⟩,⟨⟨(R u20 Z946 20),Z4704,(R u20 Z946 20),(R u20 Z946 20)⟩,⟨Z1815,Z5715,Z1815,Z1815⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R Z6791 u16 16) u80 80),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3671,(R Z7786 u64 64),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1005 20),(R Z4762 u8 8),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1839,Z5784,Z1839,Z1839⟩,⟨Z2751,(R Z6831 u104 104),Z2751,Z2751⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4015 u8 8) u102 102),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1205,Z4960,Z1205,Z1205⟩,⟨(R u106 Z2171 106),Z6096,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u49 Z2908 49),Z7318,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z460,Z4314,Z460,Z460⟩,⟨(R u91 Z1409 91),(R Z5139 u102 102),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u109 Z2315 109),(R Z6398 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3304,(R (R (R Z7466 u16 16) u80 80) u104 104),Z3304,Z3304⟩⟩,⟨⟨(R Z617 u80 80),Z4540,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1627 u16 16) u31 31),(R Z5533 u102 102),(R (R Z1627 u16 16) u31 31),(R (R Z1627 u16 16) u31 31)⟩,⟨(R u49 Z2525 49),Z6576,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3510,(R Z7589 u104 104),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3813,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1083 93),(R (R Z4817 u8 8) u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1868,Z5976,Z1868,Z1868⟩,⟨(R Z2784 u102 102),(R (R Z6974 u88 88) u104 104),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z266,Z4065,Z266,Z266⟩,⟨(R u93 (R u91 Z1292 91) 93),Z4986,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2193,Z6210,Z2193,Z2193⟩,⟨(R u106 Z2982 106),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z499,Z4356,Z499,Z499⟩,⟨(R u91 Z1442 91),Z5181,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u45 Z2333 45),Z6438,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3325,(R (R Z7486 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47),Z4583,(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5575,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2557 113),(R (R Z6626 u64 64) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3566,(R (R Z7661 u88 88) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3863,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1128,(R Z4855 u8 8),Z1128,Z1128⟩,⟨(R u103 Z2015 103),Z6012,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2829 103),Z7093,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z299 u102 102),Z4100,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1333,(R Z5025 u102 102),Z1333,Z1333⟩,⟨Z2235,(R (R Z6310 u16 16) u80 80),Z2235,Z2235⟩,⟨(R u60 Z3055 60),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z542,Z4408,Z542,Z542⟩,⟨(R u93 Z1493 93),Z5438,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z6482 u88 88),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3382,(R (R Z7511 u64 64) u88 88),Z3382,Z3382⟩⟩,⟨⟨Z901,Z4677,Z901,Z901⟩,⟨Z1765,(R Z5621 u102 102),Z1765,Z1765⟩,⟨(R u113 Z2615 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3635,Z7702,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,⟨Z1164,(R Z4899 u8 8),Z1164,Z1164⟩,⟨Z2047,(R Z6056 u88 88),Z2047,Z2047⟩,⟨(R Z2864 u64 64),Z7212,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4148,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u91 Z1388 91),Z5100,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u60 Z2262 60),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7447 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z588 u16 16),Z4454,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1509 29),(R Z5477 u102 102),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2508 113),(R Z6530 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3434,Z7550,Z3434,Z3434⟩⟩,⟨⟨(R Z985 u84 84),(R Z4736 u8 8),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1821,(R Z5723 u102 102),Z1821,Z1821⟩,⟨(R (R Z2680 u84 84) u124 124),Z6801,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,⟨Z3690,(R Z7803 u104 104),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3706,(R Z7841 u64 64),(R u1 Z11 1)⟩,⟨(R u20 Z994 20),(R (R Z4742 u8 8) u102 102),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1826,Z5745,Z1826,Z1826⟩,⟨(R u113 Z2714 113),Z6808,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z172,(R Z3976 u8 8),Z172,Z172⟩,⟨Z1187,Z4911,Z1187,Z1187⟩,⟨Z2083,(R Z6070 u104 104),Z2083,Z2083⟩,⟨Z2871,Z7244,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z414 1),(R Z4156 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u91 Z1393 91),Z5109,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2275,Z6360,Z2275,Z2275⟩,⟨(R Z3183 u61 61),(R (R Z7454 u16 16) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z600,Z4516,Z600,Z600⟩,⟨(R u93 Z1530 93),Z5499,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2513 113),Z6542,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3456,(R Z7565 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z1011 20),(R Z4800 u8 8),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1848,(R Z5809 u102 102),Z1848,Z1848⟩,⟨Z2757,Z6869,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z226 65),(R Z4031 u8 8),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u20 Z1214 20),Z4968,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u106 Z2177 106),Z6130,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2946,(R (R (R Z7399 u16 16) u80 80) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z476,Z4329,Z476,Z476⟩,⟨(R u20 Z1424 20),(R Z5148 u102 102),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2320 109),Z6410,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3312 u124 124) u127 127),(R (R Z7472 u16 16) u80 80),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z4553 u102 102),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1639,(R Z5542 u102 102),Z1639,Z1639⟩,⟨(R u49 Z2531 49),(R Z6602 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3528,(R Z7633 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1105,(R Z4827 u8 8),Z1105,Z1105⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5986,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u63 Z2792 63),(R (R Z7015 u64 64) u104 104),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z276,Z4077,Z276,Z276⟩,⟨Z1311,Z5006,Z1311,Z1311⟩,⟨Z2209,Z6254,Z2209,Z2209⟩,⟨(R Z2994 u124 124),(R (R Z7417 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u106 Z504 106),Z4370,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1477 29),Z5420,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2358 109),(R Z6456 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3333,Z7496,Z3333,Z3333⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4601 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5602,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2586 49),Z6656,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3596,(R Z7673 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1143 u88 88),(R Z4864 u8 8),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2022 103),(R Z6026 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2843,(R Z7127 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z329,Z4106,Z329,Z329⟩,⟨Z1346,Z5047,Z1346,Z1346⟩,⟨Z2240,(R (R (R Z6320 u16 16) u80 80) u104 104),Z2240,Z2240⟩,⟨(R u60 Z3066 60),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u91 Z558 91),Z4432,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u93 Z1498 93),Z5458,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2482 u104 104),Z6494,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3413,Z7519,Z3413,Z3413⟩⟩,⟨⟨Z927,Z4687,Z927,Z927⟩,⟨(R u103 Z1796 103),Z5643,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u60 Z2645 60),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3645,(R Z7731 u64 64),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z998 20),(R Z4749 u8 8),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1831,(R Z5757 u102 102),Z1831,Z1831⟩,⟨Z2736,Z6815,Z2736,Z2736⟩⟩,⟨⟨Z180,(R Z3994 u8 8),Z180,Z180⟩,⟨(R Z1196 u88 88),Z4917,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6078,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7293 u16 16) u80 80),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z426 1),Z4170,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u91 Z1400 91),Z5117,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u106 Z2283 106),Z6368,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3208,(R (R Z7459 u16 16) u80 80),Z3208,Z3208⟩⟩,⟨⟨Z607,(R Z4520 u102 102),Z607,Z607⟩,⟨(R u93 Z1534 93),Z5511,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2517 113),Z6550,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3463,(R Z7572 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3769,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1044 29),(R Z4807 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1858,Z5858,Z1858,Z1858⟩,⟨Z2771,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z239 65),(R Z4044 u8 8),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1254,Z4974,Z1254,Z1254⟩,⟨(R u106 Z2183 106),(R (R Z6174 u16 16) u80 80),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u60 Z2957 60),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u106 Z489 106),Z4346,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5155,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u109 Z2324 109),(R Z6420 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3316 u124 124),(R (R Z7477 u16 16) u80 80),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R Z696 u13 13),Z4567,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R Z1655 u80 80),Z5549,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2550 113),(R Z6610 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3545,(R Z7639 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,(R Z4833 u8 8),Z1114,Z1114⟩,⟨Z1934,Z5996,Z1934,Z1934⟩,⟨(R u63 Z2805 63),(R (R Z7071 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z287,Z4084,Z287,Z287⟩,⟨Z1321,(R Z5012 u102 102),Z1321,Z1321⟩,⟨(R Z2215 u47 47),(R (R Z6296 u16 16) u80 80),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7421 u16 16) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4397,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u93 Z1486 93),Z5426,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2365 109),(R (R Z6464 u88 88) u104 104),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3351,(R Z7500 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4605 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1734 u42 42),(R Z5608 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2602 113),Z6668,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3616,(R (R Z7681 u64 64) u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3878,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1148,(R (R Z4872 u8 8) u102 102),Z1148,Z1148⟩,⟨(R (R u103 Z2026 103) u104 104),Z6038,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2850,(R (R Z7192 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R u103 Z336 103),Z4115,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1353,Z5089,Z1353,Z1353⟩,⟨(R u60 Z2248 60),(R (R Z6330 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7438 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z568,Z4445,Z568,Z568⟩,⟨(R u29 Z1502 29),(R Z5464 u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6504 u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3422,Z7524,Z3422,Z3422⟩⟩,⟨⟨(R Z933 u84 84),Z4695,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u103 Z1808 103),Z5711,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2660,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2660,Z2660⟩,⟨Z3656,(R Z7742 u104 104),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z1002 20),(R Z4757 u8 8),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1835,Z5777,Z1835,Z1835⟩,⟨Z2748,(R Z6823 u88 88),Z2748,Z2748⟩⟩,⟨⟨Z189,(R Z4008 u8 8),Z189,Z189⟩,⟨Z1200,Z4955,Z1200,Z1200⟩,⟨(R u106 Z2164 106),Z6086,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u49 Z2901 49),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4176,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1406 91),Z5123,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z6384,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R (R (R Z7463 u16 16) u80 80) u104 104),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z614 u80 80),Z4535,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1581 93),Z5517,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2522,Z6564,Z2522,Z2522⟩,⟨Z3496,Z7582,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3780,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1076 93),(R Z4813 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1865 u104 104),(R (R Z5970 u16 16) u80 80),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2781 u102 102),(R (R Z6944 u16 16) u80 80),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z256,Z4061,Z256,Z256⟩,⟨(R u93 (R u91 Z1281 91) 93),Z4981,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R u106 Z2187 106),(R Z6186 u88 88),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z2971 u42 42),(R (R Z7407 u16 16) u80 80),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨Z496,Z4351,Z496,Z496⟩,⟨(R u60 Z1432 60),(R Z5163 u102 102),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2329,Z6430,Z2329,Z2329⟩,⟨Z3320,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R Z721 u80 80),Z4572,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1659,(R Z5557 u102 102),Z1659,Z1659⟩,⟨(R u113 Z2554 113),(R Z6620 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3560,(R (R Z7652 u88 88) u104 104),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3859,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1119,(R (R Z4850 u8 8) u102 102),Z1119,Z1119⟩,⟨Z1943,Z6004,Z1943,Z1943⟩,⟨(R u103 Z2819 103),Z7086,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4088 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1328,Z5019,Z1328,Z1328⟩,⟨Z2224,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2224,Z2224⟩,⟨(R u91 Z3045 91),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨(R u15 Z530 15),Z4403,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u93 Z1490 93),Z5433,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,(R Z6474 u88 88),Z2435,Z2435⟩,⟨Z3372,(R Z7507 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u20 Z894 20),(R Z4616 u102 102),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u106 Z1752 106),Z5615,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2612 113),Z6704,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3620,(R Z7689 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3882,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1154,(R Z4892 u8 8),Z1154,Z1154⟩,⟨Z2041,Z6050,Z2041,Z2041⟩,⟨Z2859,(R Z7203 u88 88),Z2859,Z2859⟩⟩,⟨⟨Z380,Z4138,Z380,Z380⟩,⟨Z1357,Z5096,Z1357,Z1357⟩,⟨(R u60 Z2259 60),(R (R Z6342 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7444 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z579,Z4450,Z579,Z579⟩,⟨(R u29 Z1506 29),Z5471,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2505 49),Z6518,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3430,Z7537,Z3430,Z3430⟩⟩,⟨⟨(R Z962 u27 27),Z4714,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1818,(R Z5719 u102 102),Z1818,Z1818⟩,⟨(R Z2677 u84 84),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3672,(R Z7798 u104 104),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3759,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1006 20),(R Z4763 u8 8),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1842,(R Z5802 u102 102),Z1842,Z1842⟩,⟨Z2752,Z6834,Z2752,Z2752⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4016 u8 8) u102 102),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u20 Z1206 20),Z4961,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u106 Z2173 106),(R Z6098 u64 64),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u113 Z2921 113),Z7323,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z465,Z4316,Z465,Z465⟩,⟨(R u91 Z1410 91),Z5142,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u109 Z2316 109),(R Z6402 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3305,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z3305,Z3305⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4545,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1628 u31 31) u64 64),Z5536,(R (R Z1628 u31 31) u64 64),(R (R Z1628 u31 31) u64 64)⟩,⟨(R u49 Z2527 49),Z6578,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3512,(R Z7597 u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3816,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1091,(R Z4820 u8 8),Z1091,Z1091⟩,⟨(R Z1869 u104 104),Z5978,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2785 u102 102),(R Z6979 u88 88),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z267,Z4068,Z267,Z267⟩,⟨(R u93 (R u91 Z1293 91) 93),Z4987,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2197,Z6212,Z2197,Z2197⟩,⟨(R u106 Z2989 106),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u106 Z500 106),Z4361,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u91 Z1445 91),Z5183,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u45 Z2337 45),Z6440,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3326,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47),Z4584,(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5577,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2558 113),Z6636,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3589,(R (R Z7662 u88 88) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3864,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1138,(R Z4857 u8 8),Z1138,Z1138⟩,⟨(R u103 Z2016 103),Z6016,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2832 103),(R Z7099 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z300,Z4101,Z300,Z300⟩,⟨Z1335,(R Z5027 u102 102),Z1335,Z1335⟩,⟨Z2236,(R (R Z6312 u16 16) u80 80),Z2236,Z2236⟩,⟨(R u60 Z3056 60),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u91 Z546 91),Z4414,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u93 Z1494 93),Z5439,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z6484 u88 88),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3384,Z7513,Z3384,Z3384⟩⟩,⟨⟨Z902,Z4679,Z902,Z902⟩,⟨(R Z1786 u39 39),(R Z5623 u102 102),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2616 113),Z6766,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3639,(R Z7706 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3886,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨Z1167,Z4906,Z1167,Z1167⟩,⟨(R Z2051 u39 39),Z6058,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z2865 u64 64),Z7221,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4151,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1389 91),Z5102,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u106 Z2269 106),Z6350,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3158,(R (R Z7448 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R Z590 u16 16),Z4462,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1510 29),(R Z5479 u102 102),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2509 113),Z6534,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3451,(R Z7551 u64 64),Z3451,Z3451⟩⟩,⟨⟨(R u20 Z990 20),(R Z4737 u8 8),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1822,Z5738,Z1822,Z1822⟩,⟨(R u49 Z2682 49),Z6803,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3691,(R Z7804 u104 104),Z3691,Z3691⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37051 ok37051)
