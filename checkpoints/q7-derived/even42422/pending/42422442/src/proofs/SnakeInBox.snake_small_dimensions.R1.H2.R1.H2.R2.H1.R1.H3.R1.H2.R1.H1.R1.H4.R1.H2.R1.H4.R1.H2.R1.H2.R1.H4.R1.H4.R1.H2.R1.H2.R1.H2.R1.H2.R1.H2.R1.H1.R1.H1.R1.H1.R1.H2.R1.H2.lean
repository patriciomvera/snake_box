import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s37002 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293443) (lf 107763280150566) (lf 57349)) (node (lf 1269899) (lf 1135014320561684532) (lf 1269899) (lf 1269899)) (node (lf 1564851) (lf 8855220868584682405918) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 1130494775867523092) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 1677860873) (lf 3506497) (lf 7305739405685070168100) (lf 1677860873)) (node (lf 7046750217) (lf 7379382255796850196496) (lf 7046750217) (lf 7046750217)) (node (lf 1728707) (lf 1135001672419475500) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 1130522264866586662) (lf 7315693605) (lf 7315693605))) (node (node (lf 11745239183) (lf 3391869) (lf 140751984590928) (lf 11745239183)) (node (lf 385041) (lf 117657408552976) (lf 385041) (lf 385041)) (node (lf 7181279307) (lf 138550545711156) (lf 7181279307) (lf 7181279307)) (node (lf 132507057873069) (lf 140754334580840) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 47830433718279) (lf 900827138327379996) (lf 47830433718279) (lf 47830433718279)) (node (lf 93696104730989123407757334) (lf 6715389547731715719196) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426915254343) (lf 698134917183275016) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980549861) (lf 17181016076) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1335435) (lf 3211535) (lf 134152767569976) (lf 1335435)) (node (lf 10551960982613777399822) (lf 963875879145463872) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094074925) (lf 900806791993557022) (lf 4094074925) (lf 4094074925)) (node (lf 6510338079) (lf 16845832248) (lf 6510338079) (lf 6510338079))) (node (node (lf 900803498022609030) (lf 3391821) (lf 1153055656032239652) (lf 900803498022609030)) (node (lf 11611234443) (lf 6641539514444890226704) (lf 11611234443) (lf 11611234443)) (node (lf 12027736542807803314182) (lf 819750794793762862) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986864231) (lf 1130531062167699512) (lf 7986864231) (lf 7986864231))) (node (node (lf 1140957193) (lf 900827137522073616) (lf 1140957193) (lf 1140957193)) (node (lf 3691421747) (lf 9297870665461944008728) (lf 3691421747) (lf 3691421747)) (node (lf 16040681615) (lf 900825483691229248) (lf 16040681615) (lf 16040681615)) (node (lf 13503521126143666995246) (lf 91268592222216) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118209782161559) (lf 107212987531294) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925142) (lf 7896017197248293535772) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191327264458147414166) (lf 1130522262853320712) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986913369) (lf 7231862345302922264590) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 10000343173) (lf 3473693) (lf 17181491270) (lf 10000343173)) (node (lf 3557138469) (lf 13422362691) (lf 3557138469) (lf 3557138469)) (node (lf 1564735) (lf 783720898263105580) (lf 1564735) (lf 1564735)) (node (lf 1585320401323098192) (lf 16846225512) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 42334217707533) (lf 3375457) (lf 8707908129171172032550) (lf 42334217707533)) (node (lf 103915460010125) (lf 6715398548333900709904) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933703852103) (lf 117659421818926) (lf 48933703852103) (lf 48933703852103)) (node (lf 1908841) (lf 1130537660042870852) (lf 1908841) (lf 1908841))) (node (node (lf 14161191059) (lf 774702703288090648) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 8264961083723387158552) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62128917192777) (lf 9298239982621621616704) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695761) (lf 6789149491433807593480) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 31337759301653) (lf 1080958476085461027) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953542169) (lf 105563585773596) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564384969) (lf 738675560435449868) (lf 14564384969) (lf 14564384969)) (node (lf 2072827) (lf 7969732111551181389844) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4764852231) (lf 3309875) (lf 134155988795496) (lf 4764852231)) (node (lf 127005875364007) (lf 1135030259721961539) (lf 127005875364007) (lf 127005875364007)) (node (lf 141300197744825) (lf 8855256905078282829868) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876131) (lf 1130511269615927332) (lf 1876131) (lf 1876131))) (node (node (lf 774704907278172292) (lf 3162479) (lf 140749837041720) (lf 774704907278172292)) (node (lf 131403384971431) (lf 7379562399781945344016) (lf 131403384971431) (lf 131403384971431)) (node (lf 128106595147973) (lf 900818886621462580) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 134150821412944) (lf 15906726091) (lf 15906726091))) (node (node (lf 10537312403) (lf 1135014318682636312) (lf 10537312403) (lf 10537312403)) (node (lf 134702859460757) (lf 9298122867041077215256) (lf 134702859460757) (lf 134702859460757)) (node (lf 14161584277) (lf 1080981565829988428) (lf 14161584277) (lf 14161584277)) (node (lf 7852679219) (lf 8560262102494514708488) (lf 7852679219) (lf 7852679219))) (node (node (lf 119309428007063) (lf 107214061273134) (lf 119309428007063) (lf 119309428007063)) (node (lf 105565532897432) (lf 123155772080156) (lf 105565532897432) (lf 105565532897432)) (node (lf 1007699) (lf 1107970729880502284) (lf 1007699) (lf 1007699)) (node (lf 9335178535360133824700) (lf 1153022669743390742) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 548871) (lf 3416479) (lf 129753513033766) (lf 548871)) (node (lf 10478164998020038606868) (lf 864791188308672547) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1466539) (lf 9297969747952281223198) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 10403102742) (lf 6510321693) (lf 6510321693))) (node (node (lf 79791760533807327459983364) (lf 3195205) (lf 9076626836764408348708) (lf 79791760533807327459983364)) (node (lf 3825508361) (lf 83572547584016) (lf 3825508361) (lf 3825508361)) (node (lf 97926681079912863791333380) (lf 9298122878036193493036) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 1130533259983028262) (lf 16443580645) (lf 16443580645))) (node (node (lf 96217938911367) (lf 3506557) (lf 140753058463824) (lf 96217938911367)) (node (lf 7583686673) (lf 5829873772398985314328) (lf 7583686673) (lf 7583686673)) (node (lf 59928820162629) (lf 9298023804341949300790) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091565) (lf 140754334679156) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 30238650327047) (lf 1080971123422527516) (lf 30238650327047) (lf 30238650327047)) (node (lf 105015777091751) (lf 8855211860285916020764) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426780905495) (lf 738675560167014408) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041812513980596) (lf 972854491232206860) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 7158066364012550996100) (lf 3195157) (lf 13153992772) (lf 7158066364012550996100)) (node (lf 999903581552459926) (lf 1135012670153392192) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8389107757) (lf 9298059819944828796958) (lf 8389107757) (lf 8389107757)) (node (lf 15101321375) (lf 16845930564) (lf 15101321375) (lf 15101321375))) (node (node (lf 5033287691) (lf 3211601) (lf 8560118003799113007142) (lf 5033287691)) (node (lf 8633859947400709554314) (lf 9297870661063897497616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15503794375) (lf 864786791067549742) (lf 15503794375) (lf 15503794375)) (node (lf 6912794663) (lf 140749837656120) (lf 6912794663) (lf 6912794663))) (node (node (lf 79724190736521) (lf 1008885487811190800) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308936883) (lf 774702703892070424) (lf 16308936883) (lf 16308936883)) (node (lf 130856783528134) (lf 9298059838636526469184) (lf 130856783528134) (lf 130856783528134)) (node (lf 132507192058031) (lf 9127460872) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 100615985488007) (lf 10603749406) (lf 100615985488007) (lf 100615985488007)) (node (lf 1515577) (lf 7084369465202851627036) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 1130534357481406472) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986683961) (lf 9076536752677232869390) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 11074117765) (lf 3408159) (lf 15972810832) (lf 11074117765)) (node (lf 125905692565637) (lf 123151745384515) (lf 125905692565637) (lf 125905692565637)) (node (lf 4228309039) (lf 95669054717996) (lf 4228309039) (lf 4228309039)) (node (lf 1153045214564942040) (lf 16846274670) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 81000834017446539126980612) (lf 3490145) (lf 882806687403638840) (lf 81000834017446539126980612)) (node (lf 1062952877763674276) (lf 7895990169053459496976) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 57729259986953) (lf 131953073193006) (lf 57729259986953) (lf 57729259986953)) (node (lf 860233) (lf 138001997496390) (lf 860233) (lf 860233))) (node (node (lf 1220629) (lf 810731500307120152) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 8855301930079440338968) (lf 101716973740181) (lf 101716973740181)) (node (lf 12396716465226405969936) (lf 1135017065582264392) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 13577312605488510992464) (lf 7969741112153366380552) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 48932092846103) (lf 1135001672419401772) (lf 48932092846103) (lf 48932092846103)) (node (lf 3825639449) (lf 9298059818845317169180) (lf 3825639449) (lf 3825639449)) (node (lf 15101272265) (lf 882790748511567884) (lf 15101272265) (lf 15101272265)) (node (lf 14020088513050675347548) (lf 90170020102166) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 9597689991) (lf 3408183) (lf 17181802604) (lf 9597689991)) (node (lf 1035923583015338118) (lf 1135039060579942512) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1153027620231151800) (lf 864785691555921964) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892515) (lf 1130531060825522212) (lf 1892515) (lf 1892515))) (node (node (lf 25840603750411) (lf 3457393) (lf 1153056756886061112) (lf 25840603750411)) (node (lf 131403384938639) (lf 105562780467216) (lf 131403384938639) (lf 131403384938639)) (node (lf 128106595147913) (lf 963869282075770932) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224444023324234301610) (lf 17181139024) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10537345173) (lf 13087473688) (lf 10537345173) (lf 10537345173)) (node (lf 9002857885867424759956) (lf 9298239960631389061144) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443449541) (lf 15033172044) (lf 16443449541) (lf 16443449541)) (node (lf 16577880243) (lf 1153049057083326472) (lf 16577880243) (lf 16577880243))) (node (node (lf 119309428007049) (lf 1135002774548742190) (lf 119309428007049) (lf 119309428007049)) (node (lf 499739) (lf 6420241643651337650206) (lf 499739) (lf 499739)) (node (lf 1810635) (lf 1130494775464869902) (lf 1810635) (lf 1810635)) (node (lf 141303419248833) (lf 101166076067876) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 17181229094) (lf 1204357)) (node (lf 990878240020267148) (lf 1135007169977540662) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2056363) (lf 8264961087021922041886) (lf 2056363) (lf 2056363)) (node (lf 1843421) (lf 1044920335768289302) (lf 1843421) (lf 1843421))) (node (node (lf 84122371432581) (lf 3162439) (lf 8560181053094384680996) (lf 84122371432581)) (node (lf 860217) (lf 7084252365015470014480) (lf 860217) (lf 860217)) (node (lf 13490495621) (lf 123156845821996) (lf 13490495621) (lf 13490495621)) (node (lf 15906676933) (lf 882806692436803640) (lf 15906676933) (lf 15906676933))) (node (node (lf 6420178585566483398790) (lf 734170311808974864) (lf 8781713156148537688168) (lf 6420178585566483398790)) (node (lf 4362444817) (lf 7895909108658213191704) (lf 4362444817) (lf 4362444817)) (node (lf 100344827939109294114947140) (lf 8265042165009354391606) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080994218402152620) (lf 78074452492296) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 87421443301523) (lf 10469531676) (lf 87421443301523) (lf 87421443301523)) (node (lf 135802102669463) (lf 6715398554930970476572) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748167) (lf 828747552714588168) (lf 119311441748167) (lf 119311441748167)) (node (lf 135805995245751) (lf 90169483231246) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 2483101701) (lf 3211543) (lf 134153572876356) (lf 2483101701)) (node (lf 319523) (lf 12886237248) (lf 319523) (lf 319523)) (node (lf 12953559197) (lf 8855446048566051340318) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 1269840) (lf 1843297) (lf 1843297))) (node (node (lf 11476787339) (lf 3424599) (lf 891803991053746214) (lf 11476787339)) (node (lf 3020201997) (lf 6715389541134645952528) (lf 3020201997) (lf 3020201997)) (node (lf 14430036103) (lf 900815588086579246) (lf 14430036103) (lf 14430036103)) (node (lf 15638257831) (lf 138001863278660) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731948684) (lf 1135014318145765392) (lf 9731948684) (lf 9731948684)) (node (lf 8929043885775664726162) (lf 8855220865286147522584) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130856783495310) (lf 1080969471202000960) (lf 130856783495310) (lf 130856783495310)) (node (lf 1080995317913796782) (lf 130851011411976) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 6715326495144419672198) (lf 810742494416699427) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825655861) (lf 9297978754052024352796) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348761) (lf 140747891343368) (lf 53332287348761) (lf 53332287348761)) (node (lf 7047159865) (lf 1153003977911222292) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 13221798021) (lf 3195173) (lf 127557845188696) (lf 13221798021)) (node (lf 1026919682161262724) (lf 138551552344140) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575599) (lf 7896017206044386557996) (lf 12953575599) (lf 12953575599)) (node (lf 843877) (lf 2097307) (lf 843877) (lf 843877))) (node (node (lf 86321394720901) (lf 3309923) (lf 9002902921859335503928) (lf 86321394720901)) (node (lf 1062952877763625100) (lf 6715425569931664982032) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 57730333745221) (lf 8264961099116549947444) (lf 57730333745221) (lf 57730333745221)) (node (lf 131957033582820) (lf 1130533262130511942) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 29139004465157) (lf 83567984533528) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702322573461) (lf 7896107267041817853976) (lf 134702322573461) (lf 134702322573461)) (node (lf 1990867) (lf 117661166649416) (lf 1990867) (lf 1990867)) (node (lf 141303419347177) (lf 7231952413996934955016) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10330428896601853558792) (lf 11543273516) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 466969) (lf 1134992876326453276) (lf 466969) (lf 466969)) (node (lf 1008925627905540248) (lf 137998105182220) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 114852565098911132447113276) (lf 135249997512726) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 10134610055) (lf 3359035) (lf 17181868148) (lf 10134610055)) (node (lf 3825524773) (lf 16912769148) (lf 3825524773) (lf 3825524773)) (node (lf 1597507) (lf 9298023798844391161900) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 140748495478820) (lf 1990851) (lf 1990851))) (node (node (lf 87420906365067) (lf 3408249) (lf 1107993268392165444) (lf 87420906365067)) (node (lf 1071961176664260750) (lf 9298059812248247402512) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 128107668906121) (lf 12080218164) (lf 128107668906121) (lf 128107668906121)) (node (lf 68727060930637) (lf 1130537661385048152) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 99516339626117) (lf 878296495806578716) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499191) (lf 7084261378811794538524) (lf 1499191) (lf 1499191)) (node (lf 16443285653) (lf 9298167937122211463254) (lf 16443285653) (lf 16443285653)) (node (lf 8389566579) (lf 90169349013516) (lf 8389566579) (lf 8389566579))) (node (node (lf 7969822186296669536392) (lf 11677491246) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1007679) (lf 7895981169550786134046) (lf 1007679) (lf 1007679)) (node (lf 1827019) (lf 1044920335231418382) (lf 1827019) (lf 1827019)) (node (lf 1157563658807279808) (lf 118758262374436) (lf 1157563658807279808) (lf 1157563658807279808))))) (node (node (node (node (lf 1204359) (lf 3178765) (lf 118759604551736) (lf 1204359)) (node (lf 1302559) (lf 105558217064483) (lf 1302559) (lf 1302559)) (node (lf 4362575925) (lf 7896071241543333707806) (lf 4362575925) (lf 4362575925)) (node (lf 1810589) (lf 16845668388) (lf 1810589) (lf 1810589))) (node (node (lf 684626317392527492) (lf 3342663) (lf 8560262117887677497380) (lf 684626317392527492)) (node (lf 3154485291) (lf 9297861653864642740240) (lf 3154485291) (lf 3154485291)) (node (lf 1630279) (lf 7896017207143898185774) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 138001057972280) (lf 15369543845) (lf 15369543845))) (node (node (lf 44531361898509) (lf 878296495001272336) (lf 44531361898509) (lf 44531361898509)) (node (lf 925761) (lf 6346391613663047041048) (lf 925761) (lf 925761)) (node (lf 100344827939107644646129676) (lf 117659958689846) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1957999) (lf 6124994647185017716744) (lf 1957999) (lf 1957999))) (node (node (lf 100615985504407) (lf 783715955963707422) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802505322647) (lf 7895990175650529263644) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804250415255) (lf 1130512367248523272) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805928128694) (lf 118756785979406) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 4630618117) (lf 3522841) (lf 118760544075846) (lf 4630618117)) (node (lf 1368227) (lf 963880277192015939) (lf 1368227) (lf 1368227)) (node (lf 16980091061) (lf 6641611587432091074604) (lf 16980091061) (lf 16980091061)) (node (lf 12986944728738600517712) (lf 14496522328) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 15944059559947) (lf 3391835) (lf 140748629082150) (lf 15944059559947)) (node (lf 90673421238057828838834188) (lf 7895981161854204739600) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535120453701) (lf 1080959575597350958) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 1130531062973005892) (lf 16577781959) (lf 16577781959))) (node (node (lf 3422724115) (lf 13087408144) (lf 3422724115) (lf 3422724115)) (node (lf 31339638464533) (lf 810731500911099928) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535388905489) (lf 9298122889031309770816) (lf 44535388905489) (lf 44535388905489)) (node (lf 7584211053) (lf 7969732104954111623176) (lf 7584211053) (lf 7584211053))) (node (node (lf 7896026205551489900678) (lf 900827139401121836) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825655833) (lf 7896071240443822080028) (lf 3825655833) (lf 3825655833)) (node (lf 53332287234073) (lf 698140415009931276) (lf 53332287234073) (lf 53332287234073)) (node (lf 1693418338057388088) (lf 9932767252) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 2617319431) (lf 3260711) (lf 135254426697816) (lf 2617319431)) (node (lf 30239724199943) (lf 1008923977362178134) (lf 30239724199943) (lf 30239724199943)) (node (lf 12819226783) (lf 98967589650476) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 1130494776941264932) (lf 1892581) (lf 1892581))) (node (node (lf 6346382602072256233604) (lf 3195245) (lf 1062950674377605176) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 98965710602256) (lf 7449468967) (lf 7449468967)) (node (lf 57730333745161) (lf 7896071253637961613364) (lf 57730333745161) (lf 57730333745161)) (node (lf 131957033566408) (lf 138004279394384) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 86321931657363) (lf 1008913529116033048) (lf 86321931657363) (lf 86321931657363)) (node (lf 101716973625493) (lf 1134990677303197720) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309182611) (lf 9298239987019668127816) (lf 16309182611) (lf 16309182611)) (node (lf 140753663541484) (lf 9076680864566774104072) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 84122774184073) (lf 900815587817930787) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288703129) (lf 9298122869240100470812) (lf 106115288703129) (lf 106115288703129)) (node (lf 778315) (lf 1130531059214909452) (lf 778315) (lf 778315)) (node (lf 141304224653501) (lf 6789149499130388987926) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 8560036937906308562980) (lf 13355901063)) (node (lf 319497) (lf 6420151563962208682000) (lf 319497) (lf 319497)) (node (lf 680003) (lf 109962706092076) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 1130511269750145062) (lf 1876069) (lf 1876069))) (node (node (lf 96216999387271) (lf 3539321) (lf 140750776565830) (lf 96216999387271)) (node (lf 4362461229) (lf 1080943082922934288) (lf 4362461229) (lf 4362461229)) (node (lf 8560262138234951729288) (lf 9298167918430513791028) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68726792233005) (lf 1130534363923857512) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 6641530511650192507012) (lf 819740898585133084) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93694038668630720082395158) (lf 9297870667660967264284) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098997070428668052) (lf 9298240000213807661152) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 7852564533) (lf 118756651761676) (lf 7852564533) (lf 7852564533))) (node (node (lf 253979) (lf 1008913530995081268) (lf 253979) (lf 253979)) (node (lf 1548467) (lf 6641611579735509680158) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 9932333076) (lf 2056403) (lf 2056403)) (node (lf 3187075) (lf 134151425392676) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 11140726822) (lf 90117)) (node (lf 1286173) (lf 12080930868) (lf 1286173) (lf 1286173)) (node (lf 1564843) (lf 9297942726354516951070) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 85222083919892) (lf 1810525) (lf 1810525))) (node (node (lf 40133852274697) (lf 3522881) (lf 7969822192339821985828) (lf 40133852274697)) (node (lf 466981) (lf 684626313297985552) (lf 466981) (lf 466981)) (node (lf 1613893) (lf 11543347244) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 1044926383417786406) (lf 7852564549) (lf 7852564549))) (node (node (lf 96217938911371) (lf 3416479) (lf 1062977062656868432) (lf 96217938911371)) (node (lf 925743) (lf 123154966773776) (lf 925743) (lf 925743)) (node (lf 1925323) (lf 7379562420672666271798) (lf 1925323) (lf 1925323)) (node (lf 139104127639725) (lf 1130537662727225452) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 47832447000599) (lf 107212853313564) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107957927) (lf 7084324429206577840156) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106488855) (lf 698140414741495816) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664461493) (lf 9002749775282748817420) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1597579) (lf 3244303) (lf 135252279214136) (lf 1597579)) (node (lf 86441664369572064459407374) (lf 1008911876090257472) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4094074909) (lf 7896107270340352737310) (lf 4094074909) (lf 4094074909)) (node (lf 6376054815) (lf 13153894427) (lf 6376054815) (lf 6376054815))) (node (node (lf 900803498022609028) (lf 3457357) (lf 1153056755543883812) (lf 900803498022609028)) (node (lf 15772000427) (lf 6715326490739862650896) (lf 15772000427) (lf 15772000427)) (node (lf 98531217821732469624815622) (lf 8264961095818015064110) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 1071957876786708536) (lf 7449927751) (lf 7449927751))) (node (node (lf 44531361882121) (lf 107212048007184) (lf 44531361882121) (lf 44531361882121)) (node (lf 92487031301390908245950482) (lf 86871619387416) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14966907023) (lf 7896107289032050409536) (lf 14966907023) (lf 14966907023)) (node (lf 16175194347) (lf 101164197019656) (lf 16175194347) (lf 16175194347))) (node (node (lf 100615985488019) (lf 1008893184392585246) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076626847213796245654) (lf 8264952078723155656732) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571222) (lf 1044920334828765192) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986913337) (lf 7305649321597894688782) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 11074084997) (lf 3490077) (lf 14496235600) (lf 11074084997)) (node (lf 88255274414894044026257412) (lf 13423370312) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592311) (lf 7895990184446622285868) (lf 4362592311) (lf 4362592311)) (node (lf 141302345490649) (lf 15838961772) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 24740957888517) (lf 3408225) (lf 1153049059096592422) (lf 24740957888517)) (node (lf 130304812884133) (lf 7084333429808762830864) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729796874311) (lf 8855446057362144362542) (lf 57729796874311) (lf 57729796874311)) (node (lf 860263) (lf 1107993270875504708) (lf 860263) (lf 860263))) (node (node (lf 12013723795) (lf 878296495538143256) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 100065759117336) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750363153) (lf 131954281152576) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584194665) (lf 7231871349203642138632) (lf 7584194665) (lf 7584194665))) (node (node (lf 48929945346069) (lf 1080971124496269356) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362543157) (lf 900805692481929244) (lf 4362543157) (lf 4362543157)) (node (lf 14564384921) (lf 747682759690207244) (lf 14564384921) (lf 14564384921)) (node (lf 2056435) (lf 1153022669609173012) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2617434119) (lf 3391797) (lf 135255500439656) (lf 2617434119)) (node (lf 127005338427527) (lf 15033172035) (lf 127005338427527) (lf 127005338427527)) (node (lf 141300197728441) (lf 9297978762848117375020) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925351) (lf 891802896575283236) (lf 1925351) (lf 1925351))) (node (node (lf 774704907479523460) (lf 3244399) (lf 1153049060304551992) (lf 774704907479523460)) (node (lf 131403384971407) (lf 864770298393133072) (lf 131403384971407) (lf 131403384971407)) (node (lf 110514274869385) (lf 8265042163909842763828) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726059) (lf 138005084799056) (lf 15906726059) (lf 15906726059))) (node (node (lf 12147925139) (lf 10200834072) (lf 12147925139) (lf 12147925139)) (node (lf 134702322458773) (lf 117657945423896) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832836805) (lf 14362001484) (lf 14832836805) (lf 14832836805)) (node (lf 16577896691) (lf 1153040260990173192) (lf 16577896691) (lf 16577896691))) (node (node (lf 101715094446217) (lf 963865988708352046) (lf 101715094446217) (lf 101715094446217)) (node (lf 105565532881048) (lf 9298239962830412316700) (lf 105565532881048) (lf 105565532881048)) (node (lf 104576584825608356753915930) (lf 1130538755796418572) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304224686305) (lf 1044917583902015510) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 130853024677926) (lf 77978150488493595035746308)) (node (lf 10478164998020038606860) (lf 864791188510081078) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1466523) (lf 98966650126366) (lf 1466523) (lf 1466523)) (node (lf 8389369933) (lf 16845553686) (lf 8389369933) (lf 8389369933))) (node (node (lf 84122371432583) (lf 3227973) (lf 7305793448880598712356) (lf 84122371432583)) (node (lf 7046897701) (lf 5829873768000938803216) (lf 7046897701) (lf 7046897701)) (node (lf 11953940559313576148996) (lf 117659287601196) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241477) (lf 1130534359494672422) (lf 15638241477) (lf 15638241477))) (node (node (lf 10671480967) (lf 3539325) (lf 1071986461069115472) (lf 10671480967)) (node (lf 532525) (lf 6420169582758764707864) (lf 532525) (lf 532525)) (node (lf 44535388872717) (lf 105565330604086) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590573) (lf 140753998405750) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 47830836371463) (lf 1134996726765027356) (lf 47830836371463) (lf 47830836371463)) (node (lf 135802505339063) (lf 9297933718055750565916) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151174) (lf 1130493675550572552) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023543) (lf 1062926485121794060) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1089541) (lf 3277077) (lf 118760409858116) (lf 1089541)) (node (lf 999903581552459918) (lf 1135012667535679552) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8389107741) (lf 109961766567966) (lf 8389107741) (lf 8389107741)) (node (lf 1827031) (lf 13288824902) (lf 1827031) (lf 1827031))) (node (node (lf 9597722763) (lf 3244369) (lf 9076626837863919976486) (lf 9597722763)) (node (lf 1417261) (lf 86871082516496) (lf 1417261) (lf 1417261)) (node (lf 13490512007) (lf 7896071250339426730030) (lf 13490512007) (lf 13490512007)) (node (lf 16040927463) (lf 891820488761327684) (lf 16040927463) (lf 16040927463))) (node (node (lf 79724123619464) (lf 1008913528579162128) (lf 79724123619464) (lf 79724123619464)) (node (lf 12282388627) (lf 7895981166252251250712) (lf 12282388627) (lf 12282388627)) (node (lf 122059348295822) (lf 109964048269376) (lf 122059348295822) (lf 122059348295822)) (node (lf 16175194287) (lf 118756383326216) (lf 16175194287) (lf 16175194287))) (node (node (lf 118208171532423) (lf 13087522846) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953558581) (lf 7379517370382741323804) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777753) (lf 1130537656016338952) (lf 1777753) (lf 1777753)) (node (lf 7852597337) (lf 9076626824669780443150) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 13221601413) (lf 3440927) (lf 16375513168) (lf 13221601413)) (node (lf 810742502000967812) (lf 123158389325900) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4228309023) (lf 6715425585324827770924) (lf 4228309023) (lf 4228309023)) (node (lf 140752589668572) (lf 16510050422) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 86321394720907) (lf 3514795) (lf 8560172056890246201400) (lf 86321394720907)) (node (lf 1062944631225090188) (lf 8264925050528321617936) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933703852101) (lf 138550143057966) (lf 48933703852101) (lf 48933703852101)) (node (lf 132506789404873) (lf 1130522267014070342) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 15944596496403) (lf 878300893584719896) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702591025331) (lf 9298023787849274884120) (lf 134702591025331) (lf 134702591025331)) (node (lf 12396716473473078722576) (lf 13422395464) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132507192107241) (lf 8707610875103090622472) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 31337759285257) (lf 1135014320024813612) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543129) (lf 109961632350236) (lf 4362543129) (lf 4362543129)) (node (lf 15101272217) (lf 1130511268005314572) (lf 15101272217) (lf 15101272217)) (node (lf 14020088513050675347516) (lf 101165136543766) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 10134560903) (lf 3424567) (lf 135255903092846) (lf 10134560903)) (node (lf 1035927981061849222) (lf 16107462768) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 140750441922748) (lf 7896071249239915102252) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990891) (lf 1062939682415673380) (lf 1990891) (lf 1990891))) (node (node (lf 25840603750407) (lf 3482023) (lf 7969885260326791331908) (lf 25840603750407)) (node (lf 855780147877691534) (lf 900799095412162576) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 128107668906181) (lf 1008905279020564532) (lf 128107668906181) (lf 128107668906181)) (node (lf 1941613) (lf 17181925456) (lf 1941613) (lf 1941613))) (node (node (lf 99516071190661) (lf 711654507528044572) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002839869819446395028) (lf 131951596797976) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564237461) (lf 16107044940) (lf 14564237461) (lf 14564237461)) (node (lf 16309182643) (lf 1153056753664835592) (lf 16309182643) (lf 16309182643))) (node (node (lf 828746454143238280) (lf 1135014320159031342) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1007677) (lf 6641602572536254922782) (lf 1007677) (lf 1007677)) (node (lf 2056413) (lf 828747553117241358) (lf 2056413) (lf 2056413)) (node (lf 141304157569248) (lf 107763145932836) (lf 141304157569248) (lf 141304157569248))))) (node (node (node (node (lf 1335429) (lf 3178761) (lf 107764488110136) (lf 1335429)) (node (lf 990895282651873428) (lf 12215148598) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2056347) (lf 100066161770526) (lf 2056347) (lf 2056347)) (node (lf 16980386013) (lf 1107970730551590934) (lf 16980386013) (lf 16980386013))) (node (node (lf 110510650499205) (lf 3211591) (lf 9002902910864219226148) (lf 110510650499205)) (node (lf 860169) (lf 7379400270195359711248) (lf 860169) (lf 860169)) (node (lf 125907571875973) (lf 9298239971626505338924) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676901) (lf 1130511270958104632) (lf 15906676901) (lf 15906676901))) (node (node (lf 1187857) (lf 878285499884830736) (lf 1153056760107286632) (lf 1187857)) (node (lf 7583834157) (lf 8855139800492854706200) (lf 7583834157) (lf 7583834157)) (node (lf 100344237589254090412032012) (lf 109963377180726) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135039063399415980) (lf 81372987424776) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 100615582834835) (lf 13087506460) (lf 100615582834835) (lf 100615582834835)) (node (lf 100617327796375) (lf 7084333436405832597532) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110881991) (lf 1130504670667014152) (lf 122610110881991) (lf 122610110881991)) (node (lf 135805189939383) (lf 91268994875406) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4630585349) (lf 3277079) (lf 135253084520516) (lf 4630585349)) (node (lf 352291) (lf 12885450816) (lf 352291) (lf 352291)) (node (lf 16980123837) (lf 123155906297886) (lf 16980123837) (lf 16980123837)) (node (lf 53332690018385) (lf 2056272) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 13624270987) (lf 3490135) (lf 972868784883367974) (lf 13624270987)) (node (lf 7315234853) (lf 7084324422609508073488) (lf 7315234853) (lf 7315234853)) (node (lf 15503777927) (lf 7896107279136445759534) (lf 15503777927) (lf 15503777927)) (node (lf 16577847527) (lf 972885282054144068) (lf 16577847527) (lf 16577847527))) (node (node (lf 9731948680) (lf 9663963152) (lf 9731948680) (lf 9731948680)) (node (lf 1482805) (lf 95667712540696) (lf 1482805) (lf 1482805)) (node (lf 1071978770662473870) (lf 1135012667535753280) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1974385) (lf 134149546344456) (lf 1974385) (lf 1974385))) (node (node (lf 7895918115861830975622) (lf 810742501865848876) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543159) (lf 100066027552796) (lf 4362543159) (lf 4362543159)) (node (lf 5973401673) (lf 140754333794312) (lf 5973401673) (lf 5973401673)) (node (lf 1693418338862825560) (lf 90169885884436) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 7231862348606289805445) (lf 3309861) (lf 129756868477016) (lf 7231862348606289805445)) (node (lf 8412526040113556504708) (lf 1335372) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575583) (lf 8264952087519248678956) (lf 12953575583) (lf 12953575583)) (node (lf 876647) (lf 2097275) (lf 876647) (lf 876647))) (node (node (lf 95117487743109) (lf 3342691) (lf 9076689898154307928120) (lf 95117487743109)) (node (lf 1433647) (lf 7084360451406527102992) (lf 1433647) (lf 1433647)) (node (lf 57729259970569) (lf 100067638165556) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992019110461640) (lf 140754334302278) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10182836931263069331474) (lf 107212584878104) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 103916265447589) (lf 8855337958876459368472) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728659) (lf 8855446071655795523656) (lf 1728659) (lf 1728659)) (node (lf 1153054011731837160) (lf 7305739390291907379208) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10330573028832560988180) (lf 13087637548) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115288719541) (lf 10469605404) (lf 106115288719541) (lf 106115288719541)) (node (lf 778333) (lf 972862741059141644) (lf 778333) (lf 778333)) (node (lf 141304224719085) (lf 17181098006) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11208351879) (lf 3391803) (lf 17181884534) (lf 11208351879)) (node (lf 2617548809) (lf 16912449603) (lf 2617548809) (lf 2617548809)) (node (lf 565315) (lf 105564659515436) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 828753601303609382) (lf 1990819) (lf 1990819))) (node (node (lf 96216999387275) (lf 3424633) (lf 140750642348100) (lf 96216999387275)) (node (lf 1071961176664227982) (lf 109960827043856) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1044953874296258756) (lf 8265105214304626065460) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 68727060930605) (lf 1130538760896692312) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10537312389) (lf 783715955829489692) (lf 10537312389) (lf 10537312389)) (node (lf 31339772796951) (lf 7379409283991684235292) (lf 31339772796951) (lf 31339772796951)) (node (lf 1098999269854691524) (lf 123159664394326) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7852679221) (lf 91268860657676) (lf 7852679221) (lf 7852679221))) (node (node (lf 972878684850667656) (lf 13087653934) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 417835) (lf 8264916051025648255006) (lf 417835) (lf 417835)) (node (lf 2056415) (lf 1130531059349127182) (lf 2056415) (lf 2056415)) (node (lf 141303352131776) (lf 127554355527716) (lf 141303352131776) (lf 141303352131776))))) (node (node (node (node (lf 1335431) (lf 3195149) (lf 127555697705016) (lf 1335431)) (node (lf 10551816850382935736334) (lf 105558217089088) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362575917) (lf 8855301933377975222302) (lf 4362575917) (lf 4362575917)) (node (lf 16980353181) (lf 11141341222) (lf 16980353181) (lf 16980353181))) (node (node (lf 7379382255801213173892) (lf 3457353) (lf 9076770951952484466724) (lf 7379382255801213173892)) (node (lf 3154468875) (lf 85771570872336) (lf 3154468875) (lf 3154468875)) (node (lf 56630687899719) (lf 98967723868206) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003074085041038983332) (lf 972878682836893752) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1140973577) (lf 783715955024183312) (lf 1140973577) (lf 1140973577)) (node (lf 925713) (lf 7379409281792660979736) (lf 925713) (lf 925713)) (node (lf 100344827939109294114897932) (lf 123157516910646) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856929839) (lf 7305586267904576503816) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 118208171548823) (lf 864777994370547742) (lf 118208171548823) (lf 118208171548823)) (node (lf 135801968320663) (lf 9297942725255005323292) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164807) (lf 85221278613512) (lf 135804116164807) (lf 135804116164807)) (node (lf 1112522164304265398) (lf 130851414065166) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4630683653) (lf 3375389) (lf 127556637229126) (lf 4630683653)) (node (lf 1400995) (lf 1080973874818842696) (lf 1400995) (lf 1400995)) (node (lf 12684992669) (lf 6715398563727063498796) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457348696) (lf 16846094424) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 42333143932939) (lf 3490139) (lf 8560262118987189125158) (lf 42333143932939)) (node (lf 95119232770189) (lf 8855211853688846254096) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933166964805) (lf 1135002771931103278) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781927) (lf 1062957274601717828) (lf 16577781927) (lf 16577781927))) (node (node (lf 3422740499) (lf 878287699444989976) (lf 3422740499) (lf 3422740499)) (node (lf 64325255864341) (lf 8264952076524132401176) (lf 64325255864341) (lf 64325255864341)) (node (lf 62128917192781) (lf 117660629778496) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 8707601867903835865096) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7896026205551422750854) (lf 94568939356204) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 466999) (lf 8265006121918684200988) (lf 466999) (lf 466999)) (node (lf 6510288921) (lf 10403020812) (lf 6510288921) (lf 6510288921)) (node (lf 1693417238545760312) (lf 127553281785876) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 4764803079) (lf 3326247) (lf 17181638744) (lf 4764803079)) (node (lf 56628540203047) (lf 14362632278) (lf 56628540203047) (lf 56628540203047)) (node (lf 864796144030826654) (lf 7084369473998944649260) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1925349) (lf 828752501791981604) (lf 1925349) (lf 1925349))) (node (node (lf 702640716170477700) (lf 3244397) (lf 1071957873766563896) (lf 702640716170477700)) (node (lf 7449468943) (lf 7084369458605781860368) (lf 7449468943) (lf 7449468943)) (node (lf 99135754527527676485877828) (lf 8265006135112823734324) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449976939) (lf 129752774836304) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516071190675) (lf 1080953530968047640) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025317) (lf 10201169944) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564352197) (lf 131954818023496) (lf 14564352197) (lf 14564352197)) (node (lf 140753663541480) (lf 1044909887320621064) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 101715094462613) (lf 900815587818102830) (lf 101715094462613) (lf 101715094462613)) (node (lf 105565532897460) (lf 117658213859356) (lf 105565532897460) (lf 105565532897460)) (node (lf 1007711) (lf 1062934733606715404) (lf 1007711) (lf 1007711)) (node (lf 9445872513900345131196) (lf 7305658333195195957270) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13356032135) (lf 3375425) (lf 8707610890496253411364) (lf 13356032135)) (node (lf 860199) (lf 6641512492847125954576) (lf 860199) (lf 860199)) (node (lf 1614019) (lf 963864884029259820) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 1130512369261789222) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731956871) (lf 3187075) (lf 1062968266563715152) (lf 9731956871)) (node (lf 3154485265) (lf 1134986279256686608) (lf 3154485265) (lf 3154485265)) (node (lf 1044953874296258696) (lf 123157382692916) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 110016824881924623630630988) (lf 1130537662458789992) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1237015) (lf 864780749122306076) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 86871887822876) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269451923604) (lf 131956428636256) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16980549875) (lf 127552744914956) (lf 16980549875) (lf 16980549875))) (node (node (lf 1286299) (lf 1080962877555081268) (lf 1286299) (lf 1286299)) (node (lf 1548459) (lf 7084333437505344225310) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 10403086356) (lf 1728667) (lf 1728667)) (node (lf 3195139) (lf 135250937036836) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 155653) (lf 3326211) (lf 118758396592166) (lf 155653)) (node (lf 10478020865789331144716) (lf 12080144436) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564827) (lf 95668115193886) (lf 1564827) (lf 1564827)) (node (lf 6510321741) (lf 1044920335634071572) (lf 6510321741) (lf 6510321741))) (node (node (lf 4899086345) (lf 3547567) (lf 8560118002699601379364) (lf 4899086345)) (node (lf 303113) (lf 7895891089861657165840) (lf 303113) (lf 303113)) (node (lf 11953940561512800755778) (lf 8265105209906579554348) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 6778560549) (lf 1130531060959739942) (lf 6778560549) (lf 6778560549))) (node (node (lf 10671480971) (lf 3441021) (lf 1071984262045827152) (lf 10671480971)) (node (lf 4362461201) (lf 131951059927056) (lf 4362461201) (lf 4362461201)) (node (lf 1663115) (lf 8265006136212335362102) (lf 1663115) (lf 1663115)) (node (lf 139104396091621) (lf 1108016360619688046) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 30238650327059) (lf 963877533110681628) (lf 30238650327059) (lf 30238650327059)) (node (lf 101717107957911) (lf 774704902915325980) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426915254295) (lf 10402988040) (lf 65426915254295) (lf 65426915254295)) (node (lf 16980549813) (lf 828739302619283468) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1335443) (lf 3326223) (lf 17181376568) (lf 1335443)) (node (lf 855771350710796430) (lf 1080971125838446656) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8389107765) (lf 8265042151815214858270) (lf 8389107765) (lf 8389107765)) (node (lf 15101321431) (lf 13154607172) (lf 15101321431) (lf 15101321431))) (node (node (lf 1138699) (lf 3490125) (lf 7231952430489609371686) (lf 1138699)) (node (lf 11745452171) (lf 7084261372214724771856) (lf 11745452171) (lf 11745452171)) (node (lf 12027736550504384708614) (lf 100067235512366) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986798663) (lf 1130537659237564472) (lf 7986798663) (lf 7986798663))) (node (node (lf 5435957261) (lf 963849490866397200) (lf 5435957261) (lf 5435957261)) (node (lf 12282405043) (lf 6420241640352802766872) (lf 12282405043) (lf 12282405043)) (node (lf 16040648847) (lf 8265042170506912530496) (lf 16040648847) (lf 16040648847)) (node (lf 132507192090799) (lf 107761266884616) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118208171532435) (lf 1134993975838007326) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651826838) (lf 8855247889082935050268) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076770979996205891734) (lf 1130531058946473992) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986815065) (lf 8560027918612425900046) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 13221568645) (lf 3522845) (lf 15570108496) (lf 13221568645)) (node (lf 99517413499013) (lf 117660831105100) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592303) (lf 8264925065921484406828) (lf 4362592303) (lf 4362592303)) (node (lf 141302345474265) (lf 16846258284) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 42333143932933) (lf 3440993) (lf 1153055656166457382) (lf 42333143932933)) (node (lf 130303739076749) (lf 7379481334988652527632) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120453641) (lf 123156980039726) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584161865) (lf 1130538759554515012) (lf 7584161865) (lf 7584161865))) (node (node (lf 14161207443) (lf 783715955561054232) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593222676) (lf 864774696439644184) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62127843385361) (lf 138551351017536) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584194641) (lf 7305658325498614562824) (lf 7584194641) (lf 7584194641))) (node (node (lf 31337759301641) (lf 1135001672419213347) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825639449) (lf 7896107269240841109532) (lf 3825639449) (lf 3825639449)) (node (lf 123709622509721) (lf 1130494775330652172) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056427) (lf 1044916484390387732) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4764917767) (lf 3424565) (lf 17181769832) (lf 4764917767)) (node (lf 819750800901554310) (lf 15033983072) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 106115624304824) (lf 100067101294636) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990887) (lf 1130512369127571492) (lf 1990887) (lf 1990887))) (node (node (lf 1171471) (lf 3285391) (lf 1153051259327840312) (lf 1171471)) (node (lf 105015105872015) (lf 8265006115321614434320) (lf 105015105872015) (lf 105015105872015)) (node (lf 128107668906183) (lf 9298059832039456702516) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943819) (lf 135250333057104) (lf 16040943819) (lf 16040943819))) (node (node (lf 86321931657349) (lf 10939990040) (lf 86321931657349) (lf 86321931657349)) (node (lf 6936804533563976614036) (lf 9298167903037351002136) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443482329) (lf 1080987063388209228) (lf 16443482329) (lf 16443482329)) (node (lf 16443662515) (lf 8707908112678497615880) (lf 16443662515) (lf 16443662515))) (node (node (lf 119307280490633) (lf 1008901984982138926) (lf 119307280490633) (lf 119307280490633)) (node (lf 516157) (lf 131951865233436) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 140747891376140) (lf 1827037) (lf 1827037)) (node (lf 141304224686273) (lf 140747555340310) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 134151559610406) (lf 1106053)) (node (lf 85837127663780156267462668) (lf 100060658843683) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056371) (lf 7379517371482252951582) (lf 2056371) (lf 2056371)) (node (lf 6241755165) (lf 738675561106538518) (lf 6241755165) (lf 6241755165))) (node (node (lf 110510650499207) (lf 3293509) (lf 7969876235535350530084) (lf 110510650499207)) (node (lf 7046733833) (lf 6420169578360718196752) (lf 7046733833) (lf 7046733833)) (node (lf 11953940561512599404548) (lf 8855446056262632734764) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638241445) (lf 1098969578946330662) (lf 15638241445) (lf 15638241445))) (node (node (lf 11745222791) (lf 3383707) (lf 140753863868496) (lf 11745222791)) (node (lf 368657) (lf 7084252369413516525592) (lf 368657) (lf 368657)) (node (lf 59928820162573) (lf 900819986133090358) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135039063399416036) (lf 76974940848136) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 47832447049751) (lf 1135014318951071772) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107859607) (lf 94568469331996) (lf 101717107859607) (lf 101717107859607)) (node (lf 103366625961301253300994070) (lf 747682759421771784) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986798679) (lf 140746884251660) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 872488965) (lf 3293461) (lf 127556503011396) (lf 872488965)) (node (lf 8191210140077751713934) (lf 1135014321366990912) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559221) (lf 10603823134) (lf 12953559221) (lf 12953559221)) (node (lf 14967038111) (lf 13288562758) (lf 14967038111) (lf 14967038111))) (node (node (lf 11476770955) (lf 3359063) (lf 1153022670817132582) (lf 11476770955)) (node (lf 24741897609229) (lf 6420241635954756255760) (lf 24741897609229) (lf 24741897609229)) (node (lf 118210990497927) (lf 8265006131814288850990) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577798375) (lf 1130512371275055172) (lf 16577798375) (lf 16577798375))) (node (node (lf 79724123619464) (lf 1080971122617221136) (lf 79724123619464) (lf 79724123619464)) (node (lf 16308953267) (lf 8855211858086892765208) (lf 16308953267) (lf 16308953267)) (node (lf 130855441318030) (lf 963875879145537600) (lf 130855441318030) (lf 130855441318030)) (node (lf 16040943791) (lf 127552476479496) (lf 16040943791) (lf 16040943791))) (node (node (lf 118209782210711) (lf 783720904101576748) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655861) (lf 819740899189112860) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348809) (lf 1107970729612066824) (lf 53332287348809) (lf 53332287348809)) (node (lf 7852597305) (lf 1071934784022380558) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 11074183301) (lf 3490079) (lf 16509747280) (lf 11074183301)) (node (lf 1026919682631049378) (lf 131954482479180) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4228243487) (lf 7084360466799689891884) (lf 4228243487) (lf 4228243487)) (node (lf 140752589668568) (lf 16846340214) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 95117487743115) (lf 3539297) (lf 1153029269094957112) (lf 95117487743115)) (node (lf 1062952877763674252) (lf 9297942718657935556624) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 57729796874309) (lf 7084369478396991160372) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388489) (lf 1044943975603830854) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 29139004465171) (lf 878307490654584856) (lf 29139004465171) (lf 29139004465171)) (node (lf 99517816152213) (lf 105563317338136) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 8265105225299742343240) (lf 1728595) (lf 1728595)) (node (lf 141303419363565) (lf 9002758780282980319240) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 48929945329673) (lf 11543085091) (lf 48929945329673) (lf 48929945329673)) (node (lf 532537) (lf 963856087936237596) (lf 532537) (lf 532537)) (node (lf 14564270233) (lf 891797947766325260) (lf 14564270233) (lf 14564270233)) (node (lf 14020088513050675216444) (lf 108861718052886) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 11208302727) (lf 3506487) (lf 17181818990) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 16107044931) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140750441922744) (lf 8265006130714777223212) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925315) (lf 1071946881670430756) (lf 1925315) (lf 1925315))) (node (node (lf 9961448974183116652550) (lf 3252619) (lf 972885277557784644) (lf 9961448974183116652550)) (node (lf 1071961176664260774) (lf 7896107262643771342864) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119310502109321) (lf 1080962874132234292) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129722712141) (lf 1044953871208480856) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10268876933) (lf 878288799225069596) (lf 10268876933) (lf 10268876933)) (node (lf 9002857884217955877012) (lf 138548666662936) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443449493) (lf 16912449612) (lf 16443449493) (lf 16443449493)) (node (lf 9224480056519836713138) (lf 78074720927756) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 972861642219094152) (lf 11677319203) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516147) (lf 7084324430306089467934) (lf 516147) (lf 516147)) (node (lf 1810587) (lf 882790748645785614) (lf 1810587) (lf 1810587)) (node (lf 141304157569216) (lf 108862657576996) (lf 141304157569216) (lf 141304157569216))))) (node (node (node (node (lf 1597573) (lf 3211529) (lf 108863999754296) (lf 1597573)) (node (lf 990895282651873420) (lf 12214362166) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9224227824150015983770) (lf 7379562407478526738462) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101304989) (lf 140754333909014) (lf 15101304989) (lf 15101304989))) (node (node (lf 110511187370117) (lf 3227975) (lf 9076689887159191650340) (lf 110511187370117)) (node (lf 7046897673) (lf 702640711807500304) (lf 7046897673) (lf 7046897673)) (node (lf 15369543813) (lf 131952938975276) (lf 15369543813) (lf 15369543813)) (node (lf 16443547845) (lf 1130512370469748792) (lf 16443547845) (lf 16443547845))) (node (node (lf 9346855575561) (lf 878287698908119056) (lf 9346855575561) (lf 9346855575561)) (node (lf 7583670289) (lf 9297861658262689251352) (lf 7583670289) (lf 7583670289)) (node (lf 100344827885064449117683724) (lf 1008906378532192310) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135037413930598572) (lf 1153002877594271752) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 118207768879251) (lf 774708756708950046) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968418983) (lf 7379481341585722294300) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415303) (lf 882790748243132424) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805928259798) (lf 101164599672846) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 1409392645) (lf 3408153) (lf 17181474884) (lf 1409392645)) (node (lf 417827) (lf 13087801408) (lf 417827) (lf 417827)) (node (lf 12685058221) (lf 131951999451166) (lf 12685058221) (lf 12685058221)) (node (lf 53332555800657) (lf 14496235547) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 7453250302387237781643) (lf 3539287) (lf 1044926379995037734) (lf 7453250302387237781643)) (node (lf 7315234829) (lf 7379472327789397770256) (lf 7315234829) (lf 7315234829)) (node (lf 8486466154191170060422) (lf 8265042160611307880494) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 1130522266879852612) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731932296) (lf 10939924496) (lf 9731932296) (lf 9731932296)) (node (lf 64325255864371) (lf 6715425574329711493144) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750395977) (lf 12885524544) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946281) (lf 135249057988616) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7896026205551489900690) (lf 819749701120606252) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953558553) (lf 7379562406379015110684) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973401625) (lf 1130481581190922252) (lf 5973401625) (lf 5973401625)) (node (lf 1693418338862825528) (lf 101165002326036) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 1105927) (lf 3326245) (lf 130856380121176) (lf 1105927)) (node (lf 1368103) (lf 622659) (lf 1368103) (lf 1368103)) (node (lf 12819292335) (lf 8855247897879028072492) (lf 12819292335) (lf 12819292335)) (node (lf 843811) (lf 2097403) (lf 843811) (lf 843811))) (node (node (lf 95118293082253) (lf 3359083) (lf 1153030368606601272) (lf 95118293082253)) (node (lf 3154468879) (lf 7379508356586416799760) (lf 3154468879) (lf 3154468879)) (node (lf 57730333810761) (lf 7379562419573154644020) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108541542600) (lf 138003205521488) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10182836929063844724740) (lf 963853888912908312) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916265447573) (lf 109961363914776) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309215443) (lf 9298167929425630068808) (lf 16309215443) (lf 16309215443)) (node (lf 1153054011731837160) (lf 828737103596027912) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10330573028832560988168) (lf 810743601377476654) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 101717107974297) (lf 8265105201110486532124) (lf 101717107974297) (lf 101717107974297)) (node (lf 761939) (lf 1130522263121756172) (lf 761939) (lf 761939)) (node (lf 141304224719069) (lf 7231862349700968775702) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13355835527) (lf 3506491) (lf 7231871364596804927524) (lf 13355835527)) (node (lf 7046750245) (lf 16913031292) (lf 7046750245) (lf 7046750245)) (node (lf 581699) (lf 900814488574951468) (lf 581699) (lf 581699)) (node (lf 1597603) (lf 1130504672680280102) (lf 1597603) (lf 1597603))) (node (node (lf 9731956875) (lf 3449251) (lf 9076843027138708570180) (lf 9731956875)) (node (lf 8781505959233624260750) (lf 963849490866470928) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 972888033719779464) (lf 117659824472116) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129722466349) (lf 1130533264412213352) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12147990677) (lf 878297595318222876) (lf 12147990677) (lf 12147990677)) (node (lf 65424767508503) (lf 711654508132024348) (lf 65424767508503) (lf 65424767508503)) (node (lf 990910679371776148) (lf 131955757547606) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8389566565) (lf 107761535320076) (lf 8389566565) (lf 8389566565))) (node (node (lf 972878684850651272) (lf 878307492533633076) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 94905178124558540946620442) (lf 8855211861385427648542) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826971) (lf 1098963530759962638) (lf 1826971) (lf 1826971)) (node (lf 1157563658807279808) (lf 129753378816036) (lf 1157563658807279808) (lf 1157563658807279808))))) (node (node (node (node (lf 1597575) (lf 3244301) (lf 129754720993336) (lf 1597575)) (node (lf 10551960965571011592206) (lf 107215269232704) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575901) (lf 9298023791147809767454) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 16845684774) (lf 1826911) (lf 1826911))) (node (node (lf 900799099506311300) (lf 3539273) (lf 8707908128071660404772) (lf 900799099506311300)) (node (lf 7181033515) (lf 6346391609265000529936) (lf 7181033515) (lf 7181033515)) (node (lf 12027736550504451858498) (lf 7084369475098456277038) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7449944167) (lf 1130522266074546232) (lf 7449944167) (lf 7449944167))) (node (node (lf 44531361898505) (lf 864780748316999696) (lf 44531361898505) (lf 44531361898505)) (node (lf 7583834129) (lf 711652309108768792) (lf 7583834129) (lf 7583834129)) (node (lf 16040681671) (lf 131953610063926) (lf 16040681671) (lf 16040681671)) (node (lf 1648379043718709350) (lf 1153003977105915912) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 100615582834823) (lf 900806791725080606) (lf 100615582834823) (lf 100615582834823)) (node (lf 7010591510958326464662) (lf 95667980976156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 137997836746760) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805122822326) (lf 135249460641806) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 4630814725) (lf 3391773) (lf 129755660517446) (lf 4630814725)) (node (lf 1466531) (lf 1135017070347386952) (lf 1466531) (lf 1466531)) (node (lf 16980091053) (lf 7084333445201925619756) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457348688) (lf 15570526312) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 24740957921293) (lf 3539291) (lf 9076770953051996094502) (lf 24740957921293)) (node (lf 130303739125925) (lf 9297933711458680799248) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259987013) (lf 11677564974) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 1130533261996294212) (lf 15503777959) (lf 15503777959))) (node (node (lf 10134659219) (lf 711652308504789016) (lf 10134659219) (lf 10134659219)) (node (lf 64324987297813) (lf 98966247473176) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395921) (lf 8855446067257749012544) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584211049) (lf 9002749773083725561864) (lf 7584211049) (lf 7584211049))) (node (node (lf 1253401) (lf 107213927055404) (lf 1253401) (lf 1253401)) (node (lf 3825655833) (lf 8855301932278463594524) (lf 3825655833) (lf 3825655833)) (node (lf 5973286937) (lf 9396248588) (lf 5973286937) (lf 5973286937)) (node (lf 1024123) (lf 135249863294996) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1543626759) (lf 3457325) (lf 129757942218856) (lf 1543626759)) (node (lf 88859811120685952352403462) (lf 14362001475) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581121) (lf 819749695282135084) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 1130504672546062372) (lf 1990885) (lf 1990885))) (node (node (lf 774698310208405636) (lf 3309933) (lf 1098979471933440056) (lf 774698310208405636)) (node (lf 25841409253391) (lf 9297978747454954586128) (lf 25841409253391) (lf 25841409253391)) (node (lf 99135164195684672269221896) (lf 9298023803242437673012) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 109412288176133265261412394) (lf 138004547862608) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10268876947) (lf 1080971123154092056) (lf 10268876947) (lf 10268876947)) (node (lf 134702591025301) (lf 8265105198911463276568) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443449555) (lf 138551887888456) (lf 16443449555) (lf 16443449555)) (node (lf 140753663525096) (lf 1062924286098538504) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 101715094462601) (lf 95662612267043) (lf 101715094462601) (lf 101715094462601)) (node (lf 864792845495992472) (lf 8855446047466539712540) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778267) (lf 1071941932861472780) (lf 778267) (lf 778267)) (node (lf 9445872513900345000124) (lf 9076545764274534137878) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 7305658333200028598407) (lf 3408193) (lf 9002758795676143108132) (lf 7305658333200028598407)) (node (lf 3825524745) (lf 6715299469142098378768) (lf 3825524745) (lf 3825524745)) (node (lf 1630403) (lf 1008900880974053420) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 91269867634726) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938927759) (lf 3219847) (lf 1071975465952673872) (lf 96217938927759)) (node (lf 7583686701) (lf 9664299024) (lf 7583686701) (lf 7583686701)) (node (lf 1044953874296242312) (lf 9298239976024551850036) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 110016382146554406048989228) (lf 1130538761970434152) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 30238650343447) (lf 878307490923020316) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104730989123407855638) (lf 6420241642551826022428) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269854576788) (lf 138553498501216) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 139104664576181) (lf 129751768203276) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1302683) (lf 1135006073083625524) (lf 1302683) (lf 1302683)) (node (lf 1548443) (lf 783713201681711134) (lf 1548443) (lf 1548443)) (node (lf 2056395) (lf 738675560972320788) (lf 2056395) (lf 2056395)) (node (lf 3219847) (lf 17181212708) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 127554489745446) (lf 90119)) (node (lf 10478164980977407000588) (lf 13087703092) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056383) (lf 810734799445983262) (lf 2056383) (lf 2056383)) (node (lf 8389402717) (lf 1130531059751780372) (lf 8389402717) (lf 8389402717))) (node (node (lf 4899151881) (lf 3178821) (lf 9002839860469435924516) (lf 4899151881)) (node (lf 860197) (lf 9297843639466133225488) (lf 860197) (lf 860197)) (node (lf 11953832472922519257092) (lf 8855401020266358947884) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906709733) (lf 1062940781927301158) (lf 15906709733) (lf 15906709733))) (node (node (lf 11745222795) (lf 3473789) (lf 1108013059601662032) (lf 11745222795)) (node (lf 7583834159) (lf 138548129792016) (lf 7583834159) (lf 7583834159)) (node (lf 59928551710733) (lf 8855301946572114755638) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057823917) (lf 1130538762775740532) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 47830836371475) (lf 1080953531236483100) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802102669491) (lf 7895981168451274506268) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426781003847) (lf 16845438984) (lf 65426781003847) (lf 65426781003847)) (node (lf 16443547829) (lf 9002893890470824935436) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1597587) (lf 3178773) (lf 108864805060676) (lf 1597587)) (node (lf 999886538786652302) (lf 1135012667535654947) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094009373) (lf 8855337962174994251806) (lf 4094009373) (lf 4094009373)) (node (lf 1843423) (lf 13154345028) (lf 1843423) (lf 1843423))) (node (node (lf 1006739467) (lf 3178833) (lf 828753596270444582) (lf 1006739467)) (node (lf 15772016811) (lf 711647911062257680) (lf 15772016811) (lf 15772016811)) (node (lf 14430052551) (lf 7379562416274619760686) (lf 14430052551) (lf 14430052551)) (node (lf 7986798631) (lf 1130538758749208632) (lf 7986798631) (lf 7986798631))) (node (node (lf 5435957257) (lf 963877532305375248) (lf 5435957257) (lf 5435957257)) (node (lf 12148170899) (lf 7084324427007554584600) (lf 12148170899) (lf 12148170899)) (node (lf 16040845455) (lf 8855337980866691924032) (lf 16040845455) (lf 16040845455)) (node (lf 16175194343) (lf 108860778528776) (lf 16175194343) (lf 16175194343))) (node (node (lf 118209782145171) (lf 10940039198) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 98966515908636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061472918) (lf 1130533257969762312) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986815033) (lf 9002749776382260445198) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 10000375941) (lf 3359007) (lf 15838576720) (lf 10000375941)) (node (lf 125906229502117) (lf 123156241842252) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592287) (lf 8855220876281263800364) (lf 4362592287) (lf 4362592287)) (node (lf 123709958095064) (lf 15973179502) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 42334217805837) (lf 3473761) (lf 1153056755678101542) (lf 42334217805837)) (node (lf 846771849111306380) (lf 783705505100316688) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 57730333745223) (lf 9298239972726016966702) (lf 57730333745223) (lf 57730333745223)) (node (lf 925801) (lf 140750642962500) (lf 925801) (lf 925801))) (node (node (lf 7748434236364146507923) (lf 810737553325326360) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 8265006119719660945432) (lf 101716973740197) (lf 101716973740197)) (node (lf 62128917192721) (lf 1080973869248512072) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584161873) (lf 747672310303211528) (lf 7584161873) (lf 7584161873))) (node (node (lf 48929945346057) (lf 1135001675037114412) (lf 48929945346057) (lf 48929945346057)) (node (lf 466997) (lf 8265042150715703230492) (lf 466997) (lf 466997)) (node (lf 119311441666201) (lf 828747552983023628) (lf 119311441666201) (lf 119311441666201)) (node (lf 2072701) (lf 1153055654958497812) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4765048839) (lf 3359031) (lf 135255768875116) (lf 4765048839)) (node (lf 1035927981531652258) (lf 1135039058432458864) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1153027620231151800) (lf 7379562415175108132908) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 1044925283906158628) (lf 1892547) (lf 1892547))) (node (node (lf 25840603766799) (lf 3342703) (lf 1153055657374416952) (lf 25840603766799)) (node (lf 131404458746023) (lf 9298023783451228373008) (lf 131404458746023) (lf 131404458746023)) (node (lf 119310502125705) (lf 109963242962996) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943787) (lf 138005219033168) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516339658901) (lf 10201096216) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424759972) (lf 123155503644696) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832836757) (lf 1135030259721961548) (lf 14832836757) (lf 14832836757)) (node (lf 16577880275) (lf 9076842994153359736840) (lf 16577880275) (lf 16577880275))) (node (node (lf 119309428007061) (lf 1080959579020197934) (lf 119309428007061) (lf 119309428007061)) (node (lf 499763) (lf 138548935098396) (lf 499763) (lf 499763)) (node (lf 1810643) (lf 10403037198) (lf 1810643) (lf 1810643)) (node (lf 141304224555201) (lf 91270471270436) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 135251071254566) (lf 1138821)) (node (lf 846763051944411276) (lf 963870381587324982) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1400987) (lf 819741998700740638) (lf 1400987) (lf 1400987)) (node (lf 8389369885) (lf 882790749182656534) (lf 8389369885) (lf 8389369885))) (node (node (lf 110511187370119) (lf 3342661) (lf 7969885242734605287460) (lf 110511187370119)) (node (lf 466953) (lf 6641530507245635469328) (lf 466953) (lf 466953)) (node (lf 15369576645) (lf 9298167914032467279916) (lf 15369576645) (lf 15369576645)) (node (lf 16443613413) (lf 140754334040102) (lf 16443613413) (lf 16443613413))) (node (node (lf 11745353871) (lf 13086851107) (lf 140753998102608) (lf 11745353871)) (node (lf 925741) (lf 702645109854011416) (lf 925741) (lf 925741)) (node (lf 59928551661581) (lf 7896107283534492270646) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368016167084) (lf 7969624018563054534664) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 84023517546404981246148614) (lf 10940022812) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669479) (lf 6641611578635998052380) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 1130494775062216712) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 1153040261258608652) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1409359877) (lf 3162391) (lf 129755526299716) (lf 1409359877)) (node (lf 303139) (lf 12885426211) (lf 303139) (lf 303139)) (node (lf 12953559213) (lf 117658348077086) (lf 12953559213) (lf 12953559213)) (node (lf 1826975) (lf 16845946950) (lf 1826975) (lf 1826975))) (node (node (lf 13624254603) (lf 3408215) (lf 882796791798988838) (lf 13624254603)) (node (lf 59926403964941) (lf 6641602564839673528336) (lf 59926403964941) (lf 59926403964941)) (node (lf 15503909063) (lf 105564793733166) (lf 15503909063) (lf 15503909063)) (node (lf 15638257863) (lf 107762542051396) (lf 15638257863) (lf 15638257863))) (node (node (lf 79724123619464) (lf 1134986279256612880) (lf 79724123619464) (lf 79724123619464)) (node (lf 16308920467) (lf 94568200896536) (lf 16308920467) (lf 16308920467)) (node (lf 130856783528078) (lf 1008911876090331200) (lf 130856783528078) (lf 130856783528078)) (node (lf 16040911023) (lf 129751499767816) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782145159) (lf 878297596391964716) (lf 118209782145159) (lf 118209782145159)) (node (lf 31339772813337) (lf 8264961085922410414108) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288983) (lf 1130538755527983112) (lf 6510288983) (lf 6510288983)) (node (lf 7852466233) (lf 140747018469390) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 13221666949) (lf 3522847) (lf 2097232) (lf 13221666949)) (node (lf 1026915284114751620) (lf 138546787221571) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575607) (lf 810742496027377708) (lf 12953575607) (lf 12953575607)) (node (lf 140752589652184) (lf 2097179) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 95118293049483) (lf 3162467) (lf 891813886658396216) (lf 95118293049483)) (node (lf 8707709974640019669132) (lf 95667175669776) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535120437257) (lf 7379517383576880857140) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992019110461640) (lf 1130531063107223622) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 29139004497941) (lf 900803493190197272) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322573477) (lf 900803493458673688) (lf 134702322573477) (lf 134702322573477)) (node (lf 1761491) (lf 8855401035659521736776) (lf 1761491) (lf 1761491)) (node (lf 141303419363561) (lf 1153012773199069192) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 48932092846101) (lf 11544059948) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362543129) (lf 1008892084881031196) (lf 4362543129) (lf 4362543129)) (node (lf 123709622395033) (lf 85221547048972) (lf 123709622395033) (lf 123709622395033)) (node (lf 14020088513050138345532) (lf 10066984982) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 13355786375) (lf 3522871) (lf 135256305746036) (lf 13355786375)) (node (lf 319525) (lf 16107724912) (lf 319525) (lf 319525)) (node (lf 140750441906360) (lf 8855301941074556616748) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925283) (lf 1130537657895387172) (lf 1925283) (lf 1925283))) (node (node (lf 9961448981879765196806) (lf 3375481) (lf 1062957271447371844) (lf 9961448981879765196806)) (node (lf 1071952929991475342) (lf 8855337954478412857360) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 128106595131529) (lf 1135006070465986612) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792478797) (lf 1130533263338471512) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 12147957909) (lf 774708756574732316) (lf 12147957909) (lf 12147957909)) (node (lf 9002857885867424645268) (lf 6641539521041959993372) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832672917) (lf 8855446079352376918102) (lf 14832672917) (lf 14832672917)) (node (lf 2007157) (lf 7969660049559096819724) (lf 2007157) (lf 2007157))) (node (node (lf 972878684850667668) (lf 11678277678) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 516123) (lf 774706002426953758) (lf 516123) (lf 516123)) (node (lf 1827027) (lf 85221681266702) (lf 1827027) (lf 1827027)) (node (lf 141304157438144) (lf 11006509092) (lf 141304157438144) (lf 141304157438144))))) (node (node (node (node (lf 1138823) (lf 3227913) (lf 12348686392) (lf 1138823)) (node (lf 8117414155484147122316) (lf 13087719478) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548349) (lf 864777994974527518) (lf 1548349) (lf 1548349)) (node (lf 2072797) (lf 11007123492) (lf 2072797) (lf 2072797))) (node (node (lf 110511187435657) (lf 3260743) (lf 1153030367264423972) (lf 110511187435657)) (node (lf 1400875) (lf 8264843985735028801552) (lf 1400875) (lf 1400875)) (node (lf 1026930679425286276) (lf 138550008840236) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443547813) (lf 101165472284728) (lf 16443547813) (lf 16443547813))) (node (node (lf 1140973581) (lf 878288798419763216) (lf 1140973581) (lf 1140973581)) (node (lf 532497) (lf 85772107743256) (lf 532497) (lf 532497)) (node (lf 100344827939109294114947084) (lf 12214435894) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135039063399366828) (lf 82472499068936) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 87421443301511) (lf 774706001822973982) (lf 87421443301511) (lf 87421443301511)) (node (lf 135801968418967) (lf 783712102170083356) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441649815) (lf 1130511267736879112) (lf 119311441649815) (lf 119311441649815)) (node (lf 135805928259766) (lf 9530114062) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 2483134469) (lf 3424537) (lf 13288210502) (lf 2483134469)) (node (lf 1351843) (lf 109964249628744) (lf 1351843) (lf 1351843)) (node (lf 12685058205) (lf 138549069316126) (lf 12685058205) (lf 12685058205)) (node (lf 12986944728738600517712) (lf 14496784472) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1155085) (lf 3359067) (lf 1071947978161913894) (lf 1155085)) (node (lf 59926403915789) (lf 774698305845559312) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646665) (lf 109962840309806) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 1044942876092203076) (lf 16040911015) (lf 16040911015))) (node (node (lf 1543675923) (lf 9664225296) (lf 1543675923) (lf 1543675923)) (node (lf 64324987412517) (lf 7084360455804573614104) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843418185) (lf 8855401031261475225664) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946257) (lf 17180983304) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7896026202252887867526) (lf 864785690951942188) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362543159) (lf 864776895462899740) (lf 4362543159) (lf 4362543159)) (node (lf 6510288969) (lf 1130484879725854732) (lf 6510288969) (lf 6510288969)) (node (lf 1693418338862694456) (lf 107762072190996) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 1543577607) (lf 3227943) (lf 134154915053656) (lf 1543577607)) (node (lf 3691372583) (lf 1597516) (lf 3691372583) (lf 3691372583)) (node (lf 12819292319) (lf 9297969755648862617644) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 747687708499165220) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95118293049477) (lf 3178861) (lf 1044936275599687736) (lf 95118293049477)) (node (lf 3154436111) (lf 9297969740255699828752) (lf 3154436111) (lf 3154436111)) (node (lf 57729796874249) (lf 864790089602433076) (lf 57729796874249) (lf 57729796874249)) (node (lf 131957033582792) (lf 127553751547984) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 10182836931263069331460) (lf 963877532842246168) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 134702859493557) (lf 963853888912982040) (lf 134702859493557) (lf 134702859493557)) (node (lf 14430134419) (lf 123158724870216) (lf 14430134419) (lf 14430134419)) (node (lf 132507124990184) (lf 1153022668803866632) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10330573028832560971784) (lf 864786790262095907) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115288719513) (lf 8855401011470265925660) (lf 106115288719513) (lf 106115288719513)) (node (lf 761931) (lf 1044920335097200652) (lf 761931) (lf 761931)) (node (lf 141304224653533) (lf 7305649325995941199894) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11208417415) (lf 3522875) (lf 7969741127546529169444) (lf 11208417415)) (node (lf 466983) (lf 6346364587667236257808) (lf 466983) (lf 466983)) (node (lf 614467) (lf 9298059827641410191404) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 882796796832153638) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 87420906365063) (lf 3506553) (lf 1062958370958999622) (lf 87420906365063)) (node (lf 385069) (lf 1008885487811264528) (lf 385069) (lf 385069)) (node (lf 1044945627757707400) (lf 8855446060660679245876) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68726792429645) (lf 1071984265065775208) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 12147925125) (lf 878300893853155356) (lf 12147925125) (lf 12147925125)) (node (lf 65424633159703) (lf 7895918118056491204636) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269854691476) (lf 138552827412566) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8389566517) (lf 9395896332) (lf 8389566517) (lf 8389566517))) (node (node (lf 237595) (lf 963869282075697204) (lf 237595) (lf 237595)) (node (lf 1564861) (lf 94568603549726) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 140754333843470) (lf 1728715) (lf 1728715)) (node (lf 3162371) (lf 130852890460196) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204363) (lf 3162383) (lf 130854232637496) (lf 1204363)) (node (lf 10551960982613777399830) (lf 963875879145439267) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389140541) (lf 105563719991326) (lf 8389140541) (lf 8389140541)) (node (lf 6510338135) (lf 12349300792) (lf 6510338135) (lf 6510338135))) (node (node (lf 900803497552822404) (lf 3375437) (lf 8781695104366632828964) (lf 900803497552822404)) (node (lf 11745468587) (lf 6420178585559972954128) (lf 11745468587) (lf 11745468587)) (node (lf 12027664485213765386246) (lf 7379517380278345973806) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7047274567) (lf 1044936279022436408) (lf 7047274567) (lf 7047274567))) (node (node (lf 5435957263) (lf 900799095143686160) (lf 5435957263) (lf 5435957263)) (node (lf 1466419) (lf 8855148807692109463576) (lf 1466419) (lf 1466419)) (node (lf 13624729743) (lf 138550679928886) (lf 13624729743) (lf 13624729743)) (node (lf 13503521126143666995246) (lf 90169080578056) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118207768879239) (lf 86866519416862) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651925158) (lf 7379508363183486566428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571270) (lf 972862740790706184) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986913385) (lf 17181032462) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 9463472261) (lf 3440925) (lf 135253218738246) (lf 9463472261)) (node (lf 1351717) (lf 13422362659) (lf 1351717) (lf 1351717)) (node (lf 16980091037) (lf 7379481350381815316524) (lf 16980091037) (lf 16980091037)) (node (lf 1585320401457315920) (lf 15570264168) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 42333143965709) (lf 3318163) (lf 1153040263003439142) (lf 42333143965709)) (node (lf 130303739125901) (lf 94567664025616) (lf 130303739125901) (lf 130303739125901)) (node (lf 40136939708425) (lf 8265105211006091182126) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 1071964473856475204) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013707411) (lf 774708756306296856) (lf 12013707411) (lf 12013707411)) (node (lf 93089501971846011145191444) (lf 7084369463003828371480) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62127843418129) (lf 123158187999296) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584211025) (lf 1153011673687425032) (lf 7584211025) (lf 7584211025))) (node (node (lf 13745439023113) (lf 1008900880973979692) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543157) (lf 9298023790048298139676) (lf 4362543157) (lf 4362543157)) (node (lf 15101272279) (lf 16845471756) (lf 15101272279) (lf 15101272279)) (node (lf 1007723) (lf 17181081620) (lf 1007723) (lf 1007723)))) (node (node (node (lf 2617368583) (lf 3195187) (lf 130857453863016) (lf 2617368583)) (node (lf 100617059360903) (lf 14362894422) (lf 100617059360903) (lf 100617059360903)) (node (lf 1441187619047702584) (lf 8264961094718503436332) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876163) (lf 882795697320525860) (lf 1876163) (lf 1876163))) (node (node (lf 774704907479523466) (lf 3342701) (lf 1107986671322398776) (lf 774704907479523466)) (node (lf 96218744414351) (lf 100065222246416) (lf 96218744414351) (lf 96218744414351)) (node (lf 119310502125765) (lf 105565196386356) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040960235) (lf 138004682096720) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339626131) (lf 1134996726496591896) (lf 99516339626131) (lf 99516339626131)) (node (lf 103915996881045) (lf 8855401009271242670104) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564352149) (lf 1008923970718318668) (lf 14564352149) (lf 14564352149)) (node (lf 7986913395) (lf 1107960283043332104) (lf 7986913395) (lf 7986913395))) (node (node (lf 119307280507017) (lf 95668450983982) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717040857240) (lf 9298167905236374257692) (lf 101717040857240) (lf 101717040857240)) (node (lf 680011) (lf 1130537656284774412) (lf 680011) (lf 680011)) (node (lf 9445872513899808129212) (lf 9076626829067826954262) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1122313) (lf 3440961) (lf 1153012775078117412) (lf 1122313)) (node (lf 7046897703) (lf 7084234350616960499728) (lf 7046897703) (lf 7046897703)) (node (lf 1663171) (lf 1080958476085723180) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 137999850012710) (lf 7315693637) (lf 7315693637))) (node (node (lf 10671497359) (lf 3375485) (lf 1108004263508508752) (lf 10671497359)) (node (lf 532527) (lf 8855401004873196158992) (lf 532527) (lf 532527)) (node (lf 1663051) (lf 131953475846196) (lf 1663051) (lf 1663051)) (node (lf 139104396091627) (lf 140753058881640) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 47830836387863) (lf 900805692213452828) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104703966975552176150) (lf 6641602571436743295004) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1761367) (lf 138554572243056) (lf 1761367) (lf 1761367)) (node (lf 16443662517) (lf 135249326424076) (lf 16443662517) (lf 16443662517))) (node (node (lf 1269907) (lf 1135006070465912884) (lf 1269907) (lf 1269907)) (node (lf 2056381) (lf 8264925058224903012382) (lf 2056381) (lf 2056381)) (node (lf 1663131) (lf 747682760227078164) (lf 1663131) (lf 1663131)) (node (lf 3260675) (lf 101166210285606) (lf 3260675) (lf 3260675)))))))
set_option maxRecDepth 524288 in
private def p37002 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4dc245818f110e23ec417526988f6012c24b435586aa0f8a933c35506921052932c6db0df9498e3b48796a46b1abc23e84e52469498633386690051497e1c28414a4a71a2c929525d8db61ce43518720a4b71a8c2505259847209aa92bc6af09c2495634586d4a4a713843675251871e09aa8cac1db232949262399248a49f0404099524d907a2122925c2a708294926019848aa48f1ac4416520d88ae4832922c54f0b51490e4448892a4831acc47486838cd61cc22d3c4730d06122a2d2c5a50bde169a8cfc5c3233d48fe3b186950ced128e2398065097a1624251818f1066225a251c6a50b12128a91ec1df247701ac04f43a58d7201bc25a43a3874610041d25239807e04a48fc52378d121b52411c8ed104548d62cb84b491cb004400681b090672394419436f89e202821b5c36f07f20daa919c62b094e167a918c6110c4a191a8bac07b22e948be0cd862d0b4548b60b486190aed48ae313864aa453107c20c841b18ad06e601f8099002e03720dac1b9003206d2913c3bf24450a2e14592271fe60a2480d5227851a0a547f4428b9e5a3c8c1458f1e9e673c4c799833d1e3d489611b80490495488e1e883cd166d488609e81788e2f18442e486468e271c5c32d8712a43f1f8c325521d920e2176475885ca43714c429480b30221486634c8252a42f186410845618ac2180290ac0ab01b1484e3b18788a4231d8c34a8788a41f0414014520d86da0f721c5c38b070e1052905c6110c8d482622a839ca40f04f40d952058cb2480e32d8730a40317cc295421583f6186410a51ff82ea0da28fec0ab022147ee3158600a3f302ac06e479d8f821fba3ccc7990cca1e728a4c1fd229218028fbc16123d909b635d826ca3eb11448c051f38bca17a4294464f8c2246b2326c64f0bca193243bc3f5110a21da435c8f510d547c63c78b42a3df18642b8911aa3db186488d51eb85920b4415080da8457116411551e983f608528f3c0ab01b5479610081fb01b5478e11d82a1005147862288464a3bf03ec09951dd8aa21db28edc01b0ced476635484a188ea12828ebc47500ce128a8eac3250829474e11c86b70ced4746313852aa39f1adc0368268a39b01a48d551cba37a229a448c89111f6204a8e4cee30f3e3b9a8e3c29f05d5471633b87c30ece1802480c6ab0da1214e11788530485202648088092387230c31d51c1883a117a479c9050f6e202e40588f2a37f181c3e4448988e6122224ec475093946f647d8890a37746ec803826f1fe546ee143827b1fcd46e6035809aa36f157430051b580d201bc29547c98f7a1f223e5c7bd084a1f2a8d9c2390d6e19dc00e826aa363392c71b87a51c7946be239867d099a12228d6c6270c8d46ae14f80b1022146a68d48125022e3e5a8d4cf6d023e3dda8d3c7850fb9038e0cd862d0459037e06f800f01c5233e22b88cea34b07e4225817d043d468e3c0877b0ced175e21486f90f9d146e46488cb110108a60fe82288a2b14542eb851a8ffb163c3efc8b1109511be3e087dd0fbe1d8c347867688db08dc021869706b60942051c46f07ee11b2050c0a3001a02823fdc00b0ffa1fea8d0c1d7118a20de47a8836905b08e41c6826a9007200c416519f8a9e168a8cec6b104d5466e34486d0a3330cb420a5197864a0e7a8cac13d036d464e23d823700a200a2414c8fd1051238647d88e0a2df1a640288496911b22fc446485191fa21423cdc7630f35215609f8414900f201c42a40b5840202d2423d16f108d2046427863d102223328c2d185108d46463498710a31f08e4136518d828606c28c5c13d0361462608782f0a30f10ec1095185921a23028c1c17302c200a20b6c15d02da00a28c0c29f05e1084e30c8212a2ff45c431e422b8c5e07f4087822aa2fb08e435e826ca2f710c423551798a9e15ea8b5c88b103b23b440e48db886611aa415c1fb22d51bee472882a80130024000867f0912236c37d51778f821f7a444c8fd111145d635e826a91b7236c476888a915b24344565173907a230a8b8d127118545be48688fe9167232c45948b1901622c28b6c8b3119621b28b3c1fb22cd45ae218821490a7223445f8852a2d310bc8a951678c3610fc10a51658eee10943e6516390ca23d44825061853e0bb282bc6590f2d1b6636c87ab0f5a406236cd01b0f5e414236bc6d70cb21b62810d02120ae1ec4830516184823fa28afc80f1211457605b86eb22a523a63598796901b20344745143884e450a8add12722a145662178464a2a3108c8a8515787b2447a17ac40905e9455611d823d0829454e14f82cca2631ef489851518f7a183c3bb87cca29f110c899514da272117a8a5c87d107b240c41e5149828a08a2431c90310c5451e23f84810c0145161a3913ca287183c37987cea2830c9489e513f883e10745e4513d853e10d420a513b83ee183c1045139a24e21f289bc43702ce446a89ac4450886327a899c32106f944c630787cca25f05bc0fa48cf83fa066411448839022220a3fcc7f9119e195a896c13d005144ae0fe822aa253153c2bb512792062402892c87b22472434423484d91962132890c0b70599447e2168464908710d4164480f901e210a88ec43f0c36084e0fd81690425446e0fd8212a23307dc304841d041119060fc8621088e087a31fc6410ba618fa88bc6e9081e180288ac5030a51) (ReplayFast.packedGroup 6 0x1b4c960909f00da4aec576929103c608e401f81bd0a5a499435b91cf24b21cac1b8838307ae3f240a391431fda4b4c7e090992136128c8464aed9fd20a447f9482f9fde14b441792bd15da4a8407392cf1966353439585471a9d4b7e22b8224a5434b3c611509f80de0e94469909f03d24a847f452dd815e036a96dc327028d427e03788d3213d4b5639586d6a5833fbc96092d4a5b31d3c36752d780da0272965c52d24ca1aac91b8576a5773dc47f792cb25aa3fac2858fef257604c457552d5a5aa3f5e7f684b91fd53f567eb84b91fa94b5603788d3255d4b46455888aa5974b0496581e503d215a47f792bb02624b52965d2cb25823fbc95d92c925a14b2e96581e90ad23fcc7f487ad1ff14b561b58ad51fd23ecc19d8ff8a5a7160c69183191a9d4b2e7f792bb25964b04968c1310da62bb657692cf9fda3fc42c18fc8a57f4afc7f452cd9fe61ec47f452cb80de235484f81e920f1427e1d2909ea59301bc46952c78a5a1aac92a52c1a5824b1602292b8a5833fbc960806f247d4b067f792c1247d4b0e7318e650c014b067f788d520f207a48445079a0f23fa295fc27f1fe54af63178226a10722242434fa38a161222328c65109111b4e369806b2106234c95e4fa19f4612e47d05083a1061b4e03586d3002223d2841d083257b1b4c022804103be4a4a95dcf9102323dc2949d29524ca15d2841c6d3002201ac47a859d03ba077c9499082a557222424546d38da601ac95552b98d16125a95bc5af0b762d4295ac5050a5d4ace35a84b4a5633e942618fa2a55f3fcc2668feaa55b3e942668fa0a3971a7c3a384a10a97472c2a552ab813e07747f4509f9fe63fc43d28ffaa1133fcc26a8ff0a10b1d1c39f909ea107420c84487a521094aa628591ae8da701ac04f923d03b24a4c469852d252a499435592a90da61d3c7fe52a98d1615d2953c3610ae54a962858486a5471a4424b52a19fe61e9c7fd52939fe21ec47f952658bde17dc295523f9fe6130c7f652279fe213047f651a7819600a28b2c7e90145453e314912aa2874a5423d80290a0a125c29586950bde15da88bc74f0dad41e6148827720f1408635b8268921b00ec24549038c2248aa47ec371036923ee37d800a91eb06cc0db88ed88ae18bc89548eb8d0e1b3a46ac6bd0969234e35784b4905f46b43139292894b070c417405f80be1292468c7c5222d1b6636c902091971ce493248c988f648fa45fc45d244d175e3de85d6917b1f048d3420983ee082210dc1f9043508860fc82208fa31ef43e84243845e090a105c1f7041508360fb820c840b07dc102420783ee081a242c4730909121e2398486891b11cc24648bb8756453a111c1f90445087e0fc821e843b07e410e425d8462097245cc7bd228522163de91648f9b1ef43e647cf8f7a1f3a437c88510dd213e442884e908b22144224839910a20e2439c8cb10e5229646588c890f3232c452480590f22012400c8bf1001228e47588a2913723ac44d486591ea2192430c90310c1217e481885e9143240c45046dd921a1b7243ac90d10e9219e4868866915723b445547ff91fa1ffa40dc8fd10351fde47d87f68dbb235436e465791a6195a45bc8d10cad178e45e85e290eb22dc2f148739176178a430c8b90bc50fd643a83f490bf21cc1fa432390c20c8a3ffc85f0645002e3ff800a8fef1fdc00548019002002a402c8050015485e0fd9216a4b7018492d52318b7e48c21b7c1e906dd0e9623e83a4a43308dc90c51cf8472473a8eec7c323b9476603391d881c707f4071515988a245620a3c1ff028d1db63e1876c855308ec1544269847209a2133c23904cd083e0fd820e842307ec108421783f6085a129c23704a5094611b8250849b08dc126424f846e093a132c23904c91ba63e286e88fbb1f043ee47db8f821f6a25ac47d09690cc611e8330849708dc125422783fa089a116c1fd045908960fe82248fc31f043f05131885644c224bc47b092d167635c859ca48f01dc923517d80f645f28b7c47b22dd4a7e014866704d14a760c8802885a303c401442cb85960fec168529b8bd214ba94cc4e708fa16541d2520d88020fdc9065297808a13ca94ac5e5252717a429551418d2249a2170c455228109ae0368239239e1adc17082e704d50d562318354a52301b42b7485b90f2216a135c26b251f0e0c20a528d8d661e52945c04509da48f2251c13709454a262fb85a891cf08e41c786bb04cd15be11c88e68ac315bc2b0448b88e6122a136c07704720e6c13652838d3e12828bac23922e949460838028a2eb0e348ba5235815e1802473c6bb24a1238e370860091b304dc0e1818e90af078c941482580f248d2390c55f0c01148e29186008b3b11f403c859d0969129616b86a9046211d439088e311ce23b443c889510ae2094252825d031a03ba390c6db0e721c82298c8fd11b114b629685f10a61207e47d881ea50f23b44715265856a19fc2879264a50b0794941c041013d4a0608080a090e3243443883f4a4a71abc929527f8ec61e5293ec6870dbe1d2c38846518ca2128224fc475093d4676020809a8bcf08e48ba457d847246722bcc5790bce15f293dc6ad0f3549e6250927781da208c44a52758d5a1b42939c5f70be2167a938c40905d549be3688677054e1c94178526d87f60baa935c6b124ab13bc92a482f8076)) (q (ReplayFast.packedGroup 6 0x4d160b78368a68718449a0c5cb23594cfe0398028a673185499c533d8e1245da99dc909114a18da99cc7e924554cde31488cea63f116498f53358b5e18fa999c14f04114cc68938884a65f0db4996c40905914cae0ba911a97c71be45f1532988a211aa993c45105e14c9630a9142a647060c1be5321864221c219bc337057119263128648a6334c64289531f81fa453a324c5bf0c914c7607e82f0a6371ac413353199146210298bc87912114c5634b824ca627241440587baa623241c4518516a61f120c288530d81aa47a2985c573009e4a8a984c44f07a6447a983c04d04953f6e0bd878b07413c6e346824c9e3318548f44063889e0f5c234405980b2018c03380651e31018e02c8f4500c63c6a02cc05700b2016c7ed530583b2481a981c68d2603010c12752c989d24b22896c07122594bfe09e85a2a5fb04fc198502180e6408297dc68d0da11c860398720a5f30124127516da2da163a973c04d25cd122e342848aa5ef18b489552f5801a0942979c69900a2496a978c26905c24962416c07710594bbe026869706c6094257fcaef094e2bfa976c44f22ad1b9e15484148b271b9c15445918b26164430052eb80a24972968c68b25a1148e28f8522a5d322ac40b52e78d1a4b961ac8250a5c71a243674fa38d0a3e8a970c32507414b6609e822890b3055437d885889c31abc2709236a5a71abc27286d4a5a3138424b52cf8d7a09a2448c6a300b600b4091889109414b3625b86d49123224404442c186a60b02965c06d013d20663fb8819019146e60ef91b8a58f13c4021923ca5831a5c12852bf864a11541d052bb8cb2093a958c43522a54abe34684e9255b1abc36a52ab82de44a2954c195028d4a86021806d24b94a4e346824ea3f7153c8fd42c18582092a946c553028d49ee35592d8a4ef010c165525d8d621a3492dd25904d20944170824ea4871a64128523f885e11948d7c403059945ae34c824ea13f01ac0ee8098a12f4aac44950958086092a849c06f09d20272848c62f0451122e01e848aa11f21a41be50818c621fca243c03b090d41d635e810104d140861748ff78d6e463a168c13d05a2481a390c2e92041159e2b387209f230f5c232405f80be3e427f6c44f08cd3f2601c850b0ca12a1631d8861118519462a488a9114e22248de865091b3018492d82db24ed225e192836490671aec13446d3865a47721abc2a70ced0d561788409054a00a40a380ef8bde17dc297405f81de01b402f84b706ae126403086d32522385c70c8ffb0d4a128444a8897250e20cc54284f10d62491c7f8826924b24b3c7e487a105a60dc446c8ff91ffa3ecc34481e306aa1b4413587511fee49747fa4a8580c212dc9488ffb0d4a128444988891fe62a143cf8ff11ff213b47f5867d0ada122c01d8fb28da70d5c24c80ef00be3fa47f684f11fe21ebc3d486d29fdb3fa47f987a70f5a3fec7f68ff89ccb17d42ff852a9967490c92d4c23893214b25afc6630e190d5e077805f16be308c84784830d8232cc7318e6509e641d40f49291212a1e7c84990970a5a09ac1ab846307c541d684087a70f5a42548498fed8d7649fa056c0ad05512d7e5af90751fd9423e84f909109e2423a84fc4e709d24262659ccb300bd2a165428ff2a1372c6c2858d0ea0eb017c2748ff296bf03bc3608a85a59a1e949488ffa91fb114c23545a78b7616bc5af40ef9f223f9c7f7811f20ea2a1402f84b711fa13bc7f5806123b2226442d86a905ae09741b88895104603bc0768003112622242d38fc906ee426a47ec27b1fe503be47e80eea11b19fc0538039056a03248b58488a0eb017c84691ba9967139c7f848fd843223f412e4a859fce017c65981e903c62a1427484ef25253f5635586870e961b42542ca851faa41d2542ccb303d22a147f8509b9ff649ec7fc508d89d23fb2845c509235d41d67f881e9257d3f5e8d78d0fa5a21522611cc2309ce343a611d08f09c64232542cc2300be16ac24184f31fe61eac3d28ffb150a3fe27eac4991fe61e943d586d38da614b2611cfeb00be138c84887a50f56308c84a4fa98d0e1b427d3c83d22313e961fd91e88da73fec3698ff8870b0e140db4fa186ba15ca6a7c6270e2d343e276908a9847424c369852c950b1ae493f44a38b7616bc542405f80be01b42518fd4981b027c01f813096a3058c0a34b1b80724aa2369c7632519017e7c88fe71846128c369805f1f92476444c885b0d52018458d92bd181a0dc46874b1b96a22c6c0c68d0f85ae0972611d1bb25923fb2606cc0d184605f46874c0d830605fc6064b1ba57a2c6a1d2c659092d017e02f8d4f1fde0e9496492c51f410e969588fa5255a0e942b48fa90f3e3e9a02fc4a300be01b47eac09f007e04c4050405f8946427c84d86d31fde48fc25c8fd500be4b1c83a405f814204c47f781131fae49548a086ab1fea017c7fb4fd5a58a3f5291fd09b1fd9489e395852ca13f3fbc91f909b80de234c25a86591fde4abc0228496a1131ab436a4d4f9fde489c03788d32111128e25181e9213e4aec01f92a12582022c84d8d4ea58307a496b8d4ea54307a457651cf8e5609a28a1c43122353f0622982248947128c7c8482f8076169a251c4a3213e4b04369882f01163f0484dc6b104d24b542964fc1a13e128c6a781e3252a4b2a6a7cfe7196709dc7f444a3a376) (q (ReplayFast.packedGroup 6 0x1c8403f83fd081e0b340978fef0a1a2ada468c7210d5600540ff820123261a348e988d11bd63a4428792cd2119234620585fb0ade3622270c9af002600541fe840f059a17fc2fa84050bda102c2fd88d111be0bb455c828505260a3c6e384e11cda3bdc6e18ea29b8f102c2fd8dc11bae371c6e1c68d0d6215bc6e144e18bda17fc4d785f50bf62344207840511be0bb455c828505260a3c27082f107fa0b340908eaf056a040455b4ddb91ba22342444dc38cee3626a0b876c89c3004c00a840b0bf601440278dc11cce396c6fe86b10d1615bc6e186770eda48dc27084b71cc622447f74ab9881e101446f82ed0bda17d42ff85fb11a226bc009801508162ae46ed84831b120a1c1418da31b221ac4345856f0cee1db427085289bb72ae46c082b507fa103c166840511be0bc46ca850f0202508c55b4ab9881e101446f82f1020226bc0218ddb008a0ff420782cd080a237c1768e4703f617d42fd929f1b12372414382831d6e3a44948924706de3b0c7078eb30b4616145c38c7b017e2ae294fc9af0086376c022802b0e723abc33f86db253e1bf2a11cd81024a366a6c4d42300a201146c454239b2a010c72f5421824e04846e74e0d871a23926e1c1ff03fa06f40e581bf1cb638341c681b091bf370c70b88df1b863b6c142828704d21ac46d1541b8c424f9246fcdbb135e0ff420782cd1b86391c6ed80450e72237c72f850f188231fc16c94211cad237e022828704de237c2878eb71cfa39da46fc26f0d02010439c86db005607ec6208b850dfa31fc18088df156e201c048942104862ca40a78dfe9b87370c7234e7d8d6209a26e1c20103fe464c4d7804300560ff420782cd1cfa360413c8dc304d21ac41498dd69cfb1ce415a941b0a1e19fc4658c4118fe237416c888d091250846c684cf1cf9508613486b10ead506e6ca82791cee09a435882931d6d4a7e46e888d091939ae11c929e9bb739aca0d8dda9cd70ac415a8e6a9d0f11f429549bb83fe0804a1049af9d0e0ff420782cd135e26ec6e1826f04f637049498dd6937707fc10082b513763abc28691931cfa09bc7f75421849e08dc32f8028a83f111c22f49bb83fe08044dd89bd00513abe757850d0a123722757cdcf0a1e3abaa0ecebb09de3b6e76d826f050a363276dce5704f2362275dcebb050e09ec72b4ebb9cce09bc7414e8787fa103c16689af03fe08047438ebb005208dc1378e6a9d770ff420782cd1bb611ec75d941d1db639aaa0ec65f049d26be0ff8201047200a432f89af1bb650741278e6aa83b11ec75d8edb856226f42858eda935f26bc23d82b3137a50746e485091b9d507623d941c935f197c23d89af056a26f4a0ec50f0a1a3aba4d7c24f1b8126b60ff8201135e26b4014541b85663702a0cc17f043922f630b843911794bce35e807b25e5505e1ad824ca82b031c1055413890211f42d054118d221a3c2b9540f8c0e45343e75227894e043c913486b90d621fa372c7c50dca1802a06c23b04720baaa05c619016602ac30083ff23d150263049332a80f459c023909ca80b06940d58028a807153c2e08574a8030a9417853ff8e0a1bfc33b53fd8efa1e0c33b53fb88ae18b40d68228a7f3187c69d53f788ae066411253f58c5a066c11353f38c5a066c11453f188ae06a411253ef8c124f7a9f6c60927be4fae8b9863aa7d318249ef93e7a2e618f29f2c22127c7461431d53e18b864f3a944c62b251214ca9efc427017a082a9eec621183d4f6e22987f29ea712e42678f52a7b303ec258852ca7af039409853d5887e1f729e5c56d23594e3e30d938ea13b186c9e5507b87f64f4279dcf3b213a0a0483d53cd80ea16a2179c61b27990bbe179840305dd4f4e0b49216a76710dc9d953d182021cac17845d78c0a4cec2eb4ccf87860edc667422381ca088a9e7c1690ae94f360b393cb887e446a9c4c61327114f2635d8266a78f02dc10753c58c0e22129e1c557028d4f0621987e700c54efe2199176a77b10c410953bb80e609929dcc61324554ede2f3852c91d71ac447553b58a0a02d29d9c167041d4ec6349824ea69b05249a653af88a2455a341c6650d054eb630587cea757097c1ef52fd8ed24bf29d4c6130fce48aa9d3c8f322614e9605b82b8a7470f9c1bc53a18d2609329cfc7bd1ab9458e8b18340a7231854915420da722457c10646498c2219229cec5170bb218da9cdc6b30e614e6612693978d2e1a4c3f053958c2e1f729c9c24106814e4637c860b0fa14e3e21f9176a71b182c2eb538b8e56040429753898fc648aa9c3c6eb0fc14de62829378a413097c9045385900222da9c1c7070e0219da9c0c09102693e462278f90a6ff0404175537d8c6e229447b535f88760354107815902ca022c8f1935ea6c710f49b1537b81a60334014537981ea02d245dc78f11754c5e98b8510a6ef05bc2bb537582f607b29acc42526b14dce2258623031a1e3c111837d26e321ac42553638c264d8a9b7c695092d4db635b8266a6c310ec9b0536b8c264d029b4c32b25194d9e12f80f905d54d9644188f8a6c71f8c99e53618c2a4c329afc0d5041e0b34163816526b54d7616682c726b71a4c12853598686219448287cca6af10ac30786eb0f9d4d562179328a6a7153c2d0535181aa459a9a7c4af0ced4d363b78368a697095c1bd534981aa083a9a3c5c52359) (ReplayFast.packedGroup 6 0x13c46ff4d8d8bfe07fc2fa8201047236326cacdcd1b9e027c6ca82392839373e2ff85f5236937362ff85f50d26093c16291b50191372620783fd03f6080406d80df00920b226e3c4bf094137060ff8201047201ec0144dad808e0382447c0e50a55214e429888f1b5936ee307842b0f9d36e6892845e9b5b032403a8e909b4701ec9674853911e214a6cdc4c323952bd671e827b1c3523ee13c82931d05223e3a68e5090a717fc2fa852e903723ec0aa4807819236ec08b81211bce01a46c244e18e7a28ea246c65f0cc200a20e3c8071c49032627080c9091a071c7ea8ed6838f071c40d848d10a60a4474b856f08da3b943cf8ee090a7223c246c1c7103608e46ca848d1b36214c26184cd1d55214e6cd848d1036032435b826905a636ec0928719038e08e46ca825510a63aac57a869f00c23e82429c20103fe206c11c8853005203243908dbb024a142c098892290a712343a384e11036071c11c8d9501923f546dd81252136214a6cfcd0f1635366e246881b038e08e40ff820108fa00a402182871c2d214e0218d9e891b138440d81c7047236540648fd50e4236ec20781ff07fa080475b850b0072399423e8029008601041638e671c0a0ac43428853091a31d42658eec9b1b3a1c01440c99b1a071c40d823903fe08040648ed71d2211f40148043111f0a1c7f740c9838e206c11c85ff03fe17d410080c90086366a064c1c71036363406482391b2a103c1fe8405058e3a4496782f11b46367c080888e9b3f3adc1438e5e9b3700a46c1c47d0a51032615589bb0192366a4ddc0431375032611c8d951b0603242668dd70562399a064c2391b2a360c0ff82010192367c23e80290056368c09282b10a16399c8428fd69b4737041438dd69b1b17fc0e3881b09c217d434386b11b1a14a26cdcdcf05623fba6c1cd831b91001e28580069b231d4436848df9c2e0a0c70f481b838e138440d88df1d223aec3438dc71b1b13a436a48df9b22206c46f8d8d1b35367e2ff85f50bda17ec6e682b12585366e2ff85f50bda17ec29292c3050e3b326cac1ff040211ec02280289b23103c1fe881b058e13842ff85f51d7649f42974a9395d62a4c0638ab49b1b13841fe840f10360b1c93e48df87fa103c40d82c711be13826c1c2b11cbd237e24c85ff0bea14a493e8eba903738c410081ff046e071c0218029103636ec10081ff046e010c01491931c4a17b42fd850b097228dc70d827b04ee38f470f84f125ce15d240dc47d1c55032624c8e90800f12e401c85491f9222a4003881b0191071e75781c711be36042704af59d7e2bd46f64d818bfe17d457fcfd50a512bd63908e7691bf07fc10081fd1bae368c76b8ecd005a5084262805b15ea237c1588e67046e464c27b8eb7146e00a40268e05210620540448279051e06f40df8e831c1a3a7a46fcdd71b463b5c766942115ea016c262802d03fe07ec10082851cce08dc8c984f71d6e2f0c63a8a37005201341228e0519c2053c46f4af583fe08042858eb723260a1473348df91be02220e3ceaf1c7a13847ea84e10d0e08040ff847d1b1a08e4014802b0d7a103c2fa84050bf6495c6c89175259e4b4c2b782f10b46234c83a8af52842071c36887511dd1071e25b81c71d7e3acc7618e0f0e7e161457f87511d8d071e0e38dd30a162bf20e3c4b71b0237847828e130a161cfc02b81c70a924ba40444d81896e2bf42858ddd1b721cfc2c28aff0ea2379257ac5f50bf6168c6c08d9b1b2a360ca118d9f1b5a142c2c28af49b2313846c892610ea20a3c75452619b1a1af47d484e09b2313843438d8d0d7a36443684e73a112168a6c8c7511b6136367398d8d2442138434381ff0bda17ec10082771db649846c84e7389c2488434381ff0bda17ec1008279051e3b6c7399261a3264b9c9698574a4433abc6d182791d05473e1478e9e9c1b3834708508d8d621b4255dc2f9060e2aea7d0c0a724f13bde17587309d5f0a4c6c24ea38b8612d2748c5ff0bea14a246cc0a7022e2362736c06124f1398e02792209cb71b7c8e94e0388f611f427c4dff8bda17ec2ba81ff03f617b42fd8fa102f137f60ff81fd0b2e06ca6f7c245058d37ae0ff820124c1371e2ff85f51b131aac3578528935f198c38a48dfa1062052429c483096e36244298488911f04942858ab689c3390c4d7888f09c217ec2f688d1808a01042ba44e1935e138446888df1bd52ca605381170191237e15a83fd081e0b346cd850d024a371a447c3fd081e0b344d784e111a236146f580451c4a010402182b50cfe143c2468dfd1c061d1463f826f1bfe1adc8e748079c5612f471e448d8086123404984f1156e3aec08b81250e4237ba246c8df18ea010c0fd8b8500563aec3908e5b1652053c246888f100e1b241218e669cb702448d48ab691bf011402088df0d5648da6f5cd81008a010c0208dc1050e375c35588df1bd613c491b4deb8bda17ec2ba4dc39a1e1222468cdbb11a2048415a807f07fa103c1668dc31b8f04d455b4dc38a1a0a4c76b48d1850a23426c4c1fb170a17b42fd814f165217342ba48df8bda17ec2bd48d191a201fc76d89af07fa103c16681ff0bda17ec1009193009a1a3414788df282e15ea46fc2791ce5234614784e10d56048415a89af002600541fe840f059a1014390826911be1a34468866b24dd2ae6287908c91bf)))) (q (q (ReplayFast.packedGroup 6 0x3d0612b83b91e8151462159450a9470c5c69f54a1807e0b1a6ffc2471bfd527e13082eca93b0bc417586b7293701b492c4ff780da3fdaa4cc29f2311525e22c913ca3631c1c8d8518988b24622a4ac17d06f9524e0bd8228a923020c2de81d6a5a718649695485a6da5212a47c60b0a1a1f3aa46c8e726da45f413293bb291701dc9445489a4ca1682a43d3c922fa099403b85a4a90b45f49dd852ca907110c1da845ea9030f84812547f88120db2a3ec41f0f9951ee3ce8e54a8f30a7c21c87090fc251de1ad82c8a3131cac8c45475a41e44aaa39c6170fc151c63f99024a8df100474851db886a476c1b24d8187aa36026afc53f1abd0a9e3f093fd054e1ba2a36d4170b4151ae25384f4a8d30f541928e908fab1f548a393fca8cf1fcc45e54638c2e10e4a315465883a379aa31c7850fc15186034807103d9055e253852c82a7067c25685a4800b055c0028152a8bf08f4a0e545d84c24182a2dc19b1d0d516628790c8a8af457c6f85451a24e20f421a860f1d2e37c43e78409016e5142a2ac7c50546105294ec1972539514e034809ca8a31bac166544f83224a32907c10b241d48b62e1854f2459513630787cea89711341105251821a4942a24c1ff064e44f2a23c60f0856511410441038212040aa22d15f2261510e0b78364a4fb17c493e5441848a479aa1fd1150a5a0414154543d80ee09a29a6c6cd048e4d32a1dc15f02e200a2a1cc76f0f6d50de0cc8e86a86b111c1e78db91c3d50ce1b594319dae15e28ffc43723fd50be0b7836aa85b5014114542b8306074aa14c40907f60d9a081c1030051509e0ad8028a29308a48a481b6a84b0ca43b6542386ce0da4026824ea8431bcc63e46e98a061ba2a0ec327005150664dd836ca82f17dc294541585da4f84178540f809613f29ead11b27aa47a21abd15506ae1052608c44708863042651c4451945502e039856ea7c301cc92c53d5808e03729e7d1e92236011c8fc4ca38886328a9d6c32908294d7e0c6821aa69b123c3c3869aa67f10548aa82a30ced360e23f8d82a60b10d49825333848e0b2a996c06d04c9451614f84350bfe4514163532b8aa215ea986ce5105c14c1616492e9868e1052969c175042d3aa630c8ea8a59f110c8a652cd9106117a962c1490ede15e2961c5cd279d4ade073929f82fa086a948c457082949f615186e89dcb10dc7725279831a188c10f526f8de24eb2930c60f27bd486614f8842a3cb3b5c127804309f9476e20482cea39f02040ea51cb8e461c9c33b51b58c5614ba8d8c435048e45d614f82c8a2d71c943948676a1373a0c9af4fc989723f226cdc11f1b3542160fd940aa0eb107ca074abb860a2aea7ebc54f27c13e8e31194189573045c55c4fa188464cca448c4c5112100de01b8fa2870b050c1c247bf8b6e4ada36ec7bf0db90c8e11a83228fff08d43ff4ebb884e3aea6f8c42b1be1205e35988169bfb01e46fe4f0580d64c12776c43b26193b9630c932a858301241604ee188a6453a38fc7390d460b6c38f4e878c5e3a1a6e0c47d1b813b5e028916a9d9b186c9ea48d589de4b1203dc07b11a93b1e02892189d87114c9f94ebf8c0a14ec31e4ebb8c1a505275bc60d08be452ca0a4eb38c12108c2dd863b22e65022757d16f22820b1a755d1e9280e0372754d11b23d202ac8c14e9f82e6085a74bc42b0c1e20f48938209269a44c2748c43902de1e141b44de78c1a379a743c459021e08b22cdc6b90b3612d2741c0d5276539de31085af031a163c32085d527c539ce21a81fb01aa0b842f582169ce305f43204e678c3e182431d4e5f835a4b7a3fec7fd043d390e21b82129037029c01a881a9c3f188c0bf821e91b71f9446d4e138c521fa43254e118c5e383e07f912a9c1b066422b839c9c0b0bb417880ab267d37fe21a932d06cd37c6307820a9bdb20441104de7817e082a1c0c6050c790dfe1c083ed06fd1c7e36d871e9bcb1a4c161824e9baf13a49624dcf8b7a16ec2da8d4c904307fc10088209b9b012c0704dc780d2373a6c6ce251c6e12ec71548fba3ca032246fc17d1c11214e00e91da904308dc0248028902f1b7c3a687308cab45fc3e745ff9c86102e4298dcd11f636344dd80c900f600b64298dcd1b1a26ec06488fb00e637342ff85f50a661b7c429840b0bf623ec35b88df105a0a4c1428ecd1be23844733847500b6046c34989bb0192375c00e800d005a029c8e9825106b20d6c702876d037e04dc47382d301da208441187fb112a205c32a8dc701123adc6c4c4b722dd237e14991ce90a7362434388df1376214c93a4d898bfe17d46c4840b0bf6237c4dd80c9001a4a4c3438251003a08dc36887010cee36c63bf876c937701244dd48df91be3b6c3588de51b2236c26f2c8df1db60a143588e711b231a1c6c84de1809a15e26eec0470259374e6c68d849b9b237c6c24d8d9c2e0a3471e4d81834207ba57fc1d9013126ee34982c5049d237e6c08e1b00da2bfc06489bb11bd360657f82771c3d2bfe6c681e91b9a36042b791b103d217d40ee85fb0ade168c2ff92c915fd36066c681dd03d217d42fd8d8115ea1a1c2748e73259136066c08af49b9f04a40644dcd80d201b40378af50bea17fc6e649bb858a26ea6e6cfd50a6536366c68d95801a00fc064448d83fe08042464d8d9b9e36546e6809f013203240948d8d1d76) (ReplayFast.packedGroup 6 0x12c403e55c9883e1f3aae3c61923f5539e90794e70051471635c91c4ab8b1e2c3db55c38896346aae0c2990842217aadfc60b110923f621888fca92b0c841d794948fa310943e85599875e0d0aa10c43f11f935966b28d67191e1bd46bc4d659aca1bc4a104d659aca3232435c54f2b310dee19084432ad621ac1bd55bd887a10528adc42322b556ee349870cab731b1482255b78042006c08855b58dd60b2aad9c449264150ae2da942a8ecb1d943c455618846053cab08fa0aad310acab4476b8ed6155c19855b1875655aaad7c7092aaa1f6a1a0c32106814a6e2f2929aab5b115483047678f321d9c2d055ab8ab21db2ad4c60f2b29569e7cf811f209d56963e1832f0829568e2a88576ab43185c8bb559f8fd64d52abec7090fca55f2acec4a709f5566e3e086170a9e170c29185a0ab33170c2bb5597884a49baacac3c129de3e82ac9c03f01b55646229958f885e11aaac6c60f2275562e2218d1aab1305fc0e9558787860f245a3557f8c4635ca3bcc7630f2d1dceabf83428caf1dcc3bc8656ab0b1abc33b558399b60f3c59d558188a6236aabfc76f272955f630b93bea69f4d3c41f555d8ed255728add15b10fa55ee1e1845e867710ac19d42e38aa6154419840b185c602c28c4c3fb231120160a68151100955e612f82eaaaef0cac20a5575809255ce3468250aae321144858884aadf21144859150aaaf0684315919ea277555c8a8433b907a449c89d833b226155b63458578aad7110c22f515d8856183c41e912722b955a6a6d915f24dd49e62259278aacf1ddca7a55658cb21e228aecdf122ba1f3aab1c83d0411490e0289242aac320fc432833eaabf010400c8178a6e30634311837d26e2087aaaec0110661556e3448788aab3114423355579212203c7d054cd8c1e10aca668df0aaab0b34164955380924b02aa8c04706d9553e240847b0ae55536024804706c9552e8218f2b023a3e62aa4cd1b2a8f1e3c6b9554588a2236aaa1c62f228d55061b4804d06cd54fe36584a909ed54f690e804306c954ce0b3951b2765098e1319532aa771fbc8125539885a47826b2c6f91ac954de346868906d5206e215913b103637c2a9ac4a7291318aca4453b7a76e0bbaa99c30d192154c643788f8aa5f0a949da552d847608e4176552b8aae06c2a94c50323f5549e9b88378a43b0d94a8c824e8573487415c524b8f8a492a396c72d0e5e19da387c6870da2198c38741a98352068c0145525a9a201dc17553ad8f864eb2a91c04700920daaa22d4451be15346a6882f0aa4314149ea4cc39a36095c662459399863b32058c0b10b254c8e3c79322aa3f153c2bd85770b824502a3ac62f228e51d2a8ec84b269f20dc0e94a4b8a5e14b4281934e948f291c5258028aa37546497c8364aa330d9434b8368aa2f01e40db55158a0a0372948c3252521544e41b951183a6543e0a4909ca847448c7d15385855e217a12dc3670d26508a12cc25b04b24e12a86c0710361542e1e8808103ad54260b18368aa0f18b41165505889221c22efc5df0b1d48568fe800d2429540e89c9130aa03114c89554ff87a20752a7ec7870efe472a88fc453223d53ee2248d1aa9f318bc46754f78d761e5aa7ad44524c153ce2299156a99b2114a6646e7889a30ca059c5fd0166140c37354f18d1e1a243a954eb8bf217ac2ba54a9a9523c8c7ff82812035330e1ae909c84c7330c13194eb0e12519aa77d14b08bd1ff631187fca9db47f400691e6a9d7098c21a878528e5539e0cb92bca9cb1b2c3ab54d580d201b417554d18e5e496417554b3833a48221a7c409069e0b228d9c3172965330e13194d11986114414f94770e061c2c37593550fca0f4c3e085ff227a532c19494d5120246cc8dd54d584c653446618451053e51dc37585ff0f8245149aa87e507a60f6408982ed23ea539c03994c729ca5352a3bc7c1086a4c1416485ed06b61f82661d4771985532e21a8347299551dea3b88db04c551dea68826308061184a3b8709198551de21a94770fb5539e14f86b129ce5052a74c435048a5282a73c43512023f5412382c8a9cb02045b34b4187760f445a054e38d6e1cc23c1c4350f061c2c3ed54e1a8aa1cc2a6fc7e51179529635694a50f2d52fe05f820699870c0418d8cc284c70c5c13194bf08a234faa6ec5f1019e02d2a6dc42b1bcd536639582ee9e8709dc7a154d7a41e4af2a69c42b2275528e254852c9ed34e0c37486769bdf1fac0514263a94653441ec94d3297e0a7c0898f6904c61ac46f78b6701023614a6a4f69886a52fca68846b07a60a7c7b49414a9ab361c796913d050e0d1c78f4def886a531c6f754d3886a11aca5f90611ed31cac3f54f4f9e9e09ec7b44def9bde0262a68d159297d533e192839c8b7b020c2de81d4a99b242c3e854cb857a1052a64c22900e244aaa63c03f013153169078224908f211c3e454c39b260a446d254c19092087aa5fc301198952f68d591fd059952ee253862b0a5152e620482c6a96f1fbc82d54b59e22049c7cb54b3860232b204dc03f013551b6315946ca9631aec0398268a95f1ab43cb54ad80d202740078110a9572394035809884e309c4144827d1fcd09c679082711e3d52a6a54827f04fa3cb2a54d007052a3c82a52c65d0da10d361a684149c1b0664a528e0ca94f05240f854a587421aec13480730449)) (q (ReplayFast.packedGroup 6 0x12a425384fd036e46541c28025283b59941b64361886a18bc6c1810b020a1d5c88a96592c5614a416591eb0bfa012c1b05115886a07f436586cd09fa0b2c8f582c9008e1024208932f0efe4cfa27ec435020a07f411b8245068e0d6ca02920f28aa1e64ad540b38c5e360c772810b020a043c0fe86312d3e10b43f2846107a608a427e961d2c5a17442cb943f0a5244542fe80b30e2a50741a980df06921a44029562d8c5e08a408581fd0b8206dcb409195070a004428f93b106da1e1c2b287c50e29587627e85ab2d3e043c317846104521f942168ee50eae2094b4085c12bc3037cb1d8ac595362afcb2982f7158d13f6b4f83d3021e4eec31784610fca10b46c1810b020a07f4af0875109fa4014b0e85b72c5a0bdc56244fd89fa595c24887c50dc65072af0d69f07a6043c9dd8461085a3b9408581050eae037cb1d95e109464012af0c62f1b06153cb5096590a52167caf09088ad431b2c31781fd0a9e129c919943f275a1e5ab4fcee5021e037cb1d967aa52307f49484eb7884e3ada9ffc61709f6148c25484a70aa24ffc25182392cfd5a763f7969b8e12518a490c9230a6a2482a61d4c3051e0a4c7505699890219c433387970b3d5a5ea1d911aad2b3cac828828d1fe15a4e21a8107053e4ac4164804901b55a4620e820aacbf08ec1645621ac420c5cb2f568f8d261c52b46cafd0a6a2bca8fcd52323f1594e75d883d108a230c485863f271a14d4b29568b8b6e2f0a5cac5b717295a262a1853d1a955a1e9dd883325c1505ea0b85a8ad0b186c8b380ab1d555a0e29e85430b762d3aa95c6890d1a0d9a55bcab715c552363158073281652342cf85a5021e54aa85dc279052642eab0ec301061a5872802cf2b04f24012b40c1fd0c5e043c08582290a520e14059567fa00a09ec828567d978234d405f8ae8acf72afc56782f915d159e6227845122f90d3e21a834eacef506c4d5567595564f94574567388724ff43f055abab5619da6e1d2571b8600cc8154dc38e661d4492b90532056142433f8dc2a8471884a0d863b0896230468c9423168559c6b21941eacdf09b42cf566386b2598a48ec44d28a5244648e83cf12214aa62a992a89ef31884408821c9527037c79590431ef24144b1d84d7152559b6aa680e09a4716dc691566b97da3aec5b85663a2de598a5a8c32716a159a61ea912eaccf19843378714a6031a4c98052a9864e4aa24d7c659135d596635792570daa19843c3857902ee59620dac32702c606d40a356658efe4e0a9f1c62127c60872b31c35b0af52b2656092791591596e8b7965aac570d64b15411b8236047c79456618c0e18243028bd0acbf2a741859620acbb1dfc8ee4afb8c0e181457d565b8aea0d8c2b9565982c600a2b2bc4fd091e1c52af0c5e90bee1e1c3458572a36f003c00681108acb15948db43618bd217dc0fe85750ae605dc0b183612bc1595629e8d20aca72bc429e8d48aa131dfca84533f886a4cfaa2cd45921b1509e0239426aca320f475d532f886a4cbab27c1410a455546aa880e0ac9b0104a13809eac9701041b656498752117ab23d00504de3fc2b22cfff04f23c8a8bfc62122fd590e20e841b083e2e2a788cf11023a3ddc08a8f28823b046408e8f0cac8301bc021809cac7f461410f4f119f2e3db40918f10a8a718849f1821ea5d3010ca29435386a64ba2b1ecc5b15b64fb45d450999dae577c27e507782d6056c9074f39a1323ce413a828d1e913ce679c828120ed426684c8f6104e642eab1dd63b1eee0484794563b824a049c786563988120fec1b656378cee54b4aee547fa3d60b2c164804728fd58d6193815b028d58ce0cd85c70b4158c60388073299d2ade56382f9156d58be303947cac5b16dc55a5607ac1a581ab15d16f06b615e2b14c6070c0a34cab13c5431a9150768aa941d0829402e16d82d7201558963108874ac0f581c61e830d1585583618b960c97f7589418b8bfaac4b2a7c17f8aa497f70c045fd50b3a1660b6487e56238c42111c6f6562197da0c34552561f8b6e3052b0ecc3f0b722c92b0dcdb904415866226941aac2f0bec5f6561590f6176c2ee8870ac27150c29e8cb0a69711249a5561181aa04d25f4c2ff06162fa29f2c621088e4f92299c5f70a65583e452863eac1b0bfc1858aacac1716ec3dc56098df241d22c5c61f0b15581e18082f71565581607f93f486f311340fc8378ac0714bc30085510e59580622b8e10abff111c61955eb82fe16d422695eaabfb113470f55fb859a01349ad55f99af657d49aa95f786063312afac30f192157ce1ef80a2abe3113c23555ef8c2e468c3ee55b584c21cbc177520392021aac901544d885620f48938df1289a02dcada55ed8b6a05fcaf5d51d1c3d57a60a491ecabcf18647764e0f8c5e114c7074379a246219c438821b05ba0de2af2d225260e083a1c1c41507060baaaf1c6970f111e6e3b187890cb21e6a7ebc6191fad5776adb95dd0ced006600c950cabc34554907558781ae0594107439787ba40920a1c3970285560eac39582abbf010c04c4019803e006408855dd90a6008c08855db8a4a13ca0a1c1432bb31da4198537188964dc2ad0c6eb2b41575e3179492a85b18b4a1655d5863635ea74fc6190876035c74f55d380ee46327adc2751eb557461208c8cab9f3ff498a93a10fb557360d68e86ab97) (q (ReplayFast.packedGroup 6 0x4874042874f253618c436682a30cd659cc3f783d307b22a4a7ccc4fb1e731d3c29643578c561682153c357225e0a9a299c5ef0a653cae03c84b49b8758fc31e44ab8d7a19da251c621107620f489188c30442047c31e42a786ae021431882a70e9a1d3ca3187ef085a119408d8f3909f659e425542a7810a0d5c77284a3054e27ac06f8f10854f0214aa58f2b20860a9c82884d715e50a9e042852d0ea21abc1539539261245f480244a38a5a129c6e1811b0945370eaa58f2b2032410c6e1829520a1370e25b8dc29ed316ec2db8b54922346d425a42a78a5a11f494d86310fde10e47cc811b2032415416d8911054e29e41e78ac286af02141ab83d907a647ac3a7872b26da046c2558f3993d63da2255c4fb094e12ac84c84a31e7147ae1ab83d907a647760428a938a5a179c802811b0f3b27ac25384a28237046ca5a4357810a18c43ce87ef0872518c3c286170dd61d443a687052a9e17fc772835723d62a4c2f7862b26ee1efa1abc52d0956528cb0382ef276e11542b7832523ba0d5a85dc28d04e642d27b4d05105263caa7b0d43f0c5e02143188f60854719dc1518f689ec35a6c98540b18e1210d4357852f243a17a428180b09e9342ec7b0827b1e9150fe042862f2a0208acb03530baa021fba8f5d4630f0a185c3a6852f0bee452698585f70bd215da7c5c42704112b1621c87e092431be47c547d585f631ca3b3c3111891158e1858317157d13f6282852a816710041fb8366816310e43ea87e0810b02143a6874f0e56149439387230a4e02c421a80b3297a01cca54874f0e9a3b9431894630fde0f4c21a94bd00e250fc8db911f29da47ac20482472bba47743b387990b8251821b0c50f1eed02ce0588435158a114c23280850a4e2b14229822902f60f4c1ec83a901621d3421a94631dca042c0fe87270a4a1484395874f223e10442b191490b560d8412384fd057602ccb1d8920a29310d490e953f28fe53f22b1c4fb09ee17042b19148ab3b1d341ac553fac561b62a3fc0272d3206daa20c26f050a3d1a90ec2372cbd447e21a82c928820b3236cc43528fd1afe30d87e08163021429387230e4e1484395874f0e9a02c4a3186bf236e50fca46842d08ca10042028407243a159c36c46bfa23e1afaa46c6310fdd50fe3c3877f2bb90e162e684fa8163021405885250e9e1d34a318ee5158a10b41ec846107a640841c28af527592b16042874d0d7f18c41ac438581be58ec395838513d62b121c2c4f708f6123c49a91ca810b021431886bf2d361fbc8ac8384a83b1d5c16486b124ba3da423e9214870b1afc318969b0fde02141c2875127ff4c249dd94a8870b1afc1c2808527fd47e68fc8cb72c3230aa9ffc6312d361fbc77294ed247d48562f985fd0a511afe77280df242a04341c2808501ca18c4b1d80c912ea54e43f7879d2cea518c2d587510d7d48567728385283a4ffc8db8085242a10b43f2930908ca100490e825b02de15b4a1f52159dca0e1490a941d2c7625d437585ff27fe021407286310fde1e74b3a85ab0d7d50763ab93ff8ea2518c7728385242a58eca0e86310ea2518c3f793091dca0e14042912f27fd4b4e3038609153147e63038609179146563158d829ef75a24b464e03885631c21c2c085223e0e12540c011064e058c90e4385821e18c41c246bf8f0a5a6c8fc963b28c63b9489786bf15022a4a380c43725a50d66a3187ee810b02143188ee5232a0f641e984610fca10b41ac87570e02380cb308f7b0ba218aca3080ab29da036c83088e52816179c9225461ac765a34794829320893dee2d580e50b82508c555963b015653b406d82bf092254fca0a4e0386b23b9406f963b15fa2afc54d80c71e1a0a4c7bd47018eae1bac2ff94610e021c1c701962b2d2a1efc8dd85e72919380e27d8e0300ea12a48d593ad2c6d51863ab8ee5287f26bc06f93e12c764014995c4a32b3a27aa1acd19507a611841ec87e5085a18c40428ee50ea250fca309693236e53b4a5e91eb059a01d4123835b06b20a8c8f9932b0ba2153cb31532b8d9613ac9958852a8c33b94b4991b729da52f48f582cd003a01d4b158247068e0d6c1ac840f082247cc36595a3267d50fe06f93ff2c7650762d580df15362afc57e9653018e13ac7be8f770a123dd29ffc0df2c764ffc4f5968d208527ae2db89eaa7ff1b2c9f09005094618ac2a784a726a6167c8f9807123161de42bb4b518aa62d428cac631010a3b94072947b0fde518c3c286172d361d4406f963b12ea59d42d58a812cd205bca30857703da153c2a981ba950316ac37585ff0b6e1afc4f5c5bb150125d6304860515291afe70193fe810b18c4087808507b20e163f7969b2c0d02ce31f88c3118a20f441b80b312262bcc04381d486c30b2c8f582c9008e10442b2932e81670c044f0897529b627aa042c10f0c5e07f43188d83016610d4b4d87ef08c20f4c11493bb06c202143a883850ba2165c2cc85290d7e17f48aa9383222b0ca4b2e43858e0e10d408585c10f3206dc8ca8385004a445427e941ca22b12a435f408586c218c4059969b0fde0f4c087862f08c208a46c18ee50eae209488a91f30a5217dcb3180852d1a3ca41428fee810b0c0465b9613010a3ca21b0c62f0c6202ccb4d87ef08c208a41e98d831dca0d843a8943f2c56043c9dd91baa87f1c1c21a810b09f6) (ReplayFast.packedGroup 6 0x2cc2334aeb8a82151c57553778b7618fa9afc45328594d160be844b28a54cae3f387dca25318442df9128a617183c31b91712261238ea08870d0f8a238a97fc4330fce11aa97ac3d91bdd4b4e19283d526894b0e479947ca3f310bc7c848f788be583c44048b3916623da8f5c4192af5470630f85af0c7542d62118208a0ab01cc73e4911922214b2133c26704ca196497a50058c1a52fa7b0c6192585366e0308d9a9c0710747014f4188964d7a798c15d289d39de21194089c0b041ca974dcd881e17fc37583fd05990d56a06835491cb54b4702465189721942168c07105a1129623984a48cab1e3c73b44e58c0e1952058cee5016106d632f86d4816306d433580b0880b10746e640b1810a18c40da813301ea04d43f780b1064a518c21c87d313765542058c1b5080a02c41f041b5880a02142168e0f07a6118409a813301f6239427281b51e811ba6143826f216906d62d58405016202143a78751243a3cc436586cd0dd20b24204840f08224c2c2d5937b267e15640da84a724660d5c3bc918b265d3cc690e85ab1ec21efc798865d0cbe1964344862b0f2e4dec997855725fd3d06042813302024eec09a8f4108093d0e0ff95a48dd30aec8f586e90be61f0c6c186769e631a348f586d50d5e4852272c7e5010a101409a88e52cc20f4c0998101277603ec07284611c1e10b4058905523822c8c7a0874f200a3cc48fc84e5242a47ac61b944d118617047a151eb868e0aec20a85f51b062082798c0871e523cc4790853505b22ff27a0d1bb15ea0aec1a98d8705263902472d2d30b56101404281351e821d3c09980f501f60f4c70780b101c2005402588e5265651ac8f5532b8b561efcb2c946ca5a7021420283d3026604040728e0f0fca59848e08bf725530bdc60251c1a83611342258ca4a0ab2decb0c8b9c9e8310141e98085026604049dd80f5026a46ec02480e0880b0214202874f0e4e1cac8ef82692951101604284052c221014b4d86310fde0214202843525521d4490e8dff238203ec058905508ca10047a085ab1ec21b2c969930b88f611f427a52d3886a4deca8482a29ec316ac36a87bf0cce1abc356862b28da4dec0a2859e9e8310149548751086a02148e0905508ca11042009661261203ec0808e7d243a37fc0728e0f016259dc7a0937b0d960a8c21a95089e8337fc36a91f91e824f8ca11817b1ec13d06591808718263d0460252a9810a470408093fe9bff1a246ff4f2b8b2e3caa93ec44508863292202c085026a04cc07a84051dca518c3e9952301c11016202948ca3d716bc2dd8b62880b02148e080f5085a415423284010809477621487cc931b181c304898c880b3b94b364359884e082a058c63101621d3420283d906b11016202912ea0ab04d40424405816218c420283d92b3910168e080b10a4e14843a6863123ba0d6421a9157080e1014200816f20a9477605891c1010a03d43a6863106b210b48ab8135080254ccb364e03884e380a8e0c13301093d4600b800d01c13736a77820a816318c405887ef1ea2021409a82f3026602ac0b787852d3637342bc50a582b64aa27b0c62b0d5e1ab4a0b4f51810a04cc0808135015618c405887ef05e605bca3187850b9a5a6c30b8751228203842bd80490bde17dc2948da323753d0e12d96610c7502c677280b095932b2485282791ea12b261478f428163021409a8133015610b41ec84650802553407080fb080a100c0b7951906ca0da411b82c50efe5074058425b8c42187c61740b1ac8a0a3c13b8f20810b3b94564825b016216ac7b080850c62046cace87e526124b4c890d1b5155618ec46091231512469456f4ac98c622b2489082f30fdd44869de8ac98162170c12d874d28c618c43f7825b0e561d3405885ab1ec210b43f283d9261247045644f498ad20da2564d1b522422a6c58381f70c121ef42158aab0c7623044619123107a3d2474b8ac91be22afc18f844d27094706042811aa36b1884555512195f644828afd15f2719448654d8b0708561f3c48488a51cce2c0284cc4471c3d3d2641e8df1016e10d416684091d2d1b6674b8df10812448212dc6d9016216ac7b080850c62426412d86d9016216ac7b0808507a611842968757054e4edc6d18ee502363d226d8c3291b613d2637585ff1e92532c8dd50998fde1d5c08d87091dca3d264ba8aab1e9218849f550558aca0da27ccc44723813d2655f8a9b1c773aec57e425b8db202143188e3b0fde10e429687570fa61c2412d83250bce52a271dc6d9010a54e42968da3295138de073944a9527137c2e846d98db202c40428f3909ca1d4431894630fde046c98495392d1a45f43cecf2904f2400a36cc0b1010a3ce427286af01de4a6c3a885ab0c623b94a3187ef07a6598c9db92370db25782058c08501622a4c98495390f3a1d3c393826702363d24897932a8f3b02c48978a9326124772153c5f30bfa14ba058c08501623e6479c82a70e562a4c1e983d926da046c4f5967e854f021429680b1854e18c471b80b1010a046c54983d30bce1e747a44e3787b25a72549c2a70cd718c4b4e40b188fa0214318874f0ea21abc94d866b01620f643f79237158902c623e86af0cd60a9c21a8751243a1d3c0428631023627ac71b8e3b01621fbc1e98a9281631d3c94d86af0ea211f4058927d2ce519ae15384350ea2))))) (q (q (q (ReplayFast.packedGroup 6 0x1a5c03780431d96139c04f81e91c4115be268847d0f8a1f0c11b8da51b521ad433b86971b5614c63cf87ab1b5e53f46d044d1800614c46cb85091b4a1cdc38c86eb0822101c37e87571972223c17694c300ea15bc66a84d11b5d14c600187370e321bac23e801f07fe17ac11b804300de207c33d87570e6a14246ed8d4709ce223c44685311baa1a5c3d58dde911f1c64208840705e2368c65c82db1bd11cd603787370e3211f420883ff080e17ac39a888d05e2368c13d8e78911b04a405591e7013200a40ac911a8e6b1bac20883ff059a372c28682b518fd14c600082370a62010c12782ab0be611f411b85eb0f8a17f420991c50cf601bc00185090e6a23744468b1b2116378c01d87a51b1236dc2739284903f000c39b86eb1d72142438c801f0bd617e43ab8d4709ce50b400f8d470e32101c11b84ab23ca3a1483082d919711eb60358afe8e83000471746fd85a60b646d18d8e8ca709ec70e45499d7a1a4c298ce932895000e0008ec9297e3b6400180011d9252fc76c847d0f8a17f420985f30bd608dc34b91c519aa508a259c7c50f825a3a001cee30f3e1eac77394fd1da900067198e29003e1f143e1823729de000c34686ab10a619dc00a929304a214c4480801508220ffc2f587330e9e0b343298509000237dc39084b30a9236ca329c0150bd653ac3908e8904f2369c2a4c129298e44dc8f345318f8a1f043a5870c800738a400185090a1614c477a89bb1bb114c6a778e290006142c7474003a9de126400f80032a3614c477a92010e421d147428d4704ee13cc27b8ea100d207a4aef81291c0e3762298c0032a3653bc7148499003e48043908d9f1636221c44591bd115604948ec85490e823a22001d4ef0f5a000c4dd8dd9111e367c6da40038f5a1ccca778e290932007c75a8ef51bb200046f987211d0a09e413b8da51d4201a409495df291a4ba2000c67f00c2047c2a486511152229c0018531111246f440f800101da194c17b86fc9d6b53bc3d68e8f893217f42f9852b1b3f12643908d9f009209ec14982911b1e39d40348129296a577a6cfc27b1b89223e24c85fd0be6223a3d6c7ad1c521ccc00f81251b3e381e05b841107fe0b3477a82b519051eb6a77874d0d2653bca308e8f04f23a3c13d8da5003e09ec13b8ea108da3ac477d87ad1c0e3ad477e4de99be609ec6f45461893217f42f99460aa371f143e095baa9df126490a54eb893248062fe9200a96b0274a46c1e909e551fe0309282a8c31c8429552e58d564852784c74f24293c068e99214807300e4a5a4ecb8bd617e42b94eb59d6a3ae2762c7c31d831aec1c787969d6b20bc44391bd1d6a1aec8ec8e849d6b1f0c3ca87970afe0e3c8eb8e849d6301349724d898f3e136477847ad9e021e7c78444d9a5de53aa259c2791d1d007e25b801f22de12cc26c84c5097e3ac226ccd9d0972365a259c01f096e45bc2598d9929de3ab200fc01f00d217cc25985fd0a55007e02184b3096e027c00f847b0cbe199c12884b707fe10346c494612a5e48dc7678eb909723b6200fc4b70086027c1ff840d003e3ad47609242803f12dc021809d09b2007c04f84b307fe103411b8d89250a07a43d6937b2a36092a3d6c043096e027c25985fd0822027426c8d8903d248f420380b501e61eb4b438ec51c5212e47174ec59d3209dc73f44d9808612dc20685f9046e00a426c8eb5896e12cc8b78d899b123ad476584b91da93ad626584bb1d9136267568eb109823ad23d6c41107fe092c12886930599136691e9285028d12ce25b84b309b21eb4a91804300de027c6c4948d03d24a64a3f4ec18ad254ba26cc4b3297e136475c8ea5a97e08dc34c84ab1a0709e474244d98966135c26c8d031d821e9c3cf8ea519aa3b8a760c5f308fa08dc2f587c50bfa104c34c91c51dcd340e3e18eb51d26340c7624e938f4e1e7c7498cd51d811cd636d87350df91eb611b84b31b2e1a642f9847d0bd61f142fe8413238a36bca5f8da51b3a13546d0856909a31e7c6d544b388fa1f143e182370f5a19dc25987ad2a46133426884d3096e54fc6ce554b84f6363aa9fc23708fa104420685f9008659041278ed5247a4a140a3802926f64de2a97d28503d20da23d6d523099a134c24184b70d2e3674a468ee3008601bc04f81e90f5a3a62a96c85b04b9548e72094bf846e1a34a5f44ab8f8a1f0c23e84aa9e9315ac7a454fd8f86340e35c85950f2933563e187c106b6578a667cccf1a060ec466a54ef899e3b22a5fc7c50f8611f4ac2544b8f8a17f420985f30bd63b14756847d23893a963cf944b0ad23a92a5ac50f091152be16c8ca4a9471f0ca57548da91a3ad42668ed4a91b134426a8eb0a8ff3b143d38e92a8c3518426184cd1d59518676484bd1d61508e77387a71d313a76a118e9ca89f17ac2fc942ca8971e9c3d28e9ca87f1f143e1823708f61a6433b542d8d2e15ca753c7b10f4a3a9aa11c7a71de54cae219932aa2531a5489444e58a761bc427244a18862083a000c4b90a1219fc2508001091137760208ddca83b146cab55417876e55aaa08c62908a608a2a06c17d234a0ebca8e540987c60e829ffc35b2aa5475e35491d69bb7143c01c8ddb11954fae7f48fff04e63c8a9c2c03d048533deae88cf695f318442b94aef88620852233c46715de14d457c44678a8614f46a340b3885a) (ReplayFast.packedGroup 6 0x74482d44c1922611f423d8e29206a409c71284c1111a40aa01cc47b12b240a401c895913f22914523c4bd208929164ac847d206d27e625b81b58cce06d24acc039096e199c32f86d5125711f423d892b204e130c816492b8972133481d490f88fa11ec81a84b92081237625b888f8cce197c367481f8786507a3d4d15f1d751cd64d094da88e308cc11a885e83a338c4719888d209d00e652180390b92207a01cc03914c90606216832507a63a5a05cc09709e900e601c89590172230c41e91271be2143c6dd40b983a2183c31f863d0b56237201cc1d11486183c4958959148611ec46088c3118a448c41e9127106e534c6f88dbb007600e439a87a9110e16ac2e685c112a6291405c892308fa223a090c0e51f4502e6a69814b1be2243c23880b90fee04840c094fe934302fc98c495983a2244a495c63d0c3a11f4240863f0c7a4cd42dd8621148a254cb1989a0922711ec81441d183a2290a446c6450c86451a0e8c1d1111a172453248ab88fa11fc31788aa911b07442d5860f14ae22a4461888c915703fc295488fa52a039407f8fa3134122362e08741915618ea0e8c81f08f611f4279888f0e8223c441a86c109ea01fc10187c70cbe009c00e80150ce2008c523888d03a2256404b892b1226036c05f82630eee1e247c341d187a227e40a494d303a2075c422817b0b6a242c52c913128261dbc2f2954e93f311f423d84810af215d43b785e50f6a1eec3c585b50b3e2962493c47b08fa13cc48bc6670cbe1b42489c92b04c627e2448c50d205d223e23d88dd111e224246ec61d0c4222aca09847d2d3206b44d548ab8c3e297a448c8910c1e18ec23e847b09ea16bc2dd8a4512ae14f404b89269123183c448863a915310ac453c83d224e523c6f8489188f61cd4424847d08f613d452b847f090218ac1ab852b02f6039410e85bb0c5614f4448809712d1224623e8481122658cc48b853d1341223e4618735907a449c39a488d8a1614243d2481f88f61204308881f0aea1dbc0a49446903f11ec2408af88f5311ec240883d224e534c89881490ede15ea3d2d4571b751d06893883d08f61cd689892c529a519ee01f940e87130e2494745858cb2198c388458380da215a2c0c431265115be21486f30c0e1f3a2a4c4311d5100e633f8038898f131c8289043098640e2298c5311f9a161481f45318b0616047e844e3a0a20a4480c44c789c64114263903689c71354260903a89b3028c23284330fd512ce1438283203512ae1438e4089531b1c3648d528913184c995401f80a2000c6e092f28007007c0018ed5000250fc92184a91d320d6c77187ab0f421222254c7a90f62122677386ad1db1007e00f800124860ffc2068f48803f000c000943f24860d6c00f86bb23920004a1f801f0d62390200fc003000250fc00f84a91db1007e00f800300023b9c921835b0f3e3b8a00fc001287e1ab40018e7f04f63b62001c001003e000c276916e80070004a1f80030d721222209c42b229a36ea001c00308263a9c0018e9d0827007c00086990bd617e42094003803e000434c85eb0bf2000c27684ab082711b420944ab803e000400184ef2a461a6423d87c50f863a8413b8f011d09007e000801f095612cc7528001287e3b3c35882791cf512ce14984ab8002490c255835b003e36646d594bf0a623692255c01f00021a6411b84ab1b3252fc25944ab803e00042558ea5051e3a52255c6c12985007e24c87c5000211ec3e186991e02007a088c6310fd5007e000943f022212ac00f86ab1a05007e00f800104f23a147448e8b13760a3c6e28e7511224b9c70081cd1d0213ac8b744ab89324b946d241118526552a00fc001287e1a642fe85f3046e007c25581111b4a12cc29486b72a9512ce26c8da48223000476b86eb08220ffc16684e309660004a1f924300a211ec2fe85f3081a17e411b852b0e5e01a409480ab022202648c99077253a051a271d21509670004271916e89570004a1f84a9a97e4b92244c6b32429007e00f807f000250fc2448ea525ca13ec001448980061b0400f807f000250fc25484fa88273ac42bb401f85260004a1f801f0d6e000c2758d02803f000400184df2429000e8b78001846e1d0425984ab0cf2104ca5f80010006007c2a48eb90066142424481270e8a343a2a4c293000112ce0008741297e0a4c68144138e8252fc23e80010f8608dc14982791dea3a14a8d84b30d7a4e0a000c003000208dc209868d297e3ab42a4856f1da2142490a87c50f861aac33b8a4d0e9e3b4a2b7c001297e546c3a88ed28a93000420994bf00061ccc3a2951b1da1104e00084131c5d134604c85cd0139104e11b84d10ade104c6d3869309b312acaa54413800208dc2a4867b08fa1f0c11b84d908261eac3d28f031e0e546c25986b92705104e23e87c50bfa104c2f985eb046e3bbc77886930f3e4714779467b8086000c00f8407081a139c94c87370cf648f42f3850b1c16343470e83771c9919ee72289bb1b7d15be268847d0006007c3e284110f86101c2f585f9046e3bd475c8da513761a4c6ec84ab0cee142c74286b51df20bb416c8cb109ce09dc7508cd50ae51346268856f1c82010c203840d0cf6179c39a873780de139c94c809f247a07a41d04735846e19eca2784aa8dfb07a404f467b9c92387413f82370f861f1423e86b50cee)) (q (ReplayFast.packedGroup 6 0x134453280a90c4e34320e8c4d103a2299250ec1e5223527863f489029397000c16349318b9228f2054c4d114ca02a475287e309a24ee45324923922a008c00a80db1262248c336865f12321c54490c0c71241021600e8015013202124e1ce2b1be6378c50e49bd87ae45624abc5ab0172255a268c0a908fa11ec4e589bd0e9e13cc27b89c3003a005426849c3815226f43a789cb14ae181439588ab13c227cc22689aa937b272c05489c3146a295c302847d209e14f449c872b115627cc4d5844d0c4227843a58a4d14a2506c31d80e511864a5441e9127277e26f406a8ea494a322ac4d5813101ca506a526c5ab0b7602e44b449e1915626ac23e847f08f613cc27b85ab012e25a4a0d945301ca05fc295862b14bd272e0548a4314ae14d4827874f1255270e054872b05fe27ca4deca571386274c53a8ebb271e264a4c4c42d1b51261623d848102d2369a493c5ab1d2923ee51a899311fa26aa46ecb1b1ced226612882c8897703f425d485b816e04c23d3c50b0a123df23a0c989007229a2352c9bd14d2272c37a8a508beb1b4474745658bfe1d0c71e4361a0520d8482340a9815215940008a748b33000c16445658152199c3368731124e15943f58a650b3224b4827459994b211f423f81010a5618745328e2b0b56197c31d85f51d3a42344b8456581522994333866d0e62296449385ab0aca24b42cc85f508a245ec752469f812e04ca2faca6514de28d453a8ea513c226aa2ccc0a90fd5161ea9688988acb161c0548a650cda199c398892708fa1fac87c91090d3e1664887856505ce09ec85c459988fa43e4169866708fe19c43ca87970afe18ac2cc8371093a14ac7f2889905d2019442d825d217115967748eeb1c5616ac32f847f0ce21e7c3d3910d21c21e242b2834b0c3a44f474e86368b0f02a4532852711ba1fac23e847b21e643e425e91088a4f150429a8a4c8153199c05484b70cbe1b3c49580a98cda199c47d862714ca149c315861d0bca1cc416989270b5611f4338898502263ab46f985f51f3e1d047298e4f2082230c3ca90730d4a39b405488610b0e297a2fac66d0cce23ec31389850e62149c2fa87c11d6210f409987f312e209ac8ac4eb191f6249c2f289851d5a149c00a802301c204c2756c66d0cbe10fc9a8909d0e2215b43f049858cce19b439888fb0bca189c53285270bea1f040138671004624b44c2843f213a4f5414f904f0fe611448ac8383082a499c19848fb8f82199c336873108fa11fc2958d0d020223ec8a38613130a2992755c7eb26513a9e9f38eba9d4b29d401c89929d4318844d54e9d9186449c4e18a749d33000c20883ff0591296623e847f0c5e043c2954927924e29624c2c92d0046005406d899314ae24e405f8f76925b2614496853d14993a5630c954e9d2710c42324e8f88fa11ec27b49858a762612710c41f24dd291e3048e20945b4264892941e92fb25f4516492b925611f423d9029148e40da745c961007224ea744d275237527863038621101219b432f87c70e1a181c20f87cf24de0c1c4de89e11b9710ec6e54aeb807224c2233c4670a762baa740c8a3118d39fe766909d1cf715b482d4e798a36117a73ad651118525f601c897c943b181450e4e33a662230a717d60f121138ae303860514a1388631c91731ced381e850826f218938068c286389bef053c0e94df38c1218144c14de9a68a25a24abc5bb0b5e255a6f1c7e51d9a4e3c384861b087e008c84e8eab11b6028c22785930ada131c52180b907bd377e32f86711dca1e226ecc00324b5375606a81309b9703548a94dc38c3610fc6e1938e8fb710f438487da9b8b10f499e4dc38e123aaa6e0c3c30eee107c442935912160fb49664dbf8cbe19c4abe87889b6f1f9438493be9b6b1c248ba4db3a272507a6d7c43f0f1136ae21f82169b530f4c7f64da78c3215ea6d2c0d50e0133562168cd48a2b49bc3788907114614526d0c4bf1e59367e19083b10f1e4dc26ccc3bb04ae42aa6c7d07d04f23cf26c6c3d9014536263c485789b0718b4b194d53812e07d2687c6170ae934363e081fb0c36451a681d0f30a1e3e3266ac32507a60da265cc41f290532c619283d3089e0e7263fcebb163745cc31f4aff946e14ec51d49858a8e248a4b6c93b130a05fc4b64af99e6e09cc808427184e24faa05cc47d08f602e247dc01d002a23ea4e1ca57271a274a4dec9bd149a1be44e149bd8de21bcc4de4a59898e290a522c45325ed260620182c692e311448e349598bca446a489c971017e26f2446c363059517ce310844b1b8513061da841f283a18fa25dc4592255000601c87c70cda197c23e847b03a212ec2f984c10002223432286150e1a260c27a89890de240bc823850b0a7e3df448a81292529223601c81d1097617cc00085c9235900060e889810c2a19b4333847d08fe11ec24086270c02000470c92150a561cc4174826f1c3913060e884bb08fe120472a864d0b92260430a84c08be7184491589130072074425d85f3111a11f423d84f30e9e243a489c1d11485243e3138d828be711f423f847b0be6000472a8e190a521d3c25544c18c4e180225dc1fb130217d438b41d188fa11ec260890f0976363471584b903a1243e23e8e2f097a27e472044bb897611fc24084c70c86191430044c788fa27e426344bb898211f4820890f0976) (q (ReplayFast.packedGroup 6 0x128e223841d0c12128c105465f878228b22fac54f0b7e15ca293c00108aa0a7c19282e1289208046e6954d005258c4abc420d8856031c10644d188120fec1b244818f821fb223ec00101a2469a23dcfcb1e4606fc7da424f8002377401480cb02f1074600086931cb5016e0008821019100e601c8f2d04f2401a01cc29304f63c8200ac3d5257d0006000847b0902016c00a8f611d490056127893900b6005401c89ab088e0744532800108f6120430b8f610b9a15d44c981490c12128c88c424f80b611f4000405b849e290a01cc05b0072134453a405b80b6264a268c1fd0f82185caa144c7910611fe20e9416804f0a7c013447d812e11f423d8526851303f49fb405b9dca000432f8671042636bc4c24015802a28d2000c015146a0c5c000893880b33e9c461403388320f0422f402788b24c72011c62d0975007626784b91e4d000600e8a43003a074426385d10002465200ec1d1003a299401180271be6000423f86a501ca22aca5d8ea112ae1342013c0150fde459c09486a480472994011801d000211fca5d89570eb613c482d4023802a0004333865f0da241b4832873d12ba28941e7902507c63b9445e8740803b074400e847d08f60164013903520823cdc011803300b6044c399904f1f9219441448f810a123ff44dd9068804f00740e88059004e005453280b10fe5016600a811308fa11ec80990151e464094019805b0fe61ccc27b90170ea240742848650804f009c00a83cf079227d2013c015129a0f0c4a5401d802a00041f18023003a243c0588a64803b000423f94bb002a0f8c1f0802308f611f44558733064a0ea408980010cce009c00e86710366243c352810114ca1e541348ee5117a40d4820904f1fa60e9c02c897d131a3f244b684410809008e333865f0be900564a1802303a229940008961002a3a8431e88c12246254c49388fb135625a480589f292d3088422689f292a7254c4c98961135600544a181d114ca2584750863d118620f4460912312d2469473b8a172612281a4a1c9430046074453286030c1218147768982802b005453781d114ca14ec52b49619c1e250a4a9c0232bce250e49c8015063629ba495c44f125524ee1e99196926316ec46e492780460004333892708a20a7c4de9414924f008c333801d23f2463a47dc45120c1005600a93bd12751a96000847d0a5919d606a82c6810b05f42f940159262250c49c801d002a021401180992612197c1288dbf0d4a19d404089688ceb07ec00a80232612197c217844f08ca0944ac7867508fa009c00e8d871e3e0a1c13786191e5a3c84a3a8f3923560e22352c027002a05e43528e8b01023ccc4bb80391401021649889431d4a23ec042893891f7377c4934085942e0744532893112863a947158a75040611746f48a5711f614f431f808511864cc450349438046579c49dcea5126355f4011492d907a230c9bb492b87a64b82491c62b0b51248657c8ffc923341e4141828704de42a248bc0bd1f0124562d793ec9227181c447c8850b5e4cea352caeb12291a063bb930a8cdb040417745278b9a13d2270c76f064a0f4c8ff424f93f224aa0dac5bb0c7502e62188f908047074453280230172093c0da8a4c849f149c57f40b9804606d4336865f0172293438840b98172008c000847d08f643dc88590ef220612f452684e08173093c01180010dd61a04352892b01711a963f287528d03093c52686a4849f274c52b824f0dd600043ac86f90fca29d2127c023111d02e64dc8a370dea28ea011c65f002a24b4011824f1fdd008e01182b313a5008e05c866d0cbe008c388892d050e440a05cc917004724b40e88a65002a008c49880e10d02293448987e50ea2296400a802301c212dc05c89190b7624ec4a989431242258248cc00108f643b487d90fd0cfe3e22489c681149a24b400a81d114ca24c401180e114b202e400a865f049e3fbc01180e11f1a440415885bb12851a0634087e512620054496865f049e3fbc00a802301c23e34158891312311a0600a80231262038449684b71246293427893031fde270c336865f0e2a0a0c34049c3803a005404c865f0ce211ec1ec81e31b111a06000847b21b23e1486d90c90d02376a491c931125a248c00a802301c258ea33fc67f1bb524c601189310862000423e91f327a924c649680150cbe093c7f7800108fa009c00e802323e614b4080882b1cd648e4a20492d88fa00048f98a69125a11fc294861d126216ac0e88a6508ba2c6c4e18de314a12c6e2d581d114ca3ab47158a5094d324b423e80010a5a039423f85290c5e1874a5d89310b5607445328015004603846f984d114bf025c09a44d18c76230489184d094b313c409a44d189a225a2496c47d000214b423f85290c5e18748f989310b560744532866d0cce197c338892d2bba005401180dd03a2299441595452cc2294674e863a949b0004336865f0eb61d5c3f287149263293423d847d09ea13cc98181d114ca000433686670cbe11fc33885290a5a18bc498892d2a8a5772526c47b08fa13d42799303000247cc29689311d4a10c49e74931800211fc23e852d297607445328027003a005401181011cd6255cb23459988221662268c9ab1f46297a0e8c001121d02a6a208fee800302a4268800114c902a62688a650c9e07440548930947b18a422b82288153) (ReplayFast.packedGroup 6 0x1046303863a836316d452540d9847208ec22c89b2804b251473b89728037186c6d54013802611444e782f713dd004e00987c114e2004c00d86610ce61f043c489cf004a1ddc50140258f8208dc73782b32cce3c0a00dc01307fe119406c83d907a6004c4b28a13139e19a433086d1047208ec00d8025061a0bdc49a89ef05d60bb407e874f0362269c0be8e1481b3004c11c82370ca6104473440218c7645cc1ac401381b2376c0098021003608ec11e8433082a038406440d98cc219cc3a58de901b2237c49f842d0862118c4af87891c0e251c4ca86eb0eba256c7e38dd1029e25bc4c349479c0e1bac4a3898b0de627ec3ae89958cd2198436a925509e215e24afcde901b224fc218842d1c0e19a433082390ce608dc0f487890af249548dd493f91be1d2c11d823d082a08dc1598e1691bf036411d801b004a08f44af83d9261210b449f89b5082a07f44ca81b111bd257e06c8de90cc208e4009823b003619cc11e89d5082a0324705878902520bac4d6895f1d1a0b5c6fa49d58cc219cc231878912be2752703c013004a078c0bc49d5847208dc70340d9939e37a42328431085a1d2c11c823b0ce608dc48c80a32ab638ac3a782ed01b20bdc4f440d981b20bdc4ea40d9846e08e448c86690cc21b5400980211c32025c06c87771c5138661208237078e390470c90869c5708dc11c891913fb19a433086d0931708dc4fe8e2b13153906009802502f208dc71589649c530ad41598f829bd31d2c6f48e29085a39047224e2b829e38aa722c661047219cc11b87891b1d390611c823712be0acc79f827920fd38ae1598fb29c5311ac6f4c23b047a37a420a823704723b6a6f4c463046e08e41384d8f9bd2363a4d9c0fd05d51d2e2ff9155085a19a43308239047608dc8dd86d11c5226cc7158ff50e960bdc17689d49c5726cc11b82392376004c11d802504de0ac417b90091ee627543a588e49c5308dc11c91bb0cd2198411d86730f121b44714877712be09047fa874b05ee0bb44f44e29847208dc806826f1ff138663bb898a9c17004c00d802103f603640644a67847608f4217921d081610524fdc9fb0eee299a6f9c1e11a1937a6142826f1e99378e386921c92df262c379896e9bbf1dbc1a14a4b8c4605fc5254ddd884656526edc1fb0f8210fc8aa4dd193fa1bcc4fd49c78c0e47024afc9b30eee271a4a3c9470eee257a08ac1151e6d256e4ad86f312bd36fe15a82b11fe90bc622a829f05e207ec21d841506560cb40e880cf01ae00a26dcc785255536be06080bf1719254e178895305d536a62f388fa9b4f005c00680da9b3b4d3ca694d9788a64bfa6c9c18d07621e3c22591329b2336e410f4d8b864a0f541b44d898c1a02fc2024d8782fe16c4a294d0d81fe4af267ec45901fa08921c0c53d070133be2d8863a94eb10c430a8f1914ea446a58dc62f15ff44aca64895695f309047f84aeb8b62399a53ad41100023b82537c6211c6d29a6253835683a30a7c0e84a65853e46040e8c2eb22a607441634a59853e033c08393b494af15dc731857294a3448c3204a4d8a9e48ca3a0ce810a21166620c95a88957000c2cc8e190e8212aa525c4472a3a087a521c3cf083e28b251dc77707864b0a161c2bd0586105251bc095011e00a251ad265246500060558047000128968958a1787ee47a2503c7852a3e518a3ffc6130c5210fc88d8f19280e453c11480ab00011b7e35991770dbe11ba1b9c6df0d6a19da09dc13b06e61ffc418818e800300048964a0180024d7a4fcc0012d2d27d6000933e8547000415149f3800259ca4e9c00128bd270e00095ee93730004a1349ab800259324c9c001287526360009602835300040d449858002539a4c1c001253925f600094d68e5b000439649778002292a4b6c001239525a600094c492c30004928495d8002483a081c0010205255e0008ea891cb000447249538002396a4a6c0012705252e000916a92870004a02416d800205b249cc00127f9249e0009182921f00049bd48d78002426a1aac00106a90b4600082d0919700048f148ab8002474a410c001234511be000846e8cef000433b4029800200a22a5c4c30a9651fa2a4c0010a91103603681df0ff108be206822e8ff320cc1d082648bd71f0c2f587c10bf21e2434a85748ebf48442ba448189021d7c62786f118a91d7e37c86f319d912066778c570dea33f2117c22f0902000c3af8d930506362a3afc003050a0a3c72e4481890239023a0c7c50f821a1c38644819caa08bc20383ff08ca12043e087ef1e1248c496446a580da4a12350c6b129351046143826f1d0908be1178e41081b0a1c0018e18854f00fc04f422f8002395400187c508221f0c1ff840d04721ac433b86d71b2248dc345874f05920a9c1178e291c8a000c70c82b318ea0a14284850f1b3a48e46e8422f80e608bc35280031cc20a146cb422f80021f0c3e282390cee19e476287411dba3b8c773875f1dbe000c7f7822f08e61b6c35087f911ae232c6e88285247236723a0c4cf00e6361c352c5eb0bf2215c2bd42a79caa1b5c3a782a6881b39543e28411080e1d0420686af0a4a1d3c77b440d8d5e17ac2fc86a50822101ca7e82ed081a101c41283a71c3a22ac4108e4c9157209470548219c920ddca5747419caa3c2436b46a5a4ae48dc2b946718cb21e52333c3f72235)))) (q (q (ReplayFast.packedGroup 6 0x1b473e86b129361c84835904d0562007c81981250e7e001c81f92c909d2555c9404051803e40cc72582591ff61a140368e7d0d62526c22a8371007a3ef401f80510e420b7c09488e521264b5c04c903f096e13c40c990591fa201940e640519f3a00fc0368e7d0d62526c22a803d209a014411c903f09d24b541aa42399fa2017400f90331c9609647fd86850d62526c1b8806d007a3ef424c84b9039a416427886fd0e3d073629884a480a3392c12c8ffb248e014201ec6b10472007c7258e4d007a15fc0e68f350d4a01b4a4d80412592416473e84550a6204f40ec87ad1e0a0e4c01482d122560a942f785e50be2105405a92a7049d273e284850b20ce26ec7bf403d803e40cc4e792e71ff61a1401e92471fa2073479a8583096e13a481f8065212e127a0e6c9cf25ce07324e7c71f1e6a238614790228e3f392c12c8a3480a30a0c811401f8e3e3cd40289063003e49ac807401f803e0144831826f1ff6204e97387b184ee408a3d5c26f1ff51c7e00f805120c615ac1428ffb25ce4164811857109d71ebc837411f84de403a028c01f0ae241bc02887ab20b101462b5801f823e418c38f8ffb00a21ec400f8f9d00d213ac2768291142d13ae08f90630f62416438f8ffb09d611b440944eb89d6418a409c7ab20dd1ec63d88f348e3f047c1439062803f047c831801f0d330a1c7fd401f8d32014408f90631c961ec479a881300da007c6ec903f0d6e0184835916f096e4a0c46c88951efe4a1c4dd871f20cd204e08f906304f6403a3d8c11f0d3b0a4c83144eb8f62416208fc11f207e375c79a88e1039b0a147fd411fa09a1a747ce80610d163ef408f8a290d561b5424c8e4b096e13bc2758f3520b200bc13c81cd201e022440991bd093e14c403b9247139e28d681182831ff528a6611869d8d3a01a4039873b1e69285e37e902291c30144968469d8d3a3fec46a8f351c96273c39dc279201d1a76137900f0d3a1cec1428f35008a027239dc4ef050a3cd238ec72120d51a7608090548cfb40cc25c904c890b142439d869d099a19f424286db110e238438e47b18f62408a479c6070eee23cc44246bf887e1afa509c3d70f31281e11382250bca285a1adc35b258106de008800d036d280e0ff890f1b9927e673b917315d527be2238032903f220c40f49e99d321f1422a9181053e0bac3e188ab0e0e12ae1ff84aa93cf115414f82eb04be1f0421e89e7121e07fcabb49e7887a1f0422a829f1b9a466453249e5878608ea0e1c41d10f621f4891883d0c82070c104437b88320dea161c0030585278e2e18db893bf185c503465f8832197a106c60d041927560fe9496939f000c97549a7800649723d6c0410f591ffe6ed87fe9277113c49d45f58c2217d2352c4f10d4926663429384931f1a24909425980064a82118c23104b10e0e22a838292f707f4a3a49778c56566a1bdc3ab06f524d63158976923710dc4fc42a392da0a8a421c3bd26451e961de942a8edb000ca65432986525422337c6871bfd0d4e00183528cd3112ca4a4661889e236a15bc32d0ed908f62a785c114d108ee73c863a81b30fdc7084025939e0364012842f243a08ec38489d4847710bc90e823b046e0b1c11e80d50cde198438689ef047219a422995b7056e1d344ca42b7a0220b5c7cf423d885e4874375823b046e0b1c05b8a710f4a263a012c0d9139e08ec11b8025243a0b2c421843d087602dc50182b7145208f44bd42b7940602dc17f898f13d208f630795711be1009606c89cf146200941fb89a7047608dc16380b70dd61c2448d823b046e19d44c787a505fe27a2012c6eb0bfe08ec11e8237135a246c33a8935131e0adc30682ff13d227943d2944d1b7602dc4618909058e203c21a8a03004a25bc8e0899927e6278a4d6c7c12b79269e17f831913cd24d617f89de92370bfc18b891a8cd31bac2ff91550472387472a82d90e9a19a206cc0d91462273c11c88fb135a3a643e0842f146a1d3472a40d9939e0c5c49a823b046e19d406c841d131d036606c89a7046e08ec33a8319046e284c535898f283e26cc43e944d14e119d621d8674942708e411b83b304ee0a0c1df8a131cb2395c1708a02946b19bc3308de2932b402c4ca49fd8c1a10124fdd0650e8e413a4eac237047227f48dd49b5a02209bc7fe49b3887a36d24d6c45114cd26567c982d91f35262e0588262930f108c6f34973894e28d24b2c1e107c119ce20e860d04110ade91882b68cd308ec11e8e471c921052167c5cb24150ade4c782b70ce619a43ca8a7114b60b3c11c823d046e0ea41e783c3073e25944b98a02859f183c11d8237130e273c4c5883d224e37c46dd8885016e1bac1678a029317107411c823d106a21f4a0f845f134e11042229337074e27bc4b2817b263e16d40ea80811269261e20e8311126a261c43e941f08be269c222931f13dd261e41e8ebb14a50ade33986690f2a263c20e823d046e29c452d8a13130e183c221878f08fe1014209894510fa1dbc3bb883d1406534c0a4836d086a273c15b8ffa930f0edc50948f581fe23d2167c435059d25ce1fb944292df181c4afc41f078636cc442495b8c0e58bc4a3d17123810ace6df8f7d056a0acc7b84945aa06117a49fc5b50f1e1eda46fc41d0f131884304845f080a21ec05b912304420394097474ba70e17fa329c6210b76) (q (ReplayFast.packedGroup 6 0x114c410402588a600948a1451584ae0dfa13ac2751466199c4c8861108e646b42e589670a2a29cc3f38489117a15b42b48a05029e3eda28ac611235a172c4b3923114ba1ef430788611352384c70785148ccf247c1018d4f277a3b949c887e70cce29cc40e8967148228142d983c90d8a1ddc31189bb11661eea3efc47308ee02fc30685128e6b44dc4b346fd88e611dc39a46678fd229b2327ca3514b909d613a8a548b9f1bf49ea44dd8c2a4d02168c18d24f21f7c2c642bd845e180213ac611235a09d44c886150b7e29746a78a410b56172c4b387ff079e26a431482bd126e14e426e889d107216f4a48817b0292199c11442bd84ea26442df8a5d0b56172c4b387ff13524d8498f89d105f227c213ac5bf14ba0b445368d4f148216ac306841d0b9e24dc2e589670ffe0f3c4d4931f04ea27c453984450f52117c209840513a221f437580b7057a45bca2645cf8a72268226ec47308ea020c26e453f88e611dc2e742d185a2193c2d5853f0ffe247e9188a5c8fff188c4dd87df213114fe32785cb12cd0b4629f899105a226a43ff8459060e27c237ec50523f514460ac86fc85a329cc4d486290a7e353c23984770de2182c20f926f1452241c45185110a3214dc05b897f123e1854168499d833625da29fcd4f0a7e14dc520453f8a7e353c4ce873308e611d4814903724a656e229fc53f126e353c98f873308e611d4814903724a64114362830713b5173e20f860b0b9d28a620f860b1451294e24894028a7f14fc4d04a4b88e611d42538505137243ac24884e8946f0f9c4214a35942a28c63cc836e945311cc23b853f0b9f1bc498b926e8927129c1ab946d291215542ab874f2bb61a1424985ce942f129c6c14a03a71a1be4500c90713e7228c28c481d935220744c849e78fd2563a4d0c47308ee519430689a0909f07e423c84770bc6213c10f48af883e507a430c1f908f211dc31185b510c222bc4dd46478c2a191a28aca55085611cc53689370a7e02fc28a412d812e04b24e7c09703e1270e3788dba937711e423a817f0b1926e63169352935702041e281d6932710b48ea498d879e074c7ed87b685770aec1a949858ede1eea4c1cb510cfd25f6a318785283125ee19292f906d925b614f83f906560b248a98049005125a630c84990af52586b138d6692bb45cc4c3495988ee11e44304957876e0ef41d88b36929b404c80d84bd2029252e20f92cf28f9250e03a88d29273184c3f0493588fa3e9405a42df857a0b7a493c629035208a248dc19927ee07ac07880f702d9243e21f9684842b00a40bc80cf0429238621d91e885eb100417a458784ee3d12033c0670b0e476246cc54727d1049e09494c68027004c09348c980262c6a448c01313cd222e0098a028003004c000482f802628da1b9c01306e51b7e00986de85e3004c178482180262bfa40ec01314e9149e009852688fb004c23e45498026152240ac0131401204e009891a8547004c15147b1802627ca3d5c01313851cee00989b88e5b004c4d5471f8026264a38ec013131906a600981a88dfb004c4c246ab8026260a352c01312f91a76009872c8d33004c49a4685802625b233fc01312d119f6009897a8cef004c4b045cf80262572081c013020514c600989568a17004c4a644eb8026252a274c013128505b6009816c894b004c49c44998026249a243c013121d121600988c888df004c4104393802611ba146c0130ced00a60098028804b17941144013802600941858a3080270a34009436f8f1e001a146c2ab004909d63148613243d09ce79d8275218209cc7b24275851a09d47a5434584820d121aac6050be50b960bd8d9085bf1e9c7ba42d181fe2892160c6f108250af61b087a7112109467fe824fa0ca09d48084239878e488a11bc5cf235904567cf81151f01073676b8de0824f05b48c5411f9e6e09e480840899ada379c5f3405196e653d4614401f846e00a415288cb257609a2003c00720c6007c8198051099a4132032c9590451014603280511e690196003869c80a3001c831869900a2419c044900f00da0194835800720c6392c72689bb0d26010c9808f7f04a237646f282bd05221af4811903f0eda0e2446c932d05ca3e72044c00704f6418a032c00720c6392c726829304f60a1c1488f35201e3fec81180431bca09aa028c00720c6007c819829304f60a1c1488f35201e3fec81180511efe2ae433f871d1f3901467258e4d058209ac835904d000e418c00f8485206500f619593c2800f001c80787ab007a014479a801f20661a3402192af207e019482c84f101123ef408f81e908da027c36a906f00d21aac4178f9d196641aa08fc0070f62403a044c0071026403a032c0891f7a4b9c0324089a09a014479a92af207e00f4003900f003e40cc8ec88931112273c2434065a0464bbc275403d896e00f47fd868d00ca4ab481f4065803e19f2028c0070e7500f608f8007800e3cd48268051007a2382028d04d024e3cd201ec0071e6a491c7e88057003e40cc2678051007a3ef401d8089102a2224417906f00ca3dfc9ff848b1ff5019600f92a5206501460038f35007a3ef40e581bf2046491c7e84007803e40cc01e8fbd0076392c12c8ffb00a2001c7ce8f7f209a007c819850b05622ca4098881d0506222c811803706de132c82c400780a23dfc72582591ff6) (ReplayFast.packedGroup 6 0x9d408c89a9113a0cfc707893714aa14f431f8e810fbd09d648f889c8233046444e8621067e18240fb847908ee29cc3de842b0bc621cc4ac88451212230c105863d291e295208cc89d0c420cfc304811904ea162c31d83f107d623044619453224620f4104814906b6170c4b38fa1234a07045028a1507d21e1466a8a3286b70cfc44e860904ea38e42c5427584ea22f430b889d0c420cfc5028a5505a24efc8bb8a33087a0f0c39a89d085a32274375899b0e8229b213ac2d1088e046413a85ab0c2e227431085bb0b6e259c52089e3140a0f0c6c8862b06b50b4608c82750b56227431085bb0b6e0b421adc17b094e4d4a168c54f0c2e0cfc44e86091466259c52087e514da0b4431e88c3107a082c10480b7029215dc2ba8a550fa612446f38ebb126e27446a9835b05950b4644e853b14a909d630b889d067e108c2dd896713c6281208cc33f113a182408c82d10b1609d423984751c72389c5498e2c85a322742dd85af12a9046644e8621067e18244db82d11442107422389bb08be10141f4887b110216dc89188a51472088431e8119124a025c3c449bb876e0f0c507946913ed0b464db889d0c4216bc168833f0c12162c1f883eb2382233444189ba937f17344e749bb94662854abd89ba936f22743108a5d0b5e0b444db8a14937751a450249b788663e424d2c89d0c3e29724cdc33f113a182423984770dd61c244e880c71d7626464f9884092a30f4ca9c494f8ede362a4a4c41d031a188c6c847358c1a031c22384048ac31554a12433f84ea0cfc531438588a618b439a8a44845b18b4274822c867f0cfc4c840138a9e0d5c0cf81a11b0618ac2cf81d9002651ac1c282010a0a528c2b049418d5a1b44344c6890d0e1afa427c4b106ad1d0623984770c0a14ec3a08ebe867f213c19f891f223a29ca49ec619035613a424c8a52923f16ec4b3484f867e11cc23b8607109e186477285bb129224f444292172236241c05b843b1146250448f8950927b3b9430387bd0b5611e423b89490b6e16bc442894f12aa23fc4cd893d03f25892427c33f277a28cc109841702d2181c3de85ab08f211dc4d281f90c42111c427887502f621ecb2481ee934b084c1fb89a527e626a24d2c5af14b9036606c821293471864470494b8756252a4cfc167214a4ecc23e819f011607b24cdc62d0a9e05840b98407210a13a401484ad1371101e316854f0c3207ec113912b144a13a42039234932f10ec9a449799c6618ea49ac1fb23f64f642828498925f170ca5b48b38c5a24a244fc79308dd0cfe13a833f14c5175e2e092328a33006c30d951f0d7d0fbe0ba89df00350cfe45983ef1322146453985d7132211e423b833f0f4626a40fc8621150a11cc84e8e390ad6389a3d1c62d148a114c8b3909d0e6b0004114461d9c1e24da19fca330bae264419f861b0c3a0f3c39a461d87d2187431089a9113e24a453689370f0a24ba19fc5d713221e8c1f485db0bba188450289a9113e0cfc536492f8d7e1c2418889d0867f106421f909d27f608ac0a48a1513e249f4ab5832110f621f443888632b820a5c19f89d1047e1c2416449298c3603fc1138a25280e032c274489f887e09d423987330fe63b348f790348f470f0c50245d787de297228cca5d113a14644d4862d0bae24dc18b86671465175e31684bb13e2383c51995e705f227422c6c5c11495162e23c847703f21884542453f8a7614fa0afc557034a057c96d45198c4224d21f7c99107de146488e889f02d24ef449489370c3e163423984770b16286c29e86370bae230c4db88a108764f1c289458b8c3e11e423a841107d2230446188ad224e162c3d1962e92534ef40b4889f0b1a09d44948a4904ea288c30c892f12f21be48c389be92f311cc23b8a012b9124be13a80b70182085c21d89be913f24bc527816904ea2984302861f0a7a11cc23b889f0c72230c45085130182272421d820e913f09d453086050c3e14f42398477016e276a28cc3ef04ea4ef40b48e43223a461c10993d307f20fdc06880cb132e14642c68a4f0c0a29822c6c2750c0e182c5244519816e09d4239847908ee16345308a49134626fc3de81f90c461be443a889f0a31163630f89790b1a187c2bf8a2b05a228444cd819d03d604a44cf419d8326067423e499f939227fc84a824100bd266e1d483e892f325e44d249979e6203dc355822492ff03dc5034979816e034406580d512f21aac686497988e611dc4cb8a03133d16363de858c81ef03dc0788028926b07e423b84790c0e1ef454242d188f211d416845f188b2040c11243ef87de259a0d1c96b08ae1864112912b034617c423e893510c125ae07b93f08b1b11e423b81f915090fbe2c6817f12fe25ac0c1897908ae575a1f4c47908ee18ec1f788c107d60fa443a497f8b1a060c0bf889d0c3e26ec4cd8a0b1352060c0bd8a73142a25fc96f4a0b88e611e423b87bd0c0e107c54283ef1c4638d40e0856b1bf1266e0bd899b1416115c848497f887e42744bf8530928f181c4a3888487df11e423b823b07de0fc454249bb886247b40bf89a902f626ec7e049db8c763a0428949bb8a9225fe03a847308ea409c2b59038923f1be428c458d913a187c23a84790b1a22c4462863b1167181452a489d84ea298a430c499242d208622b88c8903b10c422988c88fff45349c646678862))) (q (ReplayFast.packedGroup 6 0x856223863128f6188421d81fb05ca4f9431d945301ce23340bd88830a9e18648fb8e9f223608548f58b3d19360f3c9a2829f0c5612c45028cd3071616a2172c4470c4216ac2db85bb16aa2cf42538419078618ac17293529437067c2d0806f03d9285e318947b080e18840fd8d350a7a181431e88c1224629bc6579187169a46942dd8d0b05c2337c1e48a1587c62812508c32b1359283e30386051ad9101e2038a0b862e307a503cee51815281621d86192236409480c87f30fde15b438486be94033b3435f87090fe527fe1dd934a83b726f49d7915908a227c414f81fb213a459c4d6815903b6079c97e80cf0052273e25885a4919f06540144873a436067ca364407880e10ec381c10b0a61101e74f84068dfb164c081935513fd164e08181250fce164c3f28d6f06362c022c9c10310e6049437e93af0fca1f9c09f8b010456164a37ecb01020604943f387e50e064c2446786fd027e2f6a381c873020604943f28b0104561c0a439c103024a21cc58049598776095c36389ce90e71f944ac459397b6182412d88cf0c7a164c6b146fd99ea24c45b14593918620f44c38cf4827f040c9de81250c36040c09f8db72a8a1bf4580413f827e21cc580413f824a040c219813f08d6028c227859307bd04fe0928103280e427450281fb08661f04580895908a2456414f87030706105409f86768e071f9c4678702936f06fc7e147039ae6096c38188c1224630bc5008b628e071c0c31e48cf936e233c6b74a05824a186c08187c108a6450ca038a038c5e4b6433e49a7934e0bba500d1a51a31259e06b8028916f08ac61747038c0a358a288d09d02ca14448b3433d867a1eea2f8c70b0e060a32251c2a1276904966bb8b01024a0c346454125824a2c0408189ff08a2279c4b34125960217c4092830d190904965808125020617c437e93bd094622da439c31b061a321a2f8cd730be2040c2178125160227fc9d7822b04b6128c43949ff96020c0466045f1824a4ef4081433b883e0ceca0f410396020c5c69d406588b20a7c21d89f100ca17c408186ab29ba44aa032c19102b201924fbc42304150e065379123118218841c049f39602037c4ddc9bb1f0127c621d9586924b521485c48b78c0e08ac12d863d118620f44928bda90e7181c43988190c7921ce3038b7722fe21ca400c801116d276e303863d22e24e3236cc83d0db1274636383c70f75273e7ff931b2035272671b924d27dd26ee4dd80c1017e2e1a4ddcc7b017a2f32408c621102229ba4dbc5471abd26a60b280d7094104960928d76934b110c68c49a18f864662092c125062e2c024cdc1470051206e2238c2e8233046440d46578232195a402c119100908c608c82308017046400547f782321fda45bc119116d200608c88008ff704643fd498393060a840d4412596c6266c0928d3a8e831b143dc436188a210bc14f925f22b104965ed812513421fa41b087412b1a33a421693288e8326840928bdb06c22c04a6d884512161fa439593570eb10d866b187e91602536c41d88452246242c4d28c2f06c2183c4c483010e81269658080bf0fd2114cac780df0fd23e021b0cd191982112c95b42df85be0d824d0cb0117b635d4ab48d629337049469d93391602259e18d8d7492b335d41848cc092ab10dc327491f8c1e3e823edc4451981049648f8b01024a08ac3ed49378f32249eaa38006923f049448f8d71103a2d745808bd50c1e098c89d8cf2924b4984a6d8c7a923f35dc0928b0116c620745ed85bb123e128c31f491f918620f4a6d8d62919f151c29e8d60913b109427247358c122f62092cb01062e0492251c53d1ac5049639a8d3a822f128c08b81252c451f6e66083051a751cd66b98b010e6a1f6c617487588623aaa3edcb630fb635da439c885174120668ae88c28e6b2c045b18c2f1aee330439a8a6e8fbf095c85647db8c4202043ed8d1902fa46941dc884b106e16ec0ea47db8c0e194c4619127110a254467a4735a2461cd23c1c6071c66194a3a0c88519311cd646086528dfb0c041868c428c9f185478c911b008e115c49380ab229d1876285896c8a23033c28845e38c3636da2c6c5d30bb21e14a3185790dd64c3a2c5c87d08fd0ac61588ffc8aa3114c317890f225514fe1e7823a8a371f6c38487830efa1a1415186cb0ea5131e41e912708ed11e643d88c111fe117c20887af2c5d11de08c842b0c1e534c105926f026e00d440c41cd84964c540e644758fd216021f4c63128cd0d6e73a8ebe867f15e42a8955a85a3220429a960e84eb02dc202411994aa0d6c30b87c1023207f444e82d1134a47ec13a86330a6a16345204275867e09d4519841d023222744d089372c0a03fc4b38e5f0b76285431f851b282d0b461ad82751466046419f889d0c120b44a318a051d660f0c4b383e90b5e16dc52e8a410a9e285a1adc33f04ea28cc20e889d0c1207dc23c847714e61ef452a847504ea28cc44e853f14da0d6c49b833f0f52274420e81190c122694a4c960513e2259c22285bb079e117c202907511021434b07447590ea11ce41d88c111fe37c4a47863c823304644d443eb898e233213ac119135229541f58275023226a47618a5d134a07f419f889d0c1207dc23c847508ee1f042d7864f150a233c9fb8e2d0bde179429143eb94e618741adc33f113a182429e86fc84eb) (q (ReplayFast.packedGroup 6 0x153c53484a71b0606b453e895707ba1dfc52784930982003c248946b09e6404cac987510f4d00ae27c80090b82153c53481530c6200ac07187ef062e413c19dc53d1a69038e3848617087a1f843c0877b0db500ae00485c10a9e18ac253859f14d213e425b94991b0606b41368a7d12ae0f743bf8fff092614f480a91d9005612444499083202500260718ae902a6038c32880e30012153c27c862b02a616acb0f833b0e12185c21e87e10f021dec15184af26a6167c3a98a3302f61e4c2f98d0a8677038c0a980092c3e1884b308a330c7a230c41e867881c7054c07189750d46002427c833b0e12185c21e87e1236a1e043bd863b05462334441894b14aa1e4caab890c929725d48da863b119a220c22191eb08fe2a3a071c4f901c6054c00496890c561c2421e86170fc21e043bd8685054612bc2a786990db638c42d489770f26255a351c00909f218ac0a985ab0d461c2430b843d0fc21e043bd82a3095e1b6c9a947538c121814b4546db854612bc342862b0d322a0c038921a8d47054c004833b01c718c400487ef209e18c429e854312c233844b78c2080772aa4550894b1545002627c8153001200ec35187090c2e10f43f087810ef60a8c34284af0a5a26749fd8a4f01c60f743bf856914664074809850915c51a8e2a786310fde598453e85c3245e1e2c51d8651946618fc461883d14e900ee00484f9293200ea071c52d133a255a01dc6a315a1002607184f90e661d4c3e387090c2e10f43f087810ef60a8c34284af0a5a26749fd8957149e0f743bf96890ada15a480a901d203e3ed480986db0972142401d80090ca126760fe899c8ea7038c2a781530c621fbcb308a7d0b8648bc538878b14751a8e2db8a6081c716ac0fe822f0a9e18ac54c89eb03364d4c25784b10d4618ac2d58a9913d6066c9a984b1095e153c91784f90c621fbc3a986310fde2a6427c949902a649f407186eb0b6e2bc4667907481c718ac2d589eb03364d4c257854f245e1e5c32e877912ea1d6429280e307ee100c16692690af205242db8af11b822b5254cc5ab09f229c43848617087a1f843c0877b054612bc4dc81ad03360f7454c4a718a9e13e431581530c621fbc53e819b245e4d4c25784b114e21d4e72f8791020a1494151850b02da1d4ca78956c94e3153c917878b293229c2568c5b715c12ae629e896095335a0c3bf9016952711fc56e4a83887a1c2439589b322a614b453fc04923cd29f69fd83dd0efe409253acd3519be261c5e048738b8e21ca19dd1b52cc22aac57e8a9b15b22c1c57985350c7a230c466888306752436555844712190dee56c8acf06f62b7a538d27d14e229d453e83bf1b1129f665e837b1a2d29d61828c9a94e32e745d38bb306f7095c1bd490d95122a6c6ee8ad88f5f34ac5a68cdf178216e446e46799a6a2f04a6d8d448927129c315849309d213f608284fc89f318ac2bf854f210229c42e18a65096e129c9198a69032a068472a8e5120b6410424e8893111219e43d790710ef2484c35686170c02141441788cf092213e23d7c7af07b6409233cc4b70cf2123c81a9249121a3cdc0ec8fbe8d47185c351860094e701149514a718a9e18c452e8a650b820e6e9198a6907220e6c812827720211a8e30b85030a0a11bc0b68576893f11bc3f0449d893e476424e806120221a8c7cf902120d929b622291ea94d714742c84a67883a2a62532c467209d298e5318a65097a3682532d03b09a63c9a531d027205a1324792424984920b22530cd2b060a32da52ec3dd0efe51c252acadb15a22a8c4ccc44723d5059621d8029080e059410b44ed9eaa09e4853424388de1462018c333055619e41238ffd04862664018903509da3cda527c3dd0efe406251ac43b2235268e3108dec92cf49942d449578efe0f7480b492380fe075a3bfc9230efd21ce25388729247255c1e783c316691dfe4ab8b3f0792333210ac5470a7a34c20a9c21515d2054c74f8afd087618c4500877f0b76084c544477f87de2b641e184190c0a1dfc8da8aab088e08ea3bfc3ef15b20f0c3b7854f0c361f040fd862d0c02140c282846f09d212bc74385a9159e1e2c22287b726ca47aa260c5bb15050cc6198866524b10ece1d98a7c82a7054c74f84c10ecb268c7eb44c182a6248c10a81f11cbe3b945748a55155507c64f58ae915122c1c57e8af315be14d42604153924610ec30c8e9f0b8228d47eb8169245a1a5410b80cf119e07c4908876502a64f0c20341f19d3e10ec30c8169042e033c467922d0b8242944b3877f105e12b40a9807d1d8207c251ac5c10c3218c43f7821515f610ec82d8ee5223605242dd8a7b14fe3704543494b8eee252a4b3c43b02ce42944b34923924601d421d853093474dbc9164923949e16ac072821515f6153c77289a3147628d43c5892294772ba45838a3b15b1296e5748a55960e25bc56c4a4f8876292c03885309497153c1ab4a35842a05ec51a93e31555214e3c9879110a527d6192879313e90d36001834c946b033c51a4a498ef20db2520ccdf278a351251cc3b50782334a51ac0d709d128ce2a19654945717a405a4a298a4616a2511c53306ad28862d5823a942f1064ad84a15919a220c8f548cf833e233a502c54719d9259e10b8407819e259a172c70922a508562038a17230e3b9431882150c0a2d6c1e785bb1429) (ReplayFast.packedGroup 6 0x38c435284150a924c141a9926706961f5ca8f82c68a9310bc1178451053e1054086918d0c560e6c30b85231452557430e4349845e18c41a487eb0e5647d40868548869310bc228829f03f610541159159280e186c8b3909d06921b6c0a1861d14d623921ccc4a70c56114414f842f0e5647cca5d91f511f60e642fb810d082a0cb48c682e70ed228a230ec62b08a20a7c217839b0c02205408685210cee187447d48158c5647d44b8872f2ba6498c2d4461d9e860b9a196c32d04c21872173d18d29ee16a20a1c62b05ce0e6c3b481430f2e12bc2d0475f8a9e1d7c91947ad834208f2390c16d03e91aee1a982c68d171f0434543958c5616942d08a23072a1aec2fd94e08033006411e468b8c2e47ea24ec54f1a1d0e1620481471195049e1c28005085e287424e868b00d2258409380992bbe46dc1658a550ea2170433c468b800a127450e8385085e18c44c5963b14aa27d224eca1d070a0014318849d0e4201a4253862b085e3b0c04a85c7239a47f4a5e921b058e4d6c40b83d922ae169420087ad0d160da2390ca1d093a01a4002842f0c62049c04c95df236e010416582c714aa10241b6868b8fa61faa24eca1d0e4200141c280390b8258eca358815093a1a2c93a47218c564eec9fd8720949317048214a1d870a129c00288512352046c41491430f5a08f244ac4a71cca22524c7cb5b185a4d1468b4895917e22524b0c62b085e3b0c439874d29790e1600289610fca1b5c3158a1d14920e143908038870b00144b08a1d149210bcb1d8a55070a277a4b0ca1d000a10bc3188a490fd6262c52a963b23fa01c403a8073236e296c2a1853d0c56491401c9573131e363c4b0877719c1296e3188005143a29243f5898b085e58ec7948a5523fa09e4039900294ab114c76193fb07be1192390cda30e4201cc90d4a4f8cba415a50ec005085e046c05091a9007e027400b806b00de4a54a448a1d2b2529361c688e724892926a568ec3014128ee2e19042943747dc20349f5a3fa01c411e49cf8d6e4a221d1c7930745215658b8b6d22a22cf21d0c3a10f221e4c15143a1a48a0e842578854937315543cb49a79ada261c6804571a54615c43f0499d80d601bc9a9497798064f145fc494b986e24369e28c0a91c72e6c4428b8e856f155415b44ad895a01f245fc62b10a214b493285a90f26130244ac62b0a5a499492085a890ab0cb41514851894e4a5201ec1a70079140e315852d0a5649cc281939a856f1e4415b48298c5614ac28295928ebf1d7c2bb4815948a58ec0558815009651aa411c55711960e6a27cd16914fe0b22276c4ed051e13e23e8d4ed236e4d7213fd045202e09fc80147c9a2621f245e986f117c91e9e32c8b5e8f0f14946d4477f853e535404e804329411dae057852a8eab1d4c881873d22151d4e39c874322091b6e0ff88548d4b046c8d48da701351a8e5918811166517f6303860516b109968be93bb26da09949e4948a8bf318847008a6e89f309dc7a344c18dca1cc224ed1fd00e2273a1d9c2cd0d260b1a173c39b0c5648cc173822f08290e6e2fc876b08290e662fe94bb045d02d6014840701690dd630386051975099ea54826705150b9e3b5859f0b4612c48c642858b8e29a20f8c42508462efa0a9d1630fa103b6190814f2b310016076800515d103b6002833b0732413a06dcbc11a8a59f46f840a58b762d32030c7b306ea1eea018c61713c50026279804509f50016002803100120e6472a8e5105c20a7c18b872b00c2129c29683b3214a029433b40618062054c00480050732394439580610e120c5c72a82e103e2170c335905a80c30a7c21a92b10592447c3aa8da7048a269a018c009073222f40a98009062e00141cc8a6505a60a7c25390410afe12dc72a8e5105c2127444a882300c200c4315854f0b8247cc47140319ca20a7c21a8031275a0b9c808827b1faa4192018c72f0afe12dc72a8e5105c2129c820849d112621443cb869d00622932052c24529d23ff41428f3680c310d416482cd223e091406d8f9f014a01840764399801218c4b4e9080800b00142e180050b820c5c0048005073216ac0a98975117a07c49fd91b50c76233444183cd17f6507c4578a66873318c4004969d000a42042e08a64800b00241cc816f1b02001427c854f0736416c7288317086a18ac50d84c108b619ac25388730e4e23a43bc93ad0aee46ac94a466b8b6e2bca260d3fb098113e61cd8009000e416c00284f90f0e1e84838439b800a19ac0044005873206f418b8009066615fc8408a65096e18ac25390410a9e05bc45e93530736360c7df817b093a224c5fd88290c42111c32080052246107443d847915250e6618b80090c6251ec35186a520b627ac36d8e510a9e29a41d987930f220e644fa850b26990ece1f0902507960eca36dc3170d4a416c52689ea8d4b002433586a38a9e18c43f98a6524660e6c534826d20220f8413b90248cf3129c058929709251946b44904e89f318ac2a7859f095e36c415144c18a9e10d40b790a503364fcc91786a51372100412286b914910dee2dd8b5a822f110c60940e38b6e2f2201dc609022d00ae3038609177d00260158ae90c6213e400485c102a600ac260854f14d2038c3f789750c56129c2cf837b0e561d6c3ac86cb0a16296c3c8803a86f71e2c1bd81a1072222fc81244c18b82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18c407f8e5f0fde099c31887ef1a8a2d3469a80a51a162f0431f88c3107a449c6f894d3226236ec06280bb02961dd43b886ef04622492242c4d1090a169400985c78ece2b3a2d2c62d01fe24a472f927d096f2ccc25b8b9c8b3f0be459644f385f22e32268c2ff090912de20e840a893b07dc6858c7319be112414c84272641121624284928697186c3f9938f1d9a1a3c1a5449386622ba2242c62d12522f045a684850b7618fc461883d1a6a122e75d8c72890b089c5a68469178224c466f4469ad360fa221bc41f081716ec1e788f687072c9475d8b0a86e70be4597426782be29f2113d351000905c6098813501f6027a0afc62d02be05c406880cb01ee13a411341718c5a057c0b8897f09d203dc133434b8d121c420b8c43702e2083a004c4a701fe124c79c8008869303fc7088d0d080606940d5847d276a2182198c013062e094a173cc950de2325a142cd6b0ade35b213dcabd14ee32e45584267a256100c5158a2484a71f546574249863a2aec1888c4683b71c7c00d404d84a60134024801a8287004cb034107a40a0dca00cc1fb2b8d004e002801300324d5204ec451053e213c1ab878729a100b614f8248803300140098019005a114414f842f00c602741eb81a1017226841c1850b06921cac8fa409d800a00b400980190c62018c395833123e9006600c8005005a1f9457d801300c618aca4c810713d608bc1a59120805b0014009802d137a00b400980050c6245643f581db013a0d242058330813b00140098451053e47d44b894d10e5e20b42a785c3109d00b6002801308a20a7c318802d2a721fac3e094770dd617fc8a2926713bd00b60028013045604443e0802d00c618ac1a5402d805a018e2ff83611b9900b630b87c10a9e114414f842f082a1a2c0a182e714d6147c8fa4013800a099c0168d8d000a10bc133802d00c618ac9de85c31d86153c13d8285094e48cc439819f00261acc3bc857710a246ac3e8402d8c56001413393bd0b8600b423483d9214a02c44ce808f013a232c01484a712c220a49da4469800a099c016827b0b8655f42a78285094e067c009896110a21d7a230c62b072b45f4352835684f7006400282671d8600b48da957d277a2c1c56c8a9b0cd65a343404267800a00b41ca826704f62624abe8019160e181c1389120872b09ecac8800484f709ec133854f000a00b4217862b016202842e0823d094e48cc4ce921b0e9a1d3c3938723269a52f4279828d10a212143c8918b0aed0e4689386d884f7099c01680b1014217042a780b10cf2124c253874f1029099e00c802d000a55f41338a8915562c1c3c18ad884e316ec544426780320014016957d0c5a199c5448b0715b2563454d41d9885e0c944c99455119606bc42992e0811f010c02084d129d100b6002802d085e023c03185c3290e2994808827104f64192047c02d000a18c42e183910fd6185c4f18395047a09c40d0808f04ce24640ec924309390e462178265089e0e42047c42f08c20f5c1ec808e872b1b5c2338098811f2bd401c808f012a07744118284872306841328da3072a52c42d24271805a171c253862b240609c4142859f03425292138c5f72975093e555877f089a2b3a016c005085e00b42a7824f04ca1db47f6424f8a9e00b4002842f0afe404453284b7094e170411e92332082475c4498889049e0e44234827108a6113ca55439187220f7c1228247213e49d479b828120c9093e25b8ffd1242093c24584ef206920ce6d188e7071a16923b6c2650c56368c473838d0b511ba63748fee805b0014318802d1b4618ac132844f149a136204cd04504f6400a016c0050c621fac2a786170132118441984a7047a1704919839107be518c016870b0eda3a2204cc54f0c5623442e0923304e2267404c4271a95209c435692fa91a31b5c05094a890671b5c40bc0a1007120568f988d08133234404c46d9a6ae1b62403c833139e09a23bfc9a315551a968be966e8d131f14a9444c1894e39942604651a2de3abc164461d8d121b3a260c4a70c56055c42892650981175e582853b15f9049e2a785d6803300140939355003115261498279218513e64db8fe08033001409380a300320f64217846b08a6100cad382130fa10e2e4dc85a4865b233c1424019824e00141968005024e0e2c27c842f08d6114c00c44f9824e19421d1c38f24890e6e22789a0873317044b9438b824e569a196c42f2be1092612f832d00b61052093c127071600144de824887170014093838b049218c41cc8331885e45649d7829f08a20e6c31583310e5623ec2f3940b0b5207842cf4331821a10bc3159159275e0a7c228839b0fd61f044d681db06921f5c300852111f6502c198819514510e668fa89710d6e526c08d42f192e2097c178438384c20e8a1a4c29f085e13e2124c127045600148ac8451053e10bc318838b0692041c3f585490f8226b44d0838307120cac33b88fb0e5e1a742f88248820f1cac1cc810723e915263188005024e0e2c1a484a70456114414f87eb135a153c173c62b102a04348c685a90ed223a417388fa86930014093838b0c5608bc1a58348871717fc40383618dd637221a5d159053e10bc1c5836107060e24922852511f50d26093800522b21144217863106921dfc4c583de869300140938349045e08ac8ac8451053e10bc31887eb08ce) (ReplayFast.packedGroup 6 0x19e35480668d77113c4c941f1883207c208bc447022d0b9621e82e48d33004c37e45cfa2b20a7c2288dcd085e1aea293c41d128910362238d90849307a42064227877a24fa0a1c4350a4d002600482270f8208c40528267028607ec30d843f0d1e571c00995208287050c12444c1887a1c243f0449f8ef61e043354227814a08c400481fd0f82127c30d843f044e22cc2e7449f96b62f4c3bf86091bba32f4678969b06e70be46414363883a1e0a004c13b04620024121cd4b0a8235aa004c0a5046200240a18267094e18ac124861b087e090c009890f22ce1dac9ea4243814a08c413380090286090c3478249985a18843ba8bd2848708c405282490f820d8c0fd854f0b82090cae392330d66148426043638c62153c11e85c10c2e48cc3f98e51117a1a2452b889f14b9050e222844717f9002613383630012050a1b1c231014a127c124c01304922ada133cb5b046304ec29a80a504620bfc65b423186e60d8c0528267082e0dcc302813b0a7a08c400991b50f06106c55f4417888a111c602423186e602941e785bb094e1a6430288150c42506ca2987830c7603940bd8417118a21440ab86ef0462202c3a6878b28721f8240ac37304ce1a64052875f0d1e2dea3afc3cf0c0a377475b8c0b2d362fda34cc13b0a7614d46ad80a5027614ec133869906e618142dd837518691a662228447180119e607d849884cf0dcc09d853d0a6a029431886990ebe1fbc33c80ff04ce002472f91350a6a44fc1e7845f10fa35744548bca8ebf1a641b9813b0a7a14d4052875f102a2bca411c41b0475205607f88b31cbe44d41e786051796377475b8ce72d3631e23afc69906e600243af4801888a2b3a3afc013027614f4b3d40098b761704004875e8d3304ec29d85351ab604ec29e85d7093f03fc72f815724820e621b9c13b0a6a2d540528373093e2db4591841f0c42111c23c91230d32190224fc13b0a760dcc5b580a5164600141e684470c42127a002c41b083210745978b3d000a2c5a24fc6991b210dce09d853d014a18c41b987ef16da2a2407f82671cbe2c5c5a188a90b150dce09d853516aa200409d853d014a2ccc54480ff10a2055c1b987230e4e10f4384849e900304ec3eac53b16d51e1e30387868fa3181c20f823a8f5f106c3c147618c421d823d5c41f083a2f423c3c41f0f0716ec29f477f888a32f23bac41d0c120dec29f47678c121d8620e823a814b34d409d80a50a6a34aa1b1c63106c502960528631169a0d8e3f785c106c51d7e31584a701fe14ac28292651cbe54d423084e9217e024c13c8f628e5f194c21588a711851a3e21f861b03f61a243478243887e4f6429882428d031c9c34046ef8c56259a052c0a51a691276a0d945301ca05ec11840a58276127429a86051a5632bc60f80a50dcb1134a29869982f608f224ecd35027614f4574813b0a6a34ac07f8e5f11661bbc34c8b4d0c5a07f4253885102ae49946e286e50e4e1bdc1ee8caf1782342c0528c73077a3aec41d849d0b823a6a37bc439094a1f72377c13b0d3214d429e8ae91a56170400446999a6a04ec29d8d4286eb514ca0d817b01ca22521aecb171d762cba118c62b094e055c93286df0b5104ee09d86ef06ba08c45998375180912de37895c886eb0dd4310863d119a220c66583cb115d0d8e2dd905a800b18c400280d514021c2434c435d896e10fc3778363088e04ec3188cbd166616ec20586050c7e4d1420d8419118a32946248c9b106e202c1ae44b782761bbc1b18447096d0d8e09d823118090d76192800501aa280400d876f02920d741b1898113191bbe09d8cae817737c46dd80c501761bbc37b88008a33126428c46fb883a44640e0941e82770bfc09d4679802659ea21bc437186d124e1838c34827704ec3028d34827718c409d82d58fde413a09dc13b0926113411889a301ca204433c82d48db3186c21f916727aa02bc3454699911a006a33cd3dd0c7a231441b88c3107a2ba469a867918e63aec5e081fb0c3610fc34482430d1f1c9c3d5868188de1d3435f424383f6186c34487c10a5a24d425782428cf30294b4d8cdf12620f245e080d5003604bc0a489228cd71a1434c42d584624f7431e88c1224604ec24991a51a16113410f817b13460394462880b1a86171c16a85d985fa31ca16acd431a561b142dd86310fe622f466f82d50f5d171e2538e65117d124e1188c1e85ab0f244c28a0082772d342228231164604ec30486050bfa2c3c1f78b39092647aa09dc231169a2c8c2bf813b16da2d341188b230b8e0b5419a8b3c8b8f188431e88cd110629b219ac2f92d362cba16acb4d04622c8c310863d119a220c22286310fe647ac45e8b3c8277111c310863d1182448c10f88cd1106230c893962301d607e43de841f0f9a22bc16a88770ec20cd409d45a581ca0b6c2d244938c4221ec4409123114a087c31f817b0b6e08f45a744859a124e3462d400b8df6002a198c43507c20e4213dc13320923fdc80142318462124c00985c727f617643038493002608c4242833104f621f489395c9157e1be457e427b85f209ea2ecc493090a0cc45834493846203fc72f8493090a332c599927d086d124e2428631092516967d6852d05ae45f485b449381fe397c3f78265092508c61188cae89a3276c9c686f90bb24c42249cfaf05ae42e2118c493090a)) (q (ReplayFast.packedGroup 6 0x181431f88c3224e1d2440884668e9318fc46191270132004c0b186a5960e4e3455f4467986e4e345fb42d98b762c7a16bcccb271a3122052c39117390266233809902c6002416c876b05ae1f7c60284530c5a2914078822909d2024c05242d98012058c04c82d70e9216ac40387f908a618b452280f10452413c2748093026a153c33d86a50e9e0b62403d3fb0ff316ec59147df8c7e230c893860527f64c2439e47499492026216bc74905ae1dae2dd8b328e930b5c31082190e33181431e88c3224e332c599813b110a0d4216bc6050c4218f44609123089a268c10f80e502f60b5c273c5ab2a690b5e30286210c7a2304891844d043e05ec4d180e5208604cc273808d05ae201c80146e58dca2c8a1d0cc371816565c61a40998132413a1c1c707266502667b483a10012058c31f88c3224e1c6404c8383199630149c684530c5a057c5228229034a31245ce876b01ed0e0e31f88c3224e25dc31686670c7e230c893860511c60e0c2178a54813300240b183a10e320264772863f1186449c3028e0f0e7b1cf461b40998012058c23383a10e321d2452293bb05b21d3c04c476b848a51323a4c63f1186449c41e8b7b186e19e46dd8df1289a143c8b7902884db09b439ec88518151c6630282190e3204ec59947198c0a1b2e22685a5934609ee2d2871904f519fe5b693451a3d0e8e5d99345162d09ee072827a87433da400493fb02c6181431f88c3224e19fc1d093091296113c749844d123a268c0bd862b07450e86004816307424c2431f88c3224e4fec486826c874319fc31f88c3224e0024227846702c61814226891d134605ec39c88550d4618ac1d183a10e0e1b2c5f388dd1a011b2e893883d278a2e9c1e88df1289a45bca2c43a387461b2a39cc44f07a60c94a6787f900da02c2351d127107a1a8c5f3938d17191a8e75d893118b119fe31f88c3224e00240b1930919964f1464d45f98c7e230c5998b9d0a3223742168c9a870718fc461883d1d760e0c46e8c388a33449c6658b9d271a4f14624839119350e8e6d183a288cf119c827449da24e2dec61b89c31869119e0b1811084f70b5c13d42d9a0920b64801426d9642302446e8b78849f06b401e867e82c709b47b4800902c609b412785350fca119cac087e50c0a2f2c5aa8c2b268a18846898eb31312339a127c16300121f94233824f0012058c31f88c3107a1f9421986052b02185cabe87dd0cf211344d180e5093d093e00481630fca093c233c61b1d9a39ec8a1424f8012058c3f286052b0212720b1c26d1ed2058c009824f160a1dac664424f84da058c233863f0026002428c824f0a071dd406f8f76849f231c40680130c0a1e8c2818af3157e093c37a82da8a3317e456741d98f820064282861703f61a2425784b108de14620b1c26d00121f0430283930c7e230c30b88a102c6450c00c916709fe02dc28b86eb0d7e15b4821416384da0e4c31f88c3107a002470787c10c0a07643518be516d630d446e8ebb268a33fc64a8d1d28c61e1466a83d3089e058a0ecc7c10c0a2ccc09d8833173a113c46e8c9b28c61e1466a83d302c71bac385816302ee17fc0ec46e596f6237460546df97663aec63246a384da185c1c98e310d161a2435190490a42538c7cb86cb85ae400a351c7390e7a0b64823904511d6400a16dc6c505b61d221c9c5350a76356a1a8d309193509b6004843304da1f941a885ab0c2e153c8bb92330dfe1b7c1c983758d961d6a1a8c6050d4614f41a8837515561b945674375801209b41a8868f0fca18141ba8b33180a04ec5ce862113123acc64d43758c0a55f43f2843306ea2dec5918679107e20dc45e823d181605ec3a9c3c91bed0d4613680090f46383c00980df06a2383c3d187e500261dd42e08f8e8d4709b400487e5209d19e65fb8ebb16f50d462d583508a071814408867884db09b428185738a7a175a281c26d0026181400485030b5609c41a885bb0d450d462a79233047a185c21987c103fa114c0d281ad0d161a2428282a909d2105424882312bb20d442b9450384da004c2818acf199217e618a8c488a0709b428180130c0a19e42fc8b0505fa2afa33cc76b1555140e31f88c3107a09b4009860500121e8c3ef876b18924f7c5ce449d8ea62cca1bac4a7089a1274a0d80e5252909b60048e0f0c0a09b429d8c3519922dac2dd837484db129c004860504da186c776914322ce032c40a85ab0cf2140a40ace0f105233241878c4884db0024707826d094e18ac3028833105a16ac281935301ca05ec7bc8814906733246028c49173a18841ad482d8c0a20a61ba881597ee0bf461a426d8012383c25386050a9e08f42e0923302f6140c13680e501f63de44458b23180a1a2c2dd852121650dd622683748fbf2a6c55f827118fd1dd66d78a9b018e2afa3b5c2fb061232523a9c13b173a262446e8c9a8463185c529413b994a4d1460240a5a7761e72004c13b014a08c43bf800916b61c8e6b68c2d0c421e1a02cc1c100b1099e310823a8277099c05283cf0e460024118813b1ef603fc72f86310fde345c65e948507c21f7a391c0090c621fbc11885c106f6416a340c7230d0115c60278570816b232c05a46fd88962522341c43912f9070e30481c2820f1a0c08346ef9066521a354c7450ea50d7e21d8a1a81db108c076434d86be0d322a8ce0f0aa1) (q (ReplayFast.packedGroup 6 0x34745d989c31a3d1d7e004801f0c6251ec28187f31ca20b8408842d99d7e0b6431d46e998262dec60f84430ebd140e28180088917122c5e0450382021cac0998131115e4f6415341af90aa2f044f78ba682af1f0422a829f087a0b9444880d3019a03e401486db007904461f1902500fb0f14911401f8012007c0ab807d022221d42288e9307de0f7a088c00908a245ec31888952612044421895e50406229c12f81af01f20bac20483a71282140c29d86e880fb002400f84511d260ea403e8875213a459c0a480cb11661c7c07c85bb0c42181431d88c5106e075c03f8132916711441ef8e9290eb18c4004801f02ae21d244ac4510b0745ec9a887ea80fb002400f86050c42114474983a90a9e1864453914304be06bc07c8149109e12c42d5807d0c7601fc8d041578012114400f8e9302021cac94d815702660bbc2c1914289430a7c44a84a0915f04040ab48a788622bbc8fb847c913f4e344428c58912b03542e7481588622bbc8fb847d04be03e4a6c448182021cac9db41a79182230c891883d234a1b7a00fc4810012205400f81a7111330d429d93770d77230c41e86788cff24b475d41a788a210bc14f8c370f8216ec61a853b112a1b9200fc8150902007c0d38b8d0ae30c3c5f241a78c0a00240d385bb0745069e4468be6803f188440a84810012181433f801f0b764d1431d88c3107a1b7a00fc6210c0a15c43e084330b7618ec46188c5107a202c75d8855192a0c941e9801f0d760804b3680c9035e482200fc43307a60c942dd845107a21b1cb0587bb0f161dbc8cb892b2852550412f81a7003d15c631086050b7618ec461883d0ae119fe310800908a21814217829f111219fc3e085bb0c76214c44ad53911275124a3b86eb0e1617fc8a293ad090e03e44a9467f8012222430285bb0cfd22264a88889111b040444848898c423acc680487790ee30aa43cc6050c763da443bc1010e56055a439cebb10aa325c3f2898888e710ac302847290ab3e8475d8c5890a723044619123107a4694428cfa119a520ceac687a918b210ac3d485bb0c0a194c9a288c3107a449c104913102921dbc66a8c64905b0e8c4a88ba6905302dc2e744818f8e002431888150fd64d54994842d0f8e1c4c83486f10df21204ac68b88902b0024403c76d08a2040439587dfa8021e8e0988133007e03823b6c4510ed70a7c9e847498a2e13fc345473989fe0062319c605114a21e49ce461d8dea2f8a301c6f91afd17765c682fb1535171e6f885719d76325a281cbe50f4630d219bc4290df21ef475d80c710762104a66887110ba0cda250c43101aa19d4afd84a089cf14d429e8ab488ef0ee428a4375a2f6113caf940998d0a0dd2004c099197a02640048afd00260bec64143878c122f4a056c63f118620f49ef8bd28013026465e80091c1e140c04c847716b630b430386090ba6180c315800917a635b40fd8431213a459c9a883ef03b21f0434491f7029202b4678837b08fa0f24a068d17089e06bc20a823d248a0e1c6a585710f2618744a644778012383c04c8c2d01322d6c2dd80990a0635ac31093452c32247407284770132345c004809902f6140c2e38d4b1ada1b142738bd326a20bf464144e78c762314405817b1d6633c4495878b07a2582a23bc6210c76230c48e961901d603a4893856f107a044c04c84e7141a317423b95e71759139e04c84e70011140e0048e0f013209a6281860704d1140e1bd8c2d0c422d6c4c7863b089e230c2738163131245ec6788eb317a5139e89393c5261233c2134c1630c1235b41bd8e7f17a5058e3f28d6c8133140c04c853d159e140c13482ab013214f40b18605001218ac58386a51ef61ea447f89091536448c45284e70cce2aaa281c269013214ec0b180090a0617746638b31271a383c4848c01114a194a2eec16304d20aac2818713013214ec0048d7f271a242445288ff22461be4707853b0a6a18142ee84e705b2170482945dd984e194c5a9450382c6002439c800904d2026429a81631c1e0aac30285030c6630dc6ae8b6d0862113425385bb0cfe506c227930901ca45ec74995e524ca3ce43b691ba8a07383c14c86050f7a1ea4214938d11fe242489188a50a06139c3fc8b7b0c7617743a48c132a0a0c84503474988620aac9848c0b2bca170457c44e78c421134110821f0c7603940bd84e68a0730ac3298b5484d3026429e850304d2058c00487399c1e332c6028b330c0a1dac329813b1186449c9e283508e5f4f5cb0c426984d2026429d8163001235fc707853b0e5e579c64a472f8a762dac61a872f17c909a604c8163001214d430282691c1e18cc6ae8c9716da30dc77685bb089a506c07288508c672db45f38c370b76188433f891d1d6605ec6808739131109a63028269165e16ec7078bf7268a194c63288c32612449c9e28c5884d3383caf382690c6616ec3fc8f69162e113411e88a902f65302134c53504d22c8c6158b7b2b1a129c4548c0b106a23c42a785c1047a48cc0bd878b2612304c1de81d50f7201fc36084fa84d314d43028621089a2474a0d863b02f60394461912711524f145e583a3174e055c658898901621c9c036826889a31814268450380262afa04cc5030132004c0b1876b1c5e0b5a281c0990026002431587490cce140a3a4c0990c0a1d2413888110ff11d2604c801302c6) (ReplayFast.packedGroup 6 0x30b2133c443088e303a0e4c157015a00243188667069600243338157038742748b380cb039106d605680051a69055e0da8157000a070c54a801306222e120e1c005036a002402c822b185906d60568157002600140048ae318d22edc30493df107a230c11581b5182d016620e86090c42111c0e1863b04760164a2941798db605e20abc2670012055c00280ad06f634d46b5831319050dee22c80fd2a0e06ac72f829f29a1099e05680051a6a2f4c616837b088e0f3c304876082af0024011800502ae2f4c616837b1a2e18249a241578cce002400280ad02ae34d45e98c2d06f6320c223841b079e18241334667815a001427041b58c4206d2270cd35185a111c39140ad800a02b45ad43b981020ee40ea40ad801208ac27080ad000a35ac33384e10026001418a8c828ccf001457e44e18c620024056800509c222541348d6a89c300146168005070e00242dd8621131e2f4c759895119e109a61878c8282c705243c28cd4815b02b4004816300461bda0b1c00504d102b63af816309c223f4009800519062bf41bd8387015913860b180090b0200145ad800902c61d7c994842d0026001457e87490c42320c9f48bd282c71384316875f002600146418afd02c60dec303863f118620f49ef866717a513863af8013000a320c57e8163185a0dec3038621131e18fc9f488c317a6449c9e291dd09c233c23afc0090e564f6445388068e932dd44988c068def489c7bd46758dee1d343d8461d84560022002c009045600121a2c3c908420d1200fc3b51d6d0016002801f16451556318959e83a3023409941c98932072407c8ecd0d7e1d343af400583a2001400f8b4d06322daa0e8c005003e07440098b6b15120c5459741d18c4218145b5853b1d7e230c41e88a103a22cbc4ed8ebb0dea2db458b85ff22ce02dc3a441d180120a7c217862116d63afc4619127107a14ec22886050c62225458b89c316da22345a1844b0be6268c0bd80e523ea07442aa86750ec61da430e89ac8ceb18ac2d484b10a3a222c34541d192e247d435b829f085e11440e885f1016e27dc59e94772a71001600f8675000a004c5a68a8906222cba002c0090cea188400f87af169a21e4002878711991ebe33a8621003e00245a6887916da233420f878791060f34a0f46758cea007c0049545002618845448b6d165e1bee29e89da8ceb002400f95450c4221e45b688c3224e4e34597842f0942457458b41af8fa6412a00fc675035e007c009831b061a325233ac01f035e004c5828271861e2afa0d7c01f0cea007c00981af2c4200240d788c3224e007caa2801308cd06be00f81af03f6004c36c82708d4711548ea4271803e09c40d780130c0a3b9446688831186449c3d78a4084e3231440581af003e002421886fb0a7a1a8c30d87e50fba55643b783a904e21cac3dd86c10eb51bee00495450df606bc46091230c42469400f80130f0e204e68f89db18c91e1e30c85bb0c0a231441b88c3224e4c248a18889029226aa37dc01f0d46551400446a584c20f7a351c8c3224e004c35241af803e06bc33ac6750c4246d429e87868ceb181431d863d0a7a09c20d7c01f0026230c41e8679119a220c461883d1182448c00f8013035e190437d843795360d361888b8c835f007c0d788c3107a004c24541af803e0024aa281af1186449c009853d0d4906be00f80092a8a18844618013034e4c24351401f80120d3400f81af11661e1a0d7c8af10ed007e40988cd1106007c33a834d035e045c0198c0b086e22ce29d8c34886f0fbc08b84369027007c33a834d035e00244668883022e00cc60581010c561cac9c5929b27b21414409401f803e0d3460f48778c7e16e443b46758cea0d34459853b0f0d22ce0048c350f0e22be29a88768f0f1fe431f468f88aa07ec21d829f01aa454c1d989a10a1613aca2e46759186449c1a681af003e002431886750d1e0d2a33ac46708aa07ec21d829f01aa19d48a98875058603cc07c832b1d3e00a238fc17302c2140e07980f900510d363028621036a140c1a6871f0c42230489191a50632347238fc34d1182007c3109123234a342a0e7c6210c0a073a1a6c8af0c62002400f81af0a060d341a58621088e2304891822101ca21d43028786869b140c0d7801f069a0024318834b83f60404448834a869b06bc00f8009115e230c893834c894b000c01641db8f8207ec21f8455064a1054152924b0c36098412f87b1094a076c38f870512f51ebe22380330c421ebc62c47878f061e1c44fc41b192d222644f8d0090eb11540fd843b053e03546e589a1090b0ecc4a941cf9182230c0e79123224e1c048d280d509091d7e22a82ef2802097c24c434d88aa07ec6a28a41271a31cc14f8e73069a19d23a5c0d505c9073e46088c32246449c8d28d09110a33320e4c4990f021dec07c825f09d60bba0e1c41d039e070ca0f883b039229420e7d119083a070c0e7941e85b320f45e08d451f42457421a8cde835f0b6428181af111118762f6874a893b2dfc1898ba4835f0b6400f86310a0618143f988af1186233441e8883035e22f4461883d0e2641a41738ebb0c390b6600f85030ebe21d431887f314ba0b6445e849c85b321f446182d927ba304c23f8b7a85b3181416c48758c4218c43f98a5d115e22f443a48af8c4218140da48759182230c8919127234a)))) (q (q (ReplayFast.packedGroup 6 0x9b618d8be484cf261c18d8cfe834f069c22988db0c0a073c34c85b10a7a187c31c88c5106e230c41e88c110ce099c1368bb303060ee2136cde729b60f941f388431a3d099e0e786990c0a16c429e861f0c72230c41e826707a6254418085f884cf099c5f38947174d099ea6d89a6834f073c34c842f2afa181429e861f0012069c2d8861f0c72231441b88c3224e113c984846504da0ea40bf91ce839f18140048a9b16022bac461883d1d762afc54d800916022bac462880b106e230443385b1039e2b7c0c1878f077a0dfc0ea82812c15073e0048b0115362bac461883d1f422b640e78b0512a20c0c56741cf95362bac461883d1f422b6446088672afa10bc54d8b0722ba0e4456783a907a6073c56f41d38b6204ee3f28e7e804b075c0ea814902f60092042c2931e7d000e0018267010a350c09d822b195e579c2ec413b8012000c133808527f234ec2d886051a8614ec31b88c12246055c60f93451f46342c0728875061e31ca042ce0f08621814004863104b6074c16c853b010a16c431b88c1118622b44509127027622548f083a906f6304c5fb846703061bd48b380b70a2e1e3c2ef437b8c0a16c431b88c5106e0b5c9a28149213a204a09dc60503a60b6429d80850b6204ec0da95e705fa2fda042cc2f010a346216ccd1d1aea30d42d8934483a7096c21886050c620dec16c853b097616c431b88c5106e074c99491e107521fac84e814909c20b5e2d8958883a7096c29d8605097616c431b88c5106e230c89382d7213a05240e984e1861e2fda0e9c5b102fe0f440e942d78c0a0b5c23344bb861e322a16cc25b086218c46ba8c350b620b640bf932923c218ec1d488c52a261faa1d1c0fd03450dee227858285b330d40da8cc884cf000c13382d90c3e16c47078bc11a862bac29d88c3148e449c66f89c307d2351216cc26700120fba133c0030c0a002412d82670b6218ec16c88c111862f0460f81571a86448c41e91271f464d144e1848b01ca342c4488d4485b3096c16c81a7834e0d465188c12834f18142d8863b118620f46c381b50746069c42983e5027620a410542d984b616c416c8c350a764c2437242d98c0a16c431d88c3224e20f446091231b0e06d47d183e501ca0b64937835117ce2e74448830f17190d46302835b1f420dec1a88891261231621bdcd0112a2332a16ccbe51f424c2467f426784b618146ba8d3b17b630bc75f88c11186448c41e91a51f4234649848cf483b7017c09941d181fa549467e41cf83061e3c28a413d9d3e085c0b0813d0932232c9bc413d81f60234097400384ce08ac30280090006099c09e93f90b7618ec46191271182448c0fd8d3b039e307c6398d87268a3e8c9c684411a1603946a2861b087e074419281db24960bbc394867483a3181431d88c3224e31cc9c68d4502fe231441b8cdf079254420e7c68f0e96073c60f413d83a203f425d8cfd0bca450c415813d08fa01ae035813283a3114474983a911b610c4250860504b607442d8863b11862314893883708ce05fcaf481d283a3096c22888db09420744461912719164e346bb426780061814004826727f216ec31d88c3118a449c41b82d91a76579c639938d1a8a42741a581490f4a342a1a5d167019642744b5849885b31814004815704cf000c0048e0f0c0a096c13385b10c76230c89395e705b21e641a5813a85b31814227930911b61cf416bc1b505ad099e12d95e703a223044619123224e322c61791a5271a34643308d7683a3181431d87bf114e060607d81d08007000c00481811782383c3028bdb16f616c4aa2882d128e2f9a0c0c0030c0a00240c081fd08b203f413393f90b7618ec461883d1f42122c66f829f230246c421a93ad09d5099e707818180061814004825b030216ec31d88c3107a3e842458cdf2d360b620c0c00904b6099c5759545118620f475d91270c0a1db42338855192e06040d342678012551412d86050eda16ec31d88c3107a3aec5f888331911055e60f8caf036a34ea056c4011d2d000e3028009000602b40ab9581178102b60018605001202b4ac093f90b7618ec461883d1f42122cb4d8cde815b181412d80ad0b7618ec461883d0276099c0da86e92afa19e2056c25b0c0a16ec31d88c3107a3aec056837b195e06d460f437b8f8e1814abe8872815b34ecabe8c8a800700240018799015a2f6c1b78bb2815b002400187990c0a0dec05691c1118620f41b786de86f718141bd83ef2382230c8938e0f1a8a0cc452043ef9c1e34ea1bdc7990c0a16ec09d8267069706d41b78c1284cf34649a28c2e8007002400182670c0a02b48e088c3107a122c9848854815b35dc3d48c8a80070024056800304cf2f6c5e08be7128e07269848ba68007115c0fe86051c1e34ec6a291c1128e230c66f944d064a10d4001824513061052056c605001202b40abcbdb173a06d45bd40ad8012096c3028157186e1fe460f8eb30c7610bc60580ad1185055e004825b0c0a055c2dd863b118622a46bb8ccb036b11346c341578012096c302863d1182448c2dd81571a7657f465741578c0a096c31e88c3107a3e842178719089a361c67a8d77015b0f4c1c84009800a2d6c30e80ad0012004c0ab81fb000a1b6427040098012008c0da8157000a07241e7866726a2099c20d841907de313a133c26708be21ec8918d171ce2) (ReplayFast.packedGroup 6 0x16c41da863b047623041f38867108500960198a39004900ce220844324fa045c56f829f03a1009630280250c3e16c411d841f083234049a88ad8804b579c580401f8012000c007801f0c0a009430f85b10c7623044619123224e4264019805586162afa019c033074600cc5fb84670626070c61a4033ac022fa2012c01f1602322c012960110350096012841b0c0a1e0a013c41b0c0a1f6c3c1401f9dca007c302861f0b6218ec46091232132230c893802700662aac56c841900aa2c1c06d80fd86322c1206dc70902110156acb87cf01b62c12019c68f26a221d407e83a0804f007c302861f0b6218ec46688832bce2b644008032803f2c0406a8025004e007c3808cf4804f1f6c40d80fd10e90096b00825a803f10641e08605047616e40128d50801f000c18b80030c0a0024013800f003e2f6c5d98b8d0c3e16c41da84431045007e20e801f15d6230c466883d1106520c36f401f934a346400f8c8a801f00240018027001e0c2c5c6400f8006002401380550c0a187c2d8863b1182448c84c88c3107a19e420e88551d7644641058325157e052405b813d0f8210e43c2946306da4a449d886e32602003c09780fd055104f6001841d0c0a187c2d8863b118620f410580b72232052475d845d10aa230489190990cf2449c3188c97115212dcb1787cf192a1dbc09e8c490fde340c76b832523120db209ec61f028501561858c8a804f18140138055027a187c2d8863b118223348918867110642640ab81d315362dec5ce8bb3053e116407e83b50886060c175956b04aa4e8a0e9c63b118620f421a841d041602dc0e983630882110c93e811715be0a7c07e81fd28c64eb424241d3883a18ec46184350a7e110c93e915d1a3d055e30f85b10c762304433844502860f9c20e88431765050e2228782827b181402a8bdb134a346420e83b52ad621f4440883d1142229488c8149028604f46bb4143ad3635d429d8ebf0c7e16ac2c6413d876a1074ab5887d1152102a02aca3900aa187c2d8863b118620f409e844310a22eca09ec63b119a220c019823b083a2e9a02ac9a50279009e013814300aa1174234414b9b9a0b8202ac6050c3e16c431d88c12246426417f88c3224e0c9402a8b7b173a2f9c4ea841f0f9e1bac74c4055883a181430f85b10c76230c41e820b016e2304891909905fe0c9421a815700aa02ee21a829f1396275202ac4350c0a187c2d8863b11862304891909905fe233444183cb02ae107441e820b016e373422f83f1088244640a5814903ee23144059127199627b428c962f0f9e51343b88507048a0d4c54282a10a9a06a41c2805501761e34361960a82af30dc8ae8c0482870c945808bdb00b230bc17f8cc113aa03f44f44027828618140ab861f0b6218ec461883d03a60b54460912321320b5c01382270a7609c216bcb7b1f42302a113c1430c0a187c2d8863b118620f40e988c12246426437283192932089a16acad91cee2a6a138c72b044f33fc73b8be483a7326c73b8b9c82af18145808cf517b604f46608fa1103603f44228891121635dcacb94991ae9050e3028445027a187c2d8863b119a220c0198363174d04f667a8ddd17b504863e082e1028617b4a3c40db8dd60422012c61901aa10ec09e400380060094004810327f2048406d83e9004a337c0018ae90c0a002408185b127f214f431c88c3107a29d409080db1a86231440588370c621fcc1e48ecd02ae1dbc1138d0b010a0c5463940db9a8618142d88ae90a7a18e44619127107a351406d95971dca337a090c003004a2ba4090830d18e5055e16b8c1e8243074c0048003004a040c574969b0e1218142d893f90a7a18e4462880b118620f4460912314ea1afc3b782271a160484042815683a7000c01281d315d1048621d9153019e3a6414f82c908aa04240168c1f02420baa133c4d11879074e29e863105a9073e5598ebb1521069e08489a10e0e142c275949e82130a7c22b843b03f6454c1648e99019e00b420a82eb021225b2042c43b1041009600180251dca069a012c009034e04fc0428025034e002409f808503a6099a042c085160a073c1384085839e069c3028ee515b20f2455f8009027e16c430f863b128e2314583880b0fca459c76681b9244a1dbc3dd824101090afe3e0861b280e280c84e41cf8012069c15f81ce85af543c16b42bf827e0afc012c6050b62187c012863a84cf18141334025918a20dc040831b07a20754012817f18690afe3028ee50bc6099e2d8861f0c76230c89388c5106e02041e8802503aa05fc39e41cf8c0a00240d3813f0c3e16c431d8267160a073c58383d1057d0b665188ade857f23148b380d70f82202c2d881fb0d8e582c3dd878f0ede2b7c35f844f057e0c0c4d68acf065619dc17842678bc62c1c0e7c9471dca2b620d3c009039e069c16c826706f614f433f8c8b192a2bacab488c11186325c433883d0f0a379c80283e507ce05244218cd50dbd099e29e826706f72f9418a8b8c85b31dd429e837b05b224b4a6f85c686f714f413382d9861a2e32133c605125a21520d3c1a70c0a073c34c85b10a7a187c31c88c5106e099c04083d103aa060c18d8d1c84cf069c30281cf0d3216c429e861f0c722314405883704ce0204a8583d10292075466a817b0ede571449542678c0a1a642d8853d0c3e18e4461883d04ce)) (q (ReplayFast.packedGroup 6 0x185c12a402d805a03cc09695811a7d04b60798e0f06cd03ce01681d101e655f469f40f381e603141b38d7b025a4ebc13a412d83a230cc09680d3019a35ec68d843d19f6185c23787e11a360e8c46785c30a9e18ac1ab919f095e1de2237c1d119f6185c06980cd1af657e43e983a3119e170c2a7951f109e05b21d1c3b10642551c6b98d9326e6219c07288ef082a1a7c6ab412d83a235ec1d1812d22d257da1d1c5cf04eb0f642378cc4825b346c09681d11b9a57e43eb87d314be170c2a791490d1504b667d83b1064235ecaa38d731b264dcc43380e5025a23bc20a8d5681e70744062802d087a3e4469f402d83a200b41ba80c4805b00b4608845d03a20d9c0798d691a3618341dc83b704ea0b92079c3a303a100b622e83670772074421e87c113662244172812108aa55d40798129005a00e2298d35103a1149e3f28d8c83c3095c1dd8d0d290a42ac0f090bc8a0354f40f5432b8e5619b20e8cc910a0207443f2843326520caa28cc09701224a8a195c2f719890576195815d251907460e88d3e8a0f03fc1124501abea35ea270c69f0dad12ee9129095025512de219946f08c907d604b81f4890b0f4c192952b0da24234356893a88d30ebc234446f92b2346a234c3c919a110562d9874088171e644938d1a880f098493f43f18efa15820d8c3cf03610e9e93883a6809b10fc30d939700990f963068ddc86eb0644048837487730bfc66243a3a6a22f821d0c1490ede185c43541d1861632420cbc29f03a102d606a80f712fe065c05a439b81f600a21c3c19d03d50dfe0668487119e022c0f9437b82021a7a0c8ce111a1a100c0c881970d56121c9bc43759a1a03fc0c8819704d10d9e1a98d3e83eb17340fa41d1851211640e84363811600a21a9c3191af505ae07d95ca82b7056c0b58028869f05eca53434b8c2e108c21e90b50416052405b85770fa6454a198c5db043d0a86150937886470dac3e991da853b140438d86ed053a1b7216bc3b70df908d60058154846708cc11a887085ab184c3f3864a859b091401442a9890e49dc09a4285850a167c5a44285860e0bf459341a3878e4e4a062c1a316ce27840624139928614ba062cb6703460a140628b4d16b65264591813926c62db430584471512257c59e83cd1b12074e7728b1682730a7c9b1936127a20fdc22a8b6d162e2d0c8ae858a818b2d6c5a680c503a62cca062cb6703460a149b18b6d26c22c5c5998445055211148ad8b3d079a10d48ad81f7083e1ef4209852713fa117c3758771018a21f4166883d06620a5c339837102710aa605b83cd13f904e642f81390646200c0aa4285969a0c2c5974281853e10cc0b1839b04c2097c20385f122d1068e0d18b6684e30c941b641a396d6068c5ad4269890e04ba0d1cd4f0345095621e87e128c6555211dc73f20bd089e1a7955483a72d341828a8883531b5c82241a396aa1b5c29b95b882c70a7c22a8a1082af0c3c597413b826e0462084c3af01b7055c7d040bb8f1e23ca042c003010a02ec6b583191a6902ee00480030176345c5188d628177113c0048003010a036c0848c2d01760afc5e940bb8006002404280db021230b40fe84330f82113c6b1860915d6230c41e8fa1017633c2084cd6302122f4c6b5813b06362bf209dd35104d104263048aeb1b0e230c1f2883d1f4208240b18cf081b7113c00480031ac602146b686070212230c41e9127050a320c21780db185a23245e987c929a63e843b7814919aa33c206dc42f0c0e042446191271182448c2d8817f1c3e06d49f183e5197a03943e786eb22ba3a641788bd281770f4c192929128c61e14371836705864642042c0030176068c3038d6d0012358c2d885d50ba604ec0d48d35010a345c0c1878f0b1e22d4441886f01b5021600180bb0346181c6b6813b035234d40a18afd010a0c44641413b800602ec0d186071ada00246b185b10baa30b40bf81c30276345a0e1c44b0f1e1ff209dcd63004e33c432f813b1a69068e00480031ac6068c05d81091182233489188671106070c69a9099185a036c68b834b062e2bf20e1c1a30fca22f40d180bb0fca0dd20d4c7e52841068e05d80030012358c6b689471dca33c205dc003070e000c5e980090006068c05d8d630212230c41e8fa119e25a6c0d3c30b190502ee5e987ab00b2358c30f81091186233441e912711065a447d08d6d185a33c4ae494831a2e0c9405b87830efe0ad405d8c828347000c1c380030346069c0d481a71a6a2f4c08488c5101620dc4619127107a230443385b11ada534c89881490ede335468b81830f1e0ef40ea837f05021ee20d4d4df1a69069e08488c3107a2f4c7d08cf0834700240018d6282eb0f046fb4157829e4d3a0a1c96b034603c4298886109320fe4068847d03524a3204cc433013104f61208f708133185c9df87dd0e0a1bfc3bd809908dd045e22b843b03fa0a7c0d341098c3e33ba06dc443146e505a019c08129fd009e19281750d061c02012cc7109ca31ba00fc3c915a5003e15286a28007000c18b800f0006002400f80251dca009c0198a390c0a036c30f85b1047608ac08b40db934a346422f887b224639c445b4027806628e4302927d004e187c2d8823a8067106c20c8c58804f49f468c8c8b19ea3304190841b004e285c14c9614804b1814012803308ba36940818adf0c3e) (q (ReplayFast.packedGroup 6 0x6f4a0d94530c76230c41e8bc108561996238813a8a3702c428d46619d061a6232fc53d102110461c882ff082118e60e58c2c855f1d9c1d482ae8c3b390c00444118396305c0048391082218742e18631098e1fbc60a85b70a6a440230ec0132c2e2a922fcc16f0b8636022f2c6070c122de22efc6070e6915860488028895b1824226862128a6506c31d805d01d2230c89384ac89eb06f404244c78a9e18ac253809709ea1244196850501ea14aa256c8b9098d124e2498c1e882300c400440dd81ba0c1c17c8bf481bb306c17e8bec803303740578018876f16dc8e14391814a326a1bfc8cf06fe0a821b4c44b0c42181c31d94532836230c0c4883d098e029c6f842af886a0e442084119a2ae10041ec842d2a6502962b0811907b210b42f286070396301431080a502de0abc7c89157080211041b283690b8e09143b790a50b860dfc0f7923f02f61bac423821e855f0f640b7842d25da455c2e384010b86099ea9e912e814b15842f2811904ce4ef434c86072382230c1ec842d0149099e0e585610bca046460286210c0e4ef41338aad16fa10ac620853d27ce379a133cc0507b210b413387a9055e16ac563816f07b253d43b79431285d0abe214862103f2181c3de863b27da230c41e91271d2e082c3e7831f064a0abc560844b10bd099e9de8c050c422a3437d8b96830b16bc0924119839615842f28c050c420614223841f08f2448c320822102f6039413385ab0b5e16dc721816f0bbe0edc08c85f9137e025c25683a90f122e622fcc5b7083e181c2b081bd172a276464f85e98276452ca0b44ad96a205bc4df80970dde12b21dbc16f07aa26fc65b41198ac2188420f844708f2448c3208221023217a43d48c3f1876025c1db87888bd32e445be83b72c11177e34c960c84cf179420f8621088e11e489186410442181c0fc87bd0ac206f431d88c3107a11c409d8e43173906160e585610bca301431081850b5616bc2db85df194e05bc8528ca904ce2e4c3d48473187a448c34c80970bd20f540d089be8bd33274a43844b043e08840bd80e5095b12b41344267933e1c045618699016e14f4133418593ae072c2b085e5180a188430381bd0c76230c41e91271c862e4c21591310ede061421a92d3193a112ca29813b2835061661e87a9195104ee02e813b041104660de805d083e2e5c65089dd282e061443e883d023117962b08ccb006251a42e34235806a08d22efc5af1955176e1e687668b0706340e144f9831a17ca0e5c1cb0b0613e46578ec30aa353e42e344f9839615820e9c6652ac9072e0e58e0f09f1072e2a880130396074c34c94f906df1e641b78cd28aa315440e98ad88aa313e40e981cb1d86176c2a885e50866114c23585df0b25179609285df974e17942fc45518c6223f42a887ea8bb713e40e985e90bbe1f9406f85db174d177e2f481cb09f23b0c0e981250bbe17e429e8cf08bf3187c9f48c588bd313e49de81ca8bcb14f450245df85f62dfa2edcf81017e02f462744f983a6160c66f41cb83a615320e2c4f9039607147d843bb92324254a5442539e3a3d5c0e08f1483c31e3c1dd85152a621ee20e9c58303a6094c707859f2c0a1e6469d85af1a16581469d878f03c1174e2d78d2284a7074c2c194f304a50f9e3c78ade84a72ba412985d30d3218248e088c1118620f41f3859f1a150f9e3c78867040627fc1f3967d0415174ea798e431781074e2e981d28bb302145a641d3810a074a2e9c5d30b0602147078b4c8ba7160c04280090c122a245ad8b4d16c614f430f863d118620f4a6d858d29be0214544830916d5160e17f85831935173e2db8766816b265c77689f102b217a405a45838b060bfc2b0859f2c0a171e3cc8007194a1e3c66045b9a8a2230a2d9cebb165516c66b1878f1a2d167e22b832507aa38322c7c2f9060e324a2c6c08516d9162e0428b5a8b070c5c17f8ace8aef4f9ca324561810a2cca2a6c085167914fe1838b048a6314f45e94507810a2a221c8c391118511be20f889e88d3170c39043a386421124ae0908e870f4f4c0b4838685731be406382b92719078e04881e313350d4e3f595f886870634a938f4083a3004400681ba82f3411c82e84cd205d0236049808d005104461508028805b00b40e8843d0f8204440bc829f2a7211444494179805a22f408887e502f10cc63e0889105c203e444542c786a60b1a088c111117a00b2163ccad060634f2088c7f3005a5a6c0e840db8f3e001a016ccfb005a074406d935106622f8423482c708a20a7c6b48d1b0c1a0c84088893686630b1c44681d0858f33ec01682c708d2074406d9351198a2f846b48d1b29f61834707832117c2108c6198fa102fa20ec891833106f10b1e0e880db089e05e43f2958e82f357dc6bd4111805a3e8441f8865029e108c0de81d1087a1f04ab08343047e1dbc16382c90c2e034c0bc951e81b7074406d829f02220d9e38480f2822300b40de87f3022109d6080869d05dd036e06d8d3e84ab1abc29640db83a2036c651935104a9099638587810d7d095612a802c81b734fc132802d037a560c06d93fb1865036e2988be1005a33ec06d860d1ad1036e6ee8441088a2ffc65f85070b6a05ec06d4265888e00b429882559ad233ec1f28be082d7185c3bd84c0825b4294096808b090d04b606690a5119e09940b5848681e7) (ReplayFast.packedGroup 6 0x48e41e8ebb185904561898c34802b0c9422a8d8b002a101c1ce40e388720f6413e4085888e10ac3de862103f218ec9f29453118620f433240518c4218ec46181f90f7a10ac2388674805f009c01780510f8210e4042816f28c61e14980836b2c720db40f48401064e15e4a4e80450ced021619283d5037501467728051010a00bc01380e3024a429409185b7022a2bc2091c02f004e05bc2b1808500a2038c092812307b216aca19876f04560d740c28621214a25d48ee8909114a18f408a8f7a830b2aa419a8a8a81c716bc04240519dca009c0b780850b56158c017863106ba01443108185085a0f6454094330ede0b4c08a80e315724fa2169c0270c0e1bec8ee94f51212229431e8543022a2f0a0c2c0270c62061485281150fde037c48b868280a30d74013816f010a16ac2b1802f04560b4c21683d9150250cc3b785b7022a0142169cb7105a630721aec0850ac600bc198835c86ef181c3048b8a86bb009c2d785b7024a319c8528115905e037c70240859dca04542b1822b06ba0cc44ba86210c76230c41e808486bb2aa45458a9d066b1ea455341159dca158c115811506634ebc013425d84562fda08ac02b04ba188408a83310df64fb45db43318c4218ec461883d1706536c634425d97da2dc49ee93ec8377073ca9e4115977e4fb463840578ede50ca017c027005e00c4772825d0b5600bc01381bb07b20ea402b862102de07b40bd82f3022a048e33c8ae2822b00ac013816f03da05ec31887ef01be3cdc08a8f8101ca048c7bc42f3ac861032169c7a9182d015e013822b00ae06ea12ec02f004e06ec1ec8631125d00be01381bb07b208ac081802f0b5e009c17983d90206187c1ea805704ba0cd4b1e425d8662079e93c884b1162195202bc3d92c4100be199802703760f6408183d505a618c43f787991e6e001c2d781bd20b625940f38fd31f7e04dc02b8589005e41042f3901106ee1a9c42c825c866b112c0c685830baa514a198c31706162ac214ac5e724b21ac427d427d8fca55620e7c3252966003c0ad41bb804e44bc0e7827d0456009c0b785c30b9a07ac36b81ba84fb54e40e7827d016222f213ec0270c621fbc79b9025066207ac13e829520220dfc832433182de009a0e7d539004e51a40e7400f8402003a0e7c0270c621fbc79b902502de173413e82952022419413095370da906ee14594a900ee06ec92c80112575070e2458d34810b073c5714027804e0ccc06e81c30c62021419889510fde2544a3d930c84cf06343ea85f2810b02142c641c386660374013863103862544a3d806305c1070e0138699010a0cd2013c027010a16bc0048b62804f00240e1825b010a0ccc22080270bfa18ec46191270b1e0f4c772808504cd009e220802706b911060e18ee50a910d7600481c304b60214220863b118620f41ae8b5a84cf099c5b68b4d12c62c5c223867487a717f41e98325085a188431d88c3224e2db459791dd1d2e1dbc8ff8b16863f2ea418f8c5a8b1f2c74590938d16311636004857d866a2d8a2a4c0850882002412d863b010a23044619123107a15242be8b5b24f21b7a2bec0090c3a16cc5884549963a2c2475d8b18896f527409944418c1218145874411aac6230a1fac085165e02145ad89db0b190e2e021964a84a715247a741c5838a094a1bfc0770af90cd62bf879923e2001a18fc4270c120822142c38b0b41070e199822b01bb037498481c284cf181c3048b1483870214002839103963b945918b170c1216bc2269453031a2d0a096d279031a448c46093352382175431a81c282330c7c1fa40dd8722001406e80850bb2046419a8b6c8233111430f85af079a1f4206ec0050c3e15fc1c880dd07d2021408c84451dca0c1c5898b690b4e0aba08cc61f16922d2c7728b0d085613945a240dd800a0e440e583e901ba0a12088c6092381037677280dd0c0e163c01540dd836a0372002c111000a104421681cb02321a64a6f812d07b219842ef825b08ca35dc2008441185e2f6c74b88491186087c110863b02f603942d581f3026207bc04580cd0e7504b60028002823304440028411025a149c6bb8c8b02322f6c3d48d62825b1044002811129be099c30e8085025a2caa133c0051dca2f6a096c7a916c1044620880050c62000c1ec80a30fd60f6425b400380061872002c41106fe0014333812d1b1a4bb4088800507b210b431c8464825b072c1c8812d29be19b400986050cbe2afc00986050cbe17743d48b06825b00141ec842d025a363497691570802099c088d0a501620244045811084cf099c002412da9be004c096866da77a001231cc40104cd0dfe208800907b24294216863922ae10042e1816f04ce44bc0f7809106fd18e600483910c72104400993bd17a62bf43108e37109220f49f78c828ccf104400486310ccd099e2e1816f04cd0d8e04883628ccf00c497a4001800207ca208c39105fe1042001c00316c510462088d3a8c3b02145ab412d986e2fdc3d48b7a822304b4088441188220bfc1c84411801200c4b1485c308220e4430e866d0cbe19e433f84c70cce16dc69546838b6e2ed233fc0311a8919e60098a9115ce1ea4559466d801200c4b1485c3089a06f46998a19176e19b433a85b7098e348233ac42b0c42506ca29863b22e604ea336c62100262b8c4e48c688ccf1ef4226862103f2))))) (q (q (q (ReplayFast.packedGroup 6 0x8a456f817b01b10c7e5748ebb05f220f4567887d286e285c56f4235831e008c2988a9a831f08d40c7861f00460bce3048015157e320c62c825d92ba18f211acb8d031f187c0c7802327d218247538afc831f08d4229818f002a236c12e4235804608d454d427d8c3e223c64b425d974e2f9c05d94f9176508d61888bc08467251c583418f8c3e063c11993bd223a08d418a8d6b0df635fa11ac6310fe21c4c0c290688467008c5828abf05fa08261158ace83cf00540f38cf119fe0d6c62c41e783ce35ac64a857327d1079e304854711b218f44ae8c8283c32bf4582835b157d063e0f0861f004653e40c740d9959e036455f419987621e3c20a40d988920c8430f83b10b5e1e3c1d1837d0bc245b2011d6050046066411581cb128e03620ddc29903ee0cda06cd605004603640ccd6011a3103c61e18eb681b3008c11580d901e2347c6328ca52b020bf468e40f1a7ee25ac0cc83d701e205742b0891a81b3008c06c96011a15036606c861f004606ec9fb828912d60664078815d02da00a4048891b03da0ea42d587671cce11143bf88c32ca231220ddc6091a2e319473a91c081b3008c06c96011765008e0f0960507de110c0f0801500460eac0dd960519163adc6b141e186e215fc51841bb81b258145ed40238396008c67a418786263aec676416f888a2e7205dc5af017504eeb028d3a81871e3c5d940bb876202ea056c18d03c100c637c8633121100960b781f4802b00c409d8333002a072c06180250bca001405291c1118620f417c80ad2cd6305a056c333002a072c0128b7b0666009c1ec842d002a00140e580c3004a17948e088c322ae02b461b413b866600540e5802517ed030e1998015039600940139469000a15fc1a840258666005400285af004900c67218026804b009c72180250c12181c0188be6804b009c7218333002a001430f863b118620f4052844d28a6061c460941b01d603a40128031004e06f406182f91782380c09d8f8b06b2289c11a40c3889a0ccc01381bd171a380c09d82090416271411a40258666005400285af0666009c9de8031002a00142bf80c30c0e1824976802481870ccc01383d9085a0054052844d02de514c0bd850108021192018c333002a001406185af0061030e19980271c86079ca348015014a00142bf860906fe0be40968b8080630ccc0138e4303ce51a400a80a5089a001430f857f037a506c31d945301d22304461818d224620f40dd82f917520c7c1ac80c3006106ee0138e4328d206ec5c041e7804e18c4a6f83d91d22100426c418f831e31920ddc333002a0014052844d0c12514c0c68c64805716bc028401580560c2c00a405786222aaa00ac015004e08ac9d78c1e805f4ef45bd402b84ba0056015830b002900965d8812d17b100560138e43171a0054185802a802b06ec01580271c860054a3483d5046500560dd802b083a18242238333004e390c31081bd002a08cc0f383a9010a59c417985ab10f6015c09d401580561074223802f004a009c0b7878528c600542d594330af20ea428c878883cf09f464441bb804e17e4193402b804e390c9d7832728d217e401581bb17062efc5dc91c103ce230a0ddc0271c864ebc1939469005617e401281bb06621ea41e98027005e0c941ea8455118641ec74b4331804e4ebca348d44864f00bc240802485cf20f409d41e7a24e4e345db40e39a7204b46844025804e079c1ea80e31c860094a34830b05ce08ce1bb9643088e1884199802702de06f4119863b0b5650cc3b783270f9a015c1ce88fe864f47046444233919a220c1e6967083cf038c18580e30666009c72183352c86111c0128621037a0ddc1198331064e079c32085ab00ae0d748e08b8686bb111c310813b08f1079e31083270c7618245c081e7170d0c9e466888305ce0f347cc40e3804a009c72193af064e51a40158c7301c60dac1b68909101e0d748e08bb886bb3aec69a40e3804e4ebc193946918e6230c89380e2864f00940138e43275e0d741bf8609066a0c9c1b587a907a74704696437f975204b45dc43358c620cd401340318442087c02e813702aa209c3fb8a09031a287a012c333004e390c0de80310bf20094185837e873b04ec5284057804e05bc41e884510fa242cb38962f0752015a1bfd643088e18841bb83310c8208841198319171231844e085e885cf0c645c442338632324a012c333004e390c9d78031005618840de802506fe10a41b688ff1212448c40782e71a0e2ef4225823285cf0ccc01393af0056188489181bd09ca2edc1738233843e04ee89187bd03f20884119813a86ff2efc6a0835b1a6500963108b8318e210ac0128c6886db4e342b78d3086d7470469c43279182230c1939123224e0dac2b78d0724f234da1b5cd39031a34221aecc5b025a31aa19ad3af28cd0cc6891887b2c8611e45c5847f18c50c9e31088c11186448c8938641043e112c6838d09175222e462d42e78896342a169cabf0a7a320a13ec12d18c5038e19880e283770cc4639418f9a3a2b7c46c8bb2830b0b9c64140e39a8615bc6a240158c42182431d88cd1106230c41e88c12246009c0718439030a31cc32091191f320fac0bd81490752005463241858c42182431d88c3107a2304891802701c606f42bf8c7327ca190488c969107d6017409b8035014e063c41889cd0ff5) (ReplayFast.packedGroup 6 0x4fbc555405583a2008c61b401780164ef40118015002d00c600a80310b9a025c005869f026a000406c83d700aa07449de80230206005a018c0231856002c9de802303a22dec2db8c2d186e119c0638535006107d66058c370eee22140f1c6c9078e4c4a0e8c00b03a2008caa292a8805f008c017800a83a3008c1878c3481b3092c912930701b106662db85410c3e4df40cc41a79ea204aa0c7c53d27cd04de5c682d305e5008601091e08207090478f82791fcd000604b80011aa5038e04b869f026a02ac0708047009607b4a3581d080430fec010405580e60a52026c621082218ea010c101264d006e3108605018e008200cccf5025a334a005c00b00aa31ca005c00b002a038c0b4804d0b560064310801b0c0a069c060853d0c7a230c45085af031e040a00dc0551a690066026800b02d2038c02a8023182e2a94060853d0b5e16dc2688103182a307411887c10032006a026c00b02d2005409b8605034e030429e863f1186228402685c3031f48b47eb85eb09061ce4289404d826e069c29e80c109a2038c02a800b002a040c026818f19b9013629e804d03ea337a0d3c0e300aa2ba209bc00b002a008c02a911d03c5038e02a800b002a038c0b4921701a204dc0d385d281c7002c0b4921701a2038c09bc2130ec9038e00a802300aa002c88e81e32c5205a490b81370c76230c893938d183a33740718095033a11f404581ed0b9a34a4912853503eb09047f741e3ac52305c66b8d330c4225e20d3c09702d2485c2e681f503da06741ed41378c3e188460c40f1884209040784055834e015409b86210616181412e83270206078c19a863d0a7a139c3d68ab083c7106430284470c420eac51081e2864f10640e1c60503850976185837e83c7181422386210756285c206887b110205ec89188a5044218f4072953509cd015609b830b0016005402a832703c6181400a92290c420cc444088a50c7a18ec29a85ab04ba0db2198c99903c7005491484470c42315c23c912302d2485c320817b03c6314409685af18961f4404a83a908fa022c1c34327989e25bc640425d812e05a40fa81ed07520d6a109c1691fae078c90b84910196233a09bc30b026d078e0b485c30a9e084c90b81ef03da0fe4065808b03c5057630f815c838716bc223833682bb16bc4f2413d9ad6048e3798d6c81e30eb41a04055a23a002e005805501e2008c60f86090386188441e88c30c7a0cec57440f180aa182400580f0822b113465740578b9a07ca02acbc10017002c0728055022a015c310844700760884424883d1c76015402b8621001603942238221224621ec01d8115002a47ac557405780462fdc0118057022b002c08a862101ca111c110912310f6040409191eb06fd048e22382f923d60e4208ac137004601540058101022a105c8f5812310f9045600a8beb05f20e4204ac19302b9015600580e5002a015408a8621088e0884891887b012a106c188941f07862a3a02ac00b022a188407284470442448c43d80150202015404ad1eb16fd015617c8b9c8017008c00a800b00aa0c9c304809517da2acc6348c4d0c42047629e825c812b008c0058055064e037c00a8c1f0c422ba405e93e91eda28cc29e811d19ae0254125813c864f2f0402ac32700aa00ec011831117ed0156005805483c318840f04327869a002c54d431fa78a16dc404400b80162f0430480f180464f740e18d35107a230c31e863b0a6a16ac69584c706a1002e0058023082e0c7c2e684c704b60cc41be80f105f2005462c8327191503c662483910046105c078433186e632f218fc00b0046105c1bb862106fa0cc417c837f063e31e21bfc01518b10df62798b9c86ef002c0118be8802f2dbc5f58c070f523022005c00b0d3e0cac39587a30a5a005c28286bd12210db64b78c7686b705ec20643278b5e0c9a198c6210046105c1c88cb7063f0f0c2e7400b80160c7c3108331177a31bc69886091d7620f4461863b0c7a16ac1ad436b85b61b1428784db0b12126c32b87b286bb03bc083926486b714d469384c70b5e34da198c331063e002c639862106b634d21a8c5af1a750cfe2f785fb0e390cc60058bc0863f008c60f800b80160c642d785ab1aea16dc2638d5a830f351c3d48d5882ab16dc5e5413780462fda08ac02316f5002e00580a78c1218145e9400b814e111c310863b1186233441e8883001604548f58015030e315208ac31f0661002e05386210c76233444188c3107a111ca2993e5037a0c4c8f5800a814f008c053811517e9029e011831317de14ec35d863e80bb170c2634035802a2e9a005c05d002a12744d891192d2200d409b8155014e002a19bc62113c90cd62238a148663005424e432787861d9a13ec83d04f90c7e22386210832279213ec85b13ed08d605b89f68413014c78d8a62833716bc82140d9892215e498a80528047008c06c819b277a3b0c06f8b010b2626ea0cdc0d90046040c2e1854f0336213c00a93f5020a05b49fd83db03dd036606c911d00460054507820918b20b4c13e420981b24474104802327a6084c1fc8f3107fe0fdc0b48619277a0054115867d0396012c11a8f7b0b9a3d8419f867a846b0c440c7420981b24ef40118abf15d20be4104418f8c3e244c6a240d98046063c16982350c3e2454011862f046a07dc00a8afd15b20c7c22994f90456)) (q (ReplayFast.packedGroup 6 0x52e01b80010c621fcc081843d003218242db863f118e23344068883029603546578d43183e038c4d195a105b5035600c841d082e0f3422f40378002027406a8001003218240fb816f085e47e4abe939f033630ac65b8a3f1aba344c310844d085604b40028d510a9e170c6738d4b0eee45441d8832108e6511c482890910e2448c1bc814d02a2219440788a5052e0a6c110818908c21fdc1a08df10c7a194416e8887006e40020cdce0f02df035400c8609037a05bc0a58d2b1856357420b896f00a20684673416f81aa0064000814b1a5630ac20b862102de339c00285af0bb505be310841d0c120f0c0ae961b1aa2185c072849f0981052e1ba800081ab000404e800106ea052cabe80d5072200048fc80190c1206f42db816f089a0144a0d8d6d0a6a09ea0b7c001185a30dc605853507b216e431f40d5803218242db80d50c4218ec461883d224e27dc8a880b70e5e332a0a5c14b02de00041ba80190c1206f42db81550c42038c02885db1a89055660581550c3e00120b7c14b0722000438482ff28c6337a0a5c00106ea006430485b702961884071863b2836230c072827c829716dc60f8c2d05a204aa042c6092d2211fc04280b71a3e052c68041638002065c00c91511a8a266461b415987b251420aacc1f186e302c20b82ae8257105c8f540d580020ccc1ba80190c1216dc0fa401980020064066c8d72c2102b68f59139278900665e98605015a000400c8097026a034c06680b5039a02741ba869f01ca04ac06a8bc1174e02c60588d8c81ab181400c80ad012e000434f80e506ea027409a80d3019a02d40e6812b16f62f048fc8b9d17b62ecc12b80d4825704ac5bd93e503422e9a095c16f04b610641e1961b16f502b65e58bd30002006404e83750c0a14d40aa8b7b0c4218dc4619127000200641ba8b7b173a1b2417f8bc123f252145d98257015a42e400287e5174e4f145f340d586420eb40b1409d853e1cac08093d108aa4eda00cc001003210bc06a8be500320004217809d01ab235c06a820f135204ac0ac818180620e6a04ec303173a0274000855500310276000935117ca073c00080190302066c8fc935117a62ecc302853b1b3e17cc5ed817b0b86153c04e41cf80024d441818b9c839b155c19641a18b5e00120cdc001275e4d445d34181a6a2383c5bd40198002461c5e08be503020064310841917a63afc40f88cc803300645bd418197ca06040cd8bd30c423afc46191271c422f9a0cdc3e9174d0606000800b16f502d652f8181090d006600080b5032e00620c3c3d5039d058e2258342827b10a415c4137885a121208cc1fb05010456204822682070e4c12140f188ae093a071c44702290376144859e81b31884abf40a583fe058a00bc2ab002d026619980dc800b0ccc002405586660292018c0cd054100be21e95ae80332f041838b9c8017065c0e54001802e002c01193bd005e002c9de80230032025c2e680008033005c0058023277a00645fb803100aa026463c86210a6a18f44619127110a0dfa04cc0170032325a02ac0151902313c5f78c750c420c7a00cc01700164ef40118019005f2fdc31081368033002c00b8015005e00642e684c71916320c64a853b033500be21987e52a8a3e4406c948504de404200cc01718f2006400b800b277a00c430b805519060e4c017405598f2188421980150b5a18ec46188c5107a202c64a86c5171a316485a93990dae0152018c6090c0a2e12017cc8b0b6e28ea00cc02317ee005e00b8621003200bc018809901c64fbc9f493ed0a7a20ec89185af024a08f40bd81a1043e112c68b40e3813200c40178b070f522bf204cc0310016005c0178019006a18840f381e0805f005c0058031005e4ef43108a9b0df62f4a017c00b277a2f9c00c802f001600d63f28098806300642e6800b277a008c04b80018d3e04d400083d701c5006600c8031061a2bca00cc017006a109c3048621003203c408c8849118618ec2d591510eee2414484944710ca203c0a48359016e04c4072821d044205ec1f681ef07524e4a078c03500321ea4018801519c10066018800b003200540788103027a09047fe413d8fca3572081c031002e00d400c800b002a08fc0e680d91a9216ac00d40f181e23392018c017006a182400c8621002a00c408183b70233109c41e912706b20ad43e74103802e109c304800b0c42005408185b7009a18ec46188c5107a202c1ac8dbf05621d4436480548207182431085b70c76230c41e835905621f9468040f1aa8a0bdc1c84035801600649de8015006a2e7c12083c701b22f244a38777278a2f1448285c310ca07340788fe907ae2eaa06cc4330fca573a01ac5b701b200d4081877703c64f12081c00b277a2f9a01ac00b277a00d206cc00b00324ef4aa282f7173900c691293071d8e092c1269095039a082400686591d4500660178019002a18c40188ce704821fac7fe93a120d2061c37a813c8063006431886d70fd61b24832402f805e002a00cc00b002e005421986170dae4e64018801880ab3fcc19c833c806309041878ff30d92356a00cc02f0dae10cc67384270c1218840fc85b70d9218ec71f8ff320a2230c45285c3107a00641ac83d7089e0ab48f0828b12320e44124844d023100be9de8570802f00c40e8801700164ef401185e5005e01544428909101e) (q (ReplayFast.packedGroup 6 0xc140888bc0810b2a6c57480b115b10156004813e803300640288001277a1a640718391197a32bc302808480330064537912310f60e04002805100024ef4b4d8cf1133234d200cc00500a200049de86992d362bf45748ad90c0a0062028c4f516b62ccc1c08a88800b001461a831b155600160288055000a03ac1c08d6a81d72c14002c05100aa00140b18027000a18840758b0715fa1394215841f15364ef457440eb804e51a456f8afd0bae06341aa405180a203ac1c884f50c4232f46648b331d7e230c466883d1106261c5ce839102564ef465740eb87020c246b540e9928e2b62028cacf0a0e00040b58051277a25d2028c44d02d60024580812d0b5e4704a0d94531182230c46388c515fa2b6449985d7160a2b7c07280eb01d20a7441e889b101a202c1eb93bd1536108c026820b100a02dc1b5809515e617340a6805082d72ba429f8ace8297052c53d400f886a0f540078187064a225ca5982cc82c729bc2a3912311824cd20aed1870001002600480130001055e4a3869882a31a64000413b827629ea015c9470c0e00aa0a6c4a3105d052e5508ad70c0e06d209dc947150d00beac78403005d040e30f8b6281ab4fec09240b5853256ca056d225260e0842046c78f1a1500de19581010e5614b434f807a8007002c001800b004e13d459e8037001613d402ec94716d900de005800909ea2d8c056805d09ea002c01b858b0c0a099c5a14037815a13d40058b6b02ae223401b405f80be493a01bc00b006e000e0048002806f002c056805d09ea02343028267006e2d0a046c00b0b1500de056805d0c4213d400586051666470422688c11186231c4629123107a226c406880b043e08845b5829d02ae16bc00580ad09ea2dac29d8099167a258c02e80e9031605ec226860526a200c458b90b513ee20140a4836b16aa00dc9b4808c815b02b4aa280b4803713d45ad85af162e006c59740b5801602b4abe84f516660bdc59740ad801613d45a6800b09ea01740048b63004e2cf420c81c316b5021620c815c80bb002c27a805d1645006620c801880bb002c00484f52c0215f200bc1ef03e6022c0b6400b802e0dec00540518c1201341a79452806f1884304853b1d7e268c46180e5107a08d40974019888a0572005c017000201441c8800b0032001467a8031010a02d200cc44d003218242d7941b01ca1a7a005c051072200040058037060630d2028c00100a247e401b80170032182402e80ad006202d400881cd1ac635d42e3853b0d9502b602e80510002005c0188e0f016a30bc042c0110399017600c8423000201448fc8017012e18242bf85af00ba01342e38149089a17349ba945280bb000402891f90afe1e642d78037002e383c61a8c130f1e30b429d85cd21fd014601b80170c621fcc04280ad0722014400280d500ba336206ac30719fd01460718019043218240de91c1119a220c06a8051117a337a056c08501c6005c08180ad00ba34ea056c019002e025c0564103810a038c00c80370c621fcc00b85af0162350c2e691010a7634d2042c085072200040058037092502c6211860902b900de00b80970032182400080370c4202c4abe8135026602dc072810307221134110941b109216bc41e80051be23402081c9f710762114891890b044245442268cca816300dc00c81bd01c602c4081813b00a2001466f40518c1216bc0288d448277005c01b80e3012e00641e688de820702c401b80e30032005c04b80ad1a8a01744a38d3a8163005c00087090c2e05ac260878105461a14a7240ad8786237a01bc0170002025c00c80ad006e04d405b8103001602c460541038c1227dc41e88451186242c8e091511aee3b0c61b4037815a0064000808500160e4460f8c0b000a16bc61b861f006d02b6000957d0002005c04b80850016146c60540858002005c1ba8c1f00020dd400c84230c12105c0ae805d185d0186173887c806f11141574017803218240008631006e005c030829f032e021421791f926524ebc2288eab0dae356c6158d1319ce040c2b28621025a18f44d68d5111860b8c2e1883d0695021600b80371a560c646ad4061802e00dc00c8609000201848fc8cb71a2611247078c2b025a3544315854f0b860e5408189a30be6402c0bd92410b45018600b80371a5632dc1838d5a802f00dc00c80010c6202b40cb8017085e47e49d78eab0dae040c2db80610c7e230489195b90b6e347493c86c91aea170c8284061986a304c0a88c0a802f00dc31887f3000202b40cb80190c12005c08985b702761504362814b0c7e2314466880b110602140a6847f0be60184517876f02c60da46a24163887a4e520a6c3191a1502162db8019006e02b40008197027615040a5863f119a220c4619127107a1b1431887f3045e06f444686d702c63bfc04282e119bd052e00081970632307a09dcd43186a188422385da815b00dc056800123f204ec0a58303029905462db85410c7e231440588c3107a1b1430483b1033242d43dd83a1185d053600c8609186a113408185a4829716dc66485411476171a09dce0f015b052c01b8019000206f408985b7027602b46578d431a8a28bc2568c1e815b182420b80ad0722055402883071afd02b620b83c3015a1d9c3108c36827718c43f98001001605346a28947027505362db905b0002002c1e18df32049) (ReplayFast.packedGroup 6 0x33e1c187590eba1c9c36a40c38f861f1414640bb80022e8ca268cf881630fdc8d740a780de12d2052c001081502660008c328113147c2c84085801e0166185805880c7025c36b406180022f8202cc00100b201849a18d7c80c301840319343010a000464881970771021600083c322a2242c4418f9918650196048805c80c700049a18be080c300049a18cfa80bf111c307841d1f321034030887a80bb121c09a405980024dac01640558002355a028c00106a501363149492805f13749de802e8077000468d402f802a003c8c38311005700046484027800233ea00dc00104c5006600095d4802b0004581401380025522007c0011a7d002e0008cc480130004afc40058fca149c01740038202017a000c005045600040138019000a005421a800300124574461802b1ccd00260008027001600149d7800915360c5c5e040038006182400080270032187c0058005275e003c6168aab183e14f42bb400f8002009c005801500c6000c3048001002a009c00293af0c62002c00c829f086a0ccca3d808505c200ec07440038002009c00c8015001200145f38b7b000604b45d940038f82029400740018006000400d854c8003006c02680190002004c2178f9106dd013600d804d00a216ec59e40518056013600d854d009a006c00c8e67118620f456c8cdf28ca33c2026c009174e006e02a801b005716bc00c401b8006006c015804d00a20174304800516da347c084934502f63a1c61b405180a2013602680191cce230c41e84230002002402c806501122c1a02cc04d0032399c4668883128e351450b8d1e809b00640048bb301762f9a015c01b0056013402c4065800a1a6421788191ccd0136026805d80ba1a64ac68a892ace2cba026c005084618245b689f9029e049402695cd186d01660158051801202c2015c05100360264053805900ba1a64092806527f600ec015405d93f2017202cca8915d201644fc80d4814f006c05380990032399c461883d003200240f889470111029e1198018813300245f38bc102ae10da00dc0a70036015400080190026399c461883d0f3202644c385b1000d02661f380068037006c02ac4f50012015202cca8900b22aaa00dc005014e00044de80050002182400c8e67118620f44fb80b705ca187c004801b0132261c18e8d6a814f002405380b189ea2c5a053c0091536000405388cd0162220c5d98a17178255f413640a78032187c00480a70c7502c60588009062e2a6a058c005000200244de8bc080cb00245e08ae918e64fb4002822b27b9014600289bd0001002627a806500122c8c1158004801318840328027167a0144089800500122d6c09f86050a7a18f4460912324f22d0c0588b6d07ea22740758b6a816301940288113001204fc5ad86050c4214f431e88c1224649e45a1800501620c3459740b1887e186c0fd80b1169a238418e80cf04ca038c5b540b188aa10fc0fd829f134202943e0811905e223ec34e867701ae0eca032c0b1000a00040328051277a282a058c051018618140008019000a283c13280b1025a345a058c0b10001030e18b80c281d710ec0fd80fc81c70a7c22a89a109d6038a061c001087607ec00280c301d603f652c872b01c503ae00c93bd01d334d4685853d09f1038e14f84551342418413084a50a160b22061c0c30032187c000843b000a038c10a8d351a86351431e86f1113a23044618cdf2246449c0b39279237e253c68540e38aaa0002061c61b0032000400280c32a8a26cc2608697016204b468540c38032000400293bd04ca085405884f91a1502c652c861b053e10ec0fd8455014a26844d681650d3a097c08682f4813303f4574405180060142042c00515b22aac351812d15bd01460ae8a8880471c24260829f2aa90066000800b0d31001627a80230afe006400285511665008e00c800500a2044c34c80231665014600c805100162cca028c01902a229e200cc4f50031006e001805115d1006600281cb0032006c02ac0a70006002458b8b5b1512040c08e401b8006000434c80a70012001400d94f9000a000c00086990012072c3cc91c1000e230c061883d0846379c2d8405180062f04b3e8d350c12063c4fb401ba9f20b6200cc019000a072c0018009128e04fa00cc00502ba000c54483050c5e00642299501057e08a40828b6d0d5627c400040199a8a2d342888000800b000c002801918090016002801900550016002801b00322dec00c80010d32181c3e385af128e47040aa8c0b02b2230a002c001003200145558c37060a55f460f401b8032006c015c4f51645006e00d8019277a0c1460f401b95560066028801900021a64042801b00021a6400c8a6f224623041c089c71ad9006e00086990032006c1c889471599006e00d8019089a000434c81bd160e00ac54d401b8032006c02a80858722251c665401b80aa006c00080150032021453791231182000400a8099167a194c6804099800201740da860705f6325a042c0190466052a00dc01b277a02141c0858a810b026400c84f50275006e00c808500360142042c381060a34d200dc43b160e2ba4074895b025a1dbc9698ade8033001400c808500361a6405880e28037038cabe80010035038e5678b9d007632ba058c7e5001227ca042c08500020142042c019000a1a64abe969b089a021453791231182)))) (q (q (ReplayFast.packedGroup 6 0x18407f93fb020608ac058811301be108c6f3883b017e07dcac0819b0232052c6de80b481ff02ec007957d020502ee0cc80c5016208ac9fd81f300c20f046c440b1804a066409680151c1e003c05d80b102b2058c1a481cf07ca0742058c015069202c405d80151c1e003c012819902d203142cc812a81770054707800f01fe397c10540b1802a383c007841f01fe397c012812d0332182c062820b0692057c09281b5076a520c0ce8405082621f40b580b70dd602ec018812f0162010c116415f8332031400a8e0f001e03fc72f820b07ca0d24030412d805a0052012c0370326066406280371c1e009401b80ff1cbe383c007820b02be0644016819f022204b41078412833f067c01b80ff1cbe383c00784810616079a0cfc0371c1e003c17c802a833b106c3ff4199833218b41674199ac0a516c761819583f2073417f81ee832700c407f8e111a1a100c0d281ab09d253a413441919c1e1ccc1158000831f0efc0b3418b805a040a0c2c8bd0f0a0c8c0b783e083073fbc85d8f5b1e8d05be21a827080e737f4039416d8b9245ba0adc695127103de5de80f717ad048e20e943481ef044c07b80c52686042207bcb0501ee048c016818b14860782091c0f7160a2f949b08123213a05240d88c34824730d4237943481ef2c14b008b05024634745f28183076a06f42da878f087e2c14a03857f0f32117477291f719fe0f7407b88bb1fbe3eac433951711de437c869821d0f71048e22e87ed120606f42bf845d022200b401287f51dca050c0f08cff1a3a0f743bb8122825b00b40f041238f1e43a43cd90e681d30c64187814a81b303640a5830703cd036617e8313023102360468d3a819f0154066d6011a2648c45188d508193083c8344097861e044204acfe321ae07047e24091830a024437a81228123180c6b540698122103c0ff83fd03fa1144034850301f2371c0648465008e012c0628073036654341c682ed0bda17eca0185750b7e033a039cdfb1b0a06fc7044069812a01cc0348d8504f2386a048c09707ae103c228809105da50540398deb0d62016c6ca8dd28123033404880cf8e561b5c10c8e3c819b025c1eb809107fa027436b80cd20422bd2066c3fd0122027436b8565081e11441768d5b012e02441fe809d0dae0f5c0ff820100e6179c01480c90096071a04ec7e92651025e22883fd08c9025606483610bfd02461fe845108ca04041ec81ff040220bc048802900e63b6cab99220812317fc375800d1b920322032c02502b900f600780370786009a01bc01b002900961e7800e802f00b43fa4013802603340428025086a00dc00b8013007a00c40998135020203ec069848702b6274c0f58365032645bca42806509da52a456484b911a63d4c267858680cb05bc17f80e8804b00f40124037802600b404b80370fea05b2028d265256603ba01bc097011600c400988d7002e00dc042872d086a00f404889d306ca45bca8c819106c602545a883290aa64cb40ef86852cb647cc9648051025a063c0cc816f05ae0672028c27f09c6132c26a82212195005e01e8031002e00f4018819f119e024423440138062004c028819f119e065403240518062004c01e8016802710bc01e91e123f2004c3cc948500763664005403d807a0dd404e805123f2284ca428013007602640cb80d90422063400583a904ae14547ee886d03ba2134111813280a3027402880cd007a02141ea948506ea00b422d87ef00261e648638f0b04f209bc7b590a3012e0d1c15d82c3019d027604e805183da014211ac29f020225c4175845507b501460168051046908fe35487550e7e1d1c8884235abce0212119c02d00a107b601683d90fea07b4119825309c20404000423383da0f6401687f50062025c1b181dd0dae58d41288559048e09d400041ed87b20f5401e80310bce07b41b181dd265a526cb1a81010d6e14ca0f6c1ed04631ac49f0813283db00b43fa80130f32444c1498f6a807b00f40cf81dd032a01720b6c6d70432419201ec03d0062170c0f68231096205b2118c5c3149507a61c283f9059100f63158031012e022c1b1885703d2155c9e1803d06ae168c19784af0f2d005e2e18016844f0fe4a5c42219c4a0a4413b8283051e40b48008feb04b23c92000c001058d087e0008cc2805b000401640c58002031210ec0010a95086600084a8842b000467b4213800257fa108c0012b85083e0008d6484170004ac5420980022d020fcc001236507d600086e683e7000465141f18002366a0f7c0011595079e0008c4483c700045ff41e1800235e20e8c0011acd073e0008bde839b000457241cb80022bda0e1c001175d06d60008cd08343000468a419d800234420cdc0011a0906660008d4c832f00046b9418f800230920c5c001186106260008b46830f0004697416f800234920b5c00118a505a60008cea82cf000459d41658002336a0b1c00119f105760008b6682b300045b241578002317a0aac001191d05460008bf2829b000463e414b800231b209fc001191904ee0008bba825b00045e3412b80022f3a092c001174504760008a9682330004656411180022f72086c0011aa904260008d7a820b00046b44103800235f207ec00119c503a60008cb481974f4c0b480950b96032c0ce836303d9038e142872728d9035e3f693250fd5035605581292b25) (q (ReplayFast.packedGroup 6 0x344a078d3bd002647e406340e780260052063c061002a006c01380e7000a031c8a840e7802a1ccc00c40c9862a00aa063c909101e536c082403d82f63672002c03d02ba040c06081090186001406081130212040c0618709032a0a7c07940c3861a00aa048c113012103060968102807b040c096803d016b0c5c007409d80560c440074097804a0292048cdaf016a053201ec1090122040c08494df021255f404e803d012e20740304097821204b4aa28096813b04b404e81b50342261c41f8865029e055c060876f068903062199394813b00ac0138427005a080c05a843306420ebc0a78205107e21943b9409782a20bec0f1403d821200f40c581032a8a005404b817d0075025e01d844b012e027410d40978036212441e81050016009c4c380610bc60bec015403d8316025c01b803d037a0e5a04ec01501ce002a04bc097013a00ec01e80a5001e005400d8027083205f4225845f002a21ec43f801b10ce20dc01386690b7a1e2c0938054813b00b43f78097821202463f2810280d710ac00d8de72ade0592034c06b053e01a2035c06b2686114403483fb08ca000c77283de80d701a415281010f4501a60018451020212da010c65d0ce1000e22880c300d645948ac8069012e4bfc010930901fe48c404e80910eee000c649409d83a649fa048c3c7210e090464a406b80424c241c7823507ae0ea406180690122025c22892ff00421e2c04e8b8d018201ac64940c18eee45449d389090b56203c32687e9123e2cb204ec097013a1ddc1eb8069012203140358d6b018e2f9204ec0c300d2114497f806b1afd01a606480c308a24bfc0349159018101a60648021071e1ccc061845125fe4c241878c97085e25c4034809c8193024404b80210f1610943bb80c911e2449c8a8926f17a5032636383c70f69031e0a7820c8123025c22880c325fe00843c584751d2612841d480c701921ddc04887cb120a202c36387b48193031c25080c308a24bfc06040c781864c942288e93075202e406284a108624c24af28475012e4bfc010878b1ad6031c64982410e3e48c40ed40c7884a1ddc30587cd120a202c3db85ab0b6a191c3128d74812f4c240638cff012e12841878c58812f025c0e440c781864594035c3d700420e3c061930908a2279c3f4806b01fe48c4086864d0d6609443ca84f10cba422204bc0c308a24bfc98480c72612025c14f8c58812f0084064838f012d0326984915918b24c24061845125fe031e68087a919e1030e9848027020a062cadf823308a21dac01580c30316241443284250eee0184063824107e604f2061c815046502f61e383d102cd025e228937e8043008401680970205000e1208002813b08d414f84ab071101ae228809c8043353c01083d7020204c409982a701f201ac078409d813a1fa43ac83fb0c9a1d6c34382ed0b921a9436a40bb8c2600b204bc1010042025c06484550ed6008404b80c9021602ec07883d726121154061846b07f64c9c39280bd1b7644c4375876f0da622ac099875d0d9a3032061d3090042025c064810b01760984078820307ae115406187de817b031430782030f8e24244078fa10179030e23184bb04061d343a78131026603f405b803f04d6027c061848f0d361dbca22410ba61211541c682eb12e20bbc1fd84bb26521d3c8dd40c9a6120f5c3e387eb02160324062410d84a63c6c49040c98f8e03247fe82152b1a0c3c0b540c9a7420322085c7c72b3d03f610080690f45025e984802107ae042c5d38b17012e48c43088021075203f43f4810b17ca1ddc08686c702221eec2d591ac822323c48939597179904362da877713a223c4893959717a5042e04b80fd0fd21f1c06b931f114e48c438f80f11e0a04ca07ec58126aa2e3407e857081ff092c91280a3808604d204bc0a3012e03f622a907b08d5025e0518581012e4d545c640a38f8e028c39987ea814700843e383a92612028c0888cff09421ddc2128215027e083c6b587cb0c16241c0a9885d15de0fcc9d240a38042028c07888a700c103c601083d726124eac07c80ba81470e34195402181460082076c1030fd235fa063c1a3005503061878c968147028c8f083f9085e11541cf82e9018211547498627026604c43d1803f015e14ac39b920a8183115426c91e1085e4c2422a83f9073e0ba425d874f09662bb205fc45526cd02f60b1816b024a1ea40b440bb88aa0e9a05ac0b50396031c08e40b5818202f409540b1801e026e222800a804b02d40fe80250d160764282809b016202ec0b9822d27b61a0429640bb816a427401240b1816a009421f8702813707f4012868b0a0a02d405881131b860062012c0b50c32153c0cc80c5103a02c40898025017602fc28280f10962147c24c8e5f01da0f7411287ef038a0fdc04d821681e302d440e854f0c3202c400c80bb017e14140fe868903320314012862d01da16a43f780fd1cbe1e443c9810b0a420a3424c94f101e212548bc40fd8fde01941ee8a4f21c2435490990e701fa020c26184b91eae438c46a90cc81fb03f43bb810c81db02d440e8025033206b41ee80652a7502fe31681fd057902ee31684a7047a13f449e40b5a7f601840cc80c5017602fc05a891f107e21943bb80ec817f066406280b5017656340e140b5820a02d400c80b0816b009405a80268177009401340b58176) (ReplayFast.packedGroup 6 0x5804030860f002a23b4087809b29f203146ee801a817f05ac10980bf0016115414f8317002a004c9e880c5021203f408180610c1e377407940bf80160a7c22a803702024f4405f95b505d612ac44592f082d7040c03082130fde04141828015002601944fe84130a1a413a0b4c14f0035047681b9029023a4112044c0750111059e1fb926c82cb405480b81251e4500be0b2802e81930324084402f805e07e2035c305001500be00c8317013a0a7c1b3802f00d5059607880c282c7009c3bb810282bf41140199028811b1e642e38007060a023209dc78f1a3901ae09d810300d6061a0add5e70029056635a8525034e12d20abc02b0f5204120aac10b1609054e23e9216818f044c063403389a600ca0a8c539006505362a28032827f133c019413d899a00ca095c4c90065049626280328247130c0194121897e00ca08ec4bd0065045625c8032821b135c019410b8d8a00ca011c121004501f60de807c81ff1ac497d402f822600ba067c0cf158903ce0b482c1024902ee18582ff03cd028e03893cc81270184ac680268107020c01940898d5e014e04484b4803f0f3c00f404f808a03ca020c4ef0dad007600e80d300a601040169381018a4ea403e8245009d014e02083a9003a00b40699381018a4ea4047807c808300740698053008204d2029c01d01a6014c022813480a700b421e801d01a64d8c9d4938101460b2c11380bb00a6024c07f83e307161f4c91540a381a6028a07fc0330dae03fa027c10b009e0612085c17700a503fe8099017099a406a03fc5370065007600e8131005a007405d807f026a46b407d86270e2e4a1203fc02d277201fc3e9870b017603fc31393630f82042a03fc02d003a02ec8d680ff26c601fc07bc6d700a101fe09a84f100a30b7c6b58051208e1d1c82e40518e86048a00ec02d0c4e1c5c01680bb00a246b407d888b025210f403f893901fe1f0400e808b8aba148a00ec033005a10f449c936300ce4b8c358801d0f390146086802d087a01fc49c8031017646b409980f7046e4d1c045836303be0454028814681ef00b4086807f01fe189c9d4936126c6047438b80c500661b5c07b812302f103de36081790e8603dc7dc84cd1f6d03de67f814f246203da091d02d208a1d142848d6a823b00b421e807f0f0a24e2088d0151f2a07c480b410d805a02ec21e807f279624e203fc02d26c21bac38585ff00fe048c088811d01aa00b49b18d4f021a1f040168627017646b46a78567006603fc095851d0d8a40b481d84b9208904ae01986c50476411208ec02d02461bac2ff80ff26c602ec3e08d4f0239049e2918132815b1b5c033401d803a02b2091c02d017648ac3e080bb005a4d8c31380ff0e161f4c085410da4f60954367410b8dd617fc2bd81230bee0604086408b8116477a03fc02d017648ac093818100fe00b49b1870b01fe02ec3e087d30af617dc085412780fe03fc05d81110fa6048e2a9857a82234ee4016410d8e3a0d7203fc7c1005a02ec9b180ff0dd617fc09180c5022205246b580b727524d848d685ab01ee1834103883f106e043403f83d103ad04360a4860d040e210445185ff0c4e04cc0c081410c02148c27f810d0a2e007438b8032824708dc8d681e5023b04cc36b81812c9e019a088c0ff005a17d43e98648821b18344c8820682170cfc1ae40ff887a00b46a780f3a546056c24b40ed801a004447a81b2819f02ec3098036819b006c211814f040602441028845121620fc432811301be0d148a881550fca3e02065c733089e006cac788db2b1a03b200dc01b004d02e6aaf919c815b3c942629026810f0f9c5804079810e00ca03bc0fd031e0622033c4f714c600ca02fc57b12d236b202cc1af208d01562e580c4806701549188032809b4ea4016403d87f20fdca044033807a34ac0198d5100b22d540268bcb007a34ac033807700be339c0338055024630ac2da883f106e05d43d2817b147a344a02fc123185622f402f805480ef19cc6a54067824630ac02a814f19ce22f402fc7e31ab6033c18e8af2807b01345e58d5100b22d542da805500be339c0a78423079200f4615817f2bda1d4c6ce83ed106a35744318ddf091100f602c8b5500be339c1e4804d1796053c6a885b500aa365ca08803d1ab9017e98480f280b3016402a804d179603cc9e08d5d23f231e43d48d4a80b3015402f8d5d00b24e246ad405980b22bcc18e8d2a80b3017c6ae8d2b009a03cca34805880bf34ac3e38032809b03cc0268d2b0172015430a91430292207461583711aa22d5402f8af31aa22d54615817f029202841e880812bda3c5c226920700f201dc79380671e41017e0018cb707a257aa026cd51009a357402a805f00aa290c615864f087631e40a1831115e501366a88055087e193c61580ad009a2d52056c0cb00a9017e0658b54809b543c0d840339aa2357402a83cd08ba017c61580f3266e00cc327861512aa10ec67380ad07c6458463c403381e635745e583cd1aa2017c61581fd00aa08bc99b8b552b1a339c0198445196e4c7c1708af3062231e2019c3cd1aba354402f8c2b00aa4cdc5aa85b5083e117c43f8837009a00cc0668af2809b015422b804c80bf107c02a8447145a188c5aa840d031a344c0658bcb22b6017a065c0cb005d03f61e583c502c903e6894849681e71e640038d510f1e))) (q (ReplayFast.packedGroup 6 0x25e0af8f29205215ac7dc81bf00a900ae015801700061e9c35786b90dd60162015c00900c2008c375822f00561c4c3ec80970131026e3cf903080b3016406d904481331c4c04c81fb2236243c9ea816b2569026600186d701be41147bb810b1ad636bc582402b8012015c04c800300561b5c00487ed0fa617c404d809d014e3fbc03b80f2813b026c03d80a72881026e2ca83f1056e255a029c07500a5026600480230dd608bc04b402b8012008c375822f0056025e2ff8099012e04ca04cc0fb00a500ae04c8009000a000c01586d70012018403d84b500ea25c4083852f0dc21c3434981828133002404bc005014d024e01a92a281231d4436b408fa592250c0994009806e0022042c2cb05be0acc641401980760062000c0f90001015602a8000809f013c0004081a3a20002034c069000101de0b6800080e30b54000406b92060002032d3890001018e918800080c3190c00040578b960002020c5c5000100ee3138000806f184400040338fc60002016c7e9000100ae3f38000804f192c00040238c8a000200dc613000100661678000802f161400e87a6802b0f8c1dd4013802600547af813d1ecd0056019813f220d004e87a8f59021a43c2007c03500cd002e2e48000801346b400040058b7e0002001c14d006e2bf2000c01900020014084812d0fd627ea000c005003204b43f580090d62003c000800501fe466c7d4801302120c0c0018137085a4ca498d4003803200541ef80030015004e0028109016602f4872874521c10006007800500320054000801300ee005c81240138002002435880050da219bc07440018002004c00280090d6203fc7d4921901d10006002800080270f8c007c0050032005400786d70036000c009803a803700b400780090d62006c1eb943d00ad006e002810900d60362007c019002a002435082308013003c004801b000a1b5c011804109e211b4973857880370014004868d010a006c48095ad000100260048005003204b43f889b480130024032801a80130014042802b0011006e00d802b004d00ee00280e8805b001400c8063002900ae0028019025a1faa013c005021241a43a2904e8047001400c812d1bdd006e0028019025a1c3a007c005003204b43f5811e800b003c0428733000a006400a803b0056018401388ff22464ef40ae801b0902002a00dc0230132006400a802d01ca375400d4027820a182c00c8015110a02446d280268057008c04c800f007602044249279032e21a441a80850e660014047800b005602dc6f88845121644c40ab80f102ba05f4016847701ca1e2c3d08399021d00ae399800f000a02140408849011e002c434802b02ae002c0118099007649e40cb8203010a006400a80f102ba024c1de817d005a039410f9485025e01c423b8fd90f160e6491d408f80320054228872b020246040ab402b801e00ec040884910d2080c0428733000a023c0138093018a03c4015408f8046026493c819707b205740be802d08ee03943c58157222a0e0c33540818e66001441e91271be245446dd80b7004e1bac0ab92b1043e04144549485200500ae01181f5003204b4081802b03760412007c019001e0054001800b0102006e17b802a801f006c00740818036003c032d30900c901c604780d3025d01960358019025a01940308163018a00640968027029e511c08140658032056a00dc019002a006c009830b0055006e22e8071083e020400d890b1106019422f401b80e20064096801b020a182c0b1947c803702140388019025a005400d8da50121021600c812d012e1fc404282092901025e0428019002a1204a428209012e087c7ff4097810a0f82048c02b271a0412042c019002a004c0748019002a004c00c8015090202ea03fc8d3001a4ae2038c019018101ae00c80e68047008c04b4035808a00d2017cda320aa14b200cc02f00d605740308019016a030c06580c700d702d49de80b500d610c4089861915de06e49e7811a80d70574772808500fe0294013854f003202d4052862b15de3a7c1af84b100d6038c4ce8071023501ae05a86192286052400c80a5096218ac399800500d616ac2b585c103ae02fc41c86c111f202443c587770f65024608980a30b5246e408d4085803203ac180800a8103084c011820a80ff0f241de81b480d74ef404080c4806f01fc0a68b04806b012c09a402d88964a7a012c0791e3e0a1c796402380d6008c04294f9005a00dc40e8061002a0314066809101be009404d803502c5026e00a81510ba2020c6e78f6f01723c3a042c02d00d6032400a406b805a008c40e8061002a03c406280cb0031008e0168015013a00b400a800f00d600b40428015006e009c00c811700c256340818617087a008a042c02d002a00bc062402d8456383c058802d02860184042800f0206166404d8026810b383c0a1815d01ba0212043c799010e001a0a8c16900c103a60748108829b05340a88d6a82e705cc7a34121a192433c0908f5482e742bc09090b082d714742b3415f9e52048481b414b9e4a0494813413b827e3cba08ec13d1e5904667dc8fbb021a3c4a087c3d100f2075207ec13b1ae903e626f856b01f212d2079c15f1e5102fe08e80bf205a045481d40bf827a048c81340bb8176046417b814a8037018400d81570205006e00d80be8137580401b401b8206) (q (ReplayFast.packedGroup 6 0x472002c00b00ae0004050800300763c940078ee5000a1b5c006400f87c608e4791400580ae002c00080a100063c94002800d9e5a04f4079400580ae002c00080a11e52000c02b800b000202840028037007a009c46986af0ea2369c36a868d0109001e03c80c48007002c02b80c500f2015c005800101423614000855b0ad601ac030800b045e0044003800b00d600040078afd00ae0284001800500320094006850d1e19003e000855b0ad601ac030800b045e004402b80a1001a003c0918f2d005258ea008c03703f6485c51a860100965452007c55b006e361479385231e22001e0258006801b015c005800101423ca2001c00b00ae000405080c500063ca436b808302aa4112003c55b006e4b7430040018046015c002800b00d6005c000808f00f6001c2928757003e01c4a31801d0029001e099813100de0a9a000c00b00021b5c00380be8003001c005806b002e015c000813502e2010c0424001800e0004006802b00cd0036005806b0046000488b8528800301ac01680070002002c02b80c5001e0034018957507c601f401f92cb1fde09bc853400d801600dc007806b015e17dc0038001002e004c0068011007e012402f92370d6202a2009cee500d6445c057801701c2004c90c8f39005e04a4054401380d61a3436a86b11e7204a40b982791e51003e003800b017d001e000800b00d6005c1178057018a008c00280370ad2156c2b5916f006a4ae424b8171003618040578045000e00b41f1807d0042437406d901a800f002c035801700ae00d40b885690ad645bc11780370046156c24b801b0c0202bc02292b90002031400381330a5a4a2c01c83e300fa044404a400780d6002c0094001801601ac00b822f0046015c00280370066003c2b4855b0ad645bc01a92b9092e006c30080af000201140038041002704a42908013003d001e0168006808b3b9499780e0800f03141f1807d000d010602b800b00d6005c0078133006a027c0368497006645bc00d80010cb614b432c80390fda1cc40b3804e8073196c32c80690e6100062ad800b045e00dc0008126801f00cc005806b00ae003c01c8129013e01bc0208f390dad010604f806f017d00e6005806b002e00140998041011e149400980388083002c01e400f8066002c00280d1007e003c047803d8296045409f8f26801f002c0358017001a0044002800f0026056401cc757003d00ce005805702e200d409a804300d6005c042403187c601f40904007806a4ae424b8021000e406c091879f21a100ae0948080804b00947978125208d0096012903c8053012c95c4025804a00a409d8f5c8053009409f9046804b40bc8b7806300f601fc139400180de0114000402380c201aa00dc1fb07fa103c24682c91ea1004e00e801b026a04cc05580130ad6157c2b6806700ea017a009c00500ae04d409980ab003a006c3e0909d01c23d4401a800f096a149401886590cc61ae4032808b009a03b43888013019e08fca39803d01f900061d28000803f007c296813300de01842978131015e00fc01480ef002e008c0708025018a01040f281df096a051cb1a83850cb20fe444c4025826604c401f852d00de06f404f4023803e14b4099806f00c214bc09880af007e00a40b080d6803f03ec07a801f0056008c02b86d7017e00d401280d701c1009604f8134804700ac07d8061004608bc28f80250a46371c02d8031008201ec09c91ba806301cc06240258056008c11785fb0066008c11785fb011203ec07a802900ae054c062803101aa01240124031806a005c028402b803e03ec94280f501f604d4023802902c2038200fc0f501f6008c00b822f11160044014802b003e0504291856b0159007e00b80fb0056004400f80f50052222c011822f006201dc05680338aa6148a018c55303d24a32015c129059601dc07b401180220aa200fc0fb111603d40118017045e00a40a28523003e1b5c033807700ae0094062401f82520b2c9638077017d005e00f802b001200c4049801701223cac05f4031803e00ac00486eb000600c479588250b3a01643d340318012007c0018057014240dc794812b0351007e004800500331d4401880bf0012006401880c50dd617fc0198751005a00ac0308023045e15ac03b92a30d22450453980930ad2156c0db963b0c021b8438a816f003e00e41c6816480630024011802b006600642cb822f006203b491d80528063002401580190ea23cac35e88168057002402a8009000a08bc004802300561d440198097010e1bac2ff80bf00f6014c053806f135e00c402e852302620b148dd405d8aa600a402191ba80a71bac2ff813301f6148c029855300ba26ba043c1bd012e1bac01585ff0e9a00cc3a8802d00120184011822f017e021c04680050b2601ec4ca82ef0142046c04e408d80561d4404b8009017e01d411780230dd617fc0de85230b361574003808d014203ca046c1bd011a026c816408d827a04fc0508f2c810f02fc114809908b2115c0468086813b2a7c5618a431599026695e84af00a5025e375802b0bfe00cc3a8802d00120184011822f0ad601dc348914114e6024c90b8057000a15a42ad963b018a164c30086e10e2a0464043816f003e2a6c23d814f013a2a845698a4315ad00ae004802b013229cc0498003012e3f3a04ed20d045102660158091017d) (ReplayFast.packedGroup 0 0x480570016001c02b800b000202840018f25000a01ac0168f290dae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37002 : (runProg 6 (evenMask 217) (s37002,get4 s37002 0) p37002).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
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
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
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
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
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
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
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
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h24 h60 h63 h64 h80 h84 h88 h102 h103 h104 h106 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37002 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3325,(R (R Z7413 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4464,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),Z5231,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),Z6184,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u20 Z158 20),Z3618,Z7513,(R u20 Z158 20)⟩,⟨(R u20 Z999 20),Z4741,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5479 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),Z6424,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3874,(R (R Z7802 u64 64) u104 104),(R u103 Z336 103)⟩,⟨(R u24 (R u20 Z1207 20) 24),(R (R Z4893 u63 63) u127 127),(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨(R u45 Z1879 45),(R (R Z5652 u63 63) u127 127),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2764,(R Z6672 u64 64),Z2764,Z2764⟩⟩,⟨⟨Z521,Z4152,Z521,Z521⟩,⟨Z1385,Z5090,Z1385,Z1385⟩,⟨Z2197,Z5954,Z2197,Z2197⟩,⟨(R u106 Z2989 106),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3384,(R (R Z7441 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z748 u16 16),Z4531,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1505 29),(R Z5268 u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2386 45),(R (R Z6308 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z192 u84 84),Z3672,(R Z7565 u64 64),(R Z192 u84 84)⟩,⟨(R u93 Z1076 93),Z4771,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1788 u39 39),(R Z5523 u102 102),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2586 49),Z6512,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u24 Z365 24),Z4012,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u29 Z1255 29),Z4935,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2019 103),(R Z5708 u102 102),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2810 u39 39),(R (R Z6780 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z548,(R Z4220 u102 102),Z548,Z548⟩,⟨Z1409,Z5121,Z1409,Z1409⟩,⟨Z2237,Z6004,Z2237,Z2237⟩,⟨(R u60 Z3055 60),Z7085,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3455,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z63 65)⟩,⟨(R u20 Z894 20),(R (R Z4587 u63 63) u127 127),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1553,(R Z5422 u102 102),Z1553,Z1553⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6328 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z263,Z3758,Z7618,Z263⟩,⟨Z1138,Z4814,Z1138,Z1138⟩,⟨Z1823,(R (R Z5576 u63 63) u127 127),Z1823,Z1823⟩,⟨Z2628,Z6560,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z441 65),Z4063,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1329,Z4997,Z1329,Z1329⟩,⟨Z2047,Z5748,Z2047,Z2047⟩,⟨Z2852,Z6807,Z2852,Z2852⟩⟩,⟨⟨Z568,Z4353,Z568,Z568⟩,⟨Z1425,(R (R Z5147 u63 63) u127 127),Z1425,Z1425⟩,⟨(R u106 Z2270 106),Z6046,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7208,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3560,(R (R Z7476 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z980,Z4703,Z980,Z980⟩,⟨Z1639,Z5450,Z1639,Z1639⟩,⟨(R u113 Z2510 113),Z6364,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3818,(R (R Z7711 u64 64) u104 104),(R Z298 u102 102)⟩,⟨Z1187,Z4849,Z1187,Z1187⟩,⟨Z1847,(R Z5608 u102 102),Z1847,Z1847⟩,⟨(R u113 Z2713 113),(R Z6618 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u106 Z492 106),Z4116,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1352,Z5045,Z1352,Z1352⟩,⟨(R u106 Z2171 106),(R Z5803 u102 102),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u49 Z2902 49),Z6863,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z601,(R Z4388 u102 102),Z601,Z601⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5186 u63 63) u127 127),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2307 45),Z6094,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3209,(R Z7352 u64 64),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3331,(R (R Z7418 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R Z694 u16 16),Z4469,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1493 93),Z5245,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),(R (R Z6234 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z163,Z3633,Z7520,Z163⟩,⟨(R u20 Z1003 20),(R (R Z4750 u63 63) u127 127),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1735,Z5497,Z1735,Z1735⟩,⟨(R u113 Z2550 113),Z6432,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z343,Z3878,(R (R Z7807 u64 64) u104 104),Z343⟩,⟨(R u24 Z1211 24),Z4904,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z1936,Z5661,Z1936,Z1936⟩,⟨Z2775,(R Z6708 u64 64),Z2775,Z2775⟩⟩,⟨⟨Z529,Z4176,Z529,Z529⟩,⟨Z1391,Z5098,Z1391,Z1391⟩,⟨Z2209,Z5974,Z2209,Z2209⟩,⟨(R Z2994 u124 124),(R Z7009 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3413,(R (R (R Z7445 u16 16) u80 80) u104 104),(R u65 Z34 65)⟩,⟨(R Z773 u80 80),Z4546,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1509 29),Z5275,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2412 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3690,Z7582,(R u1 Z207 1)⟩,⟨Z1091,Z4782,Z1091,Z1091⟩,⟨(R u103 Z1797 103),(R Z5533 u102 102),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2591 49),(R Z6530 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z380,Z4031,Z380,Z380⟩,⟨(R u93 Z1287 93),(R Z4957 u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5715,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2820,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2820,Z2820⟩⟩,⟨⟨Z555,(R (R Z4251 u63 63) u127 127),Z555,Z555⟩,⟨Z1413,Z5127,Z1413,Z1413⟩,⟨Z2241,Z6016,Z2241,Z2241⟩,⟨(R u60 Z3062 60),Z7093,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3462,(R (R (R Z7464 u16 16) u80 80) u104 104),(R u65 Z67 65)⟩,⟨Z928,(R Z4603 u102 102),Z928,Z928⟩,⟨(R u29 Z1564 29),(R (R Z5430 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2484 u80 80),(R (R Z6336 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z270,Z3762,(R Z7689 u104 104),Z270⟩,⟨(R Z1143 u88 88),Z4820,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1828,(R (R Z5583 u63 63) u127 127),Z1828,Z1828⟩,⟨(R u60 (R u20 Z2648 20) 60),(R Z6572 u104 104),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z459,Z4071,Z459,Z459⟩,⟨Z1336,Z5008,Z1336,Z1336⟩,⟨(R Z2053 u39 39),(R Z5759 u102 102),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2861 u64 64),Z6811,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z575,Z4363,Z575,Z575⟩,⟨(R u60 Z1429 60),Z5155,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u106 Z2279 106),Z6062,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3179 u64 64),(R (R Z7293 u16 16) u80 80),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3574,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z115 65)⟩,⟨(R Z985 u84 84),Z4716,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1655 u80 80),(R Z5455 u102 102),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2514 113),Z6380,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z314,Z3829,(R Z7732 u64 64),Z314⟩,⟨Z1193,(R (R Z4858 u63 63) u127 127),Z1193,Z1193⟩,⟨Z1854,(R Z5619 u102 102),Z1854,Z1854⟩,⟨Z2731,(R (R Z6626 u64 64) u104 104),Z2731,Z2731⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4120 u63 63) u127 127),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1356,Z5052,Z1356,Z1356⟩,⟨(R u106 Z2176 106),(R (R (R Z5810 u63 63) u102 102) u127 127),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u113 Z2934 113),(R Z6873 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z611,Z4414,Z611,Z611⟩,⟨(R u29 Z1471 29),Z5208,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2315 109),Z6120,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3310,(R (R Z7400 u16 16) u80 80),Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3339,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z21 65)⟩,⟨(R Z719 u80 80),Z4507,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1497 93),Z5253,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6270,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨Z178,Z3642,Z7533,Z178⟩,⟨(R u24 (R u20 Z1007 20) 24),Z4757,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨(R u106 Z1753 106),(R (R Z5502 u63 63) u127 127),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2554 113),Z6494,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z347,Z3974,Z7833,Z347⟩,⟨(R u24 Z1215 24),Z4915,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z1945,Z5667,Z1945,Z1945⟩,⟨(R Z2783 u102 102),(R (R Z6733 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z539,(R (R Z4187 u63 63) u127 127),Z539,Z539⟩,⟨Z1396,Z5103,Z1396,Z1396⟩,⟨Z2217,Z5986,Z2217,Z2217⟩,⟨Z3041,(R (R Z7068 u16 16) u80 80),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3424,(R (R Z7450 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4550 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1529 93),Z5303,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2435,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z232 65),Z3719,(R Z7597 u104 104),(R u65 Z232 65)⟩,⟨(R u24 Z1107 24),Z4801,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u103 Z1809 103),(R Z5542 u102 102),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2605 113),(R Z6540 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4044,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1304,Z4975,Z1304,Z1304⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z5721 u102 102),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R Z2835 u127 127),(R (R Z6789 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z559,Z4317,Z559,Z559⟩,⟨(R u60 Z1417 60),Z5136,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2249,(R Z6026 u64 64),Z2249,Z2249⟩,⟨(R u60 Z3072 60),(R Z7187 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3489,(R (R Z7468 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R Z933 u84 84),(R Z4616 u102 102),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1581 93),Z5437,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2490 49),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z284,Z3773,Z7702,Z284⟩,⟨(R Z1147 u88 88),Z4826,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1832,Z5593,Z1832,Z1832⟩,⟨(R (R Z2676 u84 84) u124 124),Z6584,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z476,(R Z4087 u102 102),Z476,Z476⟩,⟨Z1343,Z5015,Z1343,Z1343⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z5778 u63 63) u127 127),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2877,Z6829,Z2877,Z2877⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4367 u63 63) u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u60 (R u20 Z1433 20) 60),(R Z5163 u102 102),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R Z2293 u124 124),(R Z6072 u104 104),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3183,(R (R Z7305 u16 16) u80 80),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3589,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z125 65)⟩,⟨(R u20 Z991 20),(R (R Z4730 u63 63) u127 127),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1659,Z5462,Z1659,Z1659⟩,⟨(R u113 Z2518 113),(R Z6398 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z328,Z3859,(R Z7746 u104 104),Z328⟩,⟨(R Z1198 u88 88),Z4866,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1864,(R (R (R Z5624 u63 63) u102 102) u127 127),Z1864,Z1864⟩,⟨Z2748,Z6644,Z2748,Z2748⟩⟩,⟨⟨Z502,Z4132,Z502,Z502⟩,⟨Z1360,Z5062,Z1360,Z1360⟩,⟨(R u106 Z2182 106),Z5855,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u60 Z2947 60),(R (R Z6932 u16 16) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z615,(R (R Z4419 u63 63) u127 127),Z615,Z615⟩,⟨(R u29 Z1476 29),Z5216,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2319 109),Z6146,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3314 u127 127),(R (R Z7404 u16 16) u80 80),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3372,(R (R Z7437 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z724,(R Z4517 u102 102),Z724,Z724⟩,⟨(R u29 Z1501 29),Z5262,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R Z6296 u16 16) u80 80),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3651,Z7546,(R Z188 u84 84)⟩,⟨(R u29 Z1044 29),Z4766,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1765,Z5515,Z1765,Z1765⟩,⟨(R u113 Z2558 113),(R Z6504 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z357,Z3992,Z357,Z357⟩,⟨(R u24 (R u20 Z1219 20) 24),Z4922,(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨Z1949,(R (R Z5697 u63 63) u127 127),Z1949,Z1949⟩,⟨Z2787,Z6766,Z2787,Z2787⟩⟩,⟨⟨Z544,Z4198,Z544,Z544⟩,⟨Z1405,Z5109,Z1405,Z1405⟩,⟨Z2225,Z5996,Z2225,Z2225⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7075 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3439,(R (R Z7454 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4567,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1533 93),Z5418,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2457 u16 16),(R (R Z6323 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z249,Z3735,(R (R Z7611 u64 64) u104 104),Z249⟩,⟨Z1120,Z4807,Z1120,Z1120⟩,⟨Z1819,(R Z5555 u102 102),Z1819,Z1819⟩,⟨(R u113 Z2615 113),Z6548,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4048 u63 63) u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1321,(R Z4982 u102 102),Z1321,Z1321⟩,⟨Z2043,Z5741,Z2043,Z2043⟩,⟨(R u24 Z2844 24),Z6799,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z563,Z4332,Z563,Z563⟩,⟨(R u20 Z1421 20),Z5142,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2260,Z6038,Z2260,Z2260⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R (R Z7194 u16 16) u80 80) u104 104),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3503,(R (R Z7472 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z953,Z4676,Z953,Z953⟩,⟨(R u93 Z1593 93),(R (R Z5442 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),Z6352,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z294,Z3811,(R Z7707 u104 104),Z294⟩,⟨(R u24 Z1155 24),(R (R Z4837 u63 63) u127 127),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1838,Z5602,Z1838,Z1838⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z6608 u104 104),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z486,Z4104,Z486,Z486⟩,⟨Z1347,(R Z5027 u102 102),Z1347,Z1347⟩,⟨(R u109 Z2128 109),Z5784,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2890 u88 88) u104 104),Z6846,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z593,Z4381,Z593,Z593⟩,⟨Z1451,Z5181,Z1451,Z1451⟩,⟨(R u45 Z2303 45),Z6080,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3199,Z7321,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,Z7495,(R u65 Z129 65)⟩,⟨(R u24 (R u20 Z995 20) 24),Z4737,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5472 u63 63) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,Z6412,Z2522,Z2522⟩⟩,⟨⟨Z332,Z3864,(R (R Z7775 u64 64) u104 104),Z332⟩,⟨(R u24 Z1203 24),(R Z4872 u102 102),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1868,Z5645,Z1868,Z1868⟩,⟨Z2754,Z6660,Z2754,Z2754⟩⟩,⟨⟨Z506,Z4143,Z506,Z506⟩,⟨Z1381,Z5071,Z1381,Z1381⟩,⟨(R u106 Z2186 106),Z5864,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u60 Z2961 60),(R (R Z6939 u16 16) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4452,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1485 93),Z5222,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),(R (R Z6173 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3318,(R (R Z7408 u16 16) u80 80),Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3326,(R (R (R Z7415 u16 16) u80 80) u104 104),(R u1 Z4 1)⟩,⟨Z671,(R (R Z4466 u63 63) u127 127),Z671,Z671⟩,⟨(R u93 Z1490 93),Z5233,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,(R Z6202 u104 104),Z2329,Z2329⟩⟩,⟨⟨Z159,Z3619,Z7515,Z159⟩,⟨(R u24 (R u20 Z1000 20) 24),(R Z4742 u102 102),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1712,(R (R (R Z5480 u63 63) u102 102) u127 127),Z1712,Z1712⟩,⟨(R u49 Z2530 49),Z6426,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z340,Z3875,(R Z7803 u104 104),Z340⟩,⟨(R u24 (R u20 Z1208 20) 24),(R (R Z4897 u63 63) u127 127),(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5653,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2769,Z6680,Z2769,Z2769⟩⟩,⟨⟨Z522,(R Z4156 u102 102),Z522,Z522⟩,⟨Z1388,Z5091,Z1388,Z1388⟩,⟨Z2198,Z5966,Z2198,Z2198⟩,⟨Z2990,Z6956,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3385,(R (R Z7442 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z750,Z4535,Z750,Z750⟩,⟨(R u29 Z1506 29),Z5271,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2395 45),(R (R Z6309 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z193 u84 84),Z3675,(R Z7566 u64 64),(R Z193 u84 84)⟩,⟨(R u93 Z1077 93),Z4772,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1789,Z5527,Z1789,Z1789⟩,⟨(R u49 Z2587 49),Z6518,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z366,(R Z4016 u102 102),Z366,Z366⟩,⟨Z1278,(R (R Z4936 u63 63) u127 127),Z1278,Z1278⟩,⟨(R u103 Z2021 103),Z5711,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2816 103),(R (R Z6782 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z550,Z4235,Z550,Z550⟩,⟨Z1410,Z5122,Z1410,Z1410⟩,⟨Z2238,Z6006,Z2238,Z2238⟩,⟨(R u60 Z3056 60),Z7086,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3456,(R (R (R Z7461 u16 16) u80 80) u104 104),(R u65 Z64 65)⟩,⟨Z908,(R (R Z4588 u63 63) u127 127),Z908,Z908⟩,⟨(R u29 Z1554 29),Z5425,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2467,(R (R Z6330 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨Z264,Z3759,(R Z7622 u64 64),Z264⟩,⟨Z1139,Z4815,Z1139,Z1139⟩,⟨Z1824,Z5577,Z1824,Z1824⟩,⟨(R u60 (R u20 Z2637 20) 60),Z6562,(R u60 (R u20 Z2637 20) 60),(R u60 (R u20 Z2637 20) 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4064,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1330,(R (R Z5001 u63 63) u127 127),Z1330,Z1330⟩,⟨Z2048,(R (R Z5749 u63 63) u127 127),Z2048,Z2048⟩,⟨(R u24 Z2853 24),Z6808,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z569,Z4356,Z569,Z569⟩,⟨(R u60 Z1426 60),(R Z5148 u102 102),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u106 Z2272 106),Z6050,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7247 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3564,(R (R Z7477 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z981,(R (R Z4707 u63 63) u127 127),Z981,Z981⟩,⟨Z1645,Z5452,Z1645,Z1645⟩,⟨(R u113 Z2511 113),Z6366,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z299 u102 102),Z3821,(R Z7722 u64 64),(R Z299 u102 102)⟩,⟨Z1190,(R Z4850 u102 102),Z1190,Z1190⟩,⟨Z1848,Z5612,Z1848,Z1848⟩,⟨(R u113 Z2714 113),(R Z6620 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4117 u63 63) u127 127),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1353,(R (R Z5046 u63 63) u127 127),Z1353,Z1353⟩,⟨(R u106 Z2173 106),(R (R (R Z5806 u63 63) u102 102) u127 127),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u113 Z2921 113),(R Z6868 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z605,Z4398,Z605,Z605⟩,⟨(R (R Z1465 u84 84) u124 124),Z5188,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2312 45),Z6096,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3304,(R Z7371 u104 104),Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3333,(R (R Z7419 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z695 u16 16),Z4471,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z5246 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2337 45),(R (R Z6236 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z172,Z3635,Z7522,Z172⟩,⟨(R u20 Z1004 20),Z4751,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1736 u42 42),(R (R Z5498 u63 63) u127 127),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2551 113),Z6436,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3879,(R Z7808 u104 104),(R u103 Z344 103)⟩,⟨(R u24 (R u20 Z1212 20) 24),Z4907,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z1937,(R (R Z5662 u63 63) u127 127),Z1937,Z1937⟩,⟨Z2778,(R Z6710 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z530,Z4182,Z530,Z530⟩,⟨Z1393,Z5100,Z1393,Z1393⟩,⟨Z2210,Z5976,Z2210,Z2210⟩,⟨Z2999,(R Z7011 u104 104),Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z35,Z3417,(R (R Z7446 u16 16) u80 80),Z35⟩,⟨(R Z774 u80 80),Z4547,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1510 29),(R (R Z5276 u63 63) u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6314 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3691,Z7586,(R u65 Z221 65)⟩,⟨Z1095,(R (R Z4783 u63 63) u127 127),Z1095,Z1095⟩,⟨(R u103 Z1798 103),Z5536,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2602 113),Z6534,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4032,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1292 93),Z4960,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z5716 u63 63) u127 127),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2823 103),(R (R Z6786 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z556,(R (R Z4252 u63 63) u127 127),Z556,Z556⟩,⟨Z1414,Z5128,Z1414,Z1414⟩,⟨Z2242,Z6020,Z2242,Z2242⟩,⟨(R u60 Z3066 60),Z7126,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3463,(R (R (R Z7465 u16 16) u80 80) u104 104),(R u65 Z68 65)⟩,⟨(R Z930 u84 84),(R Z4604 u102 102),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1565 29),Z5431,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6342 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z275,Z3763,Z7691,Z275⟩,⟨(R Z1144 u88 88),Z4821,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1829,(R (R Z5586 u63 63) u127 127),Z1829,Z1829⟩,⟨Z2660,Z6576,Z2660,Z2660⟩⟩,⟨⟨Z460,Z4072,Z460,Z460⟩,⟨Z1337,Z5010,Z1337,Z1337⟩,⟨(R Z2055 u39 39),(R (R (R Z5760 u63 63) u102 102) u127 127),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2867,Z6813,Z2867,Z2867⟩⟩,⟨⟨Z579,Z4364,Z579,Z579⟩,⟨(R u20 Z1430 20),(R (R Z5156 u63 63) u127 127),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u106 Z2281 106),Z6064,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R Z3180 u64 64),(R (R Z7296 u16 16) u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,(R (R Z7484 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R Z986 u84 84),(R (R Z4718 u63 63) u127 127),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5458,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),Z6382,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z317,Z3830,Z7734,Z317⟩,⟨(R Z1195 u88 88),(R Z4859 u102 102),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1858,(R Z5620 u102 102),Z1858,Z1858⟩,⟨Z2734,(R (R Z6628 u64 64) u104 104),Z2734,Z2734⟩⟩,⟨⟨Z499,Z4123,Z499,Z499⟩,⟨Z1357,(R (R Z5053 u63 63) u127 127),Z1357,Z1357⟩,⟨(R u106 Z2177 106),(R (R (R Z5813 u63 63) u102 102) u127 127),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u113 Z2939 113),(R Z6883 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z612 u80 80),Z4416,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1472 29),Z5209,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2316 109),Z6126,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3311 u124 124) u127 127),(R (R Z7401 u16 16) u80 80),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3351,(R (R Z7434 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z720 u80 80),(R (R Z4510 u63 63) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1498 93),(R (R Z5257 u63 63) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2358 109),Z6286,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z180,Z3644,Z7536,Z180⟩,⟨(R u24 (R u20 Z1008 20) 24),Z4758,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1754,Z5504,Z1754,Z1754⟩,⟨(R u113 Z2555 113),Z6496,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z353,Z3976,(R Z7842 u64 64),Z353⟩,⟨(R u24 Z1216 24),Z4917,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z1946,(R (R Z5671 u63 63) u127 127),Z1946,Z1946⟩,⟨(R Z2784 u102 102),(R (R Z6749 u16 16) u80 80),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z541,(R (R Z4188 u63 63) u127 127),Z541,Z541⟩,⟨Z1400,Z5104,Z1400,Z1400⟩,⟨Z2220,Z5988,Z2220,Z2220⟩,⟨Z3045,(R (R Z7069 u16 16) u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3427,(R (R Z7451 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4551 u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1530 93),(R (R Z5306 u63 63) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2440,(R (R (R Z6320 u16 16) u80 80) u104 104),Z2440,Z2440⟩⟩,⟨⟨(R u65 Z233 65),Z3722,(R Z7605 u104 104),(R u65 Z233 65)⟩,⟨(R u24 Z1108 24),Z4802,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u103 Z1810 103),Z5545,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2612 113),Z6542,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4045 u63 63) u127 127),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1307,(R (R Z4978 u63 63) u127 127),Z1307,Z1307⟩,⟨(R u103 Z2029 103),(R Z5723 u102 102),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2840,(R (R Z6790 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z560,Z4318,Z560,Z560⟩,⟨(R u20 Z1418 20),(R (R Z5137 u63 63) u127 127),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u60 Z2250 60),(R Z6028 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7188 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3495,(R (R Z7469 u16 16) u80 80),Z87⟩,⟨Z934,(R (R (R Z4618 u63 63) u102 102) u127 127),Z934,Z934⟩,⟨(R u93 Z1582 93),Z5438,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2495 49),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z285,Z3774,Z7703,Z285⟩,⟨Z1148,Z4827,Z1148,Z1148⟩,⟨Z1834,(R (R Z5597 u63 63) u127 127),Z1834,Z1834⟩,⟨(R Z2677 u84 84),(R Z6600 u64 64),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4088 u102 102),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1344,Z5017,Z1344,Z1344⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5779,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R Z2887 u104 104),Z6830,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4368 u63 63) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1440,(R (R (R Z5164 u63 63) u102 102) u127 127),Z1440,Z1440⟩,⟨(R u45 Z2297 45),Z6074,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3195,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3591,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z126 65)⟩,⟨(R u20 Z992 20),(R (R Z4731 u63 63) u127 127),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5463 u63 63) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),Z6406,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z329,Z3860,(R (R Z7747 u64 64) u104 104),Z329⟩,⟨(R Z1199 u88 88),(R (R Z4867 u63 63) u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1865 u104 104),Z5638,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2749,Z6648,Z2749,Z2749⟩⟩,⟨⟨(R u106 Z503 106),Z4134,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1363,Z5063,Z1363,Z1363⟩,⟨(R u106 Z2183 106),(R (R Z5856 u63 63) u127 127),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u60 Z2950 60),(R (R Z6933 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4420 u63 63) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1477 29),Z5217,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2320 109),Z6148,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7405 u16 16) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3373,(R (R Z7438 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z745 u16 16),(R Z4519 u102 102),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1502 29),Z5264,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2365 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z189,Z3656,Z7550,Z189⟩,⟨(R u29 Z1056 29),(R (R Z4767 u63 63) u127 127),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1773,(R (R Z5520 u63 63) u127 127),Z1773,Z1773⟩,⟨Z2574,Z6507,Z2574,Z2574⟩⟩,⟨⟨(R u24 Z359 24),Z3994,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 (R u20 Z1220 20) 24),Z4927,(R u24 (R u20 Z1220 20) 24),(R u24 (R u20 Z1220 20) 24)⟩,⟨Z1950,(R (R Z5701 u63 63) u127 127),Z1950,Z1950⟩,⟨Z2791,Z6770,Z2791,Z2791⟩⟩,⟨⟨Z545,Z4211,Z545,Z545⟩,⟨Z1406,Z5113,Z1406,Z1406⟩,⟨Z2229,(R Z5998 u104 104),Z2229,Z2229⟩,⟨(R Z3049 u124 124),(R (R Z7078 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3451,(R (R Z7455 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4576,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1534 93),Z5419,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6324 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z256,Z3739,Z7612,Z256⟩,⟨Z1127,Z4809,Z1127,Z1127⟩,⟨Z1820,(R Z5557 u102 102),Z1820,Z1820⟩,⟨(R u113 Z2616 113),Z6550,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4052,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1323,Z4986,Z1323,Z1323⟩,⟨Z2044,(R (R Z5742 u63 63) u127 127),Z2044,Z2044⟩,⟨Z2846,Z6801,Z2846,Z2846⟩⟩,⟨⟨Z564,(R Z4334 u102 102),Z564,Z564⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5143,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u60 Z2261 60),(R (R Z6042 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7196 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3506,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u1 Z92 1)⟩,⟨Z954,(R (R Z4690 u63 63) u127 127),Z954,Z954⟩,⟨(R Z1604 u127 127),Z5443,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2507 113),Z6358,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3813,(R Z7708 u104 104),(R Z295 u102 102)⟩,⟨(R u24 Z1158 24),Z4838,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1839,Z5603,Z1839,Z1839⟩,⟨(R u49 Z2682 49),(R Z6610 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z488,Z4106,Z488,Z488⟩,⟨Z1348,(R (R (R Z5028 u63 63) u102 102) u127 127),Z1348,Z1348⟩,⟨(R u106 Z2164 106),(R (R Z5785 u63 63) u127 127),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6857 u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z594,Z4383,Z594,Z594⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5182 u63 63) u127 127),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2304 45),Z6082,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3206,Z7323,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,Z7496,(R u65 Z130 65)⟩,⟨(R u24 (R u20 Z996 20) 24),Z4738,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5475 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2523 49),Z6416,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3866,(R Z7798 u104 104),(R u103 Z333 103)⟩,⟨(R u24 Z1204 24),(R Z4874 u102 102),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z1869 u104 104),(R (R Z5646 u63 63) u127 127),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2755,Z6664,Z2755,Z2755⟩⟩,⟨⟨Z512,Z4146,Z512,Z512⟩,⟨Z1382,(R (R Z5072 u63 63) u127 127),Z1382,Z1382⟩,⟨(R u106 Z2187 106),(R (R Z5865 u63 63) u127 127),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u106 Z2978 106),(R (R Z6940 u16 16) u80 80),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4454,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1486 93),Z5224,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3319,(R (R Z7409 u16 16) u80 80),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3327,(R (R Z7416 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R Z692 u16 16),(R (R Z4467 u63 63) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z5234 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2331 45),Z6210,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u20 Z160 20),Z3620,Z7516,(R u20 Z160 20)⟩,⟨(R u24 (R u20 Z1001 20) 24),Z4745,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨(R Z1733 u42 42),Z5494,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2532 49),Z6428,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3876,(R Z7804 u104 104),(R u103 Z341 103)⟩,⟨(R u24 Z1209 24),(R (R Z4900 u63 63) u127 127),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5658,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2771,Z6694,Z2771,Z2771⟩⟩,⟨⟨Z524,Z4168,Z524,Z524⟩,⟨Z1389,(R Z5093 u102 102),Z1389,Z1389⟩,⟨Z2199,(R (R Z5970 u16 16) u80 80),Z2199,Z2199⟩,⟨(R u106 Z2991 106),(R Z6984 u104 104),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3390,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z31 65)⟩,⟨(R Z771 u80 80),Z4540,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1507 29),Z5272,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2409 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z194,Z3677,Z7578,Z194⟩,⟨(R u93 Z1082 93),Z4773,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1791 u39 39),(R (R Z5531 u63 63) u127 127),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2589 49),Z6524,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u24 Z369 24),Z4027,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u93 Z1281 93),Z4952,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2022 103),Z5712,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2817,(R (R Z6783 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z551,Z4247,Z551,Z551⟩,⟨Z1411,Z5123,Z1411,Z1411⟩,⟨Z2239,Z6008,Z2239,Z2239⟩,⟨(R u60 Z3060 60),Z7089,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3458,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u65 Z65 65)⟩,⟨Z926,(R Z4600 u102 102),Z926,Z926⟩,⟨(R u29 Z1555 29),Z5426,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2473,(R (R Z6332 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨Z265,Z3760,(R Z7631 u64 64),Z265⟩,⟨Z1140,Z4816,Z1140,Z1140⟩,⟨Z1825,(R (R Z5580 u63 63) u127 127),Z1825,Z1825⟩,⟨(R u60 Z2645 60),Z6564,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4066,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1333,(R Z5003 u102 102),Z1333,Z1333⟩,⟨Z2049,(R (R Z5752 u63 63) u127 127),Z2049,Z2049⟩,⟨(R u24 Z2856 24),Z6809,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z573,Z4361,Z573,Z573⟩,⟨(R u20 Z1427 20),Z5151,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2275,Z6052,Z2275,Z2275⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7266 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3566,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z103 1)⟩,⟨(R Z983 u84 84),(R (R Z4708 u63 63) u127 127),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5453 u63 63) u127 127),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2512 113),Z6368,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z300,Z3823,(R Z7726 u64 64),Z300⟩,⟨Z1191,Z4854,Z1191,Z1191⟩,⟨Z1852,Z5615,Z1852,Z1852⟩,⟨(R u113 Z2719 113),(R Z6622 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z496,(R (R Z4118 u63 63) u127 127),Z496,Z496⟩,⟨Z1354,Z5049,Z1354,Z1354⟩,⟨(R u106 Z2174 106),(R Z5807 u102 102),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u113 Z2928 113),Z6869,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z606,Z4402,Z606,Z606⟩,⟨(R u29 Z1468 29),(R (R Z5189 u63 63) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),(R Z6098 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3305,(R (R Z7376 u64 64) u104 104),Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3335,(R (R Z7420 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z696,(R Z4477 u102 102),Z696,Z696⟩,⟨(R u93 Z1495 93),Z5248,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2338 45),Z6238,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z174,Z3639,Z7524,Z174⟩,⟨(R u20 Z1005 20),Z4754,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1737 u42 42),Z5499,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2552 113),Z6438,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3881,(R (R Z7816 u64 64) u104 104),(R u103 Z345 103)⟩,⟨(R u24 (R u20 Z1213 20) 24),Z4910,(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨Z1940,(R Z5663 u102 102),Z1940,Z1940⟩,⟨(R Z2781 u102 102),(R (R Z6716 u16 16) u80 80),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z531,Z4184,Z531,Z531⟩,⟨Z1394,(R (R Z5101 u63 63) u127 127),Z1394,Z1394⟩,⟨Z2211,Z5978,Z2211,Z2211⟩,⟨(R u60 Z3007 60),(R (R Z7015 u64 64) u104 104),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3418,(R (R Z7447 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z776,Z4548,Z776,Z776⟩,⟨(R u93 Z1527 93),(R (R (R Z5284 u63 63) u102 102) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2421 109),(R (R Z6315 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3716,(R Z7587 u64 64),(R u65 Z226 65)⟩,⟨Z1101,Z4799,Z1101,Z1101⟩,⟨Z1800,Z5537,Z1800,Z1800⟩,⟨(R u113 Z2603 113),Z6536,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4036,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u93 Z1293 93),Z4962,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z5719 u102 102),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u103 Z2829 103),(R (R Z6787 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z557,Z4314,Z557,Z557⟩,⟨(R u20 Z1415 20),(R Z5129 u102 102),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2247,Z6022,Z2247,Z2247⟩,⟨(R u60 Z3067 60),(R Z7148 u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3465,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u65 Z69 65)⟩,⟨(R Z931 u84 84),(R Z4608 u102 102),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1567 29),Z5432,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6344 u16 16) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z276,Z3764,(R Z7696 u64 64),Z276⟩,⟨(R Z1145 u88 88),Z4824,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1830,Z5587,Z1830,Z1830⟩,⟨Z2666,Z6578,Z2666,Z2666⟩⟩,⟨⟨Z465,Z4080,Z465,Z465⟩,⟨Z1341,(R (R Z5011 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2083,Z5774,Z2083,Z2083⟩,⟨Z2868,Z6815,Z2868,Z2868⟩⟩,⟨⟨Z580,(R (R Z4365 u63 63) u127 127),Z580,Z580⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z5159 u102 102),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u106 Z2283 106),Z6066,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨(R Z3181 u64 64),(R (R Z7298 u16 16) u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3578,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z117 65)⟩,⟨Z988,(R (R Z4719 u63 63) u127 127),Z988,Z988⟩,⟨(R (R Z1657 u80 80) u88 88),Z5459,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),Z6386,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3854,(R Z7741 u104 104),(R Z323 u39 39)⟩,⟨(R Z1196 u88 88),Z4862,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1859,(R Z5621 u102 102),Z1859,Z1859⟩,⟨Z2737,Z6630,Z2737,Z2737⟩⟩,⟨⟨(R u106 Z500 106),Z4124,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1358,(R (R Z5056 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u106 Z2178 106),(R (R (R Z5816 u63 63) u102 102) u127 127),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2942,(R (R Z6886 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4417 u63 63) u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1473 29),Z5211,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2317 109),Z6130,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3312 u124 124) u127 127),(R (R Z7402 u16 16) u80 80),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3352,(R (R Z7435 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z721 u80 80),(R (R Z4511 u63 63) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1499 93),Z5258,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2359 109),(R Z6292 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z182,Z3645,Z7537,Z182⟩,⟨(R u20 Z1009 20),(R Z4759 u102 102),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u106 Z1758 106),(R (R Z5505 u63 63) u127 127),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2556 113),Z6500,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z354,Z3980,Z354,Z354⟩,⟨(R u24 Z1217 24),Z4919,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z1947,(R Z5675 u102 102),Z1947,Z1947⟩,⟨(R Z2785 u102 102),(R Z6763 u64 64),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z542,Z4194,Z542,Z542⟩,⟨Z1401,Z5105,Z1401,Z1401⟩,⟨Z2223,Z5990,Z2223,Z2223⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7071 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3433,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4552 u63 63) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1531 93),(R (R Z5309 u63 63) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2446,(R (R Z6321 u16 16) u80 80),Z2446,Z2446⟩⟩,⟨⟨Z244,Z3724,(R Z7606 u104 104),Z244⟩,⟨(R u24 Z1111 24),Z4803,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1815,Z5546,Z1815,Z1815⟩,⟨(R u113 Z2613 113),Z6544,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4046 u63 63) u127 127),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1311,Z4979,Z1311,Z1311⟩,⟨Z2041,(R (R (R Z5724 u63 63) u102 102) u127 127),Z2041,Z2041⟩,⟨Z2841,(R (R Z6791 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z561,Z4322,Z561,Z561⟩,⟨Z1419,Z5138,Z1419,Z1419⟩,⟨(R u60 Z2252 60),Z6032,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7191 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3496,(R (R Z7470 u16 16) u80 80),Z88⟩,⟨Z936,(R (R (R Z4619 u63 63) u102 102) u127 127),Z936,Z936⟩,⟨(R u93 Z1590 93),Z5439,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2498 49),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z287,Z3801,(R Z7704 u64 64),Z287⟩,⟨(R u24 Z1151 24),Z4828,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1835,Z5598,Z1835,Z1835⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6604 u104 104),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z483 u42 42),Z4099,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1345,(R (R Z5020 u63 63) u127 127),Z1345,Z1345⟩,⟨(R u109 Z2121 109),Z5781,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2888 u88 88),(R Z6831 u104 104),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z590 u16 16),Z4370,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1442,Z5178,Z1442,Z1442⟩,⟨(R u45 Z2298 45),Z6076,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3196,Z7310,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3595,Z7491,(R u65 Z127 65)⟩,⟨(R u20 Z993 20),(R (R Z4732 u63 63) u127 127),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5464 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2520 113),Z6408,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3861,Z7757,(R u103 Z330 103)⟩,⟨Z1200,(R Z4870 u102 102),Z1200,Z1200⟩,⟨(R Z1866 u104 104),(R (R Z5642 u63 63) u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2750,Z6656,Z2750,Z2750⟩⟩,⟨⟨(R u106 Z504 106),Z4136,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1370,(R Z5064 u102 102),Z1370,Z1370⟩,⟨(R u106 Z2184 106),(R (R Z5859 u63 63) u127 127),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u60 Z2957 60),(R (R Z6936 u16 16) u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z617 u80 80),Z4428,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1483 29),Z5218,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2321 109),Z6158,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3316 u124 124),(R (R Z7406 u16 16) u80 80),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3375,(R (R Z7439 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z746 u16 16),(R Z4520 u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1503 29),Z5266,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2382,(R (R Z6300 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨(R Z190 u84 84),Z3660,Z7552,(R Z190 u84 84)⟩,⟨(R u29 Z1057 29),Z4769,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1786 u39 39),Z5521,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2576 49),Z6508,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z360,Z4006,Z360,Z360⟩,⟨(R u24 Z1221 24),(R Z4928 u102 102),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u103 Z2015 103),(R (R Z5704 u63 63) u127 127),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R Z2808 u39 39) u63 63),(R Z6778 u64 64),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z546,Z4215,Z546,Z546⟩,⟨Z1407,(R (R Z5114 u63 63) u127 127),Z1407,Z1407⟩,⟨Z2235,(R Z6000 u104 104),Z2235,Z2235⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7080 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3452,(R (R Z7456 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4584,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1535 93),Z5420,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6326 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z261,Z3741,Z7616,Z261⟩,⟨Z1128,Z4811,Z1128,Z1128⟩,⟨Z1821,(R (R (R Z5558 u63 63) u102 102) u127 127),Z1821,Z1821⟩,⟨(R u113 Z2617 113),Z6552,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4055,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1327,(R (R Z4990 u63 63) u127 127),Z1327,Z1327⟩,⟨Z2045,Z5743,Z2045,Z2045⟩,⟨(R u24 Z2847 24),Z6803,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z565,(R Z4336 u102 102),Z565,Z565⟩,⟨(R u60 Z1423 60),Z5144,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2262 60),(R (R Z6043 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7200 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3531,(R (R Z7474 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z962,(R (R Z4691 u63 63) u127 127),Z962,Z962⟩,⟨Z1606,(R Z5445 u102 102),Z1606,Z1606⟩,⟨(R u113 Z2508 113),Z6360,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3816,(R Z7709 u104 104),(R Z296 u102 102)⟩,⟨Z1160,Z4847,Z1160,Z1160⟩,⟨Z1840,Z5606,Z1840,Z1840⟩,⟨Z2705,(R Z6612 u104 104),Z2705,Z2705⟩⟩,⟨⟨(R u106 Z489 106),Z4108,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1349,Z5042,Z1349,Z1349⟩,⟨(R u106 Z2165 106),(R (R Z5788 u63 63) u127 127),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6858 u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z599,(R Z4385 u102 102),Z599,Z599⟩,⟨(R Z1462 u124 124),Z5183,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2305 45),Z6086,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3207,Z7330,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z139,Z3615,Z7498,Z139⟩,⟨(R u20 Z997 20),Z4739,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5476 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2525 49),(R Z6418 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z334,Z3868,(R Z7799 u104 104),Z334⟩,⟨(R u24 Z1205 24),(R (R (R Z4875 u63 63) u102 102) u127 127),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z1870 u104 104),Z5648,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2757,Z6668,Z2757,Z2757⟩⟩,⟨⟨Z518,Z4148,Z518,Z518⟩,⟨Z1383,Z5088,Z1383,Z1383⟩,⟨(R u106 Z2188 106),(R (R Z5868 u63 63) u127 127),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2979,(R (R Z6941 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4462,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1487 93),(R Z5226 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),Z6178,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3320,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3328,(R (R Z7417 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R Z693 u16 16),(R (R Z4468 u63 63) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1492 93),(R Z5238 u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2332 45),Z6212,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u20 Z161 20),Z3632,Z7519,(R u20 Z161 20)⟩,⟨(R u24 (R u20 Z1002 20) 24),Z4749,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨(R Z1734 u42 42),Z5495,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2549 113),Z6430,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3877,(R Z7806 u104 104),(R u103 Z342 103)⟩,⟨(R u24 Z1210 24),(R (R Z4903 u63 63) u127 127),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1934,Z5659,Z1934,Z1934⟩,⟨Z2773,Z6704,Z2773,Z2773⟩⟩,⟨⟨Z525,Z4174,Z525,Z525⟩,⟨Z1390,Z5096,Z1390,Z1390⟩,⟨Z2203,(R (R Z5972 u16 16) u80 80),Z2203,Z2203⟩,⟨(R u106 Z2992 106),Z6998,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3412,(R (R Z7444 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z772 u80 80),Z4545,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1508 29),Z5273,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6311 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3689,(R Z7580 u104 104),(R u1 Z195 1)⟩,⟨(R u93 Z1083 93),(R Z4775 u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1796 103),Z5532,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2590 49),Z6528,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u24 Z372 24),Z4028,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u93 Z1286 93),Z4955,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2023 103),Z5713,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2819 103),(R (R Z6784 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z554,(R (R Z4250 u63 63) u127 127),Z554,Z554⟩,⟨Z1412,(R (R Z5126 u63 63) u127 127),Z1412,Z1412⟩,⟨Z2240,Z6012,Z2240,Z2240⟩,⟨(R u60 Z3061 60),Z7092,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3460,(R (R (R Z7463 u16 16) u80 80) u104 104),(R u65 Z66 65)⟩,⟨Z927,(R Z4602 u102 102),Z927,Z927⟩,⟨(R u29 Z1556 29),Z5427,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6334 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z267,Z3761,(R Z7632 u64 64),Z267⟩,⟨(R Z1142 u88 88),(R Z4817 u102 102),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1826,Z5582,Z1826,Z1826⟩,⟨(R u60 (R u20 Z2646 20) 60),(R Z6566 u64 64),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨Z455,Z4070,Z455,Z455⟩,⟨Z1335,Z5007,Z1335,Z1335⟩,⟨Z2050,(R Z5757 u102 102),Z2050,Z2050⟩,⟨(R u24 Z2859 24),(R Z6810 u104 104),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z574,Z4362,Z574,Z574⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5152,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2277,Z6058,Z2277,Z2277⟩,⟨Z3158,(R Z7291 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,(R (R Z7481 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R Z984 u84 84),Z4714,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1654 u88 88),Z5454,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2513 113),Z6378,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z308,Z3825,(R Z7731 u64 64),Z308⟩,⟨Z1192,Z4857,Z1192,Z1192⟩,⟨Z1853,(R (R Z5616 u63 63) u127 127),Z1853,Z1853⟩,⟨(R u113 Z2720 113),(R Z6624 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z497,(R (R Z4119 u63 63) u127 127),Z497,Z497⟩,⟨Z1355,(R (R Z5050 u63 63) u127 127),Z1355,Z1355⟩,⟨(R u106 Z2175 106),(R Z5809 u102 102),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u113 Z2933 113),Z6872,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z607,Z4406,Z607,Z607⟩,⟨(R u29 Z1469 29),(R (R Z5192 u63 63) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2314 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3306,(R (R Z7398 u16 16) u80 80),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3337,(R (R Z7421 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z718 u80 80),Z4491,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1496 93),(R Z5249 u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2339 45),Z6254,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z176,Z3641,Z7532,Z176⟩,⟨(R u24 (R u20 Z1006 20) 24),Z4755,(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨(R u106 Z1752 106),Z5501,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2553 113),(R Z6448 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z346 103),(R Z3938 u102 102),(R (R Z7817 u64 64) u104 104),(R u103 Z346 103)⟩,⟨(R u24 (R u20 Z1214 20) 24),(R Z4912 u102 102),(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨Z1943,Z5666,Z1943,Z1943⟩,⟨Z2782,Z6724,Z2782,Z2782⟩⟩,⟨⟨Z536,(R (R Z4186 u63 63) u127 127),Z536,Z536⟩,⟨Z1395,Z5102,Z1395,Z1395⟩,⟨Z2212,Z5980,Z2212,Z2212⟩,⟨(R u60 Z3009 60),(R Z7021 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3422,(R (R Z7448 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4549 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1528 93),(R (R Z5302 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6316 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3718,(R Z7589 u104 104),(R u65 Z227 65)⟩,⟨Z1105,Z4800,Z1105,Z1105⟩,⟨(R u103 Z1808 103),(R (R Z5541 u63 63) u127 127),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2604 113),(R Z6538 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4043,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1299 93),(R (R Z4965 u63 63) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5720 u102 102),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2832 103),(R (R Z6788 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z558,Z4316,Z558,Z558⟩,⟨Z1416,Z5133,Z1416,Z1416⟩,⟨(R u60 Z2248 60),Z6024,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3068 60),(R (R Z7151 u64 64) u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3467,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u65 Z70 65)⟩,⟨(R Z932 u84 84),(R Z4615 u102 102),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1580 93),(R Z5434 u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R (R Z6345 u16 16) u64 64) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨Z281,Z3765,(R Z7697 u104 104),Z281⟩,⟨Z1146,(R (R Z4825 u63 63) u127 127),Z1146,Z1146⟩,⟨Z1831,Z5588,Z1831,Z1831⟩,⟨(R Z2675 u124 124),Z6580,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z471,Z4083,Z471,Z471⟩,⟨Z1342,(R Z5012 u102 102),Z1342,Z1342⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5775,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2871,(R Z6817 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z581,(R (R Z4366 u63 63) u127 127),Z581,Z581⟩,⟨(R u60 Z1432 60),(R Z5160 u102 102),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2286,(R Z6070 u104 104),Z2286,Z2286⟩,⟨(R Z3182 u64 64),(R (R (R Z7299 u16 16) u80 80) u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3579,(R (R Z7486 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u24 (R u20 Z990 20) 24),(R (R Z4720 u63 63) u127 127),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5460,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2517 113),Z6392,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3858,(R Z7743 u104 104),(R Z325 u39 39)⟩,⟨(R Z1197 u88 88),Z4864,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1860,(R Z5623 u102 102),Z1860,Z1860⟩,⟨Z2742,Z6636,Z2742,Z2742⟩⟩,⟨⟨(R u106 Z501 106),Z4130,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1359,Z5060,Z1359,Z1359⟩,⟨(R u106 Z2180 106),Z5853,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2946,Z6910,Z2946,Z2946⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4418 u63 63) u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1475 29),(R Z5213 u102 102),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2318 109),(R Z6138 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R (R Z7403 u16 16) u80 80) u104 104),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3353,(R (R (R Z7436 u16 16) u80 80) u104 104),(R u65 Z24 65)⟩,⟨Z722,(R (R Z4512 u63 63) u127 127),Z722,Z722⟩,⟨Z1500,(R Z5259 u102 102),Z1500,Z1500⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z6294 u16 16) u80 80),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩⟩,⟨⟨Z185,Z3647,(R Z7538 u64 64),Z185⟩,⟨Z1042,Z4763,Z1042,Z1042⟩,⟨(R Z1761 u102 102),(R (R Z5508 u63 63) u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2557 113),(R Z6502 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3984,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 (R u20 Z1218 20) 24),(R (R Z4920 u63 63) u127 127),(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨Z1948,(R (R (R Z5679 u63 63) u102 102) u127 127),Z1948,Z1948⟩,⟨(R Z2786 u102 102),(R (R Z6764 u16 16) u80 80),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z543,Z4195,Z543,Z543⟩,⟨Z1402,(R Z5106 u102 102),Z1402,Z1402⟩,⟨Z2224,Z5992,Z2224,Z2224⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R (R Z7074 u16 16) u80 80) u104 104),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3434,(R (R (R Z7453 u16 16) u80 80) u104 104),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4556 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1532 93),(R (R Z5312 u63 63) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2456 u64 64),(R (R Z6322 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z247,Z3733,(R Z7608 u104 104),Z247⟩,⟨Z1114,(R Z4804 u102 102),Z1114,Z1114⟩,⟨Z1818,(R (R Z5550 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u113 Z2614 113),Z6546,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4047 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1316,Z4980,Z1316,Z1316⟩,⟨Z2042,Z5739,Z2042,Z2042⟩,⟨Z2843,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z562,Z4327,Z562,Z562⟩,⟨(R u60 Z1420 60),(R Z5139 u102 102),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2259 60),Z6036,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7192 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3501,(R (R Z7471 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u20 Z941 20),(R (R (R Z4620 u63 63) u102 102) u127 127),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1591 93),Z5441,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2505 49),Z6350,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z290,Z3810,(R Z7706 u104 104),Z290⟩,⟨(R u24 Z1154 24),Z4836,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1837,(R Z5599 u102 102),Z1837,Z1837⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z6606 u104 104),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R Z485 u42 42),Z4100,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1346,(R Z5023 u102 102),Z1346,Z1346⟩,⟨(R u109 Z2122 109),(R (R Z5782 u63 63) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6838 u64 64),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z591 u16 16),Z4377,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1445,Z5179,Z1445,Z1445⟩,⟨(R u45 Z2299 45),Z6078,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3198,Z7311,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3596,Z7494,(R u65 Z128 65)⟩,⟨(R u24 (R u20 Z994 20) 24),Z4736,(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5471,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2521 113),Z6410,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z331,Z3863,(R Z7771 u104 104),Z331⟩,⟨(R u24 (R u20 Z1202 20) 24),(R Z4871 u102 102),(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨(R Z1867 u104 104),Z5643,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2751,Z6658,Z2751,Z2751⟩⟩,⟨⟨(R u106 Z505 106),Z4140,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1380,Z5067,Z1380,Z1380⟩,⟨(R u106 Z2185 106),(R (R Z5862 u63 63) u127 127),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u60 Z2959 60),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4447,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1484 93),(R (R Z5221 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),(R Z6168 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3317,(R (R Z7407 u16 16) u80 80),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3382,(R (R Z7440 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z747 u16 16),Z4529,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1504 29),(R (R Z5267 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2383 45),(R (R Z6306 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3671,Z7553,(R Z191 u84 84)⟩,⟨(R u93 Z1070 93),Z4770,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1787 u39 39),Z5522,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2578 49),Z6510,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u24 Z363 24),Z4011,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1254,Z4933,Z1254,Z1254⟩,⟨(R u103 Z2016 103),(R (R Z5707 u63 63) u127 127),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2809 u63 63),(R (R Z6779 u16 16) u80 80),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z547,(R Z4219 u102 102),Z547,Z547⟩,⟨Z1408,Z5117,Z1408,Z1408⟩,⟨Z2236,Z6002,Z2236,Z2236⟩,⟨(R u60 Z3054 60),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3454,(R (R Z7459 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z883,(R (R Z4585 u63 63) u127 127),Z883,Z883⟩,⟨(R u93 Z1536 93),Z5421,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6327 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z262,Z3756,(R Z7617 u64 64),Z262⟩,⟨Z1131,(R (R Z4812 u63 63) u127 127),Z1131,Z1131⟩,⟨Z1822,Z5572,Z1822,Z1822⟩,⟨Z2626,Z6554,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z440 65),Z4062,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1328,Z4991,Z1328,Z1328⟩,⟨Z2046,(R (R Z5746 u63 63) u127 127),Z2046,Z2046⟩,⟨(R u24 Z2850 24),(R Z6805 u64 64),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z567,Z4351,Z567,Z567⟩,⟨(R u20 Z1424 20),Z5146,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u106 Z2269 106),(R (R Z6044 u16 16) u80 80),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3555,(R (R Z7475 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z979,(R (R Z4692 u63 63) u127 127),Z979,Z979⟩,⟨(R (R Z1629 u16 16) u64 64),Z5449,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),Z6362,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z297 u102 102),Z3817,(R Z7710 u104 104),(R Z297 u102 102)⟩,⟨Z1186,(R (R Z4848 u63 63) u127 127),Z1186,Z1186⟩,⟨Z1846,(R (R Z5607 u63 63) u127 127),Z1846,Z1846⟩,⟨(R u113 Z2708 113),(R Z6616 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z491,Z4114,Z491,Z491⟩,⟨Z1350,Z5043,Z1350,Z1350⟩,⟨(R u106 Z2166 106),(R Z5802 u102 102),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u49 Z2895 49),(R Z6861 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z600,(R Z4386 u102 102),Z600,Z600⟩,⟨(R (R Z1463 u84 84) u124 124),Z5185,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2306 45),Z6092,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3208,Z7351,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z141,Z3616,(R Z7500 u64 64),Z141⟩,⟨(R u20 Z998 20),Z4740,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5477 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6420 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3873,(R Z7801 u104 104),(R u103 Z335 103)⟩,⟨(R u24 (R u20 Z1206 20) 24),Z4890,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z1871,(R (R Z5649 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2762,(R Z6670 u64 64),Z2762,Z2762⟩⟩,⟨⟨Z519,Z4151,Z519,Z519⟩,⟨Z1384,Z5089,Z1384,Z1384⟩,⟨Z2189,(R (R Z5871 u63 63) u127 127),Z2189,Z2189⟩,⟨(R u106 Z2982 106),(R (R Z6944 u16 16) u80 80),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4463,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1488 93),Z5230,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),Z6182,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3323,(R (R Z7412 u16 16) u80 80),Z3323,Z3323⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37002 ok37002)
