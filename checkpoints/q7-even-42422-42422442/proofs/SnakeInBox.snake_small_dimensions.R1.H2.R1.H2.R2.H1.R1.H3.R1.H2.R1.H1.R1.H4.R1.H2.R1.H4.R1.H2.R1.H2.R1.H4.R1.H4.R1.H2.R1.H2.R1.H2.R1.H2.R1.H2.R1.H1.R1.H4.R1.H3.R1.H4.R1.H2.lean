import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s24256 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810734798842003486) (lf 57349) (lf 57349)) (node (lf 15637880997) (lf 7379562416274619760686) (lf 15637880997) (lf 15637880997)) (node (lf 110514274869385) (lf 114359276273686) (lf 110514274869385) (lf 110514274869385)) (lf 2007157)) (node (node (lf 84122371432581) (lf 1008913531129298998) (lf 84122371432581) (lf 84122371432581)) (node (lf 92487031301390908245950482) (lf 16845488142) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14027399313) (lf 135255768875116) (lf 14027399313) (lf 14027399313)) (lf 3260675)) (node (node (lf 44531361882121) (lf 8264925050528321617936) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953526455) (lf 1130534360702631992) (lf 12953526455) (lf 12953526455)) (lf 16980386013) (lf 3408183)) (node (node (lf 119307280490633) (lf 8264916051025648255006) (lf 119307280490633) (lf 119307280490633)) (node (lf 1441187619047702584) (lf 1153029265873731592) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7449927719) (lf 3473789))) (node (node (node (lf 872488965) (lf 783720904101576748) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 9298023803242437673012) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 114360350015526) (lf 59928820162629) (lf 59928820162629)) (lf 974903)) (node (node (lf 3020005387) (lf 918844286085726280) (lf 3020005387) (lf 3020005387)) (node (lf 93089501971846011145191444) (lf 1130531059885998102) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134155184308372) (lf 7674728341350577111096) (lf 134155184308372) (lf 134155184308372)) (lf 3244303)) (node (node (lf 801725406134829203) (lf 8265042144118633463824) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 1548467) (lf 1130537660177088582) (lf 1548467) (lf 1548467)) (lf 141302345474257) (lf 3195205)) (node (node (lf 1302559) (lf 8264961087021922041886) (lf 1302559) (lf 1302559)) (node (lf 1614019) (lf 81373255860236) (lf 1614019) (lf 1614019)) (lf 860233) (lf 878296495001272336))) (node (node (node (lf 11074183301) (lf 1135014320024813612) (lf 11074183301) (lf 11074183301)) (node (lf 15906218125) (lf 9298059838636526469184) (lf 15906218125) (lf 15906218125)) (node (lf 8707854109071898132676) (lf 114362363281476) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2056435)) (node (node (lf 918813498284261508) (lf 5829855753602429288464) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339772698647) (lf 16846225512) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973286937) (lf 1153035866970128452) (lf 5973286937) (lf 5973286937)) (lf 3490077)) (node (node (lf 17044108140563) (lf 7527046284777389129752) (lf 17044108140563) (lf 17044108140563)) (node (lf 532541) (lf 1130537662727225452) (lf 532541) (lf 532541)) (lf 1990887) (lf 3473755)) (node (node (lf 1466531) (lf 8264925065921484406828) (lf 1466531) (lf 1466531)) (node (lf 12027736542807803314182) (lf 8781478918390379118604) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 139104127393965) (lf 1008895936393117712))) (node (node (node (lf 10134610055) (lf 878307492533633076) (lf 10134610055) (lf 10134610055)) (node (lf 1433773) (lf 1130533257969762312) (lf 1433773) (lf 1433773)) (node (lf 130855843971214) (lf 118761215164496) (lf 130855843971214) (lf 130855843971214)) (lf 210014640652350)) (node (node (lf 9731956871) (lf 7526983229984559317008) (lf 9731956871) (lf 9731956871)) (node (lf 9076653868811560468630) (lf 1130522264732368932) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154291384394) (lf 8560262142076933308496) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3260711)) (node (node (lf 10671546503) (lf 8264961083723387158552) (lf 10671546503) (lf 10671546503)) (node (lf 4362592303) (lf 118756383326216) (lf 4362592303) (lf 4362592303)) (lf 6778560549) (lf 3408241)) (node (node (lf 10846928735012479320070) (lf 8265042159511796252716) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166964745) (lf 17181032462) (lf 48933166964745) (lf 48933166964745)) (lf 16040911023) (lf 864774695835664408)))) (node (node (node (node (lf 1138821) (lf 878307491057238046) (lf 1138821) (lf 1138821)) (node (lf 1044936279761125512) (lf 7527172397661583638574) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 128106595131529) (lf 135249997512726) (lf 128106595131529) (lf 128106595131529)) (lf 8389566517)) (node (node (lf 110511187435657) (lf 900825483422752832) (lf 110511187435657) (lf 110511187435657)) (node (lf 12282388627) (lf 1130494775867523092) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556881) (lf 17181818990) (lf 123709085556881) (lf 123709085556881)) (lf 3416479)) (node (node (lf 1225023080250834952) (lf 7527082309176361648144) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 106115288703129) (lf 140754334187576) (lf 106115288703129) (lf 106115288703129)) (lf 794719) (lf 3391803)) (node (node (lf 972878684850667668) (lf 7379481342685233922078) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 175926223028280) (lf 1153030365385375752) (lf 175926223028280) (lf 175926223028280)) (lf 16040927463) (lf 3383707))) (node (node (node (lf 1409392645) (lf 864785690750451747) (lf 1409392645) (lf 1409392645)) (node (lf 59926403915789) (lf 8265060178308352278580) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947140) (lf 17181229094) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7986913337)) (node (node (lf 5167521805) (lf 1008916274136809539) (lf 5167521805) (lf 5167521805)) (node (lf 134702322573461) (lf 11141341222) (lf 134702322573461) (lf 134702322573461)) (node (lf 14564253847) (lf 7969930289725995352120) (lf 14564253847) (lf 14564253847)) (lf 3522833)) (node (node (lf 3556974613) (lf 9298167898639304491024) (lf 3556974613) (lf 3556974613)) (node (lf 1564851) (lf 1044953871208480856) (lf 1564851) (lf 1564851)) (lf 140752589652184) (lf 3211591)) (node (node (lf 855771350710796430) (lf 9298023791147809767454) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926681079912863791333380) (lf 107761535320076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040960235) (lf 810737552788455440))) (node (node (node (lf 1006706695) (lf 864786790463569966) (lf 1006706695) (lf 1006706695)) (node (lf 61026049810471) (lf 9298077857433082495048) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854109071898083468) (lf 130855037943876) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1711436585662906428)) (node (node (lf 918828891648401540) (lf 6715299469142098378768) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 65424633258023) (lf 16846274670) (lf 65424633258023) (lf 65424633258023)) (node (lf 1777817) (lf 8707908145663846449220) (lf 1777817) (lf 1777817)) (lf 3440927)) (node (node (lf 10256632912558071889926) (lf 6715398552731947221016) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 8389107765) (lf 140754334629998) (lf 8389107765) (lf 8389107765)) (lf 1925315) (lf 3375457)) (node (node (lf 10773132750418740527108) (lf 7527082324569524437036) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13490512007) (lf 1153052355886694412) (lf 13490512007) (lf 13490512007)) (lf 1135037413930401964) (lf 1134986279256612880))) (node (node (node (lf 1122313) (lf 1008905279020490804) (lf 1122313) (lf 1122313)) (node (lf 1433745) (lf 10403020812) (lf 1433745) (lf 1433745)) (node (lf 5436448841) (lf 135253889826896) (lf 5436448841) (lf 5436448841)) (lf 141304224555201)) (node (node (lf 96217938911371) (lf 6641602564839673528336) (lf 96217938911371) (lf 96217938911371)) (node (lf 3825655861) (lf 1130504672680280102) (lf 3825655861) (lf 3825655861)) (node (lf 2056395) (lf 1153051260938453072) (lf 2056395) (lf 2056395)) (lf 3375405)) (node (node (lf 31337759301653) (lf 8265006119719660945432) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228309023) (lf 135249057988616) (lf 4228309023) (lf 4228309023)) (lf 15638241445) (lf 3424627)) (node (node (lf 12282355879) (lf 9298167914032467279916) (lf 12282355879) (lf 12282355879)) (node (lf 44535120437257) (lf 1153052356020912142) (lf 44535120437257) (lf 44535120437257)) (lf 7449944145) (lf 900827138058944536)))) (node (node (node (node (lf 1335431) (lf 918821190502998046) (lf 1335431) (lf 1335431)) (node (lf 7181033515) (lf 9298077843139431333934) (lf 7181033515) (lf 7181033515)) (node (lf 8560262142083443753096) (lf 101166076067876) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16443662517)) (node (node (lf 1006739467) (lf 1008911876090232867) (lf 1006739467) (lf 1006739467)) (node (lf 31339638579221) (lf 1130522263658627092) (lf 31339638579221) (lf 31339638579221)) (node (lf 16443449541) (lf 1153022670682914852) (lf 16443449541) (lf 16443449541)) (lf 3547567)) (node (node (lf 9731940489) (lf 7527091316375616405520) (lf 9731940489) (lf 9731940489)) (node (lf 516157) (lf 1130522266879852612) (lf 516157) (lf 516157)) (lf 12986944728738600517712) (lf 3350935)) (node (node (lf 1302683) (lf 7084360459103108497438) (lf 1302683) (lf 1302683)) (node (lf 12953559225) (lf 8707836055084459556872) (lf 12953559225) (lf 12953559225)) (lf 16040911047) (lf 3506559))) (node (node (node (lf 4630683653) (lf 900827139401121836) (lf 4630683653) (lf 4630683653)) (node (lf 11068532865973856059404) (lf 8265006136212335362102) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344827939109294114897932) (lf 118759604551736) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7852597337)) (node (node (lf 5167751181) (lf 1008918477656555596) (lf 5167751181) (lf 5167751181)) (node (lf 6936804533563976614036) (lf 16845930564) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14497136790) (lf 1153052358839484472) (lf 14497136790) (lf 14497136790)) (lf 3162391)) (node (node (lf 10268876947) (lf 7379409281792660979736) (lf 10268876947) (lf 10268876947)) (node (lf 1466523) (lf 1130538760896692312) (lf 1466523) (lf 1466523)) (lf 843843) (lf 3375437)) (node (node (lf 1335331) (lf 8265060166213724373022) (lf 1335331) (lf 1335331)) (node (lf 15369576645) (lf 127552744914956) (lf 15369576645) (lf 15369576645)) (lf 7315693613) (lf 878307490117713936))) (node (node (node (lf 1543626759) (lf 918829986596020270) (lf 1543626759) (lf 1543626759)) (node (lf 11142328850567594852366) (lf 1130485978969063432) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14027382927) (lf 114362497499206) (lf 14027382927) (lf 14027382927)) (lf 141304224719037)) (node (node (lf 25840603766799) (lf 8264825971336519286800) (lf 25840603766799) (lf 25840603766799)) (node (lf 93696104730989123407855638) (lf 16846340214) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272265) (lf 1153056757691367492) (lf 15101272265) (lf 15101272265)) (lf 3178789)) (node (node (lf 87421443301511) (lf 8264925054926368129048) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953559221) (lf 76974940848136) (lf 12953559221) (lf 12953559221)) (lf 8929278100447367282850) (lf 3514795)) (node (node (lf 88255274414894044026257412) (lf 7527091331768779194412) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535120453701) (lf 91268994875406) (lf 44535120453701) (lf 44535120453701)) (lf 909419) (lf 774708756306296856))) (node (node (node (lf 79791760533807327459983364) (lf 864791188510081078) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12953428113) (lf 1130504670935449612) (lf 12953428113) (lf 12953428113)) (node (lf 6510223433) (lf 130856380121176) (lf 6510223433) (lf 6510223433)) (lf 141304157438144)) (node (node (lf 10671480967) (lf 7527046280379342618640) (lf 10671480967) (lf 10671480967)) (node (lf 35737953542169) (lf 1130531060959739942) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510321741) (lf 1153051262549065832) (lf 6510321741) (lf 6510321741)) (lf 3408175)) (node (node (lf 48929945329673) (lf 8265060162915189489688) (lf 48929945329673) (lf 48929945329673)) (node (lf 516127) (lf 1153012773199069192) (lf 516127) (lf 516127)) (lf 16443547845) (lf 3424633)) (node (node (lf 1368229) (lf 7527082325669036064814) (lf 1368229) (lf 1368229)) (node (lf 57730333810761) (lf 118757188632596) (lf 57730333810761) (lf 57730333810761)) (lf 202317522337872) (lf 1008889885857701912)))) (node (node (node (node (lf 1597579) (lf 1008913529518686238) (lf 1597579) (lf 1597579)) (node (lf 15772000427) (lf 7527091336166825705524) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 135250937036836) (lf 13758980235) (lf 13758980235)) (lf 1135041812513980596)) (node (node (lf 13624254603) (lf 1135012670153392192) (lf 13624254603) (lf 13624254603)) (node (lf 31339638464533) (lf 1130494776001740822) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832672917) (lf 1153029267886997542) (lf 14832672917) (lf 14832672917)) (lf 3326217)) (node (node (lf 936828446616682632) (lf 7527136352371890192400) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 516139) (lf 1130522267014070342) (lf 516139) (lf 516139)) (lf 1585320401457315920) (lf 3473729)) (node (node (lf 156136825323532) (lf 9297969747952281223198) (lf 156136825323532) (lf 156136825323532)) (node (lf 565315) (lf 1153051256106614792) (lf 565315) (lf 565315)) (lf 15503777959) (lf 734173610343907344))) (node (node (node (lf 13221568645) (lf 1008900885470511148) (lf 13221568645) (lf 13221568645)) (node (lf 11611185293) (lf 8265060179407863906358) (lf 11611185293) (lf 11611185293)) (node (lf 130306155323589) (lf 134152767569976) (lf 130306155323589) (lf 130306155323589)) (lf 1693418338862825560)) (node (node (lf 95117487743109) (lf 1135019264605519939) (lf 95117487743109) (lf 95117487743109)) (node (lf 9002857884217955877012) (lf 16846028880) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 8560181070686570725444) (lf 1777753) (lf 1777753)) (lf 3375389)) (node (node (lf 12147957909) (lf 6420241640352802766872) (lf 12147957909) (lf 12147957909)) (node (lf 9224227824150015983770) (lf 1130537662458789992) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1990885) (lf 3539277)) (node (node (lf 417827) (lf 6715398563727063498796) (lf 417827) (lf 417827)) (node (lf 8412634141899923931268) (lf 135249326424076) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 68726792233005) (lf 918813493921341456))) (node (node (node (lf 4764917767) (lf 1008913530592428078) (lf 4764917767) (lf 4764917767)) (node (lf 16040583343) (lf 1130511267736879112) (lf 16040583343) (lf 16040583343)) (node (lf 16040648847) (lf 130855172161606) (lf 16040648847) (lf 16040648847)) (lf 9445872513900345000124)) (node (node (lf 87420906365067) (lf 6641539514444890226704) (lf 87420906365067) (lf 87420906365067)) (node (lf 9076653869361651925158) (lf 1130504672546062372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778333) (lf 8707836089169320017990) (lf 778333) (lf 778333)) (lf 3309861)) (node (node (lf 12282175639) (lf 8264952076524132401176) (lf 12282175639) (lf 12282175639)) (node (lf 16980091061) (lf 7305586267904576503816) (lf 16980091061) (lf 16980091061)) (lf 7047258149) (lf 3309923)) (node (node (lf 15369412773) (lf 7527136367765052981292) (lf 15369412773) (lf 15369412773)) (node (lf 48933703852103) (lf 118756785979406) (lf 48933703852103) (lf 48933703852103)) (lf 909359) (lf 878300893584719896))) (node (node (node (lf 9740205143287027277828) (lf 900827140072210486) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 3691421747) (lf 1130533258238197772) (lf 3691421747) (lf 3691421747)) (node (lf 14027432137) (lf 130857453863016) (lf 14027432137) (lf 14027432137)) (lf 3187075)) (node (node (lf 1187857) (lf 6715398548333900709904) (lf 1187857) (lf 1187857)) (node (lf 11511056563710617616408) (lf 1130512370469748792) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 761933) (lf 3375413)) (node (node (lf 84122774184073) (lf 6641602572536254922782) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819292335) (lf 7674728314962298044424) (lf 12819292335) (lf 12819292335)) (lf 7449944167) (lf 3375485)) (node (node (lf 15637880999) (lf 7379517380278345973806) (lf 15637880999) (lf 15637880999)) (node (lf 99135754527527676485877768) (lf 135249863294996) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 13651122103080490516530) (lf 1135014318682636312))))) (node (node (node (node (node (lf 155653) (lf 819741998096760862) (lf 155653) (lf 155653)) (node (lf 1515657) (lf 7527136368864564609070) (lf 1515657) (lf 1515657)) (node (lf 114912455614601) (lf 127553416003606) (lf 114912455614601) (lf 114912455614601)) (lf 8389566579)) (node (node (lf 10268778629) (lf 1135007172595253302) (lf 10268778629) (lf 10268778629)) (node (lf 12282405043) (lf 1130493675953225742) (lf 12282405043) (lf 12282405043)) (node (lf 15101206673) (lf 17181802604) (lf 15101206673) (lf 15101206673)) (lf 3293443)) (node (node (lf 1224988445433233416) (lf 9297942718657935556624) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 106115288719513) (lf 1130537659237564472) (lf 106115288719513) (lf 106115288719513)) (lf 1810637) (lf 3424567)) (node (node (lf 119309428007049) (lf 9297933719155262193694) (lf 119309428007049) (lf 119309428007049)) (node (lf 1441187619047702584) (lf 7969885227341442498568) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7986798663) (lf 3506557))) (node (node (node (lf 1409359877) (lf 878297596391964716) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 7527172400960118521908) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 129753513033766) (lf 44535388872717) (lf 44535388872717)) (lf 135805928259766)) (node (node (lf 5167489035) (lf 918844280247222339) (lf 5167489035) (lf 5167489035)) (node (lf 93091568025198314593337380) (lf 1130537656955863062) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134154915709076) (lf 1153029269094957112) (lf 134154915709076) (lf 134154915709076)) (lf 3375377)) (node (node (lf 1220629) (lf 9298059812248247402512) (lf 1220629) (lf 1220629)) (node (lf 1548459) (lf 1130538759688732742) (lf 1548459) (lf 1548459)) (lf 141302345441489) (lf 3260741)) (node (node (lf 1288063580368977934) (lf 7379562407478526738462) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1630403) (lf 90169349013516) (lf 1630403) (lf 1630403)) (lf 15638241481) (lf 783715955024183312))) (node (node (node (lf 13221666949) (lf 819750800632234030) (lf 13221666949) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 8265060184905422045248) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8117504253868195217548) (lf 118760409858116) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2056427)) (node (node (lf 7527046280383705464964) (lf 6346364587667236257808) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 65424767508519) (lf 15838961772) (lf 65424767508519) (lf 65424767508519)) (node (lf 1549291054346862616) (lf 8560262135479863541828) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 3522845)) (node (node (lf 30238650343447) (lf 8264916047727113371672) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389140541) (lf 140754334613612) (lf 8389140541) (lf 8389140541)) (lf 1892547) (lf 3490139)) (node (node (lf 1351717) (lf 9297942734051098345516) (lf 1351717) (lf 1351717)) (node (lf 12027736542807803314182) (lf 9002947933666353479692) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1135037413930598604) (lf 1008885487811190800))) (node (node (node (lf 11208351879) (lf 900818886352863267) (lf 11208351879) (lf 11208351879)) (node (lf 12953444525) (lf 1130537656016338952) (lf 12953444525) (lf 12953444525)) (node (lf 130855441318030) (lf 127557308317776) (lf 130855441318030) (lf 130855441318030)) (lf 210014640521278)) (node (node (lf 96217938927759) (lf 8264852992934283558928) (lf 96217938927759) (lf 96217938927759)) (node (lf 1515577) (lf 1130534359360454692) (lf 1515577) (lf 1515577)) (node (lf 1810635) (lf 8707836094666878156880) (lf 1810635) (lf 1810635)) (lf 3309863)) (node (node (lf 12282224791) (lf 9297978751853001097240) (lf 12282224791) (lf 12282224791)) (node (lf 4362592287) (lf 127552476479496) (lf 4362592287) (lf 4362592287)) (lf 15906709733) (lf 3457393)) (node (node (lf 10847144912193109418018) (lf 9298059827641410191404) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57729259986953) (lf 1153011674090078222) (lf 57729259986953) (lf 57729259986953)) (lf 131407344877742) (lf 878307490654584856)))) (node (node (node (node (lf 1335429) (lf 900806791725080606) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 8265042160611307880494) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769540) (lf 17181098006) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7852564533)) (node (node (lf 13490069641) (lf 900827140743299136) (lf 13490069641) (lf 13490069641)) (node (lf 8929043885775664726162) (lf 1130504671472320532) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1008921229187940496) (lf 135256305746036) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3449251)) (node (node (lf 9731956877) (lf 8264952072126085890064) (lf 9731956877) (lf 9731956877)) (node (lf 12416622745) (lf 1130512371275055172) (lf 12416622745) (lf 12416622745)) (lf 6510338079) (lf 3473723)) (node (node (lf 7969822186296669536392) (lf 7527055295275178770462) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 175926223011896) (lf 8707800026287440527368) (lf 175926223011896) (lf 175926223011896)) (lf 16577798375) (lf 3408255))) (node (node (node (lf 2483134469) (lf 864785697394393132) (lf 2483134469) (lf 2483134469)) (node (lf 11068316684945203691532) (lf 9298167918430513791028) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 100344237589254090412032012) (lf 107764488110136) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7986815065)) (node (node (lf 42334217707533) (lf 1008916280780783688) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702591025301) (lf 12349300792) (lf 134702591025301) (lf 134702591025301)) (node (lf 16577667223) (lf 9076734934150581715000) (lf 16577667223) (lf 16577667223)) (lf 3178773)) (node (node (lf 3556941829) (lf 6346391613663047041048) (lf 3556941829) (lf 3556941829)) (node (lf 1564827) (lf 1130531064315183192) (lf 1564827) (lf 1564827)) (lf 140752589652176) (lf 3293511)) (node (node (lf 87421510402190) (lf 7527172388865490616350) (lf 87421510402190) (lf 87421510402190)) (node (lf 11953940559313576148996) (lf 108861046964236) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 15906726091) (lf 819744752043212816))) (node (node (node (lf 1543577607) (lf 900815587818102830) (lf 1543577607) (lf 1543577607)) (node (lf 61026049777679) (lf 9298167929425630068808) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027415751) (lf 134153572876356) (lf 14027415751) (lf 14027415751)) (lf 1711436585126035516)) (node (node (lf 1171471) (lf 7084234350616960499728) (lf 1171471) (lf 1171471)) (node (lf 65424633258007) (lf 16375832692) (lf 65424633258007) (lf 65424633258007)) (node (lf 15101272265) (lf 1153051260133146692) (lf 15101272265) (lf 15101272265)) (lf 3473695)) (node (node (lf 87421443301523) (lf 7084333434206809341976) (lf 87421443301523) (lf 87421443301523)) (node (lf 499757) (lf 1130538762775740532) (lf 499757) (lf 499757)) (lf 1925283) (lf 3408225)) (node (node (lf 10773348927599370608674) (lf 8264952087519248678956) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1892551) (lf 81373390077966) (lf 1892551) (lf 1892551)) (lf 9298226494919463764140) (lf 1135014318145765392))) (node (node (node (lf 40133852209157) (lf 1008913530995081268) (lf 40133852209157) (lf 40133852209157)) (node (lf 12953444497) (lf 16845471756) (lf 12953444497) (lf 12953444497)) (node (lf 6510223437) (lf 17181573200) (lf 6510223437) (lf 6510223437)) (lf 17249042656)) (node (node (lf 10671480971) (lf 6715389541134645952528) (lf 10671480971) (lf 10671480971)) (node (lf 35737953558553) (lf 1130511269750145062) (lf 35737953558553) (lf 35737953558553)) (node (lf 1663131) (lf 1153056758496673872) (lf 1663131) (lf 1663131)) (lf 3391789)) (node (node (lf 48929945346069) (lf 9298023787849274884120) (lf 48929945346069) (lf 48929945346069)) (node (lf 516151) (lf 17180983304) (lf 516151) (lf 516151)) (lf 16443613413) (lf 3277173)) (node (node (lf 12282290311) (lf 6715425586424339398702) (lf 12282290311) (lf 12282290311)) (node (lf 57730333745221) (lf 101165002326036) (lf 57730333745221) (lf 57730333745221)) (lf 7315726417) (lf 918823944382414872)))) (node (node (node (node (lf 1597575) (lf 918841536971112478) (lf 1597575) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 9298167915131978907694) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 114360215797796) (lf 1663051) (lf 1663051)) (lf 16980549861)) (node (node (lf 2885787659) (lf 1008911880586788928) (lf 2885787659) (lf 2885787659)) (node (lf 64325255864371) (lf 1130531059751780372) (lf 64325255864371) (lf 64325255864371)) (node (lf 14564237461) (lf 1153029267752779812) (lf 14564237461) (lf 14564237461)) (lf 3178761)) (node (node (lf 114908697043081) (lf 8264961079325340647440) (lf 114908697043081) (lf 114908697043081)) (node (lf 499763) (lf 1130531062973005892) (lf 499763) (lf 499763)) (lf 12986944728738600517712) (lf 3375425)) (node (node (lf 1269907) (lf 7379508364282998194206) (lf 1269907) (lf 1269907)) (node (lf 17248559293) (lf 1153040260990173192) (lf 17248559293) (lf 17248559293)) (lf 16040911015) (lf 3539327))) (node (node (node (lf 4630814725) (lf 918828892922937388) (lf 4630814725) (lf 4630814725)) (node (lf 11068532865973856010252) (lf 7527172402059630149686) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912724082885) (lf 127555697705016) (lf 114912724082885) (lf 114912724082885)) (lf 7852597305)) (node (node (lf 81000834017446539126980612) (lf 1008918473160097859) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9002857885867424759972) (lf 13288824902) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16510550166) (lf 1153055657374416952) (lf 16510550166) (lf 16510550166)) (lf 3211543)) (node (node (lf 12147925139) (lf 7526983234382605828120) (lf 12147925139) (lf 12147925139)) (node (lf 2056371) (lf 1130533264412213352) (lf 2056371) (lf 2056371)) (lf 106994141370981130044981282) (lf 3391821)) (node (node (lf 303139) (lf 9298077834343338311710) (lf 303139) (lf 303139)) (node (lf 13490495621) (lf 129751768203276) (lf 13490495621) (lf 13490495621)) (lf 8389501005) (lf 900809545336029200))) (node (node (node (lf 2617368583) (lf 1008901980485435427) (lf 2617368583) (lf 2617368583)) (node (lf 11142328850567594819598) (lf 10402988040) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16040730767) (lf 118760544075846) (lf 16040730767) (lf 16040730767)) (lf 141304224653501)) (node (node (lf 25840603750411) (lf 9297843639466133225488) (lf 25840603750411) (lf 25840603750411)) (node (lf 135802102669463) (lf 2097307) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272217) (lf 8707800060372300988486) (lf 15101272217) (lf 15101272217)) (lf 3195173)) (node (node (lf 100615985504407) (lf 9297942723055982067736) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953559213) (lf 1152999579059339272) (lf 12953559213) (lf 12953559213)) (lf 1876069) (lf 3539297)) (node (node (lf 12148121765) (lf 8264961094718503436332) (lf 12148121765) (lf 12148121765)) (node (lf 48933166964805) (lf 101164599672846) (lf 48933166964805) (lf 48933166964805)) (lf 7449960495) (lf 783709901133471768))) (node (node (node (lf 9740205138888510980100) (lf 900819985864507427) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1581201) (lf 882790748511567884) (lf 1581201) (lf 1581201)) (node (lf 53331750363153) (lf 135254426697816) (lf 53331750363153) (lf 53331750363153)) (lf 17248813248)) (node (node (lf 11745222791) (lf 8264916043329066860560) (lf 11745222791) (lf 11745222791)) (node (lf 4362543157) (lf 1130537658029604902) (lf 4362543157) (lf 4362543157)) (node (lf 8389402717) (lf 1153052362329145452) (lf 8389402717) (lf 8389402717)) (lf 3457327)) (node (node (lf 48932092846101) (lf 9298077831044803428376) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953575607) (lf 7674674271766769500168) (lf 12953575607) (lf 12953575607)) (lf 16443547813) (lf 3449251)) (node (node (lf 1515687) (lf 8264952088618760306734) (lf 1515687) (lf 1515687)) (node (lf 48933703852041) (lf 127553281785876) (lf 48933703852041) (lf 48933703852041)) (lf 202317388120144) (lf 1008913529116033048)))) (node (node (node (node (lf 1335443) (lf 1134996726899245086) (lf 1335443) (lf 1335443)) (node (lf 11745452171) (lf 8264961099116549947444) (lf 11745452171) (lf 11745452171)) (node (lf 1925323) (lf 17181212708) (lf 1925323) (lf 1925323)) (lf 2023543)) (node (node (lf 7453250302387237781643) (lf 1135012667535679552) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864357) (lf 1130504671606538262) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443285653) (lf 1153030367398641702) (lf 16443285653) (lf 16443285653)) (lf 3178765)) (node (node (lf 1543675923) (lf 8265006115321614434320) (lf 1543675923) (lf 1543675923)) (node (lf 417835) (lf 1130531063107223622) (lf 417835) (lf 417835)) (lf 1585320401323098192) (lf 3506497)) (node (node (lf 156136825651220) (lf 7084369466302363254814) (lf 156136825651220) (lf 156136825651220)) (node (lf 581699) (lf 1153052355618258952) (lf 581699) (lf 581699)) (lf 9076870068535266164902) (lf 711647910458277904))) (node (node (node (lf 10000375941) (lf 1008900880973979692) (lf 10000375941) (lf 10000375941)) (node (lf 15906218149) (lf 9298167919530025418806) (lf 15906218149) (lf 15906218149)) (node (lf 114912724033677) (lf 135252279214136) (lf 114912724033677) (lf 114912724033677)) (lf 1693418338862825528)) (node (node (lf 112709673787525) (lf 1135019269370642508) (lf 112709673787525) (lf 112709673787525)) (node (lf 9002857885867424645268) (lf 14496784472) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510288969) (lf 8707755023276515573828) (lf 6510288969) (lf 6510288969)) (lf 3391773)) (node (node (lf 12147925125) (lf 6641602569237720039448) (lf 12147925125) (lf 12147925125)) (node (lf 1548349) (lf 1130538761970434152) (lf 1548349) (lf 1548349)) (lf 1876163) (lf 3342681)) (node (node (lf 1351843) (lf 7084333445201925619756) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 17181016076) (lf 1630279) (lf 1630279)) (lf 139104127639725) (lf 918823943845543952))) (node (node (node (lf 4765048839) (lf 1135002774548742190) (lf 4765048839) (lf 4765048839)) (node (lf 16040452239) (lf 1130512367248523272) (lf 16040452239) (lf 16040452239)) (node (lf 130855844004038) (lf 134153707094086) (lf 130855844004038) (lf 130855844004038)) (lf 9445872513899808129212)) (node (node (lf 96216999387275) (lf 6715326490739862650896) (lf 96216999387275) (lf 96216999387275)) (node (lf 9076653869361651925142) (lf 1130511269615927332) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761939) (lf 8707908146763358076998) (lf 761939) (lf 761939)) (lf 3162407)) (node (node (lf 100615985488019) (lf 7084369463003828371480) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980091053) (lf 101164197019656) (lf 16980091053) (lf 16980091053)) (lf 7315693605) (lf 3342691)) (node (node (lf 99517413499013) (lf 8265006130714777223212) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874311) (lf 127552879132686) (lf 57729796874311) (lf 57729796874311)) (lf 7449960495) (lf 819744752580083736))) (node (node (node (lf 84122371432583) (lf 918834390481076278) (lf 84122371432583) (lf 84122371432583)) (node (lf 3557187603) (lf 1130538755796418572) (lf 3557187603) (lf 3557187603)) (node (lf 15101206733) (lf 135255500439656) (lf 15101206733) (lf 15101206733)) (lf 3195139)) (node (node (lf 9346855575561) (lf 7084333429808762830864) (lf 9346855575561) (lf 9346855575561)) (node (lf 106115288719541) (lf 1130522266074546232) (lf 106115288719541) (lf 106115288719541)) (lf 1024093) (lf 3391797)) (node (node (lf 101715094462613) (lf 7084324430306089467934) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819292319) (lf 7969876220142187741192) (lf 12819292319) (lf 12819292319)) (lf 7047274567) (lf 3391869)) (node (node (lf 1515685) (lf 7527091332868290822190) (lf 1515685) (lf 1515685)) (node (lf 99135754527527676485861384) (lf 17181081620) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16577896691) (lf 774708756708950046))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 864780749256523806) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1908921) (lf 8265006131814288850990) (lf 1908921) (lf 1908921)) (node (lf 119311039013061) (lf 129752439291926) (lf 119311039013061) (lf 119311039013061)) (lf 7852679221)) (node (node (lf 110511187370117) (lf 900825483422728227) (lf 110511187370117) (lf 110511187370117)) (node (lf 12148170899) (lf 1130531059349127182) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556937) (lf 134156391448686) (lf 123709085556937) (lf 123709085556937)) (lf 3318163)) (node (node (lf 1225023080250851340) (lf 7084360451406527102992) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12416639129) (lf 1130538758749208632) (lf 12416639129) (lf 12416639129)) (lf 2072797) (lf 3277113)) (node (node (lf 828746454143238280) (lf 6641611579735509680158) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1441187619047702584) (lf 8560181037701221892104) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7986798631) (lf 3539325))) (node (node (node (lf 2483101701) (lf 810742494416699427) (lf 2483101701) (lf 2483101701)) (node (lf 59926403964965) (lf 8265042163909842763828) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162573) (lf 130853024677926) (lf 59928820162573) (lf 59928820162573)) (lf 7986913385)) (node (node (lf 1140957189) (lf 918844288233209928) (lf 1140957189) (lf 1140957189)) (node (lf 93091568025198314593337364) (lf 1130538756467507222) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134155184144532) (lf 7674737348549831868472) (lf 134155184144532) (lf 134155184144532)) (lf 3408145)) (node (node (lf 3556941843) (lf 8265060158517142978576) (lf 3556941843) (lf 3556941843)) (node (lf 1548443) (lf 1130531063778312272) (lf 1548443) (lf 1548443)) (lf 1153045214430691536) (lf 3293509)) (node (node (lf 1288081174635470870) (lf 7527136360068471586846) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1663171) (lf 91268860657676) (lf 1663171) (lf 1663171)) (lf 128108541542600) (lf 783705504496336912))) (node (node (node (lf 13221798021) (lf 864786790262095907) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 9298167925027583557696) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 127556503011396) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2072701)) (node (node (lf 918828891648401546) (lf 6420151563962208682000) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 65424767508503) (lf 16846258284) (lf 65424767508503) (lf 65424767508503)) (node (lf 1843417) (lf 8707836088069808390212) (lf 1843417) (lf 1843417)) (lf 3359007)) (node (node (lf 30238650327059) (lf 9297933715856727310360) (lf 30238650327059) (lf 30238650327059)) (node (lf 4094074925) (lf 1130537662861443182) (lf 4094074925) (lf 4094074925)) (lf 1892515) (lf 3539291)) (node (node (lf 29140078338053) (lf 7084360466799689891884) (lf 29140078338053) (lf 29140078338053)) (node (lf 1468229558381068294) (lf 1153035863212032012) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 1135037413930598572) (lf 1008913528579162128))) (node (node (node (lf 13355835527) (lf 918833290969448500) (lf 13355835527) (lf 13355835527)) (node (lf 11745468561) (lf 1130538755527983112) (lf 11745468561) (lf 11745468561)) (node (lf 1712209) (lf 129756331606096) (lf 1712209) (lf 1712209)) (lf 210014103650366)) (node (node (lf 10671497359) (lf 9297870661063897497616) (lf 10671497359) (lf 10671497359)) (node (lf 35737953558581) (lf 1130537657895387172) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056413) (lf 1153040265822011472) (lf 2056413) (lf 2056413)) (lf 3326247)) (node (node (lf 1253401) (lf 7379562404179991855128) (lf 1253401) (lf 1253401)) (node (lf 532543) (lf 129751499767816) (lf 532543) (lf 532543)) (lf 16443580645) (lf 3482023)) (node (node (lf 10847144907794593103878) (lf 8265060173910305767468) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852101) (lf 1153022669206519822) (lf 48933703852101) (lf 48933703852101)) (lf 7449976937) (lf 900803493189935128)))) (node (node (node (node (lf 1597573) (lf 900827138461597726) (lf 1597573) (lf 1597573)) (node (lf 3154485291) (lf 9298059828740921819182) (lf 3154485291) (lf 3154485291)) (node (lf 7969930299079227113608) (lf 7305658333195195957270) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 13724936101522781798452)) (node (node (lf 13490135177) (lf 918839888039215168) (lf 13490135177) (lf 13490135177)) (node (lf 1482805) (lf 1130512368053829652) (lf 1482805) (lf 1482805)) (node (lf 14832836805) (lf 17181868148) (lf 14832836805) (lf 14832836805)) (lf 3482023)) (node (node (lf 9731956873) (lf 7084369458605781860368) (lf 9731956873) (lf 9731956873)) (node (lf 12953526425) (lf 936856485035114564) (lf 12953526425) (lf 12953526425)) (lf 778271) (lf 3506491)) (node (node (lf 972878684850667656) (lf 8264925058224903012382) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953575609) (lf 1153035862943596552) (lf 12953575609) (lf 12953575609)) (lf 15638257863) (lf 3441023))) (node (node (node (lf 4630618117) (lf 864785690951942188) (lf 4630618117) (lf 4630618117)) (node (lf 11068532865973856059428) (lf 7379562420672666271798) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100344827885064449117683724) (lf 108863999754296) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7986815033)) (node (node (lf 3020005381) (lf 1135017065582231619) (lf 3020005381) (lf 3020005381)) (node (lf 134702859460757) (lf 16845832248) (lf 134702859460757) (lf 134702859460757)) (node (lf 16577519767) (lf 8560262128882793775160) (lf 16577519767) (lf 16577519767)) (lf 3277077)) (node (node (lf 10182836929063844724740) (lf 6420178589958019465240) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 2056383) (lf 1130533263338471512) (lf 2056383) (lf 2056383)) (lf 140752589619408) (lf 3342663)) (node (node (lf 104464276209814) (lf 8265042151815214858270) (lf 104464276209814) (lf 104464276209814)) (node (lf 11953940561512599404548) (lf 114358605185036) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 16040943819) (lf 864780748316999696))) (node (node (node (lf 2617319431) (lf 918829986595848227) (lf 2617319431) (lf 2617319431)) (node (lf 11142112669538808283150) (lf 9298167931624653324364) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14027415695) (lf 135253084520516) (lf 14027415695) (lf 14027415695)) (lf 14020088509751603462204)) (node (node (lf 17043571204107) (lf 7379382255796850196496) (lf 17043571204107) (lf 17043571204107)) (node (lf 65424633159703) (lf 16846323828) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101272217) (lf 1153052359644790852) (lf 15101272217) (lf 15101272217)) (lf 3490079)) (node (node (lf 100615582834835) (lf 7379481339386699038744) (lf 100615582834835) (lf 100615582834835)) (node (lf 8389107757) (lf 140753998405750) (lf 8389107757) (lf 8389107757)) (lf 1990851) (lf 3473761)) (node (node (lf 10773348923200854310916) (lf 7084369473998944649260) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630343) (lf 82472901722126) (lf 1630343) (lf 1630343)) (lf 1135037413527748780) (lf 711652308504789016))) (node (node (node (lf 40133852274697) (lf 1135006073083625524) (lf 40133852274697) (lf 40133852274697)) (node (lf 1581229) (lf 738675560435449868) (lf 1581229) (lf 1581229)) (node (lf 53331750395921) (lf 127557845188696) (lf 53331750395921) (lf 53331750395921)) (lf 17249042624)) (node (node (lf 11745222795) (lf 7084324422609508073488) (lf 11745222795) (lf 11745222795)) (node (lf 4362543159) (lf 1130512369261789222) (lf 4362543159) (lf 4362543159)) (node (lf 137453719077018) (lf 8707908156658962727000) (lf 137453719077018) (lf 137453719077018)) (lf 3457325)) (node (node (lf 31337759301641) (lf 7527172385566955733016) (lf 31337759301641) (lf 31337759301641)) (node (lf 4228243487) (lf 1153011673687425032) (lf 4228243487) (lf 4228243487)) (lf 15906676933) (lf 3252619)) (node (node (lf 15503646887) (lf 7084360467899201519662) (lf 15503646887) (lf 15503646887)) (node (lf 48933166948361) (lf 107762072190996) (lf 48933166948361) (lf 48933166948361)) (lf 202317522370664) (lf 918817891968114712)))) (node (node (node (node (lf 1204363) (lf 1008895937332641822) (lf 1204363) (lf 1204363)) (node (lf 11745468587) (lf 7084369478396991160372) (lf 11745468587) (lf 11745468587)) (node (lf 1679563) (lf 129753378816036) (lf 1679563) (lf 1679563)) (lf 16980549813)) (node (node (lf 9597722763) (lf 1008911876090257472) (lf 9597722763) (lf 9597722763)) (node (lf 29140480991253) (lf 1130534358286712852) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443449493) (lf 7674674288259443916838) (lf 16443449493) (lf 16443449493)) (lf 3211529)) (node (node (lf 14026940557) (lf 9297978747454954586128) (lf 14026940557) (lf 14026940557)) (node (lf 499755) (lf 1130533261996294212) (lf 499755) (lf 499755)) (lf 1585320401457348696) (lf 3408193)) (node (node (lf 1269899) (lf 7527082316872943042590) (lf 1269899) (lf 1269899)) (node (lf 17248559289) (lf 8707908112678497615880) (lf 17248559289) (lf 17248559289)) (lf 16577781959) (lf 98966985793588))) (node (node (node (lf 9463472261) (lf 918841537910636588) (lf 9463472261) (lf 9463472261)) (node (lf 11611234445) (lf 8265042165009354391606) (lf 11611234445) (lf 11611234445)) (node (lf 114912724082829) (lf 129754720993336) (lf 114912724082829) (lf 114912724082829)) (lf 7852466233)) (node (node (lf 112709673787531) (lf 1008918479804039244) (lf 112709673787531) (lf 112709673787531)) (node (lf 9002857885867424759956) (lf 16845946950) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135254427353238) (lf 1153056756886061112) (lf 135254427353238) (lf 135254427353238)) (lf 3277079)) (node (node (lf 99516071190661) (lf 8264852997332330070040) (lf 99516071190661) (lf 99516071190661)) (node (lf 2056363) (lf 1071984265065775208) (lf 2056363) (lf 2056363)) (lf 1892581) (lf 3457357)) (node (node (lf 319523) (lf 9298167906335885885470) (lf 319523) (lf 319523)) (node (lf 13758931077) (lf 130851279847436) (lf 13758931077) (lf 13758931077)) (lf 8389500973) (lf 900799095143686160))) (node (node (node (lf 4764852231) (lf 1008901984982138926) (lf 4764852231) (lf 4764852231)) (node (lf 11745419407) (lf 1130494775062216712) (lf 11745419407) (lf 11745419407)) (node (lf 16040681671) (lf 127556637229126) (lf 16040681671) (lf 16040681671)) (lf 141304224522429)) (node (node (lf 25840603750407) (lf 6346391609265000529936) (lf 25840603750407) (lf 25840603750407)) (node (lf 135801968320663) (lf 2097403) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564270233) (lf 1153035867104346182) (lf 14564270233) (lf 14564270233)) (lf 3227941)) (node (node (lf 10671562903) (lf 6715425574329711493144) (lf 10671562903) (lf 10671562903)) (node (lf 16980123837) (lf 81372987424776) (lf 16980123837) (lf 16980123837)) (lf 7315726437) (lf 3162467)) (node (node (lf 15369347237) (lf 9297978762848117375020) (lf 15369347237) (lf 15369347237)) (node (lf 57729259987013) (lf 108861181181966) (lf 57729259987013) (lf 57729259987013)) (lf 909415) (lf 783709902542848024))) (node (node (node (lf 9740205143286557491204) (lf 900819991971561526) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 105564794618000) (lf 936833944040112140) (lf 105564794618000) (lf 105564794618000)) (node (lf 5436416017) (lf 17181638744) (lf 5436416017) (lf 5436416017)) (lf 141304157438144)) (node (node (lf 11745353871) (lf 9297933711458680799248) (lf 11745353871) (lf 11745353871)) (node (lf 3825639449) (lf 1130538757541249062) (lf 3825639449) (lf 3825639449)) (node (lf 794717) (lf 1153055660864077932) (lf 794717) (lf 794717)) (lf 3506479)) (node (node (lf 48932092846089) (lf 9298167903037351002136) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953575599) (lf 1153022668803866632) (lf 12953575599) (lf 12953575599)) (lf 15369543845) (lf 3187075)) (node (node (lf 1368201) (lf 9297969756748374245422) (lf 1368201) (lf 1368201)) (node (lf 57729796874249) (lf 129752305074196) (lf 57729796874249) (lf 57729796874249)) (lf 7986913395) (lf 1134996726496591896)))) (node (node (node (node (lf 1597587) (lf 1134993975838007326) (lf 1597587) (lf 1597587)) (node (lf 15772016811) (lf 7379562419573154644020) (lf 15772016811) (lf 15772016811)) (node (lf 1663115) (lf 101166210285606) (lf 1663115) (lf 1663115)) (lf 974963)) (node (node (lf 1155085) (lf 1135014321366990912) (lf 1155085) (lf 1155085)) (node (lf 64325255864341) (lf 1130511268676403222) (lf 64325255864341) (lf 64325255864341)) (node (lf 134155184308420) (lf 1153035864956862502) (lf 134155184308420) (lf 134155184308420)) (lf 3244301)) (node (node (lf 3422724115) (lf 9298023783451228373008) (lf 3422724115) (lf 3422724115)) (node (lf 1414164371881738282) (lf 1130533262130511942) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 123709890961617) (lf 3522881)) (node (node (lf 156136825651212) (lf 7379517371482252951582) (lf 156136825651212) (lf 156136825651212)) (node (lf 614467) (lf 1153055654153191432) (lf 614467) (lf 614467)) (lf 1908841) (lf 878288798419763216))) (node (node (node (lf 11074117765) (lf 1008913530458210348) (lf 11074117765) (lf 11074117765)) (node (lf 12684992653) (lf 7527172407557188288576) (lf 12684992653) (lf 12684992653)) (node (lf 130306960629957) (lf 17181376568) (lf 130306960629957) (lf 130306960629957)) (lf 1693418338862694456)) (node (node (lf 112711552868493) (lf 1135030259721961539) (lf 112711552868493) (lf 112711552868493)) (node (lf 1499191) (lf 16846094424) (lf 1499191) (lf 1499191)) (node (lf 53332287234073) (lf 1153030369411907652) (lf 53332287234073) (lf 53332287234073)) (lf 3440925)) (node (node (lf 810731505810817156) (lf 6715389545532692463640) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362575925) (lf 140754334580840) (lf 4362575925) (lf 4362575925)) (lf 1876131) (lf 3359067)) (node (node (lf 1368227) (lf 7379481350381815316524) (lf 1368227) (lf 1368227)) (node (lf 1468229558448218178) (lf 8781388846397831544844) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 139104127590605) (lf 918841536031588368))) (node (node (node (lf 10134560903) (lf 819754099167117364) (lf 10134560903) (lf 10134560903)) (node (lf 131403384938639) (lf 1130522262853320712) (lf 131403384938639) (lf 131403384938639)) (node (lf 114362766901390) (lf 135253218738246) (lf 114362766901390) (lf 114362766901390)) (lf 9335178535360133824700)) (node (node (lf 9731956875) (lf 7084261372214724771856) (lf 9731956875) (lf 9731956875)) (node (lf 9076626847213796245654) (lf 891802896575283236) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761931) (lf 1153051260267364422) (lf 761931) (lf 761931)) (lf 3211559)) (node (node (lf 10671546515) (lf 7379517368183718068248) (lf 10671546515) (lf 10671546515)) (node (lf 1564735) (lf 107761266884616) (lf 1564735) (lf 1564735)) (lf 7852564549) (lf 3285391)) (node (node (lf 8412526040113556504708) (lf 9298023798844391161900) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453641) (lf 130851414065166) (lf 44535120453641) (lf 44535120453641)) (lf 7449927727) (lf 819738699561877528))) (node (node (node (lf 10268778631) (lf 918834384642531382) (lf 10268778631) (lf 10268778631)) (node (lf 7717953587) (lf 1130484879860072462) (lf 7717953587) (lf 7717953587)) (node (lf 14027432081) (lf 17181769832) (lf 14027432081) (lf 14027432081)) (lf 3219847)) (node (node (lf 44531361898509) (lf 7379481334988652527632) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416639157) (lf 1130531062167699512) (lf 12416639157) (lf 12416639157)) (lf 1843421) (lf 3424565)) (node (node (lf 101715094462601) (lf 7379472335485979164702) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819226783) (lf 8560172030501967134728) (lf 12819226783) (lf 12819226783)) (lf 7047274535) (lf 3416479)) (node (node (lf 1351817) (lf 8264961095818015064110) (lf 1351817) (lf 1351817)) (node (lf 114912455614661) (lf 9002893894868871446548) (lf 114912455614661) (lf 114912455614661)) (lf 16577880243) (lf 783715955963707422))))) (node (node (node (node (node (lf 1106053) (lf 864777994370547742) (lf 1106053) (lf 1106053)) (node (lf 1908873) (lf 9298023799943902789678) (lf 1908873) (lf 1908873)) (node (lf 128107132035269) (lf 130851950936086) (lf 128107132035269) (lf 128107132035269)) (lf 8389566565)) (node (node (lf 10268844169) (lf 900825489529700416) (lf 10268844169) (lf 10268844169)) (node (lf 16308936883) (lf 10403086356) (lf 16308936883) (lf 16308936883)) (node (lf 114912724066449) (lf 135255903092846) (lf 114912724066449) (lf 114912724066449)) (lf 3326211)) (node (node (lf 1225023080250851336) (lf 7379508356586416799760) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12953526453) (lf 140749837656120) (lf 12953526453) (lf 12953526453)) (lf 16980353229) (lf 3359035)) (node (node (lf 972861642219094152) (lf 7084333437505344225310) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 175926223028284) (lf 8707754990291166740488) (lf 175926223028284) (lf 175926223028284)) (lf 6912794663) (lf 3359103))) (node (node (node (lf 4630585349) (lf 810742501865848876) (lf 4630585349) (lf 4630585349)) (node (lf 33538124849165) (lf 9298059832039456702516) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928551661581) (lf 135251071254566) (lf 59928551661581) (lf 59928551661581)) (lf 7986913369)) (node (node (lf 3020038157) (lf 1008916274136809507) (lf 3020038157) (lf 3020038157)) (node (lf 101716973740181) (lf 11007123492) (lf 101716973740181) (lf 101716973740181)) (node (lf 16577667271) (lf 1153030368606601272) (lf 16577667271) (lf 16577667271)) (lf 3457297)) (node (node (lf 1677893637) (lf 9298077826646756917264) (lf 1677893637) (lf 1677893637)) (node (lf 2056381) (lf 1130533262801600592) (lf 2056381) (lf 2056381)) (lf 123709823844560) (lf 3162439)) (node (node (lf 1288081174635470862) (lf 8265006123018195828766) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1613893) (lf 101164465455116) (lf 1613893) (lf 1613893)) (lf 7449976939) (lf 878297594512916496))) (node (node (node (lf 1105927) (lf 864786796906020910) (lf 1105927) (lf 1105927)) (node (lf 25841409253391) (lf 8265060189303468556360) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854107422429315212) (lf 129755526299716) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1711436585663037500)) (node (node (lf 918828891447050372) (lf 6641512492847125954576) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 30239992635415) (lf 15973179502) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777865) (lf 1153040265016705092) (lf 1777865) (lf 1777865)) (lf 3408159)) (node (node (lf 84022336846697872777953286) (lf 6641611576436974796824) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 499765) (lf 1130538762373087342) (lf 499765) (lf 499765)) (lf 1990891) (lf 3318163)) (node (node (lf 55528894341157) (lf 7379508371979579588652) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646791) (lf 1153051256375050252) (lf 1646791) (lf 1646791)) (lf 1067481769849749676) (lf 1134996725959720976))) (node (node (node (lf 11208417415) (lf 1008905283517022260) (lf 11208417415) (lf 11208417415)) (node (lf 1581231) (lf 1130484879725854732) (lf 1581231) (lf 1581231)) (node (lf 53331750395977) (lf 130855843250256) (lf 53331750395977) (lf 53331750395977)) (lf 1720439936224313406)) (node (node (lf 11745239183) (lf 6420241635954756255760) (lf 11745239183) (lf 11745239183)) (node (lf 31339772813337) (lf 1130538757407031332) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810587) (lf 8707908152260916215888) (lf 1810587) (lf 1810587)) (lf 3309867)) (node (node (lf 13745439023113) (lf 7527136356769936703512) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228309039) (lf 130851011411976) (lf 4228309039) (lf 4228309039)) (lf 15638241477) (lf 3391859)) (node (node (lf 10847144912192639614982) (lf 9298077842039919706156) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874309) (lf 1153040261392826382) (lf 57729796874309) (lf 57729796874309)) (lf 7449976913) (lf 900803493190197272)))) (node (node (node (node (lf 1138823) (lf 918823944785068062) (lf 1138823) (lf 1138823)) (node (lf 7181017131) (lf 8265060175009817395246) (lf 7181017131) (lf 7181017131)) (node (lf 8560262138234951729288) (lf 7674674279463350894614) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16980549875)) (node (node (lf 7379382255801213173892) (lf 918839882200670272) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31339638579237) (lf 1130517865612050452) (lf 31339638579237) (lf 31339638579237)) (node (lf 16443482329) (lf 17181884534) (lf 16443482329) (lf 16443482329)) (lf 3514795)) (node (node (lf 14026940559) (lf 7379517363785671557136) (lf 14026940559) (lf 14026940559)) (node (lf 864792845495992472) (lf 1130517868833275972) (lf 864792845495992472) (lf 864792845495992472)) (lf 1843297) (lf 3522875)) (node (node (lf 972878684850651272) (lf 9297942726354516951070) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 17248559295) (lf 8560262102494514708488) (lf 17248559295) (lf 17248559295)) (lf 16577847527) (lf 3473791))) (node (node (node (lf 2483200005) (lf 900814488306475052) (lf 2483200005) (lf 2483200005)) (node (lf 11068532857727317475340) (lf 7527136373262611120182) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939109294114947084) (lf 114361557975096) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7986683961)) (node (node (lf 5167489029) (lf 1135017070347386952) (lf 5167489029) (lf 5167489029)) (node (lf 134702322458773) (lf 13154607172) (lf 134702322458773) (lf 134702322458773)) (node (lf 16510550214) (lf 1153051259327840312) (lf 16510550214) (lf 16510550214)) (lf 3293461)) (node (node (lf 99516071190675) (lf 7084261376612771282968) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466539) (lf 1130537661385048152) (lf 1466539) (lf 1466539)) (lf 843877) (lf 3457353)) (node (node (lf 104464276209806) (lf 9298059819944828796958) (lf 104464276209806) (lf 104464276209806)) (node (lf 13758963909) (lf 118756651761676) (lf 13758963909) (lf 13758963909)) (lf 1941613) (lf 864770297789153296))) (node (node (node (lf 4764803079) (lf 918829992434565166) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594852390) (lf 1130484879457419272) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16040730823) (lf 17181474884) (lf 16040730823) (lf 16040730823)) (lf 141304224719085)) (node (node (lf 17043571204103) (lf 7526956208386795044880) (lf 17043571204103) (lf 17043571204103)) (node (lf 93696104730989123407855654) (lf 16510050422) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564270233) (lf 1153055658179723332) (lf 14564270233) (lf 14564270233)) (lf 3522847)) (node (node (lf 10268893331) (lf 7527055291976643887128) (lf 10268893331) (lf 10268893331)) (node (lf 1024061) (lf 140754334695542) (lf 1024061) (lf 1024061)) (lf 1990819) (lf 3490145)) (node (node (lf 10773348927598900822020) (lf 7379517379178834346028) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1646665) (lf 1153003977508569102) (lf 1646665) (lf 1646665)) (lf 1957999) (lf 774702701744513048))) (node (node (node (lf 9739988966106397196292) (lf 864791194952532022) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1417361) (lf 1130494775330652172) (lf 1417361) (lf 1417361)) (node (lf 5436448785) (lf 129756868477016) (lf 5436448785) (lf 5436448785)) (lf 141304157438144)) (node (node (lf 96217938911367) (lf 7379472327789397770256) (lf 96217938911367) (lf 96217938911367)) (node (lf 3825655833) (lf 1130522264866586662) (lf 3825655833) (lf 3825655833)) (node (lf 1810525) (lf 1153049062452035672) (lf 1810525) (lf 1810525)) (lf 3359023)) (node (node (lf 31337759285257) (lf 9298059816646293913624) (lf 31337759285257) (lf 31337759285257)) (node (lf 516143) (lf 7305658325498614562824) (lf 516143) (lf 516143)) (lf 15906676901) (lf 3375481)) (node (node (lf 8486322024707295297670) (lf 7379508373079091216430) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 114359142055956) (lf 57729259970569) (lf 57729259970569)) (lf 202317522370640) (lf 918841536568459288)))) (node (node (node (node (lf 1335435) (lf 1008893184392585246) (lf 1335435) (lf 1335435)) (node (lf 11611234443) (lf 7379517383576880857140) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 130852890460196) (lf 15772262603) (lf 15772262603)) (lf 16443547829)) (node (node (lf 11476770955) (lf 1008913531800387648) (lf 11476770955) (lf 11476770955)) (node (lf 64324987412517) (lf 1130538756333289492) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443482309) (lf 1153022670817132582) (lf 16443482309) (lf 16443482309)) (lf 3293449)) (node (node (lf 14026940553) (lf 7379562399781945344016) (lf 14026940553) (lf 14026940553)) (node (lf 516147) (lf 1130538759554515012) (lf 516147) (lf 516147)) (lf 1585320401457348688) (lf 3440961)) (node (node (lf 156134677839884) (lf 8264952079822667284510) (lf 156134677839884) (lf 156134677839884)) (node (lf 1153027620231151800) (lf 9003074032256896827400) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16577781927) (lf 734170311808974864))) (node (node (node (lf 10000343173) (lf 1008900880973791267) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125925) (lf 9298059833138968330294) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871749) (lf 130854232637496) (lf 130305886871749) (lf 130305886871749)) (lf 7047159865)) (node (node (lf 112711552835723) (lf 1135019267223158860) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002839869819446395028) (lf 13959913552) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16510402710) (lf 7969885260326791331908) (lf 16510402710) (lf 16510402710)) (lf 3424537)) (node (node (lf 10268876933) (lf 9297870665461944008728) (lf 10268876933) (lf 10268876933)) (node (lf 2056347) (lf 1130534363923857512) (lf 2056347) (lf 2056347)) (lf 1925349) (lf 3490125)) (node (node (lf 352291) (lf 6641611587432091074604) (lf 352291) (lf 352291)) (node (lf 15369543813) (lf 134149814779916) (lf 15369543813) (lf 15369543813)) (lf 7315497005) (lf 900827137522073616))) (node (node (node (lf 2617434119) (lf 1008901980485607470) (lf 2617434119) (lf 2617434119)) (node (lf 12819226767) (lf 1130504670667014152) (lf 12819226767) (lf 12819226767)) (node (lf 13624729743) (lf 129755660517446) (lf 13624729743) (lf 13624729743)) (lf 139104664527037)) (node (node (lf 9961448974183116652550) (lf 6420178585559972954128) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 7010591510958326464662) (lf 1130494776941264932) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622395033) (lf 8560262136579375169606) (lf 123709622395033) (lf 123709622395033)) (lf 3260709)) (node (node (lf 10268893319) (lf 7084360455804573614104) (lf 10268893319) (lf 10268893319)) (node (lf 12685058221) (lf 6124994647185017716744) (lf 12685058221) (lf 12685058221)) (lf 7047258181) (lf 3195235)) (node (node (lf 12148056197) (lf 7379562415175108132908) (lf 12148056197) (lf 12148056197)) (node (lf 40136939708425) (lf 114358739402766) (lf 40136939708425) (lf 40136939708425)) (lf 7449927727) (lf 810737553325326360))) (node (node (node (lf 9740205143287027277830) (lf 900819985864613942) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1466419) (lf 1130531059214909452) (lf 1466419) (lf 1466419)) (node (lf 6510223377) (lf 129757942218856) (lf 6510223377) (lf 6510223377)) (lf 3162371)) (node (node (lf 6420178585566483398790) (lf 6641611572038928285712) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4362543129) (lf 1130511270958104632) (lf 4362543129) (lf 4362543129)) (lf 8389369933) (lf 3309875)) (node (node (lf 10330573028832560971784) (lf 6420241643651337650206) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953575583) (lf 7305793433487435923464) (lf 12953575583) (lf 12953575583)) (lf 1892455) (lf 3219847)) (node (node (lf 1908903) (lf 7084369475098456277038) (lf 1908903) (lf 1908903)) (node (lf 57730333745161) (lf 130851816718356) (lf 57730333745161) (lf 57730333745161)) (lf 7852679219) (lf 1134990677303123992)))) (node (node (node (node (lf 7158066364012550996100) (lf 783720896249823267) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633859947400709554314) (lf 8265006135112823734324) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 108862791794726) (lf 1679437) (lf 1679437)) (lf 974951)) (node (node (lf 1140957195) (lf 918844280247222307) (lf 1140957195) (lf 1140957195)) (node (lf 64324987297813) (lf 1130512368188047382) (lf 64324987297813) (lf 64324987297813)) (node (lf 120960776175764) (lf 1153052357631524902) (lf 120960776175764) (lf 120960776175764)) (lf 3162383)) (node (node (lf 10134659219) (lf 7527172381168909221904) (lf 10134659219) (lf 10134659219)) (node (lf 1564861) (lf 1130534361642156102) (lf 1564861) (lf 1564861)) (lf 141302345474265) (lf 3547567)) (node (node (lf 1279072875734794252) (lf 7527091324072197799966) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 680003) (lf 78074720927756) (lf 680003) (lf 680003)) (lf 860263) (lf 774708755769425936))) (node (node (node (lf 13221601413) (lf 1135001675037114412) (lf 13221601413) (lf 13221601413)) (node (lf 15906349229) (lf 8265042170506912530496) (lf 15906349229) (lf 15906349229)) (node (lf 130305886822541) (lf 108864805060676) (lf 130305886822541) (lf 130305886822541)) (lf 2072827)) (node (node (lf 774698310208405636) (lf 1135030264486920288) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 31339772796967) (lf 15570526312) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288921) (lf 8707800059272789360708) (lf 6510288921) (lf 6510288921)) (lf 3473693)) (node (node (lf 1237015) (lf 7084324427007554584600) (lf 1237015) (lf 1237015)) (node (lf 4362575917) (lf 1130534364192292972) (lf 4362575917) (lf 4362575917)) (lf 1925351) (lf 3391835)) (node (node (lf 1400995) (lf 7527055302971760164908) (lf 1400995) (lf 1400995)) (node (lf 1468213065706651654) (lf 7674674273965792755724) (lf 1468213065706651654) (lf 1468213065706651654)) (lf 139104127590573) (lf 1008885487810928656))) (node (node (node (lf 13355786375) (lf 864790095440904244) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 1130531058946473992) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130855844003982) (lf 17181491270) (lf 130855844003982) (lf 130855844003982)) (lf 210014640652382)) (node (node (lf 87420906365063) (lf 7379409277394614468624) (lf 87420906365063) (lf 87420906365063)) (node (lf 9076653869361651826838) (lf 1130512369127571492) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778315) (lf 1153055658313941062) (lf 778315) (lf 778315)) (lf 3227943)) (node (node (lf 100615985488007) (lf 7527091320773662916632) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362592311) (lf 108860778528776) (lf 4362592311) (lf 4362592311)) (lf 7852564517) (lf 3375473)) (node (node (lf 1368103) (lf 7527172396562072010796) (lf 1368103) (lf 1368103)) (node (lf 57730333745223) (lf 135249460641806) (lf 57730333745223) (lf 57730333745223)) (lf 16040943791) (lf 864780748853870616))) (node (node (node (lf 110511187370119) (lf 1008906378532118582) (lf 110511187370119) (lf 110511187370119)) (node (lf 7717969971) (lf 10403037198) (lf 7717969971) (lf 7717969971)) (node (lf 15101206729) (lf 130857722298476) (lf 15101206729) (lf 15101206729)) (lf 3227907)) (node (node (lf 44531361898505) (lf 7527055287578597376016) (lf 44531361898505) (lf 44531361898505)) (node (lf 101717107974297) (lf 1130533261190987832) (lf 101717107974297) (lf 101717107974297)) (lf 15101305037) (lf 3359031)) (node (node (lf 119307280507017) (lf 7527046288075924013086) (lf 119307280507017) (lf 119307280507017)) (node (lf 1581121) (lf 8707745983091911983112) (lf 1581121) (lf 1581121)) (lf 7449927751) (lf 3441021)) (node (node (lf 1908901) (lf 9297978763947629002798) (lf 1908901) (lf 1908901)) (node (lf 128106595147973) (lf 108861718052886) (lf 128106595147973) (lf 128106595147973)) (lf 1126035163149394098) (lf 810737553727979550))))))
set_option maxRecDepth 524288 in
private def p24256 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x371a10ac37904291b06360831d0ea21c326fbc7110dc937d620a8444979b14245e64df3882a116a6f8cd350701126624c84ec9bbb06d412581e487570e641d54dd38732155c6e941e7836a079a6e6c1b50afa37723bbc1b50eee092c6e641ef81f601ca033c067037a0b540f74def8af60f026f6c02302e201d26f5c0ed003d16ae2d584ec9bd31c8403a4de7823605ac0a4475d80ae1d726f2c50309411a7e3ba869e8e0f1e24383831c8893140c2244ddb8b1a376a1dfc39b077d378e1608dce9bc3060401b808e9b93016c6e48dce80f3016c03c4dc99b921b92358c7750d61377616081e69b8f0e8401f8ddc80f308f46e380789bbf013c6e5cdcb00e90b3620a845e80f306d403c42a787360b341538dcf1b8f371c3954ddd887e0ee26edc5671bb51dde2bf83c08eaf1ddc3ab85329b2706d402680798b0a364a03bc5a90b8d000603b800100f1376e1ff85a49bb3161c6c44dd78732374a6c5c6bb0d8d1c866c587209bab009c3b64dd3804e0eaa6e8c1b50b0a0b340f34dcf836a161c0f34dcd8e56371c0f24dcb8d323726388872d0dad08f61cd82a6846b08f411a83389b8f1d1c3714dc58b1e370e6a485478a8e178a061c241087e030a3b6c3990aba0eaa2c1c4c90965000e0258149000601d21e1c2cd0ed90a9e2c183c2812f00ec00a8097054e0ce234bc07505bf1d1c34b42dd85ba0ca416f40c9836603223b6c1b51b851b7e36f86a18eda1a826e1c57d00ae079a3aec1b5023605a416081e702921b8435ac75d0d690c8624185268577075c09d82b785760c8415b4dc18a120dc46dfc6631b7b34240d24dbb878e12ba618c15509652fc65f88beb02e230c25f8c16f02ea2fc26dcc3630a1613722e6c41508b9047e08f813c8b93134429345378b9a14dc2e44db78f021bb63b286ec9b6b08341284db38aea07726d8c5a90bc536be04a80be9b5b17ec30c4dab8bf615c430c4da981d6007a6d3c37905ad369629a85370bc5346668c8250839b06cc01582290399368e04a80f69b4302540614d9f8c7e19ba6cec1bd03df165c0f74d9b89c6116a6ccc4fd0a4d365e3c9870f863a1c7c38747038ee61c0a0d7c37d035d36561ba85e2854f0a9c09e4217837e085c00f4d89809e36226c9c2c303cd1dae00885508daf161c1e0c39b0781096612c85e28c1b183436b875d0ed5364614183389b1f18a43138cac9b1b1b6c34946d38da6362e3bb86949b130e6c1e080730e4f1c9c3ba86929b0f154432084ec9b0b0bbc17b8a2c8e4b06cc39281d08ef70d841c146898ef61a243b8c74b0a291a2e34587709b070d0c32343a987320ea21dec39b077935ee3ba87269a43139c2758442985f06cc0e646d580ba023a34ec69d0da9307e20a844281930a642ac802f039d031630a86588013031400480c898030dec69044dd89ba14525ffc503075e110a5edc369028606925ecc3611af52f56309860f0aa12f461a685b90c9519f628b84dd870e10c63a787510e3506b60c881ac885b10b426e84308cb7141c32d467b88a212c221ac0050cfa19ea04cc099086a030a5e6c5170d6f19942cccd070e9109563b986b6808f012c026804f0092011c2cc8bd517fe307c12a81f718aa2f342cb8c5d0c5a07cc6164bcd83ee31540de81f303de30b416a862d18b91abe2ac81cc8b33040402580490b3230042288bcc8b3304040268049008e1abc5eb8c2104aa07dc2cc81f318c60b54617862d18d11abe026804917a212a40f9845103ee2f6c5ec863717a51a1634286ae9b03125c2764d7f8a0611126bec28305b135ee1a183868e0b1d743824bd188a22f426bcc3a10376011400f4d778a0613b26bac44b09d935ce2ba8045077135c63bb86d28137065404d4d6f89fe105423d84428d231b3c28b86910ea535ae27d84f513d11b166b586c49adb06f40f74d6b8f121d2209bc131026e007a6b4c503093d359e6af8516835f064407a81ae8b3306f42cc81ee8d3b1db434e4723825a1c8c356c75d0d59359631f865a9ac71ddc3904d618d761d2a375c77d0dd5357e689874a8e4b1c943a386d89abb141c2234d5b8dfa1dcc35e4d598c120d243244d578b5217123c3c7870bdd35563c6813f0d161c0c1684d538b1616926a8c621190d353e2b286190a8216926a6c5350c45352e34787829a93163c31147878f0e1e243af4d4786e226723b1cd2b0b6a1e042f7868d8d1a1d8a695c34b1a55351668387789a87344c69cc3471a713506170832f04bd34fe0df81c1067134f60ac81869a7718fc1ad85c10cb934e627d86090c9134de34686a7020934d638a86bb8efa1aea699cd2707051bee3be86fa9a630e942764d2f824618042504d2d8b6a08c2695c4fb0b6a192a10ac283042a0d5c19c4d2989f6066a693cd130e29349627d86489a4704e40c74d218322054c0d64d1f8da21b6e3ba86da9a3b340c1c44d1b8f261d561c1871d8d221c7233cc6790eaa14ca68cc6650f1e1bce3b286f28ddf1e243774d17823e007a68ac191035d344e3be877a9a230d8c1c38d0f834e34363898d0b8f121b12684c7910d9b1d443664d078f121e1a682c3871a071e1c3c487129a030d041c380a70e360674347c68f0d8133fe053819d19fb04141c5c6bb0efa1a921c4c38b06220e2267dc4f50682066a67cc50b06c6069228dc08d031d146628d84d90a3133de175835f0711) (q (ReplayFast.packedGroup 6 0x3b760ba80749db723bc05489de9db300e401b849e9daf2acc1ea8abe8753109c1f783a89dab0ea439080729da7142c7584b0d8746118a53ac3630709108653a8425084229ca53aca75084e2c32062c50506b20312768c0b103393b3e1d184b09d9b15b42b5849c8b5b190c2d684ec9d9713d4724416182ba058400f46f78a1213d437b4ec9898e127a763c2af1d4d3b161d083a508813b0e2848e710b321452760c37b02c606b275fc37b02a606a275ec15503553aee0aa81ac9d730dec0af81a89d6f13d47554eb589ea3aac6b085149d6713d47558d610a2d1aa628c81050d521d4a758c1a704671b1428a422f84660c541174eaf9a0e342c1b88e93034e173c756c0cb08c537061e384c71b7612c430d813f1b813aae1a580a703393aa638a83829d4f15cc0ee4ea585e60bb450b4ea38e3a1382750c62114593a7e1c18d030cc5151e28085468edb0d54334876c9d3b11ec2934e9b8f163a4a74cc35106120e5a72ec5011cb93a5e2418e009d2b1764749c3710a1a1992748c28f0e0d3a3e1b983389d1b1a342f94e8b883a026a3c3c46b0f0d397e0918e5e8a8f19a46b245418a82151a744c4f70c9514c610685309d0f188413c8d970cc53a1628086691cb93a0e38386e904593a0612886f58d9a1bd26f4c4fd1bd10a8e18d82a29cff18844c48e4f1cfb17643304e7b8972063a73cc20d04612f4627b8bd09cef10542204e459c8a1c5273ac6011a49394e1b286628ec31e1c2f784df1ca61d82739cd071ce3142471e4e6f83a60ac2736c5d90cc939ae30d813f05b939a62868e3c8e23349c32544298e2210a2190c4fd064138fe31086631c7e18ea733c7791ab139960e982b29cc71a342f84e618796154272fc60105693976241852a9cb713342944e59899a149a72bc5d90f0d395624184fd0a55122627e80bd091237d23c3c7870cc9394e399842e9ca336dc1164e4f86de0dc44c44e1586fa3852726c3710cc6392e68481a69c9304a40cd4e478f1639166898d589c87137c2174e419a8a192271fc68b0f1938f61b586210cc538ee13c87069c731c342144d179a2e10aa70ac0e31a2937a626285289a2f1cd435f47118e221e0a606c7810e6a10ba5b7c4a1093a2d66021876696af04fc30d82da8edb0dcc18183968ea31a9c36540598ea21db402d805916ad1db63a88b6f00ae2d623a8c04b009a013c6064727809a0f846e546e78e4e0f02030c0611a2d0976031825c808f156401286950d2635c436d86af039e38441a2820d0dcd000603a804700011b9e2be804d1c22079c13c836704a21bcc37346b1804e05d46f4876c8a631c1c37482308757008c1d541478d261ac436d8695036a3884160811b0a6207843a88146880b101470a4e378da6073a709c5611c250eae1f683aa9c6b009c03a41ef804201240f74e3382ce01d2718c48d1c5f113427647438ace101c01f87428e1b1cd43864e238ace388a716c45709d938a614d8e289c5715942d24e298abe073a211c5610845389e2bf802102023622712c28305b5388e1ff83b88dab19dc34dc69b016505fe0bf86d4806300c414c81ce9c43015c16081e69c3f04e42504e1d829e048270dcd2d0da138666cb86609c2f35c40e74e158876122a709c033075538462be81e48e031a543498d710db6073c61781e503ce0d1414a820d06ce1a0438082d09c1f143c3394d6d809a37b212ec25d0b2635b2706c37b05b5051e08d8169028d382e37686e69c13145437b874a9c0f0a0c1584e0589360aca10ec21d0aa1380e275845c8a7f14fc2e14dff835e25426f1c3771a29373602b8dcc9b1f1c2c35c4d4189fa127a696cd7b0dad33fe09981208cff19fc06b4add80721e262b383b88d430dec0d4467f8d4219fa3bec09108691dde2c485a48eeb106404d477395ba2b7c276476986f23502211c42307511d9e2b683b88dbf035c36f81e48ecb138c293475b80620eaa3acc6ad00091d460698434812f065404b474f869633fa372c05b0dc91d1e2bf87768e8b0d346964743874237fa153c05b054d1d0602d8de28e3f18946c746af83661aba062c63f0189072e0d981ca83a306cc0e841c9836607220e7c1b3039d0eb61cc83ac83c306d40f041e5836a07920f1c1b503c50f161cd83c48d9f1c7c36746c38e3e1b0a354c71f0d511c263a887088e6f1d443a747118ea21cda343c7110d0d1a6638886988d071d1c341472b8e8e1caa39ac7650e691cbe3b2872e8d4f1d9435345f98ee617e237ec7730df91cfe3be873e8def1df437b46818efa1a02399c77d0e651c2e3c4870a8dff1e2437f46778eea19da2fcc7690bf11cfe3b385f88a671d6c299473d8eb214ca270c74509c11c363a084e08e171cf427047098e86138237bc73f09c10c76386831c8dcf1c2c18e46818e120c72140c6f70501084e3738212800b1a04002467f8cfe001233bc67700091a0e34180048d0f1a1c0024e01898a36626e7c05b1b9d36ce0dd8db28bff19042ff41cd8ab6073236bc05b0dad196e31f865a8243064c090421f837e087a0eec1bb03b9196631f86588517070414541ab832206aa0d4c1910351197631f865c9a4b0d3c69243b987420ee26b9c3a11ae534ee2838d3a8dcb0e6c2c38dcf0dca1c4439683c49bff10ec1dc4dfd8296007a6fdc41d09d9138e271845e802b04f400a80be9bf3138c22e4dc78ada) (ReplayFast.packedGroup 6 0x17647b48d091d2508561bf82149fbb050c168417780da13040bb4fdb8c3604fc1704fd98a1a2f6a73ec4f7084a192a10ace0d0ce239f417e8fd91c1a2b54569821506ca0d0c1c387131a163d7c7ed4e7d84c20d947ea87131a0e1c543388e7d14263e1c51d4e7d83a6306c689836504420a3473a8c8d0abe072c36886db1fba081410181f318fa2dac6148e110c4a39f27eec3431ef93f6e4a88f691d8224d27eccf5f12e93f5e33a8c3c9fab0d041c34fd3868619226cfcd9f15a93f460f8825e9d0317647404fcf93023da44e04fcd9b463aac4f24e0d856e38327e5c5050cb9362e6c58f689f5f19cc61e4f9386823e4a7c3c6211cf9092612486609c1b3e1c1a083651c1a27a41c387130e2a341c35d81391d56136433184c90c4228ec17f8f029c1b19bc7c38ad3068238345098fcb1f5e28ea7e5c36505da18841c287131a0e3ccc7d889b49c1b0d041b283870e26342c6838f69136a055473e861b0c4228ec14182ff1c19052e0a580f09f930e241c382ed067e274a7e3c3c708193dce0688f729f8b3e246d14fc385fe0a0c79842b78ce603120ebc1d7056d3f062d7864f045a070c1594fb9986a30441148ba68ba714141ac8fb8842308442e982509f7f185469d4fbd83d23c6a7ddc3411b453ee630a865c9f0f0c2c7c34fb39e8a26027d5c3c708c13ea67d489d29f0f3ecc7d5834306ca3ee4141838706f21c4c38a8d0b1a0e1aec7c38fa10a1a2d5e7998b5703493ee67d98fab06ca0d0c1c387150d763ee42868fb11f413ee61b28343070e1c5435d87131a0e38f47ce4fb784563ed60e182b69f6709847d54dfd86ca37f27d8c15501e93ebe56a82149f5b352c78c4fab81f209d41a18365070e1c547becd131cea1aec7be8d288433190c10c83389ee7342c3778f730e0d3ea673489809ed314347b447518ea2093a6fec7790f0a3cac3aa415182a237f27d3cf4513813e962da820d0459094e37982529efb048c7be4fa386ae0ce415881db042d34de69b86ca9f433d1c4c04f9f9e8e27027cecf4713a536a60a5812081e303c46d44f9b813a35fa124c31b04920b3a6f5c36d034d03ce0798dea9f33048c077c4fb069e3e5c0cd40e981de03a27cbcd4b1a493e5637686be9f27368c51c4f919b46283a7c7c3af1d913e3672f86c69f170bdc17689609f1334d41c34f8782a603d27b1c5031ec53e1668683869f070d841b1898c9f0304e415b4f7f813a3c627bec1d3056d03a6074801e961b0e945864f7b907220f42a84f798b6a27927bbce630e313dd628183af09393dce12682c703453dc61a684fb1e8e352c3254f6f8e2a1aec7a34ef98a061102222c4e709d63be4222421d9a7e087419c4f6b86c23daa7b6cd3507113dae1af89fc9ed303440d34f67867234fc10c85509dd30e947744f659a3e073a7b1c3af08813d861d784d509453d7e17b8c3c9ebb11e42244f5b86be34ca7acc1230c02128a7abc1cf1a3e079a7aac6bb1b453d4e23c8bfe9ea311e46fa4f4f84a23d360658d149e970ebc73b4f498e3a3c92744c5b31d113d1e27d8eaa9e8b34ac27d8d4b1d553d0e2da8c829e830f1c25a414780ae051a72bc36f1cad38fe1b58e3e9dbb013476e4edf87c23b7a736c36f1cd93c2e2af8f0a9dfb013c77e4e49868e3922000c021000139961ab8e649adb0fdc6b644238056108a061c03f01850a060dc8280842706dc1094f3f86963b42799c50d1e653c661a78f189e2f13fc78b4dd58b1e36c256ec3ed1ba9151e1aa85468813102456e4db3808a36ca79dc3711a16341c79d4f3d86ee3aea79dc50d1e66069479cc61b027e12ca79bc4f108d6145a151c2a304553b4627c8ed09e6b13d41a384bf0a2a35847654f3386e2198a72fc34f09f61aec689819b1cbe3492798c3590272185415a4f2f83d2369a796c41508f6117a795c50d1a16341c0d282c50cc5368e27c8da281eb0df407a81a89e53142428a4f2789ea1452792c2f707111a860b186a08ea3341c33082c90e0d041e0d38751020d1d6604880290eb13c8e07281189a8f0dac6a34f2181ca345278fc5151e3b16643314f1b82a60dec16b4f1989f6067278bc41508f6111278ac0a914793676237810480c7018c6ce406580ca117a32dc5c10cb53c4e34881a69b4702a40ce40659b46019422d431d86be08341c0831d057e093221ec437087a13b2708c04d1c213c462818f0f882a13b2786ca6901f629fa785c29f039d3c260fd82b49e0f11e42e64f01958600ec7804ee3955e2aec1e98ab28e8f016c3a3476b80261daa34bc03102de1a5c36c40318ac200c21fec3fd1dc5359e6b3864a9e0b0e543364f01832a3c02781c15903113c0612080be9dff185415c4eed832606547764ded8e4237b277ec3d707813bee01d80be9df313ac2738195001202fc01f84409af3017c01c8d79080214f41dc4ef78a1a069a77ac34109ea36e2779c4fb069e192a778cd0d07093bbe2868e691a122f6a713c3dd1c4d1d663ac812c9ddb14ec29e801e9daf3b5c5574eeb8a9214ec24385c69dd30e8c22d4d79832606541d08039003d29ce48f80b111dd29b60c9819514da35e45394e4d8a1a3932539c021004e29ca34ecaaf07ae2aca059c69d016529b6012802114d93b1e0208ec69dcf02c447344398ada10e2772c043023d10e621c80769dc715b421c83b89dc3193c24e4edf809e))) (q (q (ReplayFast.packedGroup 6 0x2cfa730c45f08c2106c7304e8d916222d400f4e8186de3dca73ac98d12a23f644fe4b578a1a0dc46858d0716ad375630d84b68b2703447408f6884ff034472641c38de63d3a020c0410b2504ce07c8274808301041ac827f1cea37541a580a7041a3e9c09981c29bab01040318e7506b209fc7f185d913023a3432e80631fc626042ec8f011286375476089d29bab18841778c3b1baa30da780c0631fc63cf44c04e8d86ee03e4283800913ca11bc0548d15175a114c5da4e758082018c4e0827f06b2029c73a834b0c7e3c040c88f1101f200245078f91176e2e9c23786bf0c663a32780c27f00820d6403189c11cea029c1a5898d008203e4031827f06b23ed47e4833114d23c0415a4fb581f200247c88bb71f6a2e9a7e4c0410c7e3c427dac6b90c523e7e6838f329ebf00245d94e758b5e16dc32e8507141d32d67ca8230978f077c16c475186de1bbc3a841d7826a075a020c06301f201041bf82748bb71aec38a810386ca0e1a020c27f00c60a340208a45140a276c1a780a7041a3d1c7d38f5f03860c7c08180cb01a234544d3404184fe018c1a88f9f178e3e7c7db8f9f06a209fc02080630bb6250c7cf900f05de39d4143866b0bb218846588d49196939d61a88e5f0f163fda5e3c9e9200e0d2c10681c304ee3e9c5e389e9041a39d27d3c34b0d721ba40cb8fa70455070e1a582b3056a070c0918fb4826709dc1b7870680830a0c1b982b3056a01041a781231a521ae46858063107220f41b78fcf201a04cc078424986ce341c37f82490e0d3ede10680a71e8e1afc37687449f6b404c0cb4fa782463ed27cfc0630bb919e601f8dae8bb709fc0318679148a28144ed834d1e8e029c10686bf0dda176a7afc27705061c1c1b38a309ceb0d9c383467980c619ac2ee8e7506ee3a622eecfa71425176e09c8fb684ff185413f459381f2018c13a431d9a4e0e1a13fc5931f9a180403190151f3e3f24053834b051a040c7a38975148a19bc7af410386de083435c86bf0d761a3c37787070d4e1bb438a8251049a06e40818231045617742ed804d0ab600940e786d10db6079c13f831d112a19e27e4c6010b26018c80a8f9f01a2405c0658fcd1a2a0dec1ae866f1f923d1c4ba8f5f14893f2630080630d761c547c68fc91489405e7c689b4a02b276c4f489c106820d841c390119a4e34927e6c60100c638345228f8d13b5164e30a85929a330dbc68c4dbf86de35ae2ec8250978f0a0c51d46178b4217ca2c9d0111b7e0ddc0c88593041a029c30b836f0bb22f1c12886ef1e952f1e80b8dbe9693002429b8a4d0b6e2f1a30bcdbf03220ddc80890150b27180403189e9107a20e46b5834f06de176469287790f06341c34786611f9a186c78886170c220ccc321866b0aa22d247fb859305b2274a80bc3771e9940563008f8ca01b058c0d4500b8b2a188a804c6a1147535462ec8d509f53341c7fb4f9d8d1e1e427a5c34b0d461ae437481051d56368c73c846508ea13bc52685af1e96292a73ac06306de3dcc6c5ce7506de362c7d94f739fbe26d273acfe3130136fe1a8860100c640441b7900d1cea0a0c1b98f73041a3e344da8dbf1ed2077c8044f8d9f2e3d1a7b9c06313d23e347e74e75a0221804031836f1f3a40347d4901520160d341068f730ef239d280acff11369404e7ca822a9f533f3c36687911f51404630080631f3d403e7a289d29feb1b0c7fa4fb39f6626d27cfca131f2e3e7a6c5cd8b1e8d403606889b520173e5c7d050098dea0932803c0a713d14016272849e9f3b28ec7ce89a10d720dbc6858f68a0070bdc3f9406384da0adc0315001891631aa3b0c46f06de17643b04ff98ce6196a7fbc3671f0d399661d8dc5186d36fe286837105060b647fb82158c3604fc6df41eb81520662031c21500c607ac1ba837d06f2269c5188e6506163bbc4b44fed869e368a7f0c61b0b0507ae0f581f31ccb018c1948fe106ae074c7328f9985623df63008f9883d709b410a81eb05fa3fb20f5c21504da2814031835d1fc207ac1bd8a310ce217647fc86611efa1e2a7ffc0f1035507ae10a826d140a018c1ae89a71ed207ac3634ffd82463fee1a78d2883d7018c19481eb1fc1018e13080629b7b0dc42868dbd1d253fe661482c318793fde14182d69feb1e143264ff381e206a210cc2bf04313fc63108e4c9fdf0f1c22d4035806a023a031c06305fa08541368fed8cea28c450285d91f4718846448dc5191d38662c586229b8713240c44c0b93fa3f8c4d042538dfe1ae210cc3670586091c70c41ed8cd60e5a0f5c3571cbd052e0d6814b1a29018e10a826d140a302c0ef8063134e0db41294063981608541368a05112e074c1ab81911b8619c42ec8063050607ac0f682b1043204bc2f18b491f45018e10a86711462018c7f5c621191d370e0c88c0b042a09b450283570ce217646e1828303da08647f4c5e31911370e6e1896880c7019c03181a89b8728c450285d905de18846588cb50b26370a605c21504da28146058fe3134d302e605828302c60b5a605c21504da19d45188c3d18520bbc160896902aa302a7bec34f1ef93f9e17789689fc3085452283071fc1199e30d86669fcb0dcc1cb425381a23da42ec82530d953f867f089b5042a29141318a131fc70db47ef4fa386ae0ce47d18135042d3f8610a8a450cd60ddc1ab83969fbf) (ReplayFast.packedGroup 6 0xa5221ac435014e3d9221ac5dd0c7e362a186c2f305ea25a2151c3650a1a34441c380cb0e26342c68381a51e663a4c09f861b0b9e1da214ac5cf04bd08be1338014812f17ec3114015812e00544c08fe31381005600a8132841f0d8c7b94015812e010400a899713e608341b68592802b005414a885710a6025c4c680a706960dc471d80cd019e0a8c7558f87032e136c18d820f025204940958299053a1a1c21a873b0d663e8c374875f0ede08bc2d8830d0a66175430f859f0c7217c423a84c2861b187439f878b1e650a8e04b898d0a1a0dc435c8d0b1a0e069409f8f330c360bd42c18950852b005442b8853012e2634053834b0bba0dc471d80cd019e39d47558f91032e13bc26d812302520494095868712a210d418686b3160e3e8c37486f90ebe0a54749878b0d820a8c2d7864f0bda3d842d08a0a85470d5432e86010546089461a42958ba2175430282a3038e14cc14a861d1e6617e43c646058c0a182c29945f9854617e40e385329f4714341b88d0b1a0e0694799862102912c1e20a863f160e13b273ac0a7008203e435c8d0b1a0e39d44c6850d06e23e860d2813f1fc23cca73ace7512a20c047d14e3b814e0dc4286834b034e1b1c36586bb0d4e3e440cb8105024604a423a89511416302e26a8d68934316342a84015841a029c1b780151da23e1a00ac20d012e0dbc36086f10d8e1e2c053834b1ed2176412781df002a0c347d086b90e0e09dc13c89a106e60b6430d8660802b010407c8935025200540cb83010d7238ec6054fb7943e0bdc4ac4fa3825200527cac2ed14351b0605386c09f0f029c1a58291032d3d366838e6c812f025c0994e0b81961a82148c2990522382c1154ed1868a3eda732ce791f2a3b4204bc09713821764732839506023e8c4e94e659382176402089cb1d82274c17486211cc9025e2ee8ec1012e070e1b7836b13f9025e053835506ee18fc07c81c31fce0c341ca8f4d12a204a45dd809717f5070e1bb804113e6286c2ec820d03863e1a7f3c0a7008203e47a68f3d1fcd3d3605383771e9a083436086f11ad53f9e4a8812905ea00520e1c1c30f1d3e8675584d91cd92d261aa83968d830d2c35d86eb0d02065c14a822a8bbb177436089e9200e03e43388ad316922b547884f4b83d21da2360c5dd0d8226d480389e91fce03448188f4a9edf2b546c5cad31e2117763608d8b130201044e5834f0bba0d8c8094d8b8bba0d3c7b745dd8d82362c2ee82671f411b0680f89e90d82401c522834b008228ac1b28f730e261c5468386bb1d56065c26c81291cda25d47d88a12a03f1b04020834f203e287c7b789caa03f0d3c80f902386ca404e6a187151e8f0bcc1c24efb93a60b944ed4097812e3bea00acba717d600ec00a4daf869e408a360cf471b5e28ec80386c09b5f0c040208a2b200e0ddc07c8c0112ea04a417a8dae8d831b047f3c26714251b060208f3d06ce27a41068a2b04f20d1c4ba81290d82065a7dbc6b90d7e1c1c37690129e8f3edc7f38f470d861e1469c902aa03b0b640ef824ea0270c6c147822a9b5f34545d38beb007636ba7f3c041139613ec6ac87830d1e300480e4fb79fce06bc02090131f6e27ca7f3c0411396274c1748f3d1fcd1a1e092812b0d0d197e2e7861b0cbd191e38787850c8d3f9e02089d31396250c1a3901d025209e43048fe6a063342c5ab502f9a72265a816c5d9196140ae0208f45139540a62d78448a04f05642c1502589f625447d9cfb31a71408e35d8d131a520a74692501d89f64072810c29f1a49407e80989da8c7b186c259416b84f21e2c3c686fb0e061a2c15282d102d618f280ece491e8e250a80dcfed1a963a22809c6091f19391e27d8e471cd1403e35d819a9feb159430c4fe79ab60a927d9c7830d1e39227cfc4fb069e3fd478c4f97802e002c0604f8b8c662afa7b2c0f900c700245dd404180820adc0314f4f9f3e1c4a020c26700813cae19f822c9e133c2415c446388c60f1c2454ef786163e5a706c019001a02fa686c50d06e20692684c3711e552d5e1b88ef680c701040d78062906f140c25241ed9f164072031c1ed1eca01040318379050620dc0f68a451c1a25d44da8b571e9d018e41b81ed148a38344ba89b506c6018c4f4833f14760bac68641ed86a201041ba8d0905f607b2684c837136a28ec1b4901b061225d42868fd90c42342241bcfb31eca20da7d0cf4513b520de7d98041106e0de414180631fce26044d38fa1069a176a7f3cfe716ae404a7f3c9db06860d8c1c38b570e253ece1a8883705f601041bc81ec9ecb0104122828d0ce207cc102820303f630a463e8b6b183638442ac80251ec93dbe7b78102906f018c80780631f663bbc41b4f8b9f163f9a80ecf8b146134361c28d0d1fb1406e020835106ea07b280cc35f070120de031828d201e3ecc1b486210a1a39a4726878b0f22341c06786bb0d9a06940a29013107620dc80bc34f1a521d6478c5015878e12c2809c6b91e8d3f3e2638d69875e35a268dcd1b0cc93a2e10d8e8a9a1334243314fcd883613b27e4cdb70c8d392e74983710a1a392a7dec56f0b8917867ce86648bbf177c2f085509f6b131c7ba4f9785063ef2165c36b0a1a3ccc16581a49ea73e5c78c4307882a3d4a020c06301f209d418380409f4f3c445214f73867e0e1a7a7c7131e493c062da8b3f8bb2)) (q (ReplayFast.packedGroup 6 0x1c941d6505f88e211dc48f505d897e14620a1c14306d208ca82dc6690cb1416627e84c50941144627d85111abe3492814c74b0d76344c78c8ef3013a40a22d5cecd0b86190c2d5505788fe149a26dc4db071141561a18f291e3e1d2c3a98d130e3a3f4c3148384a0a70d0c2da87111ee541462f7868d0e99413e7a6871a8b7b16f4309865c9e8f0cf47a34d97841a365c7364f0b868e066a0f5c4f903d53b7e0128ede93bb0d044ee41d78616075a6d4c1311b51396e27e8e5a9d9700bc7854e8b868e3b2a076c0ed1d1541360128c128e0300bc3804eaf8a1a3aba743c36b1d0d359e2798d66a0970dac4fb4df1868237c235bc5090d6e1452824c34b0339411e1ae8338a08b1aec6614f9d9f3a33ea2f0c5e1033927761a589dc9be337c40ce4e1d825e3872702ce050561410e24882b4a083352c5e84deb81a237aa362c6c50a2d40fe01f83b8a07b192c689903b86ca3aa281cc50906ca0d0433e4f939f261e4281bcf1d0a2d40d62848e52a06714241b2833f0cf940c628483650cf910c62188388a05f0e8c816c4e908b527761a789dca05712ec25f88cc8bff0a1c2ff50258a9a150c31184aea047142428b4cd78a9a150c31184b699870d040ce4cb7996e330c1eb8cd6970732dc5bd83d5170532de1f183ef196d40861a18102a03f0cfc081501d88da11cc25f896ca02715942b482b2a01b0d9418e4f1f8a123c7a220c5070881401e1a08a74841306ec0de82088a370c2c09c851a9ff3235479f88e09fcf0ee400585509fcb3cfc4bd40bb8176007a67fc28519fd38761428e1c892f125c716461180720ee22ffc6110bfd123e24784ec9fbb11b451e4fc58e423b727b3c3571ecd3ede35d8f3e8843108456140fd81fa03fc5a846c58d8a0692119c50b04660692687c3631a1d03c609a812f01e13ece0aa84cf09613e8e27984f113653e862798fd29f2b13b422584b09f271cdc28b4d279a4e0e2218ec343063a3f4a7c8c50b06c63c4a7c3c5810eb93ac628583631d613d3639b85189d37039475e4d7f882a02f423e8d7e9ccb11a430b4d359e7e34d47b94d459a8a39e26b5c37b1e41355605885b71cc935167a686e8978f39b46a28e888d930dac3644b4986ee3c82387c4f91c910a466a2864a849f0054139826d04ce242c4798901068a0dbc106824f11c6143414883011d0e244a148c01504e609b44798267120208341b7890b068a0a4448982790e1e1e4c7fb429184e609b413380151216093c471829106aa3f92148c01512020dbc2ec88f3125216d41488bc71d35093e00a827304ce24041b7890b06ee093c1718301122606b413c86211aaa3fda127c377002a09cc136826712162d2400a88f3120208341b785d9068a24a42da8291178e1bc46b5824f0196086480689129ceb09e473a476b8ae6186234bc0270d2d17f661885fd0aa10c361868fb68bfb1dac00c80f6851717f41454e678a0a1272360c6c11ccd3b46379878f1fed0a468168533195d067e7688291033d3de61b286f89e83133c7a04f6986ee06b2083c0d1020d3d961b78f688c8f0d14111829b051e191a77dc16301e93a0612082749c8b0d0c32546c186921b026c3c5951b0d1b267ec86c90e06391273ac20d068a1a02722c62104f20b9c7ee464d86921932231c46308bd38ee17382a4842b0de40f483710a1a3cbc10a82d89b570dcc18083969aaf1bac3408297045914ce6ab85a90a652f1e106834d0dd61a041478fa48d971b1c36586810de609dc5e3824c9b17362c52685b713d1362e2d98f788cb70d6c32d4d5b85e23db4724451b89aa146a6a1c347202534a68108d289a3716846314c31802e004407b4b0785ce0b4250dc123094927f66ad8e4890a70d3c80d41c385ca406200ac1c304c200523b7c76f1f2a287a3b7c2f305d228c23aac3651a351a1e201808e8bf317e4332459389f6182a21ac33d0985070e00a843506b601040e189f3068e09b450287550985070e1b78fdf0386005421a835b0082265c1a38593134e130c38a86bb1b463fe44d8443583860054020868713e6284c4c68d39086a0dc428687791a16341c7d0468780820dbc3b78687067a0e1c38987151a16344c7408f69205d1dbe0208fe3132d1a1e740836f04da269c7b48d430d8d08be27d8e4517b1070e2c980151d8208bc0c880410d0e070c4f98a1b0ed30d0439fc2ed0e7640620e1c1c306b60cf439f89fd05ca40643aac7150d763fe47c8473f8c7e1cfc2838f0e8d8309e4124468786b601045028a1f14620d1c13c82e904921ae46d18ff9148508be2c980410d0e08bc36089f28e7f0cf41c387130e2a1aec7c9827905ca0922117c5930d0e3b04020822f1456286c5ec873b9f521c4a117cec10386164c343833d070e1c5468987131a0e34e411746f986823f12360ca130682408a343c041143e29141a38d3909f61e0c3478da31a523924521812312d2132428184a1093e36ac61845f9869e17e2305c2f11be239222fcc78b0f2636bc3aa45dd863609dc80e459384da0052299c5350bc509263108248886b409450942a389f63eca117ca131fee28ea00ac435002a08bc0d789810a1a276c1b2804113960d1c15189d31df60e143898d0b1a0e3f640d28f33128604fc7f042a383d20a8a26dd0310e25130e1b28f4685470a8c4ed4435845e19cc21a42959a16341c5ab8e930196) (ReplayFast.packedGroup 6 0x16161d28dbb0cbe3fba288c5110e8222ac2c287b70eae1194236859b11491d5e3a088ab0a2213ec1d187570a32145c285880d0962055425f87e88eaf14441d0874b0af71aec689857a8b0b1d04455851109f60e842c286c70e96142428b84650eae1cae395849c8eaf0e8c6fc80cb01ca2d5c40647479a963bca3a0c5110dcf0e8427e86e70e573df424f46e787424192288c4b90a222294373834f098a41d445546e7898a1b9a370c52315a61d02288c5110dc21cac40681910e821b9a395c50b08f622aa370c6e109fe1b9e28488aa8a231cac23285110e821b9c45547418a46147456a8d308a23119427385111156148c569451189f60e8428a85110e96180435d8a1b1ff51cae27d83a10dc213fc45590290a291c1629185f48dcf0e8428c85110e96180435d8ffb024620da370c3a507423b1422185af0c5b0274312cfad1de517d61d08c4e8b370e941d08503093a3be422186010b5e02747cf45859a261aec1d0857b9a4a3d647fd40fb81f601ba0b6c04901fe0fd4039404b809600940b680748aef0d342da84f30c9515ce2b98c6d18c20f6c62945758c66316a2b9c57318c60f7c628457387e20f6462a456f88ca11822aac50120b5114e1a78d331de510ee25f9054878718fc782425b84b6117211cc58b04710ea65a1852303e318fc335400183e2000217ccd63054d00060fd8000854f155c1f78dd68473190431182bd1b91000600081ff158107566c2895d05da25920dac62110f10116321864107462682001c10b1b4100060008003155a18dc3168633008a190431f876b055e40140da84ab161106d680280598c7e13143354045965e12ac5a54003955a000c02c81b5008a18dc3198b2e808b126c022863715dd01160ea83e3009e41f40228dcb07c6008c5478079152e163c2f48a94808b07541f1907d008a0ea401182f9022a08e421d80791b422a5c53e858f0e8e2a520eac17502de2a420dacaad036a18cc2488af2836b41f455681b50b1e1244193833309263c246d9823b03aa0a9a1d4c3e31bbd0be6010802314cd0a9e3198b4483ab18cc2f28b40836b000c02c8aad0aee0f8c03c4059955a016424881fd0c66298a02cc1fd0c6e2972001caad20fa000c02c8b1d0bca2c7c2c78b2280b341f42ba83a10c8613a419b84e50376361c2c8862d168e1794640403d804204040394001865a0ccc16b81ff00022bf401e8b050c82000c6a4805915fd00f60fe800114ae2ba40268a9b03fe2bf4193833307861b8c16f803d036a0fdc1f78afb15ee124c8218db2836b18945818ec71516008c719403d83fe000457e823b007a17ac57f403d83fe000457e8ae915360f0c36e8d6303fa295c11d823915fe29c401e8af7036a0fdc83c8afa836b186c153857300b31794580403d804215541d4400183fe07f432186410376000430d80590af62bc4550804d1b2605b436e86e305be166c5898399004e01d4037907707d20e8c59282f9051a00f40da81d508a615420dac585036a3a9c0ee8b390aa615bc2fa8b330eae169c2278b36807b00f453b80fb08a22a1217ccd930dc21c14161863f05f20dfc3368b3c8b3707fc314862f16721244595445383fe2bc4026823914ee008403780fb02022a14592845108a6166a2bdc62d0001000e321863f000515ce2c8907d161d01660ff81fd0c5a297a001c23b1f7900060ff8333065a0b5c0fe86410002000c8058a6480070e8c32184e9066e13940dd800315e22a6457a804b02da16546c3907d0ae62bac2538af307822bbc02c869480070134001859516762a946e6816d0dc60b7c1e08b170e560fdc598857789222d3a1e0c3ef1c69000e02683a30c8619040dd907d0aa215cc0018b4f094e190431184b28007000c5508b3b16262ce40b6802700ea129c34a8b2b00b3358c56e400380062cec58983ed094e2caa001c3f707de2c5c2538b10800307fc199832d05ae07f4000907d00062be483b8b190af601641f183ef161501660fe8a4f14b5000e32080030c462992001c3c1000601621e0c6410c462a92001c2c102da000c3a08dcd1635000e37086e30d6a0b7c00140598c8241fa000c1fd00b207fc2bb83c115e2295454c8aed07c61b9c0b683e3000201d4537802304722a24763907a8e57000403a863314f6008c5a582391d8e2a5a1e0c1fd00b207fc39582c114a22a8454f83e30aee12c41e087291ac618cc55184911ba62a72395c57703fe07f40f386e10dc61ad416f872b0962296458d8a9f14b61d740b68a8d00060fbc2498b0a94b307f41e08a4f07c62a8483b875d09262a4a527c1fd14be29441ea875d14b2124c5274af994aa2bb41eb8aea854f2ba454d8af9054e2c1258cd08314ba2c641eb8b10a107420c52c83e11615420e1e983ed14b538663208e18969f18cc5a54b09961218b45a74b0f889e2c3a840cab107aa2ad283fc62315e92c8e3168b22a0fb190c32081bb074215d42a8507b8c662bca2bdc57b0afa2bb283cc4910c4a2c0a83bcb1b16260f5c52f505b86aa416a2b8c57120b141d623585b31acd41ce2db85b5124d41561b284f320a941c62ec8bcca0df0d8c285867ca0db0d342da8d66a0330bb480c47258ac21c92835c02500e5074601981d0a0d31e2c6898ef2a0cf3e2467d4f939f26394a832c4fd0939418e28585170b323cca81bc509206d4186281849c8e4b)))) (q (q (ReplayFast.packedGroup 6 0x66c41a84f91d191fce80c8389070e2204179836106c621ac42c8ef71031147e0cf88970682128c1d283a10e2a1c6435d868d0336065c79f84ef013a22d42238443143616bc232851e83bb067c44b802d117e0d04251801d001a0e941d0900307121c5438c86bb0d1a066c0cb81dd09de13e404e813d116a111c221828d0b5e170423287411dd6147e30b88aa83bb067c44b802d117e0d0425183a50742066c0cb84ef09f2027425288b5088e193c5fd419f833e0e543f9419f84da099c42c853b0a8615242ec836f0bc6147c4358347001a20f40ee820d04e61f1470680a717822ef40cf828f09b2365a3f9c24f0a3f09cc14687408947128c3f98123025221ac28f88378742185428284a4894713242514835874a0e842e080bd1ab9128e41b84a3106920de09187468947048c29d854d0742128c1858618906b0f6445581230a7615341d0876b0f8a01043dec4a30e8e18623b5c089031d1d1e1d08505093d1cae14182fb06e60b5a392c4770f791c8e1b786b6896b04fc30d84b48b0b11b428b43ad875a150c29d85850b491b162f18b3e8beb13fc74e458588fe36622b9c8a50a9214ec1d288af0b8616cc5618b4309d915762db8bb2875b0f641d6855d11160d941d183a50ae606444068341070e3abc38945738ae6140431f8d308ae70f64213855d87460e8423f840a875b15cc296847f0aba15cc1d6852c8abb15cc2ae852c8ae719a41ec83a3074215cc20584268ae719a41ec85728aeb16cc2da88348ae711fc213c02d115d0eb61ec80f908f622942138529075a140445780a90b662eca2aec3d908fe120c3db43d987b215cc1ef855d079e150c29d83a10b4a31122b9c3a10aba0e8c61f455d87b20f4c1f583a30e8e315228fc02d117d0f661ec820718da147c1ea83a11885147e1d18c5287b30e841d183d90e8e32dc1f083f707da32e2288c0330e49123e1d08e6687b314ec2a183cf07b20e841d18b830b4a2e3a1ecc53b0a860f3c1d1848f07a60f62247c3a107460f3c2a1853b16ee2dec1ef85a516f9109e006801901810f661f585a517090eb62a4853b0a5214042e1429d8a160da4362418388ee1f2a0c0c3a3074221e20bfc3a3074205fa016c3a307421444016817f82fe060c0c08ee315660f442c2418387462ad41ea8747158106060c083a503060a7428f84ec853b0e8c3a3857283070e9429084ec830305fc1d18c5f106e0f4c2c28c7482ff17d41d183a11562313c61f8aaf07b21dac621402d8a220f3c1d183a113421d1c0168c3f188231141f183df16ba310c0bf85190e96344c6928181030618cc6154181802600342ba417f805a0e841d18c3f0a2226843a38c4507c62d74620817f022e1d020bfc02d07420e8c61f85110e8e31141ef8c4307c62d74322828d03022fb4094817f0fe6060c6154181803a00340c0813c82ff0a3429d854d07420a7430c8c4a805b14444d08747079e004c24783d707a60f546318c6d16c62944619802d013a044c78c8de10d761b0c5f9874b0f0a1464692829d0e8100b6288848f07aa26843a383cf18c60f4c63683d716c629446198645003a004c0068019176200b4213855d1bc205fc0478bf31806059408d83ad0e9614643a08e8d051a1caa1d6cdaf0e460eb22aec51113421d1c24783d507ae2d8c08b8c62875b344c692855d0759109e2a4853b083e109c2e18c7694a3004c0068a50891f14444d08747079e0e8c009800d18a231541f783eb16be314c2478c2d14a3060c2bac117011d123e28883a30e8e31541f58c53156a0e8476b83a5091e14441d187470aea3152527cd1f1c51268628889a107460e845278c3f07b63112527c3d107ce31524d0c7470a2120de1d183a1189e0f4462f4747879e150c29d85a48e57191429d854d0c320e941d08503094a111c09185af0e0b1d1c7fd46e785060d5c737465fa0823cfa2cdc1b703721a02214c4fb08523bca2c2c6e1156e2ae43b58c6a8a2314442c284d10dcd16162bd85850cbe20da2c2c57b0b360074009800d00321cac2818e8d0cbe1c144d0878b0a2212042c2472b8a22131c3954a1b874a0e84281848708851fbe14182fb1cbd1cae1d0872a8b37166c32fc4c70a21166e2bd86e70b36143440c459b9d9e0e8c0b190248af7197c28887ef0af6286c28c84b908f2166a50dc7ef0af614441d0874b0d76344c78c8ef3013a16bc7ae47ef8e0a1fbc3a589a18d76344c78c84271de51fbe32f84fb204515ee32f857a8fd302a468b47058cbe0e8462085110e0a12043f747058cbe17d4382851109f63c6435f86bb0e6a1d2c28b84df085611e43f447ef8cbe17d438285110fde11e43de834f09f641d474485b309be10a23f7c0a90a2211e432f85f50e0a15ee28884fb07421fa43a584c70af51fa61d185190a2e12fc28587ef1f66204a2fac7e90bea0e842908ab1155e34c2382c7050a220e8c1d0883710f31204045840c906f13ec322853b0a9a0e843e287410082356430c878309461a3c7fe47058cbe1444322853b0a9a1c1441b84810f8a1d0402086090c32135400e800d07421fcc094813d17f920de32f87e987423102382c3a10e0a31023b5c51f1a61197e28884c70cbd1d5e1b283848cbf197c23283a107461034322853b003a00342a6808d01161b9c3e280410c3204f425147418f8a0104435465f8a1211941d0857b0f16) (q (ReplayFast.packedGroup 6 0x8720b0c00d02c104de0068136842f003410b4239801a2f520eec00d0aa1007e006801e82ff013402383a280f300e42008f110771016607f8d88809f37b41d5400195aa016400081dd157a18dc55640019582081c56081dd0002013c03c8a631c56162c05dc58d095d01e652e863514ad013e52b80bb03ee298c0bf8e190c522992000cac103ba07dc000817f017638645668ad10c522ab2000cac103ba07dc000804f15c208e41ec807915c908e60008ad715b20cd4196833307e60fb41f08c1315b62b7c228844f0ace108c0228a8304be2b8c16c8ae704960b0c421407980022b5c0268ad909d213943588adb0ace08f43b9807904722b9a11ec00115ae2b6419683330846011416c8ae7058621d2027cac103ba07dc01283c307b2013c211845b091e2cc4582823d15e9123e012804f0846116c199832d05b2000419382b3091e2bec577829b0586285a247c62f1559116e5818b2f15e62d2c76e8d8d1b25108e1968333095a0b5c70c404f957a2ab4012804f16422bb411ece290da63b72027c025009e3b7c34a86931ae235ec714823d15e608e45a543d995820774715858b155a2af43178ad087870f0c55e83e115690f0e5608ddb157a0fb455843ad88461c8401e43a3809a41aa0eec3c315a906d627d8df08227044c01a417f865a0ccc16c84ab05ad02ee0008641064e18fc19985751fe901de7c4819c805b131424e4019801a02d405d401386c608ca006c6e10026077401683a30a12006403b84b907b2203425a86b9001a14ec0918cfa80ef06d403b400d80321b84009800d099204e41ec87470a8501de0bf8e4d019601da0dac019001a186c1d684c907b206d21d6c00d07460eb20bfc01903ba00340bf880c875b056425b40778dc2004c01685091ca61e4439b8077074615bc28c4019902600b437080130a1215cc23285170e92341c81a87530e3a0064317838880331b841d6801910610eb626a800c83bb077400643a58e3a0e861a09018805b00b400683a501120e8c1d084810b950e9600c800d111605fe26483d8805b05fc016801282ff003400c83ad09ae05fc445402d80321ec4006802d03ba2022016c50909ea11dc28b87491a1601dc1d183a51d5a2d5a006c00d0dc2004a00ec71314e9003600c800d08b61d2c35d801d005a1f8c2188cfb0f3a1f62016c50f00323a2c41b82b710c1007600c800d005a1fe441b889c801b12e400684bf0ff1003600e800d0e8e123c30a813c90d719cc32d445b80ee0e8c1d2845a908312fc41bc2f7086313d4218445b8a32119422d4835867a20d225acd0b1a0e33e425a8e52906b0bc41c2443188623ca23ecc7d900320bdc17a88608fb300643f182f30fb120c63398c74904713d43d348138dc213d4009454d86e615323e5c2fb1af91ef62848e6c8f4f0dbc838401984da00623d0cc27190e092c5ef45858a1216123cec123106d1a7635d874b20b9153617d8e248a7714ec2a683a10f7915265da8c17045231fa1d4c0a7177509de310906280331f2c1aa827300321524133821f0d3a11941d486e100261e740c883770672142413b87a109ea204a3d0c7a10f4e0d2c1b78d968f3b208c27a88130f3a0db43d347cb8dc2004c139869d04ce119427a88130f95208e27a881320e21e9a409c5090a2e1d243a58d070d763adc73688228f6f142472b47258c463faa2e5c4d5081915ce03b83a51fdd111e25f8514875301dc1d1902d0c7e1b841d483d90026111c2328479106222bc284906c888f18fc37085490a7617142b9866b16850ea61d487b70e4a139431f83a50742043c22385490a761712223ce0d088d0ea639285490c7e14ec2e5857307511ede03b8b0c8e4b01dc81746e1875a1b8434ec0771dd115ee1b282f71be115d624a82b085230a4474945738aea21042db88ba8a8715ec4574427a0a2146212dc4f50d6d06061b886b680ef150c2a485e300ee0e8c1d2825a80ef150c2a485e3030214ec213852308fe147423d85730c7e34c41928d6504c201da2b9c51d0a4615cc34e8d310a8614ec2d283a307424204560469d87460e8476b820707460e8434e4427884e150c2a482670bc5109e0098465030212e42a185490bc606bc28c87490b9e13d41d183a5179a3abc1b2880886230d2c6aa41839a6e069a0c0c5490a86178c0d783ad00260f642e783a5074206040c1880d084e0dc474984f50a0e2f343c584650f6e1aec2218835013a41244184183875a0e8c1d08479081a022c1d283a10622060c2e084408307004c3358c6b005a060a188c5490a760e941d08e0d0886112428385c4830315242a185e3035e0eb400985cf09ea21ac0c087250a92150c2f181af0b9e13d42848bcd0a2e0c441b8874b0f3a3d54409486b875a004c1ec880d114a0dc42358bcc90b30d8c7ea472588d61c923fcc02d0ff120f627a834120dd1f2e01687ca8f6f11dc23887b6903311ac82f47f39f6e1d2a34ec69d14a51f167a687828e8313d43a745138a263584745451f85f60e5a083c36d020d128e1bd81531c4907761d181551d82335a0cfc19b0d7640ea009c4a30a92150c29d83a50a9a0e840cf8897068200b445f81dd00261d043e282f307121c5435d819b032e368c277809d014e22d422385c11ef5004e0cf8897005a22fc1a084a30a92150c29d801d002600342a680190fe61c5428f86bb1ef6) (ReplayFast.packedGroup 6 0x152c29e854704da171a12fc1bd037e097a220c1910c7e1f42060c0f90016005c05f80c10b8234ec20a85f508f61244220488388ee41c2436c5c1048521761c786728fff13d4838479588ee20f23acc8470f5a3f7c402453b8b82223207bc011002e03dc0de87fd0f32205423b8bd71842092c63344db81a234da26bc341070e1c4c38a8d0b0d76067426c84f5102a21546f587c0887b31fc63385eb18f110ee5fb8bf30bd22fba211c34109f2066a18ec46b10790b8621e8d6e843b0d3c2799067053e0c720d8c85f117e219c0d8885d074239cc38941b1917e219c4368423037a07040d8837b043a136c0a982e10c3614ec3898d072069087645f8867087621b20d8c8bf10ce21b421184f509ae22fc433886d0846220c285836309ea1e541a081b1117637c48338db9043a046c25f80510eb1135e314863509ad108e3ca8341036203bc7d087790f061e1468587370e3a406442e853b0ffe0d8c28588af034e33e4028811b084514ee0de81c106f6058c29d82d68caf195c38a48a586820e1445a87150c022292531c601113922fe1bf88be914b1aec4524a5f814e02a44194a5d837e07045638ac90671296e2698d9894b30d848294a5780da0fe252acd271a552946072876589061d9250dc1c10376285e7cc82b29343048c80748bf8cda37a245dc50b0fb122de2858bda916b40441c248af8a1612fc455c4f30a2922967fd889d8246416244bc5090cc9222e10685d90ea11f6e0538196823f047c42e886f05e21f6a404c82b0ff620fc41c883306862022441c6090ffd0ab626882ac9103188444147f58fea20fc43cc5b3106521d633285e70a2d1fd62da85b7116d1f5e3e386090f511f461bb83551a7d1b8e27f86b08603306c61e82990601195e35d8d131b5e34a4608460b86f20a52180c29b01dd0b9e0058017017e196c7cb42ad88fe1492153c6811d5104ce1a3860a823f047c17382e50fbd047e3eb82eb10bd00c6242852c803b03e40058017003a0a9c018811f017e2e9c10386331761047e15380f9037a070408f82d71b4e0dcc13a411f837606f41538031003a0af41808ba3174a2e9c5a8855f053600940e786d10db6373c6c98bab095a2ee2018c03106e60de409940318cae0a9c00e80f9037a002c0e081bb002e0af416c82d7017e2e8c5d28ba7023e12542488ba1175200c436886db1b9e12b45d5411f803a03e400580170cae02fc53481bf14d60a9c0e081bd05ae0ce45d38ba503762e8c5d7811f17420a640b982ad031e18dc1038bb0855b1f5c3e886151f1a1fd208fc2ad0936047c5d48179006615845a883ed1f8a375a32bc0f90016005c00e80bf176d0c163398d64854f03e40058017057a007417e8305017e0a9a26dc7d70c121fd2153c1bd174a06ec5d1800b003604f45d0802f09b60a7c5db820504062ec45a8857d009a079c36e86e31ac60b7c1538d6d175212445d744db837a2e940dd8ba3040a080c5d88b510ab215f40268f568703209c09487d0860303e40058017017d0ac607c819118622aac13fcf0d0406294a00ec0a7003908766878388803b09fc10e82fd0602209c415833d05620e040d787fb003a06f40df8294870309fc10e830110560bf4413833d10420d841c087131a163b044108f650ff50ac61bd83790ff6208406884da843b09fc07c821d10420ac41bd87fb186203445e942b1843a09fc5558aad01f234fc13a8393187908760dd827f182200ac0de8c1d15562ab42a585450a7a153c0e082bd06f23cbc10e82d905621b746b881cd185e30d42af8c390cae1712158cdcf095a30b213fc54b0a8a14f42a781c103760b8c05382b104fe0de4133882b0b8a0bcc31f882706b20874159864f15a509fe053827f1d821fea13fc0a7104203e40d080d1186209fc3e888750fa229fc540800b00360dcc69f8351027a209c0948bca84ff029c171827f037a056416e42b185c603e40de81c105620b641b9837904e90ac605382e3056209fe30d81bd03823c6c3fd81591b4e09fc41042b1814e1f4417181c1037621e417a882706a20ac415981230c0203bc2e9883e90f31f4443ac2f71055218655382291585097e1bc825e906f09e458348318c2a387a409c6211225203683988f10b6623d2404c50b20e91fe6020892083d71ae40f54007801e001c06047e3878e3c1a3eccef10349144e28584f5097a144a3d8c4f9015237c23cec3611a691dce1b18f851bd51d1e23e8df48e4311cc28c471181ca06aa338c67119051b862588461027e173c6de46d3874e12047e346b188f614aa326cd570c99177e2858dea8b970d0c38883868b2718fc2bac1911e2115ce2d785d2833f0d040cf456f8d763fea2a8c4a11dca12722a1c365067a164a29dc2e3071113a635d8d131ff634bc32444d786ca3c7a1d6c3e90759090631f84e504810216042807f003d09062e185c50482307a25ac23f1a7d00ee01383e9009a3b52006c09500760032255c12905e23db40cb448f8b5216440ee445b98d22f7c07f8b6888471de43c18d0b0d1e405c0d340618a1a01821ecc6b90ef23c64779809d0b5e3c5a030c3711a16341c5ab86650196173c796400d801a01821e1c00d1fcd0eae0068f6681e300340784151801a054219ac00d1ffd0cce00685de85870034730423d801a3fca0a5c00d029503ce00680f281d30034074421d801a))) (q (q (ReplayFast.packedGroup 6 0x11040dd8c1704de043c21f804706ba08c2087c1bb182e009464482c704be09bc060854b0a7a2f74087810b18ce2ed4128809304af107c21285c718fd09465ee8257008e1bbc13f835d04a2211c118c23106821c1a049c223012602ce0598c2e846306ec60b80250882322416380470dde097c137835d063e0c6c18983870e321a341188bdd04a2095c0858821176a08a416485ed0da21b6c70842318376305c644825f018215140058017057e00ee5da80c7022a319c01282c7083e141c118803b0cba312421e8e2b1bb60f3c6ec8c58857f032c0348c890376305c163825f013a046423282be858f156c2af82c718fd10fe111824704d2208215fc1bb182e009464482c9057e17c2164c1cd039e31fc14b82c78c9e321215fc57d00a61b4436c86db05be079c0f782c9058e0f8c6438c07095a3162112c0470dde097c644826f0376305c13f835d063e152c29e882b044a193c2e38c850abe13ac61b8269040a080c4238c7916ce08340128707052e0afc63384870b42221a15fc1bb182e073c134820504061b644238c7916ce0b7c0b682508463107c088843f16ce00ec624422584be09bc13f882b008e06ec60b844101820d7463f85490b6216dc112811502221c1c633843d16ce00ec62482051bb630dc62c82bf0dc9011e12f826f0376110413f80c106ba0c7c2a286e90e261d7c26184d7070e20ac02385af0b6216dc2a4888d022a04442838c67087a2d9c32e803b1c560ebc62440478376305c64480c118fe17b411885ef0c9e02740158465190a13ac61b820316ce046402683f50196011c03944eb838206ec171829b0566217a26bc27f06820d2c41544c38e260c541c3882b041a09a442344418a9615140de825918490e060dd8381061e3ee213fc27304bf030413f87ad06820d9422083870e26342c68384c309ae1e645ab8f331d2a032c3d1825f0c421eaa26bc0c106fa0dec3d18ff70f551106060827f0f5a0d941a083870e26341c26184410f46176452e835b04e911060de81bf052a1102261c54b0a8a173c2f18e93088306bc3cc427f818218fc2a585450016005c1aa84410f3209fc3e084f506e2130c69f84eb09ae173c2f186b7179a098c25d846508d602fc3d98bff0f75135e1aa80c114ba176413387a28987152c2a2854f06ea0dcc6ca87a30f56188c6a842e78bb2322213fc66901820d5431f8545037e153c0e0827f0f2e1db43d586230c422d3419c837504ee1e8a13fc0c10cd211043cc83550c7e06fc0e08eef15a63a3c3d54277848a152c2a285d91fd103de68e8e94818303040d780f7053e09da07bc27701ee06fc0dd88050a1611dc759882b06b609fc04e80a90a76090a13fc0f704ee142c23b8eb310560d6c27a85170e961aec0e081bb033a06641a381231dfe217a060c27701ee09fc0608847100a13d416cc50b0bbe11dc34840c184fe09dc16c836104ee09fc31f80c101f20b6417384f5037e06ec37c84d71a02203c04e87fb06b621b2173c0f9186206fc0e0850b01a21dcc53f8be10676217419c42d98f2a1ff214fc477053d09fe13f819104ee03dc31f82d906ba0d9469f888d06b6130a16cc47709ea0a7c4418846853f13d481c427f81f203dc13f865b04e909fe06080f70ce509de07b80c10c7e224c13b885506c21be4458857510aa03e4618881501a229fc7884277818203dc449863f068206f40df83650df20e1c4588713035e205414a832b1e2103de1338441018203dc42a8fe3102903de22080c101f2152c2a2827f06ba0dcc2f18277053e03dc23287fe853f110413f837304ee03e461880d1071e2f8213bc7fd108613d423b827684ff110407c8c3106aa18fc2a58545037a070469f827f0bc611dc56382e70ffa13d4831861b053e0e5416c42e7955229fc1258ac684ff18fc1aa8d3f01f2110461882e704fe0e5a315c34120cd182e22a84ae898720ac75b850909571aec3a58f3687870d1c6d142b98996415a14fc6210bb2210a104c3790e4a21ba060c29f0986082433480c1001606fc00d81bb057204f4255835b048617041e1888c8957006c005813d003a0c3c08f8ba717d6029c1c043c3868206fc0dd87eb10ca12ac52f835b0486193c82c42b98a02152c2a2853d0a9e0ae430a84c5005a415c1e142b986b207040dd8f170bea35bc327849305710a7e26182090cd2030431f85450a7a002c20f829f06b202a4305846f175a11fc29185a507721f7c443429f8016006c09e829f061e047c0548ba6853f18fc0df81bb003a0d6c121864f0152182c5d18bb717420a7c42f460b837e070405486f914d2411a261c2090cd20304280863f037e06ec358862b180200741ad82430b82182c261475986c61be2305c1bf01f207047bc880501520dc4534875906f20ce2261c1bd037e2194446880f067a130c1b28fdf0e26182c427462b8a8a153c311862b09a6415c2fa87b08c57134c2a2853d20ae16943e880a90c551f7e5d78ba907d62ec23e8c0a917711ec62a2853d0b4a153c311887b114218842d08c7a8d63140426688308c572ebc3158bb08563176442342098a0214a426985450a7a1404295847f0b4a1ac406080f90c7e002c0df80110382023c10482e30fa222ec1ad826105620ce41ae8a650fbe1ec43f54a6594ca221c3d888a094cb01b45b548bb8a02152c29e85c7003a35941ac830e8fa3) (ReplayFast.packedGroup 6 0x6f42a7807106a20e5c023837306ee0dd43d585fd0f46176464f8be9196208641a6826d0f3d01c612f87c70a9614f413685c50f3e16d429e854f0c321f5c67a406f89e6172a02cce6b1e65013e26284b2809712fc6dc404989320edc776403f8236014433b403d80a2024433f402f807a31ec0178c4d007e0fbc5b48049009e30ec01f83cf005e313401e8c7b07ce31a41ea8c5d00b20fbc5b4805f07d631cc0fa8117184e37845fc80c90da21b6c710804a809f00f463d802f189a00fc1f780fa807f00fc5b4802f189a00f463d82f9009d016601e8c7b0af21522027c6dd0d2a00fc5b4802f189a00f463d855700b231cc3188637191630ec6478101072a01bc1e0804f02ca2fe415581f3061e309c15e81e680df01340384059991e1a5401e8c7b159e2b442cf805918ba01bc64385e918d2148c33585051ae901be0178c4d007e2da4013803d18f611645ef816d0ac10166394802f189a00fc77e8b68807f00fc0fa8c26807f00fc024c1fd183100fe01e8c7b007e317402486dd0406135c61d8c731b9a012e2548c08807f00bc6268033007a31ec2ab8203187600fc394872d1ae237dc0e782e91b9d00fe01e8c7b00b637ba01ec1c9012a17bc01e803f0d2a01266b1802f0a7500fe0fb8c27009a00bc626803d0d2e2fe40138edd009631cc60484a918ba07dc6138e1b1c521254645403d83ee309c026802f189a009c1e783d707da0fa462e8c7318d216342548451181238ac1608c8b1c521b4436d81e1089e1e82017c03d18f60724017803d18f6124c01f8c19040231cc61d849b0c6a322a01fcacf15a23c44012802f007a31ec2b380431c460ee462e840718d200fc613858700b201d45ef403f805e00f463d849318e6010c7118c5d0936322c01f81f9187500fe2af80251dbe0a6c71b403d805e126c645803d0c6231ca01ec493005f01bc0178c3b0092177c63d402f809231ec080807117f207ec60c80c304062da4026802f007e2ee407f8c8b1d961b4436c82df007a07bc6348bdf1a5a1772017c1fb1832030c1018b6900de04545dc8099009a2fe476586d10db20b7c01e8c69005e125a08ac1fb1832012463d80c304062da4026806f17f203fc6458ecb0da21b6436d82df03ca0e8c12280f9191e0e547408c810bd631a4291840481ff124403740c383f6306406180fb84062da2061c04918f6077c02683e307ea3174634844f01861b4436d80fb03c9030e061806e81331244645402f80de2b3c56883fd190200bc11082291772045404c848d09d900be0248c7b17f200bc0ef86af0da21b6c0f2844f01f711443d0406f81fe30ec07d804918f603fc61d810118e601bc5b48bf9004615640a38c27009a35b438086950d2604fc6b886db030e073c0f3828d057a0c3c1ca8c8e828f03fc0f98c3a820315f403840ff8092137463d40fb83f63062038c1f3184d01be639804909ae31ea024c1c917f205d403880fb18d22f7c07f8023009208140ff81f7187630646138101053201bc34a81471ae230240e784a90a5e317402cc3dd00b103ee3a18205177230ec014820716d204040ff81f718320a6407d407180e207261038b6880e331cc0ba8bdf17f201a4024802302e208140ff81f71876063c60c829901f631a422d83f300e213ac34a8c5d1ae20ffc0e788cd0ab616f408c40fb984e2f7c0248743177203ec34a86931ae21b6c0e481cf039a08842978c8103ca10e43d044eb809201c43498d7b0dae13aa0bac1750bdf07fc60c417597f205d4275c1f7184d05d61038b690bde317422c8451190e31a42c08205187605d43ae83f309d630222f7c20716d200bc5678ad100ea31a42f78ddf07c238c463945ef82de02561028c3a80eb025463d820716d2081461d807507ba0fcc62e8c7308b2124c2548c8717f23e1c6044075812a31ec1028c3b040e2da4012804d020201d43498ddb092f34b462e4175840e2da4012804d020201d434a8d711c52322c3498d7b159e2b4436b849718b904060ba816f18e6124c5fc40c389222fe47658c8a812b04045dc80950216030c2f58c808203032c2f78b6907ea04040bfc5e902fd17be1018c3b0c6e31cc2efc4910c66322a2eec45118b916f66e38c808ac3113c6344549889e321a29dce13189913ae2548c7289bb18dc63944d7840618dc61d42c582360b140b4814889870d3481e444186ca14242fc443f8682137221ec3431f090cb62e782088637132441842ad89fa0ab218bc4c5095d0b261b987ca805b13f401642c78a0e16f20e8c56103a10afe1a28d5684af08a4323416b85d205aa10cc24b0431094618b85dc84630d347d2422788fa3c44701819503260f3400c801f076a3482104c41508fa117a087c4c720290306060803b0a8a153c10482b081830d0c06084fb1bd20d74196832b20a63c441be826110110306196832b1bd23c4442a884f0167142483a403b807632241c7802b0cd9011e2a585451b2900ee2a5854504b100ae2a5854504b2097c644826f00762d9c0888bb5022e319c087810d17ba02440dd8c17005611041638047018219141ae843f0462193c64280b3044e1c1c16485f7052e1832059c02b016508c6103843c844b152c29e81bb0b8e1524419410f8a9614f412b403b991206ec60b825f04de1104060831f0a8a002c00b803b04be09bc13f810f10560d2c112410f84be)) (q (ReplayFast.packedGroup 6 0x3c600180f081e7000c0a840e980060cd2064c0030665031e00182c28127000c11e40738006052a026c00301e500ee00180e88057000c0b04021800604da00fc0030471006e00181dc802f000c00f401180ae3742005c20d1b7d000e00880030036002a008c0110006002c23e801718d606ec60d81bd1852141c371841501f2032c086810b16d62eec60f8021187a081463e83f502fd00860de8c2916d6013401081bb183600ac32c8c8d06b238a414d86d910ce0b7c238807280572b4c31f8d80802f0044005800308fa09bc134853d0a9617146418c6b0a8a179c7f4400b8022000c2a5853d0016170c641826f0fe9002e0de801118522b545698147000600ec69f835d0056002c072837d17c20ac4125826f0229002e001826f15aa2b4c69f802b0376306c2a585450a7a002c2a780170b8e031c6418d65177613bc28080ff0452179c7bd834120de1fea01dc0110376306c0a380030a9614f40058017063e0d6c79085c7018e320c5dd822904d220cc064842501f6120c635401182da09fc01d80030022042c00dc41508fa152c2a2817508bd004601d816d0a0e18fc001847d0e8e307c329801104d2006c69f83af0a96151429e88870b4a0ac42f185a116690046008801b865605b4001803b0a0e1d1c31f82e10ce50046001826902da00ec28387470c9e194c31f8645083e006c69f83410322294c080801114da000c07c81bb070e29a45658aa70e26157c0498707052e17dc30681ce8077000c139803a80f33a2403c8778807700ec33640c989e2047c1a0810108d641bc69a87fa80770444001854b0a8a00ec0d785e3019203ec08b8103108e2234188882a82070d0408141178e26341c0d881170f7a213a0d8c7bd1041032607284830191045e7db87148077000c134803a81170d9469a403b822219cc04581170075047e4158311108d045e15883410361022e2a585450bc6005c088800b018e18fc04580030906045c69f833b023e06c46338bb5084a08920d8c2b106ca0e1c08a87130e2a341c35d81b11e7e3a5440741b19d2a1fea08fc0030906152c2a285e30116006c08f81bd001606ec6328b6518fe30546118e27009a315c1d685e9188e388c63b411f802e002c0638bb2822f000c2418ac3156e179c563411184de000a045c0030a9614f404540799a0e3a5200dc0030a9614f400d8079011709bc2e3407980060444086811701f2152c2a281bd00f20b345548a7f14d2081c0298091157e15f42f182450dbd01e600d80030222043408b854b0a8a14f42e680790482307c28384e30b8a096425a40798a7a01e420080008037000c088810d022e14f400d8df50892139427380791bf1006e0018111021a045c0df81bb00360c947018d790486108453488611065006e001826f028e000c08681170a96151429e816d0c7e022c69f825909c6118403c85d30006044408b81bd0016006c1018207010e04f421d849f094e12a416e811f0701022e001853d00160d6432a86510116021c1dc800b003604f4252417584d2178a0b6c66d028f09cc0014115904234d4427410186c20d8c3fe40ff905602c444640fb8a96151429e854f11263dec458879d10a90326388846109522942061c34d17a216e472840718a12007202ccd070f79011e6838d0b0a1a01640d2401d88ee41b2001c00304be011c2a58545003a206c0d7885b0bc617643368c88803b0074001825f00e23f8c130885a818304fc6ea401d8006097c023889900e209d441f81af1036083c286801d0e26341c4408e52817f142404cc4771d65011e001807104be011c136800b002e20fc05f83a8808f152c2a28393071e099c42d85e30185000e12f80030cda011a04ac5b309ee01d61b285ca808f011c001807104be01d445f88530dc6223203ac01508ee01d413080950562322204ac54b0a8a178a03ac1bb18362b5456981bd1852151429e854f038209dc0608d3f046a0eac11f8bbb0362320c0e68301043a1b44171835f0db60e240f187190afa16047314047800609d412f8071008e22fc03a4047808e01d67a2882a808f3d1441c8477107a0252001c25f00060d4c1a88393072214f42a585c50376320c2da8301104d000e12f854b0a8a14f4023807504ce026469f85e3000209b42e280030ffa3c043fd400389ca01c40058d150192000c52f8a790b6a21e2064c00b002e02fc7a840c38bb2297204cc25f0a9614f404c8ac304da171204cc19100ea16d413687fa812b06bc3fd407584ce0684023807104be152c2a2853d0a9e17f403a80d114fe2a0469f407580ea215423b850b20da09b441040758a96151429e85e31e5a170c42785b3158a2b0c69f40478a9e14f42a583770a8a0dd42fe8047071e01c412f826d0b8a01d43fe87fb0bb216d4679407580ea3d0c410407581a217645f4407180e202543d6838d072201d204ac07105c6097c1b287c706860e0c38a8d131d121eec04a8325064e3c4204ac7c706860e0c38a84530f8e1aec0df81bb0b5e16d43cf8f7f048501c612f87c7037601c43d68343012a286c3d483650cae0e1a04ac25f00e202543e3879f0b6a14f42a585c50f5a22fc338409584be1f1c03887ad068606ec13083570f461ea432b8bd880e301c41c9838f00eb097c3e3854b0a8a14f4133826d0f4617143cf85b515861b1469f407184be1f1c2a585450a7a) (ReplayFast.packedGroup 6 0x12ec7388f0b1016200c0918f8f06061dac40881110f3503ce05c808101e63cf407a40f3827a142427a839f073a1bdc70484b90d8e1e2c07940f5817204f428484f5073e0e7437b874b0a2e1c243c181c90d86382440e84bb069e054478c8d251cfa202c09186011ec2204205cc1f3027a0e7c1ce86f70f1639c43ee80b906e20dbc3e681fb01ea1f5205cc1f3027a13d41cf839d0a12382425d87e70dee02e20f9c13d0a1213d41cf839d097e382205cc4b90531020609e850909ea0e7c1ce8e09010202e425f87e08103020405c813d0a1213d41cf839d0dee382425c86c70f16201c079cd0d1e723cca040c0811ad604f428484f5073e0e7437b874b0a2e02e423b87ae817304f428484f5073e0e7437b8e090e2a1e2c0794081810204f428484f5073e0e7437b8e090e2a1e2c05c80f386820d9481a862f070902e609e850909ea0e7c1ce86f70e96145c70484b90f1621c43d7836b08e607944444081827a142427a839f073a1bdc3a5851708ca0724361878b0e220394790835d0cca173c22f841d01e60204791809d0172330c824882c839304f427a839f073a1424270413d839204f444a81f30fe20d9411e88b30a06089445e84fb0a8621a402087c305ee15ec22982df813a16bc3a3425581ca0822112c63f039208f44598575044908f60e4813d03e61fc444a836509f204cc434823d056e22f211ec1c9027a025444a4227816215ea112c1c9102e143409e889503e61fc41a082f71e4a1d5438985cf1a1608f45ab84f9019622cc104825483e707240f9850d102e3a6c12a41f383920e64113887f05be215c17c87c3044a13ec27c88bd116618fc0f94225839204f444a834106ca089217cc1c9027a22541a083650ee60e1c40b871302a6341c7f08e5285bf07241348255802a1f0a113c1c9027a225417686211a3a394a09ec273027905461cf839d044d04f60e487c302a213e445982550fe201044348129027a072427d88bd0c7e13e445984ef1e1d04f61cc8193155e2a1c1da813c84ab07240a884fb117a13e445981778c7e0bba0a8c1c9073a0e7c0a8870b0d7205dc3f884e10d9e3cf440b8f651d56215c131883a82ef072402082de82a3072428688171e7a1fc402088691c9204a435e825505ea05dc45484c7078e36ec258861b027e058c43f836b02a10bbe264827685c30d8437c42df9c9221a2158c6270c9109de2818276847b0e7c1ce823c801b1f8c20a8d69001a2ffa023cf73008e1c4a14dc5b509850a663c581e583ca198a125c4c918e907f6263860a83f7058c0ac87cc83e73c44001819503262abc070824a83df039c001407386ee01ca023c1e9008d037e06f8eb883c701841ec41c9898a07240f181ef0642078c0e487af03f6201c760887103e606bc42484d9037a22242348399073a02a42158fa90e6107ce0f181bd03e622220fdc1e3037a0724444850d0bea223c0f9c46903e6226c280852703c6120c0fd87ae83e70e641cf839d09ee0a6a0f7c5f5111d072674b81bd03de107c16f8299054e0aac0e487c903e607f428682b085bf0a9c15581ef037a072445642ab88ca38020f9c399073e0e7405481f2846b1ce43618f3e83df07bc6f442279ff613ec6c741fd87320e6c0b284c1046907be2fa8669037a228c45c81fd0b42089c0de88a309820aac13f850d06e207bc16ec78b058704fc79982c18c36013a113c3990736089a158c7f71e7a2072155c8111e7a1fb2153c5010cd214a214dc5b31c710a66277852903fb078c0fe866909f2223a0fec4fb09f222e20f1c1fd052e0d0426281e31d8206bc43e873f10a10a5e26285f484ff344c35d8ffb14c6349213bc41509da06540c9825304bf055c12cc3cd0961094e0108017076a127a125c3b5002d090e00084ec83c707f40f1881084830ee4016423f9d7a055433d423580da2d84621823518a508f6286870a844f310c6368ddb18a507f611381fc846b00e402f808e83fb07f41a081bd046a11a440587b506ca38546b5884b10ee08e639d8386846b07f411a879b037a202c1cc839b090631046288ddb1a3508d61a081fd037a08d43da83650b4206bc3d285d91eee0e1a11ac1bd1c2a120c1cc839b188231446ed8c630b42212c188826f105d07261cc839d0391089e28684f90682089a0f1c1e306821434113c363044b0e7c1ce8ea3070d078e1a0836309b20e1c3898d0b1a0e069409f81e2843b132c2e4852d0a0219b210cc3b31d9107f623781fc828f0ebc0a386011ee9080628086690a5507f61cc839d1f7613e43f441fb87320e7c1ce84f901521c2c398846f085507ce386842a83df0e7c1ce84e10d9e06920f3c1c1019639340f2c61b1b75078e31e8e5283c30d0c53a41df9a161b34389879114ea18bc72941dd8112062a0e7c5b31de507262d9842883830f1c37041bf86863f4c3148a74837b13f415c41bb80c21c4a0d8c3511b2105fe1b2820d067e0a9a0bac0a909b637aa0b6c11102c335841e141519c92094c41b414b869e359a0a3c50301de048c24f413785da0bbc1748956823f0d0c7ad8fd2822f140432e411586ca0d0c82a84f3070a18bc31a8e41206904462788584821b11ec2e6410b8ff22892080c71b0e6e1c4c68383650a1213cc43a806e81ff11ec6f940038006089a006c00300190216001808481f7000c247401980060062022c0030089))))) (q (q (q (ReplayFast.packedGroup 6 0xec2162c5d905890ec60fe83b11b8224ca1d8c0a303fa253c02a8477119e0394350895f0742016438940b39f5602cc2c78dba83cb341c0f243a3879e23c2165c371078e342c68381a7034a032c09f8fab0b9e199c25b42c5897e1ada051c055014607f44d284711b8228f20fec46b00a9028e23b846508d624642388a3d01ca0f1c0598fab08ba163c0fe406b8b66391202ac4f5104601ac02a83630146142c28b87490e961d4c68586bb0e3a14b40d240a386c6142c4a787d309e20ec428b8f910e921d2c3a98d0b0d761c740d28cfb19860e2408d8051058a00a405183fe80ab01ac4118055131624b427885090596145a035c82300aa280c4a589870a1213c428b874b0d761d3439783710e92342c0d28141027e0dc427890370c36116c25b83bb078e280425e88450b420e8c1fc816700d600f40cc452d868233ec0b48a748a3f246479f88ec8a2313c43d344ef823600f2037c5b300dd13ae4b38bdb145d0016356800489cf12047d544dba09e0e1a1c9c39317a216e426f8c0c842f259c4b58393127d015610b805504ea039435083651082252427a84da842f015427a8509042d01564118a0309e2142428b874b0d76015479f89ba80ab280c27885090a2e1d24683805501ca1a8473889f689c702c447644e19e7e24e226ecd03067e1dea26dc621206d135e2ec88fe81f7369407d4275879e09d226ac4c70965130e1b9851e84b7176425f825a83a713c40e944b58bb21c8a18dc6431f9902ce1e38e031f560c6c059442180020bba042c42101090f162c383c4893f033c066835c892f00840c744958c7e1414276448f8a7235321e7c26d00a90e8e25e8a56811f3b641d1808e877f1d9c24d865c8747017402f84b086370f1c6fc42d597e22d545ad817316c10abe29a853e829f0dc422d4035800e00d2059c5ad0bc50216267901480cf09e40948e3a80ab383c04280c500aa019c48e8f6f069e02cc48c40679c1e0214062848d1c1e0214062805509ea11dc0a78067077a142c2638517202a1d2409f8d0b1a19053e02a84771c1e13d40d78ec1077a131c1e384af0c36053a13bc3bf18f9074e23587a683a3141418d40679352214c4d2405584c2019c56980550a1e367c788406780aa143c33a8fbf0109015602a8e0f098e0ef202ac0670a1e367c13b8054839704e47e74067810a0a7c02a8e0f083e0a341108c7520563ed41d782af1f9d015614f80850a1e19cc1de83cf078e36ec16a901518be015403387290e5a30a46b88699051a08840e98c1b03a2072c1d18c4f0ab22dac2048c7c891b143c230c6751edd0abe1578c4f0a22306a224c4770f6d0efe1ea8c5e876314247c941f989923cea0bec4f50a1214541d2875282f712ec48b414f8a12145c2248f1c810b383c1df84c908c20f3c1e38dbb202a053c0ac8ad515a631d462f80550e52358c1d8817b191a025c6d6858b0a0a13b420e808508420ecc207417b82ca18d43188c3d18fa05f40bd81f916d62fec61480230e4d0ec61e785530762313c6eb875b16d605e45fd4461877e13240008277077900e601c8766877f143c56a8ad3026e3c441de84c705ab0f1c62f83cf057a36ec80a82d51b9230a21dec50f08c10976282841b083a007c01084a080ab0efc36b83bd00aa30a42bf8be104ba3222230c81920010a660c984ec826f0c3c09b8fae842f0d0414c40b7842e02dc00b411f85da047a22dc50b1e2504de22d813705ee0bcc4aa445b826e256c17a8a1488b3032c0e04217842e005a224c36f209510ee71684b0842f085c3ba443988e63f720e1c33d038510ae3a9871d1e8d10860ab842086fb3cec3a441ad80be1a1a01dc37d1a2a06b40ae803a8843053c00b40e99d760ca40aa8da901d1101e3de84770b324172202c6791ced100609f80cb0b9e186c7a541c78d761c5421a4077868201da0e2c1c5038e0dd20a4c14907ff1ad400243fd89ea40ca1eccecd0b8d0f0634e8eb6876f142417c43ad9e9e0e820a8c50d02a10eae1b2832a87530d1c0ce439f8bb208343a88778873b0bb43bd439b89a617d21cccdb70e890dd61ae8374872713cc28b8d5f17a1051e26a8146872311cc759438d801214dc2ae41bb862a368a040c1bb070d00fe040803e807b020401e43858102405a1c1c0810c09001604080048703020433b437581021cf21aec0810d0506ae065813f03550d4e62781058a46310a068c0d1020a1a8c3528d0b0e66390c6f5433b89f6392219acd13057e360a199c47710450cae7b987150d763ada193c4bf1d69077617d81dc864b0dc47b280d1041a393430d86ca86030d5c0e98283142d0be61b28d051cd90a6e17b829a85973d243a9429986c219f211ec05101a6085635d8d130429089638987490ef20e1445586351f410856040834f09f63fec0ce8e89023600a436a41fba0d23a520f9c3711a16341c165870683bb0d441418e5f01e9072614182fd042905461a18e3d1a064062077cd0d01de2d5a09ec50f056d0406080902082231fcc79b40ef8102182402882a31a7203bc3c1811b02561a3c0a48f190efa1aca07ac6c70f163ccc686861b027e1532079c4c7028d02e626a81dc81030e7c1ce813d0dee1e2c0408f330c361b1c686813f0a1213d470484b90965020607985050172020409e84f5073e0e742848e090972072436186f70e961e2c79e831b1002) (q (ReplayFast.packedGroup 6 0x109c4b2432386460d044a08365070e1c4c38a8d070d760e944678eab09b20e2c72989330c423bec4af43a586460d941a083870e26341c6858e1501ce24cc6868e931e6604fc2e7861b0c423d2c4af432386460d947ea82b10e2a1aec27c8cc287170b0c42c43239c2a0cac42c87130e2a342c35d834109f23cfc211819d00520c8a195c08b1255045e1308117129e259c1b08341070e1c4c6838e951fee24cc760895e822f045c035421d88fe132c7e34117822e11fc10e42c38e260b066858d0705863432154c13f058106ee31083ac822f0984154846904de06ec2d0836f0bb217c43af8d070cc2045c631821918cd045e30d832b022e163418b432b8c3631e4227831685532594154894d06560d841a083870e2635ac6838ff712b9045e1ad85a51c5616fc08b432b92ca24c44a6834105c3143417c42a98552253215ac4110b1a1032154c8cd05c225920ddc94b06ca252c37c88c480d701ac0dd826d055225042da82731ee2233a154c06b037609b429b82a90b660ad2154c5b3039e197c31280af0ef21e0c685868f1ff60c8c1548b4912550c8e3e780f9048a38540a8892a856b00245d982b1815202c446142a990a614342d9834f039e18945e387790f0602bc3e98d0b0d1e34345ab84ef1ff506ee4b981bb0a6e251415482b111a602ac7af42b184d60c444a941bb92e609c446982b1126e378c06580a9035e254c6ce86a30d4a1bbc35d81bb1b7d0ac64698fe304c6254a11cc0a91b3a0e2c1e1409582360e12035c06b012a25cc4b5836506821be44698d35128a08e476089368473143417c826512a5025611c80950646259a04ac343012a25c427d9021201a1c5430086bb113a066a11cc23912ce073c32f8779127e0ac4760892e8563341c1328e95129508e61b2809509f6414c4a082391d8224ca11cc3430a1a0be4132894e82a334342778b5680d701ac4b8897312ce408413f871480d701ac0a8896b1ef2234a0a8c095064501ae035815112d6258c1b283411c2a08e44a9415180d6073c3c2871d02a2256c5ec8e15129105460e787791a0e054470a8ff7129505460e783a50f0901ae0a882b505620dc4035896b0df2234a035c06b10a62322035c06b0647214c46542b1856a19b415842b5925e025449b42b1856239544b042b1856239544ba42b19caa25a4035c4f7068637f4035415192e6259c4af81511265094630d8250844b11ac08885b71c85030619783230569015606083bd00aa259c1b2848b079e233c1958940822b0d0c1b2850920aa045411287151a0e344c1589034882711c428c433989e6414a071c2f10671015606080e30826015402581af09ea0f3c470897f06ca3402209c3bd01c60f3c06080551232276427a8eab0d761d2c0d784471349012e1a084f5009510062388a3c86730bac50c40e380aa03041de833901c61a842094339877a030419c83710a12015427a84470e9210c46858d07034e069479984010cc9111e285844688631d4c38e87491a160ef4060850b09d60d0417b8a74882713d428484470ea61c7425f8ec31e4a28ba19cc8411349085e45781bf9abe15da077cd390ef2342c07740c180aa06bc19c80c1037e24bc2788217079e2304495846d2065085e060833900aa06fc235892f06ca142427885170ea61c747b98265125506fe06083390a12104c1e788c1125611b475940c18a160ce427883bd01820f3c2358430818311ac233833908c61d241de850f0ce606fc5698c6b0182112c24a41bf88c61d4c38e850b09e2085c10781be88c7142c79b44318a2e1d2c35d8f3f11861e5449f41bf86e2142c02a8517206e1d2c3a98d130e3a099410b81bf12890ce623183bd0672122c1e7843086731d24245850f06720ef61338054867319cc19c83bc8863118c3a586bb1fca0bdc218448b84d20152233c26500a9118e2848f36886312fc28484f10a2a1d2c35d84311fc910be322866a884f039c273414b8b66052a209c26b00a90c9e79f80b119690796233846d11dd05761b78e7480ab14240ae8055079e07944df88ff064e253a0f2c4f502ba01541e782c5119e0dbc4a085091d563ad475986b9097207921c9c4770f8a15da162c36f05890576235815d00aa144424584c701560e4c4a985b709e2143c25f905d0d521d2c21380cb0e66173c217841308c50e4e2788392898f122c288805502ba197c481448b8a2201541e7815d11ce214c4e14339878e0302165c4bb097e24c2154c5b30b6e2512145c0090a5a2eea10fc4bf097625320aec15d00aa2064287848b079e13c43d380090a5a2eb202ac27300a908666d2877682bb11ac1e384f10a12145c3a480c105960f3c29782cb079e015410c84b902b903066838d0b1a1a0304799421985960f3c00485110a5a131c5d7415d9b76043c28283550c7e06441bb815d02c6125418d841d043e00ac19c83b304320a2c154849c859711ac02a8509090213c428b874905962d24138852f89e214243d3811112ed14b60548ee68433141410c44b7890231aa1fcc33f0686279a0f2c1e520390efe23889aa8777010c1df400d898e003207dc54101f5019e1a3806683630dcc0d843b1868222d20fec3630fb1028e1a082f880ab028c4208055014607f41d8896d126605f625d8ef480ab015405181fd076221044b684730976233c07286a102fa257a1d8c0a31082) (ReplayFast.packedGroup 6 0x29141a489db140a0db405e85b51122061408c80cb06da08342da834909f634ac31280a102ba1de43c086c70de21c1c37681a31b6a0934108827d04f608c402b85d70389046623e811904063f5a0c2c0190c5a29120aec3491a26193209ac13502ba09944f98019145601d427d8361026e172a0aec15d035e04d44e589f306c200641d28a2a82bb09bc09a8997003228ac1ce89ca826b0bcc1378185035e0cf400c813514261dec38986ef0e2a27a40c2800b02ba032c8044185803204d44da80f704d2284a09bc5af1afd02f610685b5017a0a3c12b8530826b0d9419e83870e2a344c35d807508fa10547798f190b5e3e6a05ece8305263f24116407584e6006405e8a2b1452287c27b813700e902f61348019059e09bc09a82f113b6290c5028a45017a0d145e8820d06de0b9a09ac0191b1604d44f28a4d14860fe450783650eae083419a8714826b00646c581850512291450983651ad604d2144c0191b1606141a484f71d82192c3bc87850e3a1d5c4ed8a05111628c20c2c185148a26d407b8a12830b0d2427b864b0ef21e14683871d0eae281474a89a6817b276c05e8a4282e331bc5b2817117e904de2d98a2a8187010c1dc40bd940a291410680c28033006405e801904e219cc062813704e2006209bc01904ca06141448165026d0a2615082891ad6269a144c2a1030a0594186836505c20a2450742e187121c4c6838e6d09b2356c76089968543061407c82a1140a287c5218e950f161aec38742a182ca0c3407b80af141d0a2609789f2830b0064138801910d60b3a01fc03f0d3502f605e85c1030909461ac8fc082430a24098812084533d3c1c441858a0e1d1a0b5c50d1d0d038e0b58662803300640c280e31692276a0c2c185003209cc4ed41858032061413989a6830b09a413980190309082668386ef0e0e094433040e384e6006407141858c7e28141888a430a0e105414c820901962d5c37a800a81c718fc3398ad304d20c9c7d3401984d2061407189e50a0e0d041bf89c10032274c11482a10816272a150c9c105ca1d5c3898d071cda136474d8d5b1285006607189c1030a2794283801904530d04170898081c706141508305045207bc1b2834106fe0adc0714229860a08a41508341030a0ef4283837f076a102e16f83cd81ca11f419643bd9472283c175888b0e261d5a1dacf6b203e1c5435d80e30a0e0ed404e83ad81ca11f41d643b5832e412409484d905f227ca1d6c747065b0b3407d85cc82bf18547da415b8a0e185409d83b5094900661bd80e50352105423e845f02be056c2e6801901f61d1a182cd6b04510ad615a801e844716c41ba40e39452038c51c8129106a09e4111422984d20d040c282288447088c38a42298c7e0c142838228860b26c41708a0e85bf0d64182422b9e560b7c11542a5882a0a92150c2a106fe0b3c0f7c63f03dd0afe065832c854b0a6410442a186fe0b3c283863f0453105423e82990412089e06e80e1002e00641da8442841311f410485cd01f60f3411342238df61aec0cb82a1054a08a411182be844f00646fa418586fe107c167818509f2089a0c2c37f0ce6107c167836509f204cc06289ca825f13e409940d98c36409a043c0d9010e04bc0c2439d86c60e92167c2cf148601a41d689b104de06bc4f2833f141e08342ec8c0114721d44389839c875b0b3c521850d075a27941a082f904ca283a1d6c50d067e0be41348a0e859f0b3c034826f075a09a450243ad93b616dc1d689a706560d2c73c86e90dde002c0658ebc875b276c2db850d06560d2c6a242cf84d20b3c034407789f201da167c26f1d360eb2123c247059d02be1a0836507121c542cd850d068213e41b283891be207f40cf8713015e046c685803d034d0eb61d6834105f214341888980875b0c9c4e04135867a1dec38a8d131d1227a473a8a3a825f04bc09a8016874b13ec829438b87961324257432b8162276a0dcc1b703721c1a193c31101162812191cde3032213f470082b906331134121431388fe0c4a18ac63f0a0238bc1004313878e366c2e442e79d221de2158c4cb081506ae1768ff70f261c743c786f30f1a1c0c310877b062a0c4c6df81ab05a10a46237832a84733fdc17684dc82ff17641484117869e13a2035c2e504f205fa034c06900d60ac408b826312a1045e034806b022e2344020895912e23f8c49a83771a2a032c11c42b180d201ac08b88d1008225644b88943068a0ac449a8dff015702ac2db83271a890ac67f1826712a1045e034806b12e2045c1388942822f0c44135895080d701a4035801511a101ae034896900d635ac0d789610ed22542035c06912e224d44b4806b04de250a035c3631a6901a6035806904da151c2aa856b0b8e16a43348267022e0b9c4a7411784ce19a42a385550ad6171c2d485af1d0a00241588bc90bb2138446286bf08de1a345e28e6508fe2532034c11700d20c64191893e8657395c193c4d90ec10c8e4a5831112cd0c660348319129e250419f901f0e261bbc683820d0bb21d4474a800b12be382c499431980d2022c49c836106820e1c3898d071d2a3fdc1958ec1127901a61918967127e16dc18c88cb08de02ac79f86bf0d4e1cd43468109085a01a41d38e65043a259218cc3231c2a24bc4b3893f069616dc19383191e7e1afc34686b91a0e14343328e650b9e))) (q (q (ReplayFast.packedGroup 6 0x237a072c11f01ca0e4c04e83070595047e23b83c1126d045612684f5058a2302072c20d073215da06fc51901b312ec042897c8173027418340958a16028a025c5b5069a05fa006c013001a09d409e804b0129024e0e5842080970db42858093097213d40258341107a18ac1c3846b08e21c4c38a8d0b0d76069c67c8cc30196034c06a813f023600a480a8001025a1aac001889f0701025628786750a16025425c8f6f00aa12ec042801d1482052c51e4085878e1204044840d0766021420e80dd08b90256287867500260db428584f504663b4c28a80510196034c3a580950496015204ac0f908fa1f8c04a847118d502566898a41110a34ac10a406f8c7e141c152401d88d61002006c073002609d409e801d06c2143c33a8095001a12ec7d180b920a601bc137897e817326cc4d7846b096d003623e8153001a0cdc17782ca812b0d842878675091a01541a083870e361cdc28c846b077e133c63a401d8a1e19d44d4834f003a024c25c84bb0272268c0448d69134a11ac2d9907509be1b4c214409389ea12d200ecf6f00a9004e00e801304e20252009c01313da061400980950a1e21ac4f88093099201cc00989850a160df479b4095802626dc04a89f50cbe27c428184f500e6004c4c2850b012603cc26489ef022e02de25d8770812b004c4db80730026261404984c9012a27c479f8f3b0d7102560bb8092803b004c47b81c5002601cc4c280931d6e1ae46838e711e6603644f54013802609cc1e780730126050c00980950a160c241a884f302ca007440f88e7069e11dc28b87490e96342c35d8e5f050626e41b4829d00f6069a00ec65f016e12ec00e906d11fe085c47e40b789e606fc28a4095812a04d404a834d061213cc2bb87830cbe1a3c4c5819b02461084267876a812b235c7a280de80f7014404a819a802701cc049814304ea045428584f3002612e425d80e506ae08b41b18343087a06940d39075027e032c09c8cff023e0bfc70380b90316076c504807b016d047e0b2811f00a20d0c4fd884d2032051438a86bb0709047e09c81cb1bca27e4300811e845b28041a780f320ea280a072c50b09e603941b1834320a641d44de81cb137d039610f81cb1401004e07c826f0a1613cc28a874b1a2615dc35d864501ca207c1a18eb1002606740288091042904562798115130d050e0498073045a050c0e8850b061208ec25c84bb141a072c09c8a110ed60444118423b84e6050c0e8850b12063ad4118c3cf138508b60498073045a050c0e884bb1b8228320afc50b1a16342467c81a71be2067c0a2815e845b024c03981430a1608b45038363023108b60e88092843f280c08889ba828707444c740938126251c25f805500e626141b8821f09ea050a10fc09304a5085e232800c82bf00a401e40e5940e13cc34485771375024e03980e50125050e0c082bf1da5039613980e4826b09c44bb40e580aa03941368351026a142c10b84bf043e13cc45781430e961fbc0af421f8476240a10bc8c5127200744a9415f93fe085c4dc4135931e24b446b823112ed039609a8fbf01ca057c10f40e58a16039479383710a161d243a58d0b1a0e1aec45b86631a1a186c09f854d13723adc47c4135925a235c25f84770a321d2c35d8eb701bf09b44bb409380e604f406f809306ae04f44c3894b140e12fc27988af02861d2c4fb828305fa397a049c13d045a024c1b1804b026908b64c3894b1376085c503413592a60ce449c4093931e24b44bb84f3053501ce1168e9b012604d411680731e7a27b2039c25706ee3a6428780730cd5095e47d813d140e3d141e789ba84a7251c47b84bf0a123ad40e2423b84a6270a072c8c51d6a24e2049c23b169208ec74d8093026a0dbc284823b00aa095c51084f301c9095e02a820304770f3c0498257047604d479e8904842313d4108425784763cf40498135017e271211dc3cf012608ea129c477078108ee1b7823b04b6231a11dc509080e026449d4231897e0e4a0ebc30b03ad084623b874e81e311c48364093845a3a6c11681351e7a024c1e787bd0f16344c1b7850f11da08442bb8919123a08c428382de81270f3c1b784f5032238740aa830b04760dec75f84a3012603c430d80831cf63c7a11dc23b02a6043c21c423b8a1213d475990370c4227320ebc6150ba608ec7c0407380e618540eb424d8ae61122118c5af0a1223b42ec820d1cae346423280cb06590396281847d079a03941d68d7f0b9e02744ee85e0845b01540b9c19102a73c4409bc00108f20036006810e826b04d474d813702a6251c02a8365026a0d040b985cf04a9039607282cc842314242ec85b70f0d080e283863f01ca0a920a9c135026e3a6c1bf850f056e037e27a8841022a254a043cebf05fe054c06f808683f712f420941a3868213d403b85cb084a19f20b9c4f50a121adc3aa889702e63e7209ac137026a0d940d18f73038b0f3c4db41a3826e04d447b87130e36341c39b90351ce2186c4f581630966135425c872113dd061608089f4826b04d414f813702bb0404481413786820eda09ac37f0279046627a843e817b132424b40758a06094a02bc057003219ac127405784de04d450f805713b600645228349035e35ac5028a31073e34aa02bc05700ea04dc09a805704ca28144d3801903f6291202bc26900ea04d450f89a70032) (ReplayFast.packedGroup 6 0x17414f88d480bb00f427a80b706ca3404037403d800a00f428580cb06c6069c27a8eb10682142c0ef403d807a0d0400280b701ce01744bf897708d60d841c3871b0e6e132406f405d816e001401e80e7203e1c5435d8f3f01b612e408b403f829a048201ec3650c56048c6058420800b02dc0268005007a13d401f808512f623b44ec89c50a1611b402e4085816e001401e803f001202142858095014e3acc5cf8439011a03f204ac50b09ea147c35d874b0a2e145423284b9038205ea042c04d132223740b689a480d70134035897b11da27644e2850b09560f0a035c06b0a160264088891880d713d405088dd0e721b0c7554059828e245a01fc4f5007a02dc002804d007e25ec47689c50a160d1c23b85170e961aec0ce809d060e108201fc03d000a00fc28580990a1601ac3a48059015901ae27a851708e21f8c48b403f807a02dc00288dd1e8a05dc4d4403d816e013401e8795007e0eac4bf816d12f100fe01e80b707560d943ca834109ea40c41c384730e2a00fc4be403d810a0014026803d11d2142c1a082f906c613d431583870256049438987150136411201ec165012a0d8c285834109ea36e4315838700d600f204ac50b06820be406b4085816e001402688d9010a071c7fc4085816e2354037c4f506ca0ff47b984710e2a237c01fc6bb01d1001601f8269012a001407c806f010a27640e989ba810b12e427a850b0222280c3d3801d810a0072037c4f5096a02cc4dd403f807e12e4210847d00dd00fe20f8269012a001407c80b50a1613d428a874b0d76013441489c513760ea4785836d00523b4c11980d3007d02d607c80950167142c27a8515096a02b63a48d0b1a1a1d2c35d84f50696045482480ad0236026e68583710372050a04ac005016e25ec27a80950112269411a80a0811302244c384f50f7a1e9c3c584710d76268c05c90488113026c25c850908fa02cc23889a301120ebc076840c816741b40f789a8812b02dc00284f504d212d44c3406f81120ebc183840d016a03b2002c00500de046425c8095016612ec042831d13bd03260ca80c8816712e406c8487016503661a0850b02fa0be44de4095823201bc00284b9011620f4232847101b202cc04a8a0881b30d04285816505f20362002c06f0232059408084f5026a001409a83630a1612e425d808513be10ac79b40058a1601344e4846b1e6e3e443a4874b1a161aec0028cf8826b0d0427a824506c6142c07c816501ae083c315803d8e261c5409581251a161aec67c81a71986166c01e41018a1e07bc23040d9868213d428183630a1603e406b820f0c561c4c38a812b024a342c35d86eb19f2069c661803d036e06cc115406f8232040405b84b901b204d405b804d09ea01bc09c813d12ee08bc4c1413d89ea0d947b990530e2601644c7413992f2004c52c8998820304640808135016e12e406c4135811612e405b8117810a12ec4d54101816e04041b28116820302dc0f781011305045e27a8f7320a61c5435d8cc3013a05dc819830708e226ba06dc04d016e036c19e811712fe25dc235836109b5045e05b901f01161c6c39b8519077e132404240ed9ad20f24010400580a201344128cfb198600a408d812d01220012074c0b9198502c64bd89a50622261a050c97b134a02c4112406b80d60d0427a83630a16407c2ed87130c56067468581b9025604940508cf9034e03541ff8de680d701ac1a081c302961c4a06dc97901162652064c50309da106403a40b78992055412c8ebd01d600840c3808301d1024e4d0878a80e3132412e849480bb058428b404d851a003413480db009a0dfc2878d9f061604e42648e1d0312348c02e8083002e0bbc00480ec809b01340d7807104d625ec04989a90cbe269428189a909ea036c09c84c90a123f3c08b80b71345024e287809280e3036c0e8804d035e099c03840c18e261c5435d8d0b034e06e403d404d84d20132049c26b056d0136026850b01b6143c13384f51b3e146c28b82ef1031013606d830b02721d24685804d027a33e2026c1c901821d24685874b01b60c2c026850b0272024c1b4813d0349024e6898d2b012503060e487491a0e099c09a404d8c2a036c09c830b05763cc47c080c106520a1c14281d9019201347e8407192f626a403888dc829713d43ca836302be06dc0f940d78f2a13d41b1850b1ee618ac38987151a161aec67c81a72092014408d80ad014204b406b869f0d5504662848118828b01ec68641439a1a00f45ab413d827e370a09ace691399047e24f821282330d9408c4093922a024c75989d481b7047c02a409b8436036c20c80b50135047e7b7850f023e0a34133800c823f0adc3374115869613d40cd40f38a06105411340e586a2130a049c4771229003600681d300250036006827301ca004c04984f50a160b6426b83a3030208343d384b91a32119422c88188127024c00680550a1e045402a8351082a031430a849506622b2c1ca8aab056607fc7c540e5801a004c03980e504e6024c19988e081cb004c03980e501e6015428781158cd63dba079c0550a0e18fc20a806f0532038406e815b002d039602a83cf022a13d407289831256235425f834f08ee417428180f30e961d344be86bb1a261cbc2d0806d033634941fd81230c020e9c25240e580aa039446088e50aee1e0c079873703f6)) (q (ReplayFast.packedGroup 6 0x176474a8dbd1c9608f43c5413b8a1a04ea0b3cc0516ca059c5fa416f86ca3a7a0b6c4cd054d05a633480c4817f3a5c0b481af017d05a65a4801901b613ec6b5813d06ce04441379053017104ee2d98180823303b400c80ee821b0dac0d540fb8ba60c6c0a983d881e713f418c8e0081d7132c23f81e680e705647a0402b84ce004c139801502b9004e0398267005609cc009809d0cd209b423d828b131501ce1008013805603ac009827304da099c4c78f691bc604ec07d402b81d6004c139826d04ce048407d81a108f610540158f1701e61114032810d1b4a16440398d7680570dc44818119082a11ec28681a10a6600ac03280cb030611d45ff8a0c81f704641c68a108057105423d802a81d7004c1368267138619a41aa809d12ee0a9c6d589b91dde133449c402b821a03ec22f401384e609b4133801311ce03ac4bb81e3005503ae009826d04ce19141398f691bc603ac09dc5f501e614cc25480fe81e711ec27f84051e2d03ae473802b90a626fa009cde904ce09cc1c783951e8a16d4695877f00261bf446b8f691bc605a42e7802b11ee182475d8ec1118a019c47c402b81d619140c884fd1d7613140a9802b0626231404785ab027603ca0b4c2ab0ec5004e3bc87811a0e1a3474985cf0626380400988fc829f13fc73b41218cd237a208cc903014e270a079cc3516ca05bc5fa40f180aa03cc08c801901e209bc0b684fb20a60d84134814e81fb1a141404055824201540bb82ed007a057a02ac12101e6015407082f3007a03f202ac169002a01520b4c121007a0d04600811f0a1a072417c815c824300540a340f385ee0bd40798121007a051a090c16502ea35ac17b81210032012417a80f302ca05d40c281c902d2037474a856f0f15061617b82f5024203cc0e48dbd0bb203720a2c78b0f22393435d86cd028906061a781cf0e0a18943bc80291a1606e40d284ef034d00160028f828033001400c4069800a01a20bfc0050655042e002810a82fb0014409417b800a362a0bbc0050edd05d600281ec82e700147b5416d800a250a0b0c0050f7d057e002891282bb0014480415b800a27020aac0051319053e0028950829b0014509414b800a29320a3c0051235050e0028924827b001451a4139800a28c209bc005147504d600289ac824300144d3411f800a238a08cc00512d1045e0028a44822b00145214111800a28fa080c005121503f6002895881e7001450f40f1800a25d2077c00511e503b600289e881d300144f240e7800a276a070c00511a1037e002892881bb001450240db800a292a06cc005114d035e0028a468193001449040c1800a289205fc005141502e600289e0816b0d2c3ed40b39aea0c5a058c3710a1a09fc3c586c71e660aa40d2409d83220c546f1409b86ca06d204cc66d000a37a452240498cda001472a8a44801f003c20e804880e71904321801a80df0d8c27d8341200e03040fe4057800a015a035c3af1dc23d8a02ac00512160bcc48d4047800a242c48089290d82244a020c365008d00f60028040802b001400a401388ca185a006c24f000b0014133806b0a1e19cc5698012800b01bc284800d00aa00f45a48005079e02dc04c4005801a2d2402a88c504da001201ec03d001a03e40c88012807b015400680b1007a057447d403d80e600f404d82551296173c04e40b1801a02c4101809a8163015405888c480ab0154037c509001a3cd4039405580aa00340c88b4900250156199800d00de01540b9836f0a12026c46781a311950156037800d00aa02cc284800d00e60cf417c40b39196080c4b5405581360152037c03d01610036006806b8136000e0a98193066e01bc001401382a60152006c509079e0034009833300d625da006c0130166003446c40b38a12004c46b8e6d0f161aec1e780051d162302009c4f5079e02d423b80b30a16145c3a586bb000a004c7458099813224e205ac0b3079e001446280131b8223f423885128167015427a85d91b7a04fc1e787a7096a119425c8153088a12c407d8ac680ab0154058c3cf000902b605489d8814318fc2828f94813b11044a9409b807a015204ac50509420eec24e4075819201d2049c46f02e90036146800c8113064421d404d899208fa01ec26f000b001404280b7007a01340448dc103ca23c423989de8113001401e8085016e013428584f50a2e07e43a4404d809a25e44bf816d11a9021609b82ee80bb391c0774005800a3704002850b007a017404c850b0222108448f405d800a142c1c884bb01650016002805d007a02dc284834b09ea044404c88e1010a024c7e7405d800a02dc01e805d08e212ec28c87491a0e02162848e6d04ce01ae04c88d680bb02fc46f40599a160dc45ab811f0e0d00f61398004803b132469e4005800a02dc01e805900d6039c058850b0196087c1b684f51da612e400e845a80b305dc27a803d000a032c044850b00ba0214108891d01e2016202ec00500ba1082044c0b7000a00f40bb80cb12f626a4108857711ba1e0c02e80890e6e104c4d1408591da11dc0a7406f88fa03ca02ec0dd01c20084605403d800a032c1a0803d0a16344201ec0b7007a0014065804d00ba01bc4bf897911aa02a41e1846d19f901be05b803d00ba13d4002804d010a1aec38a80cb00dd02167558ff880df10d446c899508da1d0202ec0b7007a) (ReplayFast.packedGroup 6 0x98c4918fe31419017602e897d04e2214c46f405d86e2214c03c4057913e29244d5805d03ba288a02ac2210136197c02b831104d62832015c0bf01ae015405c80a500aa02e41a580bf01ae006406980ab005502fe18183730736015405c834b1d8204d405f80db0032034c192802a817f03640ee805d018102be46f8f4504da25f2051ceef01ea018204fcfe301c1026e07b85b30b6a277a040c4d300d101660d789ae80a30bf4180404180820a5c064404181020d94020806105da18841a083a102de1c4c38a84d91a0e1aec0288df11fee037413088fc8083010404080591d82237a02cc041013601a479287130e2a1aec1b286f900b2014204dc08106ca300446f86f913550106040850d0376018402080a311fa1d64504404184c214341b28379039207a4020809f0e26342c6838295034a3ccc1978fda80830b8c1798041138d020607c80d50102026c05f80ed13be02bc0dd82f300c207244e340ed84ca02fe1a0809b0a1a0be406a826f1379026e06a80bf0135020606a80bf013603241a083650101035600180d506ca3dcc389808b017e3cec4d540d5898a032600a80bf026a0d8c00c80db04de0e9405c409f94ea10d419f89c681273a5c027c0d5012e005404f841f0a1a013c0648069098a3cec35c809281ab005406a80b1124503567f18097013e035413389bc81ab025c00a84c51e761ae406a40e184c6283206ac2631fda2832049c669018a13e472489c7120e098c04989ee81931db418184d31e0602c479d812303d6248a04bc015083e0324027c0610c423bbc79980690f22134c3668d0d027e013c258848f0b2a025c09b40c9802a027c16087130192035421a8fe3122d035616086b91fc623bc483891701da048c21140c9819228043ac88fc8193005404f82c10d72032406a8fbb0392287206ac26111dd032600a82c10e26032421a89168193005416086b90785005600a80c8813f14347db86c70e2a027c06a810b019210d46f5802b0221035604f8019014b197c06d409f9f6e1b1c16e8d0c80a30d941a08fbb01ae027c0288386813f3eec052809f0e2902968108a48813f292413f80d680b3035c68384d91ca6186c3108061098a013c79d81631355014638a86bb1f76330c04f80a51d560d040cd889f0e2601444d58191016e01a472480d5144501466838d0b06822d5c6868f331d263f8c0dd8051023618742e8812506ba0a0402c40df817e245a06ec1391db50356280863f098a18542e98f1116dd015e004853700ae2eca068cde3032203ca04dc26f12f9018e389885880c304f40308a2d01363802030c0d51466018409e80f9017e26740318d470cd201e451b4063827a018413589f901f221cc05f899d1cba012c51b406180c228b409e80dd146e151c2d78669121e018c32d8263146602744fc84f9015211bc068899c80c7243c4e780a700c228b409e80dd146e19a4371806281bb0d3c48780d5203628ca030c06101ab0a5c09e406180c228dc487885314650186487836501aa0e2438980610df228ca030c13d00c2164c4ce40d581aa273c1bf81d503ae3a9206ac13d203e1c4c06a899d00c2022c51940d58c7e06440458f111465026e09e847b146604f41b284830df2243a048c571077101be00c814d005609bc06e815b010e0e740aa405584de003600a800b82c2002c08f806f02be0034146805509f60d3c0be8e691dde051202ac0d30122003602a80d3001901be02a80d300de0032048c0c501bd01be02a80d301c901560a383410016047c1b1805502c214341c482290eaa07f438987150c3a187c68586bb16ae014406a80df1a86114c1d8809b00de3fec2d3860701220504093837481ab002c08f8055028e0d0428681fd027e08a430d80d315a60314080858301e20382069c6730056002c08f80ef020207c40b5866b0a1a39b42ec83550f16392c6de86bb01aa034c09f834702c2043c06485a1024a066c27c8143058e3c445638777157d0496095812502520522077c00b023e05ac0af828305f609141b9866b0bb203d46de86eb027e0b5c16d85970ba603bc6d88ac682d7002c08f82bd005610bc06f817d1dde14347368e4d01c21e34381817306d20d1c13c82e9048e05aa0b9c1d1020103be17d8351050618fc2e980c50c2a06c4159820b046e03bc1a58250809713ec0258174822b05fc08a415d86be188474f406793fa019a09dc3551f9504e611080a714e5007e00f8042826f010c12041178b023772056c0a7015903de52485b713c5010e016804320b1015e0548a72808f11fc000403d89fa13b2005c015007a015c0c880f7007a040405b80e10016051c08b80df05e213dc0d78ec1008d045e00c800b007a006408080b701c206440a381af1d8205cc09780f681e304a41788116807b021c01e80f10017378c0d78ec1019605740af800b04da03ba005ced1001503c60d780f0822f067c27c80f782a6050a078cec1016e00f40a3815d01c2057c7d4871319ed01360268a5a810f03c45a4808704de039c1a681af01ba34ac3bc8d6b111604e2078c08716923a6c07b80f114a903de043826f09f606bc0ad83610032172c001817a81db0bf4373408780322d2408b836504de03b419f805704d2053410685d9047204dc1bd82fd010e03c43bd82090e2501e61a78079027502be07b80ae82ef17b421285f082eb)))) (q (q (ReplayFast.packedGroup 6 0x30bc0048bbe80b3158c2b3814f0aca15a408b8c130aa603cc10381f701ea01640e68e29185e2f0c004c2210011016608b8567022a168c36886db171a016406e8c9d1b26129c675413581e6002208ac1150ac61594335813b0ce504b66508ca900262dca095c001005503f66508ca5040e03f206ec0dd198103f604d8b72812b025407e8352824b04945ce41299936026c5b8412781aa2d841a9809b18a5035606a8013014a30fa092cccf0136337a08fcb7517362e745c08b6d00a600cc5274095812a02940098cbc812b2e2404a8b8080b7016c1e2411d8a42090a08cc0bf16c9045e079811680af015c4ec41178b4603042b38565005a002a08ac5670aca00b2088c5d30c2a2dba087cabb155e004c06b410b8c9e2dba080c1010216028c0558b9082172e1c0448cd882032e5467680a519b5000e190800281fb026c62f40c581f22e445bf80c5172903e607c8cc50112332207cc0c9002633b207bc0e1199103d6609904d00662de2079ce97000503c60338c7c81df2d840518b5e80b301646638ce5017e2e4a02cc059198202bc5c0405980b2004c5c640d796c6035c5b040ed85f60d4414190131aa607dc16440e9975e2ea40628bb081cf1cac25682c881bf037c0738c4501263152073c0b9013a30fa071d01f041a1c541a786bb1a261a047fd8f191a4a00a408e812d0c0603f2070c0c5012a336a06fcc511882025c63140dd971a026c66a40db8586078206cc05516d5035e0628b5c81ab2d7c04a8b5c810f06cc2c080530b4e1b746fb83831c2d015e08180e90e26021c03482c112fe064417b84c50e2a13f41b2834104fe279c07d8495139204cc26c816f0c42015c4e8408781d202dc160897e80ff0b0c1c4406f88fe0f1c1584049818201fa00cc5b701a900167e180688007000c043827304d2006413780f902f601bc02480e70232001427d85ca8093006406b80490116052a06bc087069a13ec32587810dda39e408a800520a50356020807f80ce17ca03ac40f019501ae1d7863f00d601d424e841700fe0ad2069c60120b1032e0658c5518da025462240cb8196028c0628c3e8197314c04b8c4280270fb400940c987de004a062c3eb0025030e2608012818311d400940bf87d2004a05cc3e7002502be1f9801281570f8c00940a587c2004a051c3df0025027e1ee8012813b0f6c009409b87ae004a04bc3d5002502561e9801281270f44009408987ee004a03dc3f5002501b61f8801280cf1684009404b8a0a012a029c053022d0196024891c80c30d3c03d405d8ace030a02cc3e5002501560368012809f0bdc48c404d831e0b54034404b8c1e1272020c469002500ae225803c802b004c13b8c4e802701040098111009a17d40098041002a245c02a89d7014e00ac50e804b0ba616bc088804f1479015602080130056287402585d30b5e044400a89171f7e28f478a804f8522024c50081af1345012e0208013009a044452085f5009501360098041098a0442015c04100260444262804f0322004c0208055148218fc146802b0c02044427e804d02a602542a88089063e06a202ac6090057004c020802b148218fc08884fd00aa064426284ed00ae01747508a1d00b201344b2405d898a18541ac85d3005a10dc04a405980aa01040098111098a06440158a410c7e13f4276805700c20d1c03384d906d6038a02bc1630d42115c25840558026010408884c5009f010400980151346025c51e85f5022100ae015804100260a5c088404b8082004c00a891710a628f2015c0410026005448b8f151ea5005607c80410026005406f89a2802b010400981110006024c51e4013802a0c8c02e8013002a00ac02c8e85009e247a009c0591fc6004c00a402b8056015c025833b1c9213e404d404b80aa289c032890704d627bc02a886300960162032c05700aa289c78c8059014e271c7f1826313dd00ae02c802b00ca23340158fe304ce2532032c02b0fca005407c826b129a012c742896e80ab016402a80e503ba00543348065013701745244065802a19a402b8f3f009e09bc4f1405d852e005202ac05900ae0054015806100ca048c7fd80550cd20172032c05900c2005401590590c2a02c402eceef12dd016602c89af04e602ba02cc0150cd20164062899280b30054334802b1262015c1a38e49025213e40cb89ab0cb625f4053805d11bd015e00a805900ae026c04e80651325026e00a82c10d71019600a816900ad0176742801480af016436187850d72341c00a809b00ba027c77985af069e34944c980571a5611ec4be84151e2e098c24489891c9e01942ec8ff70432198403084c505f61c7a04fc0b10029017604d805d00b21aec51380a3135d026e04d8e010029026e00a8de303220154290831880bb0054015829700d1016636187850d72341c00a80550cd234e402c80611d8226bc74a826714190166015896f05ea0d1c685827904923f6402c8a0c80af26ac74489ae80ab37a400a402b802a00ac6f4401584e60052015c02b005f19a400c800c80573cf4015802f01b60e6c524402f805619ac26685f5016226aa015c02f00560d3c030866b0162214c74488df0ef209ac6838e7e805f00ac03080db135e13343108ff1005e3ccc065878b0d760154491826b1b8a1d9202acf3f013e278a015c0bf005619a4600805700aa01744d789e304e2) (q (ReplayFast.packedGroup 6 0x2601f8011003a0022009c0110026040400680d0802701bc5cc4011802602e41d380c5003e2b0c02f8010803f004c00f81191715007e00980bf18c9006e02c808f1ced004e5618013003e3c44009801b003f2ccc58a85670089006e561802b188e2b0c01e841b08aa115c00d8013079600fc00f805319cd007e2b38789018e007c02185fb0bfe353a00dcac314c2025c276803f089601fa009cac300262dfc530801b172201b45c58021172e00b62258d808043006c3188b90803712a400d849302ce020200dca6115863c42009c01300360082008c44b0021006e00d84a90926059a010c013003601ec0448ce3165a2b0c225849902e1006e044807b0036338c5968ac30055006e03d8ac30102006c5938f10803701bc7b740138b3a03e403d8cbf00de332a008c0f109da013c0434003807e000c017826d0a6d000e0018009055e016c085400380360044001801300ba0184076810f006e06b200dc01301950046336801b0026004404e401b8042004e00983950cda15b432780e680272d6401c804c802300b4037804b0b7616fc00d8013002201d2009c58d00de032400980d6819301bc06480d6805b14dc327802c802301bc103801080c301840378ee10b55037606b80670025032604480c901b9004e63680131889024607780890156314a046cc7918e202245b3405d812e01fa00ec2070b12036c00e840900ba0814026408380420234041809b00a2024424d8179001d01f60ca8dfa8043027407a808d00fa026c07680210002065401540f5813603b40bc84b081731634004400f817200b404d825f202a0084000800f01cd02ee004800d017500a601481508023049c00840f1823a0042013c027002103b66a0801081a7034c008408181020042075c2c1002100ae0158010803f007c008404380860042048c0910021039e09b8010807b00f400840e581d60042071c3130021038615c801081bb041400840db81fe004206ac2ad0021034618b8010806300c4008402d805a004205cd059002102ce82b80108163396c00840af9cb20042051cde900210276700801081371334008409789fa004204ac4850021024e23f8010811f11ec00840878a52004203fc527002101e6292801080df148c00840618a42004202fc51d0021016e280801080b313fc0084053815e33b2028c5f50021011e0238010809f00442688000808314ac008403f898a004201dc0c100820012004c0090b49007606a8b6118a6026c6214017802213340ac803f0962380427e8259089600042768195002e008476c801c801b00246a9400b86e201e2002c03b11c2143402987b90016249c27d8005122238f43c587910d761b347778ff100c23432002c0531212001400689188017014c4848005123205a40054005807623841bf80531212014449381bb12220164027800480b300ec03f88e080a300ec470836306fe014c48481bb00b2244402781c900a223fc07188f080b300ec47080db0015014e005803b11c2014c02d891880a700ec470805300d21b244888373054601644934053801600ec470816d124e391c0298910807700ec48c8323001500ee76089110076242408688ff1f62017a01dc03b016e01a201dc00b00de249c76086151222010c086803b11fd01be1bf8645009e249c27d83650016067c53183b080bf01a4175835f068204cc26c815c806700cc476806f1186002c04381d111d210d438982c100bd021e03788c3001623d4058805e80df01bc46a803311da0bdc03fc07f001501be01988ed00de23d41b2800b0c7e064428084c51e2203ec478812f11d101be01988ed06ca0bdc452800a80bf02dc46a405b858610d2019c00b0066048447a405986aa002c33482a7072e132c10280f08067002c27e803311aa0ae40684033801637a400584fd006623ac02988c30572002c26280c31576019c000800b1c020dc428684fd023a016430d80b280b3002c70084c50cc61e2c3c68d130d16073c31c88f10c0210cc83040539c0213140ac8303096206240c6805f0042100c0ca812a8067143471e878b1a26002c26281cf0bea23c2012c0090eed00361a8800b05f60a0c00681bd00490036006800b0066081c10e4033801601bc006c00b01ca19a4076826d0a6e203400680e703ea031425484a70a9900360058537101a0032012cd731c09003600685230049009e27e84c5011d0096012802719b6024c67340278172025c6694025999232ec04e8cbe801b003407080f7014632ea006ccc519da025c66c400980b2002408a82050ad2159c2b285a301e6081c0fb800d1702333c64c8c93004a38a436886db1af6364c668805b197a114422784ad010e3332006c5650ad2159c0138129024a00345b68b890066014c714400d812a0032029c6d11af6016a013c5650ad2159c228844f01fa009c0098c8908a215942b480dd00a630a206ecbe717c612a407a405380a6037460d40fd96a6047c5b840f581ba021c61440dd8dba35c47148c8c810f16040298e21179d01662d18009022a08142b485670ac615942a98cb31922328c6578033040e07dc5ba8c970136329c228844f17ca021c6584009822e04542b18ce900120046079800c8013158c2b3814f0ad2045c60982050b46154c02c8ca101fa00cc10381f7025a32542548c0f00121b4436d8011094e32aa004c0f3039a) (ReplayFast.packedGroup 5 0x9c00f811b0ba2175430e800f0092008c1114003827e012a000c02f0036000c028826d0002030c034802500660262000c01b000201a404d806718da01a404d80ba800709b40288005004a004c04d835b00aa027431f805b010e000c7e586130176013c0068a6901d22ec4308802d012100160288055013a016c0218013000a001e0348041018601bc5d78b61000e044a02ac05b01c10146075806280373dbc136866d0b82006c69d849100a1004605c8010806f0d9401a4001806e0002024c0490001014e05a8000808f0304000404180aa000201dc107000100e61e18000806b1be4000400781e6001a019c853000100a66d18000804f0334000401f819e000200ac0a70001004e0548000801f0424000400581e6000403480411776024c01a80d8800300bc01f80f300020184002802100d2030c0338097013a02ec0138b291aea007a002c061000a01a4005c097007e038405d801500ce31b2004c601001d00160798013016e2374005805b007a024c00b890d00ce018404d80870006143400280090b6e23b41ad8fcb0c0238fc17481d112090026049800301060022005c0f3002602dc46e8061000a002c0324015897202cc0614013807e0dfc0098015005219b406a402980c201a403380c3017619b4677401381e6018400a806905ee0dfc31f80130076019c061806d0176017c6708b29061e014c1698038802b02dc079801500c20014045826100650056079834106fe011c030800500ee0e1c38987150d76108c00a8d071a1606e4014401581e60dfc0238341070e1c6434687131a0e0184002807711ae17647fb866102ee236c30d807300cd003604d8613207e003404180bb021e01c2006c38b001a165400a406b80b202541d7806b026203b2036c067018602ec6564061811e0272014ce950051003e042800e80bf025c0884053807e0282027c09b04bd01360498fee8097020c0c3402580420092023c37101e60d9446e404581e602b42718004808703cc0128069000a039401b4025804a00f601e805b015d009605b89a50a1a024c05b89a5002e28bc1b4809b0c423ccc3c886cd034a04fc012403d8cda02c201cc0971aea034201bc0f3007e059402a80c300ce009c05d8b8e805f025c070402b80a201a200ac0cb01be01bc00a40258126011c0288083030e025c0438003001212c4049844b089e02e406e808d0932179455f4021810600841ca80a28043026c0c681570042025c03e80bc8043139402380ae803f02445b18c6d014a3152009c0970165004601280da801300440048b65013e3192008c01118ad00260088013001204040378cf10156337200ec08f00d1))) (q (q (ReplayFast.packedGroup 3 0xbb4069863a801b040c1b287131a0e1982002c0050cd9000e02e800d0972000a006c00b013600440344009807e002c010802a8007019c63e806718da01bc0014007827e0022002c09b00d600c2001c067008e318a000c001005e018409a8047000600840348041000a004c00a850d0076099c4df4005808e001c5dd4003826a000c00280451775000e09a8005008a003404d802509f2003c00c878b0f221aec36681991a1a048c00140199e66188400b89cc801f0d2c01486bf0d1a0062006c047000f001c5d6400586e2011c1a0806310b200dc6858d0703721c5438c805716ae34347498f330d761a9c346801500a6) (ReplayFast.packedGroup 2 0x2642003c03905d209e435c86bd0dfe1a2c16880070c75001600580010012003401e892e80070034047800b0012000402c892f0136000c0028078801b002c00685cf001e01a40478415009a000a007c36502061c4c683866309b21c5c34587150d7600342e780350682066c03080e30002048c00b8067133e)) (q (ReplayFast.packedGroup 1 0x274002808f0126188400b899b06ca00d44cf40058016007404e4003801a0014001809300160024000892f134a00cc4d4801700ce266c1b5800703a2) (ReplayFast.packedGroup 0 0x80b70009000600080090006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24256 : (runProg 6 (evenMask 217) (s24256,get4 s24256 0) p24256).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h56 h60 h63 h64 h80 h84 h88 h103 h106 h107 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u103 Z2419 103) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u105 := (R u109 (R u107 (R u106 Z2110 106) 107) 109)
  have good : Claims4 f s24256 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4203,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1030 84),Z5532,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1848,(R (R Z7299 u16 16) u80 80),Z1848,Z1848⟩,Z2946⟩,⟨⟨Z178,Z4496,Z178,Z178⟩,⟨Z1278,(R (R Z6112 u16 16) u80 80),Z1278,Z1278⟩,⟨(R u103 Z2063 103),(R (R Z7481 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,Z3323⟩,⟨⟨Z366,Z4821,Z366,Z366⟩,⟨(R u84 Z1444 84),Z6520,(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u109 Z2358 109),Z3574⟩,⟨⟨Z606,Z5217,Z606,Z606⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z6847 u64 64),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u49 Z2588 49),Z3877⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4314,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,Z5606,Z1095,Z1095⟩,⟨Z1936,(R (R Z7415 u16 16) u80 80),Z1936,Z1936⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨(R u14 Z255 14),Z4554,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1328,Z6272,Z1328,Z1328⟩,⟨(R u106 (R Z2185 u105 105) 106),Z7689,(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,Z3385⟩,⟨⟨(R Z455 u105 105),Z4863,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨(R u93 Z1485 93),Z6592,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2475,Z3633⟩,⟨⟨Z724,Z5253,Z724,Z724⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6902 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u60 (R u56 Z2645 56) 60),Z3992⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4364,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1137 88),Z5715,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1971,(R (R Z7445 u16 16) u80 80),Z1971,Z1971⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z295 u78 78),Z4734,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1368,(R (R Z6328 u16 16) u80 80),Z1368,Z1368⟩,⟨(R u60 Z2262 60),(R Z7747 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3456⟩,⟨⟨Z513,Z4957,Z513,Z513⟩,⟨(R u29 (R u14 Z1503 14) 29),Z6680,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R u113 Z2512 113),Z3738⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5426,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1788 u39 39),Z6988,(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2780,Z4030⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4428,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 (R u84 Z1228 84) 88),Z6012,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨(R (R u103 Z2028 103) u111 111),(R (R Z7461 u16 16) u80 80),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u103 Z333 103),Z4775,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1412,Z6376,Z1412,Z1412⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z7797,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3503⟩,⟨⟨(R u107 Z556 107),Z4997,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u29 Z1555 29),(R (R Z6786 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2532 49),Z3827⟩,⟨⟨(R Z957 u20 20),Z5468,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1827,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1827,Z1827⟩,(R u103 Z2832 103),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4212,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1039 84),Z5542,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1860,(R (R Z7305 u16 16) u80 80),Z1860,Z1860⟩,(R u60 Z2959 60)⟩,⟨⟨Z185,Z4515,Z185,Z185⟩,⟨(R u93 Z1292 93),Z6184,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2071,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2071,Z2071⟩,Z3331⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4829,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1451,(R Z6532 u64 64),Z1451,Z1451⟩,(R u63 (R u45 Z2385 45) 63),Z3591⟩,⟨⟨(R Z614 u80 80),Z5225,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z6855 u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2602 113),Z3881⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4325,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,Z5620,Z1114,Z1114⟩,⟨Z1945,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1945,Z1945⟩,(R u60 Z3056 60)⟩,⟨⟨(R u14 Z262 14),Z4571,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1343,(R (R Z6298 u16 16) u80 80),Z1343,Z1343⟩,⟨(R u107 Z2224 107),Z7705,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3399⟩,⟨⟨(R u14 Z471 14),Z4896,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u93 Z1489 93),Z6630,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R (R Z2484 u80 80) u111 111),Z3644⟩,⟨⟨(R Z771 u80 80),Z5266,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1735,(R (R Z6936 u16 16) u80 80),Z1735,Z1735⟩,(R u113 Z2708 113),Z3998⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4379,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1161,Z5759,Z1161,Z1161⟩,⟨Z1976,(R (R Z7449 u16 16) u80 80),Z1976,Z1976⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R Z299 u78 78),Z4739,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1375,(R (R Z6336 u16 16) u80 80),Z1375,Z1375⟩,⟨(R u107 (R u106 Z2272 106) 107),Z7754,(R u107 (R u106 Z2272 106) 107),(R u107 (R u106 Z2272 106) 107)⟩,Z3463⟩,⟨⟨(R Z536 u43 43),Z4967,(R Z536 u43 43),(R Z536 u43 43)⟩,⟨(R u29 Z1507 29),(R Z6700 u64 64),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2516 113),Z3758⟩,⟨⟨(R Z904 u20 20),Z5434,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u103 Z1798 103),(R Z7033 u64 64),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R Z2784 u120 120),Z4043⟩⟩,⟨⟨⟨Z141,Z4451,Z141,Z141⟩,⟨(R u88 (R u84 Z1233 84) 88),(R (R Z6042 u16 16) u80 80),(R u88 (R u84 Z1233 84) 88),(R u88 (R u84 Z1233 84) 88)⟩,⟨(R u56 Z2042 56),(R (R Z7466 u16 16) u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3306⟩,⟨⟨Z340,Z4800,Z340,Z340⟩,⟨(R u60 Z1417 60),Z6408,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2325 109),(R Z7811 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3527⟩,⟨⟨Z568,Z5007,Z568,Z568⟩,⟨(R u29 Z1565 29),(R (R Z6791 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2552 113),Z3837⟩,⟨⟨(R u84 Z967 84),Z5501,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1831,(R Z7169 u64 64),Z1831,Z1831⟩,(R u56 Z2846 56),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4219,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1057 29),Z5557,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1870,(R (R Z7400 u16 16) u80 80),Z1870,Z1870⟩,(R u106 Z2982 106)⟩,⟨⟨(R u1 Z195 1),Z4533,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1310,Z6208,Z1310,Z1310⟩,⟨(R u106 Z2176 106),(R Z7521 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3339⟩,⟨⟨(R u88 Z391 88),Z4840,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u29 Z1468 29),Z6544,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R Z2456 u64 64),Z3613⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5236,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u88 Z1643 88),Z6864,(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R u113 Z2613 113),Z3885⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4332,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1119 u24 24),Z5658,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1950,(R (R Z7437 u16 16) u80 80),Z1950,Z1950⟩,(R u60 Z3066 60)⟩,⟨⟨(R u14 Z267 14),Z4602,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1354,(R (R Z6312 u16 16) u80 80),Z1354,Z1354⟩,⟨(R (R u107 (R Z2237 u105 105) 107) u111 111),(R Z7729 u64 64),(R (R u107 (R Z2237 u105 105) 107) u111 111),(R (R u107 (R Z2237 u105 105) 107) u111 111)⟩,Z3422⟩,⟨⟨(R u106 Z489 106),Z4927,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u93 Z1494 93),Z6648,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2497 49),Z3671⟩,⟨⟨Z830,Z5280,Z830,Z830⟩,⟨(R u106 Z1752 106),(R (R Z6940 u16 16) u80 80),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u56 Z2747 56),Z4008⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4387,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1172 u24 24),Z5968,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2010 103),(R (R Z7453 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z3197⟩,⟨⟨Z308,Z4746,Z308,Z308⟩,⟨Z1383,(R (R Z6344 u16 16) u80 80),Z1383,Z1383⟩,⟨(R u106 Z2279 106),(R Z7768 u64 64),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3488⟩,⟨⟨Z543,Z4974,Z543,Z543⟩,⟨(R u93 Z1527 93),(R (R Z6716 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2521 113),Z3763⟩,⟨⟨Z908,Z5445,Z908,Z908⟩,⟨Z1819,(R (R Z7069 u16 16) u80 80),Z1819,Z1819⟩,(R u63 (R u56 Z2789 56) 63),Z4062⟩⟩,⟨⟨⟨Z163,Z4471,Z163,Z163⟩,⟨(R u88 Z1241 88),Z6060,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u56 Z2047 56),(R (R Z7470 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨(R u103 Z344 103),Z4804,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1425,Z6428,Z1425,Z1425⟩,⟨(R u45 Z2331 45),(R Z7836 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3538⟩,⟨⟨Z580,Z5024,Z580,Z580⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6817 u64 64),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u113 Z2556 113),Z3860⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z5512,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1835,(R (R Z7195 u16 16) u80 80),Z1835,Z1835⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4236,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1077 93),Z5589,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),(R (R Z7409 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u65 Z227 65),Z4546,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1321,Z6244,Z1321,Z1321⟩,⟨(R u106 Z2180 106),(R Z7596 u64 64),(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3359⟩,⟨⟨(R Z401 u80 80),Z4850,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u29 Z1474 29),Z6576,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R (R Z2460 u16 16) u64 64),Z3617⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5245,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6877 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2617 113),Z3982⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4350,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1133 88),Z5675,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1962,(R (R Z7441 u16 16) u80 80),Z1962,Z1962⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z285,Z4615,Z285,Z285⟩,⟨Z1358,(R (R Z6320 u16 16) u80 80),Z1358,Z1358⟩,⟨Z2242,Z7735,Z2242,Z2242⟩,Z3451⟩,⟨⟨(R u106 Z501 106),Z4952,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u93 Z1499 93),Z6664,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2508 113),Z3679⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5419,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1761,(R (R Z6944 u16 16) u80 80),Z1761,Z1761⟩,Z2754,Z4013⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4404,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1183 88),Z5992,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u103 Z2022 103),(R (R Z7457 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3207⟩,⟨⟨Z328,Z4771,Z328,Z328⟩,⟨Z1408,Z6360,Z1408,Z1408⟩,⟨(R u45 Z2297 45),Z7777,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3495⟩,⟨⟨(R u107 Z548 107),Z4986,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u93 Z1533 93),Z6770,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2526 49),Z3773⟩,⟨⟨(R u84 Z924 84),Z5455,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1823,(R (R Z7075 u16 16) u80 80),Z1823,Z1823⟩,(R u63 (R u56 Z2796 56) 63),Z4072⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4476,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u29 Z1255 29),Z6084,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2057 103),(R (R Z7475 u16 16) u80 80),(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z3318⟩,⟨⟨Z353,Z4814,Z353,Z353⟩,⟨(R Z1434 u20 20),Z6500,(R Z1434 u20 20),(R Z1434 u20 20)⟩,(R u45 (R u14 Z2338 14) 45),Z3563⟩,⟨⟨Z593,Z5209,Z593,Z593⟩,⟨(R u93 Z1590 93),Z6840,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2576 49),Z3873⟩,⟨⟨(R u84 Z1024 84),Z5522,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1843,(R (R Z7200 u16 16) u80 80),Z1843,Z1843⟩,(R Z2916 u61 61),Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4207,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R u84 Z1032 84) 88),Z5533,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1851,(R (R Z7301 u16 16) u80 80),Z1851,Z1851⟩,(R u60 Z2947 60)⟩,⟨⟨(R u84 Z181 84),Z4506,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u93 Z1281 93),Z6116,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2065 103),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z3325⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4824,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1445,Z6524,Z1445,Z1445⟩,(R u109 (R u106 Z2360 106) 109),Z3575⟩,⟨⟨Z611,Z5220,Z611,Z611⟩,⟨(R (R Z1628 u24 24) u64 64),Z6849,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u49 Z2589 49),Z3878⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4316,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1101,Z5608,Z1101,Z1101⟩,⟨Z1937,(R (R Z7418 u16 16) u80 80),Z1937,Z1937⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u14 Z256 14),Z4555,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1329,Z6284,Z1329,Z1329⟩,⟨(R u106 (R Z2186 u105 105) 106),(R Z7696 u64 64),(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,Z3392⟩,⟨⟨Z459,Z4866,Z459,Z459⟩,⟨(R u93 Z1486 93),Z6596,(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2478,Z3637⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5258,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6932 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u84 Z2670 84),Z3994⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4374,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1146,Z5720,Z1146,Z1146⟩,⟨Z1972,(R (R Z7446 u16 16) u80 80),Z1972,Z1972⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z296,Z4736,Z296,Z296⟩,⟨Z1369,(R (R Z6330 u16 16) u80 80),Z1369,Z1369⟩,⟨(R (R Z2264 u42 42) u43 43),Z7748,(R (R Z2264 u42 42) u43 43),(R (R Z2264 u42 42) u43 43)⟩,Z3458⟩,⟨⟨Z518,Z4961,Z518,Z518⟩,⟨(R u29 Z1504 29),(R Z6688 u64 64),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2513 113),Z3739⟩,⟨⟨Z883,Z5429,Z883,Z883⟩,⟨(R Z1789 u43 43),Z7013,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R Z2781 u120 120),Z4031⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4429,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1229 88),Z6020,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z7462 u16 16) u80 80),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z334,Z4779,Z334,Z334⟩,⟨Z1413,Z6388,Z1413,Z1413⟩,⟨(R u109 Z2315 109),Z7798,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3505⟩,⟨⟨(R u107 Z557 107),Z5000,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u29 Z1556 29),(R (R Z6787 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2549 113),Z3829⟩,⟨⟨(R Z958 u20 20),Z5471,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1828,(R Z7094 u64 64),Z1828,Z1828⟩,(R (R Z2835 u120 120) u127 127),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4215,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1042,Z5546,Z1042,Z1042⟩,⟨Z1865,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1865,Z1865⟩,(R u60 Z2961 60)⟩,⟨⟨(R u84 Z186 84),Z4516,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1304,Z6192,Z1304,Z1304⟩,⟨(R Z2082 u120 120),(R (R Z7486 u16 16) u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3333⟩,⟨⟨(R u88 Z382 88),Z4833,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u84 Z1453 84),Z6536,(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u45 Z2386 45),Z3594⟩,⟨⟨Z615,Z5226,Z615,Z615⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6858,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u113 Z2603 113),Z3882⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4326,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1116 u24 24),Z5645,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1946,(R (R Z7434 u16 16) u80 80),Z1946,Z1946⟩,(R u60 Z3060 60)⟩,⟨⟨Z263,Z4572,Z263,Z263⟩,⟨Z1349,(R (R Z6306 u16 16) u80 80),Z1349,Z1349⟩,⟨(R u107 Z2225 107),Z7710,(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3412⟩,⟨⟨(R u14 Z476 14),Z4922,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1491 93),Z6632,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R (R Z2485 u80 80) u111 111),Z3649⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z5268,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R Z1736 u42 42),(R (R Z6937 u16 16) u80 80),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u113 Z2713 113),Z4002⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4383,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1167,Z5781,Z1167,Z1167⟩,⟨(R u103 Z2004 103),(R (R Z7450 u16 16) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z300,Z4740,Z300,Z300⟩,⟨Z1376,(R (R Z6338 u16 16) u80 80),Z1376,Z1376⟩,⟨(R u107 Z2273 107),(R Z7762 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3464⟩,⟨⟨Z539,Z4968,Z539,Z539⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6704,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u113 Z2517 113),Z3759⟩,⟨⟨(R Z905 u20 20),Z5438,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u107 (R u103 Z1808 103) 107),(R (R Z7038 u16 16) u80 80),(R u107 (R u103 Z1808 103) 107),(R u107 (R u103 Z1808 103) 107)⟩,Z2785,Z4044⟩⟩,⟨⟨⟨Z156,Z4452,Z156,Z156⟩,⟨(R u88 Z1235 88),(R (R Z6044 u16 16) u80 80),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u56 Z2044 56),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨(R u103 Z341 103),Z4801,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1419,Z6412,Z1419,Z1419⟩,⟨(R u109 Z2326 109),(R Z7817 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3528⟩,⟨⟨Z569,Z5010,Z569,Z569⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u113 Z2553 113),Z3847⟩,⟨⟨(R u84 Z970 84),Z5509,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1832,(R (R Z7191 u16 16) u80 80),Z1832,Z1832⟩,(R u56 Z2852 56),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4220,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1065,Z5579,Z1065,Z1065⟩,⟨Z1871,(R (R Z7403 u16 16) u80 80),Z1871,Z1871⟩,(R u106 Z2989 106)⟩,⟨⟨(R u1 Z200 1),Z4534,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1311,Z6212,Z1311,Z1311⟩,⟨(R u106 Z2177 106),(R Z7530 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3351⟩,⟨⟨Z392,Z4844,Z392,Z392⟩,⟨(R u29 Z1469 29),Z6548,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R Z2457 u16 16),Z3614⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5237,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u88 Z1647 88),(R Z6868 u64 64),(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R u113 Z2614 113),Z3886⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4334,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1121 u24 24),Z5663,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1951,(R (R Z7438 u16 16) u80 80),Z1951,Z1951⟩,(R u60 Z3067 60)⟩,⟨⟨Z270,Z4603,Z270,Z270⟩,⟨Z1355,(R (R Z6314 u16 16) u80 80),Z1355,Z1355⟩,⟨(R (R u107 (R Z2238 u105 105) 107) u111 111),(R Z7731 u64 64),(R (R u107 (R Z2238 u105 105) 107) u111 111),(R (R u107 (R Z2238 u105 105) 107) u111 111)⟩,Z3424⟩,⟨⟨(R u106 Z495 106),Z4928,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1495 93),Z6656,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2505 49),Z3672⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5283,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u106 Z1753 106),(R (R Z6941 u16 16) u80 80),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u56 Z2748 56),Z4010⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4401,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1173 u24 24),(R (R Z5970 u16 16) u80 80),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2013 103),(R (R Z7454 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z3199⟩,⟨⟨Z314,Z4749,Z314,Z314⟩,⟨Z1396,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1396,Z1396⟩,⟨(R u106 Z2281 106),Z7771,(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3489⟩,⟨⟨Z544,Z4977,Z544,Z544⟩,⟨(R u93 Z1528 93),(R Z6747 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2522,Z3764⟩,⟨⟨(R u84 Z920 84),Z5449,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1820,(R (R Z7071 u16 16) u80 80),Z1820,Z1820⟩,(R u56 Z2791 56),Z4065⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4473,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1244 84) 88),Z6062,(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,⟨Z2048,(R (R Z7472 u16 16) u80 80),Z2048,Z2048⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨(R u103 Z345 103),Z4808,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u60 Z1426 60),Z6440,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2332 45),(R Z7845 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3540⟩,⟨⟨Z581,Z5027,Z581,Z581⟩,⟨(R u93 Z1580 93),Z6831,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2557 113),Z3861⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z5516,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1836,(R (R Z7196 u16 16) u80 80),Z1836,Z1836⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4246,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1082 93),Z5593,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2999⟩,⟨⟨Z244,Z4547,Z244,Z244⟩,⟨Z1322,Z6252,Z1322,Z1322⟩,⟨(R u106 Z2182 106),(R Z7604 u64 64),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3372⟩,⟨⟨(R u1 Z408 1),Z4854,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1477 29),Z6580,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R (R Z2461 u16 16) u64 64),Z3618⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5247,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6880 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2626,Z3983⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4351,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1134 88),Z5700,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1963,(R (R Z7442 u16 16) u80 80),Z1963,Z1963⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z286,Z4616,Z286,Z286⟩,⟨Z1359,(R (R Z6322 u16 16) u80 80),Z1359,Z1359⟩,⟨(R u60 Z2259 60),Z7736,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3452⟩,⟨⟨(R u106 Z505 106),Z4953,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1500,Z6668,Z1500,Z1500⟩,(R u113 Z2509 113),Z3732⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5420,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1765,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1765,Z1765⟩,Z2769,Z4014⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4414,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1184 88),Z5996,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R (R u103 Z2024 103) u111 111),(R (R Z7458 u16 16) u80 80),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,Z3208⟩,⟨⟨Z329,Z4772,Z329,Z329⟩,⟨Z1409,Z6364,Z1409,Z1409⟩,⟨(R u45 Z2298 45),Z7782,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3498⟩,⟨⟨Z550,Z4991,Z550,Z550⟩,⟨(R u93 Z1535 93),(R (R Z6782 u16 16) u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2529 49),Z3774⟩,⟨⟨Z926,Z5459,Z926,Z926⟩,⟨Z1824,(R (R Z7076 u16 16) u80 80),Z1824,Z1824⟩,(R u63 Z2802 63),Z4074⟩⟩,⟨⟨⟨Z172,Z4478,Z172,Z172⟩,⟨(R u29 Z1260 29),Z6096,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2058 103),(R (R Z7477 u16 16) u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z3319⟩,⟨⟨Z354,Z4815,Z354,Z354⟩,⟨Z1440,Z6508,Z1440,Z1440⟩,(R u45 (R u14 Z2339 14) 45),Z3564⟩,⟨⟨Z594,Z5211,Z594,Z594⟩,⟨(R u93 Z1591 93),Z6841,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2578 49),Z3874⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),Z5523,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1844,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1844,Z1844⟩,(R u113 Z2921 113),Z4194⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4210,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1033 84) 88),Z5537,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1855,(R (R Z7302 u16 16) u80 80),Z1855,Z1855⟩,(R u60 Z2950 60)⟩,⟨⟨Z182,Z4513,Z182,Z182⟩,⟨(R u93 Z1286 93),Z6148,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2067,(R (R Z7483 u16 16) u80 80),Z2067,Z2067⟩,Z3326⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4827,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u84 Z1447 84),Z6528,(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u109 (R u106 Z2361 106) 109),Z3585⟩,⟨⟨(R Z612 u80 80),Z5222,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6850,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2590 49),Z3879⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4317,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1102,Z5612,Z1102,Z1102⟩,⟨Z1940,(R (R Z7419 u16 16) u80 80),Z1940,Z1940⟩,(R u60 Z3054 60)⟩,⟨⟨(R u14 Z258 14),Z4556,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1330,Z6288,Z1330,Z1330⟩,⟨(R u106 (R Z2187 u105 105) 106),Z7697,(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,Z3393⟩,⟨⟨(R u14 Z465 14),Z4871,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1487 93),Z6608,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R Z2482 u111 111),Z3639⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5259,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6933 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2675 u120 120) u124 124),Z3995⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4377,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1148,Z5745,Z1148,Z1148⟩,⟨Z1974,(R (R Z7447 u16 16) u80 80),Z1974,Z1974⟩,Z3158⟩,⟨⟨(R Z297 u78 78),Z4737,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1370,(R (R Z6332 u16 16) u80 80),Z1370,Z1370⟩,⟨(R u107 (R u106 Z2269 106) 107),Z7749,(R u107 (R u106 Z2269 106) 107),(R u107 (R u106 Z2269 106) 107)⟩,Z3460⟩,⟨⟨Z524,Z4964,Z524,Z524⟩,⟨(R u29 Z1505 29),Z6692,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2514 113),Z3741⟩,⟨⟨Z900,Z5432,Z900,Z900⟩,⟨(R (R Z1791 u39 39) u43 43),(R Z7015 u64 64),(R (R Z1791 u39 39) u43 43),(R (R Z1791 u39 39) u43 43)⟩,(R Z2782 u120 120),Z4032⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4434,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1230 88),Z6024,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z2030,(R (R Z7463 u16 16) u80 80),Z2030,Z2030⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u103 Z335 103),Z4782,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1414,Z6392,Z1414,Z1414⟩,⟨(R u109 Z2316 109),(R Z7802 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3506⟩,⟨⟨Z565,Z5002,Z565,Z565⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z6788 u16 16) u80 80),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u113 Z2550 113),Z3830⟩,⟨⟨(R Z959 u20 20),Z5476,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1829,(R Z7127 u64 64),Z1829,Z1829⟩,(R u56 Z2841 56),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4216,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u29 Z1044 29),Z5549,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1866,Z7323,Z1866,Z1866⟩,(R Z2971 u42 42)⟩,⟨⟨(R u84 Z187 84),Z4518,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1307,Z6200,Z1307,Z1307⟩,⟨(R u106 Z2173 106),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3335⟩,⟨⟨(R u88 Z385 88),Z4838,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u84 Z1456 84),Z6538,(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R u63 (R u45 Z2398 45) 63),Z3595⟩,⟨⟨(R Z616 u80 80),Z5230,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u88 Z1637 88),(R Z6862 u64 64),(R u88 Z1637 88),(R u88 Z1637 88)⟩,(R u113 Z2604 113),Z3883⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4327,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1117 u24 24),Z5653,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1947,(R (R Z7435 u16 16) u80 80),Z1947,Z1947⟩,(R u60 Z3061 60)⟩,⟨⟨(R u14 Z264 14),Z4583,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1352,(R (R Z6308 u16 16) u80 80),Z1352,Z1352⟩,⟨(R u107 Z2235 107),Z7712,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3417⟩,⟨⟨(R Z483 u42 42),Z4923,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u93 Z1492 93),Z6636,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R (R Z2486 u80 80) u111 111),Z3651⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z5272,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R Z1737 u42 42),(R (R Z6938 u16 16) u80 80),(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R u113 Z2719 113),Z4006⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4385,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1169 u24 24),Z5809,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2007 103),(R (R Z7451 u16 16) u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R Z3183 u61 61)⟩,⟨⟨Z302,Z4741,Z302,Z302⟩,⟨Z1380,(R (R Z6340 u16 16) u80 80),Z1380,Z1380⟩,⟨(R u107 Z2275 107),(R Z7765 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3465⟩,⟨⟨Z541,Z4969,Z541,Z541⟩,⟨(R u29 Z1509 29),(R Z6710 u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2518 113),Z3761⟩,⟨⟨(R Z906 u20 20),Z5443,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u107 (R u103 Z1809 103) 107),(R (R Z7053 u16 16) u80 80),(R u107 (R u103 Z1809 103) 107),(R u107 (R u103 Z1809 103) 107)⟩,(R Z2786 u120 120),Z4055⟩⟩,⟨⟨⟨Z159,Z4462,Z159,Z159⟩,⟨(R u88 (R u84 Z1238 84) 88),Z6046,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z2045,(R (R Z7468 u16 16) u80 80),Z2045,Z2045⟩,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨(R u103 Z342 103),Z4802,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u60 Z1420 60),Z6416,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u111 111),Z7818,(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R u109 (R Z2328 u105 105) 109) u111 111)⟩,Z3531⟩,⟨⟨Z573,Z5012,Z573,Z573⟩,⟨(R u29 Z1567 29),(R Z6805 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2554 113),Z3854⟩,⟨⟨(R u84 Z971 84),Z5510,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1833,(R (R Z7192 u16 16) u80 80),Z1833,Z1833⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4234,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1070 93),Z5587,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z7406 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u106 Z2991 106)⟩,⟨⟨(R u65 Z221 65),Z4535,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1315,Z6220,Z1315,Z1315⟩,⟨(R u106 Z2178 106),Z7580,(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3352⟩,⟨⟨(R u88 Z395 88),Z4847,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u29 Z1470 29),Z6552,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R (R Z2458 u16 16) u64 64),Z3615⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5238,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u88 Z1650 88),Z6869,(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u113 Z2615 113),Z3923⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4336,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1124 88),Z5667,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1954,(R (R Z7439 u16 16) u80 80),Z1954,Z1954⟩,(R u60 Z3068 60)⟩,⟨⟨Z277,Z4604,Z277,Z277⟩,⟨Z1356,(R (R Z6316 u16 16) u80 80),Z1356,Z1356⟩,⟨(R u107 (R Z2239 u105 105) 107),(R Z7732 u64 64),(R u107 (R Z2239 u105 105) 107),(R u107 (R Z2239 u105 105) 107)⟩,Z3427⟩,⟨⟨Z499,Z4932,Z499,Z499⟩,⟨(R u93 Z1497 93),Z6658,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2506 113),Z3675⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5305,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u106 Z1756 106),(R (R Z6942 u16 16) u80 80),(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u56 Z2749 56),Z4011⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4402,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1180 88),Z5980,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u103 Z2015 103),(R (R Z7455 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z3200⟩,⟨⟨Z317,Z4769,Z317,Z317⟩,⟨Z1406,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1406,Z1406⟩,⟨(R u106 Z2283 106),(R Z7775 u64 64),(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3491⟩,⟨⟨(R u107 Z545 107),Z4979,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1530 93),(R (R Z6749 u16 16) u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2523 49),Z3765⟩,⟨⟨(R u84 Z922 84),Z5452,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1821,(R (R Z7073 u16 16) u80 80),Z1821,Z1821⟩,(R u63 (R u56 Z2792 56) 63),Z4067⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4474,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R u88 Z1251 88) u120 120),Z6070,(R (R u88 Z1251 88) u120 120),(R (R u88 Z1251 88) u120 120)⟩,⟨(R u56 Z2049 56),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨(R u103 Z346 103),Z4811,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u60 Z1429 60),Z6444,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7847 u64 64),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3542⟩,⟨⟨Z585,Z5049,Z585,Z585⟩,⟨(R u93 Z1581 93),(R Z6838 u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2558 113),Z3866⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z5519,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1837,(R (R Z7197 u16 16) u80 80),Z1837,Z1837⟩,(R u49 Z2895 49),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4247,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1083 93),Z5598,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7412 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨Z247,Z4548,Z247,Z247⟩,⟨Z1323,Z6256,Z1323,Z1323⟩,⟨(R u106 (R Z2183 u105 105) 106),(R Z7611 u64 64),(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,Z3375⟩,⟨⟨(R u1 Z414 1),Z4857,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6584,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,Z2472,Z3619⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5248,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6882 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2628,Z3984⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4352,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1135 88),Z5708,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1967,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1967,Z1967⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z289,Z4703,Z289,Z289⟩,⟨Z1360,(R (R Z6324 u16 16) u80 80),Z1360,Z1360⟩,⟨Z2260,(R Z7740 u64 64),Z2260,Z2260⟩,Z3454⟩,⟨⟨(R Z506 u78 78),Z4954,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u29 Z1501 29),(R Z6672 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2510 113),Z3733⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5421,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1786 u39 39) u43 43),Z6955,(R (R Z1786 u39 39) u43 43),(R (R Z1786 u39 39) u43 43)⟩,Z2777,Z4016⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4422,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1193,Z6004,Z1193,Z1193⟩,⟨(R (R u103 Z2025 103) u111 111),(R (R Z7459 u16 16) u80 80),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,Z3209⟩,⟨⟨(R u103 Z330 103),Z4773,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1410,Z6366,Z1410,Z1410⟩,⟨(R u45 Z2299 45),(R Z7790 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3500⟩,⟨⟨(R u107 Z551 107),Z4992,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1553,(R (R Z6783 u16 16) u80 80),Z1553,Z1553⟩,(R u49 Z2530 49),Z3823⟩,⟨⟨Z934,Z5462,Z934,Z934⟩,⟨Z1825,(R (R Z7078 u16 16) u80 80),Z1825,Z1825⟩,(R u63 Z2805 63),Z4075⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4479,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u29 Z1261 29),Z6104,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2060 103),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u103 Z2060 103),(R u103 Z2060 103)⟩,Z3320⟩,⟨⟨Z357,Z4816,Z357,Z357⟩,⟨(R u84 Z1441 84),Z6512,(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u109 (R u106 Z2356 106) 109),Z3566⟩,⟨⟨Z599,Z5212,Z599,Z599⟩,⟨(R u93 Z1593 93),Z6842,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2579 49),Z3875⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),Z5527,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1845,Z7254,Z1845,Z1845⟩,(R u113 Z2934 113),Z4198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4211,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1034 84) 88),Z5540,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1856,(R (R Z7303 u16 16) u80 80),Z1856,Z1856⟩,(R u60 Z2957 60)⟩,⟨⟨(R u84 Z184 84),Z4514,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u93 Z1287 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2069,(R (R Z7484 u16 16) u80 80),Z2069,Z2069⟩,Z3327⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4828,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u84 Z1450 84),(R Z6530 u64 64),(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u109 Z2363 109),Z3589⟩,⟨⟨(R Z613 u80 80),Z5224,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6851,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u49 Z2591 49),Z3880⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4318,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1112,Z5615,Z1112,Z1112⟩,⟨Z1943,(R (R Z7421 u16 16) u80 80),Z1943,Z1943⟩,(R u60 Z3055 60)⟩,⟨⟨(R u14 Z261 14),Z4569,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1336,(R (R Z6294 u16 16) u80 80),Z1336,Z1336⟩,⟨(R u107 Z2223 107),(R Z7704 u64 64),(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3395⟩,⟨⟨(R u14 Z470 14),Z4874,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R u93 Z1488 93),Z6612,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R (R Z2483 u80 80) u111 111),Z3642⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5263,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1712,(R (R Z6935 u16 16) u80 80),Z1712,Z1712⟩,(R u49 Z2682 49),Z3996⟩⟩,⟨⟨⟨Z88,Z4378,Z88,Z88⟩,⟨Z1160,Z5756,Z1160,Z1160⟩,⟨Z1975,(R (R Z7448 u16 16) u80 80),Z1975,Z1975⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R Z298 u78 78),Z4738,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1374,(R (R Z6334 u16 16) u80 80),Z1374,Z1374⟩,⟨(R u107 (R u106 Z2270 106) 107),(R Z7753 u64 64),(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,Z3462⟩,⟨⟨Z533,Z4966,Z533,Z533⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6696,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R u113 Z2515 113),Z3756⟩,⟨⟨Z901,Z5433,Z901,Z901⟩,⟨(R u107 (R u103 Z1796 103) 107),(R Z7030 u64 64),(R u107 (R u103 Z1796 103) 107),(R u107 (R u103 Z1796 103) 107)⟩,(R Z2783 u120 120),Z4042⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4450,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1232 84) 88),Z6036,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z2041,(R (R Z7464 u16 16) u80 80),Z2041,Z2041⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u103 Z336 103),Z4799,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1416,Z6396,Z1416,Z1416⟩,⟨(R u109 Z2317 109),Z7803,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3524⟩,⟨⟨Z567,Z5003,Z567,Z567⟩,⟨(R u29 Z1564 29),(R (R Z6789 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2551 113),Z3835⟩,⟨⟨(R Z960 u20 20),Z5479,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1830,(R Z7157 u64 64),Z1830,Z1830⟩,(R u56 Z2843 56),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4218,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1051 29),Z5554,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1868,Z7345,Z1868,Z1868⟩,(R u106 Z2978 106)⟩,⟨⟨Z189,Z4519,Z189,Z189⟩,⟨Z1309,Z6204,Z1309,Z1309⟩,⟨(R u106 Z2174 106),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u106 Z2174 106),(R u106 Z2174 106)⟩,Z3337⟩,⟨⟨(R u88 Z389 88),Z4839,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R Z1462 u124 124),Z6540,(R Z1462 u124 124),(R Z1462 u124 124)⟩,Z2435,Z3596⟩,⟨⟨(R Z617 u80 80),Z5233,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u88 Z1641 88),Z6863,(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R u113 Z2612 113),Z3884⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4331,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1118 u24 24),Z5654,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1948,(R (R Z7436 u16 16) u80 80),Z1948,Z1948⟩,(R u60 Z3062 60)⟩,⟨⟨(R u14 Z265 14),Z4584,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1353,(R (R Z6310 u16 16) u80 80),Z1353,Z1353⟩,⟨(R (R u107 (R Z2236 u105 105) 107) u111 111),(R Z7726 u64 64),(R (R u107 (R Z2236 u105 105) 107) u111 111),(R (R u107 (R Z2236 u105 105) 107) u111 111)⟩,Z3418⟩,⟨⟨Z488,Z4926,Z488,Z488⟩,⟨(R u93 Z1493 93),Z6644,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2490 49),Z3656⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z5275,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u106 Z1749 106),(R (R Z6939 u16 16) u80 80),(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2734,Z4007⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4386,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1170 u24 24),Z5964,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2009 103),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z3195⟩,⟨⟨Z305,Z4742,Z305,Z305⟩,⟨Z1382,(R (R Z6342 u16 16) u80 80),Z1382,Z1382⟩,⟨(R u107 Z2277 107),(R Z7767 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3467⟩,⟨⟨(R u107 Z542 107),Z4970,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z6712 u64 64),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,(R u113 Z2519 113),Z3762⟩,⟨⟨(R Z907 u20 20),Z5444,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1818,(R Z7067 u64 64),Z1818,Z1818⟩,Z2787,Z4061⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4470,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1239 84) 88),Z6052,(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨(R u56 Z2046 56),(R (R Z7469 u16 16) u80 80),(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z343,Z4803,Z343,Z343⟩,⟨(R u60 Z1423 60),Z6424,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2329,(R Z7822 u64 64),Z2329,Z2329⟩,Z3536⟩,⟨⟨Z579,Z5019,Z579,Z579⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6809,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u113 Z2555 113),Z3858⟩,⟨⟨Z988,Z5511,Z988,Z988⟩,⟨Z1834,(R (R Z7194 u16 16) u80 80),Z1834,Z1834⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4235,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1076 93),Z5588,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),(R (R Z7407 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u106 Z2992 106)⟩,⟨⟨(R u65 Z226 65),Z4536,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1316,Z6228,Z1316,Z1316⟩,⟨(R u106 Z2179 106),(R Z7587 u64 64),(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3357⟩,⟨⟨(R u88 Z398 88),Z4849,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u29 Z1473 29),Z6564,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R (R Z2459 u16 16) u64 64),Z3616⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5242,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R Z1655 u80 80),Z6875,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2616 113),Z3974⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4349,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1128,Z5670,Z1128,Z1128⟩,⟨Z1956,(R (R Z7440 u16 16) u80 80),Z1956,Z1956⟩,(R u60 Z3072 60)⟩,⟨⟨Z283,Z4614,Z283,Z283⟩,⟨Z1357,(R (R Z6318 u16 16) u80 80),Z1357,Z1357⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),Z7734,(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,Z3434⟩,⟨⟨(R u106 Z500 106),Z4935,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u93 Z1498 93),Z6660,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2507 113),Z3677⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5418,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u106 Z1758 106),(R (R Z6943 u16 16) u80 80),(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u56 Z2750 56),Z4012⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4403,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1182 88),Z5988,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u103 Z2016 103),(R (R Z7456 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z3202⟩,⟨⟨(R Z323 u39 39),Z4770,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1407,Z6352,Z1407,Z1407⟩,⟨Z2286,Z7776,Z2286,Z2286⟩,Z3493⟩,⟨⟨(R u107 Z547 107),Z4980,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1531 93),Z6766,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2525 49),Z3767⟩,⟨⟨(R u84 Z923 84),Z5454,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1822,(R (R Z7074 u16 16) u80 80),Z1822,Z1822⟩,(R u56 Z2794 56),Z4070⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4475,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1254,Z6080,Z1254,Z1254⟩,⟨(R u56 Z2050 56),(R (R Z7474 u16 16) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,Z3317⟩,⟨⟨Z347,Z4813,Z347,Z347⟩,⟨(R u60 Z1432 60),Z6496,(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u45 Z2337 45),Z3560⟩,⟨⟨(R Z591 u16 16),Z5208,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1582 93),Z6839,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2575,Z3868⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),Z5521,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1838,(R (R Z7198 u16 16) u80 80),Z1838,Z1838⟩,(R u49 Z2902 49),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4313,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1091,Z5603,Z1091,Z1091⟩,⟨Z1924,(R (R Z7414 u16 16) u80 80),Z1924,Z1924⟩,(R u63 (R u60 Z3004 60) 63)⟩,⟨⟨(R u14 Z249 14),Z4553,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1327,Z6260,Z1327,Z1327⟩,⟨(R u106 (R Z2184 u105 105) 106),(R Z7629 u64 64),(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,Z3382⟩,⟨⟨(R u65 Z434 65),Z4859,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1484 93),Z6588,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2473,Z3620⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z5249,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6886 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u60 (R u56 Z2633 56) 60),Z3990⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4362,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1136 88),Z5712,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1969,(R (R Z7444 u16 16) u80 80),Z1969,Z1969⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z294 u78 78),Z4704,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1362,(R (R Z6326 u16 16) u80 80),Z1362,Z1362⟩,⟨(R u60 Z2261 60),Z7743,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3455⟩,⟨⟨Z512,Z4955,Z512,Z512⟩,⟨(R u29 Z1502 29),Z6676,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2511 113),Z3735⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5422,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1787 u39 39) u43 43),Z6984,(R (R Z1787 u39 39) u43 43),(R (R Z1787 u39 39) u43 43)⟩,Z2778,Z4029⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4426,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1200,Z6008,Z1200,Z1200⟩,⟨(R (R u103 Z2027 103) u111 111),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z331,Z4774,Z331,Z331⟩,⟨Z1411,Z6368,Z1411,Z1411⟩,⟨(R u45 Z2303 45),(R Z7795 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3501⟩,⟨⟨Z555,Z4993,Z555,Z555⟩,⟨(R u29 Z1554 29),(R (R Z6784 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2531 49),Z3826⟩,⟨⟨Z936,Z5464,Z936,Z936⟩,⟨Z1826,(R (R Z7080 u16 16) u80 80),Z1826,Z1826⟩,(R u103 Z2829 103),Z4078⟩⟩,⟨⟨⟨Z176,Z4495,Z176,Z176⟩,⟨(R u29 Z1267 29),(R (R Z6110 u16 16) u80 80),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2061 103),(R (R Z7479 u16 16) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z3321⟩,⟨⟨Z360,Z4817,Z360,Z360⟩,⟨Z1442,Z6516,Z1442,Z1442⟩,(R u109 Z2357 109),Z3572⟩,⟨⟨Z600,Z5213,Z600,Z600⟩,⟨Z1606,Z6843,Z1606,Z1606⟩,(R u49 Z2587 49),Z3876⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),Z5530,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1847,(R (R Z7298 u16 16) u80 80),Z1847,Z1847⟩,(R Z2942 u105 105),Z4202⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24256 ok24256)
